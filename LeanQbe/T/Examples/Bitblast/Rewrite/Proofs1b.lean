/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs1
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `Bitblast.Rewrite.Proofs1b`: Output DAG Invariant & Builder WP Proofs

Defines the rewriter configuration (`RwCfg`), mutable output DAG state (`RwState`), structural and
semantic invariant (`OutDagInv`), monotonic extension relation (`OutDagExt`), and heap layout
(`RwMem`). Proves inversion helpers and `Func.wp` (`<= std3`, `0` `sorry`) for the `6` output-DAG
builders: `rw_is_const`, `rw_emit_raw`, `rw_emit_const64`, `rw_emit_bconst`, `rw_finish_bv`, and
`rw_is_neg_of`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Rewrite.Program

public section

/-! ## 1. Output DAG State, Invariant, & Heap Layout -/

/-- `RW_ERR` sentinel (`0xFFFFFFFF#32`). -/
@[expose] def rwErr : BitVec 32 := BitVec.ofNat 32 0xFFFFFFFF

/-- Read a 32-bit word as `Nat` from a `List (BitVec 32)`. -/
@[expose] def ndW (nd : List (BitVec 32)) (k : Nat) : Nat :=
  (nd.getD k 0#32).toNat

/-- Immutable configuration for a `bvp1_rewrite_bytes` run. -/
structure RwCfg where
  stPtr    : BitVec 64
  inPtr    : BitVec 64
  inBs     : List UInt8
  outCwPtr : BitVec 64
  outNdPtr : BitVec 64
  ok0Ptr   : BitVec 64
  ok1Ptr   : BitVec 64
  htPtr    : BitVec 64
  mpPtr    : BitVec 64
  cwCap    : Nat
  ndCap    : Nat
  vars     : BinTree VarEntry

/-- Well-formedness of immutable rewriter configuration. -/
structure RwCfgWf (cfg : RwCfg) : Prop where
  inValid  : ValidBVP1 cfg.inBs
  inLenLt  : cfg.inBs.length < 2 ^ 40
  cwCapLt  : cfg.cwCap < 0x0FFFFFFF
  ndCapLt  : cfg.ndCap < 0x0FFFFFFF
  varsGet  : ∀ k < u32At cfg.inBs 2,
    cfg.vars.get? k = some ⟨u32At cfg.inBs (8 + 2 * k), u32At cfg.inBs (8 + 2 * k + 1)⟩

/-- Mutable output DAG state (concrete arrays + ghost `BinTree` tables). -/
structure RwState where
  nc    : Nat
  nn    : Nat
  outCw : List (BitVec 32)
  outNd : List (BitVec 32)
  ok0   : List (BitVec 64)
  ok1   : List (BitVec 64)
  ht    : List (BitVec 32)
  cwMap : BinTree Nat
  ndMap : BinTree ProgNode

/-- Structural validity of candidate node `(op, w, a, b, c)` relative to `(inBs, nc, bound, nd)`. -/
@[expose] def NodeArgsOk (inBs : List UInt8) (nc bound : Nat) (nd : List (BitVec 32))
    (op w a b c : Nat) : Prop :=
  op < 32 ∧
  (op = opVar → a < u32At inBs 2 ∧ u32At inBs (8 + 2 * a + 1) = w) ∧
  (op = opConst → (w + 31) / 32 > 0 → a ≤ nc ∧ (w + 31) / 32 ≤ nc - a) ∧
  (op = opExtract → b < bound ∧ ndW nd (5 * b) < opEq) ∧
  (opAnd ≤ op ∧ op ≤ opUmod →
    a < bound ∧ b < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
    ndW nd (5 * a + 1) = w ∧ ndW nd (5 * b + 1) = w) ∧
  (opNot ≤ op ∧ op ≤ opCpop →
    a < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * a + 1) = w) ∧
  (op = opAppend →
    a < bound ∧ b < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
    ndW nd (5 * a + 1) + ndW nd (5 * b + 1) = w) ∧
  (op = opReplicate →
    a < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * a + 1) * b = w) ∧
  (opShl ≤ op ∧ op ≤ opAshr →
    a < bound ∧ b < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
    ndW nd (5 * a + 1) = w) ∧
  (opEq ≤ op → w = 1) ∧
  (opEq ≤ op ∧ op ≤ opUlt →
    a < bound ∧ b < bound ∧ ndW nd (5 * a) < opEq ∧ ndW nd (5 * b) < opEq ∧
    ndW nd (5 * a + 1) = ndW nd (5 * b + 1)) ∧
  (op = opGetLsbD → a < bound ∧ ndW nd (5 * a) < opEq) ∧
  (op = opBConst → a < 2) ∧
  (op = opBNot → a < bound ∧ opEq ≤ ndW nd (5 * a)) ∧
  (opGateAnd ≤ op ∧ op ≤ opGateOr →
    a < bound ∧ b < bound ∧ opEq ≤ ndW nd (5 * a) ∧ opEq ≤ ndW nd (5 * b)) ∧
  (op = opIte →
    a < bound ∧ b < bound ∧ c < bound ∧
    opEq ≤ ndW nd (5 * a) ∧ opEq ≤ ndW nd (5 * b) ∧ opEq ≤ ndW nd (5 * c))

/-- Full output DAG structural + semantic + KnownBits invariant. -/
structure OutDagInv (cfg : RwCfg) (s : RwState) : Prop where
  ncLe      : s.nc ≤ cfg.cwCap
  nnLe      : s.nn ≤ cfg.ndCap
  outCwLen  : s.outCw.length = cfg.cwCap
  outNdLen  : s.outNd.length = 5 * cfg.ndCap
  ok0Len    : s.ok0.length = cfg.ndCap
  ok1Len    : s.ok1.length = cfg.ndCap
  htLen     : s.ht.length = 4096
  cwGet     : ∀ j < s.nc, s.cwMap.get? j = some (s.outCw.getD j 0#32).toNat
  nodeWf    : ∀ i < s.nn,
    NodeArgsOk cfg.inBs s.nc i s.outNd
      (ndW s.outNd (5 * i)) (ndW s.outNd (5 * i + 1)) (ndW s.outNd (5 * i + 2))
      (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4))
  nodeDec   : ∀ i < s.nn,
    ∃ nd : ProgNode,
      s.ndMap.get? i = some nd ∧
      decodeNode cfg.vars s.cwMap s.ndMap
        (ndW s.outNd (5 * i)) (ndW s.outNd (5 * i + 1)) (ndW s.outNd (5 * i + 2))
        (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4)) = some nd ∧
      (ndW s.outNd (5 * i) < opEq →
        ∃ e, nd = .bv (ndW s.outNd (5 * i + 1)) e ∧
          ∀ env, KnownBitsSound (ndW s.outNd (5 * i + 1))
            (s.ok0.getD i 0#64) (s.ok1.getD i 0#64) (e.eval env)) ∧
      (opEq ≤ ndW s.outNd (5 * i) → ∃ e, nd = .bool e)

/-- Monotonic DAG extension (`s'` preserves all previously emitted cwords and nodes). -/
structure OutDagExt (s s' : RwState) : Prop where
  ncLe   : s.nc ≤ s'.nc
  nnLe   : s.nn ≤ s'.nn
  cwEq   : ∀ j < s.nc,
    s'.outCw.getD j 0#32 = s.outCw.getD j 0#32 ∧ s'.cwMap.get? j = s.cwMap.get? j
  ndEq   : ∀ i < s.nn,
    (∀ d < 5, s'.outNd.getD (5 * i + d) 0#32 = s.outNd.getD (5 * i + d) 0#32) ∧
    s'.ndMap.get? i = s.ndMap.get? i

theorem OutDagExt.refl (s : RwState) : OutDagExt s s :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨fun _ _ => rfl, rfl⟩⟩

theorem OutDagExt.trans {s1 s2 s3 : RwState}
    (h12 : OutDagExt s1 s2) (h23 : OutDagExt s2 s3) : OutDagExt s1 s3 :=
  ⟨Nat.le_trans h12.ncLe h23.ncLe, Nat.le_trans h12.nnLe h23.nnLe,
    fun j hj =>
      let ⟨a1, a2⟩ := h12.cwEq j hj
      let ⟨b1, b2⟩ := h23.cwEq j (Nat.lt_of_lt_of_le hj h12.ncLe)
      ⟨b1.trans a1, b2.trans a2⟩,
    fun i hi =>
      let ⟨a1, a2⟩ := h12.ndEq i hi
      let ⟨b1, b2⟩ := h23.ndEq i (Nat.lt_of_lt_of_le hi h12.nnLe)
      ⟨fun d hd => (b1 d hd).trans (a1 d hd), b2.trans a2⟩⟩

/-- The `16` 64-bit state header words stored at `cfg.stPtr`. -/
@[expose] def rwStWords (cfg : RwCfg) (s : RwState) : List (BitVec 64) :=
  [ cfg.inPtr
  , BitVec.ofNat 64 (u32At cfg.inBs 2)
  , BitVec.ofNat 64 (u32At cfg.inBs 3)
  , BitVec.ofNat 64 (u32At cfg.inBs 4)
  , BitVec.ofNat 64 (u32At cfg.inBs 5)
  , cfg.outCwPtr
  , cfg.outNdPtr
  , cfg.ok0Ptr
  , cfg.ok1Ptr
  , cfg.htPtr
  , cfg.mpPtr
  , BitVec.ofNat 64 s.nc
  , BitVec.ofNat 64 cfg.cwCap
  , BitVec.ofNat 64 s.nn
  , BitVec.ofNat 64 cfg.ndCap
  , BitVec.ofNat 64 4095 ]

/-- Separation-logic footprint of the mutable output DAG workspace (excludes `inBs` and `mp`). -/
@[expose] def RwMem (cfg : RwCfg) (s : RwState) : Mem 64 → Prop :=
  array (t := i64) cfg.stPtr (rwStWords cfg s) ⋆
  array (t := i32) cfg.outCwPtr s.outCw ⋆
  array (t := i32) cfg.outNdPtr s.outNd ⋆
  array (t := i64) cfg.ok0Ptr s.ok0 ⋆
  array (t := i64) cfg.ok1Ptr s.ok1 ⋆
  array (t := i32) cfg.htPtr s.ht

/-! ## 2. Output DAG Builder Contracts -/

@[expose] def rwIsConstSpec : Spec [i64, i32, i32] [Ty.bool] :=
  fun ⟨stPtr, idx, w, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      idx.toNat < s.nn ∧
      ∀ b : Bool,
        (b = true → w.toNat ≤ 64 ∧
          ((s.ok0.getD idx.toNat 0#64 ||| s.ok1.getD idx.toNat 0#64) &&& mask64 w.toNat) =
            mask64 w.toNat) →
        Q (b, ()) mem

@[expose] def rwEmitRawSpec : Spec [i64, i32, i32, i32, i32, i32] [i32] :=
  fun ⟨stPtr, op, w, a, b, c, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (ndVal : ProgNode) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      NodeArgsOk cfg.inBs s.nc s.nn s.outNd op.toNat w.toNat a.toNat b.toNat c.toNat ∧
      decodeNode cfg.vars s.cwMap s.ndMap op.toNat w.toNat a.toNat b.toNat c.toNat =
        some ndVal ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧ s'.ndMap.get? res.toNat = some ndVal) →
        Q (res, ()) mem'

@[expose] def rwEmitConst64Spec : Spec [i64, i32, i64] [i32] :=
  fun ⟨stPtr, w, val, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → w.toNat ≤ 64 ∧ res.toNat < s'.nn ∧
          ∃ e : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e) ∧
            ∀ env, e.eval env = BitVec.ofNat w.toNat val.toNat) →
        Q (res, ()) mem'

@[expose] def rwEmitBconstSpec : Spec [i64, i32] [i32] :=
  fun ⟨stPtr, bv, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧
          ∃ e : BVLogicalExpr, s'.ndMap.get? res.toNat = some (.bool e) ∧
            ∀ env, e.eval env = ((bv &&& 1#32) != 0#32)) →
        Q (res, ()) mem'

@[expose] def rwFinishBvSpec : Spec [i64, i32, i32, i64, i64] [i32] :=
  fun ⟨stPtr, idx, w, k0, k1, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      (idx ≠ rwErr → idx.toNat < s.nn ∧
        ∃ e : BVExpr w.toNat, s.ndMap.get? idx.toNat = some (.bv w.toNat e) ∧
          ∀ env, KnownBitsSound w.toNat k0 k1 (e.eval env)) ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → idx ≠ rwErr ∧ res.toNat < s'.nn ∧
          ∃ (e0 e' : BVExpr w.toNat),
            s.ndMap.get? idx.toNat = some (.bv w.toNat e0) ∧
            s'.ndMap.get? res.toNat = some (.bv w.toNat e') ∧
            ∀ env, e'.eval env = e0.eval env) →
        Q (res, ()) mem'

@[expose] def rwIsNegOfSpec : Spec [i64, i32, i32, i32] [Ty.bool] :=
  fun ⟨stPtr, u, x, w, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (eu ex : BVExpr w.toNat) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      u.toNat < s.nn ∧ x.toNat < s.nn ∧
      s.ndMap.get? u.toNat = some (.bv w.toNat eu) ∧
      s.ndMap.get? x.toNat = some (.bv w.toNat ex) ∧
      ∀ b : Bool,
        (b = true → w.toNat ≤ 64 ∧ ∀ env, eu.eval env = -(ex.eval env)) →
        Q (b, ()) mem

/-! ## 3. Definitional `decodeNode` Equations & `NodeArgsOk` Constructors -/

theorem decodeNode_0 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 0 w a b c =
      (match v.get? a with
      | some ve =>
        match Nat.beq ve.width w with
        | true => some (.bv w (.var ve.bvIdx))
        | false => none
      | none => none) := rfl

theorem decodeNode_1 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 1 w a b c =
      (match readConstNatAux cw a ((w + 31) / 32) 0 with
      | some val => some (.bv w (.const (BitVec.ofNat w val)))
      | none => none) := rfl

theorem decodeNode_2 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 2 w a b c =
      (match nm.get? b with | some (.bv _ e) => some (.bv w (.extract a w e)) | _ => none) := rfl

theorem decodeNode_3 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 3 w a b c = mkBvBin nm w a b .and := rfl
theorem decodeNode_4 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 4 w a b c = mkBvBin nm w a b .or := rfl
theorem decodeNode_5 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 5 w a b c = mkBvBin nm w a b .xor := rfl
theorem decodeNode_6 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 6 w a b c = mkBvBin nm w a b .add := rfl
theorem decodeNode_7 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 7 w a b c = mkBvBin nm w a b .mul := rfl
theorem decodeNode_8 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 8 w a b c = mkBvBin nm w a b .udiv := rfl
theorem decodeNode_9 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 9 w a b c = mkBvBin nm w a b .umod := rfl
theorem decodeNode_10 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 10 w a b c = mkBvUn nm w a .not := rfl
theorem decodeNode_11 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 11 w a b c = mkBvUn nm w a (.rotateLeft b) := rfl
theorem decodeNode_12 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 12 w a b c = mkBvUn nm w a (.rotateRight b) := rfl
theorem decodeNode_13 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 13 w a b c = mkBvUn nm w a (.arithShiftRightConst b) := rfl
theorem decodeNode_14 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 14 w a b c = mkBvUn nm w a .reverse := rfl
theorem decodeNode_15 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 15 w a b c = mkBvUn nm w a .clz := rfl
theorem decodeNode_16 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 16 w a b c = mkBvUn nm w a .cpop := rfl

theorem decodeNode_17 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 17 w a b c =
      (match nm.get? a, nm.get? b with
      | some (.bv _ lhs), some (.bv _ rhs) =>
        if h : w = _ + _ then some (.bv w (.append lhs rhs h)) else none
      | _, _ => none) := rfl

theorem decodeNode_18 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 18 w a b c =
      (match nm.get? a with
      | some (.bv ew e) => if h : w = ew * b then some (.bv w (.replicate b e h)) else none
      | _ => none) := rfl

theorem decodeNode_19 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 19 w a b c =
      (match nm.get? a, nm.get? b with
      | some (.bv lw lhs), some (.bv _ rhs) =>
        if h : lw = w then some (.bv w (.shiftLeft (h ▸ lhs) rhs)) else none
      | _, _ => none) := rfl

theorem decodeNode_20 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 20 w a b c =
      (match nm.get? a, nm.get? b with
      | some (.bv lw lhs), some (.bv _ rhs) =>
        if h : lw = w then some (.bv w (.shiftRight (h ▸ lhs) rhs)) else none
      | _, _ => none) := rfl

theorem decodeNode_21 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 21 w a b c =
      (match nm.get? a, nm.get? b with
      | some (.bv lw lhs), some (.bv _ rhs) =>
        if h : lw = w then some (.bv w (.arithShiftRight (h ▸ lhs) rhs)) else none
      | _, _ => none) := rfl

theorem decodeNode_22 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 22 w a b c = mkPredBin nm w a b .eq := rfl
theorem decodeNode_23 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 23 w a b c = mkPredBin nm w a b .ult := rfl

theorem decodeNode_24 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 24 w a b c =
      (match Nat.beq w 1 with
      | true =>
        match nm.get? a with
        | some (.bv _ e) => some (.bool (.literal (.getLsbD e b)))
        | _ => none
      | false => none) := rfl

theorem decodeNode_25 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 25 w a b c =
      (match Nat.beq w 1 && Nat.blt a 2 with
      | true => some (.bool (.const (Nat.beq a 1)))
      | false => none) := rfl

theorem decodeNode_26 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 26 w a b c =
      (match Nat.beq w 1 with
      | true => match nm.get? a with | some (.bool x) => some (.bool (.not x)) | _ => none
      | false => none) := rfl

theorem decodeNode_27 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 27 w a b c = mkGateNode nm w a b .and := rfl
theorem decodeNode_28 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 28 w a b c = mkGateNode nm w a b .xor := rfl
theorem decodeNode_29 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 29 w a b c = mkGateNode nm w a b .beq := rfl
theorem decodeNode_30 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) : decodeNode v cw nm 30 w a b c = mkGateNode nm w a b .or := rfl

theorem decodeNode_31 (v : BinTree VarEntry) (cw : BinTree Nat) (nm : BinTree ProgNode)
    (w a b c : Nat) :
    decodeNode v cw nm 31 w a b c =
      (match Nat.beq w 1 with
      | true =>
        match nm.get? a, nm.get? b, nm.get? c with
        | some (.bool d), some (.bool l), some (.bool r) => some (.bool (.ite d l r))
        | _, _, _ => none
      | false => none) := rfl

theorem nodeArgsOk_var {inBs : List UInt8} {nc bnd w a : Nat} {nd : List (BitVec 32)}
    (ha : a < u32At inBs 2) (hw : u32At inBs (8 + 2 * a + 1) = w) :
    NodeArgsOk inBs nc bnd nd opVar w a 0 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun _ => ⟨ha, hw⟩, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega⟩

theorem nodeArgsOk_const {inBs : List UInt8} {nc bnd w a : Nat} {nd : List (BitVec 32)}
    (h : (w + 31) / 32 > 0 → a ≤ nc ∧ (w + 31) / 32 ≤ nc - a) :
    NodeArgsOk inBs nc bnd nd opConst w a 0 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun _ => h, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega⟩

theorem nodeArgsOk_extract {inBs : List UInt8} {nc bnd w a b : Nat} {nd : List (BitVec 32)}
    (hb : b < bnd) (ht : ndW nd (5 * b) < opEq) :
    NodeArgsOk inBs nc bnd nd opExtract w a b 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun _ => ⟨hb, ht⟩, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega⟩

theorem nodeArgsOk_bvBin {inBs : List UInt8} {nc bnd op w a b : Nat} {nd : List (BitVec 32)}
    (hlo : opAnd ≤ op) (hhi : op ≤ opUmod)
    (ha : a < bnd) (hb : b < bnd) (hta : ndW nd (5 * a) < opEq) (htb : ndW nd (5 * b) < opEq)
    (hwa : ndW nd (5 * a + 1) = w) (hwb : ndW nd (5 * b + 1) = w) :
    NodeArgsOk inBs nc bnd nd op w a b 0 := by
  unfold opAnd at hlo; unfold opUmod at hhi
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun _ => ⟨ha, hb, hta, htb, hwa, hwb⟩, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_bvUn {inBs : List UInt8} {nc bnd op w a b : Nat} {nd : List (BitVec 32)}
    (hlo : opNot ≤ op) (hhi : op ≤ opCpop)
    (ha : a < bnd) (hta : ndW nd (5 * a) < opEq) (hwa : ndW nd (5 * a + 1) = w) :
    NodeArgsOk inBs nc bnd nd op w a b 0 := by
  unfold opNot at hlo; unfold opCpop at hhi
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun _ => ⟨ha, hta, hwa⟩, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_append {inBs : List UInt8} {nc bnd w a b : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hb : b < bnd) (hta : ndW nd (5 * a) < opEq) (htb : ndW nd (5 * b) < opEq)
    (hsum : ndW nd (5 * a + 1) + ndW nd (5 * b + 1) = w) :
    NodeArgsOk inBs nc bnd nd opAppend w a b 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun _ => ⟨ha, hb, hta, htb, hsum⟩, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_replicate {inBs : List UInt8} {nc bnd w a b : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hta : ndW nd (5 * a) < opEq) (hmul : ndW nd (5 * a + 1) * b = w) :
    NodeArgsOk inBs nc bnd nd opReplicate w a b 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun _ => ⟨ha, hta, hmul⟩, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_shift {inBs : List UInt8} {nc bnd op w a b : Nat} {nd : List (BitVec 32)}
    (hlo : opShl ≤ op) (hhi : op ≤ opAshr)
    (ha : a < bnd) (hb : b < bnd) (hta : ndW nd (5 * a) < opEq) (htb : ndW nd (5 * b) < opEq)
    (hwa : ndW nd (5 * a + 1) = w) :
    NodeArgsOk inBs nc bnd nd op w a b 0 := by
  unfold opShl at hlo; unfold opAshr at hhi
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨ha, hb, hta, htb, hwa⟩,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_predBin {inBs : List UInt8} {nc bnd op a b : Nat} {nd : List (BitVec 32)}
    (hlo : opEq ≤ op) (hhi : op ≤ opUlt)
    (ha : a < bnd) (hb : b < bnd) (hta : ndW nd (5 * a) < opEq) (htb : ndW nd (5 * b) < opEq)
    (hw : ndW nd (5 * a + 1) = ndW nd (5 * b + 1)) :
    NodeArgsOk inBs nc bnd nd op 1 a b 0 := by
  unfold opEq at hlo; unfold opUlt at hhi
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl,
    fun _ => ⟨ha, hb, hta, htb, hw⟩, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_getLsbD {inBs : List UInt8} {nc bnd a b : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hta : ndW nd (5 * a) < opEq) :
    NodeArgsOk inBs nc bnd nd opGetLsbD 1 a b 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl,
    fun h => by omega, fun _ => ⟨ha, hta⟩, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_bconst {inBs : List UInt8} {nc bnd a : Nat} {nd : List (BitVec 32)}
    (ha : a < 2) :
    NodeArgsOk inBs nc bnd nd opBConst 1 a 0 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl,
    fun h => by omega, fun h => by omega, fun _ => ha, fun h => by omega, fun h => by omega,
    fun h => by omega⟩

theorem nodeArgsOk_bnot {inBs : List UInt8} {nc bnd a : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hta : opEq ≤ ndW nd (5 * a)) :
    NodeArgsOk inBs nc bnd nd opBNot 1 a 0 0 := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl,
    fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨ha, hta⟩,
    fun h => by omega, fun h => by omega⟩

theorem nodeArgsOk_gate {inBs : List UInt8} {nc bnd op a b : Nat} {nd : List (BitVec 32)}
    (hlo : opGateAnd ≤ op) (hhi : op ≤ opGateOr)
    (ha : a < bnd) (hb : b < bnd) (hta : opEq ≤ ndW nd (5 * a)) (htb : opEq ≤ ndW nd (5 * b)) :
    NodeArgsOk inBs nc bnd nd op 1 a b 0 := by
  unfold opGateAnd at hlo; unfold opGateOr at hhi
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun _ => ⟨ha, hb, hta, htb⟩, fun h => by omega⟩

theorem nodeArgsOk_ite {inBs : List UInt8} {nc bnd a b c : Nat} {nd : List (BitVec 32)}
    (ha : a < bnd) (hb : b < bnd) (hc : c < bnd)
    (hta : opEq ≤ ndW nd (5 * a)) (htb : opEq ≤ ndW nd (5 * b)) (htc : opEq ≤ ndW nd (5 * c)) :
    NodeArgsOk inBs nc bnd nd opIte 1 a b c := by
  unfold NodeArgsOk opVar opConst opExtract opAnd opUmod opNot opCpop opAppend opReplicate
    opShl opAshr opEq opUlt opGetLsbD opBConst opBNot opGateAnd opGateOr opIte
  exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun _ => ⟨ha, hb, hc, hta, htb, htc⟩⟩

/-! ## 4. General `OutDagInv` Accessors & Inversion Lemmas -/

theorem outDag_bv_info {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i w : Nat} {e : BVExpr w} (hi : i < s.nn) (hget : s.ndMap.get? i = some (.bv w e)) :
    ndW s.outNd (5 * i) < opEq ∧ ndW s.outNd (5 * i + 1) = w ∧
    ∀ env, KnownBitsSound w (s.ok0.getD i 0#64) (s.ok1.getD i 0#64) (e.eval env) := by
  obtain ⟨nd, hnd, _, hbv, hbl⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  by_cases hlt : ndW s.outNd (5 * i) < opEq
  · obtain ⟨e', he', hkb⟩ := hbv hlt
    cases he'
    exact ⟨hlt, rfl, hkb⟩
  · obtain ⟨eb, heb⟩ := hbl (by omega)
    cases heb

theorem outDag_bool_info {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i : Nat} {e : BVLogicalExpr} (hi : i < s.nn) (hget : s.ndMap.get? i = some (.bool e)) :
    opEq ≤ ndW s.outNd (5 * i) ∧ ndW s.outNd (5 * i + 1) = 1 := by
  obtain ⟨nd, hnd, _, hbv, _⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  have hge : opEq ≤ ndW s.outNd (5 * i) := by
    by_cases hlt : ndW s.outNd (5 * i) < opEq
    · obtain ⟨_, he, _⟩ := hbv hlt; cases he
    · omega
  exact ⟨hge, (hInv.nodeWf i hi).2.2.2.2.2.2.2.2.2.1 hge⟩

theorem outDag_const_val {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i w : Nat} {e : BVExpr w} (hi : i < s.nn) (hw : w ≤ 64)
    (hget : s.ndMap.get? i = some (.bv w e))
    (hfull : ((s.ok0.getD i 0#64 ||| s.ok1.getD i 0#64) &&& mask64 w) = mask64 w) :
    ∀ env, e.eval env = BitVec.ofNat w (s.ok1.getD i 0#64 &&& mask64 w).toNat := by
  have ⟨_, _, hkb⟩ := outDag_bv_info hInv hi hget
  intro env
  rw [ofNat_and_mask64 hw]
  exact kb_is_const hw (hkb env) hfull

theorem outDag_inv_not {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i w : Nat} {e : BVExpr w} (hi : i < s.nn)
    (hget : s.ndMap.get? i = some (.bv w e)) (hop : ndW s.outNd (5 * i) = opNot) :
    let a := ndW s.outNd (5 * i + 2)
    a < i ∧ ∃ ea : BVExpr w, s.ndMap.get? a = some (.bv w ea) ∧
      ∀ env, e.eval env = ~~~(ea.eval env) := by
  obtain ⟨nd, hnd, hdec, _, _⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  have hw_eq := (outDag_bv_info hInv hi hget).2.1
  have hwf := (hInv.nodeWf i hi).2.2.2.2.2.1 ⟨by rw [hop]; decide, by rw [hop]; decide⟩
  refine ⟨hwf.1, ?_⟩
  rw [hop, hw_eq, show opNot = 10 from rfl, decodeNode_10] at hdec
  unfold mkBvUn at hdec
  cases hga : s.ndMap.get? (ndW s.outNd (5 * i + 2)) with
  | none => rw [hga] at hdec; cases hdec
  | some nda =>
    cases nda with
    | bool _ => rw [hga] at hdec; cases hdec
    | bv wa ea =>
      rw [hga] at hdec; dsimp only at hdec
      split at hdec
      · rename_i hwa; subst hwa; cases hdec; exact ⟨ea, rfl, fun _ => rfl⟩
      · cases hdec

theorem outDag_inv_reverse {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i w : Nat} {e : BVExpr w} (hi : i < s.nn)
    (hget : s.ndMap.get? i = some (.bv w e)) (hop : ndW s.outNd (5 * i) = opReverse) :
    let a := ndW s.outNd (5 * i + 2)
    a < i ∧ ∃ ea : BVExpr w, s.ndMap.get? a = some (.bv w ea) ∧
      ∀ env, e.eval env = (ea.eval env).reverse := by
  obtain ⟨nd, hnd, hdec, _, _⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  have hw_eq := (outDag_bv_info hInv hi hget).2.1
  have hwf := (hInv.nodeWf i hi).2.2.2.2.2.1 ⟨by rw [hop]; decide, by rw [hop]; decide⟩
  refine ⟨hwf.1, ?_⟩
  rw [hop, hw_eq, show opReverse = 14 from rfl, decodeNode_14] at hdec
  unfold mkBvUn at hdec
  cases hga : s.ndMap.get? (ndW s.outNd (5 * i + 2)) with
  | none => rw [hga] at hdec; cases hdec
  | some nda =>
    cases nda with
    | bool _ => rw [hga] at hdec; cases hdec
    | bv wa ea =>
      rw [hga] at hdec; dsimp only at hdec
      split at hdec
      · rename_i hwa; subst hwa; cases hdec; exact ⟨ea, rfl, fun _ => rfl⟩
      · cases hdec

theorem outDag_inv_bin {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i w op : Nat} {e : BVExpr w} (hi : i < s.nn)
    (hget : s.ndMap.get? i = some (.bv w e)) (hop : ndW s.outNd (5 * i) = op)
    (hlo : opAnd ≤ op) (hhi : op ≤ opUmod) :
    let a := ndW s.outNd (5 * i + 2)
    let b := ndW s.outNd (5 * i + 3)
    a < i ∧ b < i ∧
    ∃ ea eb : BVExpr w,
      s.ndMap.get? a = some (.bv w ea) ∧ s.ndMap.get? b = some (.bv w eb) ∧
      (op = opAnd → ∀ env, e.eval env = ea.eval env &&& eb.eval env) ∧
      (op = opOr → ∀ env, e.eval env = ea.eval env ||| eb.eval env) ∧
      (op = opXor → ∀ env, e.eval env = ea.eval env ^^^ eb.eval env) ∧
      (op = opAdd → ∀ env, e.eval env = ea.eval env + eb.eval env) ∧
      (op = opMul → ∀ env, e.eval env = ea.eval env * eb.eval env) := by
  obtain ⟨nd, hnd, hdec, _, _⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  have hw_eq := (outDag_bv_info hInv hi hget).2.1
  have hwf := (hInv.nodeWf i hi).2.2.2.2.1 ⟨by rw [hop]; exact hlo, by rw [hop]; exact hhi⟩
  refine ⟨hwf.1, hwf.2.1, ?_⟩
  rw [hop, hw_eq] at hdec
  have hmk : ∀ bop, mkBvBin s.ndMap w (ndW s.outNd (5 * i + 2)) (ndW s.outNd (5 * i + 3)) bop =
      some (.bv w e) →
      ∃ ea eb : BVExpr w, s.ndMap.get? (ndW s.outNd (5 * i + 2)) = some (.bv w ea) ∧
        s.ndMap.get? (ndW s.outNd (5 * i + 3)) = some (.bv w eb) ∧
        e = .bin ea bop eb := by
    intro bop hm; unfold mkBvBin at hm
    cases hga : s.ndMap.get? (ndW s.outNd (5 * i + 2)) with
    | none => rw [hga] at hm; cases hm
    | some nda =>
      cases nda with
      | bool _ => rw [hga] at hm; cases hm
      | bv wa ea =>
        cases hgb : s.ndMap.get? (ndW s.outNd (5 * i + 3)) with
        | none => rw [hga, hgb] at hm; cases hm
        | some ndb =>
          cases ndb with
          | bool _ => rw [hga, hgb] at hm; cases hm
          | bv wb eb =>
            rw [hga, hgb] at hm; dsimp only at hm
            split at hm
            · rename_i hwa; subst hwa
              split at hm
              · rename_i hwb; subst hwb; cases hm
                exact ⟨ea, eb, rfl, rfl, rfl⟩
              · cases hm
            · cases hm
  have hlo' : 3 ≤ op := hlo
  have hhi' : op ≤ 9 := hhi
  have hop_cases : op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 := by omega
  rcases hop_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [decodeNode_3] at hdec; obtain ⟨ea, eb, hga, hgb, rfl⟩ := hmk _ hdec
    exact ⟨ea, eb, hga, hgb, fun _ _ => rfl, (fun h => by cases h), (fun h => by cases h),
      (fun h => by cases h), (fun h => by cases h)⟩
  · rw [decodeNode_4] at hdec; obtain ⟨ea, eb, hga, hgb, rfl⟩ := hmk _ hdec
    exact ⟨ea, eb, hga, hgb, (fun h => by cases h), fun _ _ => rfl, (fun h => by cases h),
      (fun h => by cases h), (fun h => by cases h)⟩
  · rw [decodeNode_5] at hdec; obtain ⟨ea, eb, hga, hgb, rfl⟩ := hmk _ hdec
    exact ⟨ea, eb, hga, hgb, (fun h => by cases h), (fun h => by cases h), fun _ _ => rfl,
      (fun h => by cases h), (fun h => by cases h)⟩
  · rw [decodeNode_6] at hdec; obtain ⟨ea, eb, hga, hgb, rfl⟩ := hmk _ hdec
    exact ⟨ea, eb, hga, hgb, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
      fun _ _ => rfl, (fun h => by cases h)⟩
  · rw [decodeNode_7] at hdec; obtain ⟨ea, eb, hga, hgb, rfl⟩ := hmk _ hdec
    exact ⟨ea, eb, hga, hgb, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
      (fun h => by cases h), fun _ _ => rfl⟩
  · rw [decodeNode_8] at hdec; obtain ⟨ea, eb, hga, hgb, rfl⟩ := hmk _ hdec
    exact ⟨ea, eb, hga, hgb, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
      (fun h => by cases h), (fun h => by cases h)⟩
  · rw [decodeNode_9] at hdec; obtain ⟨ea, eb, hga, hgb, rfl⟩ := hmk _ hdec
    exact ⟨ea, eb, hga, hgb, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
      (fun h => by cases h), (fun h => by cases h)⟩

theorem outDag_inv_extract {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i w : Nat} {e : BVExpr w} (hi : i < s.nn)
    (hget : s.ndMap.get? i = some (.bv w e)) (hop : ndW s.outNd (5 * i) = opExtract) :
    let st := ndW s.outNd (5 * i + 2)
    let b := ndW s.outNd (5 * i + 3)
    b < i ∧ ∃ eb : BVExpr (ndW s.outNd (5 * b + 1)),
      s.ndMap.get? b = some (.bv (ndW s.outNd (5 * b + 1)) eb) ∧
      ∀ env, e.eval env = BitVec.extractLsb' st w (eb.eval env) := by
  obtain ⟨nd, hnd, hdec, _, _⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  have hw_eq := (outDag_bv_info hInv hi hget).2.1
  have hwf := (hInv.nodeWf i hi).2.2.2.1 hop
  refine ⟨hwf.1, ?_⟩
  rw [hop, hw_eq, show opExtract = 2 from rfl, decodeNode_2] at hdec
  match hgb : s.ndMap.get? (ndW s.outNd (5 * i + 3)) with
  | none => rw [hgb] at hdec; cases hdec
  | some (.bool _) => rw [hgb] at hdec; cases hdec
  | some (.bv wb eb) =>
    rw [hgb] at hdec; cases hdec
    have hwb : ndW s.outNd (5 * (ndW s.outNd (5 * i + 3)) + 1) = wb :=
      (outDag_bv_info hInv (Nat.lt_trans hwf.1 hi) hgb).2.1
    rw [hwb]; exact ⟨eb, rfl, fun _ => rfl⟩

theorem outDag_inv_append {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i w : Nat} {e : BVExpr w} (hi : i < s.nn)
    (hget : s.ndMap.get? i = some (.bv w e)) (hop : ndW s.outNd (5 * i) = opAppend) :
    let a := ndW s.outNd (5 * i + 2)
    let b := ndW s.outNd (5 * i + 3)
    let lw := ndW s.outNd (5 * a + 1)
    let rw_ := ndW s.outNd (5 * b + 1)
    a < i ∧ b < i ∧ ∃ (hw : w = lw + rw_) (ea : BVExpr lw) (eb : BVExpr rw_),
      s.ndMap.get? a = some (.bv lw ea) ∧ s.ndMap.get? b = some (.bv rw_ eb) ∧
      ∀ env, e.eval env = hw ▸ (ea.eval env ++ eb.eval env) := by
  obtain ⟨nd, hnd, hdec, _, _⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  have hw_eq := (outDag_bv_info hInv hi hget).2.1
  have hwf := (hInv.nodeWf i hi).2.2.2.2.2.2.1 hop
  refine ⟨hwf.1, hwf.2.1, ?_⟩
  rw [hop, hw_eq, show opAppend = 17 from rfl, decodeNode_17] at hdec
  match hga : s.ndMap.get? (ndW s.outNd (5 * i + 2)),
        hgb : s.ndMap.get? (ndW s.outNd (5 * i + 3)) with
  | some (.bv wa ea), some (.bv wb eb) =>
    rw [hga, hgb] at hdec; dsimp only at hdec
    split at hdec
    · rename_i hsum; cases hdec
      have hwa := (outDag_bv_info hInv (Nat.lt_trans hwf.1 hi) hga).2.1
      have hwb := (outDag_bv_info hInv (Nat.lt_trans hwf.2.1 hi) hgb).2.1
      rw [hwa, hwb]; exact ⟨hsum, ea, eb, rfl, rfl, fun _ => rfl⟩
    · cases hdec
  | none, _ => rw [hga] at hdec; cases hdec
  | some (.bool _), _ => rw [hga] at hdec; cases hdec
  | some (.bv _ _), none => rw [hga, hgb] at hdec; cases hdec
  | some (.bv _ _), some (.bool _) => rw [hga, hgb] at hdec; cases hdec

theorem outDag_inv_bconst {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i : Nat} {e : BVLogicalExpr} (hi : i < s.nn)
    (hget : s.ndMap.get? i = some (.bool e)) (hop : ndW s.outNd (5 * i) = opBConst) :
    ndW s.outNd (5 * i + 2) < 2 ∧
    ∀ env, e.eval env = (ndW s.outNd (5 * i + 2) == 1) := by
  obtain ⟨nd, hnd, hdec, _, _⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  have hw1 := (outDag_bool_info hInv hi hget).2
  have hwf := (hInv.nodeWf i hi).2.2.2.2.2.2.2.2.2.2.2.2.1 hop
  refine ⟨hwf, ?_⟩
  rw [hop, hw1, show opBConst = 25 from rfl, decodeNode_25] at hdec
  have hlt : Nat.blt (ndW s.outNd (5 * i + 2)) 2 = true := by
    simp [Nat.blt_eq]; omega
  rw [hlt] at hdec; simp only [Nat.beq_refl, Bool.true_and] at hdec
  cases hdec; intro env; rfl

theorem outDag_inv_bnot {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i : Nat} {e : BVLogicalExpr} (hi : i < s.nn)
    (hget : s.ndMap.get? i = some (.bool e)) (hop : ndW s.outNd (5 * i) = opBNot) :
    let a := ndW s.outNd (5 * i + 2)
    a < i ∧ ∃ ea : BVLogicalExpr, s.ndMap.get? a = some (.bool ea) ∧
      ∀ env, e.eval env = !(ea.eval env) := by
  obtain ⟨nd, hnd, hdec, _, _⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  have hw1 := (outDag_bool_info hInv hi hget).2
  have hwf := (hInv.nodeWf i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hop
  refine ⟨hwf.1, ?_⟩
  rw [hop, hw1, show opBNot = 26 from rfl, decodeNode_26] at hdec
  dsimp only at hdec
  cases hga : s.ndMap.get? (ndW s.outNd (5 * i + 2)) with
  | none => rw [hga] at hdec; cases hdec
  | some nda =>
    cases nda with
    | bv _ _ => rw [hga] at hdec; cases hdec
    | bool ea =>
      rw [hga] at hdec; cases hdec
      exact ⟨ea, rfl, fun _ => rfl⟩

/-! ## 5. Monotonicity Helpers for `NodeArgsOk`, `readConstNatAux`, & `decodeNode` -/

private theorem nodeArgsOk_mono {inBs : List UInt8} {nc nc' bnd bnd' : Nat}
    {nd nd' : List (BitVec 32)} {op w a b c : Nat}
    (hnc : nc ≤ nc') (hbnd : bnd ≤ bnd')
    (hnd : ∀ i < bnd, ∀ d < 5, nd'.getD (5 * i + d) 0#32 = nd.getD (5 * i + d) 0#32)
    (h : NodeArgsOk inBs nc bnd nd op w a b c) :
    NodeArgsOk inBs nc' bnd' nd' op w a b c := by
  have hW : ∀ i < bnd, ∀ d < 5, ndW nd' (5 * i + d) = ndW nd (5 * i + d) := by
    intro i hi d hd; unfold ndW; rw [hnd i hi d hd]
  have hW0 : ∀ i < bnd, ndW nd' (5 * i) = ndW nd (5 * i) := fun i hi => by
    simpa using hW i hi 0 (by omega)
  have hW1 : ∀ i < bnd, ndW nd' (5 * i + 1) = ndW nd (5 * i + 1) := fun i hi => hW i hi 1 (by omega)
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  refine ⟨h0, h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h9, ?_, ?_, h12, ?_, ?_, ?_⟩
  · intro ho hp; have := h2 ho hp; omega
  · intro ho; obtain ⟨hb, ht⟩ := h3 ho; exact ⟨by omega, by rw [hW0 b hb]; exact ht⟩
  · intro ho; obtain ⟨ha, hb, hta, htb, hwa, hwb⟩ := h4 ho
    exact ⟨by omega, by omega, by rw [hW0 a ha]; exact hta, by rw [hW0 b hb]; exact htb,
      by rw [hW1 a ha]; exact hwa, by rw [hW1 b hb]; exact hwb⟩
  · intro ho; obtain ⟨ha, hta, hwa⟩ := h5 ho
    exact ⟨by omega, by rw [hW0 a ha]; exact hta, by rw [hW1 a ha]; exact hwa⟩
  · intro ho; obtain ⟨ha, hb, hta, htb, hsum⟩ := h6 ho
    exact ⟨by omega, by omega, by rw [hW0 a ha]; exact hta, by rw [hW0 b hb]; exact htb,
      by rw [hW1 a ha, hW1 b hb]; exact hsum⟩
  · intro ho; obtain ⟨ha, hta, hmul⟩ := h7 ho
    exact ⟨by omega, by rw [hW0 a ha]; exact hta, by rw [hW1 a ha]; exact hmul⟩
  · intro ho; obtain ⟨ha, hb, hta, htb, hwa⟩ := h8 ho
    exact ⟨by omega, by omega, by rw [hW0 a ha]; exact hta, by rw [hW0 b hb]; exact htb,
      by rw [hW1 a ha]; exact hwa⟩
  · intro ho; obtain ⟨ha, hb, hta, htb, hwab⟩ := h10 ho
    exact ⟨by omega, by omega, by rw [hW0 a ha]; exact hta, by rw [hW0 b hb]; exact htb,
      by rw [hW1 a ha, hW1 b hb]; exact hwab⟩
  · intro ho; obtain ⟨ha, hta⟩ := h11 ho; exact ⟨by omega, by rw [hW0 a ha]; exact hta⟩
  · intro ho; obtain ⟨ha, hta⟩ := h13 ho; exact ⟨by omega, by rw [hW0 a ha]; exact hta⟩
  · intro ho; obtain ⟨ha, hb, hta, htb⟩ := h14 ho
    exact ⟨by omega, by omega, by rw [hW0 a ha]; exact hta, by rw [hW0 b hb]; exact htb⟩
  · intro ho; obtain ⟨ha, hb, hc, hta, htb, htc⟩ := h15 ho
    exact ⟨by omega, by omega, by omega, by rw [hW0 a ha]; exact hta,
      by rw [hW0 b hb]; exact htb, by rw [hW0 c hc]; exact htc⟩

private theorem readConstNatAux_congr {c1 c2 : BinTree Nat} {base : Nat} :
    ∀ nw acc, (∀ k < nw, c2.get? (base + k) = c1.get? (base + k)) →
      readConstNatAux c2 base nw acc = readConstNatAux c1 base nw acc
  | 0, _, _ => rfl
  | k + 1, acc, h => by
    unfold readConstNatAux
    rw [h k (Nat.lt_succ_self k)]
    cases c1.get? (base + k) with
    | none => rfl
    | some w => exact readConstNatAux_congr k _ (fun j hj => h j (Nat.lt_succ_of_lt hj))

private theorem decodeNode_congr {vars : BinTree VarEntry} {c1 c2 : BinTree Nat}
    {n1 n2 : BinTree ProgNode} {inBs : List UInt8} {nc bnd : Nat} {nd : List (BitVec 32)}
    {op w a b c : Nat}
    (hwf : NodeArgsOk inBs nc bnd nd op w a b c)
    (hcw : ∀ j < nc, c2.get? j = c1.get? j)
    (hnd : ∀ i < bnd, n2.get? i = n1.get? i) :
    decodeNode vars c2 n2 op w a b c = decodeNode vars c1 n1 op w a b c := by
  have hlt32 := hwf.1
  have hmkBin : ∀ bop, opAnd ≤ op → op ≤ opUmod →
      mkBvBin n2 w a b bop = mkBvBin n1 w a b bop := by
    intro bop h1 h2; have ⟨ha, hb, _⟩ := hwf.2.2.2.2.1 ⟨h1, h2⟩
    unfold mkBvBin; rw [hnd a ha, hnd b hb]
  have hmkUn : ∀ uop, opNot ≤ op → op ≤ opCpop →
      mkBvUn n2 w a uop = mkBvUn n1 w a uop := by
    intro uop h1 h2; have ⟨ha, _⟩ := hwf.2.2.2.2.2.1 ⟨h1, h2⟩
    unfold mkBvUn; rw [hnd a ha]
  have hmkPred : ∀ pred, opEq ≤ op → op ≤ opUlt →
      mkPredBin n2 w a b pred = mkPredBin n1 w a b pred := by
    intro pred h1 h2; have ⟨ha, hb, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.1 ⟨h1, h2⟩
    unfold mkPredBin; rw [hnd a ha, hnd b hb]
  have hmkGate : ∀ g, opGateAnd ≤ op → op ≤ opGateOr →
      mkGateNode n2 w a b g = mkGateNode n1 w a b g := by
    intro g h1 h2; have ⟨ha, hb, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨h1, h2⟩
    unfold mkGateNode; rw [hnd a ha, hnd b hb]
  have hop_cases : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨
      op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨
      op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨
      op = 24 ∨ op = 25 ∨ op = 26 ∨ op = 27 ∨ op = 28 ∨ op = 29 ∨ op = 30 ∨ op = 31 := by omega
  rcases hop_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rw [decodeNode_1, decodeNode_1]
    by_cases hnw : (w + 31) / 32 > 0
    · have ⟨ha, hle⟩ := hwf.2.2.1 rfl hnw
      rw [readConstNatAux_congr ((w + 31) / 32) 0 (fun k hk => hcw (a + k) (by omega))]
    · have hz : (w + 31) / 32 = 0 := by omega
      simp [hz, readConstNatAux]
  · rw [decodeNode_2, decodeNode_2, hnd b (hwf.2.2.2.1 rfl).1]
  · rw [decodeNode_3, decodeNode_3]; exact hmkBin .and (by decide) (by decide)
  · rw [decodeNode_4, decodeNode_4]; exact hmkBin .or (by decide) (by decide)
  · rw [decodeNode_5, decodeNode_5]; exact hmkBin .xor (by decide) (by decide)
  · rw [decodeNode_6, decodeNode_6]; exact hmkBin .add (by decide) (by decide)
  · rw [decodeNode_7, decodeNode_7]; exact hmkBin .mul (by decide) (by decide)
  · rw [decodeNode_8, decodeNode_8]; exact hmkBin .udiv (by decide) (by decide)
  · rw [decodeNode_9, decodeNode_9]; exact hmkBin .umod (by decide) (by decide)
  · rw [decodeNode_10, decodeNode_10]; exact hmkUn .not (by decide) (by decide)
  · rw [decodeNode_11, decodeNode_11]; exact hmkUn (.rotateLeft b) (by decide) (by decide)
  · rw [decodeNode_12, decodeNode_12]; exact hmkUn (.rotateRight b) (by decide) (by decide)
  · rw [decodeNode_13, decodeNode_13]
    exact hmkUn (.arithShiftRightConst b) (by decide) (by decide)
  · rw [decodeNode_14, decodeNode_14]; exact hmkUn .reverse (by decide) (by decide)
  · rw [decodeNode_15, decodeNode_15]; exact hmkUn .clz (by decide) (by decide)
  · rw [decodeNode_16, decodeNode_16]; exact hmkUn .cpop (by decide) (by decide)
  · rw [decodeNode_17, decodeNode_17]
    have ⟨ha, hb, _⟩ := hwf.2.2.2.2.2.2.1 rfl; rw [hnd a ha, hnd b hb]
  · rw [decodeNode_18, decodeNode_18]
    have ⟨ha, _⟩ := hwf.2.2.2.2.2.2.2.1 rfl; rw [hnd a ha]
  · rw [decodeNode_19, decodeNode_19]
    have ⟨ha, hb, _⟩ := hwf.2.2.2.2.2.2.2.2.1 ⟨by decide, by decide⟩; rw [hnd a ha, hnd b hb]
  · rw [decodeNode_20, decodeNode_20]
    have ⟨ha, hb, _⟩ := hwf.2.2.2.2.2.2.2.2.1 ⟨by decide, by decide⟩; rw [hnd a ha, hnd b hb]
  · rw [decodeNode_21, decodeNode_21]
    have ⟨ha, hb, _⟩ := hwf.2.2.2.2.2.2.2.2.1 ⟨by decide, by decide⟩; rw [hnd a ha, hnd b hb]
  · rw [decodeNode_22, decodeNode_22]; exact hmkPred .eq (by decide) (by decide)
  · rw [decodeNode_23, decodeNode_23]; exact hmkPred .ult (by decide) (by decide)
  · rw [decodeNode_24, decodeNode_24]
    have ⟨ha, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.1 rfl; rw [hnd a ha]
  · rfl
  · rw [decodeNode_26, decodeNode_26]
    have ⟨ha, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl; rw [hnd a ha]
  · rw [decodeNode_27, decodeNode_27]; exact hmkGate .and (by decide) (by decide)
  · rw [decodeNode_28, decodeNode_28]; exact hmkGate .xor (by decide) (by decide)
  · rw [decodeNode_29, decodeNode_29]; exact hmkGate .beq (by decide) (by decide)
  · rw [decodeNode_30, decodeNode_30]; exact hmkGate .or (by decide) (by decide)
  · rw [decodeNode_31, decodeNode_31]
    have ⟨ha, hb, hc, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl
    rw [hnd a ha, hnd b hb, hnd c hc]

private theorem decodeNode_sort {vars : BinTree VarEntry} {cw : BinTree Nat}
    {nm : BinTree ProgNode} {op w a b c : Nat} {nd : ProgNode}
    (hlt32 : op < 32) (hdec : decodeNode vars cw nm op w a b c = some nd) :
    (op < opEq → ∃ e, nd = .bv w e) ∧ (opEq ≤ op → ∃ e, nd = .bool e) := by
  have hbin : ∀ bop, mkBvBin nm w a b bop = some nd → ∃ e, nd = .bv w e := by
    intro bop h; unfold mkBvBin at h
    cases h1 : nm.get? a with
    | none => rw [h1] at h; cases h
    | some x => cases x with
      | bool _ => rw [h1] at h; cases h
      | bv lx ex => cases h2 : nm.get? b with
        | none => rw [h1, h2] at h; cases h
        | some y => cases y with
          | bool _ => rw [h1, h2] at h; cases h
          | bv ly ey =>
            rw [h1, h2] at h; dsimp only at h
            split at h
            · split at h
              · cases h; exact ⟨_, rfl⟩
              · cases h
            · cases h
  have hun : ∀ uop, mkBvUn nm w a uop = some nd → ∃ e, nd = .bv w e := by
    intro uop h; unfold mkBvUn at h
    cases h1 : nm.get? a with
    | none => rw [h1] at h; cases h
    | some x => cases x with
      | bool _ => rw [h1] at h; cases h
      | bv lx ex =>
        rw [h1] at h; dsimp only at h; split at h
        · cases h; exact ⟨_, rfl⟩
        · cases h
  have hpred : ∀ p, mkPredBin nm w a b p = some nd → ∃ e, nd = .bool e := by
    intro p h; unfold mkPredBin at h
    cases h1 : Nat.beq w 1 with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h; dsimp only at h
      cases h2 : nm.get? a with
      | none => rw [h2] at h; cases h
      | some x => cases x with
        | bool _ => rw [h2] at h; cases h
        | bv lx ex => cases h3 : nm.get? b with
          | none => rw [h2, h3] at h; cases h
          | some y => cases y with
            | bool _ => rw [h2, h3] at h; cases h
            | bv ly ey =>
              rw [h2, h3] at h; dsimp only at h; split at h
              · cases h; exact ⟨_, rfl⟩
              · cases h
  have hgate : ∀ g, mkGateNode nm w a b g = some nd → ∃ e, nd = .bool e := by
    intro g h; unfold mkGateNode at h
    cases h1 : Nat.beq w 1 with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h; dsimp only at h
      cases h2 : nm.get? a with
      | none => rw [h2] at h; cases h
      | some x => cases x with
        | bv _ _ => rw [h2] at h; cases h
        | bool ex => cases h3 : nm.get? b with
          | none => rw [h2, h3] at h; cases h
          | some y => cases y with
            | bv _ _ => rw [h2, h3] at h; cases h
            | bool ey => rw [h2, h3] at h; cases h; exact ⟨_, rfl⟩
  have hop_cases : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨
      op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨
      op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨
      op = 24 ∨ op = 25 ∨ op = 26 ∨ op = 27 ∨ op = 28 ∨ op = 29 ∨ op = 30 ∨ op = 31 := by omega
  rcases hop_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [decodeNode_0] at hdec; refine ⟨fun _ => ?_, fun h => by unfold opEq at h; omega⟩
    cases h1 : vars.get? a with
    | none => rw [h1] at hdec; cases hdec
    | some ve =>
      rw [h1] at hdec; dsimp only at hdec
      cases h2 : Nat.beq ve.width w <;> rw [h2] at hdec <;> cases hdec; exact ⟨_, rfl⟩
  · rw [decodeNode_1] at hdec; refine ⟨fun _ => ?_, fun h => by unfold opEq at h; omega⟩
    cases h1 : readConstNatAux cw a ((w + 31) / 32) 0 with
    | none => rw [h1] at hdec; cases hdec
    | some val => rw [h1] at hdec; cases hdec; exact ⟨_, rfl⟩
  · rw [decodeNode_2] at hdec; refine ⟨fun _ => ?_, fun h => by unfold opEq at h; omega⟩
    cases h1 : nm.get? b with
    | none => rw [h1] at hdec; cases hdec
    | some x => cases x with
      | bool _ => rw [h1] at hdec; cases hdec
      | bv _ ex => rw [h1] at hdec; cases hdec; exact ⟨_, rfl⟩
  · exact ⟨fun _ => hbin .and (by rwa [decodeNode_3] at hdec), fun h => by unfold opEq at h; omega⟩
  · exact ⟨fun _ => hbin .or (by rwa [decodeNode_4] at hdec), fun h => by unfold opEq at h; omega⟩
  · exact ⟨fun _ => hbin .xor (by rwa [decodeNode_5] at hdec), fun h => by unfold opEq at h; omega⟩
  · exact ⟨fun _ => hbin .add (by rwa [decodeNode_6] at hdec), fun h => by unfold opEq at h; omega⟩
  · exact ⟨fun _ => hbin .mul (by rwa [decodeNode_7] at hdec), fun h => by unfold opEq at h; omega⟩
  · exact ⟨fun _ => hbin .udiv (by rwa [decodeNode_8] at hdec), fun h => by unfold opEq at h; omega⟩
  · exact ⟨fun _ => hbin .umod (by rwa [decodeNode_9] at hdec), fun h => by unfold opEq at h; omega⟩
  · exact ⟨fun _ => hun .not (by rwa [decodeNode_10] at hdec), fun h => by unfold opEq at h; omega⟩
  · exact ⟨fun _ => hun (.rotateLeft b) (by rwa [decodeNode_11] at hdec),
      fun h => by unfold opEq at h; omega⟩
  · exact ⟨fun _ => hun (.rotateRight b) (by rwa [decodeNode_12] at hdec),
      fun h => by unfold opEq at h; omega⟩
  · exact ⟨fun _ => hun (.arithShiftRightConst b) (by rwa [decodeNode_13] at hdec),
      fun h => by unfold opEq at h; omega⟩
  · exact ⟨fun _ => hun .reverse (by rwa [decodeNode_14] at hdec),
      fun h => by unfold opEq at h; omega⟩
  · exact ⟨fun _ => hun .clz (by rwa [decodeNode_15] at hdec), fun h => by unfold opEq at h; omega⟩
  · exact ⟨fun _ => hun .cpop (by rwa [decodeNode_16] at hdec), fun h => by unfold opEq at h; omega⟩
  · rw [decodeNode_17] at hdec; refine ⟨fun _ => ?_, fun h => by unfold opEq at h; omega⟩
    cases h1 : nm.get? a with
    | none => rw [h1] at hdec; cases hdec
    | some x => cases x with
      | bool _ => rw [h1] at hdec; cases hdec
      | bv _ ex => cases h2 : nm.get? b with
        | none => rw [h1, h2] at hdec; cases hdec
        | some y => cases y with
          | bool _ => rw [h1, h2] at hdec; cases hdec
          | bv _ ey =>
            rw [h1, h2] at hdec; dsimp only at hdec; split at hdec
            · cases hdec; exact ⟨_, rfl⟩
            · cases hdec
  · rw [decodeNode_18] at hdec; refine ⟨fun _ => ?_, fun h => by unfold opEq at h; omega⟩
    cases h1 : nm.get? a with
    | none => rw [h1] at hdec; cases hdec
    | some x => cases x with
      | bool _ => rw [h1] at hdec; cases hdec
      | bv _ ex =>
        rw [h1] at hdec; dsimp only at hdec; split at hdec
        · cases hdec; exact ⟨_, rfl⟩
        · cases hdec
  · rw [decodeNode_19] at hdec; refine ⟨fun _ => ?_, fun h => by unfold opEq at h; omega⟩
    cases h1 : nm.get? a with
    | none => rw [h1] at hdec; cases hdec
    | some x => cases x with
      | bool _ => rw [h1] at hdec; cases hdec
      | bv _ ex => cases h2 : nm.get? b with
        | none => rw [h1, h2] at hdec; cases hdec
        | some y => cases y with
          | bool _ => rw [h1, h2] at hdec; cases hdec
          | bv _ ey =>
            rw [h1, h2] at hdec; dsimp only at hdec; split at hdec
            · cases hdec; exact ⟨_, rfl⟩
            · cases hdec
  · rw [decodeNode_20] at hdec; refine ⟨fun _ => ?_, fun h => by unfold opEq at h; omega⟩
    cases h1 : nm.get? a with
    | none => rw [h1] at hdec; cases hdec
    | some x => cases x with
      | bool _ => rw [h1] at hdec; cases hdec
      | bv _ ex => cases h2 : nm.get? b with
        | none => rw [h1, h2] at hdec; cases hdec
        | some y => cases y with
          | bool _ => rw [h1, h2] at hdec; cases hdec
          | bv _ ey =>
            rw [h1, h2] at hdec; dsimp only at hdec; split at hdec
            · cases hdec; exact ⟨_, rfl⟩
            · cases hdec
  · rw [decodeNode_21] at hdec; refine ⟨fun _ => ?_, fun h => by unfold opEq at h; omega⟩
    cases h1 : nm.get? a with
    | none => rw [h1] at hdec; cases hdec
    | some x => cases x with
      | bool _ => rw [h1] at hdec; cases hdec
      | bv _ ex => cases h2 : nm.get? b with
        | none => rw [h1, h2] at hdec; cases hdec
        | some y => cases y with
          | bool _ => rw [h1, h2] at hdec; cases hdec
          | bv _ ey =>
            rw [h1, h2] at hdec; dsimp only at hdec; split at hdec
            · cases hdec; exact ⟨_, rfl⟩
            · cases hdec
  · exact ⟨fun h => by unfold opEq at h; omega, fun _ => hpred .eq (by rwa [decodeNode_22] at hdec)⟩
  · exact ⟨fun h => by unfold opEq at h; omega,
      fun _ => hpred .ult (by rwa [decodeNode_23] at hdec)⟩
  · rw [decodeNode_24] at hdec; refine ⟨fun h => by unfold opEq at h; omega, fun _ => ?_⟩
    cases h1 : Nat.beq w 1 with
    | false => rw [h1] at hdec; cases hdec
    | true =>
      rw [h1] at hdec; dsimp only at hdec
      cases h2 : nm.get? a with
      | none => rw [h2] at hdec; cases hdec
      | some x => cases x with
        | bool _ => rw [h2] at hdec; cases hdec
        | bv _ ex => rw [h2] at hdec; cases hdec; exact ⟨_, rfl⟩
  · rw [decodeNode_25] at hdec; refine ⟨fun h => by unfold opEq at h; omega, fun _ => ?_⟩
    cases h1 : (Nat.beq w 1 && Nat.blt a 2) with
    | false => rw [h1] at hdec; cases hdec
    | true => rw [h1] at hdec; cases hdec; exact ⟨_, rfl⟩
  · rw [decodeNode_26] at hdec; refine ⟨fun h => by unfold opEq at h; omega, fun _ => ?_⟩
    cases h1 : Nat.beq w 1 with
    | false => rw [h1] at hdec; cases hdec
    | true =>
      rw [h1] at hdec; dsimp only at hdec
      cases h2 : nm.get? a with
      | none => rw [h2] at hdec; cases hdec
      | some x => cases x with
        | bv _ _ => rw [h2] at hdec; cases hdec
        | bool ex => rw [h2] at hdec; cases hdec; exact ⟨_, rfl⟩
  · exact ⟨fun h => by unfold opEq at h; omega,
      fun _ => hgate .and (by rwa [decodeNode_27] at hdec)⟩
  · exact ⟨fun h => by unfold opEq at h; omega,
      fun _ => hgate .xor (by rwa [decodeNode_28] at hdec)⟩
  · exact ⟨fun h => by unfold opEq at h; omega,
      fun _ => hgate .beq (by rwa [decodeNode_29] at hdec)⟩
  · exact ⟨fun h => by unfold opEq at h; omega,
      fun _ => hgate .or (by rwa [decodeNode_30] at hdec)⟩
  · rw [decodeNode_31] at hdec; refine ⟨fun h => by unfold opEq at h; omega, fun _ => ?_⟩
    cases h1 : Nat.beq w 1 with
    | false => rw [h1] at hdec; cases hdec
    | true =>
      rw [h1] at hdec; dsimp only at hdec
      cases h2 : nm.get? a with
      | none => rw [h2] at hdec; cases hdec
      | some x => cases x with
        | bv _ _ => rw [h2] at hdec; cases hdec
        | bool ex => cases h3 : nm.get? b with
          | none => rw [h2, h3] at hdec; cases hdec
          | some y => cases y with
            | bv _ _ => rw [h2, h3] at hdec; cases hdec
            | bool ey => cases h4 : nm.get? c with
              | none => rw [h2, h3, h4] at hdec; cases hdec
              | some z => cases z with
                | bv _ _ => rw [h2, h3, h4] at hdec; cases hdec
                | bool ez => rw [h2, h3, h4] at hdec; cases hdec; exact ⟨_, rfl⟩

private theorem kb_join_sound {w : Nat} {k0a k1a k0b k1b : BitVec 64} {v : BitVec w}
    (ha : KnownBitsSound w k0a k1a v) (hb : KnownBitsSound w k0b k1b v) :
    KnownBitsSound w ((k0a ||| k0b) &&& mask64 w) ((k1a ||| k1b) &&& mask64 w) v := by
  intro hw j hj
  have ⟨ha0, ha1⟩ := ha hw j hj
  have ⟨hb0, hb1⟩ := hb hw j hj
  have hj64 : j < 64 := by omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hj, hj64, and_self,
    decide_true, Bool.and_true, Bool.or_eq_true]
  exact ⟨fun h => h.elim ha0 hb0, fun h => h.elim ha1 hb1⟩

private theorem list_getD_set_eq {α : Type} (xs : List α) (i : Nat) (v d : α)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

private theorem list_getD_set_ne {α : Type} (xs : List α) (i j : Nat) (v d : α)
    (hne : j ≠ i) : (xs.set i v).getD j d = xs.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]

private theorem list_getElem_eq_getD {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (d : α) : xs[i]'hi = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem bv_not_add_one_eq_neg {w : Nat} (x : BitVec w) : ~~~x + 1#w = -x := by
  cases w with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
    apply BitVec.eq_of_toNat_eq
    have hlt : x.toNat < 2 ^ (k + 1) := x.isLt
    have hge2 : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
    have h1 : (1#(k + 1)).toNat = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ (k + 1))]
    rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_neg, h1]
    have hsub : 2 ^ (k + 1) - 1 - x.toNat + 1 = 2 ^ (k + 1) - x.toNat := by omega
    rw [hsub]

private theorem bv64_mul4_div4 (x : BitVec 64) (hx : 4 * x.toNat < 2 ^ 64) :
    (x * 4#64).toNat / 4 = x.toNat := by
  rw [BitVec.toNat_mul]; have h4 : (4#64).toNat = 4 := rfl
  rw [h4, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_mul8_div8 (x : BitVec 64) (hx : 8 * x.toNat < 2 ^ 64) :
    (x * 8#64).toNat / 8 = x.toNat := by
  rw [BitVec.toNat_mul]; have h8 : (8#64).toNat = 8 := rfl
  rw [h8, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_mul4_mod4 (x : BitVec 64) (hx : 4 * x.toNat < 2 ^ 64) :
    (x * 4#64).toNat % 4 = 0 := by
  rw [BitVec.toNat_mul]; have h4 : (4#64).toNat = 4 := rfl
  rw [h4, Nat.mod_eq_of_lt (show x.toNat * 4 < 2 ^ 64 by omega)]; omega

private theorem bv64_mul8_mod8 (x : BitVec 64) (hx : 8 * x.toNat < 2 ^ 64) :
    (x * 8#64).toNat % 8 = 0 := by
  rw [BitVec.toNat_mul]; have h8 : (8#64).toNat = 8 := rfl
  rw [h8, Nat.mod_eq_of_lt (show x.toNat * 8 < 2 ^ 64 by omega)]; omega

/-! ## 6. WP Proofs for the `6` Output DAG Builders -/

public theorem rw_is_const_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwIsConstSpec xs m Q X → Func.wp Γ rw_is_const_body xs m Q X := by
  rintro ⟨stPtr, idx, w, ⟨⟩⟩ mem Q X ⟨cfg, s, R, rfl, hCfg, hInv, hm, hidx, hQ⟩
  unfold Func.wp rw_is_const_body
  have hnnLe := hInv.nnLe
  have hok0Len : idx.toNat < s.ok0.length := by rw [hInv.ok0Len]; omega
  have hok1Len : idx.toNat < s.ok1.length := by rw [hInv.ok1Len]; omega
  sym =>
    fsteps_nogrp
    · ftactic => intro h; cases h
    · ftactic =>
        have hw64 : w.toNat ≤ 64 := by bv_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp only [rwMask64Spec]
        unfold RwMem rwStWords at hm
        have hi64 : (BitVec.setWidth 64 idx).toNat = idx.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps_nogrp
          ftactic =>
            intro heq; refine ⟨hw64, ?_⟩
            simp only [beq_iff_eq] at heq
            simpa [hi64, list_getElem_eq_getD s.ok0 hok0Len 0#64,
              list_getElem_eq_getD s.ok1 hok1Len 0#64] using heq

private structure EmitRawCtx (cfg : RwCfg) (s : RwState) (op w a b c : BitVec 32)
    (ndVal : ProgNode) (R : Mem 64 → Prop) (Q : Post [i32]) where
  hCfg : RwCfgWf cfg
  hInv : OutDagInv cfg s
  hwf  : NodeArgsOk cfg.inBs s.nc s.nn s.outNd op.toNat w.toNat a.toNat b.toNat c.toNat
  hdec : decodeNode cfg.vars s.cwMap s.ndMap op.toNat w.toNat a.toNat b.toNat c.toNat = some ndVal
  hQ   : ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
    OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
    (res ≠ rwErr → res.toNat < s'.nn ∧ s'.ndMap.get? res.toNat = some ndVal) →
    Q (res, ()) mem'

private theorem outDagInv_append_node {cfg : RwCfg} {s : RwState}
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s) (hroom : s.nn < cfg.ndCap)
    {op w a b c : BitVec 32} {ndVal : ProgNode} {slot : Nat} (_hslot : slot < 4096)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd op.toNat w.toNat a.toNat b.toNat c.toNat)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap op.toNat w.toNat a.toNat b.toNat c.toNat =
      some ndVal) :
    let outNd' := ((((s.outNd.set (5 * s.nn) op).set (5 * s.nn + 1) w).set (5 * s.nn + 2) a).set
      (5 * s.nn + 3) b).set (5 * s.nn + 4) c
    let s' : RwState := {
      nc := s.nc, nn := s.nn + 1, outCw := s.outCw, outNd := outNd',
      ok0 := s.ok0.set s.nn 0#64, ok1 := s.ok1.set s.nn 0#64,
      ht := s.ht.set slot (BitVec.ofNat 32 (s.nn + 1)),
      cwMap := s.cwMap, ndMap := s.ndMap.insert s.nn ndVal }
    OutDagInv cfg s' ∧ OutDagExt s s' ∧ s'.ndMap.get? s.nn = some ndVal := by
  intro outNd' s'
  have hndCapLt := hCfg.ndCapLt
  have hnn_u32 : s.nn < u32Bound := by unfold u32Bound; omega
  have hndLen := hInv.outNdLen
  have hndEqOld : ∀ i < s.nn, ∀ d < 5,
      outNd'.getD (5 * i + d) 0#32 = s.outNd.getD (5 * i + d) 0#32 := by
    intro i hi d hd
    simp only [outNd']
    rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
      list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
      list_getD_set_ne _ _ _ _ _ (by omega)]
  have hndNew0 : outNd'.getD (5 * s.nn) 0#32 = op := by
    simp only [outNd']
    rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
      list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
      list_getD_set_eq _ _ _ _ (by omega)]
  have hndNew1 : outNd'.getD (5 * s.nn + 1) 0#32 = w := by
    simp only [outNd']
    rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
      list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ (by simp; omega)]
  have hndNew2 : outNd'.getD (5 * s.nn + 2) 0#32 = a := by
    simp only [outNd']
    rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
      list_getD_set_eq _ _ _ _ (by simp; omega)]
  have hndNew3 : outNd'.getD (5 * s.nn + 3) 0#32 = b := by
    simp only [outNd']
    rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ (by simp; omega)]
  have hndNew4 : outNd'.getD (5 * s.nn + 4) 0#32 = c := by
    simp only [outNd']; exact list_getD_set_eq _ _ _ _ (by simp; omega)
  have hnmSame : s'.ndMap.get? s.nn = some ndVal :=
    radixTree_get?_insert_same s.ndMap ndVal hnn_u32
  have hnmOld : ∀ i < s.nn, s'.ndMap.get? i = s.ndMap.get? i := fun i hi =>
    radixTree_get?_insert_ne s.ndMap ndVal hnn_u32 (by unfold u32Bound; omega) (by omega)
  have hExt : OutDagExt s s' :=
    ⟨Nat.le_refl _, by dsimp only [s']; omega, fun _ _ => ⟨rfl, rfl⟩,
      fun i hi => ⟨hndEqOld i hi, hnmOld i hi⟩⟩
  refine ⟨?_, hExt, hnmSame⟩
  refine ⟨hInv.ncLe, by dsimp only [s']; omega, hInv.outCwLen, by simp [s', outNd', hndLen],
    by simp [s', hInv.ok0Len], by simp [s', hInv.ok1Len], by simp [s', hInv.htLen],
    hInv.cwGet, ?_, ?_⟩
  · intro i hi
    dsimp only [s'] at hi ⊢
    by_cases hlt : i < s.nn
    · have hw0 : ndW outNd' (5 * i) = ndW s.outNd (5 * i) := by
        unfold ndW; simpa using congrArg BitVec.toNat (hndEqOld i hlt 0 (by omega))
      have hw1 : ndW outNd' (5 * i + 1) = ndW s.outNd (5 * i + 1) := by
        unfold ndW; exact congrArg BitVec.toNat (hndEqOld i hlt 1 (by omega))
      have hw2 : ndW outNd' (5 * i + 2) = ndW s.outNd (5 * i + 2) := by
        unfold ndW; exact congrArg BitVec.toNat (hndEqOld i hlt 2 (by omega))
      have hw3 : ndW outNd' (5 * i + 3) = ndW s.outNd (5 * i + 3) := by
        unfold ndW; exact congrArg BitVec.toNat (hndEqOld i hlt 3 (by omega))
      have hw4 : ndW outNd' (5 * i + 4) = ndW s.outNd (5 * i + 4) := by
        unfold ndW; exact congrArg BitVec.toNat (hndEqOld i hlt 4 (by omega))
      rw [hw0, hw1, hw2, hw3, hw4]
      exact nodeArgsOk_mono (Nat.le_refl _) (Nat.le_refl _)
        (fun j hj => hndEqOld j (Nat.lt_trans hj hlt)) (hInv.nodeWf i hlt)
    · have hieq : i = s.nn := by omega
      subst hieq
      unfold ndW; rw [hndNew0, hndNew1, hndNew2, hndNew3, hndNew4]
      exact nodeArgsOk_mono (Nat.le_refl _) (Nat.le_refl _) hndEqOld hwf
  · intro i hi
    dsimp only [s'] at hi ⊢
    by_cases hlt : i < s.nn
    · obtain ⟨nd, hnd, hdec_i, hbv_i, hbl_i⟩ := hInv.nodeDec i hlt
      have hw0 : ndW outNd' (5 * i) = ndW s.outNd (5 * i) := by
        unfold ndW; simpa using congrArg BitVec.toNat (hndEqOld i hlt 0 (by omega))
      have hw1 : ndW outNd' (5 * i + 1) = ndW s.outNd (5 * i + 1) := by
        unfold ndW; exact congrArg BitVec.toNat (hndEqOld i hlt 1 (by omega))
      have hw2 : ndW outNd' (5 * i + 2) = ndW s.outNd (5 * i + 2) := by
        unfold ndW; exact congrArg BitVec.toNat (hndEqOld i hlt 2 (by omega))
      have hw3 : ndW outNd' (5 * i + 3) = ndW s.outNd (5 * i + 3) := by
        unfold ndW; exact congrArg BitVec.toNat (hndEqOld i hlt 3 (by omega))
      have hw4 : ndW outNd' (5 * i + 4) = ndW s.outNd (5 * i + 4) := by
        unfold ndW; exact congrArg BitVec.toNat (hndEqOld i hlt 4 (by omega))
      refine ⟨nd, by rw [hnmOld i hlt]; exact hnd, ?_, ?_, ?_⟩
      · rw [hw0, hw1, hw2, hw3, hw4]
        rw [decodeNode_congr (hInv.nodeWf i hlt) (fun _ _ => rfl)
          (fun j hj => hnmOld j (Nat.lt_trans hj hlt))]
        exact hdec_i
      · intro hltOp
        rw [hw0] at hltOp
        obtain ⟨e, he, hkb⟩ := hbv_i hltOp
        rw [hw1]
        refine ⟨e, he, fun env => ?_⟩
        rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega)]
        exact hkb env
      · intro hgeOp; rw [hw0] at hgeOp; exact hbl_i hgeOp
    · have hieq : i = s.nn := by omega
      subst hieq
      have hsort := decodeNode_sort hwf.1 hdec
      have hw0 : ndW outNd' (5 * s.nn) = op.toNat := by unfold ndW; rw [hndNew0]
      have hw1 : ndW outNd' (5 * s.nn + 1) = w.toNat := by unfold ndW; rw [hndNew1]
      have hw2 : ndW outNd' (5 * s.nn + 2) = a.toNat := by unfold ndW; rw [hndNew2]
      have hw3 : ndW outNd' (5 * s.nn + 3) = b.toNat := by unfold ndW; rw [hndNew3]
      have hw4 : ndW outNd' (5 * s.nn + 4) = c.toNat := by unfold ndW; rw [hndNew4]
      refine ⟨ndVal, hnmSame, ?_, ?_, ?_⟩
      · rw [hw0, hw1, hw2, hw3, hw4]
        rw [decodeNode_congr hwf (fun _ _ => rfl) hnmOld]; exact hdec
      · intro hltOp
        rw [hw0] at hltOp
        obtain ⟨e, he⟩ := hsort.1 hltOp
        rw [hw1]
        refine ⟨e, he, fun env => ?_⟩
        rw [list_getD_set_eq _ _ _ _ (by rw [hInv.ok0Len]; omega),
          list_getD_set_eq _ _ _ _ (by rw [hInv.ok1Len]; omega)]
        exact kb_top _ _
      · intro hgeOp; rw [hw0] at hgeOp; exact hsort.2 hgeOp

public theorem rw_emit_raw_wp (Γ : Env) :
    ∀ xs m Q X, rwEmitRawSpec xs m Q X → Func.wp Γ rw_emit_raw_body xs m Q X := by
  rintro ⟨stPtr, op, w, a, b, c, ⟨⟩⟩ mem Q X ⟨cfg, s, ndVal, R, rfl, hCfg, hInv, hm, hwf, hdec, hQ⟩
  unfold Func.wp rw_emit_raw_body
  have hndCapLt := hCfg.ndCapLt
  have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen
  have hok0Len := hInv.ok0Len
  have hok1Len := hInv.ok1Len
  have hhtLen := hInv.htLen
  have hnn64 : (BitVec.ofNat 64 s.nn).toNat = s.nn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap64 : (BitVec.ofNat 64 cfg.ndCap).toNat = cfg.ndCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hslot_lt : ∀ hv : BitVec 64, (hv &&& 4095#64).toNat < 4096 := by
    intro hv; rw [BitVec.toNat_and]
    have h4095 : (4095#64).toNat = 4095 := rfl
    rw [h4095]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hslot_div4 : ∀ hv : BitVec 64, ((hv &&& 4095#64) * 4#64).toNat / 4 < 4096 := fun hv => by
    have h := hslot_lt hv; rw [bv64_mul4_div4 _ (by omega)]; exact h
  have hslot_mod4 : ∀ hv : BitVec 64, ((hv &&& 4095#64) * 4#64).toNat % 4 = 0 := fun hv => by
    have h := hslot_lt hv; rw [BitVec.toNat_mul]; have h4 : (4#64).toNat = 4 := rfl
    rw [h4, Nat.mod_eq_of_lt (show (hv &&& 4095#64).toNat * 4 < 2 ^ 64 by omega)]; omega
  have hBox : EmitRawCtx cfg s op w a b c ndVal R Q := ⟨hCfg, hInv, hwf, hdec, hQ⟩
  clear hCfg hInv hwf hdec hQ
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (ts := [i64]) (fun slot : BitVec 64 => (slot, ()))
        (fun slot mJ => mJ = mem ∧ slot.toNat < 4096) ?_ ?_
      · intro _J slot mJ ⟨rfl, hslot⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              rcases hBox with ⟨hCfg, hInv, _, _, hQ⟩
              exact hQ rwErr s mJ hInv (OutDagExt.refl s) hm (fun h => (h rfl).elim)
          · ftactic =>
              have hroom : s.nn < cfg.ndCap := by
                have hlt : ¬ cfg.ndCap % 2 ^ 64 ≤ s.nn % 2 ^ 64 := by assumption
                omega
              have hmul5 : (BitVec.ofNat 64 s.nn * 5#64).toNat = 5 * s.nn := by
                rw [BitVec.toNat_mul, hnn64]; have h5 : (5#64).toNat = 5 := rfl
                rw [h5, Nat.mod_eq_of_lt (by omega)]; omega
              have hbase : ∀ d < 5, (BitVec.ofNat 64 s.nn * 5#64 + BitVec.ofNat 64 d).toNat =
                  5 * s.nn + d := by
                intro d hd; rw [BitVec.toNat_add, hmul5, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
              have hnn1 : BitVec.ofNat 64 s.nn + 1#64 = BitVec.ofNat 64 (s.nn + 1) := by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hnn64]
                simp [Nat.mod_eq_of_lt (by omega : s.nn + 1 < 2 ^ 64)]
              have hnn1_32 : BitVec.setWidth 32 (BitVec.ofNat 64 s.nn + 1#64) =
                  BitVec.ofNat 32 (s.nn + 1) := by
                rw [hnn1]; apply BitVec.eq_of_toNat_eq
                simp [Nat.mod_eq_of_lt (by omega : s.nn + 1 < 2 ^ 32)]
              have hdiv0 : (BitVec.ofNat 64 s.nn * 5#64 * 4#64).toNat / 4 = 5 * s.nn := by
                rw [bv64_mul4_div4 _ (by rw [hmul5]; omega), hmul5]
              have hdiv1 : ((BitVec.ofNat 64 s.nn * 5#64 + 1#64) * 4#64).toNat / 4 =
                  5 * s.nn + 1 := by
                have hb := hbase 1 (by omega)
                rw [bv64_mul4_div4 _ (by rw [hb]; omega), hb]
              have hdiv2 : ((BitVec.ofNat 64 s.nn * 5#64 + 2#64) * 4#64).toNat / 4 =
                  5 * s.nn + 2 := by
                have hb := hbase 2 (by omega)
                rw [bv64_mul4_div4 _ (by rw [hb]; omega), hb]
              have hdiv3 : ((BitVec.ofNat 64 s.nn * 5#64 + 3#64) * 4#64).toNat / 4 =
                  5 * s.nn + 3 := by
                have hb := hbase 3 (by omega)
                rw [bv64_mul4_div4 _ (by rw [hb]; omega), hb]
              have hdiv4 : ((BitVec.ofNat 64 s.nn * 5#64 + 4#64) * 4#64).toNat / 4 =
                  5 * s.nn + 4 := by
                have hb := hbase 4 (by omega)
                rw [bv64_mul4_div4 _ (by rw [hb]; omega), hb]
              have hdiv8 : (BitVec.ofNat 64 s.nn * 8#64).toNat / 8 = s.nn := by
                rw [bv64_mul8_div8 _ (by rw [hnn64]; omega), hnn64]
              have hdivs : (slot * 4#64).toNat / 4 = slot.toNat :=
                bv64_mul4_div4 slot (by omega)
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i _ pk0 pk0h _ _ _ pk1 pk1h _ _ _ pk2 pk2h _ _
                    _ pk3 pk3h _ _ _ pk4 pk4h _ _ _ pk5 pk5h _ _ _ pk6 pk6h _ _ m8 hm8
                  let sNew : RwState := {
                    nc := s.nc, nn := s.nn + 1, outCw := s.outCw,
                    outNd := ((((s.outNd.set (5 * s.nn) op).set (5 * s.nn + 1) w).set
                      (5 * s.nn + 2) a).set (5 * s.nn + 3) b).set (5 * s.nn + 4) c,
                    ok0 := s.ok0.set s.nn 0#64, ok1 := s.ok1.set s.nn 0#64,
                    ht := s.ht.set slot.toNat (BitVec.ofNat 32 (s.nn + 1)),
                    cwMap := s.cwMap, ndMap := s.ndMap.insert s.nn ndVal }
                  refine wp_join_state (ts := []) (fun _ : Unit => ())
                    (fun _ mJ9 => (RwMem cfg sNew ⋆ R) mJ9) ?_ ?_
                  · intro _J9 _ mJ9 hmJ9
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rcases hBox with ⟨hCfg, hInv, hwf, hdec, hQ⟩
                        obtain ⟨hInv', hExt', hnm'⟩ :=
                          outDagInv_append_node hCfg hInv hroom hslot hwf hdec
                        have hres32 : (BitVec.setWidth 32 (BitVec.ofNat 64 s.nn)).toNat = s.nn := by
                          rw [BitVec.toNat_setWidth, hnn64, Nat.mod_eq_of_lt (by omega)]
                        exact hQ (BitVec.setWidth 32 (BitVec.ofNat 64 s.nn)) sNew mJ9 hInv' hExt'
                          hmJ9 (fun _ => ⟨by dsimp only [sNew]; rw [hres32]; omega,
                            by rw [hres32]; exact hnm'⟩)
                  · intro J9 hJ9
                    clear hm
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i m9 pk7 pk7h _ hm9
                        apply hJ9 ()
                        unfold RwMem rwStWords; dsimp only [sNew]
                        rw [pk7h, pk6h, pk5h, pk4h, pk3h, pk2h, pk1h, pk0h] at hm9
                        rw [hdiv0, hdiv1, hdiv2, hdiv3, hdiv4, hdiv8, hdivs, hnn1_32, hnn1] at hm9
                        framecalc using hm9
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            let hv : BitVec 64 :=
              BitVec.setWidth 64 op * 2654435761#64 ^^^
              BitVec.setWidth 64 w * 2246822519#64 ^^^
              BitVec.setWidth 64 a * 3266489917#64 ^^^
              BitVec.setWidth 64 b * 668265263#64 ^^^
              BitVec.setWidth 64 c * 374761393#64
            let slot : BitVec 64 := hv &&& 4095#64
            have hsl_lt : slot.toNat < 4096 := hslot_lt hv
            have hsl : slot.toNat < s.ht.length := by rw [hhtLen]; exact hsl_lt
            refine wp_join_state (ts := []) (fun _ : Unit => ())
              (fun _ mJ2 => mJ2 = mem) ?_ ?_
            · intro _J2 _ mJ2 rfl
              sym => fsteps_nogrp; ftactic => exact ⟨rfl, hsl_lt⟩
            · intro J2 hJ2
              have hsl4 : ((hv &&& 4095#64) * 4#64).toNat / 4 < s.ht.length := by
                rw [hhtLen]; exact hslot_div4 hv
              generalize hent_eq : s.ht[((hv &&& 4095#64) * 4#64).toNat / 4]'hsl4 = ent
              clear hent_eq hsl hsl4 hsl_lt hslot_lt hslot_div4 hslot_mod4 slot hv
              sym =>
                fstep; fstep
                · ftactic =>
                    rename_i hc_gt0
                    clear hc_gt0
                    sym =>
                      fstep; fstep; fstep; fstep; fstep
                      · ftactic =>
                          have hc_lt :
                              (4294967295 + ent.toNat) % 4294967296 % 18446744073709551616 <
                                s.nn % 18446744073709551616 := by assumption
                          generalize hidx_eq : BitVec.setWidth 64 (ent - 1#32) = hidx
                          have hlt : hidx.toNat < s.nn := by
                            rw [← hidx_eq]
                            have h2 : (BitVec.setWidth 64 (ent - 1#32)).toNat =
                                (4294967295 + ent.toNat) % 4294967296 := by
                              rw [BitVec.toNat_setWidth, BitVec.toNat_sub]
                              have h1_32 : (1#32).toNat = 1 := rfl
                              rw [h1_32, Nat.mod_eq_of_lt (by omega :
                                (2 ^ 32 - 1 + ent.toNat) % 2 ^ 32 < 2 ^ 64)]
                            rw [h2]; omega
                          clear hidx_eq hc_lt
                          have hmul5 : (hidx * 5#64).toNat = 5 * hidx.toNat := by
                            rw [BitVec.toNat_mul]; have h5 : (5#64).toNat = 5 := rfl
                            rw [h5, Nat.mod_eq_of_lt (by omega)]; omega
                          have hd_eq : ∀ d < 5, (hidx * 5#64 + BitVec.ofNat 64 d).toNat =
                              5 * hidx.toNat + d := by
                            intro d hd; rw [BitVec.toNat_add, hmul5, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
                          have hlt0 : (hidx * 5#64 * 4#64).toNat / 4 < s.outNd.length := by
                            rw [bv64_mul4_div4 _ (by rw [hmul5]; omega), hmul5]; omega
                          have hlt1 : ((hidx * 5#64 + 1#64) * 4#64).toNat / 4 < s.outNd.length := by
                            have h1 := hd_eq 1 (by omega)
                            rw [bv64_mul4_div4 _ (by rw [h1]; omega), h1]; omega
                          have hlt2 : ((hidx * 5#64 + 2#64) * 4#64).toNat / 4 < s.outNd.length := by
                            have h2 := hd_eq 2 (by omega)
                            rw [bv64_mul4_div4 _ (by rw [h2]; omega), h2]; omega
                          have hlt3 : ((hidx * 5#64 + 3#64) * 4#64).toNat / 4 < s.outNd.length := by
                            have h3 := hd_eq 3 (by omega)
                            rw [bv64_mul4_div4 _ (by rw [h3]; omega), h3]; omega
                          have hlt4 : ((hidx * 5#64 + 4#64) * 4#64).toNat / 4 < s.outNd.length := by
                            have h4 := hd_eq 4 (by omega)
                            rw [bv64_mul4_div4 _ (by rw [h4]; omega), h4]; omega
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i heq0 heq1 heq2 heq3
                                rcases hBox with ⟨hCfg, hInv, hwf, hdec, hQ⟩
                                have hres_toNat : (BitVec.setWidth 32 hidx).toNat = hidx.toNat := by
                                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                                have h0 : hidx.toNat * 5 * 4 % 18446744073709551616 / 4 =
                                    5 * hidx.toNat := by omega
                                have h1 : (hidx.toNat * 5 + 1) * 4 % 18446744073709551616 / 4 =
                                    5 * hidx.toNat + 1 := by omega
                                have h2 : (hidx.toNat * 5 + 2) * 4 % 18446744073709551616 / 4 =
                                    5 * hidx.toNat + 2 := by omega
                                have h3 : (hidx.toNat * 5 + 3) * 4 % 18446744073709551616 / 4 =
                                    5 * hidx.toNat + 3 := by omega
                                have h4 : (hidx.toNat * 5 + 4) * 4 % 18446744073709551616 / 4 =
                                    5 * hidx.toNat + 4 := by omega
                                have hw0 : ndW s.outNd (5 * hidx.toNat) = op.toNat := by
                                  unfold ndW; rw [← list_getElem_eq_getD s.outNd (by omega) 0#32]
                                  exact congrArg BitVec.toNat (by simpa [h0] using heq0)
                                have hw1 : ndW s.outNd (5 * hidx.toNat + 1) = w.toNat := by
                                  unfold ndW; rw [← list_getElem_eq_getD s.outNd (by omega) 0#32]
                                  exact congrArg BitVec.toNat (by simpa [h1] using heq1)
                                have hw2 : ndW s.outNd (5 * hidx.toNat + 2) = a.toNat := by
                                  unfold ndW; rw [← list_getElem_eq_getD s.outNd (by omega) 0#32]
                                  exact congrArg BitVec.toNat (by simpa [h2] using heq2)
                                have hw3 : ndW s.outNd (5 * hidx.toNat + 3) = b.toNat := by
                                  unfold ndW; rw [← list_getElem_eq_getD s.outNd (by omega) 0#32]
                                  exact congrArg BitVec.toNat (by simpa [h3] using heq3)
                                have hw4 : ndW s.outNd (5 * hidx.toNat + 4) = c.toNat := by
                                  unfold ndW; rw [← list_getElem_eq_getD s.outNd (by omega) 0#32]
                                  exact congrArg BitVec.toNat (by simpa [h4] using hc)
                                obtain ⟨nd', hnd', hdec', _, _⟩ := hInv.nodeDec hidx.toNat hlt
                                rw [hw0, hw1, hw2, hw3, hw4, hdec] at hdec'
                                cases hdec'
                                exact hQ (BitVec.setWidth 32 hidx) s mem hInv (OutDagExt.refl s) hm
                                  (fun _ => ⟨by rw [hres_toNat]; exact hlt,
                                    by rw [hres_toNat]; exact hnd'⟩)
                            · ftactic => exact hJ2 () mem rfl
                            · ftactic => exact hJ2 () mem rfl
                            · ftactic => exact hJ2 () mem rfl
                            · ftactic => exact hJ2 () mem rfl
                            · ftactic => exact hJ2 () mem rfl
                      · ftactic =>
                          sym => fsteps_nogrp; ftactic => exact hJ2 () mem rfl
                · ftactic => exact hJ2 () mem rfl

private theorem outDagInv_push_cw {cfg : RwCfg} {s : RwState}
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s) {w : Nat} (hw : w ≤ 64) (v : BitVec 64)
    (hroom : s.nc + (w + 31) / 32 ≤ cfg.cwCap) :
    let nw := (w + 31) / 32
    let lo : BitVec 32 := BitVec.setWidth 32 (v &&& 0xFFFFFFFF#64)
    let hi : BitVec 32 := BitVec.setWidth 32 (v >>> (32 : Nat))
    let outCw' :=
      if nw = 0 then s.outCw
      else if nw = 1 then s.outCw.set s.nc lo
      else (s.outCw.set s.nc lo).set (s.nc + 1) hi
    let cwMap' :=
      if nw = 0 then s.cwMap
      else if nw = 1 then s.cwMap.insert s.nc lo.toNat
      else (s.cwMap.insert s.nc lo.toNat).insert (s.nc + 1) hi.toNat
    let s' : RwState := { s with nc := s.nc + nw, outCw := outCw', cwMap := cwMap' }
    OutDagInv cfg s' ∧ OutDagExt s s' ∧
    NodeArgsOk cfg.inBs s'.nc s'.nn s'.outNd opConst w s.nc 0 0 ∧
    decodeNode cfg.vars s'.cwMap s'.ndMap opConst w s.nc 0 0 =
      some (.bv w (.const (BitVec.ofNat w v.toNat))) := by
  intro nw lo hi outCw' cwMap' s'
  have hcwCapLt := hCfg.cwCapLt
  have hcwLen := hInv.outCwLen
  have hnw_cases : nw = 0 ∨ nw = 1 ∨ nw = 2 := by
    have : nw = (w + 31) / 32 := rfl; omega
  have hlo_toNat : lo.toNat = v.toNat % 2 ^ 32 := by
    simp only [lo, BitVec.toNat_setWidth, BitVec.toNat_and]
    have hff : (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 := rfl
    rw [hff, Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]
  have hhi_toNat : hi.toNat = v.toNat / 2 ^ 32 := by
    simp only [hi, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hv := v.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hcwOld : ∀ j < s.nc,
      outCw'.getD j 0#32 = s.outCw.getD j 0#32 ∧ cwMap'.get? j = s.cwMap.get? j := by
    intro j hj
    rcases hnw_cases with h0 | h1 | h2
    · simp [outCw', cwMap', h0]
    · simp only [outCw', cwMap', h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      exact ⟨list_getD_set_ne _ _ _ _ _ (by omega),
        radixTree_get?_insert_ne _ _ (by unfold u32Bound; omega) (by unfold u32Bound; omega)
          (by omega)⟩
    · simp only [outCw', cwMap', h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
        ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega)]
      · rw [radixTree_get?_insert_ne _ _ (by unfold u32Bound; omega) (by unfold u32Bound; omega)
          (by omega), radixTree_get?_insert_ne _ _ (by unfold u32Bound; omega)
          (by unfold u32Bound; omega) (by omega)]
  have hcwLen' : outCw'.length = cfg.cwCap := by
    rcases hnw_cases with h | h | h <;> simp [outCw', h, hcwLen]
  have hcwGet' : ∀ j < s.nc + nw, cwMap'.get? j = some (outCw'.getD j 0#32).toNat := by
    intro j hj
    by_cases hlt : j < s.nc
    · rw [(hcwOld j hlt).1, (hcwOld j hlt).2]; exact hInv.cwGet j hlt
    · rcases hnw_cases with h0 | h1 | h2
      · omega
      · have hjEq : j = s.nc := by omega
        subst hjEq
        simp only [outCw', cwMap', h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        rw [radixTree_get?_insert_same _ _ (by unfold u32Bound; omega),
          list_getD_set_eq _ _ _ _ (by omega)]
      · simp only [outCw', cwMap', h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
          ↓reduceIte]
        by_cases hj1 : j = s.nc + 1
        · subst hj1
          rw [radixTree_get?_insert_same _ _ (by unfold u32Bound; omega),
            list_getD_set_eq _ _ _ _ (by simp [hcwLen]; omega)]
        · have hj0 : j = s.nc := by omega
          subst hj0
          rw [radixTree_get?_insert_ne _ _ (by unfold u32Bound; omega) (by unfold u32Bound; omega)
              (by omega), radixTree_get?_insert_same _ _ (by unfold u32Bound; omega),
            list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ (by omega)]
  have hExt : OutDagExt s s' :=
    ⟨by dsimp only [s']; omega, Nat.le_refl _, hcwOld, fun _ _ => ⟨fun _ _ => rfl, rfl⟩⟩
  have hInv' : OutDagInv cfg s' := by
    refine ⟨hroom, hInv.nnLe, hcwLen', hInv.outNdLen, hInv.ok0Len, hInv.ok1Len, hInv.htLen,
      hcwGet', ?_, ?_⟩
    · intro i hi
      exact nodeArgsOk_mono (by dsimp only [s']; omega) (Nat.le_refl _) (fun _ _ _ _ => rfl)
        (hInv.nodeWf i hi)
    · intro i hi
      obtain ⟨nd, hnd, hdec_i, hbv_i, hbl_i⟩ := hInv.nodeDec i hi
      refine ⟨nd, hnd, ?_, hbv_i, hbl_i⟩
      change decodeNode cfg.vars cwMap' s.ndMap _ _ _ _ _ = some nd
      rw [decodeNode_congr (hInv.nodeWf i hi) (fun j hj => (hcwOld j hj).2) (fun _ _ => rfl)]
      exact hdec_i
  have hwfC : NodeArgsOk cfg.inBs s'.nc s'.nn s'.outNd opConst w s.nc 0 0 :=
    nodeArgsOk_const (fun _ => ⟨by dsimp only [s']; omega, by dsimp only [s', nw]; omega⟩)
  have hdecC : decodeNode cfg.vars s'.cwMap s'.ndMap opConst w s.nc 0 0 =
      some (.bv w (.const (BitVec.ofNat w v.toNat))) := by
    rw [show opConst = 1 from rfl, decodeNode_1]
    change (match readConstNatAux cwMap' s.nc nw 0 with
      | some val => some (ProgNode.bv w (.const (BitVec.ofNat w val)))
      | none => none) = _
    rcases hnw_cases with h0 | h1 | h2
    · have hw0 : w = 0 := by have : nw = (w + 31) / 32 := rfl; omega
      subst hw0; rw [h0]; simp only [readConstNatAux]
      exact congrArg (fun x => some (ProgNode.bv 0 (.const x))) (Subsingleton.elim _ _)
    · have hw32 : w ≤ 32 := by have : nw = (w + 31) / 32 := rfl; omega
      have hget0 : cwMap'.get? s.nc = some lo.toNat := by
        simp only [cwMap', h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        exact radixTree_get?_insert_same _ _ (by unfold u32Bound; omega)
      rw [h1]; simp only [readConstNatAux, Nat.add_zero, hget0, Nat.zero_mul, Nat.zero_add]
      congr 3; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hlo_toNat]
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw32)
    · have hget0 : cwMap'.get? s.nc = some lo.toNat := by
        simp only [cwMap', h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
          ↓reduceIte]
        rw [radixTree_get?_insert_ne _ _ (by unfold u32Bound; omega) (by unfold u32Bound; omega)
            (by omega)]
        exact radixTree_get?_insert_same _ _ (by unfold u32Bound; omega)
      have hget1 : cwMap'.get? (s.nc + 1) = some hi.toNat := by
        simp only [cwMap', h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
          ↓reduceIte]
        exact radixTree_get?_insert_same _ _ (by unfold u32Bound; omega)
      rw [h2]; simp only [readConstNatAux, Nat.add_zero, hget1, hget0, Nat.zero_mul, Nat.zero_add]
      congr 3; apply BitVec.eq_of_toNat_eq
      have hcomb : hi.toNat * u32Bound + lo.toNat = v.toNat := by
        rw [hhi_toNat, hlo_toNat]; unfold u32Bound; omega
      rw [hcomb]
  exact ⟨hInv', hExt, hwfC, hdecC⟩

private theorem outDagInv_set_kb {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {idx w : Nat} {e : BVExpr w} (hidx : idx < s.nn) (hget : s.ndMap.get? idx = some (.bv w e))
    {k0 k1 : BitVec 64} (hkb : ∀ env, KnownBitsSound w k0 k1 (e.eval env)) :
    let s' : RwState := { s with ok0 := s.ok0.set idx k0, ok1 := s.ok1.set idx k1 }
    OutDagInv cfg s' ∧ OutDagExt s s' := by
  intro s'
  have hnnLe := hInv.nnLe
  have hExt : OutDagExt s s' :=
    ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨fun _ _ => rfl, rfl⟩⟩
  refine ⟨⟨hInv.ncLe, hInv.nnLe, hInv.outCwLen, hInv.outNdLen, by simp [s', hInv.ok0Len],
    by simp [s', hInv.ok1Len], hInv.htLen, hInv.cwGet, hInv.nodeWf, ?_⟩, hExt⟩
  intro i hi
  obtain ⟨nd, hnd, hdec, hbv, hbl⟩ := hInv.nodeDec i hi
  refine ⟨nd, hnd, hdec, ?_, hbl⟩
  intro hltOp
  obtain ⟨ei, hei, hkbi⟩ := hbv hltOp
  refine ⟨ei, hei, fun env => ?_⟩
  by_cases hEq : i = idx
  · subst hEq
    rw [hget] at hnd; cases hnd
    cases hei
    dsimp only [s']
    rw [list_getD_set_eq _ _ _ _ (by rw [hInv.ok0Len]; omega),
      list_getD_set_eq _ _ _ _ (by rw [hInv.ok1Len]; omega)]
    exact hkb env
  · dsimp only [s']
    rw [list_getD_set_ne _ _ _ _ _ hEq, list_getD_set_ne _ _ _ _ _ hEq]
    exact hkbi env

private structure EmitConstCtx (cfg : RwCfg) (s : RwState) (w : BitVec 32) (val : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i32]) where
  hCfg : RwCfgWf cfg
  hInv : OutDagInv cfg s
  hQ   : ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
    OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
    (res ≠ rwErr → w.toNat ≤ 64 ∧ res.toNat < s'.nn ∧
      ∃ e : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e) ∧
        ∀ env, e.eval env = BitVec.ofNat w.toNat val.toNat) →
    Q (res, ()) mem'

public theorem rw_emit_const64_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwEmitConst64Spec xs m Q X → Func.wp Γ rw_emit_const64_body xs m Q X := by
  rintro ⟨stPtr, w, val, ⟨⟩⟩ mem Q X ⟨cfg, s, R, rfl, hCfg, hInv, hm, hQ⟩
  unfold Func.wp rw_emit_const64_body
  have hcwCapLt := hCfg.cwCapLt
  have hndCapLt := hCfg.ndCapLt
  have hncLe := hInv.ncLe
  have hcwLen := hInv.outCwLen
  have hBox : EmitConstCtx cfg s w val R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  sym =>
    fsteps_nogrp
    · ftactic =>
        rcases hBox with ⟨_, hInv, hQ⟩
        exact hQ rwErr s mem hInv (OutDagExt.refl s) hm (fun h => (h rfl).elim)
    · ftactic =>
        have hw64 : w.toNat ≤ 64 := by bv_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp only [rwMask64Spec]
        let m := mask64 w.toNat
        let v := val &&& m
        have hnw64 : ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5).toNat =
            (w.toNat + 31) / 32 := by
          change ((BitVec.setWidth 64 w + 31#64) >>> (5 : Nat)).toNat = _
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_setWidth]
          simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          rw [Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : w.toNat + 31 < 2 ^ 64)]
        have hnc64 : (BitVec.ofNat 64 s.nc).toNat = s.nc := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hnc_add : (BitVec.ofNat 64 s.nc +
            ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5)).toNat =
            s.nc + (w.toNat + 31) / 32 := by
          rw [BitVec.toNat_add, hnc64, hnw64, Nat.mod_eq_of_lt (by omega)]
        unfold RwMem rwStWords at hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              rcases hBox with ⟨_, hInv, hQ⟩
              exact hQ rwErr s mem hInv (OutDagExt.refl s) hm (fun h => (h rfl).elim)
          · ftactic =>
              have hroom : s.nc + (w.toNat + 31) / 32 ≤ cfg.cwCap := by
                rename_i hc
                have h1 : (s.nc + ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5).toNat) % 2 ^ 64 =
                    s.nc + (w.toNat + 31) / 32 := by
                  rw [hnw64, Nat.mod_eq_of_lt (by omega)]
                have h2 : cfg.cwCap % 2 ^ 64 = cfg.cwCap := Nat.mod_eq_of_lt (by omega)
                rw [h1, h2] at hc; omega
              let lo : BitVec 32 := BitVec.setWidth 32 (v &&& 0xFFFFFFFF#64)
              let hi : BitVec 32 := BitVec.setWidth 32 (v >>> (32 : Nat))
              let nw := (w.toNat + 31) / 32
              let outCw1 := if nw = 0 then s.outCw else s.outCw.set s.nc lo
              let outCw2 :=
                if nw = 0 then s.outCw
                else if nw = 1 then s.outCw.set s.nc lo
                else (s.outCw.set s.nc lo).set (s.nc + 1) hi
              let cwMap2 :=
                if nw = 0 then s.cwMap
                else if nw = 1 then s.cwMap.insert s.nc lo.toNat
                else (s.cwMap.insert s.nc lo.toNat).insert (s.nc + 1) hi.toNat
              let s1 : RwState := { s with nc := s.nc + nw, outCw := outCw2, cwMap := cwMap2 }
              have hnc_bv : BitVec.ofNat 64 s.nc +
                  ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5) =
                  BitVec.ofNat 64 (s.nc + nw) := by
                apply BitVec.eq_of_toNat_eq; rw [hnc_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega)]
              have hnc32 : (BitVec.setWidth 32 (BitVec.ofNat 64 s.nc)).toNat = s.nc := by
                rw [BitVec.toNat_setWidth, hnc64, Nat.mod_eq_of_lt (by omega)]
              have hcw1_eq : (BitVec.ofNat 64 s.nc + 1#64).toNat = s.nc + 1 := by
                rw [BitVec.toNat_add, hnc64]
                simp [Nat.mod_eq_of_lt (by omega : s.nc + 1 < 2 ^ 64)]
              have hcwLen1 : outCw1.length = cfg.cwCap := by
                by_cases h0 : nw = 0 <;> simp [outCw1, h0, hcwLen]
              refine wp_join_state (ts := []) (fun _ : Unit => ())
                (fun _ mJ1 =>
                  (array (t := i64) cfg.stPtr (rwStWords cfg s) ⋆
                    array (t := i32) cfg.outCwPtr outCw1 ⋆
                    array (t := i32) cfg.outNdPtr s.outNd ⋆
                    array (t := i64) cfg.ok0Ptr s.ok0 ⋆
                    array (t := i64) cfg.ok1Ptr s.ok1 ⋆
                    array (t := i32) cfg.htPtr s.ht ⋆ R) mJ1) ?_ ?_
              · intro _J1 _ mJ1 hmJ1
                refine wp_join_state (ts := []) (fun _ : Unit => ())
                  (fun _ mJ2 =>
                    (array (t := i64) cfg.stPtr (rwStWords cfg s) ⋆
                      array (t := i32) cfg.outCwPtr outCw2 ⋆
                      array (t := i32) cfg.outNdPtr s.outNd ⋆
                      array (t := i64) cfg.ok0Ptr s.ok0 ⋆
                      array (t := i64) cfg.ok1Ptr s.ok1 ⋆
                      array (t := i32) cfg.htPtr s.ht ⋆ R) mJ2) ?_ ?_
                · intro _J2 _ mJ2 hmJ2
                  clear hm hmJ1
                  unfold rwStWords at hmJ2
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i mJ3 hmJ3
                      rcases hBox with ⟨hCfg, hInv, hQ⟩
                      obtain ⟨hInv1, hExt1, hwf1, hdec1⟩ :=
                        outDagInv_push_cw hCfg hInv hw64 v hroom
                      have hmS1 : (RwMem cfg s1 ⋆ R) mJ3 := by
                        unfold RwMem rwStWords; dsimp only [s1]
                        rw [← hnc_bv]
                        framecalc using hmJ3
                      refine wp_call_of_spec _ _ (hRaw (cfg.stPtr, 1#32, w,
                        BitVec.setWidth 32 (BitVec.ofNat 64 s.nc), 0#32, 0#32, ()) mJ3 _ X ?_)
                      refine ⟨cfg, s1, .bv w.toNat (.const (BitVec.ofNat w.toNat v.toNat)), R,
                        rfl, hCfg, hInv1, hmS1, ?_, ?_, ?_⟩
                      · rw [hnc32]; exact hwf1
                      · rw [hnc32]; exact hdec1
                      · intro idx s2 m2 hInv2 hExt2 hm2 hres2
                        have hnnLe2 := hInv2.nnLe
                        have hok0Len2 := hInv2.ok0Len
                        have hok1Len2 := hInv2.ok1Len
                        have hBox2 : EmitConstCtx cfg s w val R Q := ⟨hCfg, hInv, hQ⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact hQ rwErr s2 m2 hInv2 (hExt1.trans hExt2) hm2
                                (fun h => (h rfl).elim)
                          · ftactic =>
                              have hne : idx ≠ rwErr := by
                                have : ¬ idx = rwErr := by assumption
                                exact this
                              obtain ⟨hidx_lt, hidx_get⟩ := hres2 hne
                              have hkb_c : ∀ env, KnownBitsSound w.toNat (~~~v &&& m) v
                                  ((BVExpr.const (BitVec.ofNat w.toNat v.toNat)).eval env) := by
                                intro env
                                have hcm : (~~~(val &&& m) &&& m) = (~~~val &&& m) := by
                                  apply BitVec.eq_of_getLsbD_eq; intro i hi
                                  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
                                    decide_true, Bool.true_and]
                                  cases val.getLsbD i <;> cases m.getLsbD i <;> rfl
                                have hv_eq :
                                    (BVExpr.const (BitVec.ofNat w.toNat v.toNat)).eval env =
                                    BitVec.ofNat w.toNat val.toNat := by
                                  simp only [BVExpr.eval, v, m]; exact ofNat_and_mask64 hw64 val
                                rw [hv_eq, hcm]; exact kb_const val
                              have hi64 : (BitVec.setWidth 64 idx).toNat = idx.toNat := by
                                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                              have hok0_lt2 : idx.toNat < s2.ok0.length := by
                                rw [hok0Len2]; omega
                              have hok1_lt2 : idx.toNat < s2.ok1.length := by
                                rw [hok1Len2]; omega
                              have hdivi8 : (BitVec.setWidth 64 idx * 8#64).toNat / 8 =
                                  idx.toNat := by
                                rw [bv64_mul8_div8 _ (by rw [hi64]; omega), hi64]
                              have hmodi8 : (BitVec.setWidth 64 idx * 8#64).toNat % 8 = 0 :=
                                bv64_mul8_mod8 _ (by rw [hi64]; omega)
                              have hBox3 : OutDagInv cfg s2 ∧ OutDagExt s s2 ∧
                                  (∀ env, KnownBitsSound w.toNat (~~~v &&& m) v
                                    ((BVExpr.const (BitVec.ofNat w.toNat v.toNat)).eval env)) ∧
                                  s2.ndMap.get? idx.toNat =
                                    some (.bv w.toNat (.const (BitVec.ofNat w.toNat v.toNat))) :=
                                ⟨hInv2, hExt1.trans hExt2, hkb_c, hidx_get⟩
                              clear hCfg hInv hQ hInv1 hwf1 hdec1 hInv2 hres2 hkb_c hidx_get
                                hmJ2 hmJ3 hmS1
                              unfold RwMem rwStWords at hm2
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i _ pk0 pk0h _ _ m3 pk1 pk1h _ hm3
                                  obtain ⟨hInv2, hExt12, hkb_c, hidx_get⟩ := hBox3
                                  obtain ⟨hInv3, hExt3⟩ :=
                                    outDagInv_set_kb hInv2 hidx_lt hidx_get hkb_c
                                  let s3 : RwState := { s2 with
                                    ok0 := s2.ok0.set idx.toNat (~~~v &&& m),
                                    ok1 := s2.ok1.set idx.toNat v }
                                  have hm3' : (RwMem cfg s3 ⋆ R) m3 := by
                                    unfold RwMem rwStWords; dsimp only [s3]
                                    rw [pk1h, pk0h] at hm3
                                    framecalc using hm3
                                  refine hBox2.hQ idx s3 m3 hInv3 (hExt12.trans hExt3) hm3' ?_
                                  intro _
                                  refine ⟨hw64, hidx_lt, .const (BitVec.ofNat w.toNat v.toNat),
                                    hidx_get, fun _ => ?_⟩
                                  simp only [BVExpr.eval, v, m]; exact ofNat_and_mask64 hw64 val
                · intro J2 hJ2
                  clear hm
                  have hdivc1 : ((BitVec.ofNat 64 s.nc + 1#64) * 4#64).toNat / 4 = s.nc + 1 := by
                    rw [bv64_mul4_div4 _ (by rw [hcw1_eq]; omega), hcw1_eq]
                  have hmodc1 : ((BitVec.ofNat 64 s.nc + 1#64) * 4#64).toNat % 4 = 0 :=
                    bv64_mul4_mod4 _ (by rw [hcw1_eq]; omega)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hnw2 : nw = 2 := by
                          have hge : BitVec.toNat (2 : BitVec 64) ≤
                              ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5).toNat := by assumption
                          rw [hnw64] at hge
                          have h2 : (2 : BitVec 64).toNat = 2 := rfl
                          have : nw = (w.toNat + 31) / 32 := rfl; omega
                        rename_i _ pk pk_h _ hm2
                        apply hJ2 ()
                        rw [pk_h, hdivc1] at hm2
                        simp only [outCw2, outCw1, hnw2, show (2 : Nat) ≠ 0 by decide,
                          show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hm2 ⊢
                        framecalc using hm2
                    · ftactic =>
                        have hnw_lt2 : nw = 0 ∨ nw = 1 := by
                          have hlt : ¬ BitVec.toNat (2 : BitVec 64) ≤
                              ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5).toNat := by assumption
                          rw [hnw64] at hlt
                          have h2 : (2 : BitVec 64).toNat = 2 := rfl; omega
                        apply hJ2 ()
                        rcases hnw_lt2 with h0 | h1
                        · simpa [outCw2, outCw1, h0] using hmJ1
                        · simpa [outCw2, outCw1, h1] using hmJ1
              · intro J1 hJ1
                have hdivc0 : (BitVec.ofNat 64 s.nc * 4#64).toNat / 4 = s.nc := by
                  rw [bv64_mul4_div4 _ (by rw [hnc64]; omega), hnc64]
                have hmodc0 : (BitVec.ofNat 64 s.nc * 4#64).toNat % 4 = 0 :=
                  bv64_mul4_mod4 _ (by rw [hnc64]; omega)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hnw1 : nw ≠ 0 := by
                        have hge : BitVec.toNat (1 : BitVec 64) ≤
                            ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5).toNat := by assumption
                        rw [hnw64] at hge
                        have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
                      rename_i _ pk pk_h _ hm1
                      apply hJ1 ()
                      rw [pk_h, hdivc0] at hm1
                      unfold rwStWords
                      simp only [outCw1, hnw1, ↓reduceIte]
                      framecalc using hm1
                  · ftactic =>
                      have hnw0 : nw = 0 := by
                        have hlt : ¬ BitVec.toNat (1 : BitVec 64) ≤
                            ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5).toNat := by assumption
                        rw [hnw64] at hlt
                        have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
                      apply hJ1 ()
                      unfold rwStWords
                      simp only [outCw1, hnw0, ↓reduceIte]
                      framecalc using hm

public theorem rw_emit_bconst_wp (Γ : Env)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwEmitBconstSpec xs m Q X → Func.wp Γ rw_emit_bconst_body xs m Q X := by
  rintro ⟨stPtr, bv, ⟨⟩⟩ mem Q X ⟨cfg, s, R, rfl, hCfg, hInv, hm, hQ⟩
  unfold Func.wp rw_emit_bconst_body
  have hbit_lt : (bv &&& 1#32).toNat < 2 := by
    rw [BitVec.toNat_and]; have h1 : (1#32).toNat = 1 := rfl
    rw [h1]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opBConst 1 (bv &&& 1#32).toNat 0 0 :=
    nodeArgsOk_bconst hbit_lt
  have hdec : decodeNode cfg.vars s.cwMap s.ndMap opBConst 1 (bv &&& 1#32).toNat 0 0 =
      some (.bool (.const (Nat.beq (bv &&& 1#32).toNat 1))) := by
    rw [show opBConst = 25 from rfl, decodeNode_25]
    have hlt2 : Nat.blt (bv &&& 1#32).toNat 2 = true :=
      Nat.blt_eq.mpr hbit_lt
    rw [hlt2]; rfl
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hRaw (cfg.stPtr, 25#32, 1#32, bv &&& 1#32, 0#32, 0#32, ()) mem
        _ X ?_)
      refine ⟨cfg, s, .bool (.const (Nat.beq (bv &&& 1#32).toNat 1)), R, rfl, hCfg, hInv, hm,
        hwf, hdec, ?_⟩
      intro res s' m' hInv' hExt' hm' hres
      sym =>
        fsteps_nogrp
        ftactic =>
          refine hQ res s' m' hInv' hExt' hm' ?_
          intro hne
          obtain ⟨hlt, hget⟩ := hres hne
          refine ⟨hlt, .const (Nat.beq (bv &&& 1#32).toNat 1), hget, fun _ => ?_⟩
          simp only [BVLogicalExpr.eval]
          by_cases h1 : (bv &&& 1#32).toNat = 1
          · have hne0 : bv &&& 1#32 ≠ 0#32 := fun hz => by
              have := congrArg BitVec.toNat hz; rw [h1] at this; cases this
            simp [h1, bne_iff_ne, hne0]
          · have h0 : (bv &&& 1#32).toNat = 0 := by omega
            have hz : bv &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq h0
            rw [h0, hz]; rfl

private structure FinishBvCtx (cfg : RwCfg) (s : RwState) (idx w : BitVec 32)
    (k0 k1 : BitVec 64) (R : Mem 64 → Prop) (Q : Post [i32]) where
  hCfg : RwCfgWf cfg
  hInv : OutDagInv cfg s
  hpre : idx ≠ rwErr → idx.toNat < s.nn ∧
    ∃ e : BVExpr w.toNat, s.ndMap.get? idx.toNat = some (.bv w.toNat e) ∧
      ∀ env, KnownBitsSound w.toNat k0 k1 (e.eval env)
  hQ   : ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
    OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
    (res ≠ rwErr → idx ≠ rwErr ∧ res.toNat < s'.nn ∧
      ∃ (e0 e' : BVExpr w.toNat),
        s.ndMap.get? idx.toNat = some (.bv w.toNat e0) ∧
        s'.ndMap.get? res.toNat = some (.bv w.toNat e') ∧
        ∀ env, e'.eval env = e0.eval env) →
    Q (res, ()) mem'

public theorem rw_finish_bv_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec) :
    ∀ xs m Q X, rwFinishBvSpec xs m Q X → Func.wp Γ rw_finish_bv_body xs m Q X := by
  rintro ⟨stPtr, idx, w, k0, k1, ⟨⟩⟩ mem Q X ⟨cfg, s, R, rfl, hCfg, hInv, hm, hpre, hQ⟩
  unfold Func.wp rw_finish_bv_body
  have hndCapLt := hCfg.ndCapLt
  have hnnLe := hInv.nnLe
  have hok0L := hInv.ok0Len
  have hok1L := hInv.ok1Len
  have hBox : FinishBvCtx cfg s idx w k0 k1 R Q := ⟨hCfg, hInv, hpre, hQ⟩
  clear hCfg hInv hpre hQ
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hBox.hQ rwErr s mem hBox.hInv (OutDagExt.refl s) hm (fun h => (h rfl).elim)
    · ftactic =>
        have hneErr : idx ≠ rwErr := by assumption
        obtain ⟨hidx_lt, e0, he0_get, hkb_in⟩ := hBox.hpre hneErr
        refine wp_join_state (ts := []) (fun _ : Unit => ())
          (fun _ mJ => ∃ s', OutDagInv cfg s' ∧ OutDagExt s s' ∧ (RwMem cfg s' ⋆ R) mJ ∧
            s'.ndMap.get? idx.toNat = some (.bv w.toNat e0)) ?_ ?_
        · intro _J _ mJ ⟨s', hInv', hExt', hm', hget'⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hBox.hQ idx s' mJ hInv' hExt' hm'
                (fun _ => ⟨hneErr, Nat.lt_of_lt_of_le hidx_lt hExt'.nnLe, e0, e0, he0_get, hget',
                  fun _ => rfl⟩)
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hw64 : w.toNat ≤ 64 := by bv_omega
                refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
                dsimp only [rwMask64Spec]
                have hok0Len : idx.toNat < s.ok0.length := by rw [hok0L]; omega
                have hok1Len : idx.toNat < s.ok1.length := by rw [hok1L]; omega
                have hi64 : (BitVec.setWidth 64 idx).toNat = idx.toNat := by
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                have hdivi8 : (BitVec.setWidth 64 idx * 8#64).toNat / 8 = idx.toNat := by
                  rw [bv64_mul8_div8 _ (by rw [hi64]; omega), hi64]
                have hmodi8 : (BitVec.setWidth 64 idx * 8#64).toNat % 8 = 0 :=
                  bv64_mul8_mod8 _ (by rw [hi64]; omega)
                have ⟨_, _, hkb_old⟩ := outDag_bv_info hBox.hInv hidx_lt he0_get
                let m := mask64 w.toNat
                let z := (s.ok0.getD idx.toNat 0#64 ||| k0) &&& m
                let o := (s.ok1.getD idx.toNat 0#64 ||| k1) &&& m
                have hkb_z : ∀ env, KnownBitsSound w.toNat z o (e0.eval env) :=
                  fun env => kb_join_sound (hkb_old env) (hkb_in env)
                have hKbBox := hkb_z
                clear hkb_old hkb_in hkb_z
                unfold RwMem rwStWords at hm
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hfull : (((s.ok0[idx.toNat]'hok0Len ||| k0) &&& m |||
                        (s.ok1[idx.toNat]'hok1Len ||| k1) &&& m) &&& m) = m := by assumption
                      have hfull' : ((z ||| o) &&& m) = m := by
                        simpa [z, o, m, list_getElem_eq_getD s.ok0 hok0Len 0#64,
                          list_getElem_eq_getD s.ok1 hok1Len 0#64] using hfull
                      have ho_eq : (s.ok1[idx.toNat]'hok1Len ||| k1) &&& m = o := by
                        simp only [o, m, list_getElem_eq_getD s.ok1 hok1Len 0#64]
                      refine wp_call_of_spec _ _ (hConst (cfg.stPtr, w,
                        (s.ok1[idx.toNat]'hok1Len ||| k1) &&& m, ()) mem _ X ?_)
                      refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
                      intro res s' m' hInv' hExt' hm' hres
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine hBox.hQ res s' m' hInv' hExt' hm' ?_
                          intro hne
                          obtain ⟨_, hlt', e', he'_get, he'_eval⟩ := hres hne
                          refine ⟨hneErr, hlt', e0, e', he0_get, he'_get, fun env => ?_⟩
                          rw [he'_eval env, ho_eq]
                          exact (kb_is_const hw64 (hKbBox env) hfull').symm
                  · ftactic =>
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i _ pk0 pk0h _ _ m' pk1 pk1h _ hm'
                          obtain ⟨hInv', hExt'⟩ := outDagInv_set_kb hBox.hInv hidx_lt he0_get hKbBox
                          let sFin : RwState :=
                            { s with ok0 := s.ok0.set idx.toNat z, ok1 := s.ok1.set idx.toNat o }
                          have hm_fin : (RwMem cfg sFin ⋆ R) m' := by
                            unfold RwMem rwStWords; dsimp only [sFin]
                            rw [pk1h, pk0h] at hm'
                            simp only [list_getElem_eq_getD s.ok0 hok0Len 0#64,
                              list_getElem_eq_getD s.ok1 hok1Len 0#64] at hm'
                            change (array (t := i64) cfg.stPtr (rwStWords cfg s) ⋆
                              array (t := i32) cfg.outCwPtr s.outCw ⋆
                              array (t := i32) cfg.outNdPtr s.outNd ⋆
                              array (t := i64) cfg.ok0Ptr (s.ok0.set idx.toNat z) ⋆
                              array (t := i64) cfg.ok1Ptr (s.ok1.set idx.toNat o) ⋆
                              array (t := i32) cfg.htPtr s.ht ⋆ R) m'
                            unfold rwStWords
                            framecalc using hm'
                          exact hJ () m' ⟨sFin, hInv', hExt', hm_fin, he0_get⟩
            · ftactic =>
                exact hJ () mem ⟨s, hBox.hInv, OutDagExt.refl s, hm, he0_get⟩

private structure IsNegOfCtx (cfg : RwCfg) (s : RwState) (u x w : BitVec 32)
    (eu ex : BVExpr w.toNat) (Q : Post [Ty.bool]) (mem : Mem 64) where
  hCfg : RwCfgWf cfg
  hInv : OutDagInv cfg s
  hu   : u.toNat < s.nn
  hx   : x.toNat < s.nn
  hgu  : s.ndMap.get? u.toNat = some (.bv w.toNat eu)
  hgx  : s.ndMap.get? x.toNat = some (.bv w.toNat ex)
  hQ   : ∀ b : Bool, (b = true → w.toNat ≤ 64 ∧ ∀ env, eu.eval env = -(ex.eval env)) → Q (b, ()) mem

private theorem is_neg_of_sound {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {w : Nat} (hw64 : w ≤ 64) {eu ex eua eub : BVExpr w} {ua ubb x : BitVec 32}
    (hua_lt : ua.toNat < s.nn) (hub_lt : ubb.toNat < s.nn)
    (hgua : s.ndMap.get? ua.toNat = some (.bv w eua))
    (hgub : s.ndMap.get? ubb.toNat = some (.bv w eub))
    (hgx : s.ndMap.get? x.toNat = some (.bv w ex))
    (hadd : ∀ env, eu.eval env = eua.eval env + eub.eval env)
    (hnot_op : ndW s.outNd (5 * ua.toNat) = opNot)
    (hnot_arg : ndW s.outNd (5 * ua.toNat + 2) = x.toNat)
    (hfull : ((s.ok0.getD ubb.toNat 0#64 ||| s.ok1.getD ubb.toNat 0#64) &&& mask64 w) = mask64 w)
    (h1eq : (s.ok1.getD ubb.toNat 0#64 &&& mask64 w) = 1#64 &&& mask64 w) :
    ∀ env, eu.eval env = -(ex.eval env) := by
  obtain ⟨_, ex', hgx', hnot_ev⟩ := outDag_inv_not hInv hua_lt hgua hnot_op
  rw [hnot_arg, hgx] at hgx'; cases hgx'
  have hc_ev := outDag_const_val hInv hub_lt hw64 hgub hfull
  intro env
  rw [hadd env, hc_ev env, h1eq, ofNat_and_mask64 hw64, hnot_ev env]
  exact bv_not_add_one_eq_neg (ex.eval env)

public theorem rw_is_neg_of_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec) :
    ∀ xs m Q X, rwIsNegOfSpec xs m Q X → Func.wp Γ rw_is_neg_of_body xs m Q X := by
  rintro ⟨stPtr, u, x, w, ⟨⟩⟩ mem Q X ⟨cfg, s, eu, ex, R, rfl, hCfg, hInv, hm, hu, hx, hgu, hgx, hQ⟩
  unfold Func.wp rw_is_neg_of_body
  have hndCapLt := hCfg.ndCapLt
  have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen
  have hok1Len := hInv.ok1Len
  have hu64 : (BitVec.setWidth 64 u).toNat = u.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hum5 : (BitVec.setWidth 64 u * 5#64).toNat = 5 * u.toNat := by
    rw [BitVec.toNat_mul, hu64]; have h5 : (5#64).toNat = 5 := rfl
    rw [h5, Nat.mod_eq_of_lt (by omega)]; omega
  have hum5_2 : (BitVec.setWidth 64 u * 5#64 + 2#64).toNat = 5 * u.toNat + 2 := by
    rw [BitVec.toNat_add, hum5]; have h2 : (2#64).toNat = 2 := rfl
    rw [h2, Nat.mod_eq_of_lt (by omega)]
  have hum5_3 : (BitVec.setWidth 64 u * 5#64 + 3#64).toNat = 5 * u.toNat + 3 := by
    rw [BitVec.toNat_add, hum5]; have h3 : (3#64).toNat = 3 := rfl
    rw [h3, Nat.mod_eq_of_lt (by omega)]
  have hdu0 : (BitVec.setWidth 64 u * 5#64 * 4#64).toNat / 4 = 5 * u.toNat := by
    rw [bv64_mul4_div4 _ (by rw [hum5]; omega), hum5]
  have hmu0 : (BitVec.setWidth 64 u * 5#64 * 4#64).toNat % 4 = 0 :=
    bv64_mul4_mod4 _ (by rw [hum5]; omega)
  have hdu2 : ((BitVec.setWidth 64 u * 5#64 + 2#64) * 4#64).toNat / 4 = 5 * u.toNat + 2 := by
    rw [bv64_mul4_div4 _ (by rw [hum5_2]; omega), hum5_2]
  have hmu2 : ((BitVec.setWidth 64 u * 5#64 + 2#64) * 4#64).toNat % 4 = 0 :=
    bv64_mul4_mod4 _ (by rw [hum5_2]; omega)
  have hdu3 : ((BitVec.setWidth 64 u * 5#64 + 3#64) * 4#64).toNat / 4 = 5 * u.toNat + 3 := by
    rw [bv64_mul4_div4 _ (by rw [hum5_3]; omega), hum5_3]
  have hmu3 : ((BitVec.setWidth 64 u * 5#64 + 3#64) * 4#64).toNat % 4 = 0 :=
    bv64_mul4_mod4 _ (by rw [hum5_3]; omega)
  have hBox : IsNegOfCtx cfg s u x w eu ex Q mem := ⟨hCfg, hInv, hu, hx, hgu, hgx, hQ⟩
  clear hCfg hInv hgu hgx hQ
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    · ftactic => exact hBox.hQ false (by intro h; cases h)
    · ftactic => exact hBox.hQ false (by intro h; cases h)
    · ftactic =>
        have hw64 : w.toNat ≤ 64 := by bv_omega
        have hu_idx0 : u.toNat * 5 * 4 % 18446744073709551616 / 4 = 5 * u.toNat := by omega
        have hop_add : s.outNd[5 * u.toNat]'(by omega) = 6#32 := by simpa [hu_idx0] using hc
        have hop_eq : ndW s.outNd (5 * u.toNat) = opAdd := by
          unfold ndW; rw [← list_getElem_eq_getD s.outNd (by omega) 0#32]
          exact congrArg BitVec.toNat hop_add
        obtain ⟨hua_lt, hub_lt, eua, eub, hgua, hgub, _, _, _, hadd_eval, _⟩ :=
          outDag_inv_bin hBox.hInv hu hBox.hgu hop_eq (by decide) (by decide)
        have hadd_ev := hadd_eval rfl
        generalize hua_eq : s.outNd[((BitVec.setWidth 64 u * 5#64 + 2#64) * 4#64).toNat / 4]'(by
            rw [hdu2]; omega) = ua
        generalize hub_eq : s.outNd[((BitVec.setWidth 64 u * 5#64 + 3#64) * 4#64).toNat / 4]'(by
            rw [hdu3]; omega) = ubb
        have hua_nat : ua.toNat = ndW s.outNd (5 * u.toNat + 2) := by
          rw [← hua_eq]; unfold ndW; rw [← list_getElem_eq_getD s.outNd (by omega) 0#32]
          simp only [hdu2]
        have hub_nat : ubb.toNat = ndW s.outNd (5 * u.toNat + 3) := by
          rw [← hub_eq]; unfold ndW; rw [← list_getElem_eq_getD s.outNd (by omega) 0#32]
          simp only [hdu3]
        have hua_lt' : ua.toNat < s.nn := by rw [hua_nat]; omega
        have hub_lt' : ubb.toNat < s.nn := by rw [hub_nat]; omega
        have hSem : s.ndMap.get? ua.toNat = some (.bv w.toNat eua) ∧
            s.ndMap.get? ubb.toNat = some (.bv w.toNat eub) ∧
            (∀ env, eu.eval env = eua.eval env + eub.eval env) :=
          ⟨by rwa [hua_nat], by rwa [hub_nat], hadd_ev⟩
        clear hadd_eval hadd_ev hgua hgub hua_eq hub_eq hua_nat hub_nat hua_lt hub_lt hop_add
          hop_eq hc hdu0 hmu0 hdu2 hmu2 hdu3 hmu3 hu64 hum5 hum5_2 hum5_3 hu_idx0
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp only [rwMask64Spec]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ => mJ = mem) ?_ ?_
            · intro _J _ mJ rfl
              have hub64 : (BitVec.setWidth 64 ubb).toNat = ubb.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
              have hubm5 : (BitVec.setWidth 64 ubb * 5#64).toNat = 5 * ubb.toNat := by
                rw [BitVec.toNat_mul, hub64]; have h5 : (5#64).toNat = 5 := rfl
                rw [h5, Nat.mod_eq_of_lt (by omega)]; omega
              have hubm5_2 : (BitVec.setWidth 64 ubb * 5#64 + 2#64).toNat = 5 * ubb.toNat + 2 := by
                rw [BitVec.toNat_add, hubm5]; have h2 : (2#64).toNat = 2 := rfl
                rw [h2, Nat.mod_eq_of_lt (by omega)]
              have hdb0 : (BitVec.setWidth 64 ubb * 5#64 * 4#64).toNat / 4 = 5 * ubb.toNat := by
                rw [bv64_mul4_div4 _ (by rw [hubm5]; omega), hubm5]
              have hmb0 : (BitVec.setWidth 64 ubb * 5#64 * 4#64).toNat % 4 = 0 :=
                bv64_mul4_mod4 _ (by rw [hubm5]; omega)
              have hdb2 : ((BitVec.setWidth 64 ubb * 5#64 + 2#64) * 4#64).toNat / 4 =
                  5 * ubb.toNat + 2 := by
                rw [bv64_mul4_div4 _ (by rw [hubm5_2]; omega), hubm5_2]
              have hmb2 : ((BitVec.setWidth 64 ubb * 5#64 + 2#64) * 4#64).toNat % 4 = 0 :=
                bv64_mul4_mod4 _ (by rw [hubm5_2]; omega)
              have hua64 : (BitVec.setWidth 64 ua).toNat = ua.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
              have hda8 : (BitVec.setWidth 64 ua * 8#64).toNat / 8 = ua.toNat := by
                rw [bv64_mul8_div8 _ (by rw [hua64]; omega), hua64]
              have hma8 : (BitVec.setWidth 64 ua * 8#64).toNat % 8 = 0 :=
                bv64_mul8_mod8 _ (by rw [hua64]; omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i hnot_op
                    have hb0 : ubb.toNat * 5 * 4 % 18446744073709551616 / 4 =
                        5 * ubb.toNat := by omega
                    have hb2 : (ubb.toNat % 18446744073709551616 * 5 + 2) * 4 %
                        18446744073709551616 / 4 = 5 * ubb.toNat + 2 := by omega
                    have hnot_op' : s.outNd[5 * ubb.toNat]'(by omega) = 10#32 := by
                      simpa [hb0] using hnot_op
                    have hnot_arg' : s.outNd[5 * ubb.toNat + 2]'(by omega) = x := by
                      simpa [hb2] using hc
                    refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, ua, w, ()) mJ _ X ?_)
                    refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hua_lt', ?_⟩
                    intro isc hisc
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hisc_t : isc = true := by assumption
                          have h1eq : (s.ok1[ua.toNat]'(by omega) &&& mask64 w.toNat) =
                              1#64 &&& mask64 w.toNat := by assumption
                          have ⟨_, hfull⟩ := hisc hisc_t
                          have ⟨hgua, hgub, hadd⟩ := hSem
                          refine hBox.hQ true (fun _ => ⟨hw64,
                            is_neg_of_sound hBox.hInv hw64 hub_lt' hua_lt' hgub hgua hBox.hgx
                              (fun env => by rw [hadd env, BitVec.add_comm])
                              (by unfold ndW
                                  rw [← list_getElem_eq_getD s.outNd (by omega) 0#32]
                                  exact congrArg BitVec.toNat hnot_op')
                              (by unfold ndW
                                  rw [← list_getElem_eq_getD s.outNd (by omega) 0#32]
                                  exact congrArg BitVec.toNat hnot_arg')
                              hfull
                              (by rw [← list_getElem_eq_getD s.ok1
                                    (show ua.toNat < s.ok1.length by rw [hok1Len]; omega) 0#64]
                                  exact h1eq)⟩)
                      · ftactic => exact hBox.hQ false (by intro h; cases h)
                      · ftactic => exact hBox.hQ false (by intro h; cases h)
                · ftactic => exact hBox.hQ false (by intro h; cases h)
                · ftactic => exact hBox.hQ false (by intro h; cases h)
            · intro J hJ
              have hua64 : (BitVec.setWidth 64 ua).toNat = ua.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
              have huam5 : (BitVec.setWidth 64 ua * 5#64).toNat = 5 * ua.toNat := by
                rw [BitVec.toNat_mul, hua64]; have h5 : (5#64).toNat = 5 := rfl
                rw [h5, Nat.mod_eq_of_lt (by omega)]; omega
              have huam5_2 : (BitVec.setWidth 64 ua * 5#64 + 2#64).toNat = 5 * ua.toNat + 2 := by
                rw [BitVec.toNat_add, huam5]; have h2 : (2#64).toNat = 2 := rfl
                rw [h2, Nat.mod_eq_of_lt (by omega)]
              have hda0 : (BitVec.setWidth 64 ua * 5#64 * 4#64).toNat / 4 = 5 * ua.toNat := by
                rw [bv64_mul4_div4 _ (by rw [huam5]; omega), huam5]
              have hma0 : (BitVec.setWidth 64 ua * 5#64 * 4#64).toNat % 4 = 0 :=
                bv64_mul4_mod4 _ (by rw [huam5]; omega)
              have hda2 : ((BitVec.setWidth 64 ua * 5#64 + 2#64) * 4#64).toNat / 4 =
                  5 * ua.toNat + 2 := by
                rw [bv64_mul4_div4 _ (by rw [huam5_2]; omega), huam5_2]
              have hma2 : ((BitVec.setWidth 64 ua * 5#64 + 2#64) * 4#64).toNat % 4 = 0 :=
                bv64_mul4_mod4 _ (by rw [huam5_2]; omega)
              have hub64 : (BitVec.setWidth 64 ubb).toNat = ubb.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
              have hdb8 : (BitVec.setWidth 64 ubb * 8#64).toNat / 8 = ubb.toNat := by
                rw [bv64_mul8_div8 _ (by rw [hub64]; omega), hub64]
              have hmb8 : (BitVec.setWidth 64 ubb * 8#64).toNat % 8 = 0 :=
                bv64_mul8_mod8 _ (by rw [hub64]; omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i hnot_op
                    have ha0 : ua.toNat * 5 * 4 % 18446744073709551616 / 4 =
                        5 * ua.toNat := by omega
                    have ha2 : (ua.toNat % 18446744073709551616 * 5 + 2) * 4 %
                        18446744073709551616 / 4 = 5 * ua.toNat + 2 := by omega
                    have hnot_op' : s.outNd[5 * ua.toNat]'(by omega) = 10#32 := by
                      simpa [ha0] using hnot_op
                    have hnot_arg' : s.outNd[5 * ua.toNat + 2]'(by omega) = x := by
                      simpa [ha2] using hc
                    refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, ubb, w, ()) mem _ X ?_)
                    refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hub_lt', ?_⟩
                    intro isc hisc
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hisc_t : isc = true := by assumption
                          have h1eq : (s.ok1[ubb.toNat]'(by omega) &&& mask64 w.toNat) =
                              1#64 &&& mask64 w.toNat := by assumption
                          have ⟨_, hfull⟩ := hisc hisc_t
                          have ⟨hgua, hgub, hadd⟩ := hSem
                          refine hBox.hQ true (fun _ => ⟨hw64,
                            is_neg_of_sound hBox.hInv hw64 hua_lt' hub_lt' hgua hgub hBox.hgx hadd
                              (by unfold ndW; rw [← list_getElem_eq_getD s.outNd (by omega) 0#32]
                                  exact congrArg BitVec.toNat hnot_op')
                              (by unfold ndW; rw [← list_getElem_eq_getD s.outNd (by omega) 0#32]
                                  exact congrArg BitVec.toNat hnot_arg')
                              hfull
                              (by rw [← list_getElem_eq_getD s.ok1
                                    (show ubb.toNat < s.ok1.length by rw [hok1Len]; omega) 0#64]
                                  exact h1eq)⟩)
                      · ftactic => exact hJ () mem rfl
                      · ftactic => exact hJ () mem rfl
                · ftactic => exact hJ () mem rfl
                · ftactic => exact hJ () mem rfl

end

end LeanQbe.T.Examples.Bitblast.Rewrite
