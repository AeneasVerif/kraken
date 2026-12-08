/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs2b
public import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs3a
public import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs3c
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.C0Step

/-!
# `Bitblast.Rewrite.Proofs4a`: WP Proofs for `rw_step_node` & `rw_dce_pack`

Proves `Func.wp` (`<= std3`, `0` `sorry`) for:
1. `rw_step_node`: translates input node `i` through all `32` `BVP1` opcodes while maintaining
   `MapInv` (`ProgNodeEquiv` between input DAG and rewritten output DAG).
2. `rw_dce_pack`: backward reachability DCE + prefix-sum remapping + little-endian `BVP1`
   serialization, proving `ValidBVP1 outBs` and exact semantic equivalence via `validBVP1_parse`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap Std.Tactic.BVDecide LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Rewrite.Program

public section

/-! ## 1. Semantic Equivalence, `MapInv`, & Function Contracts -/

/-- Exact semantic equivalence between two decoded `BVP1` nodes of matching sort/width. -/
inductive ProgNodeEquiv : ProgNode → ProgNode → Prop
  | bv {w : Nat} (e1 e2 : BVExpr w) (h : ∀ env, e1.eval env = e2.eval env) :
      ProgNodeEquiv (.bv w e1) (.bv w e2)
  | bool (e1 e2 : BVLogicalExpr) (h : ∀ env, e1.eval env = e2.eval env) :
      ProgNodeEquiv (.bool e1) (.bool e2)

/-- Input-to-output DAG map invariant for nodes `0 .. k - 1`. -/
structure MapInv (cfg : RwCfg) (inNodes : BinTree ProgNode) (s : RwState)
    (mp : List (BitVec 32)) (k : Nat) : Prop where
  mpLen : mp.length = u32At cfg.inBs 3
  mapped : ∀ j < k,
    let m := (mp.getD j 0#32).toNat
    m < s.nn ∧ ∃ ndIn ndOut,
      inNodes.get? j = some ndIn ∧ s.ndMap.get? m = some ndOut ∧
      ProgNodeEquiv ndOut ndIn

theorem MapInv.mono {cfg : RwCfg} {inNodes : BinTree ProgNode} {s s' : RwState}
    {mp : List (BitVec 32)} {k : Nat} (h : MapInv cfg inNodes s mp k)
    (hExt : OutDagExt s s') : MapInv cfg inNodes s' mp k :=
  ⟨h.mpLen, fun j hj => by
    obtain ⟨hm, ndIn, ndOut, hin, hout, heq⟩ := h.mapped j hj
    exact ⟨Nat.lt_of_lt_of_le hm hExt.nnLe, ndIn, ndOut, hin,
      by rw [(hExt.ndEq _ hm).2]; exact hout, heq⟩⟩

@[expose] def rwStepNodeSpec : Spec [i64, i32] [i32] :=
  fun ⟨stPtr, i, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (inCw : BinTree Nat) (inNodes : BinTree ProgNode) (inProg : BVLogicalExpr)
      (s : RwState) (mp : List (BitVec 32)) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧
      ParsedBVP1 cfg.inBs cfg.vars inCw inNodes inProg ∧
      MapInv cfg inNodes s mp i.toNat ∧
      i.toNat < u32At cfg.inBs 3 ∧
      (RwMem cfg s ⋆ bytes cfg.inPtr cfg.inBs ⋆ array (t := i32) cfg.mpPtr mp ⋆ R) mem ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' →
        (RwMem cfg s' ⋆ bytes cfg.inPtr cfg.inBs ⋆ array (t := i32) cfg.mpPtr mp ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧
          ∃ ndIn ndOut, inNodes.get? i.toNat = some ndIn ∧
            s'.ndMap.get? res.toNat = some ndOut ∧ ProgNodeEquiv ndOut ndIn) →
        Q (res, ()) mem'

@[expose] def rwDcePackSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun ⟨stPtr, outPtr, outCap, outRoot, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (eRoot : BVLogicalExpr)
      (outBs : List UInt8) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧
      outRoot.toNat < s.nn ∧ s.ndMap.get? outRoot.toNat = some (.bool eRoot) ∧
      outCap.toNat = outBs.length ∧ outBs.length < 2 ^ 60 ∧
      (RwMem cfg s ⋆ bytes cfg.inPtr cfg.inBs ⋆ bytes outPtr outBs ⋆ R) mem ∧
      ∀ (ret : BitVec 64) (ok0' ok1' : List (BitVec 64)) (outBs' : List UInt8) (mem' : Mem 64),
        ok0'.length = cfg.ndCap → ok1'.length = cfg.ndCap → outBs'.length = outBs.length →
        (RwMem cfg { s with ok0 := ok0', ok1 := ok1' } ⋆ bytes cfg.inPtr cfg.inBs ⋆
          bytes outPtr outBs' ⋆ R) mem' →
        (ret ≠ 0#64 → ret.toNat ≤ outBs'.length ∧
          ∃ outProg : BVLogicalExpr,
            BVProg.parse (outBs'.take ret.toNat) = some outProg ∧
            ∀ env, outProg.eval env = eRoot.eval env) →
        Q (ret, ()) mem'

end

/-! ## 2. Pure Helper Lemmas for `rw_step_node` -/

private theorem readConstNatAux_le64 {cw : BinTree Nat} {a w : Nat}
    (hw : w ≤ 64)
    (hget : ∀ k < (w + 31) / 32, ∃ v < 2 ^ 32, cw.get? (a + k) = some v) :
    let nw := (w + 31) / 32
    let v0 : BitVec 64 := if 1 ≤ nw then BitVec.ofNat 64 ((cw.get? a).getD 0) else 0#64
    let v1 : BitVec 64 :=
      if 2 ≤ nw then v0 ||| (BitVec.ofNat 64 ((cw.get? (a + 1)).getD 0) <<< (32 : Nat))
      else v0
    readConstNatAux cw a nw 0 = some v1.toNat := by
  have hnw : (w + 31) / 32 = 0 ∨ (w + 31) / 32 = 1 ∨ (w + 31) / 32 = 2 := by omega
  rcases hnw with h | h | h
  · simp [h, readConstNatAux]
  · obtain ⟨w0, hw0lt, hw0⟩ := hget 0 (by omega)
    simp only [Nat.add_zero] at hw0
    simp only [h, show 1 ≤ 1 by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, readConstNatAux,
      Nat.add_zero, Nat.zero_mul, Nat.zero_add, hw0, Option.getD_some, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : w0 < 2 ^ 64)]
  · obtain ⟨w0, hw0lt, hw0⟩ := hget 0 (by omega)
    obtain ⟨w1, hw1lt, hw1⟩ := hget 1 (by omega)
    simp only [Nat.add_zero] at hw0
    simp only [h, show 1 ≤ 2 by omega, show 2 ≤ 2 by omega, ↓reduceIte, readConstNatAux,
      Nat.add_zero, Nat.zero_mul, Nat.zero_add, hw0, hw1, Option.getD_some]
    congr 1
    have hsh : (BitVec.ofNat 64 w1 <<< (32 : Nat)).toNat = w1 * 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    apply Nat.eq_of_testBit_eq; intro j
    rw [BitVec.toNat_or, Nat.testBit_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsh]
    have hb : u32Bound = 2 ^ 32 := rfl
    rw [hb]
    by_cases hj : j < 32
    · have h1 : (w1 * 2 ^ 32).testBit j = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hp : 2 ^ 32 = 2 ^ j * 2 ^ (32 - j) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hp, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ j), Nat.mul_assoc,
          Nat.mul_div_right _ (Nat.two_pow_pos j)]
        have hs : 32 - j = (32 - j - 1) + 1 := by omega
        rw [hs, Nat.pow_succ, ← Nat.mul_assoc, Nat.and_comm 1, Nat.and_one_is_mod,
          Nat.mul_mod_left]; rfl
      have h2 : (w1 * 2 ^ 32 + w0).testBit j = w0.testBit j := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hp : 2 ^ 32 = 2 ^ j * 2 ^ (32 - j) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hm : w1 * 2 ^ 32 = (w1 * 2 ^ (32 - j)) * 2 ^ j := by rw [hp]; ac_rfl
        rw [hm, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
        have hs : 32 - j = (32 - j - 1) + 1 := by omega
        rw [hs, Nat.pow_succ, ← Nat.mul_assoc, Nat.and_comm 1, Nat.and_one_is_mod,
          Nat.and_comm 1, Nat.and_one_is_mod, Nat.add_mul_mod_self_right]
      rw [h1, Bool.or_false, h2]
    · have h0 : w0.testBit j = false := by
        have hpow : 2 ^ 32 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hw0lt hpow)]; rfl
      have hp : 2 ^ j = 2 ^ 32 * 2 ^ (j - 32) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have h2 : (w1 * 2 ^ 32 + w0).testBit j = (w1 * 2 ^ 32).testBit j := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32),
          Nat.div_eq_of_lt hw0lt, Nat.zero_add, Nat.mul_div_cancel _ (Nat.two_pow_pos 32)]
      rw [h0, Bool.false_or, h2]

private theorem mapInv_bv {cfg : RwCfg} {inNodes : BinTree ProgNode} {s : RwState}
    {mp : List (BitVec 32)} {k j w : Nat} {eIn : BVExpr w}
    (hMap : MapInv cfg inNodes s mp k) (hj : j < k)
    (hin : inNodes.get? j = some (.bv w eIn)) :
    let m := (mp.getD j 0#32).toNat
    m < s.nn ∧ ∃ eOut : BVExpr w, s.ndMap.get? m = some (.bv w eOut) ∧
      ∀ env, eOut.eval env = eIn.eval env := by
  obtain ⟨hm, ndIn, ndOut, h1, h2, heq⟩ := hMap.mapped j hj
  rw [hin] at h1; cases h1
  cases heq with
  | bv e1 _ h => exact ⟨hm, e1, h2, h⟩

private theorem mapInv_bool {cfg : RwCfg} {inNodes : BinTree ProgNode} {s : RwState}
    {mp : List (BitVec 32)} {k j : Nat} {eIn : BVLogicalExpr}
    (hMap : MapInv cfg inNodes s mp k) (hj : j < k)
    (hin : inNodes.get? j = some (.bool eIn)) :
    let m := (mp.getD j 0#32).toNat
    m < s.nn ∧ ∃ eOut : BVLogicalExpr, s.ndMap.get? m = some (.bool eOut) ∧
      ∀ env, eOut.eval env = eIn.eval env := by
  obtain ⟨hm, ndIn, ndOut, h1, h2, heq⟩ := hMap.mapped j hj
  rw [hin] at h1; cases h1
  cases heq with
  | bool e1 _ h => exact ⟨hm, e1, h2, h⟩

private theorem validNodeAt_children {bs : List UInt8} {nv nc i : Nat}
    (hv : validNodeAt bs nv nc i = true) :
    let base := nodesOff nv nc + 5 * i
    let op := u32At bs base
    let w := u32At bs (base + 1)
    let a := u32At bs (base + 2)
    let b := u32At bs (base + 3)
    let c := u32At bs (base + 4)
    op < 32 ∧
    (op = opVar → a < nv ∧ u32At bs (8 + 2 * a + 1) = w) ∧
    (op = opConst → (w + 31) / 32 > 0 → a ≤ nc ∧ (w + 31) / 32 ≤ nc - a) ∧
    (op = opExtract → b < i) ∧
    (opAnd ≤ op ∧ op ≤ opUmod → a < i ∧ b < i) ∧
    (opNot ≤ op ∧ op ≤ opCpop → a < i) ∧
    (op = opAppend → a < i ∧ b < i) ∧
    (op = opReplicate → a < i) ∧
    (opShl ≤ op ∧ op ≤ opAshr → a < i ∧ b < i) ∧
    (opEq ≤ op → w = 1) ∧
    (opEq ≤ op ∧ op ≤ opUlt → a < i ∧ b < i) ∧
    (op = opGetLsbD → a < i) ∧
    (op = opBConst → a < 2) ∧
    (op = opBNot → a < i) ∧
    (opGateAnd ≤ op ∧ op ≤ opGateOr → a < i ∧ b < i) ∧
    (op = opIte → a < i ∧ b < i ∧ c < i) := by
  unfold validNodeAt at hv
  simp only [opVar, opConst, opExtract, opAnd, opUmod, opNot, opCpop, opAppend, opReplicate,
    opShl, opAshr, opEq, opUlt, opGetLsbD, opBConst, opBNot, opGateAnd, opGateOr, opIte] at hv ⊢
  repeat (split at hv <;> simp_all only [Bool.false_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.or_eq_true, Bool.and_eq_true, not_lt, not_le])
  all_goals grind

private theorem validNodeAt_mp_lt {bs : List UInt8} {nv nc i : Nat}
    (hv : validNodeAt bs nv nc i = true) :
    let base := nodesOff nv nc + 5 * i
    let op := u32At bs base
    (3 ≤ op ∧ op ≠ 25 → u32At bs (base + 2) < i) ∧
    (op = 2 ∨ (3 ≤ op ∧ op ≤ 9) ∨ op = 17 ∨ (19 ≤ op ∧ op ≤ 23) ∨ 27 ≤ op →
      u32At bs (base + 3) < i) := by
  have h := validNodeAt_children hv
  dsimp only at h ⊢
  generalize u32At bs (nodesOff nv nc + 5 * i) = op at *
  generalize u32At bs (nodesOff nv nc + 5 * i + 2) = a at *
  generalize u32At bs (nodesOff nv nc + 5 * i + 3) = b at *
  simp only [opExtract, opAnd, opUmod, opNot, opCpop, opAppend, opReplicate, opShl, opAshr,
    opEq, opUlt, opGetLsbD, opBNot, opGateAnd, opGateOr, opIte] at *
  omega

/-! ## 3. Context Box & Opcode-Group Helpers for `rw_step_node` -/

private abbrev stepBase (inBs : List UInt8) (i : BitVec 32) : Nat :=
  nodesOff (u32At inBs 2) (u32At inBs 4) + 5 * i.toNat

private abbrev stepOp (inBs : List UInt8) (i : BitVec 32) : Nat := u32At inBs (stepBase inBs i)
private abbrev stepW  (inBs : List UInt8) (i : BitVec 32) : Nat := u32At inBs (stepBase inBs i + 1)
private abbrev stepA  (inBs : List UInt8) (i : BitVec 32) : Nat := u32At inBs (stepBase inBs i + 2)
private abbrev stepB  (inBs : List UInt8) (i : BitVec 32) : Nat := u32At inBs (stepBase inBs i + 3)
private abbrev stepC  (inBs : List UInt8) (i : BitVec 32) : Nat := u32At inBs (stepBase inBs i + 4)
private abbrev stepNw (inBs : List UInt8) (i : BitVec 32) : Nat := (stepW inBs i + 31) / 32

private abbrev stepFrame (cfg : RwCfg) (mp : List (BitVec 32)) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  bytes cfg.inPtr cfg.inBs ⋆ array (t := i32) cfg.mpPtr mp ⋆ R

private theorem stepFrame_mem {cfg : RwCfg} {s : RwState} {mp : List (BitVec 32)}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmR : (RwMem cfg s ⋆ bytes cfg.inPtr cfg.inBs ⋆ array (t := i32) cfg.mpPtr mp ⋆ R) mem) :
    (RwMem cfg s ⋆ stepFrame cfg mp R) mem := by
  unfold stepFrame; framecalc using hmR

private structure StepWords (inBs : List UInt8) (i op32 w32 a32 b32 c32 : BitVec 32) : Prop where
  op_n : op32.toNat = stepOp inBs i
  w_n  : w32.toNat = stepW inBs i
  a_n  : a32.toNat = stepA inBs i
  b_n  : b32.toNat = stepB inBs i
  c_n  : c32.toNat = stepC inBs i

private structure StepNodeCtx (cfg : RwCfg) (inCw : BinTree Nat) (inNodes : BinTree ProgNode)
    (inProg : BVLogicalExpr) (s : RwState) (mp : List (BitVec 32)) (i : BitVec 32)
    (ndIn : ProgNode) (R : Mem 64 → Prop) (Q : BitVec 32 × PUnit → Mem 64 → Prop) : Prop where
  hCfg : RwCfgWf cfg
  hInv : OutDagInv cfg s
  hParsed : ParsedBVP1 cfg.inBs cfg.vars inCw inNodes inProg
  hMap : MapInv cfg inNodes s mp i.toNat
  hi : i.toNat < u32At cfg.inBs 3
  hndIn : inNodes.get? i.toNat = some ndIn
  hdecIn :
    decodeNode cfg.vars inCw inNodes (stepOp cfg.inBs i) (stepW cfg.inBs i)
      (stepA cfg.inBs i) (stepB cfg.inBs i) (stepC cfg.inBs i) = some ndIn
  hQ : ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
    OutDagInv cfg s' → OutDagExt s s' →
    (RwMem cfg s' ⋆ bytes cfg.inPtr cfg.inBs ⋆ array (t := i32) cfg.mpPtr mp ⋆ R) mem' →
    (res ≠ rwErr → res.toNat < s'.nn ∧
      ∃ ndIn' ndOut, inNodes.get? i.toNat = some ndIn' ∧
        s'.ndMap.get? res.toNat = some ndOut ∧ ProgNodeEquiv ndOut ndIn') →
    Q (res, ()) mem'

private theorem StepNodeCtx.mapPost {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {Q K : BitVec 32 × PUnit → Mem 64 → Prop}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R Q)
    (hKQ : ∀ res m', Q (res, ()) m' → K (res, ()) m') :
    StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K :=
  { hBox with hQ := fun res s' m' h1 h2 h3 h4 => hKQ res m' (hBox.hQ res s' m' h1 h2 h3 h4) }

private theorem StepNodeCtx.vnode {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {Q : BitVec 32 × PUnit → Mem 64 → Prop}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R Q) :
    let op := stepOp cfg.inBs i
    let w := stepW cfg.inBs i
    let a := stepA cfg.inBs i
    let b := stepB cfg.inBs i
    let c := stepC cfg.inBs i
    op < 32 ∧
    (op = opVar → a < u32At cfg.inBs 2 ∧ u32At cfg.inBs (8 + 2 * a + 1) = w) ∧
    (op = opConst → (w + 31) / 32 > 0 →
      a ≤ u32At cfg.inBs 4 ∧ (w + 31) / 32 ≤ u32At cfg.inBs 4 - a) ∧
    (op = opExtract → b < i.toNat) ∧
    (opAnd ≤ op ∧ op ≤ opUmod → a < i.toNat ∧ b < i.toNat) ∧
    (opNot ≤ op ∧ op ≤ opCpop → a < i.toNat) ∧
    (op = opAppend → a < i.toNat ∧ b < i.toNat) ∧
    (op = opReplicate → a < i.toNat) ∧
    (opShl ≤ op ∧ op ≤ opAshr → a < i.toNat ∧ b < i.toNat) ∧
    (opEq ≤ op → w = 1) ∧
    (opEq ≤ op ∧ op ≤ opUlt → a < i.toNat ∧ b < i.toNat) ∧
    (op = opGetLsbD → a < i.toNat) ∧
    (op = opBConst → a < 2) ∧
    (op = opBNot → a < i.toNat) ∧
    (opGateAnd ≤ op ∧ op ≤ opGateOr → a < i.toNat ∧ b < i.toNat) ∧
    (op = opIte → a < i.toNat ∧ b < i.toNat ∧ c < i.toNat) :=
  validNodeAt_children (hBox.hParsed.valid.nodes_ok i.toNat hBox.hi)

private theorem StepNodeCtx.finBv {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {Q : BitVec 32 × PUnit → Mem 64 → Prop}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R Q)
    {ew : Nat} (eIn : BVExpr ew) (hnd : ndIn = .bv ew eIn)
    (res : BitVec 32) (s' : RwState) (m' : Mem 64)
    (hInv' : OutDagInv cfg s') (hExt' : OutDagExt s s')
    (hm' : (RwMem cfg s' ⋆ stepFrame cfg mp R) m')
    (hr : res ≠ rwErr → res.toNat < s'.nn ∧ ∃ e' : BVExpr ew,
      s'.ndMap.get? res.toNat = some (.bv ew e') ∧ ∀ env, e'.eval env = eIn.eval env) :
    Q (res, ()) m' :=
  hBox.hQ res s' m' hInv' hExt' (by unfold stepFrame at hm'; framecalc using hm') fun hne => by
    obtain ⟨hlt, e', hgr, hev⟩ := hr hne
    exact ⟨hlt, ndIn, .bv ew e', hBox.hndIn, hgr, by rw [hnd]; exact .bv e' eIn hev⟩

private theorem StepNodeCtx.finBool {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {Q : BitVec 32 × PUnit → Mem 64 → Prop}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R Q)
    (eIn : BVLogicalExpr) (hnd : ndIn = .bool eIn)
    (res : BitVec 32) (s' : RwState) (m' : Mem 64)
    (hInv' : OutDagInv cfg s') (hExt' : OutDagExt s s')
    (hm' : (RwMem cfg s' ⋆ stepFrame cfg mp R) m')
    (hr : res ≠ rwErr → res.toNat < s'.nn ∧ ∃ e' : BVLogicalExpr,
      s'.ndMap.get? res.toNat = some (.bool e') ∧ ∀ env, e'.eval env = eIn.eval env) :
    Q (res, ()) m' :=
  hBox.hQ res s' m' hInv' hExt' (by unfold stepFrame at hm'; framecalc using hm') fun hne => by
    obtain ⟨hlt, e', hgr, hev⟩ := hr hne
    exact ⟨hlt, ndIn, .bool e', hBox.hndIn, hgr, by rw [hnd]; exact .bool e' eIn hev⟩

private theorem step_mp_idx (k : BitVec 32) :
    (BitVec.setWidth 64 k * 4#64).toNat / 4 = k.toNat ∧
    (BitVec.setWidth 64 k * 4#64).toNat % 4 = 0 := by
  have hk64 : (BitVec.setWidth 64 k).toNat = k.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have h4 : (4#64).toNat = 4 := rfl
  rw [BitVec.toNat_mul, hk64, h4, Nat.mod_eq_of_lt (by omega)]; omega

private theorem mp_getElem_eq_getD {mp : List (BitVec 32)} {k : BitVec 32} {n : Nat}
    (hk : k.toNat = n) (hlt : k.toNat < mp.length) :
    mp[k.toNat]'hlt = mp.getD n 0#32 := by
  rw [List.getD_eq_getElem?_getD, ← hk, List.getElem?_eq_getElem hlt]; rfl

private theorem step_mp_a {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)}
    {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {Q : BitVec 32 × PUnit → Mem 64 → Prop}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R Q)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hop : 3 ≤ op32.toNat ∧ op32.toNat ≠ 25) :
    ∃ hlt : a32.toNat < mp.length, mp[a32.toNat]'hlt = mp.getD (stepA cfg.inBs i) 0#32 := by
  have ha_i := (validNodeAt_mp_lt (hBox.hParsed.valid.nodes_ok i.toNat hBox.hi)).1
    (by have h := hw.op_n; dsimp only [stepOp, stepBase] at h; rw [← h]; exact hop)
  have hlt : a32.toNat < mp.length := by
    rw [hBox.hMap.mpLen, hw.a_n]; exact Nat.lt_trans ha_i hBox.hi
  exact ⟨hlt, mp_getElem_eq_getD hw.a_n hlt⟩

private theorem step_mp_b {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)}
    {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {Q : BitVec 32 × PUnit → Mem 64 → Prop}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R Q)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hop : op32.toNat = 2 ∨ (3 ≤ op32.toNat ∧ op32.toNat ≤ 9) ∨ op32.toNat = 17 ∨
      (19 ≤ op32.toNat ∧ op32.toNat ≤ 23) ∨ 27 ≤ op32.toNat) :
    ∃ hlt : b32.toNat < mp.length, mp[b32.toNat]'hlt = mp.getD (stepB cfg.inBs i) 0#32 := by
  have hb_i := (validNodeAt_mp_lt (hBox.hParsed.valid.nodes_ok i.toNat hBox.hi)).2
    (by have h := hw.op_n; dsimp only [stepOp, stepBase] at h; rw [← h]; exact hop)
  have hlt : b32.toNat < mp.length := by
    rw [hBox.hMap.mpLen, hw.b_n]; exact Nat.lt_trans hb_i hBox.hi
  exact ⟨hlt, mp_getElem_eq_getD hw.b_n hlt⟩

private theorem step_mp_ab {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)}
    {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {Q : BitVec 32 × PUnit → Mem 64 → Prop}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R Q)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hop : (3 ≤ op32.toNat ∧ op32.toNat ≤ 9) ∨ op32.toNat = 17 ∨
      (19 ≤ op32.toNat ∧ op32.toNat ≤ 23) ∨ 27 ≤ op32.toNat) :
    ∃ (ha : a32.toNat < mp.length) (hb : b32.toNat < mp.length),
      mp[a32.toNat]'ha = mp.getD (stepA cfg.inBs i) 0#32 ∧
      mp[b32.toNat]'hb = mp.getD (stepB cfg.inBs i) 0#32 := by
  obtain ⟨ha, hma⟩ := step_mp_a hBox hw (by omega)
  obtain ⟨hb, hmb⟩ := step_mp_b hBox hw (.inr hop)
  exact ⟨ha, hb, hma, hmb⟩

private theorem step_mp_c {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)}
    {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {Q : BitVec 32 × PUnit → Mem 64 → Prop}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R Q)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32) (hop : op32.toNat = 31) :
    ∃ hlt : c32.toNat < mp.length, mp[c32.toNat]'hlt = mp.getD (stepC cfg.inBs i) 0#32 := by
  have hc_i := (hBox.vnode.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by rw [← hw.op_n, hop]; rfl)).2.2
  have hlt : c32.toNat < mp.length := by
    rw [hBox.hMap.mpLen, hw.c_n]; exact Nat.lt_trans hc_i hBox.hi
  exact ⟨hlt, mp_getElem_eq_getD hw.c_n hlt⟩

/-- Pure helper for `rw_step_node`: updates `outCw` at `s.nc .. s.nc + nw - 1` for `w > 64`. -/
private theorem outDagInv_add_cwords {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {nw : Nat} (hcap : s.nc + nw ≤ cfg.cwCap)
    (outCw' : List (BitVec 32)) (hlen : outCw'.length = cfg.cwCap)
    (hkeep : ∀ j < s.nc, outCw'.getD j 0#32 = s.outCw.getD j 0#32)
    (cwMap' : BinTree Nat)
    (hmapOld : ∀ j < s.nc, cwMap'.get? j = s.cwMap.get? j)
    (hmapNew : ∀ j, s.nc ≤ j → j < s.nc + nw →
      cwMap'.get? j = some (outCw'.getD j 0#32).toNat) :
    let s' : RwState := { s with nc := s.nc + nw, outCw := outCw', cwMap := cwMap' }
    OutDagInv cfg s' ∧ OutDagExt s s' := by
  intro s'
  have hcw' : ∀ j < s.nc + nw, cwMap'.get? j = some (outCw'.getD j 0#32).toNat := by
    intro j hj
    by_cases hlt : j < s.nc
    · rw [hmapOld j hlt, hkeep j hlt]; exact hInv.cwGet j hlt
    · exact hmapNew j (by omega) hj
  have hnodeDec' : ∀ i < s.nn,
      ∃ nd, s.ndMap.get? i = some nd ∧
        decodeNode cfg.vars cwMap' s.ndMap (ndW s.outNd (5 * i)) (ndW s.outNd (5 * i + 1))
          (ndW s.outNd (5 * i + 2)) (ndW s.outNd (5 * i + 3))
          (ndW s.outNd (5 * i + 4)) = some nd ∧
        (ndW s.outNd (5 * i) < opEq →
          ∃ e, nd = .bv (ndW s.outNd (5 * i + 1)) e ∧
            ∀ env, KnownBitsSound (ndW s.outNd (5 * i + 1))
              (s.ok0.getD i 0#64) (s.ok1.getD i 0#64) (e.eval env)) ∧
        (opEq ≤ ndW s.outNd (5 * i) → ∃ e, nd = .bool e) := by
    intro i hi
    obtain ⟨nd, hnd, hdec, hbv, hbl⟩ := hInv.nodeDec i hi
    refine ⟨nd, hnd, ?_, hbv, hbl⟩
    by_cases hc : ndW s.outNd (5 * i) = opConst
    · have hwf := (hInv.nodeWf i hi).2.2.1 hc
      rw [hc, show opConst = 1 from rfl, decodeNode_1] at hdec ⊢
      have hcongr : readConstNatAux cwMap' (ndW s.outNd (5 * i + 2))
            ((ndW s.outNd (5 * i + 1) + 31) / 32) 0 =
          readConstNatAux s.cwMap (ndW s.outNd (5 * i + 2))
            ((ndW s.outNd (5 * i + 1) + 31) / 32) 0 := by
        apply readConstNatAux_congr; intro k hk
        have ⟨_, _⟩ := hwf (by omega)
        exact hmapOld _ (by omega)
      rw [hcongr]; exact hdec
    · have hop_lt := (hInv.nodeWf i hi).1
      have hne1 : ndW s.outNd (5 * i) ≠ 1 := hc
      have hdec_eq : decodeNode cfg.vars cwMap' s.ndMap (ndW s.outNd (5 * i))
            (ndW s.outNd (5 * i + 1)) (ndW s.outNd (5 * i + 2))
            (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4)) =
          decodeNode cfg.vars s.cwMap s.ndMap (ndW s.outNd (5 * i))
            (ndW s.outNd (5 * i + 1)) (ndW s.outNd (5 * i + 2))
            (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4)) := by
        generalize ndW s.outNd (5 * i) = k at hne1 hop_lt ⊢
        match k with
        | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
        | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
        | 1 => exact (hne1 rfl).elim
        | _ + 32 => omega
      rw [hdec_eq]; exact hdec
  have hwf' : ∀ i < s.nn,
      NodeArgsOk cfg.inBs (s.nc + nw) i s.outNd (ndW s.outNd (5 * i))
        (ndW s.outNd (5 * i + 1)) (ndW s.outNd (5 * i + 2))
        (ndW s.outNd (5 * i + 3)) (ndW s.outNd (5 * i + 4)) := by
    intro i hi
    have h := hInv.nodeWf i hi
    refine ⟨h.1, h.2.1, fun hc hpos => ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have ⟨_, _⟩ := h.2.2.1 hc hpos
    omega
  refine ⟨⟨hcap, hInv.nnLe, hlen, hInv.outNdLen, hInv.ok0Len, hInv.ok1Len, hInv.htLen,
    hcw', hwf', hnodeDec'⟩,
    ⟨by dsimp only [s']; omega, Nat.le_refl _, fun j hj => ⟨hkeep j hj, hmapOld j hj⟩,
      fun _ _ => ⟨fun _ _ => rfl, rfl⟩⟩⟩

private theorem step_hdr_offsets {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {i : BitVec 32}
    (hParsed : ParsedBVP1 cfg.inBs cfg.vars inCw inNodes inProg)
    (hi : i.toNat < u32At cfg.inBs 3) :
    let cw64 : BitVec 64 :=
      (8 : BitVec 64) + (BitVec.ofNat 64 (u32At cfg.inBs 2) <<< (1 : BitVec 64))
    let nd64 : BitVec 64 := cw64 + BitVec.ofNat 64 (u32At cfg.inBs 4)
    let b64 : BitVec 64 := nd64 + BitVec.setWidth 64 i * (5 : BitVec 64)
    4 * (stepBase cfg.inBs i + 4) + 4 ≤ cfg.inBs.length ∧
    cw64.toNat = cwordsOff (u32At cfg.inBs 2) ∧
    b64.toNat = stepBase cfg.inBs i ∧
    (∀ d < 5, (b64 + BitVec.ofNat 64 d).toNat = stepBase cfg.inBs i + d) := by
  have hTot := hParsed.valid.total_len
  let nv := u32At cfg.inBs 2; let nn := u32At cfg.inBs 3; let ncw := u32At cfg.inBs 4
  let cwOff := cwordsOff nv; let ndOff := nodesOff nv ncw; let base := stepBase cfg.inBs i
  have hnvLt : nv < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs 2
  have hnnLt : nn < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs 3
  have hncwLt : ncw < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs 4
  have hBaseBnd : 4 * (base + 4) + 4 ≤ cfg.inBs.length := by
    dsimp only [base, stepBase, nodesOff, cwordsOff, nv, nn, ncw]; omega
  have hcwOff64 : ((8 : BitVec 64) + (BitVec.ofNat 64 nv <<< (1 : BitVec 64))).toNat = cwOff := by
    change ((8 : BitVec 64) + (BitVec.ofNat 64 nv <<< (1 : BitVec 64).toNat)).toNat = cwOff
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : nv < 2 ^ 64), show (1 : BitVec 64).toNat = 1 from rfl,
      show (8 : BitVec 64).toNat = 8 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : nv * 2 ^ 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 + nv * 2 ^ 1 < 2 ^ 64)]
    simp only [cwOff, cwordsOff, nv]; omega
  have hndOff64 : ((8 : BitVec 64) + (BitVec.ofNat 64 nv <<< (1 : BitVec 64)) +
      BitVec.ofNat 64 ncw).toNat = ndOff := by
    rw [BitVec.toNat_add, hcwOff64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ncw < 2 ^ 64),
      Nat.mod_eq_of_lt (by dsimp only [cwOff, cwordsOff, nv, ncw]; omega)]; rfl
  have hbase64 : ((8 : BitVec 64) + (BitVec.ofNat 64 nv <<< (1 : BitVec 64)) +
      BitVec.ofNat 64 ncw + BitVec.setWidth 64 i * (5 : BitVec 64)).toNat = base := by
    have hi64 : (BitVec.setWidth 64 i).toNat = i.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hm5 : (BitVec.setWidth 64 i * (5 : BitVec 64)).toNat = 5 * i.toNat := by
      rw [BitVec.toNat_mul, hi64, show (5 : BitVec 64).toNat = 5 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_add, hndOff64, hm5,
      Nat.mod_eq_of_lt (by dsimp only [base, stepBase, ndOff, nv, ncw] at hBaseBnd ⊢; omega)]
  refine ⟨hBaseBnd, hcwOff64, hbase64, fun d hd => ?_⟩
  rw [BitVec.toNat_add, hbase64, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

private theorem step_rng_11_16 {op32 : BitVec 32} {opN : Nat} (hop : op32.toNat = opN)
    (hge8 : 8 ≤ op32.toNat) (h8 : op32 ≠ 8#32) (h9 : op32 ≠ 9#32) (h10 : op32 ≠ 10#32)
    (h16 : op32.toNat ≤ 16) : opRotL ≤ opN ∧ opN ≤ opCpop := by
  have : opN ≠ 8 := fun h => h8 (BitVec.eq_of_toNat_eq (by rw [hop]; exact h))
  have : opN ≠ 9 := fun h => h9 (BitVec.eq_of_toNat_eq (by rw [hop]; exact h))
  have : opN ≠ 10 := fun h => h10 (BitVec.eq_of_toNat_eq (by rw [hop]; exact h))
  unfold opRotL opCpop; omega

private theorem step_rng_19_21 {op32 : BitVec 32} {opN : Nat} (hop : op32.toNat = opN)
    (h16 : ¬ op32.toNat ≤ 16) (h17 : op32 ≠ 17#32) (h18 : op32 ≠ 18#32)
    (h21 : op32.toNat ≤ 21) : opShl ≤ opN ∧ opN ≤ opAshr := by
  have : opN ≠ 17 := fun h => h17 (BitVec.eq_of_toNat_eq (by rw [hop]; exact h))
  have : opN ≠ 18 := fun h => h18 (BitVec.eq_of_toNat_eq (by rw [hop]; exact h))
  unfold opShl opAshr; omega

private theorem step_rng_27_30 {op32 : BitVec 32} {opN : Nat} (hop : op32.toNat = opN)
    (h21 : ¬ op32.toNat ≤ 21) (h22 : op32 ≠ 22#32) (h23 : op32 ≠ 23#32)
    (h24 : op32 ≠ 24#32) (h25 : op32 ≠ 25#32) (h26 : op32 ≠ 26#32)
    (h30 : op32.toNat ≤ 30) : opGateAnd ≤ opN ∧ opN ≤ opGateOr := by
  have : opN ≠ 22 := fun h => h22 (BitVec.eq_of_toNat_eq (by rw [hop]; exact h))
  have : opN ≠ 23 := fun h => h23 (BitVec.eq_of_toNat_eq (by rw [hop]; exact h))
  have : opN ≠ 24 := fun h => h24 (BitVec.eq_of_toNat_eq (by rw [hop]; exact h))
  have : opN ≠ 25 := fun h => h25 (BitVec.eq_of_toNat_eq (by rw [hop]; exact h))
  have : opN ≠ 26 := fun h => h26 (BitVec.eq_of_toNat_eq (by rw [hop]; exact h))
  unfold opGateAnd opGateOr; omega

/-! ### Group A: `VAR` (0) & `CONST` (1) -/

private theorem step_var_spec {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)}
    {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem) (hop : op32 = 0#32) :
    rwEmitRawSpec (cfg.stPtr, 0#32, w32, a32, 0#32, 0#32, ()) mem K X := by
  have hop0 : stepOp cfg.inBs i = opVar := by rw [← hw.op_n, hop]; rfl
  have ⟨ha_nv, hwa⟩ := hBox.vnode.2.1 hop0
  have hwf := nodeArgsOk_var (inBs := cfg.inBs) (nc := s.nc) (bnd := s.nn)
    (nd := s.outNd) ha_nv hwa
  have hdec := hBox.hdecIn
  rw [hop0, show opVar = 0 from rfl, decodeNode_0] at hdec
  have hdec_v : decodeNode cfg.vars s.cwMap s.ndMap 0 w32.toNat a32.toNat 0 0 = some ndIn := by
    rw [hw.w_n, hw.a_n, decodeNode_0]; exact hdec
  refine ⟨cfg, s, ndIn, stepFrame cfg mp R, rfl, hBox.hCfg, hBox.hInv, hm,
    by rw [hw.w_n, hw.a_n]; exact hwf, hdec_v, fun res s' m' hInv' hExt' hm' hres => ?_⟩
  refine hBox.hQ res s' m' hInv' hExt' (by unfold stepFrame at hm'; framecalc using hm')
    fun hne => ?_
  obtain ⟨hlt, hgr⟩ := hres hne
  exact ⟨hlt, ndIn, ndIn, hBox.hndIn, hgr,
    match ndIn with | .bv _ e => .bv e e (fun _ => rfl) | .bool e => .bool e e (fun _ => rfl)⟩

private theorem step_const_nw_a64 {inBs : List UInt8} {i op32 w32 a32 b32 c32 : BitVec 32}
    (hw : StepWords inBs i op32 w32 a32 b32 c32) :
    (((BitVec.setWidth 64 w32 + 31#64) >>> (5 : Nat)) : BitVec 64).toNat = stepNw inBs i ∧
    (BitVec.setWidth 64 a32).toNat = stepA inBs i := by
  have hwLt : stepW inBs i < 2 ^ 32 := by simpa [u32Bound] using u32At_lt inBs _
  have haLt : stepA inBs i < 2 ^ 32 := by simpa [u32Bound] using u32At_lt inBs _
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_setWidth, hw.w_n,
      Nat.mod_eq_of_lt (by omega : stepW inBs i < 2 ^ 64), show (31#64).toNat = 31 from rfl,
      Nat.mod_eq_of_lt (by omega : stepW inBs i + 31 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  · rw [BitVec.toNat_setWidth, hw.a_n, Nat.mod_eq_of_lt (by omega : stepA inBs i < 2 ^ 64)]

private theorem step_const_cw_load {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {i op32 w32 a32 b32 c32 : BitVec 32}
    (hParsed : ParsedBVP1 cfg.inBs cfg.vars inCw inNodes inProg)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hcwOff64 : ((8 : BitVec 64) +
      (BitVec.ofNat 64 (u32At cfg.inBs 2) <<< (1 : BitVec 64))).toNat =
      cwordsOff (u32At cfg.inBs 2))
    {d : Nat} (hd : d < 2) (hlt : stepA cfg.inBs i + d < u32At cfg.inBs 4) :
    let idx := cwordsOff (u32At cfg.inBs 2) + stepA cfg.inBs i + d
    let cwBase := (8 : BitVec 64) + (BitVec.ofNat 64 (u32At cfg.inBs 2) <<< (1 : BitVec 64)) +
      BitVec.setWidth 64 a32
    (if d = 0 then cwBase else cwBase + 1#64).toNat = idx ∧
    4 * idx + 4 ≤ cfg.inBs.length ∧
    inCw.get? (stepA cfg.inBs i + d) = some (u32At cfg.inBs idx) ∧
    BitVec.setWidth 64 (BitVec.ofNat 32 (u32At cfg.inBs idx)) =
      BitVec.ofNat 64 (u32At cfg.inBs idx) := by
  have hTot := hParsed.valid.total_len
  have hnvLt : u32At cfg.inBs 2 < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs 2
  have hncwLt : u32At cfg.inBs 4 < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs 4
  have ⟨_, ha64⟩ := step_const_nw_a64 hw
  intro idx cwBase
  have hcb : cwBase.toNat = cwordsOff (u32At cfg.inBs 2) + stepA cfg.inBs i := by
    dsimp only [cwBase, cwordsOff] at hcwOff64 ⊢
    rw [BitVec.toNat_add, hcwOff64, ha64, Nat.mod_eq_of_lt (by omega)]
  have h1 : (if d = 0 then cwBase else cwBase + 1#64).toNat = idx := by
    by_cases hd0 : d = 0
    · subst hd0; simp [hcb, idx]
    · have hd1 : d = 1 := by omega
      subst hd1; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      dsimp only [idx, cwordsOff] at hcb ⊢
      rw [BitVec.toNat_add, hcb, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hgc := hParsed.cwords_get (stepA cfg.inBs i + d) hlt
  have hadd : cwordsOff (u32At cfg.inBs 2) + (stepA cfg.inBs i + d) = idx := by
    dsimp only [idx]; omega
  rw [hadd] at hgc
  have hu : u32At cfg.inBs idx < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs idx
  refine ⟨h1, by dsimp only [idx, cwordsOff] at *; omega, hgc, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, bv32_u32At_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem step_const_le64_spec {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode}
    {R : Mem 64 → Prop} {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem)
    (hop1 : stepOp cfg.inBs i = opConst) (hw64 : stepW cfg.inBs i ≤ 64)
    {v1 v2 : BitVec 64}
    (hv1 : v1 = if 1 ≤ stepNw cfg.inBs i then
      BitVec.ofNat 64 ((inCw.get? (stepA cfg.inBs i)).getD 0) else 0#64)
    (hv2 : v2 = if 2 ≤ stepNw cfg.inBs i then
      v1 ||| (BitVec.ofNat 64 ((inCw.get? (stepA cfg.inBs i + 1)).getD 0) <<< (32 : Nat))
      else v1) :
    rwEmitConst64Spec (cfg.stPtr, w32, v2, ()) mem K X := by
  have hcw_ok := hBox.vnode.2.2.1 hop1
  have hread : readConstNatAux inCw (stepA cfg.inBs i) (stepNw cfg.inBs i) 0 = some v2.toNat := by
    have hget : ∀ k < stepNw cfg.inBs i,
        ∃ wv < 2 ^ 32, inCw.get? (stepA cfg.inBs i + k) = some wv := by
      intro k hk
      have ⟨_, _⟩ := hcw_ok (by dsimp only [stepNw] at hk; omega)
      refine ⟨u32At cfg.inBs (cwordsOff (u32At cfg.inBs 2) + (stepA cfg.inBs i + k)),
        by simpa [u32Bound] using u32At_lt cfg.inBs _,
        hBox.hParsed.cwords_get (stepA cfg.inBs i + k) (by dsimp only [stepNw] at hk; omega)⟩
    have hr := readConstNatAux_le64 hw64 hget
    simpa only [stepNw, ← hv1, ← hv2] using hr
  have hdec := hBox.hdecIn
  rw [hop1, show opConst = 1 from rfl, decodeNode_1] at hdec
  change (match readConstNatAux inCw (stepA cfg.inBs i) (stepNw cfg.inBs i) 0 with
    | some val => some (.bv (stepW cfg.inBs i) (.const (BitVec.ofNat (stepW cfg.inBs i) val)))
    | none => none) = some ndIn at hdec
  rw [hread] at hdec
  have hnd : ndIn = .bv (stepW cfg.inBs i) (.const (BitVec.ofNat (stepW cfg.inBs i) v2.toNat)) := by
    cases hdec; rfl
  refine ⟨cfg, s, stepFrame cfg mp R, rfl, hBox.hCfg, hBox.hInv, hm,
    fun res s' m' hInv' hExt' hm' hres => ?_⟩
  refine hBox.finBv (.const (BitVec.ofNat (stepW cfg.inBs i) v2.toNat)) hnd res s' m'
    hInv' hExt' hm' fun hne => ?_
  obtain ⟨_, hlt, e', hgr, hev⟩ := hres hne
  obtain ⟨e'', hgr', he''⟩ := bv_cast_map_eq hw.w_n hgr
  refine ⟨hlt, e'', hgr', fun env => ?_⟩
  rw [he'' env, hev env]; apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BVExpr.eval]; rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp [hj, show j < w32.toNat by rw [hw.w_n]; exact hj]

private def ConstCopyInv (cfg : RwCfg) (s : RwState) (mp : List (BitVec 32))
    (R : Mem 64 → Prop) (aN k : Nat) (mL : Mem 64) : Prop :=
  ∃ (ocw : List (BitVec 32)) (cwm : BinTree Nat),
    ocw.length = cfg.cwCap ∧
    (∀ j < s.nc, ocw.getD j 0#32 = s.outCw.getD j 0#32 ∧ cwm.get? j = s.cwMap.get? j) ∧
    (∀ j < k,
      (ocw.getD (s.nc + j) 0#32).toNat =
        u32At cfg.inBs (cwordsOff (u32At cfg.inBs 2) + aN + j) ∧
      cwm.get? (s.nc + j) = some (u32At cfg.inBs (cwordsOff (u32At cfg.inBs 2) + aN + j))) ∧
    (RwMem cfg { s with outCw := ocw } ⋆ bytes cfg.inPtr cfg.inBs ⋆
      array (t := i32) cfg.mpPtr mp ⋆ R) mL

private theorem step_const_loop_arith {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i op32 w32 a32 b32 c32 : BitVec 32}
    {ndIn : ProgNode} {R : Mem 64 → Prop} {Q : BitVec 32 × PUnit → Mem 64 → Prop}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R Q)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hcwOff64 : ((8 : BitVec 64) +
      (BitVec.ofNat 64 (u32At cfg.inBs 2) <<< (1 : BitVec 64))).toNat =
      cwordsOff (u32At cfg.inBs 2))
    (hop1 : stepOp cfg.inBs i = opConst)
    (hnc_nw : s.nc + stepNw cfg.inBs i ≤ cfg.cwCap)
    {k : BitVec 64} (hk_lt : k.toNat < stepNw cfg.inBs i) :
    let idx := cwordsOff (u32At cfg.inBs 2) + stepA cfg.inBs i + k.toNat
    ((8 : BitVec 64) + (BitVec.ofNat 64 (u32At cfg.inBs 2) <<< (1 : BitVec 64)) +
      BitVec.setWidth 64 a32 + k).toNat = idx ∧
    4 * idx + 4 ≤ cfg.inBs.length ∧
    ((BitVec.ofNat 64 s.nc + k) * 4#64).toNat / 4 = s.nc + k.toNat ∧
    ((BitVec.ofNat 64 s.nc + k) * 4#64).toNat % 4 = 0 ∧
    (k + (1 : BitVec 64)).toNat = k.toNat + 1 := by
  have hTot := hBox.hParsed.valid.total_len
  have hCwCapLt := hBox.hCfg.cwCapLt
  have hnvLt : u32At cfg.inBs 2 < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs 2
  have hncwLt : u32At cfg.inBs 4 < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs 4
  have hwLt : stepW cfg.inBs i < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs _
  have ⟨_, _⟩ := hBox.vnode.2.2.1 hop1 (by dsimp only [stepNw] at hk_lt; omega)
  have ⟨_, ha64⟩ := step_const_nw_a64 hw
  intro idx
  have hidx : ((8 : BitVec 64) + (BitVec.ofNat 64 (u32At cfg.inBs 2) <<< (1 : BitVec 64)) +
      BitVec.setWidth 64 a32 + k).toNat = idx := by
    dsimp only [idx, cwordsOff, stepNw] at hcwOff64 hk_lt ⊢
    rw [BitVec.toNat_add, BitVec.toNat_add, hcwOff64, ha64,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsum : (BitVec.ofNat 64 s.nc + k).toNat = s.nc + k.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : s.nc < 2 ^ 64),
      Nat.mod_eq_of_lt (by dsimp only [stepNw] at *; omega)]
  have hdst : ((BitVec.ofNat 64 s.nc + k) * 4#64).toNat / 4 = s.nc + k.toNat ∧
      ((BitVec.ofNat 64 s.nc + k) * 4#64).toNat % 4 = 0 := by
    rw [BitVec.toNat_mul, hsum, show (4#64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by dsimp only [stepNw] at *; omega)]; omega
  have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 := by
    change (k + 1#64).toNat = k.toNat + 1
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by dsimp only [stepNw] at *; omega)]
  exact ⟨hidx, by dsimp only [idx, cwordsOff, stepNw] at *; omega, hdst.1, hdst.2, hk1⟩

private theorem constCopyInv_step {cfg : RwCfg} {s : RwState} {mp : List (BitVec 32)}
    {R : Mem 64 → Prop} {aN k idx : Nat} {ocw : List (BitVec 32)} {cwm : BinTree Nat}
    {m' : Mem 64} (hCfg : RwCfgWf cfg) (hk_cap : s.nc + k < cfg.cwCap)
    (hocwLen : ocw.length = cfg.cwCap)
    (hkeep : ∀ j < s.nc, ocw.getD j 0#32 = s.outCw.getD j 0#32 ∧ cwm.get? j = s.cwMap.get? j)
    (hcopied : ∀ j < k,
      (ocw.getD (s.nc + j) 0#32).toNat =
        u32At cfg.inBs (cwordsOff (u32At cfg.inBs 2) + aN + j) ∧
      cwm.get? (s.nc + j) = some (u32At cfg.inBs (cwordsOff (u32At cfg.inBs 2) + aN + j)))
    (hidx : idx = s.nc + k)
    (hm' :
      let v := BitVec.ofNat 32 (u32At cfg.inBs (cwordsOff (u32At cfg.inBs 2) + aN + k))
      let s' : RwState := { s with outCw := ocw.set idx v }
      (RwMem cfg s' ⋆ bytes cfg.inPtr cfg.inBs ⋆ array (t := i32) cfg.mpPtr mp ⋆ R) m') :
    ConstCopyInv cfg s mp R aN (k + 1) m' := by
  have hCwCapLt := hCfg.cwCapLt
  let cwOff := cwordsOff (u32At cfg.inBs 2)
  let vW := BitVec.ofNat 32 (u32At cfg.inBs (cwOff + aN + k))
  let ocw' := ocw.set (s.nc + k) vW
  let cwm' := cwm.insert (s.nc + k) vW.toNat
  refine ⟨ocw', cwm', by simp [ocw', hocwLen], ?_, ?_, by subst hidx; exact hm'⟩
  · intro j hj
    have hne : s.nc + k ≠ j := by omega
    exact ⟨by dsimp only [ocw']; rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
                ← List.getD_eq_getElem?_getD]; exact (hkeep j hj).1,
      by dsimp only [cwm']; rw [radixTree_get?_insert_ne _ _ (by unfold u32Bound; omega)
           (by unfold u32Bound; omega) hne]; exact (hkeep j hj).2⟩
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      exact ⟨by dsimp only [ocw']; rw [List.getD_eq_getElem?_getD,
                  List.getElem?_set_self (by omega : s.nc + j < ocw.length), Option.getD_some]
                exact bv32_u32At_nat cfg.inBs _,
        by dsimp only [cwm']; rw [radixTree_get?_insert_same _ _ (by unfold u32Bound; omega)]
           congr 1; exact bv32_u32At_nat cfg.inBs _⟩
    · have hne : s.nc + k ≠ s.nc + j := by omega
      exact ⟨by dsimp only [ocw']; rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
                  ← List.getD_eq_getElem?_getD]; exact (hcopied j (by omega)).1,
        by dsimp only [cwm']; rw [radixTree_get?_insert_ne _ _ (by unfold u32Bound; omega)
             (by unfold u32Bound; omega) hne]; exact (hcopied j (by omega)).2⟩

private theorem step_const_gt64_spec {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode}
    {R : Mem 64 → Prop} {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost}
    {ocw : List (BitVec 32)} {cwm : BinTree Nat} {mSt : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hop1 : stepOp cfg.inBs i = opConst)
    (hwgt : 64 < stepW cfg.inBs i)
    (hnc_nw : s.nc + stepNw cfg.inBs i ≤ cfg.cwCap)
    (hocwLen : ocw.length = cfg.cwCap)
    (hkeep : ∀ j < s.nc, ocw.getD j 0#32 = s.outCw.getD j 0#32 ∧ cwm.get? j = s.cwMap.get? j)
    (hcopied : ∀ j < stepNw cfg.inBs i,
      (ocw.getD (s.nc + j) 0#32).toNat =
        u32At cfg.inBs (cwordsOff (u32At cfg.inBs 2) + stepA cfg.inBs i + j) ∧
      cwm.get? (s.nc + j) = some (u32At cfg.inBs
        (cwordsOff (u32At cfg.inBs 2) + stepA cfg.inBs i + j)))
    (hm1 :
      let s1 : RwState := { s with nc := s.nc + stepNw cfg.inBs i, outCw := ocw, cwMap := cwm }
      (RwMem cfg s1 ⋆ stepFrame cfg mp R) mSt) :
    rwEmitRawSpec (cfg.stPtr, 1#32, w32, BitVec.setWidth 32 (BitVec.ofNat 64 s.nc),
      0#32, 0#32, ()) mSt K X := by
  have hCwCapLt := hBox.hCfg.cwCapLt
  have hcw_ok := hBox.vnode.2.2.1 hop1 (by dsimp only [stepNw] at *; omega)
  obtain ⟨hInv1, hExt1⟩ := outDagInv_add_cwords hBox.hInv hnc_nw ocw hocwLen
    (fun j hj => (hkeep j hj).1) cwm (fun j hj => (hkeep j hj).2)
    (fun j hlo hhi => by
      have h1 := hcopied (j - s.nc) (by omega)
      have heq : s.nc + (j - s.nc) = j := by omega
      rw [heq] at h1; rw [h1.2, h1.1])
  let s1 : RwState := { s with nc := s.nc + stepNw cfg.inBs i, outCw := ocw, cwMap := cwm }
  have hnc32 : (BitVec.setWidth 32 (BitVec.ofNat 64 s.nc)).toNat = s.nc := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : s.nc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : s.nc < 2 ^ 32)]
  have hwf_c := nodeArgsOk_const (inBs := cfg.inBs) (nc := s1.nc) (bnd := s1.nn)
    (nd := s1.outNd) (w := stepW cfg.inBs i) (a := s.nc)
    (fun _ => by dsimp only [s1, stepNw] at *; omega)
  have hdec := hBox.hdecIn
  rw [hop1, show opConst = 1 from rfl, decodeNode_1] at hdec
  have hdec_c : decodeNode cfg.vars s1.cwMap s1.ndMap 1 w32.toNat
      (BitVec.setWidth 32 (BitVec.ofNat 64 s.nc)).toNat 0 0 = some ndIn := by
    rw [hw.w_n, hnc32, decodeNode_1]
    have hcg : readConstNatAux cwm s.nc (stepNw cfg.inBs i) 0 =
        readConstNatAux inCw (stepA cfg.inBs i) (stepNw cfg.inBs i) 0 := by
      apply readConstNatAux_congr; intro j hj
      rw [(hcopied j hj).2, hBox.hParsed.cwords_get (stepA cfg.inBs i + j)
        (by dsimp only [stepNw] at hj hcw_ok; omega)]
      congr 2; omega
    change (match readConstNatAux cwm s.nc (stepNw cfg.inBs i) 0 with
      | some val => some (.bv (stepW cfg.inBs i) (.const (BitVec.ofNat (stepW cfg.inBs i) val)))
      | none => none) = some ndIn
    rw [hcg]; exact hdec
  refine ⟨cfg, s1, ndIn, stepFrame cfg mp R, rfl, hBox.hCfg, hInv1, hm1,
    by rw [hw.w_n, hnc32]; exact hwf_c, hdec_c, fun res s2 m2 hInv2 hExt2 hm2 hres => ?_⟩
  refine hBox.hQ res s2 m2 hInv2 (hExt1.trans hExt2)
    (by unfold stepFrame at hm2; framecalc using hm2) fun hne => ?_
  obtain ⟨hlt, hgr⟩ := hres hne
  exact ⟨hlt, ndIn, ndIn, hBox.hndIn, hgr,
    match ndIn with | .bv _ e => .bv e e (fun _ => rfl) | .bool e => .bool e e (fun _ => rfl)⟩

/-! ### Group B: BV Binary Ops (`3..7`), `UDIV`/`UMOD` (`8..9`), & `NOT` (`10`) -/

private theorem step_bvbin_prep {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)} {i : BitVec 32}
    {ndIn : ProgNode} {R : Mem 64 → Prop} {K : BitVec 32 × PUnit → Mem 64 → Prop}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K) (bop : BVBinOp)
    (hrng : opAnd ≤ stepOp cfg.inBs i ∧ stepOp cfg.inBs i ≤ opUmod)
    (hmk : decodeNode cfg.vars inCw inNodes (stepOp cfg.inBs i) (stepW cfg.inBs i)
      (stepA cfg.inBs i) (stepB cfg.inBs i) (stepC cfg.inBs i) =
      mkBvBin inNodes (stepW cfg.inBs i) (stepA cfg.inBs i) (stepB cfg.inBs i) bop) :
    ∃ eaIn ebIn eaOut ebOut : BVExpr (stepW cfg.inBs i),
      ndIn = .bv (stepW cfg.inBs i) (.bin eaIn bop ebIn) ∧
      (mp.getD (stepA cfg.inBs i) 0#32).toNat < s.nn ∧
      (mp.getD (stepB cfg.inBs i) 0#32).toNat < s.nn ∧
      s.ndMap.get? (mp.getD (stepA cfg.inBs i) 0#32).toNat = some (.bv (stepW cfg.inBs i) eaOut) ∧
      s.ndMap.get? (mp.getD (stepB cfg.inBs i) 0#32).toNat = some (.bv (stepW cfg.inBs i) ebOut) ∧
      (∀ env, eaOut.eval env = eaIn.eval env) ∧
      (∀ env, ebOut.eval env = ebIn.eval env) := by
  have ⟨ha_lt, hb_lt⟩ := hBox.vnode.2.2.2.2.1 hrng
  have hdec := hBox.hdecIn
  rw [hmk] at hdec; unfold mkBvBin at hdec
  cases hga : inNodes.get? (stepA cfg.inBs i) with
  | none => rw [hga] at hdec; cases hdec
  | some nda => cases nda with
    | bool _ => rw [hga] at hdec; cases hdec
    | bv wa ea => cases hgb : inNodes.get? (stepB cfg.inBs i) with
      | none => rw [hga, hgb] at hdec; cases hdec
      | some ndb => cases ndb with
        | bool _ => rw [hga, hgb] at hdec; cases hdec
        | bv wb eb =>
          rw [hga, hgb] at hdec; dsimp only at hdec
          split at hdec
          · rename_i hwa; subst hwa
            split at hdec
            · rename_i hwb; subst hwb; cases hdec
              obtain ⟨hma, ea', hga', heva⟩ := mapInv_bv hBox.hMap ha_lt hga
              obtain ⟨hmb, eb', hgb', hevb⟩ := mapInv_bv hBox.hMap hb_lt hgb
              exact ⟨ea, eb, ea', eb', rfl, hma, hmb, hga', hgb', heva, hevb⟩
            · cases hdec
          · cases hdec

private theorem step_bvbin_spec (bop : BVBinOp)
    (evalOp : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w)
    (heval : ∀ {w : Nat} (x y : BitVec w), evalOp x y = bop.eval x y)
    {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)}
    {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem)
    (hrng : opAnd ≤ stepOp cfg.inBs i ∧ stepOp cfg.inBs i ≤ opUmod)
    (hmk : decodeNode cfg.vars inCw inNodes (stepOp cfg.inBs i) (stepW cfg.inBs i)
      (stepA cfg.inBs i) (stepB cfg.inBs i) (stepC cfg.inBs i) =
      mkBvBin inNodes (stepW cfg.inBs i) (stepA cfg.inBs i) (stepB cfg.inBs i) bop) :
    rwBvBinOptSpec evalOp (cfg.stPtr, w32,
      mp.getD (stepA cfg.inBs i) 0#32, mp.getD (stepB cfg.inBs i) 0#32, ()) mem K X := by
  dsimp only [rwBvBinOptSpec]; rw [hw.w_n]
  obtain ⟨eaIn, ebIn, eaOut, ebOut, hnd, hma, hmb, hga, hgb, heva, hevb⟩ :=
    step_bvbin_prep hBox bop hrng hmk
  refine ⟨cfg, s, eaOut, ebOut, stepFrame cfg mp R, rfl, hBox.hCfg, hBox.hInv, hm,
    hma, hmb, hga, hgb, ?_⟩
  intro res s' m' hInv' hExt' hm' hres
  refine hBox.finBv (.bin eaIn bop ebIn) hnd res s' m' hInv' hExt' hm' fun hne => ?_
  obtain ⟨hlt, e', hgr, hev⟩ := hres hne
  exact ⟨hlt, e', hgr, fun env => by rw [hev env, heval, heva env, hevb env]; rfl⟩

private theorem step_divmod_spec {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)}
    {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem)
    (hdm : stepOp cfg.inBs i = opUdiv ∨ stepOp cfg.inBs i = opUmod) :
    rwOptDivmodSpec (cfg.stPtr, op32, w32,
      mp.getD (stepA cfg.inBs i) 0#32, mp.getD (stepB cfg.inBs i) 0#32, ()) mem K X := by
  dsimp only [rwOptDivmodSpec]; rw [hw.op_n, hw.w_n]
  let bop : BVBinOp := if stepOp cfg.inBs i = opUdiv then .udiv else .umod
  obtain ⟨eaIn, ebIn, eaOut, ebOut, hnd, hma, hmb, hga, hgb, heva, hevb⟩ :=
    step_bvbin_prep hBox bop (by rcases hdm with h | h <;> rw [h] <;> decide)
      (by
        rcases hdm with h | h
        · simp [bop, h, opUdiv, decodeNode_8]
        · simp [bop, h, opUmod, opUdiv, decodeNode_9])
  refine ⟨cfg, s, eaOut, ebOut, stepFrame cfg mp R, rfl, hBox.hCfg, hBox.hInv, hm,
    hdm, hma, hmb, hga, hgb, ?_⟩
  intro res s' m' hInv' hExt' hm' hres
  refine hBox.finBv (.bin eaIn bop ebIn) hnd res s' m' hInv' hExt' hm' fun hne => ?_
  obtain ⟨hlt, e', hgr, hev⟩ := hres hne
  refine ⟨hlt, e', hgr, fun env => ?_⟩
  rw [hev env, heva env, hevb env]
  by_cases hu : stepOp cfg.inBs i = opUdiv <;> simp [bop, hu, BVExpr.eval, BVBinOp.eval]

private theorem step_not_spec {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)}
    {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem) (hop : op32 = 10#32) :
    rwOptNotSpec (cfg.stPtr, w32, mp.getD (stepA cfg.inBs i) 0#32, ()) mem K X := by
  dsimp only [rwOptNotSpec]; rw [hw.w_n]
  have hop10 : stepOp cfg.inBs i = opNot := by rw [← hw.op_n, hop]; rfl
  have ha_lt := hBox.vnode.2.2.2.2.2.1 (by rw [hop10]; decide)
  have hdec := hBox.hdecIn
  rw [hop10, show opNot = 10 from rfl, decodeNode_10] at hdec; unfold mkBvUn at hdec
  cases hga : inNodes.get? (stepA cfg.inBs i) with
  | none => rw [hga] at hdec; cases hdec
  | some nda => cases nda with
    | bool _ => rw [hga] at hdec; cases hdec
    | bv wa eaIn =>
      rw [hga] at hdec; dsimp only at hdec
      split at hdec
      · rename_i hwa; subst hwa; cases hdec
        obtain ⟨hma, eaOut, hgaOut, heva⟩ := mapInv_bv hBox.hMap ha_lt hga
        refine ⟨cfg, s, eaOut, stepFrame cfg mp R, rfl, hBox.hCfg, hBox.hInv, hm, hma, hgaOut,
          fun res s' m' hInv' hExt' hm' hres => hBox.finBv (.un .not eaIn) rfl res s' m'
            hInv' hExt' hm' fun hne => ?_⟩
        obtain ⟨hlt, e', hgr, hev⟩ := hres hne
        exact ⟨hlt, e', hgr, fun env => by rw [hev env, heva env]; rfl⟩
      · cases hdec

/-! ### Group C: `EXTRACT` (`2`), `ROTL..CPOP` (`11..16`), `APPEND`/`REPLICATE` (`17..18`),
    & `SHL..ASHR` (`19..21`) -/

private theorem step_extract_spec {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode}
    {R : Mem 64 → Prop} {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem) (hop : op32 = 2#32) :
    rwOptSliceSpec (cfg.stPtr, 2#32, w32, a32,
      mp.getD (stepB cfg.inBs i) 0#32, ()) mem K X := by
  dsimp only [rwOptSliceSpec]; rw [hw.w_n, hw.a_n]
  have hop2 : stepOp cfg.inBs i = opExtract := by rw [← hw.op_n, hop]; rfl
  have hb_lt := hBox.vnode.2.2.2.1 hop2
  have hdec := hBox.hdecIn
  rw [hop2, show opExtract = 2 from rfl, decodeNode_2] at hdec
  cases hgb : inNodes.get? (stepB cfg.inBs i) with
  | none => rw [hgb] at hdec; cases hdec
  | some ndb => cases ndb with
    | bool _ => rw [hgb] at hdec; cases hdec
    | bv _ ebIn =>
      rw [hgb] at hdec; cases hdec
      obtain ⟨hmb, ebOut, hgbOut, hevb⟩ := mapInv_bv hBox.hMap hb_lt hgb
      have ⟨htb, _, _⟩ := outDag_bv_info hBox.hInv hmb hgbOut
      have hwf_ex := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s.nc) (w := stepW cfg.inBs i)
        (a := stepA cfg.inBs i) hmb htb
      have hdec_ex : decodeNode cfg.vars s.cwMap s.ndMap 2 (stepW cfg.inBs i) (stepA cfg.inBs i)
          (mp.getD (stepB cfg.inBs i) 0#32).toNat 0 =
          some (.bv (stepW cfg.inBs i) (.extract (stepA cfg.inBs i) (stepW cfg.inBs i) ebOut)) := by
        rw [decodeNode_2, hgbOut]
      refine ⟨cfg, s, .extract (stepA cfg.inBs i) (stepW cfg.inBs i) ebOut,
        stepFrame cfg mp R, rfl, hBox.hCfg, hBox.hInv, hm, .inl rfl, hwf_ex, hdec_ex, ?_⟩
      intro res s' m' hInv' hExt' hm' hres
      refine hBox.finBv (.extract (stepA cfg.inBs i) (stepW cfg.inBs i) ebIn) rfl
        res s' m' hInv' hExt' hm' fun hne => ?_
      obtain ⟨hlt, e', hgr, hev⟩ := hres hne
      exact ⟨hlt, e', hgr, fun env => by rw [hev env]; simp [BVExpr.eval, hevb env]⟩

private theorem step_un_rot_cpop_spec {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode}
    {R : Mem 64 → Prop} {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem)
    (hlo : opRotL ≤ stepOp cfg.inBs i) (hhi : stepOp cfg.inBs i ≤ opCpop) :
    rwOptShiftUnSpec (cfg.stPtr, op32, w32,
      mp.getD (stepA cfg.inBs i) 0#32, b32, ()) mem K X := by
  dsimp only [rwOptShiftUnSpec]; rw [hw.op_n, hw.w_n, hw.b_n]
  have ha_lt := hBox.vnode.2.2.2.2.2.1 (by unfold opNot opRotL opCpop at *; omega)
  have hdec := hBox.hdecIn
  have hmk : ∀ uop, mkBvUn inNodes (stepW cfg.inBs i) (stepA cfg.inBs i) uop = some ndIn →
      ∃ eaIn eaOut : BVExpr (stepW cfg.inBs i),
        ndIn = .bv (stepW cfg.inBs i) (.un uop eaIn) ∧
        (mp.getD (stepA cfg.inBs i) 0#32).toNat < s.nn ∧
        s.ndMap.get? (mp.getD (stepA cfg.inBs i) 0#32).toNat = some (.bv (stepW cfg.inBs i) eaOut) ∧
        mkBvUn s.ndMap (stepW cfg.inBs i) (mp.getD (stepA cfg.inBs i) 0#32).toNat uop =
          some (.bv (stepW cfg.inBs i) (.un uop eaOut)) ∧
        ∀ env, eaOut.eval env = eaIn.eval env := by
    intro uop hm0; unfold mkBvUn at hm0 ⊢
    cases hga : inNodes.get? (stepA cfg.inBs i) with
    | none => rw [hga] at hm0; cases hm0
    | some nda => cases nda with
      | bool _ => rw [hga] at hm0; cases hm0
      | bv wa eaIn =>
        rw [hga] at hm0; dsimp only at hm0
        split at hm0
        · rename_i hwa; subst hwa; cases hm0
          obtain ⟨hma, eaOut, hgaOut, heva⟩ := mapInv_bv hBox.hMap ha_lt hga
          exact ⟨eaIn, eaOut, rfl, hma, hgaOut, by rw [hgaOut]; simp, heva⟩
        · cases hm0
  have hcases : stepOp cfg.inBs i = 11 ∨ stepOp cfg.inBs i = 12 ∨ stepOp cfg.inBs i = 13 ∨
      stepOp cfg.inBs i = 14 ∨ stepOp cfg.inBs i = 15 ∨ stepOp cfg.inBs i = 16 := by
    unfold opRotL opCpop at *; omega
  have hUn : ∃ (uop : BVUnOp) (eaIn eaOut : BVExpr (stepW cfg.inBs i)),
      ndIn = .bv (stepW cfg.inBs i) (.un uop eaIn) ∧
      (mp.getD (stepA cfg.inBs i) 0#32).toNat < s.nn ∧
      s.ndMap.get? (mp.getD (stepA cfg.inBs i) 0#32).toNat = some (.bv (stepW cfg.inBs i) eaOut) ∧
      decodeNode cfg.vars s.cwMap s.ndMap (stepOp cfg.inBs i) (stepW cfg.inBs i)
        (mp.getD (stepA cfg.inBs i) 0#32).toNat (stepB cfg.inBs i) 0 =
        some (.bv (stepW cfg.inBs i) (.un uop eaOut)) ∧
      ∀ env, eaOut.eval env = eaIn.eval env := by
    rcases hcases with h | h | h | h | h | h <;> rw [h] at hdec ⊢
    · rw [decodeNode_11] at hdec ⊢; obtain ⟨e1, e2, h1⟩ := hmk _ hdec; exact ⟨_, e1, e2, h1⟩
    · rw [decodeNode_12] at hdec ⊢; obtain ⟨e1, e2, h1⟩ := hmk _ hdec; exact ⟨_, e1, e2, h1⟩
    · rw [decodeNode_13] at hdec ⊢; obtain ⟨e1, e2, h1⟩ := hmk _ hdec; exact ⟨_, e1, e2, h1⟩
    · rw [decodeNode_14] at hdec ⊢; obtain ⟨e1, e2, h1⟩ := hmk _ hdec; exact ⟨_, e1, e2, h1⟩
    · rw [decodeNode_15] at hdec ⊢; obtain ⟨e1, e2, h1⟩ := hmk _ hdec; exact ⟨_, e1, e2, h1⟩
    · rw [decodeNode_16] at hdec ⊢; obtain ⟨e1, e2, h1⟩ := hmk _ hdec; exact ⟨_, e1, e2, h1⟩
  obtain ⟨uop, eaIn, eaOut, hnd, hma, hgaOut, hdecOut, heva⟩ := hUn
  have ⟨hta, hwa, _⟩ := outDag_bv_info hBox.hInv hma hgaOut
  have hwf_u := nodeArgsOk_bvUn (inBs := cfg.inBs) (nc := s.nc) (op := stepOp cfg.inBs i)
    (b := stepB cfg.inBs i) (by unfold opNot opRotL at *; omega) hhi hma hta hwa
  refine ⟨cfg, s, eaOut, .un uop eaOut, stepFrame cfg mp R, rfl, hBox.hCfg, hBox.hInv, hm,
    .inl ⟨hlo, hhi⟩, hma, hgaOut, hwf_u, hdecOut, ?_⟩
  intro res s' m' hInv' hExt' hm' hres
  refine hBox.finBv (.un uop eaIn) hnd res s' m' hInv' hExt' hm' fun hne => ?_
  obtain ⟨hlt, e', hgr, hev⟩ := hres hne
  exact ⟨hlt, e', hgr, fun env => by rw [hev env]; simp [BVExpr.eval, heva env]⟩

private theorem step_append_spec {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode}
    {R : Mem 64 → Prop} {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem) (hop : op32 = 17#32) :
    rwOptSliceSpec (cfg.stPtr, 17#32, w32,
      mp.getD (stepA cfg.inBs i) 0#32, mp.getD (stepB cfg.inBs i) 0#32, ()) mem K X := by
  dsimp only [rwOptSliceSpec]; rw [hw.w_n]
  have hop17 : stepOp cfg.inBs i = opAppend := by rw [← hw.op_n, hop]; rfl
  have ⟨ha_lt, hb_lt⟩ := hBox.vnode.2.2.2.2.2.2.1 hop17
  have hdec := hBox.hdecIn
  rw [hop17, show opAppend = 17 from rfl, decodeNode_17] at hdec
  cases hga : inNodes.get? (stepA cfg.inBs i) with
  | none => rw [hga] at hdec; cases hdec
  | some nda => cases nda with
    | bool _ => rw [hga] at hdec; cases hdec
    | bv _ eaIn => cases hgb : inNodes.get? (stepB cfg.inBs i) with
      | none => rw [hga, hgb] at hdec; cases hdec
      | some ndb => cases ndb with
        | bool _ => rw [hga, hgb] at hdec; cases hdec
        | bv _ ebIn =>
          rw [hga, hgb] at hdec; dsimp only at hdec
          split at hdec
          · rename_i hsum; cases hdec
            obtain ⟨hma, eaOut, hgaOut, heva⟩ := mapInv_bv hBox.hMap ha_lt hga
            obtain ⟨hmb, ebOut, hgbOut, hevb⟩ := mapInv_bv hBox.hMap hb_lt hgb
            have ⟨hta, hwa, _⟩ := outDag_bv_info hBox.hInv hma hgaOut
            have ⟨htb, hwb, _⟩ := outDag_bv_info hBox.hInv hmb hgbOut
            have hwf_a := nodeArgsOk_append (inBs := cfg.inBs) (nc := s.nc) (w := stepW cfg.inBs i)
              hma hmb hta htb (by rw [hwa, hwb]; omega)
            have hdec_a : decodeNode cfg.vars s.cwMap s.ndMap 17 (stepW cfg.inBs i)
                (mp.getD (stepA cfg.inBs i) 0#32).toNat (mp.getD (stepB cfg.inBs i) 0#32).toNat 0 =
                some (.bv (stepW cfg.inBs i) (.append eaOut ebOut hsum)) := by
              rw [decodeNode_17, hgaOut, hgbOut]; simp only [hsum, ↓reduceDIte]
            refine ⟨cfg, s, .append eaOut ebOut hsum, stepFrame cfg mp R, rfl, hBox.hCfg, hBox.hInv,
              hm, .inr (.inl rfl), hwf_a, hdec_a, fun res s' m' hInv' hExt' hm' hres => ?_⟩
            refine hBox.finBv (.append eaIn ebIn hsum) rfl res s' m' hInv' hExt' hm' fun hne => ?_
            obtain ⟨hlt, e', hgr, hev⟩ := hres hne
            exact ⟨hlt, e', hgr, fun env => by
              rw [hev env]; simp only [BVExpr.eval, heva env, hevb env]⟩
          · cases hdec

private theorem step_replicate_spec {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode}
    {R : Mem 64 → Prop} {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem) (hop : op32 = 18#32) :
    rwOptSliceSpec (cfg.stPtr, 18#32, w32,
      mp.getD (stepA cfg.inBs i) 0#32, b32, ()) mem K X := by
  dsimp only [rwOptSliceSpec]; rw [hw.w_n, hw.b_n]
  have hop18 : stepOp cfg.inBs i = opReplicate := by rw [← hw.op_n, hop]; rfl
  have ha_lt := hBox.vnode.2.2.2.2.2.2.2.1 hop18
  have hdec := hBox.hdecIn
  rw [hop18, show opReplicate = 18 from rfl, decodeNode_18] at hdec
  cases hga : inNodes.get? (stepA cfg.inBs i) with
  | none => rw [hga] at hdec; cases hdec
  | some nda => cases nda with
    | bool _ => rw [hga] at hdec; cases hdec
    | bv _ eaIn =>
      rw [hga] at hdec; dsimp only at hdec
      split at hdec
      · rename_i hmul; cases hdec
        obtain ⟨hma, eaOut, hgaOut, heva⟩ := mapInv_bv hBox.hMap ha_lt hga
        have ⟨hta, hwa, _⟩ := outDag_bv_info hBox.hInv hma hgaOut
        have hwf_r := nodeArgsOk_replicate (inBs := cfg.inBs) (nc := s.nc) (w := stepW cfg.inBs i)
          (b := stepB cfg.inBs i) hma hta (by rw [hwa]; omega)
        have hdec_r : decodeNode cfg.vars s.cwMap s.ndMap 18 (stepW cfg.inBs i)
            (mp.getD (stepA cfg.inBs i) 0#32).toNat (stepB cfg.inBs i) 0 =
            some (.bv (stepW cfg.inBs i) (.replicate (stepB cfg.inBs i) eaOut hmul)) := by
          rw [decodeNode_18, hgaOut]; simp only [hmul, ↓reduceDIte]
        refine ⟨cfg, s, .replicate (stepB cfg.inBs i) eaOut hmul, stepFrame cfg mp R, rfl,
          hBox.hCfg, hBox.hInv, hm, .inr (.inr rfl), hwf_r, hdec_r, ?_⟩
        intro res s' m' hInv' hExt' hm' hres
        refine hBox.finBv (.replicate (stepB cfg.inBs i) eaIn hmul) rfl
          res s' m' hInv' hExt' hm' fun hne => ?_
        obtain ⟨hlt, e', hgr, hev⟩ := hres hne
        exact ⟨hlt, e', hgr, fun env => by rw [hev env]; simp only [BVExpr.eval, heva env]⟩
      · cases hdec

private theorem step_shift_spec {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode}
    {R : Mem 64 → Prop} {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem)
    (hlo : opShl ≤ stepOp cfg.inBs i) (hhi : stepOp cfg.inBs i ≤ opAshr) :
    rwOptShiftUnSpec (cfg.stPtr, op32, w32,
      mp.getD (stepA cfg.inBs i) 0#32, mp.getD (stepB cfg.inBs i) 0#32, ()) mem K X := by
  dsimp only [rwOptShiftUnSpec]; rw [hw.op_n, hw.w_n]
  have ⟨ha_lt, hb_lt⟩ := hBox.vnode.2.2.2.2.2.2.2.2.1 ⟨hlo, hhi⟩
  have hdec := hBox.hdecIn
  have h3 : stepOp cfg.inBs i = 19 ∨ stepOp cfg.inBs i = 20 ∨ stepOp cfg.inBs i = 21 := by
    unfold opShl opAshr at *; omega
  have hmk : ∀ (f : ∀ {m n : Nat}, BVExpr m → BVExpr n → BVExpr m),
      (∀ {m n} (x : BVExpr m) (y : BVExpr n) env,
        (f x y).eval env = (f (BVExpr.const (x.eval env)) (BVExpr.const (y.eval env))).eval env) →
      (match inNodes.get? (stepA cfg.inBs i), inNodes.get? (stepB cfg.inBs i) with
       | some (.bv wa ea), some (.bv _ eb) =>
           if h : wa = stepW cfg.inBs i then some (ProgNode.bv _ (f (h ▸ ea) eb)) else none
       | _, _ => none) = some ndIn →
      ∃ eaOut eIn eOut : BVExpr (stepW cfg.inBs i),
        ndIn = .bv (stepW cfg.inBs i) eIn ∧
        (mp.getD (stepA cfg.inBs i) 0#32).toNat < s.nn ∧
        (mp.getD (stepB cfg.inBs i) 0#32).toNat < s.nn ∧
        s.ndMap.get? (mp.getD (stepA cfg.inBs i) 0#32).toNat =
          some (.bv (stepW cfg.inBs i) eaOut) ∧
        (∃ wb ebOut, s.ndMap.get? (mp.getD (stepB cfg.inBs i) 0#32).toNat =
          some (.bv wb ebOut)) ∧
        (match s.ndMap.get? (mp.getD (stepA cfg.inBs i) 0#32).toNat,
               s.ndMap.get? (mp.getD (stepB cfg.inBs i) 0#32).toNat with
         | some (.bv wa ea), some (.bv _ eb) =>
             if h : wa = stepW cfg.inBs i then some (ProgNode.bv _ (f (h ▸ ea) eb)) else none
         | _, _ => none) = some (ProgNode.bv (stepW cfg.inBs i) eOut) ∧
        ∀ env, eOut.eval env = eIn.eval env := by
    intro f hf hm0
    cases hga : inNodes.get? (stepA cfg.inBs i) with
    | none => rw [hga] at hm0; cases hm0
    | some nda => cases nda with
      | bool _ => rw [hga] at hm0; cases hm0
      | bv wa ea => cases hgb : inNodes.get? (stepB cfg.inBs i) with
        | none => rw [hga, hgb] at hm0; cases hm0
        | some ndb => cases ndb with
          | bool _ => rw [hga, hgb] at hm0; cases hm0
          | bv wb eb =>
            rw [hga, hgb] at hm0; dsimp only at hm0; split at hm0
            · rename_i hwa; subst hwa; cases hm0
              obtain ⟨hma, ea', hga', heva⟩ := mapInv_bv hBox.hMap ha_lt hga
              obtain ⟨hmb, eb', hgb', hevb⟩ := mapInv_bv hBox.hMap hb_lt hgb
              exact ⟨ea', f ea eb, f ea' eb', rfl, hma, hmb, hga', ⟨wb, eb', hgb'⟩,
                by rw [hga', hgb']; simp,
                fun env => by rw [hf ea' eb' env, hf ea eb env, heva env, hevb env]⟩
            · cases hm0
  have hShInfo : ∃ (eaOut eIn eOut : BVExpr (stepW cfg.inBs i)),
      ndIn = .bv (stepW cfg.inBs i) eIn ∧
      (mp.getD (stepA cfg.inBs i) 0#32).toNat < s.nn ∧
      (mp.getD (stepB cfg.inBs i) 0#32).toNat < s.nn ∧
      s.ndMap.get? (mp.getD (stepA cfg.inBs i) 0#32).toNat = some (.bv (stepW cfg.inBs i) eaOut) ∧
      (∃ wb ebOut, s.ndMap.get? (mp.getD (stepB cfg.inBs i) 0#32).toNat = some (.bv wb ebOut)) ∧
      decodeNode cfg.vars s.cwMap s.ndMap (stepOp cfg.inBs i) (stepW cfg.inBs i)
        (mp.getD (stepA cfg.inBs i) 0#32).toNat (mp.getD (stepB cfg.inBs i) 0#32).toNat 0 =
        some (.bv (stepW cfg.inBs i) eOut) ∧
      ∀ env, eOut.eval env = eIn.eval env := by
    rcases h3 with h | h | h <;> rw [h] at hdec ⊢
    · rw [decodeNode_19] at hdec ⊢; exact hmk .shiftLeft (fun _ _ _ => rfl) hdec
    · rw [decodeNode_20] at hdec ⊢; exact hmk .shiftRight (fun _ _ _ => rfl) hdec
    · rw [decodeNode_21] at hdec ⊢; exact hmk .arithShiftRight (fun _ _ _ => rfl) hdec
  obtain ⟨eaOut, eIn, eOut, hnd, hma, hmb, hgaOut, ⟨_, _, hgbOut⟩, hdecOut, hevsh⟩ := hShInfo
  have ⟨hta, hwa, _⟩ := outDag_bv_info hBox.hInv hma hgaOut
  have ⟨htb, _, _⟩ := outDag_bv_info hBox.hInv hmb hgbOut
  have hwf_sh := nodeArgsOk_shift (inBs := cfg.inBs) (nc := s.nc) (op := stepOp cfg.inBs i)
    hlo hhi hma hmb hta htb hwa
  refine ⟨cfg, s, eaOut, eOut, stepFrame cfg mp R, rfl, hBox.hCfg, hBox.hInv, hm,
    .inr ⟨hlo, hhi⟩, hma, hgaOut, hwf_sh, hdecOut, ?_⟩
  intro res s' m' hInv' hExt' hm' hres
  refine hBox.finBv eIn hnd res s' m' hInv' hExt' hm' fun hne => ?_
  obtain ⟨hlt, e', hgr, hev⟩ := hres hne
  exact ⟨hlt, e', hgr, fun env => by rw [hev env, hevsh env]⟩

/-! ### Group D: Predicates & Booleans (`22..31`) -/

private theorem step_predbin_prep {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)} {i : BitVec 32}
    {ndIn : ProgNode} {R : Mem 64 → Prop} {K : BitVec 32 × PUnit → Mem 64 → Prop}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K) (pred : BVBinPred)
    (hop : stepOp cfg.inBs i = opEq ∨ stepOp cfg.inBs i = opUlt)
    (hmk : mkPredBin inNodes 1 (stepA cfg.inBs i) (stepB cfg.inBs i) pred = some ndIn) :
    ∃ (wb : Nat) (eaIn ebIn eaOut ebOut : BVExpr wb),
      ndIn = .bool (.literal (.bin eaIn pred ebIn)) ∧
      (mp.getD (stepA cfg.inBs i) 0#32).toNat < s.nn ∧
      (mp.getD (stepB cfg.inBs i) 0#32).toNat < s.nn ∧
      s.ndMap.get? (mp.getD (stepA cfg.inBs i) 0#32).toNat = some (.bv wb eaOut) ∧
      s.ndMap.get? (mp.getD (stepB cfg.inBs i) 0#32).toNat = some (.bv wb ebOut) ∧
      (∀ env, eaOut.eval env = eaIn.eval env) ∧
      (∀ env, ebOut.eval env = ebIn.eval env) := by
  have ⟨ha_lt, hb_lt⟩ := hBox.vnode.2.2.2.2.2.2.2.2.2.2.1
    (by rcases hop with h | h <;> rw [h] <;> decide)
  unfold mkPredBin at hmk
  cases hga : inNodes.get? (stepA cfg.inBs i) with
  | none => rw [hga] at hmk; cases hmk
  | some nda => cases nda with
    | bool _ => rw [hga] at hmk; cases hmk
    | bv wa eaIn => cases hgb : inNodes.get? (stepB cfg.inBs i) with
      | none => rw [hga, hgb] at hmk; cases hmk
      | some ndb => cases ndb with
        | bool _ => rw [hga, hgb] at hmk; cases hmk
        | bv wb ebIn =>
          rw [hga, hgb] at hmk; dsimp only at hmk; split at hmk
          · rename_i hwb; subst hwb; cases hmk
            obtain ⟨hma, eaOut, hgaOut, heva⟩ := mapInv_bv hBox.hMap ha_lt hga
            obtain ⟨hmb, ebOut, hgbOut, hevb⟩ := mapInv_bv hBox.hMap hb_lt hgb
            exact ⟨wb, eaIn, ebIn, eaOut, ebOut, rfl, hma, hmb, hgaOut, hgbOut, heva, hevb⟩
          · cases hmk

private theorem step_eq_spec {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)}
    {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem) (hop : op32 = 22#32) :
    rwOptEqSpec (cfg.stPtr, mp.getD (stepA cfg.inBs i) 0#32,
      mp.getD (stepB cfg.inBs i) 0#32, ()) mem K X := by
  have hop22 : stepOp cfg.inBs i = opEq := by rw [← hw.op_n, hop]; rfl
  have hw1 := hBox.vnode.2.2.2.2.2.2.2.2.2.1 (by rw [hop22]; decide)
  have hdec := hBox.hdecIn; rw [hop22, hw1, show opEq = 22 from rfl, decodeNode_22] at hdec
  obtain ⟨wb, eaIn, ebIn, eaOut, ebOut, hnd, hma, hmb, hgaOut, hgbOut, heva, hevb⟩ :=
    step_predbin_prep hBox .eq (.inl hop22) hdec
  refine ⟨cfg, s, wb, eaOut, ebOut, stepFrame cfg mp R, rfl,
    hBox.hCfg, hBox.hInv, hm, hma, hmb, hgaOut, hgbOut, fun res s' m' hInv' hExt' hm' hres => ?_⟩
  refine hBox.finBool (.literal (.bin eaIn .eq ebIn)) hnd res s' m' hInv' hExt' hm' fun hne => ?_
  obtain ⟨hlt, e', hgr, hev⟩ := hres hne
  exact ⟨hlt, e', hgr, fun env => by rw [hev env, heva env, hevb env]; rfl⟩

private theorem step_ult_spec {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)}
    {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem) (hop : op32 = 23#32) :
    rwOptUltLsbSpec (cfg.stPtr, 23#32,
      mp.getD (stepA cfg.inBs i) 0#32, mp.getD (stepB cfg.inBs i) 0#32, ()) mem K X := by
  have hop23 : stepOp cfg.inBs i = opUlt := by rw [← hw.op_n, hop]; rfl
  have hw1 := hBox.vnode.2.2.2.2.2.2.2.2.2.1 (by rw [hop23]; decide)
  have hdec := hBox.hdecIn; rw [hop23, hw1, show opUlt = 23 from rfl, decodeNode_23] at hdec
  obtain ⟨wb, eaIn, ebIn, eaOut, ebOut, hnd, hma, hmb, hgaOut, hgbOut, heva, hevb⟩ :=
    step_predbin_prep hBox .ult (.inr hop23) hdec
  have ⟨hta, hwa, _⟩ := outDag_bv_info hBox.hInv hma hgaOut
  have ⟨htb, hwb, _⟩ := outDag_bv_info hBox.hInv hmb hgbOut
  have hwf_u := nodeArgsOk_predBin (inBs := cfg.inBs) (nc := s.nc) (op := opUlt)
    (by decide) (by decide) hma hmb hta htb (by rw [hwa, hwb])
  have hdec_u : decodeNode cfg.vars s.cwMap s.ndMap 23 1
      (mp.getD (stepA cfg.inBs i) 0#32).toNat (mp.getD (stepB cfg.inBs i) 0#32).toNat 0 =
      some (.bool (.literal (.bin eaOut .ult ebOut))) := by
    rw [decodeNode_23]; unfold mkPredBin; rw [hgaOut, hgbOut]; simp
  refine ⟨cfg, s, .literal (.bin eaOut .ult ebOut), stepFrame cfg mp R, rfl, hBox.hCfg, hBox.hInv,
    hm, .inl rfl, hwf_u, hdec_u, fun res s' m' hInv' hExt' hm' hres => ?_⟩
  refine hBox.finBool (.literal (.bin eaIn .ult ebIn)) hnd res s' m' hInv' hExt' hm' fun hne => ?_
  obtain ⟨hlt, e', hgr, hev⟩ := hres hne
  exact ⟨hlt, e', hgr, fun env => by
    rw [hev env]; simp [BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval, heva env, hevb env]⟩

private theorem step_getlsbd_spec {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode}
    {R : Mem 64 → Prop} {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem) (hop : op32 = 24#32) :
    rwOptUltLsbSpec (cfg.stPtr, 24#32,
      mp.getD (stepA cfg.inBs i) 0#32, b32, ()) mem K X := by
  dsimp only [rwOptUltLsbSpec]; rw [hw.b_n]
  have hop24 : stepOp cfg.inBs i = opGetLsbD := by rw [← hw.op_n, hop]; rfl
  have ha_lt := hBox.vnode.2.2.2.2.2.2.2.2.2.2.2.1 hop24
  have hw1 := hBox.vnode.2.2.2.2.2.2.2.2.2.1 (by rw [hop24]; decide)
  have hdec := hBox.hdecIn
  rw [hop24, hw1, show opGetLsbD = 24 from rfl, decodeNode_24] at hdec
  cases hga : inNodes.get? (stepA cfg.inBs i) with
  | none => rw [hga] at hdec; cases hdec
  | some nda => cases nda with
    | bool _ => rw [hga] at hdec; cases hdec
    | bv _ eaIn =>
      rw [hga] at hdec; cases hdec
      obtain ⟨hma, eaOut, hgaOut, heva⟩ := mapInv_bv hBox.hMap ha_lt hga
      have ⟨hta, _, _⟩ := outDag_bv_info hBox.hInv hma hgaOut
      have hwf_g := nodeArgsOk_getLsbD (inBs := cfg.inBs) (nc := s.nc) (b := stepB cfg.inBs i)
        hma hta
      have hdec_g : decodeNode cfg.vars s.cwMap s.ndMap 24 1
          (mp.getD (stepA cfg.inBs i) 0#32).toNat (stepB cfg.inBs i) 0 =
          some (.bool (.literal (.getLsbD eaOut (stepB cfg.inBs i)))) := by
        rw [decodeNode_24, hgaOut]
      refine ⟨cfg, s, .literal (.getLsbD eaOut (stepB cfg.inBs i)), stepFrame cfg mp R, rfl,
        hBox.hCfg, hBox.hInv, hm, .inr rfl, hwf_g, hdec_g, ?_⟩
      intro res s' m' hInv' hExt' hm' hres
      refine hBox.finBool (.literal (.getLsbD eaIn (stepB cfg.inBs i))) rfl res s' m'
        hInv' hExt' hm' fun hne => ?_
      obtain ⟨hlt, e', hgr, hev⟩ := hres hne
      exact ⟨hlt, e', hgr, fun env => by
        rw [hev env]; simp [BVLogicalExpr.eval, BVPred.eval, heva env]⟩

private theorem step_bconst_spec {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode}
    {R : Mem 64 → Prop} {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem) (hop : op32 = 25#32) :
    rwEmitBconstSpec (cfg.stPtr, a32, ()) mem K X := by
  have hop25 : stepOp cfg.inBs i = opBConst := by rw [← hw.op_n, hop]; rfl
  have ha2 := hBox.vnode.2.2.2.2.2.2.2.2.2.2.2.2.1 hop25
  have hw1 := hBox.vnode.2.2.2.2.2.2.2.2.2.1 (by rw [hop25]; decide)
  have hdec := hBox.hdecIn; rw [hop25, hw1, show opBConst = 25 from rfl, decodeNode_25] at hdec
  simp only [show Nat.beq 1 1 = true from rfl, Nat.blt_eq.mpr ha2, Bool.and_self] at hdec
  refine ⟨cfg, s, stepFrame cfg mp R, rfl, hBox.hCfg, hBox.hInv, hm,
    fun res s' m' hInv' hExt' hm' hres => ?_⟩
  refine hBox.finBool (.const (Nat.beq (stepA cfg.inBs i) 1)) (by cases hdec; rfl)
    res s' m' hInv' hExt' hm' fun hne => ?_
  obtain ⟨hlt, e', hgr, hev⟩ := hres hne
  refine ⟨hlt, e', hgr, fun env => ?_⟩
  rw [hev env]
  rcases (by omega : stepA cfg.inBs i = 0 ∨ stepA cfg.inBs i = 1) with h | h
  · rw [BitVec.eq_of_toNat_eq (by rw [hw.a_n]; exact h : a32.toNat = (0#32).toNat), h]; rfl
  · rw [BitVec.eq_of_toNat_eq (by rw [hw.a_n]; exact h : a32.toNat = (1#32).toNat), h]; rfl

private theorem step_bnot_spec {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)}
    {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem) (hop : op32 = 26#32) :
    rwOptBnotSpec (cfg.stPtr, mp.getD (stepA cfg.inBs i) 0#32, ()) mem K X := by
  have hop26 : stepOp cfg.inBs i = opBNot := by rw [← hw.op_n, hop]; rfl
  have ha_lt := hBox.vnode.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hop26
  have hw1 := hBox.vnode.2.2.2.2.2.2.2.2.2.1 (by rw [hop26]; decide)
  have hdec := hBox.hdecIn
  rw [hop26, hw1, show opBNot = 26 from rfl, decodeNode_26] at hdec
  cases hga : inNodes.get? (stepA cfg.inBs i) with
  | none => rw [hga] at hdec; cases hdec
  | some nda => cases nda with
    | bv _ _ => rw [hga] at hdec; cases hdec
    | bool eaIn =>
      rw [hga] at hdec; cases hdec
      obtain ⟨hma, eaOut, hgaOut, heva⟩ := mapInv_bool hBox.hMap ha_lt hga
      refine ⟨cfg, s, eaOut, stepFrame cfg mp R, rfl, hBox.hCfg, hBox.hInv, hm, hma, hgaOut,
        fun res s' m' hInv' hExt' hm' hres => hBox.finBool (.not eaIn) rfl res s' m'
          hInv' hExt' hm' fun hne => ?_⟩
      obtain ⟨hlt, e', hgr, hev⟩ := hres hne
      exact ⟨hlt, e', hgr, fun env => by rw [hev env, heva env]; rfl⟩

private theorem step_gate_spec {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)}
    {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem)
    (hlo : opGateAnd ≤ stepOp cfg.inBs i) (hhi : stepOp cfg.inBs i ≤ opGateOr) :
    rwOptGateSpec (cfg.stPtr, op32,
      mp.getD (stepA cfg.inBs i) 0#32, mp.getD (stepB cfg.inBs i) 0#32, ()) mem K X := by
  dsimp only [rwOptGateSpec]; rw [hw.op_n]
  have ⟨ha_lt, hb_lt⟩ := hBox.vnode.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hlo, hhi⟩
  have hw1 := hBox.vnode.2.2.2.2.2.2.2.2.2.1 (by unfold opEq opGateAnd at *; omega)
  have hdec := hBox.hdecIn; rw [hw1] at hdec
  have hmk : ∀ g, mkGateNode inNodes 1 (stepA cfg.inBs i) (stepB cfg.inBs i) g = some ndIn →
      ∃ eaIn ebIn eaOut ebOut : BVLogicalExpr,
        ndIn = .bool (.gate g eaIn ebIn) ∧
        (mp.getD (stepA cfg.inBs i) 0#32).toNat < s.nn ∧
        (mp.getD (stepB cfg.inBs i) 0#32).toNat < s.nn ∧
        s.ndMap.get? (mp.getD (stepA cfg.inBs i) 0#32).toNat = some (.bool eaOut) ∧
        s.ndMap.get? (mp.getD (stepB cfg.inBs i) 0#32).toNat = some (.bool ebOut) ∧
        mkGateNode s.ndMap 1 (mp.getD (stepA cfg.inBs i) 0#32).toNat
          (mp.getD (stepB cfg.inBs i) 0#32).toNat g = some (.bool (.gate g eaOut ebOut)) ∧
        (∀ env, eaOut.eval env = eaIn.eval env) ∧
        (∀ env, ebOut.eval env = ebIn.eval env) := by
    intro g hm0; unfold mkGateNode at hm0 ⊢
    cases hga : inNodes.get? (stepA cfg.inBs i) with
    | none => rw [hga] at hm0; cases hm0
    | some nda => cases nda with
      | bv _ _ => rw [hga] at hm0; cases hm0
      | bool ea => cases hgb : inNodes.get? (stepB cfg.inBs i) with
        | none => rw [hga, hgb] at hm0; cases hm0
        | some ndb => cases ndb with
          | bv _ _ => rw [hga, hgb] at hm0; cases hm0
          | bool eb =>
            rw [hga, hgb] at hm0; cases hm0
            obtain ⟨hma, ea', hga', heva⟩ := mapInv_bool hBox.hMap ha_lt hga
            obtain ⟨hmb, eb', hgb', hevb⟩ := mapInv_bool hBox.hMap hb_lt hgb
            exact ⟨ea, eb, ea', eb', rfl, hma, hmb, hga', hgb', by rw [hga', hgb'], heva, hevb⟩
  have h4 : stepOp cfg.inBs i = 27 ∨ stepOp cfg.inBs i = 28 ∨
      stepOp cfg.inBs i = 29 ∨ stepOp cfg.inBs i = 30 := by
    unfold opGateAnd opGateOr at *; omega
  have hGateInfo : ∃ (g : Gate) (eaIn ebIn eaOut ebOut : BVLogicalExpr),
      ndIn = .bool (.gate g eaIn ebIn) ∧
      (mp.getD (stepA cfg.inBs i) 0#32).toNat < s.nn ∧
      (mp.getD (stepB cfg.inBs i) 0#32).toNat < s.nn ∧
      s.ndMap.get? (mp.getD (stepA cfg.inBs i) 0#32).toNat = some (.bool eaOut) ∧
      s.ndMap.get? (mp.getD (stepB cfg.inBs i) 0#32).toNat = some (.bool ebOut) ∧
      decodeNode cfg.vars s.cwMap s.ndMap (stepOp cfg.inBs i) 1
        (mp.getD (stepA cfg.inBs i) 0#32).toNat (mp.getD (stepB cfg.inBs i) 0#32).toNat 0 =
        some (.bool (.gate g eaOut ebOut)) ∧
      (∀ env, eaOut.eval env = eaIn.eval env) ∧
      (∀ env, ebOut.eval env = ebIn.eval env) := by
    rcases h4 with h | h | h | h <;> rw [h] at hdec ⊢
    · rw [decodeNode_27] at hdec ⊢
      obtain ⟨e1, e2, e3, e4, h1⟩ := hmk _ hdec; exact ⟨_, e1, e2, e3, e4, h1⟩
    · rw [decodeNode_28] at hdec ⊢
      obtain ⟨e1, e2, e3, e4, h1⟩ := hmk _ hdec; exact ⟨_, e1, e2, e3, e4, h1⟩
    · rw [decodeNode_29] at hdec ⊢
      obtain ⟨e1, e2, e3, e4, h1⟩ := hmk _ hdec; exact ⟨_, e1, e2, e3, e4, h1⟩
    · rw [decodeNode_30] at hdec ⊢
      obtain ⟨e1, e2, e3, e4, h1⟩ := hmk _ hdec; exact ⟨_, e1, e2, e3, e4, h1⟩
  obtain ⟨g, eaIn, ebIn, eaOut, ebOut, hnd, hma, hmb, hgaOut, hgbOut, hdecOut, heva, hevb⟩ :=
    hGateInfo
  have ⟨hta, _⟩ := outDag_bool_info hBox.hInv hma hgaOut
  have ⟨htb, _⟩ := outDag_bool_info hBox.hInv hmb hgbOut
  have hwf_g := nodeArgsOk_gate (inBs := cfg.inBs) (nc := s.nc) (op := stepOp cfg.inBs i)
    hlo hhi hma hmb hta htb
  refine ⟨cfg, s, .gate g eaOut ebOut, stepFrame cfg mp R, rfl, hBox.hCfg, hBox.hInv, hm,
    ⟨hlo, hhi⟩, hwf_g, hdecOut, ?_⟩
  intro res s' m' hInv' hExt' hm' hres
  refine hBox.finBool (.gate g eaIn ebIn) hnd res s' m' hInv' hExt' hm' fun hne => ?_
  obtain ⟨hlt, e', hgr, hev⟩ := hres hne
  exact ⟨hlt, e', hgr, fun env => by
    rw [hev env]; simp [BVLogicalExpr.eval, heva env, hevb env]⟩

private theorem step_ite_spec {cfg : RwCfg} {inCw : BinTree Nat} {inNodes : BinTree ProgNode}
    {inProg : BVLogicalExpr} {s : RwState} {mp : List (BitVec 32)}
    {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode} {R : Mem 64 → Prop}
    {K : BitVec 32 × PUnit → Mem 64 → Prop} {X : XPost} {mem : Mem 64}
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R K)
    (_hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hm : (RwMem cfg s ⋆ stepFrame cfg mp R) mem) (hop31 : stepOp cfg.inBs i = opIte) :
    rwOptIteSpec (cfg.stPtr, mp.getD (stepA cfg.inBs i) 0#32,
      mp.getD (stepB cfg.inBs i) 0#32, mp.getD (stepC cfg.inBs i) 0#32, ()) mem K X := by
  have ⟨ha_lt, hb_lt, hc_lt⟩ := hBox.vnode.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hop31
  have hw1 := hBox.vnode.2.2.2.2.2.2.2.2.2.1 (by rw [hop31]; decide)
  have hdec := hBox.hdecIn
  rw [hop31, hw1, show opIte = 31 from rfl, decodeNode_31] at hdec
  cases hga : inNodes.get? (stepA cfg.inBs i) with
  | none => rw [hga] at hdec; cases hdec
  | some nda => cases nda with
    | bv _ _ => rw [hga] at hdec; cases hdec
    | bool edIn => cases hgb : inNodes.get? (stepB cfg.inBs i) with
      | none => rw [hga, hgb] at hdec; cases hdec
      | some ndb => cases ndb with
        | bv _ _ => rw [hga, hgb] at hdec; cases hdec
        | bool elIn => cases hgc : inNodes.get? (stepC cfg.inBs i) with
          | none => rw [hga, hgb, hgc] at hdec; cases hdec
          | some ndc => cases ndc with
            | bv _ _ => rw [hga, hgb, hgc] at hdec; cases hdec
            | bool erIn =>
              rw [hga, hgb, hgc] at hdec; cases hdec
              obtain ⟨hma, edOut, hgaOut, hevd⟩ := mapInv_bool hBox.hMap ha_lt hga
              obtain ⟨hmb, elOut, hgbOut, hevl⟩ := mapInv_bool hBox.hMap hb_lt hgb
              obtain ⟨hmc, erOut, hgcOut, hevr⟩ := mapInv_bool hBox.hMap hc_lt hgc
              refine ⟨cfg, s, edOut, elOut, erOut, stepFrame cfg mp R, rfl,
                hBox.hCfg, hBox.hInv, hm, hma, hmb, hmc, hgaOut, hgbOut, hgcOut, ?_⟩
              intro res s' m' hInv' hExt' hm' hres
              refine hBox.finBool (.ite edIn elIn erIn) rfl res s' m'
                hInv' hExt' hm' fun hne => ?_
              obtain ⟨hlt, e', hgr, hev⟩ := hres hne
              exact ⟨hlt, e', hgr, fun env => by
                rw [hev env, hevd env, hevl env, hevr env]; simp [BVLogicalExpr.eval]⟩

/-! ## 4. WP Proof for `rw_step_node` -/

private abbrev eLet1a {t r : Ty} (c : OpCode [t] [r]) (a : Arg Val t)
    (k : Tup Val [r] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [t], code := c, args := (a, ()) } k

private abbrev eLet2a {t1 t2 r : Ty} (c : OpCode [t1, t2] [r]) (a1 : Arg Val t1) (a2 : Arg Val t2)
    (k : Tup Val [r] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [t1, t2], code := c, args := (a1, a2, ()) } k

private abbrev cmp32a (op : CmpOp) : OpCode [i32, i32] [.bool] := OpCode.cmp op i32 .bool rfl
private abbrev cmp64a (op : CmpOp) : OpCode [i64, i64] [.bool] := OpCode.cmp op i64 .bool rfl

private abbrev eGrp1a (ts : List Ty) (b : Tup Val ts → Expr Val Cont [i32])
    (k : Tup Cont [ts] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (fun _ => Blocks.cons (ts := ts) b Blocks.nil) k

private abbrev ldMpExpr (mpPtr : BitVec 64) (idx : BitVec 32)
    (k : BitVec 32 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  eLet1a (OpCode.zext 32 64) (.var idx) fun p0 =>
  eLet2a (OpCode.mul i64) (.var p0.fst) (.imm 4) fun p1 =>
  eLet2a (OpCode.add i64) (.var mpPtr) (.var p1.fst) fun p2 =>
  Expr.load i32 (.var p2.fst) k

private abbrev callRet (as : List Ty) (f : Sym) (args : Tup (Arg Val) as) : Expr Val Cont [i32] :=
  Expr.call (as := as) (bs := [i32]) f args fun r => Expr.ret (.var r.fst, ())

private abbrev stepNwExpr (w32 : BitVec 32) (k : BitVec 64 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  eLet1a (OpCode.zext 32 64) (.var w32) fun pw =>
  eLet2a (OpCode.add i64) (.var pw.fst) (.imm 31) fun pw1 =>
  eLet1a (OpCode.sext 32 64) (.imm 5) fun p5 =>
  eLet2a (OpCode.lshr i64) (.var pw1.fst) (.var p5.fst) fun pnw => k pnw.fst

private abbrev stepConstExpr (cfg : RwCfg) (cwOff64 : BitVec 64) (w32 a32 : BitVec 32) :
    Expr Val Cont [i32] :=
  eLet2a (cmp32a .ule) (.var w32) (.imm 64) fun p0 =>
  Expr.jnz (.var p0.fst)
    (stepNwExpr w32 fun nw =>
      eGrp1a [i64]
        (fun pv =>
          eGrp1a [i64]
            (fun pv2 => callRet [i64, i32, i64] "rw_emit_const64"
              (.var cfg.stPtr, .var w32, .var pv2.fst, ()))
            fun Js2 =>
              eLet2a (cmp64a .uge) (.var nw) (.imm 2) fun pc2 =>
              Expr.jnz (.var pc2.fst)
                (eLet1a (OpCode.zext 32 64) (.var a32) fun pa =>
                eLet2a (OpCode.add i64) (.var cwOff64) (.var pa.fst) fun po0 =>
                eLet2a (OpCode.add i64) (.var po0.fst) (.imm 1) fun po1 =>
                Expr.call (as := [i64, i64]) (bs := [i32]) "rw_rd32"
                  (.var cfg.inPtr, .var po1.fst, ()) fun prd =>
                eLet1a (OpCode.zext 32 64) (.var prd.fst) fun prd64 =>
                eLet1a (OpCode.sext 32 64) (.imm 32) fun p32 =>
                eLet2a (OpCode.shl i64) (.var prd64.fst) (.var p32.fst) fun psh =>
                eLet2a (OpCode.or i64) (.var pv.fst) (.var psh.fst) fun por =>
                Expr.jump Js2.fst (.var por.fst, ()))
                (Expr.jump Js2.fst (.var pv.fst, ())))
        (fun Js1 =>
          eLet2a (cmp64a .uge) (.var nw) (.imm 1) fun pc1 =>
          Expr.jnz (.var pc1.fst)
            (eLet1a (OpCode.zext 32 64) (.var a32) fun pa =>
            eLet2a (OpCode.add i64) (.var cwOff64) (.var pa.fst) fun po0 =>
            Expr.call (as := [i64, i64]) (bs := [i32]) "rw_rd32"
              (.var cfg.inPtr, .var po0.fst, ()) fun prd =>
            eLet1a (OpCode.zext 32 64) (.var prd.fst) fun prd64 =>
            Expr.jump Js1.fst (.var prd64.fst, ()))
            (Expr.jump Js1.fst (.imm 0, ()))))
    (stepNwExpr w32 fun nw =>
      eLet2a (OpCode.mul i64) (.imm 11) (.imm 8) fun p2 =>
      eLet2a (OpCode.add i64) (.var cfg.stPtr) (.var p2.fst) fun p3 =>
      Expr.load i64 (.var p3.fst) fun ld =>
      eLet2a (OpCode.add i64) (.var ld) (.var nw) fun p4 =>
      eLet2a (OpCode.mul i64) (.imm 12) (.imm 8) fun p5 =>
      eLet2a (OpCode.add i64) (.var cfg.stPtr) (.var p5.fst) fun p6 =>
      Expr.load i64 (.var p6.fst) fun ld1 =>
      eLet2a (cmp64a .ugt) (.var p4.fst) (.var ld1) fun p7 =>
      Expr.jnz (.var p7.fst) (Expr.ret (.imm 4294967295, ()))
        (eLet2a (OpCode.mul i64) (.imm 5) (.imm 8) fun p8 =>
        eLet2a (OpCode.add i64) (.var cfg.stPtr) (.var p8.fst) fun p9 =>
        Expr.load i64 (.var p9.fst) fun ld2 =>
        Expr.group
          (fun Js => Blocks.cons (ts := [i64])
            (fun pk =>
              eLet2a (cmp64a .ult) (.var pk.fst) (.var nw) fun p11 =>
              Expr.jnz (.var p11.fst)
                (eLet2a (OpCode.add i64) (.var ld) (.var pk.fst) fun pd0 =>
                eLet2a (OpCode.mul i64) (.var pd0.fst) (.imm 4) fun pd1 =>
                eLet2a (OpCode.add i64) (.var ld2) (.var pd1.fst) fun pdst =>
                eLet1a (OpCode.zext 32 64) (.var a32) fun pa =>
                eLet2a (OpCode.add i64) (.var cwOff64) (.var pa.fst) fun ps0 =>
                eLet2a (OpCode.add i64) (.var ps0.fst) (.var pk.fst) fun psrc =>
                Expr.call (as := [i64, i64]) (bs := [i32]) "rw_rd32"
                  (.var cfg.inPtr, .var psrc.fst, ()) fun prd =>
                Expr.store (.var prd.fst) (.var pdst.fst)
                  (eLet2a (OpCode.add i64) (.var pk.fst) (.imm 1) fun pk1 =>
                  Expr.jump Js.fst (.var pk1.fst, ())))
                (eLet2a (OpCode.mul i64) (.imm 11) (.imm 8) fun q0 =>
                eLet2a (OpCode.add i64) (.var cfg.stPtr) (.var q0.fst) fun q1 =>
                eLet2a (OpCode.add i64) (.var ld) (.var nw) fun q2 =>
                Expr.store (.var q2.fst) (.var q1.fst)
                  (eLet1a (OpCode.trunc 64 32) (.var ld) fun qnc =>
                  callRet [i64, i32, i32, i32, i32, i32] "rw_emit_raw"
                    (.var cfg.stPtr, .imm 1, .var w32, .var qnc.fst, .imm 0, .imm 0, ()))))
            Blocks.nil)
          (fun Js => Expr.jump Js.fst (.imm 0, ()))))

private theorem step_const_wp {Γ : Env} {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {mem : Mem 64}
    (hRd : Γ.Has "rw_rd32" rwRd32Spec) (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R Q)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hmR : (RwMem cfg s ⋆ bytes cfg.inPtr cfg.inBs ⋆ array (t := i32) cfg.mpPtr mp ⋆ R) mem)
    (hop : op32 = 1#32) :
    wp Γ Q X (stepConstExpr cfg (8 + BitVec.ofNat 64 (u32At cfg.inBs 2) <<< (1 : BitVec 64))
      w32 a32) mem := by
  have hInFit : cfg.inBs.length < 2 ^ 60 := Nat.lt_trans hBox.hCfg.inLenLt (by decide)
  have hCwCapLt := hBox.hCfg.cwCapLt; have hCwLen := hBox.hInv.outCwLen
  have hNcLe := hBox.hInv.ncLe
  obtain ⟨_, hcwOff64, _, _⟩ := step_hdr_offsets hBox.hParsed hBox.hi
  obtain ⟨hnw_eq, _⟩ := step_const_nw_a64 hw
  have hop1 : stepOp cfg.inBs i = opConst := by rw [← hw.op_n, hop]; rfl
  have hRdIn : ∀ idx64 : BitVec 64, 4 * idx64.toNat + 4 ≤ cfg.inBs.length →
      ∀ (K : BitVec 32 × PUnit → Mem 64 → Prop),
      K (BitVec.ofNat 32 (u32At cfg.inBs idx64.toNat), ()) mem →
      Γ "rw_rd32" [i64, i64] [i32] (cfg.inPtr, idx64, ()) mem K X :=
    fun idx64 hlt K hK => hRd (cfg.inPtr, idx64, ()) mem K X
      ⟨cfg.inBs, RwMem cfg s ⋆ array (t := i32) cfg.mpPtr mp ⋆ R,
        by framecalc using hmR, hlt, hInFit, hK⟩
  have hm := hmR; unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have : w32.toNat ≤ 64 := by bv_omega
        have hw64 : stepW cfg.inBs i ≤ 64 := by have := hw.w_n; omega
        have hcw_ok := hBox.vnode.2.2.1 hop1
        refine wp_join_state (ts := [i64]) (fun v : BitVec 64 => (v, ()))
          (fun v m1 => m1 = mem ∧ v = if 1 ≤ stepNw cfg.inBs i then
            BitVec.ofNat 64 ((inCw.get? (stepA cfg.inBs i)).getD 0) else 0#64) ?_ ?_
        · intro _JC1 v m1 ⟨rfl, hv1⟩
          refine wp_join_state (ts := [i64]) (fun v2 : BitVec 64 => (v2, ()))
            (fun v2 m2 => m2 = m1 ∧ v2 = if 2 ≤ stepNw cfg.inBs i then
              v ||| (BitVec.ofNat 64 ((inCw.get? (stepA cfg.inBs i + 1)).getD 0) <<< (32 : Nat))
            else v) ?_ ?_
          · intro _JC2 v2 m2 ⟨rfl, hv2⟩
            refine wp_call_of_spec _ _ (hConst (cfg.stPtr, w32, v2, ()) m2 _ X ?_)
            refine step_const_le64_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) hop1 hw64 hv1 hv2
            intro _ _ hq; sym => fsteps_nogrp
          · intro JC2 hJC2; sym =>
              fsteps_nogrp
              · ftactic =>
                  have hge2 : 2 ≤ stepNw cfg.inBs i := by
                    dsimp only [stepNw, stepW, stepBase]; erw [← hnw_eq]; exact hc
                  have ⟨ha_le, hnw_le⟩ :=
                    hcw_ok (by dsimp only [stepNw, stepW, stepBase] at hge2 ⊢; omega)
                  obtain ⟨hidx1, hbnd1, hgc1, hsw1⟩ := step_const_cw_load hBox.hParsed
                    hw hcwOff64 (d := 1) (by omega)
                    (by dsimp only [stepNw, stepW, stepA, stepBase] at *; omega)
                  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hidx1
                  refine wp_call_of_spec _ _
                    (hRdIn _ (by dsimp only [Arg.val]; erw [hidx1]; exact hbnd1) _ ?_)
                  dsimp only [Arg.val]; erw [hidx1]; sym => fsteps_nogrp; ftactic =>
                    exact ⟨rfl, by simp only [hge2, ↓reduceIte, hgc1, Option.getD_some, hsw1]⟩
              · ftactic =>
                  have hlt2 : ¬ 2 ≤ stepNw cfg.inBs i := by
                    dsimp only [stepNw, stepW, stepBase]; erw [← hnw_eq]; exact hc
                  exact ⟨rfl, by simp [hlt2]⟩
        · intro JC1 hJC1; sym =>
            fsteps_nogrp
            · ftactic =>
                have hge1 : 1 ≤ stepNw cfg.inBs i := by
                  dsimp only [stepNw, stepW, stepBase]; erw [← hnw_eq]; exact hc
                have ⟨ha_le, hnw_le⟩ :=
                  hcw_ok (by dsimp only [stepNw, stepW, stepBase] at hge1 ⊢; omega)
                obtain ⟨hidx0, hbnd0, hgc0, hsw0⟩ := step_const_cw_load hBox.hParsed
                  hw hcwOff64 (d := 0) (by omega)
                  (by dsimp only [stepNw, stepW, stepA, stepBase] at *; omega)
                simp only [↓reduceIte, Nat.add_zero] at hidx0 hbnd0 hgc0 hsw0
                refine wp_call_of_spec _ _
                  (hRdIn _ (by dsimp only [Arg.val]; erw [hidx0]; exact hbnd0) _ ?_)
                dsimp only [Arg.val]; erw [hidx0]; sym => fsteps_nogrp; ftactic =>
                  exact ⟨rfl, by simp only [hge1, ↓reduceIte, hgc0, Option.getD_some, hsw0]⟩
            · ftactic =>
                have hlt1 : ¬ 1 ≤ stepNw cfg.inBs i := by
                  dsimp only [stepNw, stepW, stepBase]; erw [← hnw_eq]; exact hc
                exact ⟨rfl, by simp [hlt1]⟩
    · ftactic =>
        exact hBox.hQ rwErr s mem hBox.hInv (OutDagExt.refl s) hmR (fun h => (h rfl).elim)
    · ftactic =>
        have : ¬ w32.toNat ≤ 64 := by bv_omega
        have hwgt : 64 < stepW cfg.inBs i := by have := hw.w_n; omega
        have hwLt : stepW cfg.inBs i < 2 ^ 32 := by simpa [u32Bound] using u32At_lt cfg.inBs _
        have hnc_nw : s.nc + stepNw cfg.inBs i ≤ cfg.cwCap := by
          have h : ¬ cfg.cwCap % 2 ^ 64 <
            (s.nc + ((BitVec.setWidth 64 w32 + 31#64) >>> (5 : Nat)).toNat) % 2 ^ 64 :=
              by assumption
          erw [hnw_eq] at h; dsimp only [stepNw, stepW, stepBase] at hwLt h ⊢; omega
        refine wp_loop_inv (ts := [i64])
          (fun (k, ()) mL => k.toNat ≤ stepNw cfg.inBs i ∧
            ConstCopyInv cfg s mp R (stepA cfg.inBs i) k.toNat mL)
          (fun (k, ()) _ => stepNw cfg.inBs i - k.toNat)
          (fun J hJ => by
            sym => fsteps_nogrp; ftactic =>
              exact ⟨by simp, s.outCw, s.cwMap, hCwLen,
                fun _ _ => ⟨rfl, rfl⟩, fun _ h => by simp at h, hmR⟩)
          (fun J (k, ()) mL ⟨hk_le, ocw, cwm, hocwLen, hkeep, hcopied, hmL⟩ _ih => ?_)
        unfold RwMem rwStWords at hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hk_lt : k.toNat < stepNw cfg.inBs i := by
                dsimp only [stepNw, stepW, stepBase] at hnw_eq ⊢; rw [← hnw_eq]; exact hc
              obtain ⟨hidx, hbnd, hd1, hd2, hk1⟩ :=
                step_const_loop_arith hBox hw hcwOff64 hop1 hnc_nw hk_lt
              refine wp_call_of_spec _ _ (hRd (cfg.inPtr, _, ()) mL _ X
                ⟨cfg.inBs, RwMem cfg { s with outCw := ocw } ⋆ array (t := i32) cfg.mpPtr mp ⋆ R,
                  by unfold RwMem rwStWords; framecalc using hmL,
                  by dsimp only [Arg.val]; erw [hidx]; exact hbnd, hInFit, ?_⟩)
              dsimp only [Arg.val]; erw [hidx]
              sym =>
                fsteps_nogrp
                · ftactic => erw [hk1]; omega
                · ftactic =>
                    refine ⟨by erw [hk1]; omega, ?_⟩; erw [hk1]
                    exact constCopyInv_step hBox.hCfg (by omega) hocwLen hkeep hcopied hd1
                      (by dsimp only; unfold RwMem rwStWords; framecalc)
          · ftactic =>
              have hk_eq : k.toNat = stepNw cfg.inBs i := by
                have h : ¬ k.toNat < ((BitVec.setWidth 64 w32 + 31#64) >>> (5 : Nat)).toNat := hc
                erw [hnw_eq] at h; dsimp only [stepNw, stepW, stepBase] at hk_le h ⊢; omega
              rw [hk_eq] at hcopied
              have hnc_add :
                  BitVec.ofNat 64 s.nc + ((BitVec.setWidth 64 w32 + 31#64) >>> (5 : Nat)) =
                  BitVec.ofNat 64 (s.nc + stepNw cfg.inBs i) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hnw_eq,
                  Nat.mod_eq_of_lt (by omega : s.nc < 2 ^ 64),
                  Nat.mod_eq_of_lt (by dsimp only [stepNw] at *; omega)]
              let s1 : RwState :=
                { s with nc := s.nc + stepNw cfg.inBs i, outCw := ocw, cwMap := cwm }
              sym => fsteps_nogrp; ftactic =>
                rename_i mSt hmSt
                have hm1 : (RwMem cfg s1 ⋆ stepFrame cfg mp R) mSt := by
                  unfold RwMem rwStWords stepFrame; rw [hnc_add] at hmSt; framecalc using hmSt
                refine wp_call_of_spec _ _
                  (hRaw (cfg.stPtr, 1#32, w32,
                    BitVec.setWidth 32 (BitVec.ofNat 64 s.nc), 0#32, 0#32, ()) mSt _ X ?_)
                refine step_const_gt64_spec (hBox.mapPost ?_) hw hop1 hwgt hnc_nw
                  hocwLen hkeep hcopied hm1
                intro _ _ hq; sym => fsteps_nogrp

private abbrev stepPredBoolExpr (cfg : RwCfg) (op32 a32 b32 c32 : BitVec 32) :
    Expr Val Cont [i32] :=
  eLet2a (cmp32a .eq) (.var op32) (.imm 22) fun p22 =>
  Expr.jnz (.var p22.fst)
    (ldMpExpr cfg.mpPtr a32 fun ma => ldMpExpr cfg.mpPtr b32 fun mb =>
      callRet [i64, i32, i32] "rw_opt_eq" (.var cfg.stPtr, .var ma, .var mb, ()))
    (eLet2a (cmp32a .eq) (.var op32) (.imm 23) fun p23 =>
    Expr.jnz (.var p23.fst)
      (ldMpExpr cfg.mpPtr a32 fun ma => ldMpExpr cfg.mpPtr b32 fun mb =>
        callRet [i64, i32, i32, i32] "rw_opt_ult_lsb"
          (.var cfg.stPtr, .imm 23, .var ma, .var mb, ()))
      (eLet2a (cmp32a .eq) (.var op32) (.imm 24) fun p24 =>
      Expr.jnz (.var p24.fst)
        (ldMpExpr cfg.mpPtr a32 fun ma =>
          callRet [i64, i32, i32, i32] "rw_opt_ult_lsb"
            (.var cfg.stPtr, .imm 24, .var ma, .var b32, ()))
        (eLet2a (cmp32a .eq) (.var op32) (.imm 25) fun p25 =>
        Expr.jnz (.var p25.fst)
          (callRet [i64, i32] "rw_emit_bconst" (.var cfg.stPtr, .var a32, ()))
          (eLet2a (cmp32a .eq) (.var op32) (.imm 26) fun p26 =>
          Expr.jnz (.var p26.fst)
            (ldMpExpr cfg.mpPtr a32 fun ma =>
              callRet [i64, i32] "rw_opt_bnot" (.var cfg.stPtr, .var ma, ()))
            (eLet2a (cmp32a .ule) (.var op32) (.imm 30) fun p30 =>
            Expr.jnz (.var p30.fst)
              (ldMpExpr cfg.mpPtr a32 fun ma => ldMpExpr cfg.mpPtr b32 fun mb =>
                callRet [i64, i32, i32, i32] "rw_opt_gate"
                  (.var cfg.stPtr, .var op32, .var ma, .var mb, ()))
              (ldMpExpr cfg.mpPtr a32 fun ma => ldMpExpr cfg.mpPtr b32 fun mb =>
                ldMpExpr cfg.mpPtr c32 fun mc =>
                  callRet [i64, i32, i32, i32] "rw_opt_ite"
                    (.var cfg.stPtr, .var ma, .var mb, .var mc, ())))))))

private theorem step_pred_bool_wp {Γ : Env} {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {mem : Mem 64}
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hEq : Γ.Has "rw_opt_eq" rwOptEqSpec) (hUlt : Γ.Has "rw_opt_ult_lsb" rwOptUltLsbSpec)
    (hBNot : Γ.Has "rw_opt_bnot" rwOptBnotSpec) (hGate : Γ.Has "rw_opt_gate" rwOptGateSpec)
    (hIte : Γ.Has "rw_opt_ite" rwOptIteSpec)
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R Q)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hmR : (RwMem cfg s ⋆ bytes cfg.inPtr cfg.inBs ⋆ array (t := i32) cfg.mpPtr mp ⋆ R) mem)
    (hgt21 : ¬ op32.toNat ≤ 21) :
    wp Γ Q X (stepPredBoolExpr cfg op32 a32 b32 c32) mem := by
  obtain ⟨hma1, hma2⟩ := step_mp_idx a32; obtain ⟨hmb1, hmb2⟩ := step_mp_idx b32
  obtain ⟨hmc1, hmc2⟩ := step_mp_idx c32
  sym =>
    fstep; fstep
    · ftactic =>
        obtain ⟨ha_mp, hb_mp, hmp_a, hmp_b⟩ := step_mp_ab hBox hw (by rw [‹op32 = 22#32›]; decide)
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_of_spec _ _ (hEq (cfg.stPtr, _, _, ()) mem _ X ?_)
          dsimp only [Arg.val]; rw [hmp_a, hmp_b]
          refine step_eq_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) ‹op32 = 22#32›
          intro _ _ hq; sym => fsteps_nogrp
    fstep; fstep
    · ftactic =>
        obtain ⟨ha_mp, hb_mp, hmp_a, hmp_b⟩ := step_mp_ab hBox hw (by rw [‹op32 = 23#32›]; decide)
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_of_spec _ _ (hUlt (cfg.stPtr, 23#32, _, _, ()) mem _ X ?_)
          dsimp only [Arg.val]; rw [hmp_a, hmp_b]
          refine step_ult_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) ‹op32 = 23#32›
          intro _ _ hq; sym => fsteps_nogrp
    fstep; fstep
    · ftactic =>
        obtain ⟨ha_mp, hmp_a⟩ := step_mp_a hBox hw (by rw [‹op32 = 24#32›]; decide)
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_of_spec _ _ (hUlt (cfg.stPtr, 24#32, _, b32, ()) mem _ X ?_)
          dsimp only [Arg.val]; rw [hmp_a]
          refine step_getlsbd_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) ‹op32 = 24#32›
          intro _ _ hq; sym => fsteps_nogrp
    fstep; fstep
    · ftactic =>
        refine wp_call_of_spec _ _ (hBConst (cfg.stPtr, a32, ()) mem _ X ?_)
        refine step_bconst_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) ‹op32 = 25#32›
        intro _ _ hq; sym => fsteps_nogrp
    fstep; fstep
    · ftactic =>
        obtain ⟨ha_mp, hmp_a⟩ := step_mp_a hBox hw (by rw [‹op32 = 26#32›]; decide)
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_of_spec _ _ (hBNot (cfg.stPtr, _, ()) mem _ X ?_)
          dsimp only [Arg.val]; rw [hmp_a]
          refine step_bnot_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) ‹op32 = 26#32›
          intro _ _ hq; sym => fsteps_nogrp
    fstep; fstep
    · ftactic =>
        obtain ⟨hlo, hhi⟩ := step_rng_27_30 hw.op_n hgt21
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by bv_omega)
        obtain ⟨ha_mp, hb_mp, hmp_a, hmp_b⟩ := step_mp_ab hBox hw
          (by have := hw.op_n; unfold opGateAnd opGateOr at *; omega)
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_of_spec _ _ (hGate (cfg.stPtr, op32, _, _, ()) mem _ X ?_)
          dsimp only [Arg.val]; rw [hmp_a, hmp_b]
          refine step_gate_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) hlo hhi
          intro _ _ hq; sym => fsteps_nogrp
    · ftactic =>
        have hop31 : stepOp cfg.inBs i = opIte := by
          have : ¬ op32.toNat ≤ 30 := by bv_omega
          have := hBox.vnode.1; have := hw.op_n; unfold opIte; omega
        have hop32_31 : op32.toNat = 31 := by rw [hw.op_n, hop31]; rfl
        obtain ⟨ha_mp, hb_mp, hmp_a, hmp_b⟩ := step_mp_ab hBox hw (by rw [hop32_31]; decide)
        obtain ⟨hc_mp, hmp_c⟩ := step_mp_c hBox hw hop32_31
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_of_spec _ _ (hIte (cfg.stPtr, _, _, _, ()) mem _ X ?_)
          dsimp only [Arg.val]; rw [hmp_a, hmp_b, hmp_c]
          refine step_ite_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) hop31
          intro _ _ hq; sym => fsteps_nogrp

private abbrev stepGe8Expr (cfg : RwCfg) (op32 w32 a32 b32 c32 : BitVec 32) (JD : Cont []) :
    Expr Val Cont [i32] :=
  eLet2a (cmp32a .eq) (.var op32) (.imm 8) fun p8 =>
  Expr.jnz (.var p8.fst) (Expr.jump JD ())
    (eLet2a (cmp32a .eq) (.var op32) (.imm 9) fun p9 =>
    Expr.jnz (.var p9.fst) (Expr.jump JD ())
      (eLet2a (cmp32a .eq) (.var op32) (.imm 10) fun p10 =>
      Expr.jnz (.var p10.fst)
        (ldMpExpr cfg.mpPtr a32 fun ma =>
          callRet [i64, i32, i32] "rw_opt_not" (.var cfg.stPtr, .var w32, .var ma, ()))
        (eLet2a (cmp32a .ule) (.var op32) (.imm 16) fun p16 =>
        Expr.jnz (.var p16.fst)
          (ldMpExpr cfg.mpPtr a32 fun ma =>
            callRet [i64, i32, i32, i32, i32] "rw_opt_shift_un"
              (.var cfg.stPtr, .var op32, .var w32, .var ma, .var b32, ()))
          (eLet2a (cmp32a .eq) (.var op32) (.imm 17) fun p17 =>
          Expr.jnz (.var p17.fst)
            (ldMpExpr cfg.mpPtr a32 fun ma => ldMpExpr cfg.mpPtr b32 fun mb =>
              callRet [i64, i32, i32, i32, i32] "rw_opt_slice"
                (.var cfg.stPtr, .imm 17, .var w32, .var ma, .var mb, ()))
            (eLet2a (cmp32a .eq) (.var op32) (.imm 18) fun p18 =>
            Expr.jnz (.var p18.fst)
              (ldMpExpr cfg.mpPtr a32 fun ma =>
                callRet [i64, i32, i32, i32, i32] "rw_opt_slice"
                  (.var cfg.stPtr, .imm 18, .var w32, .var ma, .var b32, ()))
              (eLet2a (cmp32a .ule) (.var op32) (.imm 21) fun p21 =>
              Expr.jnz (.var p21.fst)
                (ldMpExpr cfg.mpPtr a32 fun ma => ldMpExpr cfg.mpPtr b32 fun mb =>
                  callRet [i64, i32, i32, i32, i32] "rw_opt_shift_un"
                    (.var cfg.stPtr, .var op32, .var w32, .var ma, .var mb, ()))
                (stepPredBoolExpr cfg op32 a32 b32 c32)))))))

private theorem step_ge8_wp {Γ : Env} {cfg : RwCfg} {inCw : BinTree Nat}
    {inNodes : BinTree ProgNode} {inProg : BVLogicalExpr} {s : RwState}
    {mp : List (BitVec 32)} {i op32 w32 a32 b32 c32 : BitVec 32} {ndIn : ProgNode}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {mem : Mem 64}
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hNot : Γ.Has "rw_opt_not" rwOptNotSpec)
    (hSh : Γ.Has "rw_opt_shift_un" rwOptShiftUnSpec)
    (hSl : Γ.Has "rw_opt_slice" rwOptSliceSpec) (hEq : Γ.Has "rw_opt_eq" rwOptEqSpec)
    (hUlt : Γ.Has "rw_opt_ult_lsb" rwOptUltLsbSpec) (hBNot : Γ.Has "rw_opt_bnot" rwOptBnotSpec)
    (hGate : Γ.Has "rw_opt_gate" rwOptGateSpec) (hIte : Γ.Has "rw_opt_ite" rwOptIteSpec)
    (hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R Q)
    (hw : StepWords cfg.inBs i op32 w32 a32 b32 c32)
    (hmR : (RwMem cfg s ⋆ bytes cfg.inPtr cfg.inBs ⋆ array (t := i32) cfg.mpPtr mp ⋆ R) mem)
    (hge8 : 8 ≤ op32.toNat) (JD : Cont [])
    (hJD : ∀ (u : Unit) (m' : Mem 64),
      (m' = mem ∧ (stepOp cfg.inBs i = opUdiv ∨ stepOp cfg.inBs i = opUmod)) → JD u m') :
    wp Γ Q X (stepGe8Expr cfg op32 w32 a32 b32 c32 JD) mem := by
  obtain ⟨hma1, hma2⟩ := step_mp_idx a32; obtain ⟨hmb1, hmb2⟩ := step_mp_idx b32
  sym =>
    fstep; fstep
    · ftactic =>
        have hop_n := hw.op_n; dsimp only [stepOp, stepBase] at hop_n
        exact hJD () mem ⟨rfl, .inl (by rw [← hop_n, ‹op32 = 8#32›]; rfl)⟩
    fstep; fstep
    · ftactic =>
        have hop_n := hw.op_n; dsimp only [stepOp, stepBase] at hop_n
        exact hJD () mem ⟨rfl, .inr (by rw [← hop_n, ‹op32 = 9#32›]; rfl)⟩
    fstep; fstep
    · ftactic =>
        obtain ⟨ha_mp, hmp_a⟩ := step_mp_a hBox hw (by rw [‹op32 = 10#32›]; decide)
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_of_spec _ _ (hNot (cfg.stPtr, w32, _, ()) mem _ X ?_)
          dsimp only [Arg.val]; rw [hmp_a]
          refine step_not_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) ‹op32 = 10#32›
          intro _ _ hq; sym => fsteps_nogrp
    fstep; fstep
    · ftactic =>
        obtain ⟨hlo, hhi⟩ := step_rng_11_16 hw.op_n hge8
          (by assumption) (by assumption) (by assumption) (by bv_omega)
        obtain ⟨ha_mp, hmp_a⟩ := step_mp_a hBox hw
          (by have := hw.op_n; unfold opRotL opCpop at *; omega)
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_of_spec _ _ (hSh (cfg.stPtr, op32, w32, _, b32, ()) mem _ X ?_)
          dsimp only [Arg.val]; rw [hmp_a]
          refine step_un_rot_cpop_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) hlo hhi
          intro _ _ hq; sym => fsteps_nogrp
    fstep; fstep
    · ftactic =>
        obtain ⟨ha_mp, hb_mp, hmp_a, hmp_b⟩ := step_mp_ab hBox hw (by rw [‹op32 = 17#32›]; decide)
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_of_spec _ _ (hSl (cfg.stPtr, 17#32, w32, _, _, ()) mem _ X ?_)
          dsimp only [Arg.val]; rw [hmp_a, hmp_b]
          refine step_append_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) ‹op32 = 17#32›
          intro _ _ hq; sym => fsteps_nogrp
    fstep; fstep
    · ftactic =>
        obtain ⟨ha_mp, hmp_a⟩ := step_mp_a hBox hw (by rw [‹op32 = 18#32›]; decide)
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_of_spec _ _ (hSl (cfg.stPtr, 18#32, w32, _, b32, ()) mem _ X ?_)
          dsimp only [Arg.val]; rw [hmp_a]
          refine step_replicate_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) ‹op32 = 18#32›
          intro _ _ hq; sym => fsteps_nogrp
    fstep; fstep
    · ftactic =>
        obtain ⟨hlo, hhi⟩ := step_rng_19_21 hw.op_n (by bv_omega)
          (by assumption) (by assumption) (by bv_omega)
        obtain ⟨ha_mp, hb_mp, hmp_a, hmp_b⟩ := step_mp_ab hBox hw
          (by have := hw.op_n; unfold opShl opAshr at *; omega)
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_of_spec _ _ (hSh (cfg.stPtr, op32, w32, _, _, ()) mem _ X ?_)
          dsimp only [Arg.val]; rw [hmp_a, hmp_b]
          refine step_shift_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) hlo hhi
          intro _ _ hq; sym => fsteps_nogrp
    · ftactic =>
        exact step_pred_bool_wp hBConst hEq hUlt hBNot hGate hIte hBox hw hmR (by bv_omega)

public theorem rw_step_node_wp (Γ : Env)
    (hRd : Γ.Has "rw_rd32" rwRd32Spec) (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hNot : Γ.Has "rw_opt_not" rwOptNotSpec) (hAnd : Γ.Has "rw_opt_and" rwOptAndSpec)
    (hOr : Γ.Has "rw_opt_or" rwOptOrSpec) (hXor : Γ.Has "rw_opt_xor" rwOptXorSpec)
    (hAdd : Γ.Has "rw_opt_add" rwOptAddSpec) (hMul : Γ.Has "rw_opt_mul" rwOptMulSpec)
    (hDiv : Γ.Has "rw_opt_divmod" rwOptDivmodSpec)
    (hSh : Γ.Has "rw_opt_shift_un" rwOptShiftUnSpec)
    (hSl : Γ.Has "rw_opt_slice" rwOptSliceSpec) (hEq : Γ.Has "rw_opt_eq" rwOptEqSpec)
    (hUlt : Γ.Has "rw_opt_ult_lsb" rwOptUltLsbSpec) (hBNot : Γ.Has "rw_opt_bnot" rwOptBnotSpec)
    (hGate : Γ.Has "rw_opt_gate" rwOptGateSpec) (hIte : Γ.Has "rw_opt_ite" rwOptIteSpec) :
    ∀ xs m Q X, rwStepNodeSpec xs m Q X → Func.wp Γ rw_step_node_body xs m Q X := by
  rintro ⟨stPtr, i, ⟨⟩⟩ mem Q X
    ⟨cfg, inCw, inNodes, inProg, s, mp, R, rfl, hCfg, hInv, hParsed, hMap, hi, hm, hQ⟩
  unfold Func.wp rw_step_node_body
  have hInFit : cfg.inBs.length < 2 ^ 60 := Nat.lt_trans hCfg.inLenLt (by decide)
  have hMpFit : mp.length < 2 ^ 32 := by rw [hMap.mpLen]; simpa [u32Bound] using u32At_lt cfg.inBs 3
  obtain ⟨ndIn, hndIn, hdecIn, _, _⟩ := hParsed.nodes_step i.toNat hi
  have hBox : StepNodeCtx cfg inCw inNodes inProg s mp i ndIn R Q :=
    ⟨hCfg, hInv, hParsed, hMap, hi, hndIn, hdecIn, hQ⟩
  obtain ⟨hBaseBnd, hcwOff64, hbase64, hbaseD⟩ := step_hdr_offsets hParsed hi
  clear hCfg hInv hParsed hMap hQ hndIn hdecIn
  have hRdIn : ∀ idx64 : BitVec 64, 4 * idx64.toNat + 4 ≤ cfg.inBs.length →
      ∀ (K : BitVec 32 × PUnit → Mem 64 → Prop),
      K (BitVec.ofNat 32 (u32At cfg.inBs idx64.toNat), ()) mem →
      Γ "rw_rd32" [i64, i64] [i32] (cfg.inPtr, idx64, ()) mem K X :=
    fun idx64 hlt K hK => hRd (cfg.inPtr, idx64, ()) mem K X
      ⟨cfg.inBs, RwMem cfg s ⋆ array (t := i32) cfg.mpPtr mp ⋆ R,
        by framecalc using hm, hlt, hInFit, hK⟩
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp; ftactic =>
    refine wp_call_of_spec _ _ (hRdIn _ (by dsimp only [Arg.val]; erw [hbase64]; omega) _ ?_)
    dsimp only [Arg.val]; erw [hbase64]; sym => fsteps_nogrp; ftactic =>
    refine wp_call_of_spec _ _
      (hRdIn _ (by dsimp only [Arg.val]; erw [hbaseD 1 (by omega)]; omega) _ ?_)
    dsimp only [Arg.val]; erw [hbaseD 1 (by omega)]; sym => fsteps_nogrp; ftactic =>
    refine wp_call_of_spec _ _
      (hRdIn _ (by dsimp only [Arg.val]; erw [hbaseD 2 (by omega)]; omega) _ ?_)
    dsimp only [Arg.val]; erw [hbaseD 2 (by omega)]; sym => fsteps_nogrp; ftactic =>
    refine wp_call_of_spec _ _
      (hRdIn _ (by dsimp only [Arg.val]; erw [hbaseD 3 (by omega)]; omega) _ ?_)
    dsimp only [Arg.val]; erw [hbaseD 3 (by omega)]; sym => fsteps_nogrp; ftactic =>
    refine wp_call_of_spec _ _
      (hRdIn _ (by dsimp only [Arg.val]; erw [hbaseD 4 (by omega)]; omega) _ ?_)
    dsimp only [Arg.val]; erw [hbaseD 4 (by omega)]
    have hmR : (RwMem cfg s ⋆ bytes cfg.inPtr cfg.inBs ⋆
        array (t := i32) cfg.mpPtr mp ⋆ R) mem := hm
    generalize hop32_eq : BitVec.ofNat 32 (stepOp cfg.inBs i) = op32
    generalize hw32_eq : BitVec.ofNat 32 (stepW cfg.inBs i) = w32
    generalize ha32_eq : BitVec.ofNat 32 (stepA cfg.inBs i) = a32
    generalize hb32_eq : BitVec.ofNat 32 (stepB cfg.inBs i) = b32
    generalize hc32_eq : BitVec.ofNat 32 (stepC cfg.inBs i) = c32
    have hw : StepWords cfg.inBs i op32 w32 a32 b32 c32 :=
      ⟨by rw [← hop32_eq]; exact bv32_u32At_nat _ _, by rw [← hw32_eq]; exact bv32_u32At_nat _ _,
       by rw [← ha32_eq]; exact bv32_u32At_nat _ _, by rw [← hb32_eq]; exact bv32_u32At_nat _ _,
       by rw [← hc32_eq]; exact bv32_u32At_nat _ _⟩
    clear hop32_eq hw32_eq ha32_eq hb32_eq hc32_eq
    obtain ⟨hma1, hma2⟩ := step_mp_idx a32; obtain ⟨hmb1, hmb2⟩ := step_mp_idx b32
    sym =>
      fstep; fstep; fstep; fstep; fstep
      · ftactic =>
          refine wp_call_of_spec _ _
            (hRaw (cfg.stPtr, 0#32, w32, a32, 0#32, 0#32, ()) mem _ X ?_)
          refine step_var_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) (by assumption)
          intro _ _ hq; sym => fsteps_nogrp
      fstep; fstep
      · ftactic => exact step_const_wp hRd hRaw hConst hBox hw hmR ‹op32 = 1#32›
      · ftactic =>
          clear hm
          have hBinWp : ∀ (fn : Sym) (bop : BVBinOp)
              (evalOp : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w),
              Env.Has Γ fn (rwBvBinOptSpec evalOp) →
              (∀ {w : Nat} (x y : BitVec w), evalOp x y = bop.eval x y) →
              (3 ≤ op32.toNat ∧ op32.toNat ≤ 7) →
              decodeNode cfg.vars inCw inNodes op32.toNat (stepW cfg.inBs i)
                (stepA cfg.inBs i) (stepB cfg.inBs i) (stepC cfg.inBs i) =
                mkBvBin inNodes (stepW cfg.inBs i) (stepA cfg.inBs i) (stepB cfg.inBs i) bop →
              @wp Γ [i32] Q X
                (ldMpExpr cfg.mpPtr a32 fun ma => ldMpExpr cfg.mpPtr b32 fun mb =>
                  callRet [i64, i32, i32, i32] fn (.var cfg.stPtr, .var w32, .var ma, .var mb, ()))
                mem :=
            fun fn bop evalOp hHas hev hrng hmk => by
              obtain ⟨ha_mp, hb_mp, hmp_a, hmp_b⟩ := step_mp_ab hBox hw (.inl ⟨hrng.1, by omega⟩)
              have hrng' : opAnd ≤ stepOp cfg.inBs i ∧ stepOp cfg.inBs i ≤ opUmod := by
                rw [← hw.op_n]; unfold opAnd opUmod; omega
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_of_spec _ _ (hHas (cfg.stPtr, w32, _, _, ()) mem _ X ?_)
                dsimp only [Arg.val]; rw [hmp_a, hmp_b]
                refine step_bvbin_spec bop evalOp hev (hBox.mapPost ?_) hw (stepFrame_mem hmR)
                  hrng' (by rwa [← hw.op_n])
                intro _ _ hq; sym => fsteps_nogrp
          sym =>
            fstep; fstep
            · ftactic =>
                obtain ⟨hb_mp, hmp_b⟩ := step_mp_b hBox hw (by rw [‹op32 = 2#32›]; decide)
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_of_spec _ _ (hSl (cfg.stPtr, 2#32, w32, a32, _, ()) mem _ X ?_)
                  dsimp only [Arg.val]; rw [hmp_b]
                  refine step_extract_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) ‹op32 = 2#32›
                  intro _ _ hq; sym => fsteps_nogrp
            fstep; fstep
            · ftactic =>
                exact hBinWp "rw_opt_and" .and (· &&& ·) hAnd (fun _ _ => rfl)
                  (by rw [‹op32 = 3#32›]; decide) (by rw [‹op32 = 3#32›]; rfl)
            fstep; fstep
            · ftactic =>
                exact hBinWp "rw_opt_or" .or (· ||| ·) hOr (fun _ _ => rfl)
                  (by rw [‹op32 = 4#32›]; decide) (by rw [‹op32 = 4#32›]; rfl)
            fstep; fstep
            · ftactic =>
                exact hBinWp "rw_opt_xor" .xor (· ^^^ ·) hXor (fun _ _ => rfl)
                  (by rw [‹op32 = 5#32›]; decide) (by rw [‹op32 = 5#32›]; rfl)
            fstep; fstep
            · ftactic =>
                exact hBinWp "rw_opt_add" .add (· + ·) hAdd (fun _ _ => rfl)
                  (by rw [‹op32 = 6#32›]; decide) (by rw [‹op32 = 6#32›]; rfl)
            fstep; fstep
            · ftactic =>
                exact hBinWp "rw_opt_mul" .mul (· * ·) hMul (fun _ _ => rfl)
                  (by rw [‹op32 = 7#32›]; decide) (by rw [‹op32 = 7#32›]; rfl)
            · ftactic =>
                refine wp_join_state (ts := []) (fun _ : Unit => ())
                  (fun _ mD => mD = mem ∧
                    (stepOp cfg.inBs i = opUdiv ∨ stepOp cfg.inBs i = opUmod)) ?_ ?_
                · intro _JD _ mD ⟨rfl, hdm⟩
                  obtain ⟨ha_mp, hb_mp, hmp_a, hmp_b⟩ := step_mp_ab hBox hw
                    (.inl (by rw [hw.op_n]; rcases hdm with h | h <;> rw [h] <;> decide))
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_of_spec _ _ (hDiv (cfg.stPtr, op32, w32, _, _, ()) mD _ X ?_)
                    dsimp only [Arg.val]; rw [hmp_a, hmp_b]
                    refine step_divmod_spec (hBox.mapPost ?_) hw (stepFrame_mem hmR) hdm
                    intro _ _ hq; sym => fsteps_nogrp
                · intro JD hJD
                  have hge8 : 8 ≤ op32.toNat := by
                    have : op32 ≠ 0#32 ∧ op32 ≠ 1#32 ∧ op32 ≠ 2#32 ∧ op32 ≠ 3#32 ∧
                      op32 ≠ 4#32 ∧ op32 ≠ 5#32 ∧ op32 ≠ 6#32 ∧ op32 ≠ 7#32 :=
                      ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
                    bv_omega
                  exact step_ge8_wp hBConst hNot hSh hSl hEq hUlt hBNot hGate hIte
                    hBox hw hmR hge8 JD hJD

end LeanQbe.T.Examples.Bitblast.Rewrite
