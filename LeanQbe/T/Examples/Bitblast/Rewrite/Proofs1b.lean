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
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap Std.Tactic.BVDecide LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Rewrite.Program

public section

/-! ## 1. Output DAG Builder Contracts -/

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

/-! ## 2. General `OutDagInv` Accessors & Inversion Lemmas -/

theorem outDag_const_val {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i w : Nat} {e : BVExpr w} (hi : i < s.nn) (hw : w ≤ 64)
    (hget : s.ndMap.get? i = some (.bv w e))
    (hfull : ((s.ok0.getD i 0#64 ||| s.ok1.getD i 0#64) &&& mask64 w) = mask64 w) :
    ∀ env, e.eval env = BitVec.ofNat w (s.ok1.getD i 0#64 &&& mask64 w).toNat := by
  have ⟨_, _, hkb⟩ := outDag_bv_info hInv hi hget
  intro env
  rw [ofNat_and_mask64 hw]
  exact kb_is_const hw (hkb env) hfull

theorem outDag_inv_node_of {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i : Nat} {nd : ProgNode} (hi : i < s.nn) (hget : s.ndMap.get? i = some nd) :
    let op := ndW s.outNd (5 * i)
    let w := match nd with | .bv w _ => w | .bool _ => 1
    let a := ndW s.outNd (5 * i + 2)
    let b := ndW s.outNd (5 * i + 3)
    let c := ndW s.outNd (5 * i + 4)
    NodeArgsOk cfg.inBs s.nc i s.outNd op w a b c ∧
    decodeNode cfg.vars s.cwMap s.ndMap op w a b c = some nd := by
  obtain ⟨nd', hnd, hdec, _, _⟩ := hInv.nodeDec i hi
  rw [hget] at hnd; cases hnd
  cases nd with
  | bv w e =>
    obtain ⟨_, rfl, _⟩ := outDag_bv_info hInv hi hget
    exact ⟨hInv.nodeWf i hi, hdec⟩
  | bool e =>
    dsimp only; rw [← (outDag_bool_info hInv hi hget).2]
    exact ⟨hInv.nodeWf i hi, hdec⟩

theorem outDag_inv_un {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i w op : Nat} {e : BVExpr w} (hi : i < s.nn)
    (hget : s.ndMap.get? i = some (.bv w e)) (hop : ndW s.outNd (5 * i) = op)
    (hlo : opNot ≤ op) (hhi : op ≤ opCpop) :
    let a := ndW s.outNd (5 * i + 2)
    a < i ∧ ∃ ea : BVExpr w, s.ndMap.get? a = some (.bv w ea) ∧
      e = .un (opToBvUn op (ndW s.outNd (5 * i + 3))) ea := by
  obtain ⟨hwf, hdec⟩ := outDag_inv_node_of hInv hi hget
  dsimp only at hwf hdec; rw [hop] at hwf hdec
  rw [decodeNode_bvUn _ _ _ hlo hhi, mkBvUn_eq_some] at hdec
  obtain ⟨ea, hga, hnd⟩ := hdec; cases hnd
  exact ⟨(hwf.2.2.2.2.2.1 ⟨hlo, hhi⟩).1, ea, hga, rfl⟩

theorem outDag_inv_not {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i w : Nat} {e : BVExpr w} (hi : i < s.nn)
    (hget : s.ndMap.get? i = some (.bv w e)) (hop : ndW s.outNd (5 * i) = opNot) :
    let a := ndW s.outNd (5 * i + 2)
    a < i ∧ ∃ ea : BVExpr w, s.ndMap.get? a = some (.bv w ea) ∧
      ∀ env, e.eval env = ~~~(ea.eval env) := by
  obtain ⟨ha, ea, hga, rfl⟩ := outDag_inv_un hInv hi hget hop (by decide) (by decide)
  exact ⟨ha, ea, hga, fun _ => rfl⟩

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
  obtain ⟨hwf, hdec⟩ := outDag_inv_node_of hInv hi hget
  dsimp only at hwf hdec; rw [hop] at hwf hdec
  have ⟨ha, hb, _⟩ := hwf.2.2.2.2.1 ⟨hlo, hhi⟩
  rw [decodeNode_bvBin _ _ _ hlo hhi, mkBvBin_eq_some] at hdec
  obtain ⟨ea, eb, hga, hgb, hnd⟩ := hdec; cases hnd
  refine ⟨ha, hb, ea, eb, hga, hgb, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl _ <;> rfl

theorem outDag_inv_bconst {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i : Nat} {e : BVLogicalExpr} (hi : i < s.nn)
    (hget : s.ndMap.get? i = some (.bool e)) (hop : ndW s.outNd (5 * i) = opBConst) :
    ndW s.outNd (5 * i + 2) < 2 ∧
    ∀ env, e.eval env = (ndW s.outNd (5 * i + 2) == 1) := by
  obtain ⟨hwf, hdec⟩ := outDag_inv_node_of hInv hi hget
  dsimp only at hwf hdec; rw [hop] at hwf hdec
  have hlt2 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  rw [show opBConst = 25 from rfl, decodeNode_bconst, Nat.blt_eq.mpr hlt2] at hdec
  cases hdec; exact ⟨hlt2, fun _ => rfl⟩

theorem outDag_inv_bnot {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {i : Nat} {e : BVLogicalExpr} (hi : i < s.nn)
    (hget : s.ndMap.get? i = some (.bool e)) (hop : ndW s.outNd (5 * i) = opBNot) :
    let a := ndW s.outNd (5 * i + 2)
    a < i ∧ ∃ ea : BVLogicalExpr, s.ndMap.get? a = some (.bool ea) ∧
      ∀ env, e.eval env = !(ea.eval env) := by
  obtain ⟨hwf, hdec⟩ := outDag_inv_node_of hInv hi hget
  dsimp only at hwf hdec; rw [hop, show opBNot = 26 from rfl, decodeNode_bnot] at hdec
  dsimp only at hdec
  match hga : s.ndMap.get? (ndW s.outNd (5 * i + 2)) with
  | some (.bool ea) =>
    rw [hga] at hdec; cases hdec
    exact ⟨(hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hop).1, ea, hga, fun _ => rfl⟩
  | none | some (.bv _ _) => rw [hga] at hdec; cases hdec

theorem decode_bvUn_eq {cfg : RwCfg} {s : RwState} {op w a b : Nat}
    {ea eT : BVExpr w} (hga : s.ndMap.get? a = some (.bv w ea))
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap op w a b 0 = some (.bv w eT)) :
    (op = opRotL → eT = .un (.rotateLeft b) ea) ∧
    (op = opRotR → eT = .un (.rotateRight b) ea) ∧
    (op = opAshrC → eT = .un (.arithShiftRightConst b) ea) ∧
    (op = opReverse → eT = .un .reverse ea) ∧
    (op = opClz → eT = .un .clz ea) ∧
    (op = opCpop → eT = .un .cpop ea) := by
  have h (hlo : opNot ≤ op) (hhi : op ≤ opCpop) : eT = .un (opToBvUn op b) ea := by
    rw [decodeNode_bvUn _ _ _ hlo hhi, mkBvUn_eq_some] at hdec
    obtain ⟨ea', hga', hnd⟩ := hdec; rw [hga] at hga'; cases hga'; cases hnd; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact h (by decide) (by decide))

theorem decode_shift_eq {cfg : RwCfg} {s : RwState} {op w a b : Nat}
    {ea eT : BVExpr w} (hInv : OutDagInv cfg s)
    (hga : s.ndMap.get? a = some (.bv w ea))
    (hlo : opShl ≤ op) (hhi : op ≤ opAshr)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd op w a b 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap op w a b 0 = some (.bv w eT)) :
    b < s.nn ∧
    ∃ (bw : Nat) (eb : BVExpr bw),
      s.ndMap.get? b = some (.bv bw eb) ∧
      ndW s.outNd (5 * b + 1) = bw ∧
      (op = opShl → ∀ env, eT.eval env = ea.eval env <<< eb.eval env) ∧
      (op = opUshr → ∀ env, eT.eval env = ea.eval env >>> eb.eval env) ∧
      (op = opAshr → ∀ env, eT.eval env = (ea.eval env).sshiftRight' (eb.eval env)) := by
  have hsh := hwf.2.2.2.2.2.2.2.2.1 ⟨hlo, hhi⟩
  have hb : b < s.nn := hsh.2.1
  obtain ⟨ndb, hndb, _, hbv, _⟩ := hInv.nodeDec b hb
  obtain ⟨eb, rfl, _⟩ := hbv hsh.2.2.2.1
  rw [decodeNode_shift _ _ _ hlo hhi, hga, hndb] at hdec
  dsimp only at hdec; rw [dite_eq_left rfl] at hdec; cases hdec
  refine ⟨hb, _, eb, hndb, (outDag_bv_info hInv hb hndb).2.1, ?_, ?_, ?_⟩ <;> rintro rfl _ <;> rfl

theorem decode_extract_eq {cfg : RwCfg} {s : RwState} {bnd w a b c : Nat}
    {eT : BVExpr w} (hInv : OutDagInv cfg s) (hbnd : bnd ≤ s.nn)
    (hwf : NodeArgsOk cfg.inBs s.nc bnd s.outNd opExtract w a b c)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap opExtract w a b c = some (.bv w eT)) :
    b < bnd ∧
    ∃ (bw : Nat) (eb : BVExpr bw),
      s.ndMap.get? b = some (.bv bw eb) ∧
      ndW s.outNd (5 * b + 1) = bw ∧
      ∀ env, BitVec.extractLsb' a w (eb.eval env) = eT.eval env := by
  have ⟨hb, htb⟩ := hwf.2.2.2.1 rfl
  have hb_nn := Nat.lt_of_lt_of_le hb hbnd
  obtain ⟨ndb, hndb, _, hbv, _⟩ := hInv.nodeDec b hb_nn
  obtain ⟨eb, rfl, _⟩ := hbv htb
  rw [show opExtract = 2 from rfl, decodeNode_extract, hndb] at hdec; cases hdec
  exact ⟨hb, _, eb, hndb, (outDag_bv_info hInv hb_nn hndb).2.1, fun _ => rfl⟩

theorem decode_append_eq {cfg : RwCfg} {s : RwState} {bnd w a b c : Nat}
    {eT : BVExpr w} (hInv : OutDagInv cfg s) (hbnd : bnd ≤ s.nn)
    (hwf : NodeArgsOk cfg.inBs s.nc bnd s.outNd opAppend w a b c)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap opAppend w a b c = some (.bv w eT)) :
    a < bnd ∧ b < bnd ∧
    ∃ (aw bw : Nat) (hsum : w = aw + bw) (ea : BVExpr aw) (eb : BVExpr bw),
      s.ndMap.get? a = some (.bv aw ea) ∧ s.ndMap.get? b = some (.bv bw eb) ∧
      ndW s.outNd (5 * a + 1) = aw ∧ ndW s.outNd (5 * b + 1) = bw ∧
      ∀ env, hsum ▸ (ea.eval env ++ eb.eval env) = eT.eval env := by
  have ⟨ha, hb, hta, htb, _⟩ := hwf.2.2.2.2.2.2.1 rfl
  have ha_nn := Nat.lt_of_lt_of_le ha hbnd
  have hb_nn := Nat.lt_of_lt_of_le hb hbnd
  obtain ⟨nda, hnda, _, hbva, _⟩ := hInv.nodeDec a ha_nn
  obtain ⟨ndb, hndb, _, hbvb, _⟩ := hInv.nodeDec b hb_nn
  obtain ⟨ea, rfl, _⟩ := hbva hta
  obtain ⟨eb, rfl, _⟩ := hbvb htb
  rw [show opAppend = 17 from rfl, decodeNode_append, hnda, hndb] at hdec; dsimp only at hdec
  split at hdec
  · rename_i hsum; cases hdec
    exact ⟨ha, hb, _, _, hsum, ea, eb, hnda, hndb,
      (outDag_bv_info hInv ha_nn hnda).2.1, (outDag_bv_info hInv hb_nn hndb).2.1, fun _ => rfl⟩
  · cases hdec

theorem decode_replicate_eq {cfg : RwCfg} {s : RwState} {w a b : Nat}
    {eT : BVExpr w} (hInv : OutDagInv cfg s)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opReplicate w a b 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap opReplicate w a b 0 = some (.bv w eT)) :
    a < s.nn ∧
    ∃ (aw : Nat) (hmul : w = aw * b) (ea : BVExpr aw),
      s.ndMap.get? a = some (.bv aw ea) ∧
      ∀ env, (BVExpr.replicate b ea hmul).eval env = eT.eval env := by
  have ⟨ha, hta, _⟩ := hwf.2.2.2.2.2.2.2.1 rfl
  obtain ⟨nda, hnda, _, hbva, _⟩ := hInv.nodeDec a ha
  obtain ⟨ea, rfl, _⟩ := hbva hta
  rw [show opReplicate = 18 from rfl, decodeNode_replicate, hnda] at hdec; dsimp only at hdec
  split at hdec
  · rename_i hmul; cases hdec; exact ⟨ha, _, hmul, ea, hnda, fun _ => rfl⟩
  · cases hdec

/-! ## 5. Monotonicity Helpers for `NodeArgsOk`, `readConstNatAux`, & `decodeNode` -/

theorem nodeArgsOk_mono {inBs : List UInt8} {nc nc' bnd bnd' : Nat}
    {nd nd' : List (BitVec 32)} {op w a b c : Nat}
    (hnc : nc ≤ nc') (hbnd : bnd ≤ bnd')
    (hnd : ∀ i < bnd, ∀ d < 5, nd'.getD (5 * i + d) 0#32 = nd.getD (5 * i + d) 0#32)
    (h : NodeArgsOk inBs nc bnd nd op w a b c) :
    NodeArgsOk inBs nc' bnd' nd' op w a b c := by
  have hW : ∀ i < bnd, ∀ d < 5, ndW nd' (5 * i + d) = ndW nd (5 * i + d) := by
    intro i hi d hd; unfold ndW; rw [hnd i hi d hd]
  have hW0 : ∀ i < bnd, ndW nd' (5 * i) = ndW nd (5 * i) := fun i hi => by
    simpa using hW i hi 0 (by decide)
  have hW1 : ∀ i < bnd, ndW nd' (5 * i + 1) = ndW nd (5 * i + 1) := fun i hi =>
    hW i hi 1 (by decide)
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  refine ⟨h0, h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h9, ?_, ?_, h12, ?_, ?_, ?_⟩
  · intro ho hp; obtain ⟨ha, hle⟩ := h2 ho hp
    exact ⟨Nat.le_trans ha hnc, Nat.le_trans hle (Nat.sub_le_sub_right hnc a)⟩
  · intro ho; obtain ⟨hb, ht⟩ := h3 ho
    exact ⟨Nat.lt_of_lt_of_le hb hbnd, by rw [hW0 b hb]; exact ht⟩
  · intro ho; obtain ⟨ha, hb, hta, htb, hwa, hwb⟩ := h4 ho
    exact ⟨Nat.lt_of_lt_of_le ha hbnd, Nat.lt_of_lt_of_le hb hbnd,
      by rw [hW0 a ha]; exact hta, by rw [hW0 b hb]; exact htb,
      by rw [hW1 a ha]; exact hwa, by rw [hW1 b hb]; exact hwb⟩
  · intro ho; obtain ⟨ha, hta, hwa⟩ := h5 ho
    exact ⟨Nat.lt_of_lt_of_le ha hbnd, by rw [hW0 a ha]; exact hta, by rw [hW1 a ha]; exact hwa⟩
  · intro ho; obtain ⟨ha, hb, hta, htb, hsum⟩ := h6 ho
    exact ⟨Nat.lt_of_lt_of_le ha hbnd, Nat.lt_of_lt_of_le hb hbnd,
      by rw [hW0 a ha]; exact hta, by rw [hW0 b hb]; exact htb,
      by rw [hW1 a ha, hW1 b hb]; exact hsum⟩
  · intro ho; obtain ⟨ha, hta, hmul⟩ := h7 ho
    exact ⟨Nat.lt_of_lt_of_le ha hbnd, by rw [hW0 a ha]; exact hta, by rw [hW1 a ha]; exact hmul⟩
  · intro ho; obtain ⟨ha, hb, hta, htb, hwa⟩ := h8 ho
    exact ⟨Nat.lt_of_lt_of_le ha hbnd, Nat.lt_of_lt_of_le hb hbnd,
      by rw [hW0 a ha]; exact hta, by rw [hW0 b hb]; exact htb,
      by rw [hW1 a ha]; exact hwa⟩
  · intro ho; obtain ⟨ha, hb, hta, htb, hwab⟩ := h10 ho
    exact ⟨Nat.lt_of_lt_of_le ha hbnd, Nat.lt_of_lt_of_le hb hbnd,
      by rw [hW0 a ha]; exact hta, by rw [hW0 b hb]; exact htb,
      by rw [hW1 a ha, hW1 b hb]; exact hwab⟩
  · intro ho; obtain ⟨ha, hta⟩ := h11 ho
    exact ⟨Nat.lt_of_lt_of_le ha hbnd, by rw [hW0 a ha]; exact hta⟩
  · intro ho; obtain ⟨ha, hta⟩ := h13 ho
    exact ⟨Nat.lt_of_lt_of_le ha hbnd, by rw [hW0 a ha]; exact hta⟩
  · intro ho; obtain ⟨ha, hb, hta, htb⟩ := h14 ho
    exact ⟨Nat.lt_of_lt_of_le ha hbnd, Nat.lt_of_lt_of_le hb hbnd,
      by rw [hW0 a ha]; exact hta, by rw [hW0 b hb]; exact htb⟩
  · intro ho; obtain ⟨ha, hb, hc, hta, htb, htc⟩ := h15 ho
    exact ⟨Nat.lt_of_lt_of_le ha hbnd, Nat.lt_of_lt_of_le hb hbnd, Nat.lt_of_lt_of_le hc hbnd,
      by rw [hW0 a ha]; exact hta, by rw [hW0 b hb]; exact htb, by rw [hW0 c hc]; exact htc⟩

private theorem nat_eq_of_ge_lt_succ {a b : Nat} (h1 : b ≤ a) (h2 : a < b + 1) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h2) h1

private theorem op_lt22_cases {op : Nat} (hlt : op < opEq) :
    op = 0 ∨ op = 1 ∨ op = 2 ∨ (opAnd ≤ op ∧ op ≤ opUmod) ∨ (opNot ≤ op ∧ op ≤ opCpop) ∨
    op = 17 ∨ op = 18 ∨ (opShl ≤ op ∧ op ≤ opAshr) := by
  rcases Nat.lt_or_ge op 3 with h3 | h3
  · rcases Nat.lt_or_ge op 1 with h1 | h1
    · exact .inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h1))
    · rcases Nat.lt_or_ge op 2 with h2 | h2
      · exact .inr (.inl (nat_eq_of_ge_lt_succ h1 h2))
      · exact .inr (.inr (.inl (nat_eq_of_ge_lt_succ h2 h3)))
  · rcases Nat.lt_or_ge op 10 with h10 | h10
    · exact .inr (.inr (.inr (.inl ⟨h3, Nat.le_of_lt_succ h10⟩)))
    · rcases Nat.lt_or_ge op 17 with h17 | h17
      · exact .inr (.inr (.inr (.inr (.inl ⟨h10, Nat.le_of_lt_succ h17⟩))))
      · rcases Nat.lt_or_ge op 18 with h18 | h18
        · exact .inr (.inr (.inr (.inr (.inr (.inl (nat_eq_of_ge_lt_succ h17 h18))))))
        · rcases Nat.lt_or_ge op 19 with h19 | h19
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (nat_eq_of_ge_lt_succ h18 h19)))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h19, Nat.le_of_lt_succ hlt⟩))))))

private theorem op_ge22_cases {op : Nat} (hge : opEq ≤ op) (hlt : op < 32) :
    (opEq ≤ op ∧ op ≤ opUlt) ∨ op = 24 ∨ op = 25 ∨ op = 26 ∨
    (opGateAnd ≤ op ∧ op ≤ opGateOr) ∨ op = 31 := by
  rcases Nat.lt_or_ge op 24 with h24 | h24
  · exact .inl ⟨hge, Nat.le_of_lt_succ h24⟩
  · rcases Nat.lt_or_ge op 25 with h25 | h25
    · exact .inr (.inl (nat_eq_of_ge_lt_succ h24 h25))
    · rcases Nat.lt_or_ge op 26 with h26 | h26
      · exact .inr (.inr (.inl (nat_eq_of_ge_lt_succ h25 h26)))
      · rcases Nat.lt_or_ge op 27 with h27 | h27
        · exact .inr (.inr (.inr (.inl (nat_eq_of_ge_lt_succ h26 h27))))
        · rcases Nat.lt_or_ge op 31 with h31 | h31
          · exact .inr (.inr (.inr (.inr (.inl ⟨h27, Nat.le_of_lt_succ h31⟩))))
          · exact .inr (.inr (.inr (.inr (.inr (nat_eq_of_ge_lt_succ h31 hlt)))))

theorem decodeNode_congr {vars : BinTree VarEntry} {c1 c2 : BinTree Nat}
    {n1 n2 : BinTree ProgNode} {inBs : List UInt8} {nc bnd : Nat} {nd : List (BitVec 32)}
    {op w a b c : Nat}
    (hwf : NodeArgsOk inBs nc bnd nd op w a b c)
    (hcw : ∀ j < nc, c2.get? j = c1.get? j)
    (hnd : ∀ i < bnd, n2.get? i = n1.get? i) :
    decodeNode vars c2 n2 op w a b c = decodeNode vars c1 n1 op w a b c := by
  rcases Nat.lt_or_ge op opEq with hbv | hbl
  · rcases op_lt22_cases hbv with rfl | rfl | rfl | h | h | rfl | rfl | h
    · rfl
    · rw [decodeNode_const, decodeNode_const]
      by_cases hnw : (w + 31) / 32 > 0
      · have ⟨ha, hle⟩ := hwf.2.2.1 rfl hnw
        have hsum : a + (w + 31) / 32 ≤ nc := by
          rw [← Nat.add_sub_cancel' ha]; exact Nat.add_le_add_left hle a
        rw [readConstNatAux_congr ((w + 31) / 32) 0
          (fun k hk => hcw (a + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) hsum))]
      · have hz : (w + 31) / 32 = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hnw)
        simp [hz, readConstNatAux]
    · rw [decodeNode_extract, decodeNode_extract, hnd b (hwf.2.2.2.1 rfl).1]
    · rw [decodeNode_bvBin _ _ _ h.1 h.2, decodeNode_bvBin _ _ _ h.1 h.2]
      have ⟨ha, hb, _⟩ := hwf.2.2.2.2.1 h; unfold mkBvBin; rw [hnd a ha, hnd b hb]
    · rw [decodeNode_bvUn _ _ _ h.1 h.2, decodeNode_bvUn _ _ _ h.1 h.2]
      unfold mkBvUn; rw [hnd a (hwf.2.2.2.2.2.1 h).1]
    · rw [decodeNode_append, decodeNode_append]
      have ⟨ha, hb, _⟩ := hwf.2.2.2.2.2.2.1 rfl; rw [hnd a ha, hnd b hb]
    · rw [decodeNode_replicate, decodeNode_replicate, hnd a (hwf.2.2.2.2.2.2.2.1 rfl).1]
    · rw [decodeNode_shift _ _ _ h.1 h.2, decodeNode_shift _ _ _ h.1 h.2]
      have ⟨ha, hb, _⟩ := hwf.2.2.2.2.2.2.2.2.1 h; rw [hnd a ha, hnd b hb]
  · rcases op_ge22_cases hbl hwf.1 with h | rfl | rfl | rfl | h | rfl
    · rw [decodeNode_predBin _ _ _ h.1 h.2, decodeNode_predBin _ _ _ h.1 h.2]
      have ⟨ha, hb, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.1 h; unfold mkPredBin; rw [hnd a ha, hnd b hb]
    · rw [decodeNode_getLsbD, decodeNode_getLsbD, hnd a (hwf.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1]
    · rfl
    · rw [decodeNode_bnot, decodeNode_bnot, hnd a (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1]
    · rw [decodeNode_gate _ _ _ h.1 h.2, decodeNode_gate _ _ _ h.1 h.2]
      have ⟨ha, hb, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
      unfold mkGateNode; rw [hnd a ha, hnd b hb]
    · rw [decodeNode_ite, decodeNode_ite]
      have ⟨ha, hb, hc, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl
      rw [hnd a ha, hnd b hb, hnd c hc]

private theorem decodeNode_sort {vars : BinTree VarEntry} {cw : BinTree Nat}
    {nm : BinTree ProgNode} {op w a b c : Nat} {nd : ProgNode}
    (hlt32 : op < 32) (hdec : decodeNode vars cw nm op w a b c = some nd) :
    (op < opEq → ∃ e, nd = .bv w e) ∧ (opEq ≤ op → ∃ e, nd = .bool e) := by
  by_cases hbv : op < opEq
  · refine ⟨fun _ => ?_, fun hge => absurd hbv (Nat.not_lt_of_ge hge)⟩
    rcases op_lt22_cases hbv with rfl | rfl | rfl | h | h | rfl | rfl | h
    · rw [decodeNode_var] at hdec
      cases h1 : vars.get? a with
      | none => rw [h1] at hdec; cases hdec
      | some ve =>
        rw [h1] at hdec; dsimp only at hdec
        cases h2 : Nat.beq ve.width w <;> rw [h2] at hdec <;> cases hdec; exact ⟨_, rfl⟩
    · rw [decodeNode_const] at hdec
      cases h1 : readConstNatAux cw a ((w + 31) / 32) 0 <;> rw [h1] at hdec <;> cases hdec
      exact ⟨_, rfl⟩
    · rw [decodeNode_extract] at hdec
      match h1 : nm.get? b with
      | some (.bv _ _) => rw [h1] at hdec; cases hdec; exact ⟨_, rfl⟩
      | none | some (.bool _) => rw [h1] at hdec; cases hdec
    · rw [decodeNode_bvBin _ _ _ h.1 h.2, mkBvBin_eq_some] at hdec
      obtain ⟨_, _, _, _, rfl⟩ := hdec; exact ⟨_, rfl⟩
    · rw [decodeNode_bvUn _ _ _ h.1 h.2, mkBvUn_eq_some] at hdec
      obtain ⟨_, _, rfl⟩ := hdec; exact ⟨_, rfl⟩
    · rw [decodeNode_append] at hdec
      match h1 : nm.get? a, h2 : nm.get? b with
      | some (.bv _ _), some (.bv _ _) =>
        rw [h1, h2] at hdec; dsimp only at hdec; split at hdec <;> cases hdec; exact ⟨_, rfl⟩
      | none, _ | some (.bool _), _ => rw [h1] at hdec; cases hdec
      | some (.bv _ _), none | some (.bv _ _), some (.bool _) => rw [h1, h2] at hdec; cases hdec
    · rw [decodeNode_replicate] at hdec
      match h1 : nm.get? a with
      | some (.bv _ _) =>
        rw [h1] at hdec; dsimp only at hdec; split at hdec <;> cases hdec; exact ⟨_, rfl⟩
      | none | some (.bool _) => rw [h1] at hdec; cases hdec
    · rw [decodeNode_shift _ _ _ h.1 h.2] at hdec
      match h1 : nm.get? a, h2 : nm.get? b with
      | some (.bv _ _), some (.bv _ _) =>
        rw [h1, h2] at hdec; dsimp only at hdec; split at hdec <;> cases hdec; exact ⟨_, rfl⟩
      | none, _ | some (.bool _), _ => rw [h1] at hdec; cases hdec
      | some (.bv _ _), none | some (.bv _ _), some (.bool _) => rw [h1, h2] at hdec; cases hdec
  · refine ⟨fun hlt => absurd hlt hbv, fun _ => ?_⟩
    rcases op_ge22_cases (Nat.not_lt.mp hbv) hlt32 with h | rfl | rfl | rfl | h | rfl
    · rw [decodeNode_predBin _ _ _ h.1 h.2, mkPredBin_eq_some] at hdec
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hdec; exact ⟨_, rfl⟩
    · rw [decodeNode_getLsbD] at hdec
      cases h1 : Nat.beq w 1 with
      | false => rw [h1] at hdec; cases hdec
      | true =>
        rw [h1] at hdec; dsimp only at hdec
        match h2 : nm.get? a with
        | some (.bv _ _) => rw [h2] at hdec; cases hdec; exact ⟨_, rfl⟩
        | none | some (.bool _) => rw [h2] at hdec; cases hdec
    · rw [decodeNode_bconst] at hdec
      cases h1 : (Nat.beq w 1 && Nat.blt a 2) <;> rw [h1] at hdec <;> cases hdec; exact ⟨_, rfl⟩
    · rw [decodeNode_bnot] at hdec
      cases h1 : Nat.beq w 1 with
      | false => rw [h1] at hdec; cases hdec
      | true =>
        rw [h1] at hdec; dsimp only at hdec
        match h2 : nm.get? a with
        | some (.bool _) => rw [h2] at hdec; cases hdec; exact ⟨_, rfl⟩
        | none | some (.bv _ _) => rw [h2] at hdec; cases hdec
    · rw [decodeNode_gate _ _ _ h.1 h.2, mkGateNode_eq_some] at hdec
      obtain ⟨_, _, _, _, _, rfl⟩ := hdec; exact ⟨_, rfl⟩
    · rw [decodeNode_ite] at hdec
      cases h1 : Nat.beq w 1 with
      | false => rw [h1] at hdec; cases hdec
      | true =>
        rw [h1] at hdec; dsimp only at hdec
        match h2 : nm.get? a, h3 : nm.get? b, h4 : nm.get? c with
        | some (.bool _), some (.bool _), some (.bool _) =>
          rw [h2, h3, h4] at hdec; cases hdec; exact ⟨_, rfl⟩
        | none, _, _ | some (.bv _ _), _, _ => rw [h2] at hdec; cases hdec
        | some (.bool _), none, _ | some (.bool _), some (.bv _ _), _ =>
          rw [h2, h3] at hdec; cases hdec
        | some (.bool _), some (.bool _), none | some (.bool _), some (.bool _), some (.bv _ _) =>
          rw [h2, h3, h4] at hdec; cases hdec

private theorem kb_join_sound {w : Nat} {k0a k1a k0b k1b : BitVec 64} {v : BitVec w}
    (ha : KnownBitsSound w k0a k1a v) (hb : KnownBitsSound w k0b k1b v) :
    KnownBitsSound w ((k0a ||| k0b) &&& mask64 w) ((k1a ||| k1b) &&& mask64 w) v := by
  intro hw j hj
  have ⟨ha0, ha1⟩ := ha hw j hj
  have ⟨hb0, hb1⟩ := hb hw j hj
  have hj64 : j < 64 := Nat.lt_of_lt_of_le hj hw
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, mask64_getLsbD, hj, hj64, and_self,
    decide_true, Bool.and_true, Bool.or_eq_true]
  exact ⟨fun h => h.elim ha0 hb0, fun h => h.elim ha1 hb1⟩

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
      rw [Nat.pow_succ]; exact Nat.mul_le_mul_right 2 Nat.one_le_two_pow
    have h1 : (1#(k + 1)).toNat = 1 := by
      simp [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hge2)]
    rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_neg, h1]
    have hsub : 2 ^ (k + 1) - 1 - x.toNat + 1 = 2 ^ (k + 1) - x.toNat := by
      rw [Nat.sub_sub, Nat.add_comm 1 x.toNat, ← Nat.sub_sub,
        Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
    rw [hsub]

private theorem ndW_eq_of_getElem {xs : List (BitVec 32)} {i : Nat} {hi : i < xs.length}
    {v : BitVec 32} (hv : xs[i]'hi = v) : ndW xs i = v.toNat := by
  unfold ndW; rw [← list_getElem_eq_getD xs hi 0#32]; exact congrArg BitVec.toNat hv

private theorem bv32_sub1_hit_arith {ent : BitVec 32} {nn : Nat} (hnn : nn < 2 ^ 32)
    (hlt : (2 ^ 32 - BitVec.toNat (1 : BitVec 32) + ent.toNat) % 2 ^ 32 % 2 ^ 64 < nn % 2 ^ 64) :
    ent.toNat - 1 < nn ∧
    (BitVec.setWidth 64 (ent - 1#32)).toNat = ent.toNat - 1 ∧
    (BitVec.setWidth 32 (ent - 1#32)).toNat = ent.toNat - 1 ∧
    BitVec.setWidth 32 (BitVec.setWidth 64 (ent - 1#32)) = BitVec.setWidth 32 (ent - 1#32) := by
  change (2 ^ 32 - 1 + ent.toNat) % 2 ^ 32 % 2 ^ 64 < nn % 2 ^ 64 at hlt
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans hnn (by decide))] at hlt
  have hlt_sub : ent.toNat - 1 < nn ∧ (2 ^ 32 - 1 + ent.toNat) % 2 ^ 32 = ent.toNat - 1 := by
    cases hk : ent.toNat with
    | zero =>
      rw [hk] at hlt
      exact absurd hlt (Nat.not_lt_of_ge (Nat.le_of_lt_succ hnn))
    | succ k =>
      have hk_lt : k < 2 ^ 32 :=
        Nat.lt_trans (Nat.lt_succ_self k) (show k + 1 < 2 ^ 32 by rw [← hk]; exact ent.isLt)
      have heq : (2 ^ 32 - 1 + (k + 1)) % 2 ^ 32 = k := by
        rw [Nat.add_comm k 1, ← Nat.add_assoc, show 2 ^ 32 - 1 + 1 = 2 ^ 32 from rfl,
          Nat.add_comm (2 ^ 32), Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt]
      rw [hk, heq] at hlt; exact ⟨hlt, heq⟩
  have hsub : (ent - 1#32).toNat = ent.toNat - 1 := by
    rw [BitVec.toNat_sub, show (1#32 : BitVec 32).toNat = 1 from rfl]; exact hlt_sub.2
  have hsub32 : ent.toNat - 1 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ent.isLt
  have hsub64 : ent.toNat - 1 < 2 ^ 64 := Nat.lt_trans hsub32 (by decide)
  have h64 : (BitVec.setWidth 64 (ent - 1#32)).toNat = ent.toNat - 1 := by
    rw [BitVec.toNat_setWidth, hsub, Nat.mod_eq_of_lt hsub64]
  have h32 : (BitVec.setWidth 32 (ent - 1#32)).toNat = ent.toNat - 1 := by
    rw [BitVec.toNat_setWidth, hsub, Nat.mod_eq_of_lt hsub32]
  have heq : BitVec.setWidth 32 (BitVec.setWidth 64 (ent - 1#32)) =
      BitVec.setWidth 32 (ent - 1#32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, h64, h32, Nat.mod_eq_of_lt hsub32]
  exact ⟨hlt_sub.1, h64, h32, heq⟩

/-! ## 6. WP Proofs for the `6` Output DAG Builders -/

public theorem rw_is_const_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwIsConstSpec xs m Q X → Func.wp Γ rw_is_const_body xs m Q X := by
  rintro ⟨stPtr, idx, w, ⟨⟩⟩ mem Q X ⟨cfg, s, R, rfl, hCfg, hInv, hm, hidx, hQ⟩
  dsimp only [Func.wp, rw_is_const_body]
  have hnnLe := hInv.nnLe
  have hok0Len : idx.toNat < s.ok0.length := by
    rw [hInv.ok0Len]; exact Nat.lt_of_lt_of_le hidx hnnLe
  have hok1Len : idx.toNat < s.ok1.length := by
    rw [hInv.ok1Len]; exact Nat.lt_of_lt_of_le hidx hnnLe
  sym =>
    fsteps_nogrp
    · ftactic => intro h; cases h
    · ftactic =>
        have hw64 : w.toNat ≤ 64 := by wnf_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp (config := { zeta := false }) only [rwMask64Spec]
        unfold RwMem rwStWords at hm
        sym =>
          fsteps_nogrp
          ftactic =>
            intro heq; refine ⟨hw64, ?_⟩
            simp only [beq_iff_eq] at heq
            simpa [list_getElem_eq_getD s.ok0 hok0Len 0#64,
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

private theorem five_mul_add_lt {i n d : Nat} (hi : i < n) (hd : d < 5) : 5 * i + d < 5 * n := by
  have h5 : 5 * i + 5 ≤ 5 * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 5 hi
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _) h5

private theorem five_mul_ne_old {i n d k : Nat} (hi : i < n) (hd : d < 5) :
    5 * n + k ≠ 5 * i + d :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (five_mul_add_lt hi hd) (Nat.le_add_right _ _))

private theorem add_ne_add_of_ne {n a b : Nat} (h : a ≠ b) : n + a ≠ n + b :=
  fun heq => h (Nat.add_left_cancel heq)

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
  have hnn_u32 : s.nn < u32Bound := Nat.lt_trans (Nat.lt_trans hroom hndCapLt) (by decide)
  have hndLen := hInv.outNdLen
  have hndEqOld : ∀ i < s.nn, ∀ d < 5,
      outNd'.getD (5 * i + d) 0#32 = s.outNd.getD (5 * i + d) 0#32 := by
    intro i hi d hd
    simp only [outNd']
    rw [list_getD_set_ne (five_mul_ne_old hi hd), list_getD_set_ne (five_mul_ne_old hi hd),
      list_getD_set_ne (five_mul_ne_old hi hd), list_getD_set_ne (five_mul_ne_old hi hd),
      list_getD_set_ne (Nat.ne_of_gt (five_mul_add_lt hi hd))]
  have hne0 (k : Nat) (hk : k ≠ 0) : 5 * s.nn + k ≠ 5 * s.nn := fun h =>
    hk (Nat.add_left_cancel (h.trans (Nat.add_zero _).symm))
  have hndNew0 : outNd'.getD (5 * s.nn) 0#32 = op := by
    simp only [outNd']
    rw [list_getD_set_ne (hne0 4 (by decide)), list_getD_set_ne (hne0 3 (by decide)),
      list_getD_set_ne (hne0 2 (by decide)), list_getD_set_ne (hne0 1 (by decide)),
      list_getD_set_eq (hndLen ▸ Nat.mul_lt_mul_of_pos_left hroom (by decide))]
  have hndNew1 : outNd'.getD (5 * s.nn + 1) 0#32 = w := by
    simp only [outNd']
    rw [list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_eq (by
        simp only [List.length_set, hndLen]; exact five_mul_add_lt hroom (by decide))]
  have hndNew2 : outNd'.getD (5 * s.nn + 2) 0#32 = a := by
    simp only [outNd']
    rw [list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_eq (by
        simp only [List.length_set, hndLen]; exact five_mul_add_lt hroom (by decide))]
  have hndNew3 : outNd'.getD (5 * s.nn + 3) 0#32 = b := by
    simp only [outNd']
    rw [list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_eq (by
        simp only [List.length_set, hndLen]; exact five_mul_add_lt hroom (by decide))]
  have hndNew4 : outNd'.getD (5 * s.nn + 4) 0#32 = c := by
    simp only [outNd']
    exact list_getD_set_eq (by
      simp only [List.length_set, hndLen]; exact five_mul_add_lt hroom (by decide))
  have hnmSame : s'.ndMap.get? s.nn = some ndVal := radixTree_get?_insert_same s.ndMap ndVal hnn_u32
  have hnmOld : ∀ i < s.nn, s'.ndMap.get? i = s.ndMap.get? i := fun i hi =>
    radixTree_get?_insert_ne s.ndMap ndVal hnn_u32 (Nat.lt_trans hi hnn_u32) (Nat.ne_of_gt hi)
  have hExt : OutDagExt s s' :=
    ⟨Nat.le_refl _, Nat.le_succ s.nn, fun _ _ => ⟨rfl, rfl⟩,
      fun i hi => ⟨hndEqOld i hi, hnmOld i hi⟩⟩
  have hndEqW0 : ∀ i < s.nn, ndW outNd' (5 * i) = ndW s.outNd (5 * i) := fun i hi => by
    unfold ndW; simpa using congrArg BitVec.toNat (hndEqOld i hi 0 (by decide))
  have hndEqW : ∀ i < s.nn, ∀ d < 5, ndW outNd' (5 * i + d) = ndW s.outNd (5 * i + d) :=
    fun i hi d hd => by unfold ndW; exact congrArg BitVec.toNat (hndEqOld i hi d hd)
  refine ⟨?_, hExt, hnmSame⟩
  refine ⟨hInv.ncLe, hroom, hInv.outCwLen, by simp [s', outNd', hndLen],
    by simp [s', hInv.ok0Len], by simp [s', hInv.ok1Len], by simp [s', hInv.htLen],
    hInv.cwGet, ?_, ?_⟩
  · intro i hi
    dsimp only [s'] at hi ⊢
    by_cases hlt : i < s.nn
    · rw [hndEqW0 i hlt, hndEqW i hlt 1 (by decide), hndEqW i hlt 2 (by decide),
        hndEqW i hlt 3 (by decide), hndEqW i hlt 4 (by decide)]
      exact nodeArgsOk_mono (Nat.le_refl _) (Nat.le_refl _)
        (fun j hj => hndEqOld j (Nat.lt_trans hj hlt)) (hInv.nodeWf i hlt)
    · have hieq : i = s.nn := nat_eq_of_ge_lt_succ (Nat.not_lt.mp hlt) hi
      subst hieq
      unfold ndW; rw [hndNew0, hndNew1, hndNew2, hndNew3, hndNew4]
      exact nodeArgsOk_mono (Nat.le_refl _) (Nat.le_refl _) hndEqOld hwf
  · intro i hi
    dsimp only [s'] at hi ⊢
    by_cases hlt : i < s.nn
    · obtain ⟨nd, hnd, hdec_i, hbv_i, hbl_i⟩ := hInv.nodeDec i hlt
      refine ⟨nd, by rw [hnmOld i hlt]; exact hnd, ?_, ?_, ?_⟩
      · rw [hndEqW0 i hlt, hndEqW i hlt 1 (by decide), hndEqW i hlt 2 (by decide),
          hndEqW i hlt 3 (by decide), hndEqW i hlt 4 (by decide),
          decodeNode_congr (hInv.nodeWf i hlt) (fun _ _ => rfl)
            (fun j hj => hnmOld j (Nat.lt_trans hj hlt))]
        exact hdec_i
      · intro hltOp
        rw [hndEqW0 i hlt] at hltOp
        obtain ⟨e, he, hkb⟩ := hbv_i hltOp
        rw [hndEqW i hlt 1 (by decide)]
        refine ⟨e, he, fun env => ?_⟩
        rw [list_getD_set_ne (Nat.ne_of_gt hlt), list_getD_set_ne (Nat.ne_of_gt hlt)]
        exact hkb env
      · intro hgeOp; rw [hndEqW0 i hlt] at hgeOp; exact hbl_i hgeOp
    · have hieq : i = s.nn := nat_eq_of_ge_lt_succ (Nat.not_lt.mp hlt) hi
      subst hieq
      have hsort := decodeNode_sort hwf.1 hdec
      have hw0 : ndW outNd' (5 * s.nn) = op.toNat := by unfold ndW; rw [hndNew0]
      have hw1 : ndW outNd' (5 * s.nn + 1) = w.toNat := by unfold ndW; rw [hndNew1]
      refine ⟨ndVal, hnmSame, ?_, ?_, ?_⟩
      · unfold ndW; rw [hndNew0, hndNew1, hndNew2, hndNew3, hndNew4,
          decodeNode_congr hwf (fun _ _ => rfl) hnmOld]
        exact hdec
      · intro hltOp
        rw [hw0] at hltOp
        obtain ⟨e, he⟩ := hsort.1 hltOp
        rw [hw1]
        refine ⟨e, he, fun env => ?_⟩
        rw [list_getD_set_eq (hInv.ok0Len ▸ hroom), list_getD_set_eq (hInv.ok1Len ▸ hroom)]
        exact kb_top _ _
      · intro hgeOp; rw [hw0] at hgeOp; exact hsort.2 hgeOp

public theorem rw_emit_raw_wp (Γ : Env) :
    ∀ xs m Q X, rwEmitRawSpec xs m Q X → Func.wp Γ rw_emit_raw_body xs m Q X := by
  rintro ⟨stPtr, op, w, a, b, c, ⟨⟩⟩ mem Q X ⟨cfg, s, ndVal, R, rfl, hCfg, hInv, hm, hwf, hdec, hQ⟩
  dsimp only [Func.wp, rw_emit_raw_body]
  have hndCapLt := hCfg.ndCapLt
  have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen
  have hok0Len := hInv.ok0Len
  have hok1Len := hInv.ok1Len
  have hhtLen := hInv.htLen
  have hnn64 : (BitVec.ofNat 64 s.nn).toNat = s.nn := by
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hnnLe (Nat.lt_trans hndCapLt (by decide)))]
  have hcap64 : (BitVec.ofNat 64 cfg.ndCap).toNat = cfg.ndCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hndCapLt (by decide))]
  have hslot_lt : ∀ hv : BitVec 64, (hv &&& 4095#64).toNat < 4096 := by
    intro hv; rw [BitVec.toNat_and]
    have h4095 : (4095#64).toNat = 4095 := rfl
    rw [h4095]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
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
                wnf_omega
              have hnn1 : BitVec.ofNat 64 s.nn + 1#64 = BitVec.ofNat 64 (s.nn + 1) := by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hnn64]
                simp [Nat.mod_eq_of_lt (by wnf_omega : s.nn + 1 < 2 ^ 64)]
              have hnn1_32 : BitVec.setWidth 32 (BitVec.ofNat 64 s.nn + 1#64) =
                  BitVec.ofNat 32 (s.nn + 1) := by
                rw [hnn1]; apply BitVec.eq_of_toNat_eq
                simp [Nat.mod_eq_of_lt (by wnf_omega : s.nn + 1 < 2 ^ 32)]
              sym =>
                repeat fstep
                ftactic =>
                  rename_i _ pk0 pk0h _ _ _ pk1 pk1h _ _ _ pk2 pk2h _ _
                    _ pk3 pk3h _ _ _ pk4 pk4h _ _ _ pk5 pk5h _ _ _ pk6 pk6h _ _
                    _ _ m9 pk7 pk7h _ hm9
                  let sNew : RwState := {
                    nc := s.nc, nn := s.nn + 1, outCw := s.outCw,
                    outNd := ((((s.outNd.set (5 * s.nn) op).set (5 * s.nn + 1) w).set
                      (5 * s.nn + 2) a).set (5 * s.nn + 3) b).set (5 * s.nn + 4) c,
                    ok0 := s.ok0.set s.nn 0#64, ok1 := s.ok1.set s.nn 0#64,
                    ht := s.ht.set slot.toNat (BitVec.ofNat 32 (s.nn + 1)),
                    cwMap := s.cwMap, ndMap := s.ndMap.insert s.nn ndVal }
                  rcases hBox with ⟨hCfg, hInv, hwf, hdec, hQ⟩
                  obtain ⟨hInv', hExt', hnm'⟩ :=
                    outDagInv_append_node hCfg hInv hroom hslot hwf hdec
                  have hres32 : (BitVec.setWidth 32 (BitVec.ofNat 64 s.nn)).toNat = s.nn := by
                    rw [BitVec.toNat_setWidth, hnn64, Nat.mod_eq_of_lt (by wnf_omega)]
                  have hmS : (RwMem cfg sNew ⋆ R) m9 := by
                    unfold RwMem rwStWords; dsimp only [sNew]
                    rw [pk7h, pk6h, pk5h, pk4h, pk3h, pk2h, pk1h, pk0h, hnn1_32, hnn1] at hm9
                    fperm hm9
                  exact hQ (BitVec.setWidth 32 (BitVec.ofNat 64 s.nn)) sNew m9 hInv' hExt' hmS
                    (fun _ => ⟨by dsimp only [sNew]; rw [hres32]; wnf_omega,
                      by rw [hres32]; exact hnm'⟩)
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
              have hsl4 : hv.toNat % 2 ^ 12 < s.ht.length := by
                rw [hhtLen]; exact Nat.mod_lt _ (by decide)
              generalize hent_eq : s.ht[hv.toNat % 2 ^ 12]'hsl4 = ent
              clear hent_eq hsl hsl4 hsl_lt hslot_lt slot hv
              sym =>
                fstep; fstep
                · ftactic =>
                    rename_i hc_gt0
                    clear hc_gt0
                    sym =>
                      fstep; fstep; fstep; fstep; fstep
                      · ftactic =>
                          have hc_lt :
                              (2 ^ 32 - BitVec.toNat (1 : BitVec 32) + ent.toNat) % 2 ^ 32 %
                                2 ^ 64 < s.nn % 2 ^ 64 := by assumption
                          obtain ⟨hlt, hidx_eq, hres_toNat, hres_eq⟩ :=
                            bv32_sub1_hit_arith (by wnf_omega) hc_lt
                          clear hc_lt
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i heq0 heq1 heq2 heq3
                                rcases hBox with ⟨hCfg, hInv, hwf, hdec, hQ⟩
                                obtain ⟨nd', hnd', hdec', _, _⟩ := hInv.nodeDec (ent.toNat - 1) hlt
                                rw [ndW_eq_of_getElem heq0, ndW_eq_of_getElem heq1,
                                  ndW_eq_of_getElem heq2, ndW_eq_of_getElem heq3,
                                  ndW_eq_of_getElem hc, hdec] at hdec'
                                cases hdec'
                                exact hQ
                                  (BitVec.setWidth 32 (BitVec.setWidth 64 (ent - 1#32))) s mem
                                  hInv (OutDagExt.refl s) hm
                                  (fun _ => ⟨by rw [hres_eq, hres_toNat]; exact hlt,
                                    by rw [hres_eq, hres_toNat]; exact hnd'⟩)
                            · ftactic => exact hJ2 () mem rfl
                            · ftactic => exact hJ2 () mem rfl
                            · ftactic => exact hJ2 () mem rfl
                            · ftactic => exact hJ2 () mem rfl
                            · ftactic => exact hJ2 () mem rfl
                      · ftactic =>
                          sym => fsteps_nogrp; ftactic => exact hJ2 () mem rfl
                · ftactic => exact hJ2 () mem rfl

private theorem div32_add31_le2 {w : Nat} (hw : w ≤ 64) : (w + 31) / 32 ≤ 2 :=
  Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right hw 31) (by decide : 64 + 31 < 32 * 3)))

private theorem nat_le2_cases {n : Nat} (h : n ≤ 2) : n = 0 ∨ n = 1 ∨ n = 2 := by
  rcases Nat.lt_or_ge n 1 with h1 | h1
  · exact .inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h1))
  · rcases Nat.lt_or_ge n 2 with h2 | h2
    · exact .inr (.inl (nat_eq_of_ge_lt_succ h1 h2))
    · exact .inr (.inr (Nat.le_antisymm h h2))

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
  have hnw_le2 : nw ≤ 2 := div32_add31_le2 hw
  have hnw_cases : nw = 0 ∨ nw = 1 ∨ nw = 2 := nat_le2_cases hnw_le2
  have hnc_u32 : s.nc < u32Bound :=
    Nat.lt_of_le_of_lt hInv.ncLe (Nat.lt_trans hcwCapLt (by decide))
  have hnc1_u32 : s.nc + 1 < u32Bound :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hInv.ncLe hcwCapLt) 1) (by decide)
  have hlo_toNat : lo.toNat = v.toNat % 2 ^ 32 := by
    simp only [lo, BitVec.toNat_setWidth, BitVec.toNat_and]
    have hff : (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 := rfl
    rw [hff, Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]
  have hhi_toNat : hi.toNat = v.toNat / 2 ^ 32 := by
    simp only [hi, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (show v.toNat < 2 ^ 32 * 2 ^ 32 from v.isLt))
  have hcwOld : ∀ j < s.nc,
      outCw'.getD j 0#32 = s.outCw.getD j 0#32 ∧ cwMap'.get? j = s.cwMap.get? j := by
    intro j hj
    have hj_u32 : j < u32Bound := Nat.lt_trans hj hnc_u32
    rcases hnw_cases with h0 | h1 | h2
    · simp [outCw', cwMap', h0]
    · simp only [outCw', cwMap', h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      exact ⟨list_getD_set_ne (Nat.ne_of_gt hj),
        radixTree_get?_insert_ne _ _ hnc_u32 hj_u32 (Nat.ne_of_gt hj)⟩
    · simp only [outCw', cwMap', h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
        ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [list_getD_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hj)),
          list_getD_set_ne (Nat.ne_of_gt hj)]
      · rw [radixTree_get?_insert_ne _ _ hnc1_u32 hj_u32 (Nat.ne_of_gt (Nat.lt_succ_of_lt hj)),
          radixTree_get?_insert_ne _ _ hnc_u32 hj_u32 (Nat.ne_of_gt hj)]
  have hcwLen' : outCw'.length = cfg.cwCap := by
    rcases hnw_cases with h | h | h <;> simp [outCw', h, hcwLen]
  have hcwGet' : ∀ j < s.nc + nw, cwMap'.get? j = some (outCw'.getD j 0#32).toNat := by
    intro j hj
    by_cases hlt : j < s.nc
    · rw [(hcwOld j hlt).1, (hcwOld j hlt).2]; exact hInv.cwGet j hlt
    · rcases hnw_cases with h0 | h1 | h2
      · rw [h0, Nat.add_zero] at hj; exact absurd hj hlt
      · have hjEq : j = s.nc := nat_eq_of_ge_lt_succ (Nat.not_lt.mp hlt) (h1 ▸ hj)
        subst hjEq
        simp only [outCw', cwMap', h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        have hnc_lt : s.nc < s.outCw.length := by
          rw [hcwLen]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
            (show s.nc + 1 ≤ cfg.cwCap by rw [← h1]; exact hroom)
        rw [radixTree_get?_insert_same _ _ hnc_u32, list_getD_set_eq hnc_lt]
      · simp only [outCw', cwMap', h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
          ↓reduceIte]
        have hnc1_lt : s.nc + 1 < cfg.cwCap :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) (by rw [← h2]; exact hroom)
        by_cases hj1 : j = s.nc + 1
        · subst hj1
          rw [radixTree_get?_insert_same _ _ hnc1_u32,
            list_getD_set_eq (by rw [List.length_set, hcwLen]; exact hnc1_lt)]
        · have hj0 : j = s.nc := nat_eq_of_ge_lt_succ (Nat.not_lt.mp hlt)
            (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (show j < s.nc + 2 by rw [← h2]; exact hj)) hj1)
          subst hj0
          have hnc_lt : s.nc < s.outCw.length :=
            hcwLen ▸ Nat.lt_trans (Nat.lt_succ_self _) hnc1_lt
          rw [radixTree_get?_insert_ne _ _ hnc1_u32 hnc_u32 (Nat.succ_ne_self _),
            radixTree_get?_insert_same _ _ hnc_u32,
            list_getD_set_ne (Nat.succ_ne_self _), list_getD_set_eq hnc_lt]
  have hExt : OutDagExt s s' :=
    ⟨Nat.le_add_right s.nc nw, Nat.le_refl _, hcwOld, fun _ _ => ⟨fun _ _ => rfl, rfl⟩⟩
  have hInv' : OutDagInv cfg s' := by
    refine ⟨hroom, hInv.nnLe, hcwLen', hInv.outNdLen, hInv.ok0Len, hInv.ok1Len, hInv.htLen,
      hcwGet', ?_, ?_⟩
    · intro i hi
      exact nodeArgsOk_mono (Nat.le_add_right s.nc nw) (Nat.le_refl _) (fun _ _ _ _ => rfl)
        (hInv.nodeWf i hi)
    · intro i hi
      obtain ⟨nd, hnd, hdec_i, hbv_i, hbl_i⟩ := hInv.nodeDec i hi
      refine ⟨nd, hnd, ?_, hbv_i, hbl_i⟩
      change decodeNode cfg.vars cwMap' s.ndMap _ _ _ _ _ = some nd
      rw [decodeNode_congr (hInv.nodeWf i hi) (fun j hj => (hcwOld j hj).2) (fun _ _ => rfl)]
      exact hdec_i
  have hwfC : NodeArgsOk cfg.inBs s'.nc s'.nn s'.outNd opConst w s.nc 0 0 :=
    nodeArgsOk_const (fun _ =>
      ⟨Nat.le_add_right _ _, by
        dsimp only [s', nw]; rw [Nat.add_sub_cancel_left]; exact Nat.le_refl _⟩)
  have hdecC : decodeNode cfg.vars s'.cwMap s'.ndMap opConst w s.nc 0 0 =
      some (.bv w (.const (BitVec.ofNat w v.toNat))) := by
    rw [show opConst = 1 from rfl, decodeNode_const]
    change (match readConstNatAux cwMap' s.nc nw 0 with
      | some val => some (ProgNode.bv w (.const (BitVec.ofNat w val)))
      | none => none) = _
    rcases hnw_cases with h0 | h1 | h2
    · have hw0 : w = 0 := by
        cases w with
        | zero => rfl
        | succ k =>
          have hpos : 0 < (k + 1 + 31) / 32 :=
            Nat.div_pos (by rw [Nat.add_assoc]; exact Nat.le_add_left 32 k) (by decide)
          exact absurd h0 (Nat.ne_of_gt hpos)
      subst hw0; rw [h0]; simp only [readConstNatAux]
      exact congrArg (fun x => some (ProgNode.bv 0 (.const x))) (Subsingleton.elim _ _)
    · have hw32 : w ≤ 32 := Nat.le_of_not_lt fun hgt => by
        have h2 : 2 ≤ (w + 31) / 32 := (Nat.le_div_iff_mul_le (by decide)).mpr
          (Nat.le_trans (by decide : 2 * 32 ≤ 33 + 31) (Nat.add_le_add_right hgt 31))
        rw [show (w + 31) / 32 = nw from rfl, h1] at h2
        exact Nat.not_le_of_gt (by decide : 1 < 2) h2
      have hget0 : cwMap'.get? s.nc = some lo.toNat := by
        simp only [cwMap', h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        exact radixTree_get?_insert_same _ _ hnc_u32
      rw [h1]; simp only [readConstNatAux, Nat.add_zero, hget0, Nat.zero_mul, Nat.zero_add]
      congr 3; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hlo_toNat]
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw32)
    · have hget0 : cwMap'.get? s.nc = some lo.toNat := by
        simp only [cwMap', h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
          ↓reduceIte]
        rw [radixTree_get?_insert_ne _ _ hnc1_u32 hnc_u32 (Nat.succ_ne_self _)]
        exact radixTree_get?_insert_same _ _ hnc_u32
      have hget1 : cwMap'.get? (s.nc + 1) = some hi.toNat := by
        simp only [cwMap', h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
          ↓reduceIte]
        exact radixTree_get?_insert_same _ _ hnc1_u32
      rw [h2]; simp only [readConstNatAux, Nat.add_zero, hget1, hget0, Nat.zero_mul, Nat.zero_add]
      congr 3; apply BitVec.eq_of_toNat_eq
      have hcomb : hi.toNat * u32Bound + lo.toNat = v.toNat := by
        rw [hhi_toNat, hlo_toNat, show u32Bound = 2 ^ 32 from rfl, Nat.mul_comm]
        exact Nat.div_add_mod v.toNat (2 ^ 32)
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
    rw [list_getD_set_eq (hInv.ok0Len ▸ Nat.lt_of_lt_of_le hidx hnnLe),
      list_getD_set_eq (hInv.ok1Len ▸ Nat.lt_of_lt_of_le hidx hnnLe)]
    exact hkb env
  · dsimp only [s']
    rw [list_getD_set_ne (Ne.symm hEq), list_getD_set_ne (Ne.symm hEq)]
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

private theorem emit_const64_arith (w : BitVec 32) (hw64 : w.toNat ≤ 64)
    {nc cap : Nat} (hnc : nc ≤ cap) (hcap : cap < 0x0FFFFFFF) :
    ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5).toNat = (w.toNat + 31) / 32 ∧
    (BitVec.ofNat 64 nc).toNat = nc ∧
    (BitVec.ofNat 64 nc + ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5)).toNat =
      nc + (w.toNat + 31) / 32 ∧
    (BitVec.setWidth 32 (BitVec.ofNat 64 nc)).toNat = nc ∧
    (BitVec.ofNat 64 nc + 1#64).toNat = nc + 1 := by
  have hnc_lt : nc < 0x0FFFFFFF := Nat.lt_of_le_of_lt hnc hcap
  have hnw_le2 : (w.toNat + 31) / 32 ≤ 2 := div32_add31_le2 hw64
  have hnw64 : ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5).toNat =
      (w.toNat + 31) / 32 := by
    change ((BitVec.setWidth 64 w + 31#64) >>> (5 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_setWidth]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hw64 (by decide) : w.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hw64 31) (by decide) :
        w.toNat + 31 < 2 ^ 64)]
  have hnc64 : (BitVec.ofNat 64 nc).toNat = nc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hnc_lt (by decide))]
  have hnc_add : (BitVec.ofNat 64 nc +
      ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5)).toNat = nc + (w.toNat + 31) / 32 := by
    rw [BitVec.toNat_add, hnc64, hnw64, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt hnc_lt) hnw_le2) (by decide))]
  have hnc32 : (BitVec.setWidth 32 (BitVec.ofNat 64 nc)).toNat = nc := by
    rw [BitVec.toNat_setWidth, hnc64, Nat.mod_eq_of_lt (Nat.lt_trans hnc_lt (by decide))]
  have hcw1_eq : (BitVec.ofNat 64 nc + 1#64).toNat = nc + 1 := by
    rw [BitVec.toNat_add, hnc64]
    simp [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hnc_lt 1) (by decide) :
      nc + 1 < 2 ^ 64)]
  exact ⟨hnw64, hnc64, hnc_add, hnc32, hcw1_eq⟩

public theorem rw_emit_const64_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwEmitConst64Spec xs m Q X → Func.wp Γ rw_emit_const64_body xs m Q X := by
  rintro ⟨stPtr, w, val, ⟨⟩⟩ mem Q X ⟨cfg, s, R, rfl, hCfg, hInv, hm, hQ⟩
  dsimp only [Func.wp, rw_emit_const64_body]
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
        have hw64 : w.toNat ≤ 64 := by wnf_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp (config := { zeta := false }) only [rwMask64Spec]
        let m := mask64 w.toNat
        let v := val &&& m
        obtain ⟨hnw64, hnc64, hnc_add, hnc32, hcw1_eq⟩ := emit_const64_arith w hw64 hncLe hcwCapLt
        unfold RwMem rwStWords at hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              rcases hBox with ⟨_, hInv, hQ⟩
              exact hQ rwErr s mem hInv (OutDagExt.refl s) hm (fun h => (h rfl).elim)
          · ftactic =>
              have hroom : s.nc + (w.toNat + 31) / 32 ≤ cfg.cwCap := by
                rename_i hc
                have hnw_le2 : (w.toNat + 31) / 32 ≤ 2 := div32_add31_le2 hw64
                have hnc_lt : s.nc < 0x0FFFFFFF := Nat.lt_of_le_of_lt hncLe hcwCapLt
                have hsum64 : s.nc + (w.toNat + 31) / 32 < 2 ^ 64 :=
                  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt hnc_lt) hnw_le2) (by decide)
                have h1 : (s.nc + ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5).toNat) % 2 ^ 64 =
                    s.nc + (w.toNat + 31) / 32 := by
                  rw [hnw64, Nat.mod_eq_of_lt hsum64]
                have h2 : cfg.cwCap % 2 ^ 64 = cfg.cwCap :=
                  Nat.mod_eq_of_lt (Nat.lt_trans hcwCapLt (by decide))
                rw [h1, h2] at hc; exact Nat.not_lt.mp hc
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
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hroom (Nat.lt_trans hcwCapLt (by decide)))]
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
                      obtain ⟨hInv1, hExt1, hwf1, hdec1⟩ := outDagInv_push_cw hCfg hInv hw64 v hroom
                      have hmS1 : (RwMem cfg s1 ⋆ R) mJ3 := by
                        unfold RwMem rwStWords; dsimp only [s1]
                        rw [← hnc_bv]
                        fperm hmJ3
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
                                  apply BitVec.eq_of_getElem_eq; intro i _hi
                                  simp only [BitVec.getElem_and, BitVec.getElem_not]
                                  cases val[i] <;> cases m[i] <;> rfl
                                have hv_eq :
                                    (BVExpr.const (BitVec.ofNat w.toNat v.toNat)).eval env =
                                    BitVec.ofNat w.toNat val.toNat := by
                                  simp only [BVExpr.eval, v, m]; exact ofNat_and_mask64 hw64 val
                                rw [hv_eq, hcm]; exact kb_const val
                              have hok0_lt2 : idx.toNat < s2.ok0.length := by
                                rw [hok0Len2]; wnf_omega
                              have hok1_lt2 : idx.toNat < s2.ok1.length := by
                                rw [hok1Len2]; wnf_omega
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
                                repeat fstep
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
                                    fperm hm3
                                  refine hBox2.hQ idx s3 m3 hInv3 (hExt12.trans hExt3) hm3' ?_
                                  intro _
                                  refine ⟨hw64, hidx_lt, .const (BitVec.ofNat w.toNat v.toNat),
                                    hidx_get, fun _ => ?_⟩
                                  simp only [BVExpr.eval, v, m]; exact ofNat_and_mask64 hw64 val
                · intro J2 hJ2
                  clear hm
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hnw2 : nw = 2 := by
                          have hge : BitVec.toNat (2 : BitVec 64) ≤
                              ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5).toNat := by assumption
                          rw [hnw64] at hge
                          have h2 : (2 : BitVec 64).toNat = 2 := rfl
                          have : nw = (w.toNat + 31) / 32 := rfl; wnf_omega
                        rename_i _ pk pk_h _ hm2
                        apply hJ2 ()
                        rw [pk_h] at hm2
                        simp only [outCw2, outCw1, hnw2, show (2 : Nat) ≠ 0 by decide,
                          show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hm2 ⊢
                        fperm hm2
                    · ftactic =>
                        have hnw_lt2 : nw = 0 ∨ nw = 1 := by
                          have hlt : ¬ BitVec.toNat (2 : BitVec 64) ≤
                              ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5).toNat := by assumption
                          rw [hnw64] at hlt
                          have h2 : (2 : BitVec 64).toNat = 2 := rfl; wnf_omega
                        apply hJ2 ()
                        rcases hnw_lt2 with h0 | h1
                        · simpa [outCw2, outCw1, h0] using hmJ1
                        · simpa [outCw2, outCw1, h1] using hmJ1
              · intro J1 hJ1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hnw1 : nw ≠ 0 := by
                        have hge : BitVec.toNat (1 : BitVec 64) ≤
                            ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5).toNat := by assumption
                        rw [hnw64] at hge
                        have h1 : (1 : BitVec 64).toNat = 1 := rfl; wnf_omega
                      rename_i _ pk pk_h _ hm1
                      apply hJ1 ()
                      rw [pk_h] at hm1
                      unfold rwStWords
                      simp only [outCw1, hnw1, ↓reduceIte]
                      fperm hm1
                  · ftactic =>
                      have hnw0 : nw = 0 := by
                        have hlt : ¬ BitVec.toNat (1 : BitVec 64) ≤
                            ((BitVec.setWidth 64 w + 31) >>> OfNat.ofNat 5).toNat := by assumption
                        rw [hnw64] at hlt
                        have h1 : (1 : BitVec 64).toNat = 1 := rfl; wnf_omega
                      apply hJ1 ()
                      unfold rwStWords
                      simp only [outCw1, hnw0, ↓reduceIte]
                      fperm hm

public theorem rw_emit_bconst_wp (Γ : Env)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwEmitBconstSpec xs m Q X → Func.wp Γ rw_emit_bconst_body xs m Q X := by
  rintro ⟨stPtr, bv, ⟨⟩⟩ mem Q X ⟨cfg, s, R, rfl, hCfg, hInv, hm, hQ⟩
  dsimp only [Func.wp, rw_emit_bconst_body]
  have hbit_lt : (bv &&& 1#32).toNat < 2 := by
    rw [BitVec.toNat_and]; have h1 : (1#32).toNat = 1 := rfl
    rw [h1]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opBConst 1 (bv &&& 1#32).toNat 0 0 :=
    nodeArgsOk_bconst hbit_lt
  have hdec : decodeNode cfg.vars s.cwMap s.ndMap opBConst 1 (bv &&& 1#32).toNat 0 0 =
      some (.bool (.const (Nat.beq (bv &&& 1#32).toNat 1))) := by
    rw [show opBConst = 25 from rfl, decodeNode_bconst, Nat.blt_eq.mpr hbit_lt]; rfl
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
          · have h0 : (bv &&& 1#32).toNat = 0 := by wnf_omega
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
  dsimp only [Func.wp, rw_finish_bv_body]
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
                have hw64 : w.toNat ≤ 64 := by wnf_omega
                refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
                dsimp (config := { zeta := false }) only [rwMask64Spec]
                have hok0Len : idx.toNat < s.ok0.length := by rw [hok0L]; wnf_omega
                have hok1Len : idx.toNat < s.ok1.length := by rw [hok1L]; wnf_omega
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
                        repeat fstep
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
                            fperm hm'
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

private theorem is_neg_of_sound_elem {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {w : Nat} (hw64 : w ≤ 64) {eu ex eua eub : BVExpr w} {ua ubb x : BitVec 32}
    (hua_lt : ua.toNat < s.nn) (hub_lt : ubb.toNat < s.nn)
    (hgua : s.ndMap.get? ua.toNat = some (.bv w eua))
    (hgub : s.ndMap.get? ubb.toNat = some (.bv w eub))
    (hgx : s.ndMap.get? x.toNat = some (.bv w ex))
    (hadd : ∀ env, eu.eval env = eua.eval env + eub.eval env)
    {hn0 : 5 * ua.toNat < s.outNd.length} {hn2 : 5 * ua.toNat + 2 < s.outNd.length}
    {hk1 : ubb.toNat < s.ok1.length}
    (hnot_op : s.outNd[5 * ua.toNat]'hn0 = 10#32)
    (hnot_arg : s.outNd[5 * ua.toNat + 2]'hn2 = x)
    (hfull : ((s.ok0.getD ubb.toNat 0#64 ||| s.ok1.getD ubb.toNat 0#64) &&& mask64 w) = mask64 w)
    (h1eq : (s.ok1[ubb.toNat]'hk1 &&& mask64 w) = 1#64 &&& mask64 w) :
    ∀ env, eu.eval env = -(ex.eval env) := by
  refine is_neg_of_sound hInv hw64 hua_lt hub_lt hgua hgub hgx hadd ?_ ?_ hfull ?_
  · exact ndW_eq_of_getElem hnot_op
  · exact ndW_eq_of_getElem hnot_arg
  · rw [← list_getElem_eq_getD s.ok1 hk1 0#64]; exact h1eq

private theorem rw_is_neg_of_arm_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {cfg : RwCfg} {s : RwState} {u cand other x w : BitVec 32}
    {eu ecand eother ex : BVExpr w.toNat} {R : Mem 64 → Prop} {mem : Mem 64}
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hBox : IsNegOfCtx cfg s u x w eu ex Q mem)
    (hm : (array (t := i64) cfg.stPtr (rwStWords cfg s) ⋆
      array (t := i32) cfg.outCwPtr s.outCw ⋆ array (t := i32) cfg.outNdPtr s.outNd ⋆
      array (t := i64) cfg.ok0Ptr s.ok0 ⋆ array (t := i64) cfg.ok1Ptr s.ok1 ⋆
      array (t := i32) cfg.htPtr s.ht ⋆ R) mem)
    (hw64 : w.toNat ≤ 64) (hcand : cand.toNat < s.nn) (hother : other.toNat < s.nn)
    (hgcand : s.ndMap.get? cand.toNat = some (.bv w.toNat ecand))
    (hgother : s.ndMap.get? other.toNat = some (.bv w.toNat eother))
    (hsum : ∀ env, eu.eval env = eother.eval env + ecand.eval env)
    {hn0 : 5 * other.toNat < s.outNd.length} {hn2 : 5 * other.toNat + 2 < s.outNd.length}
    (hop : s.outNd[5 * other.toNat]'hn0 = 10#32)
    (harg : s.outNd[5 * other.toNat + 2]'hn2 = x)
    (kFalse : _) (hFail : wp Γ Q X kFalse mem) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := [Ty.bool]) "rw_is_const"
        (.var cfg.stPtr, .var cand, .var w, ()) fun r =>
      Expr.jnz (.var r.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var cand, ()) } fun x0 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (.var x0.fst, .imm 8, ()) }
          fun x1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (.var cfg.ok1Ptr, .var x1.fst, ()) } fun x2 =>
        Expr.load i64 (.var x2.fst) fun x3 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                    args := (.var x3, .var (mask64 w.toNat), ()) } fun x4 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                    args := (.imm 1, .var (mask64 w.toNat), ()) } fun x5 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                    args := (.var x4.fst, .var x5.fst, ()) } fun x6 =>
        Expr.jnz (.var x6.fst) (Expr.ret (.imm true, ())) kFalse)
        kFalse) mem := by
  have hnnLe := hBox.hInv.nnLe
  have hok1Len := hBox.hInv.ok1Len
  refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, cand, w, ()) mem _ X ?_)
  refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hcand, ?_⟩
  intro isc hisc
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hisc_t : isc = true := by assumption
        have hok1 : cand.toNat < s.ok1.length := by
          rw [hok1Len]; exact Nat.lt_of_lt_of_le hcand hnnLe
        have h1eq : (s.ok1[cand.toNat]'hok1 &&& mask64 w.toNat) = 1#64 &&& mask64 w.toNat := by
          assumption
        have ⟨_, hfull⟩ := hisc hisc_t
        exact hBox.hQ true (fun _ => ⟨hw64,
          is_neg_of_sound_elem hBox.hInv hw64 hother hcand hgother hgcand hBox.hgx
            hsum hop harg hfull h1eq⟩)
    all_goals exact hFail

public theorem rw_is_neg_of_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec) :
    ∀ xs m Q X, rwIsNegOfSpec xs m Q X → Func.wp Γ rw_is_neg_of_body xs m Q X := by
  rintro ⟨stPtr, u, x, w, ⟨⟩⟩ mem Q X ⟨cfg, s, eu, ex, R, rfl, hCfg, hInv, hm, hu, hx, hgu, hgx, hQ⟩
  dsimp only [Func.wp, rw_is_neg_of_body]
  have hndCapLt := hCfg.ndCapLt
  have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen
  have hok1Len := hInv.ok1Len
  have hBox : IsNegOfCtx cfg s u x w eu ex Q mem := ⟨hCfg, hInv, hu, hx, hgu, hgx, hQ⟩
  clear hCfg hInv hgu hgx hQ
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    · ftactic => exact hBox.hQ false (by intro h; cases h)
    · ftactic => exact hBox.hQ false (by intro h; cases h)
    · ftactic =>
        have hw64 : w.toNat ≤ 64 := by wnf_omega
        have hnd3 : 5 * u.toNat + 3 < s.outNd.length := by wnf_omega
        have hnd0 : 5 * u.toNat < s.outNd.length :=
          Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hnd3
        have hnd2 : 5 * u.toNat + 2 < s.outNd.length :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) _) hnd3
        have hop_add : s.outNd[5 * u.toNat]'hnd0 = 6#32 := by assumption
        have hop_eq : ndW s.outNd (5 * u.toNat) = opAdd := ndW_eq_of_getElem hop_add
        obtain ⟨hua_lt, hub_lt, eua, eub, hgua, hgub, _, _, _, hadd_eval, _⟩ :=
          outDag_inv_bin hBox.hInv hu hBox.hgu hop_eq (by decide) (by decide)
        have hadd_ev := hadd_eval rfl
        generalize hua_eq : s.outNd[5 * u.toNat + 2]'hnd2 = ua
        generalize hub_eq : s.outNd[5 * u.toNat + 3]'hnd3 = ubb
        have hua_nat : ua.toNat = ndW s.outNd (5 * u.toNat + 2) := (ndW_eq_of_getElem hua_eq).symm
        have hub_nat : ubb.toNat = ndW s.outNd (5 * u.toNat + 3) := (ndW_eq_of_getElem hub_eq).symm
        have hua_lt' : ua.toNat < s.nn := by rw [hua_nat]; exact Nat.lt_trans hua_lt hu
        have hub_lt' : ubb.toNat < s.nn := by rw [hub_nat]; exact Nat.lt_trans hub_lt hu
        have hgua' : s.ndMap.get? ua.toNat = some (.bv w.toNat eua) := by rwa [hua_nat]
        have hgub' : s.ndMap.get? ubb.toNat = some (.bv w.toNat eub) := by rwa [hub_nat]
        clear hadd_eval hgua hgub hua_eq hub_eq hua_nat hub_nat hua_lt hub_lt hop_add
          hop_eq hc
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp (config := { zeta := false }) only [rwMask64Spec]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ => mJ = mem) ?_ ?_
            · intro _J _ mJ rfl
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact rw_is_neg_of_arm_wp hIsC hBox hm hw64 hua_lt' hub_lt' hgua' hgub'
                      (fun env => by rw [hadd_ev env, BitVec.add_comm])
                      (by assumption) hc _ (by sym => fsteps; tactic =>
                        exact hBox.hQ false (by intro h; cases h))
                · ftactic => exact hBox.hQ false (by intro h; cases h)
                · ftactic => exact hBox.hQ false (by intro h; cases h)
            · intro J hJ
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact rw_is_neg_of_arm_wp hIsC hBox hm hw64 hub_lt' hua_lt' hgub' hgua'
                      hadd_ev (by assumption) hc _ (by sym => fsteps; tactic => exact hJ () mem rfl)
                · ftactic => exact hJ () mem rfl
                · ftactic => exact hJ () mem rfl

end

end LeanQbe.T.Examples.Bitblast.Rewrite
