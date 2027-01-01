/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs1
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# `Bitblast.Rewrite.Proofs1b`: Output DAG Invariant & Builder WP Proofs

Defines the rewriter configuration (`RwCfg`), mutable output DAG state (`RwState`), structural and
semantic invariant (`OutDagInv`), monotonic extension relation (`OutDagExt`), and heap layout
(`RwMem`). Proves inversion helpers and `Func.wp` (`<= std3`) for the `6` output-DAG builders:
`rw_is_const`, `rw_emit_raw`, `rw_emit_const64`, `rw_emit_bconst`, `rw_finish_bv`, and
`rw_is_neg_of`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap Std.Tactic.BVDecide LeanQbe.T FC.Head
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
  have ⟨ha, hb, hta, htb, hsum⟩ := hwf.2.2.2.2.2.2.1 rfl
  have ha_nn := Nat.lt_of_lt_of_le ha hbnd
  have hb_nn := Nat.lt_of_lt_of_le hb hbnd
  obtain ⟨nda, hnda, _, hbva, _⟩ := hInv.nodeDec a ha_nn
  obtain ⟨ndb, hndb, _, hbvb, _⟩ := hInv.nodeDec b hb_nn
  obtain ⟨ea, rfl, _⟩ := hbva hta
  obtain ⟨eb, rfl, _⟩ := hbvb htb
  rw [show opAppend = 17 from rfl, decodeNode_append, hnda, hndb] at hdec; dsimp only at hdec
  rw [dite_eq_left hsum.symm] at hdec; cases hdec
  exact ⟨ha, hb, _, _, hsum.symm, ea, eb, hnda, hndb,
    (outDag_bv_info hInv ha_nn hnda).2.1, (outDag_bv_info hInv hb_nn hndb).2.1, fun _ => rfl⟩

theorem decode_replicate_eq {cfg : RwCfg} {s : RwState} {w a b : Nat}
    {eT : BVExpr w} (hInv : OutDagInv cfg s)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opReplicate w a b 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap opReplicate w a b 0 = some (.bv w eT)) :
    a < s.nn ∧
    ∃ (aw : Nat) (hmul : w = aw * b) (ea : BVExpr aw),
      s.ndMap.get? a = some (.bv aw ea) ∧
      ∀ env, (BVExpr.replicate b ea hmul).eval env = eT.eval env := by
  have ⟨ha, hta, hmul⟩ := hwf.2.2.2.2.2.2.2.1 rfl
  obtain ⟨nda, hnda, _, hbva, _⟩ := hInv.nodeDec a ha
  obtain ⟨ea, rfl, _⟩ := hbva hta
  rw [show opReplicate = 18 from rfl, decodeNode_replicate, hnda] at hdec; dsimp only at hdec
  rw [dite_eq_left hmul.symm] at hdec; cases hdec
  exact ⟨ha, _, hmul.symm, ea, hnda, fun _ => rfl⟩

/-! ## 5. Monotonicity Helpers for `NodeArgsOk`, `readConstNatAux`, & `decodeNode` -/

theorem nodeArgsOk_mono {inBs : List UInt8} {nc nc' bnd bnd' : Nat}
    {nd nd' : List (BitVec 32)} {op w a b c : Nat}
    (hnc : nc ≤ nc') (hbnd : bnd ≤ bnd')
    (hnd : ∀ i < bnd, ∀ d < 5, nd'.getD (5 * i + d) 0#32 = nd.getD (5 * i + d) 0#32)
    (h : NodeArgsOk inBs nc bnd nd op w a b c) :
    NodeArgsOk inBs nc' bnd' nd' op w a b c := by
  have hW : ∀ i < bnd, ∀ d < 5, ndW nd' (5 * i + d) = ndW nd (5 * i + d) := fun i hi d hd => by
    unfold ndW; rw [hnd i hi d hd]
  have hW0 : ∀ i < bnd, ndW nd' (5 * i) = ndW nd (5 * i) := fun i hi => by
    simpa using hW i hi 0 (by decide)
  have hW1 : ∀ i < bnd, ndW nd' (5 * i + 1) = ndW nd (5 * i + 1) := fun i hi =>
    hW i hi 1 (by decide)
  have hlt := fun {x} (hx : x < bnd) => Nat.lt_of_lt_of_le hx hbnd
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  refine ⟨h0, h1,
    fun ho hp => let ⟨ha, hl⟩ := h2 ho hp
      ⟨Nat.le_trans ha hnc, Nat.le_trans hl (Nat.sub_le_sub_right hnc a)⟩,
    fun ho => let ⟨hb, ht⟩ := h3 ho; ⟨hlt hb, by rwa [hW0 b hb]⟩,
    fun ho => let ⟨ha, hb, hta, htb, hwa, hwb⟩ := h4 ho
      ⟨hlt ha, hlt hb, by rwa [hW0 a ha], by rwa [hW0 b hb], by rwa [hW1 a ha], by rwa [hW1 b hb]⟩,
    fun ho => let ⟨ha, hta, hwa⟩ := h5 ho; ⟨hlt ha, by rwa [hW0 a ha], by rwa [hW1 a ha]⟩,
    fun ho => let ⟨ha, hb, hta, htb, hs⟩ := h6 ho
      ⟨hlt ha, hlt hb, by rwa [hW0 a ha], by rwa [hW0 b hb], by rwa [hW1 a ha, hW1 b hb]⟩,
    fun ho => let ⟨ha, hta, hm⟩ := h7 ho; ⟨hlt ha, by rwa [hW0 a ha], by rwa [hW1 a ha]⟩,
    fun ho => let ⟨ha, hb, hta, htb, hwa⟩ := h8 ho
      ⟨hlt ha, hlt hb, by rwa [hW0 a ha], by rwa [hW0 b hb], by rwa [hW1 a ha]⟩,
    h9,
    fun ho => let ⟨ha, hb, hta, htb, hw⟩ := h10 ho
      ⟨hlt ha, hlt hb, by rwa [hW0 a ha], by rwa [hW0 b hb], by rwa [hW1 a ha, hW1 b hb]⟩,
    fun ho => let ⟨ha, hta⟩ := h11 ho; ⟨hlt ha, by rwa [hW0 a ha]⟩, h12,
    fun ho => let ⟨ha, hta⟩ := h13 ho; ⟨hlt ha, by rwa [hW0 a ha]⟩,
    fun ho => let ⟨ha, hb, hta, htb⟩ := h14 ho
      ⟨hlt ha, hlt hb, by rwa [hW0 a ha], by rwa [hW0 b hb]⟩,
    fun ho => let ⟨ha, hb, hc, hta, htb, htc⟩ := h15 ho
      ⟨hlt ha, hlt hb, hlt hc, by rwa [hW0 a ha], by rwa [hW0 b hb], by rwa [hW0 c hc]⟩⟩

private theorem nat_eq_of_ge_lt_succ {a b : Nat} (h1 : b ≤ a) (h2 : a < b + 1) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h2) h1

private theorem op_lt22_cases {op : Nat} (hlt : op < opEq) :
    op = 0 ∨ op = 1 ∨ op = 2 ∨ (opAnd ≤ op ∧ op ≤ opUmod) ∨ (opNot ≤ op ∧ op ≤ opCpop) ∨
    op = 17 ∨ op = 18 ∨ (opShl ≤ op ∧ op ≤ opAshr) := by
  rcases Nat.lt_or_ge op 1 with h1 | h1; · exact .inl (Nat.lt_one_iff.mp h1)
  right; rcases Nat.lt_or_ge op 2 with h2 | h2; · exact .inl (nat_eq_of_ge_lt_succ h1 h2)
  right; rcases Nat.lt_or_ge op 3 with h3 | h3; · exact .inl (nat_eq_of_ge_lt_succ h2 h3)
  right; rcases Nat.lt_or_ge op 10 with h10 | h10; · exact .inl ⟨h3, Nat.le_of_lt_succ h10⟩
  right; rcases Nat.lt_or_ge op 17 with h17 | h17; · exact .inl ⟨h10, Nat.le_of_lt_succ h17⟩
  right; rcases Nat.lt_or_ge op 18 with h18 | h18; · exact .inl (nat_eq_of_ge_lt_succ h17 h18)
  right; rcases Nat.lt_or_ge op 19 with h19 | h19; · exact .inl (nat_eq_of_ge_lt_succ h18 h19)
  right; exact ⟨h19, Nat.le_of_lt_succ hlt⟩

private theorem op_ge22_cases {op : Nat} (hge : opEq ≤ op) (hlt : op < 32) :
    (opEq ≤ op ∧ op ≤ opUlt) ∨ op = 24 ∨ op = 25 ∨ op = 26 ∨
    (opGateAnd ≤ op ∧ op ≤ opGateOr) ∨ op = 31 := by
  rcases Nat.lt_or_ge op 24 with h24 | h24; · exact .inl ⟨hge, Nat.le_of_lt_succ h24⟩
  right; rcases Nat.lt_or_ge op 25 with h25 | h25; · exact .inl (nat_eq_of_ge_lt_succ h24 h25)
  right; rcases Nat.lt_or_ge op 26 with h26 | h26; · exact .inl (nat_eq_of_ge_lt_succ h25 h26)
  right; rcases Nat.lt_or_ge op 27 with h27 | h27; · exact .inl (nat_eq_of_ge_lt_succ h26 h27)
  right; rcases Nat.lt_or_ge op 31 with h31 | h31; · exact .inl ⟨h27, Nat.le_of_lt_succ h31⟩
  right; exact nat_eq_of_ge_lt_succ h31 hlt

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
      | some (.bv lw _), some (.bv rw_ _) =>
        rw [h1, h2] at hdec; dsimp only at hdec
        by_cases hs : w = lw + rw_
        · rw [dite_eq_left hs] at hdec; cases hdec; exact ⟨_, rfl⟩
        · rw [dite_eq_right hs] at hdec; cases hdec
      | none, _ | some (.bool _), _ => rw [h1] at hdec; cases hdec
      | some (.bv _ _), none | some (.bv _ _), some (.bool _) => rw [h1, h2] at hdec; cases hdec
    · rw [decodeNode_replicate] at hdec
      match h1 : nm.get? a with
      | some (.bv ew _) =>
        rw [h1] at hdec; dsimp only at hdec
        by_cases hm : w = ew * b
        · rw [dite_eq_left hm] at hdec; cases hdec; exact ⟨_, rfl⟩
        · rw [dite_eq_right hm] at hdec; cases hdec
      | none | some (.bool _) => rw [h1] at hdec; cases hdec
    · rw [decodeNode_shift _ _ _ h.1 h.2] at hdec
      match h1 : nm.get? a, h2 : nm.get? b with
      | some (.bv lw _), some (.bv _ _) =>
        rw [h1, h2] at hdec; dsimp only at hdec
        by_cases hlw : lw = w
        · rw [dite_eq_left hlw] at hdec; cases hdec; exact ⟨_, rfl⟩
        · rw [dite_eq_right hlw] at hdec; cases hdec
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

section MicroKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem sep_pull2 (A B C : Mem 64 → Prop) : ((A ⋆ B) ⋆ C) = (B ⋆ (A ⋆ C)) := by
  rw [sep_comm A B, sep_assoc]

private theorem bv32_zext64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv32_zext64_mul8 (x : BitVec 32) :
    x.setWidth 64 * 8#64 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv32_zext64_toNat, show (8#64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]

private theorem bv64_mul_eq (x : BitVec 64) (c : Nat) :
    x * BitVec.ofNat 64 c = BitVec.ofNat 64 (c * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mul_comm]

private theorem bv64_mul5_add_mul4 (x : BitVec 64) (d : Nat) :
    (x * 5#64 + BitVec.ofNat 64 d) * 4#64 = BitVec.ofNat 64 (4 * (5 * x.toNat + d)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul,
    show (5#64).toNat = 5 from rfl, show (4#64).toNat = 4 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod, Nat.add_mod_mod,
    Nat.mod_mul_mod, Nat.mul_comm x.toNat 5, Nat.mul_comm _ 4]

private theorem outDag_ok_bounds {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x : Nat} (hx : x < s.nn) : x < s.ok0.length ∧ x < s.ok1.length := by
  rw [hInv.ok0Len, hInv.ok1Len]
  exact ⟨Nat.lt_of_lt_of_le hx hInv.nnLe, Nat.lt_of_lt_of_le hx hInv.nnLe⟩

private theorem outDag_nd_off_lt {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x d : Nat} (hx : x < s.nn) (hd : d < 5) : 5 * x + d < s.outNd.length := by
  have h5 : 5 * x + 5 ≤ 5 * cfg.ndCap := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 5 (Nat.lt_of_lt_of_le hx hInv.nnLe)
  rw [hInv.outNdLen]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _) h5

private theorem store_rwMem_nc {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} (nc' : Nat)
    (hm : (RwMem cfg s ⋆ R) m) :
    storeOk m i64 (cfg.stPtr + BitVec.ofNat 64 88) ∧
      (RwMem cfg { s with nc := nc' } ⋆ R)
        (storeMem m i64 (cfg.stPtr + BitVec.ofNat 64 88) (BitVec.ofNat 64 nc')) := by
  unfold RwMem at hm ⊢; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc] at hm ⊢
  exact store_array (t := i64) (i := 11) (BitVec.ofNat 64 nc') (by decide) (by simp [rwStWords]) hm

private theorem store_rwMem_nn {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} (nn' : Nat)
    (hm : (RwMem cfg s ⋆ R) m) :
    storeOk m i64 (cfg.stPtr + BitVec.ofNat 64 104) ∧
      (RwMem cfg { s with nn := nn' } ⋆ R)
        (storeMem m i64 (cfg.stPtr + BitVec.ofNat 64 104) (BitVec.ofNat 64 nn')) := by
  unfold RwMem at hm ⊢; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc] at hm ⊢
  exact store_array (t := i64) (i := 13) (BitVec.ofNat 64 nn') (by decide) (by simp [rwStWords]) hm

private theorem store_rwMem_cw {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {i : Nat}
    (hm : (RwMem cfg s ⋆ R) m) (hi : i < s.outCw.length) (v : BitVec 32) :
    storeOk m i32 (cfg.outCwPtr + BitVec.ofNat 64 (4 * i)) ∧
      (RwMem cfg { s with outCw := s.outCw.set i v } ⋆ R)
        (storeMem m i32 (cfg.outCwPtr + BitVec.ofNat 64 (4 * i)) v) := by
  unfold RwMem at hm ⊢; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_pull2] at hm ⊢
  exact store_array (t := i32) v (by decide) hi hm

private theorem store_rwMem_nd {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {i : Nat}
    (hm : (RwMem cfg s ⋆ R) m) (hi : i < s.outNd.length) (v : BitVec 32) :
    storeOk m i32 (cfg.outNdPtr + BitVec.ofNat 64 (4 * i)) ∧
      (RwMem cfg { s with outNd := s.outNd.set i v } ⋆ R)
        (storeMem m i32 (cfg.outNdPtr + BitVec.ofNat 64 (4 * i)) v) := by
  unfold RwMem at hm ⊢; rw [sep_assoc, sep_assoc, sep_assoc, sep_pull2] at hm ⊢
  exact store_array (t := i32) v (by decide) hi hm

private theorem store_rwMem_ok0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {i : Nat}
    (hm : (RwMem cfg s ⋆ R) m) (hi : i < s.ok0.length) (v : BitVec 64) :
    storeOk m i64 (cfg.ok0Ptr + BitVec.ofNat 64 (8 * i)) ∧
      (RwMem cfg { s with ok0 := s.ok0.set i v } ⋆ R)
        (storeMem m i64 (cfg.ok0Ptr + BitVec.ofNat 64 (8 * i)) v) := by
  unfold RwMem at hm ⊢; rw [sep_assoc, sep_assoc, sep_pull2] at hm ⊢
  exact store_array (t := i64) v (by decide) hi hm

private theorem store_rwMem_ok1 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {i : Nat}
    (hm : (RwMem cfg s ⋆ R) m) (hi : i < s.ok1.length) (v : BitVec 64) :
    storeOk m i64 (cfg.ok1Ptr + BitVec.ofNat 64 (8 * i)) ∧
      (RwMem cfg { s with ok1 := s.ok1.set i v } ⋆ R)
        (storeMem m i64 (cfg.ok1Ptr + BitVec.ofNat 64 (8 * i)) v) := by
  unfold RwMem at hm ⊢; rw [sep_assoc, sep_pull2] at hm ⊢
  exact store_array (t := i64) v (by decide) hi hm

private theorem store_rwMem_ht {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {i : Nat}
    (hm : (RwMem cfg s ⋆ R) m) (hi : i < s.ht.length) (v : BitVec 32) :
    storeOk m i32 (cfg.htPtr + BitVec.ofNat 64 (4 * i)) ∧
      (RwMem cfg { s with ht := s.ht.set i v } ⋆ R)
        (storeMem m i32 (cfg.htPtr + BitVec.ofNat 64 (4 * i)) v) := by
  unfold RwMem at hm ⊢; rw [sep_pull2] at hm ⊢
  exact store_array (t := i32) v (by decide) hi hm

private theorem wp_ld_st {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} (idx v : BitVec 64)
    {k : Val i64 → Expr Val Cont rs} (hlt : idx.toNat < 16)
    (hv : (rwStWords cfg s)[idx.toNat]'hlt = v) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm idx, .imm 8, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var cfg.stPtr, .var p1.1, ())) fun p2 =>
        .load i64 (.var p2.1) k) m := by
  subst hv; refine head_wp_mul (va := idx) (vb := 8#64) rfl rfl <|
    head_wp_add (va := cfg.stPtr) (vb := idx * 8#64) rfl rfl <| head_wp_load rfl ?_ hk
  unfold RwMem at hm; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc] at hm
  rw [bv64_mul_eq idx 8]; exact loadVal_array (t := i64) (by decide) hlt hm

private theorem wp_ld_ok0_u32 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i64 → Expr Val Cont rs} (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn)
    (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.ok0[x.toNat]'(outDag_ok_bounds hInv hx).1)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 8, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var cfg.ok0Ptr, .var p1.1, ())) fun p2 =>
          .load i64 (.var p2.1) k) m := by
  refine head_wp_zext (va := x) rfl (by decide) <|
    head_wp_mul (va := x.setWidth 64) (vb := 8#64) rfl rfl <|
    head_wp_add (va := cfg.ok0Ptr) (vb := x.setWidth 64 * 8#64) rfl rfl <| head_wp_load rfl ?_ hk
  unfold RwMem at hm; rw [sep_assoc, sep_assoc, sep_pull2] at hm
  rw [bv32_zext64_mul8]; exact loadVal_array (t := i64) (by decide) (outDag_ok_bounds hInv hx).1 hm

private theorem wp_ld_ok1_u32 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i64 → Expr Val Cont rs} (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn)
    (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.ok1[x.toNat]'(outDag_ok_bounds hInv hx).2)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 8, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var cfg.ok1Ptr, .var p1.1, ())) fun p2 =>
          .load i64 (.var p2.1) k) m := by
  refine head_wp_zext (va := x) rfl (by decide) <|
    head_wp_mul (va := x.setWidth 64) (vb := 8#64) rfl rfl <|
    head_wp_add (va := cfg.ok1Ptr) (vb := x.setWidth 64 * 8#64) rfl rfl <| head_wp_load rfl ?_ hk
  unfold RwMem at hm; rw [sep_assoc, sep_pull2] at hm
  rw [bv32_zext64_mul8]; exact loadVal_array (t := i64) (by decide) (outDag_ok_bounds hInv hx).2 hm

private theorem wp_st_ok0_u32 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {v : BitVec 64} {k : Expr Val Cont rs} (hm : (RwMem cfg s ⋆ R) m) (hx : x.toNat < s.ok0.length)
    (hk : ∀ m', (RwMem cfg { s with ok0 := s.ok0.set x.toNat v } ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 8, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var cfg.ok0Ptr, .var p1.1, ())) fun p2 =>
          .store (t := i64) (.var v) (.var p2.1) k) m :=
  head_wp_zext (va := x) rfl (by decide) <|
  head_wp_mul (va := x.setWidth 64) (vb := 8#64) rfl rfl <|
  head_wp_add (va := cfg.ok0Ptr) (vb := x.setWidth 64 * 8#64) rfl rfl <|
  head_wp_store (val := v) rfl (by dsimp only [Arg.val]; rw [bv32_zext64_mul8])
    (store_rwMem_ok0 hm hx v) hk

private theorem wp_st_ok1_u32 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {v : BitVec 64} {k : Expr Val Cont rs} (hm : (RwMem cfg s ⋆ R) m) (hx : x.toNat < s.ok1.length)
    (hk : ∀ m', (RwMem cfg { s with ok1 := s.ok1.set x.toNat v } ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 8, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var cfg.ok1Ptr, .var p1.1, ())) fun p2 =>
          .store (t := i64) (.var v) (.var p2.1) k) m :=
  head_wp_zext (va := x) rfl (by decide) <|
  head_wp_mul (va := x.setWidth 64) (vb := 8#64) rfl rfl <|
  head_wp_add (va := cfg.ok1Ptr) (vb := x.setWidth 64 * 8#64) rfl rfl <|
  head_wp_store (val := v) rfl (by dsimp only [Arg.val]; rw [bv32_zext64_mul8])
    (store_rwMem_ok1 hm hx v) hk

private theorem wp_ld_nd_u64_0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 64}
    {k : Val i32 → Expr Val Cont rs} (hlt : 5 * x.toNat < s.outNd.length)
    (hm : (RwMem cfg s ⋆ R) m) (hk : wp Γ Q X (k (s.outNd[5 * x.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var (x * 5#64), .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p1.1, ())) fun p2 =>
        .load i32 (.var p2.1) k) m := by
  refine head_wp_mul (va := x * 5#64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := cfg.outNdPtr) (vb := x * 5#64 * 4#64) rfl rfl <| head_wp_load rfl ?_ hk
  unfold RwMem at hm; rw [sep_assoc, sep_assoc, sep_assoc, sep_pull2] at hm
  have ha : x * 5#64 * 4#64 = BitVec.ofNat 64 (4 * (5 * x.toNat)) := by
    simpa only [BitVec.add_zero, Nat.add_zero] using bv64_mul5_add_mul4 x 0
  rw [ha]; exact loadVal_array (t := i32) (by decide) hlt hm

private theorem wp_ld_nd_u64_off {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 64}
    (d : Nat) {k : Val i32 → Expr Val Cont rs} (hlt : 5 * x.toNat + d < s.outNd.length)
    (hm : (RwMem cfg s ⋆ R) m) (hk : wp Γ Q X (k (s.outNd[5 * x.toNat + d]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var (x * 5#64), .imm (BitVec.ofNat 64 d), ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
        .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p2.1, ())) fun p3 =>
          .load i32 (.var p3.1) k) m := by
  refine head_wp_add (va := x * 5#64) (vb := BitVec.ofNat 64 d) rfl rfl <|
    head_wp_mul (va := x * 5#64 + BitVec.ofNat 64 d) (vb := 4#64) rfl rfl <|
    head_wp_add (va := cfg.outNdPtr) (vb := (x * 5#64 + BitVec.ofNat 64 d) * 4#64) rfl rfl <|
    head_wp_load rfl ?_ hk
  unfold RwMem at hm; rw [sep_assoc, sep_assoc, sep_assoc, sep_pull2] at hm
  rw [bv64_mul5_add_mul4 x d]; exact loadVal_array (t := i32) (by decide) hlt hm

private theorem wp_st_nd_u64_0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 64}
    {v : BitVec 32} {k : Expr Val Cont rs} (hm : (RwMem cfg s ⋆ R) m)
    (hlt : 5 * x.toNat < s.outNd.length)
    (hk : ∀ m', (RwMem cfg { s with outNd := s.outNd.set (5 * x.toNat) v } ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var (x * 5#64), .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p1.1, ())) fun p2 =>
        .store (t := i32) (.var v) (.var p2.1) k) m := by
  have ha : cfg.outNdPtr + x * 5#64 * 4#64 =
      cfg.outNdPtr + BitVec.ofNat 64 (4 * (5 * x.toNat)) := by
    congr 1; simpa only [BitVec.add_zero, Nat.add_zero] using bv64_mul5_add_mul4 x 0
  exact head_wp_mul (va := x * 5#64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := cfg.outNdPtr) (vb := x * 5#64 * 4#64) rfl rfl <|
    head_wp_store (val := v) rfl ha (store_rwMem_nd hm hlt v) hk

private theorem wp_st_nd_u64_off {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 64}
    (d : Nat) {v : BitVec 32} {k : Expr Val Cont rs} (hm : (RwMem cfg s ⋆ R) m)
    (hlt : 5 * x.toNat + d < s.outNd.length)
    (hk : ∀ m', (RwMem cfg { s with outNd := s.outNd.set (5 * x.toNat + d) v } ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var (x * 5#64), .imm (BitVec.ofNat 64 d), ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
        .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p2.1, ())) fun p3 =>
          .store (t := i32) (.var v) (.var p3.1) k) m :=
  head_wp_add (va := x * 5#64) (vb := BitVec.ofNat 64 d) rfl rfl <|
  head_wp_mul (va := x * 5#64 + BitVec.ofNat 64 d) (vb := 4#64) rfl rfl <|
  head_wp_add (va := cfg.outNdPtr) (vb := (x * 5#64 + BitVec.ofNat 64 d) * 4#64) rfl rfl <|
  head_wp_store (val := v) rfl (by dsimp only [Arg.val]; rw [bv64_mul5_add_mul4 x d])
    (store_rwMem_nd hm hlt v) hk

private theorem wp_join0_eq {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont []), wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m)
    (hentry : ∀ (J : Cont []), J () m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join0 (· = m) (fun J _ hm => hm ▸ hbody J) (fun J hJ => hentry J (hJ m rfl))

private theorem wp_jnz_eq_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va = vb → wp Γ Q X e₁ m) (hf : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| wp_jnz_iff (va = vb) beq_iff_eq ht hf

private theorem wp_jnz_eq_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va = vb → wp Γ Q X e₁ m) (hf : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| wp_jnz_iff (va = vb) beq_iff_eq ht hf

private theorem wp_jnz_ne_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va ≠ vb → wp Γ Q X e₁ m) (hf : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| wp_jnz_iff (va ≠ vb) bne_iff_ne ht fun h => hf (Decidable.not_not.mp h)

private theorem wp_jnz_ult_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hf : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <|
    wp_jnz_decide (va.toNat < vb.toNat) rfl ht fun h => hf (Nat.le_of_not_lt h)

private theorem wp_jnz_ule_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hf : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <|
    wp_jnz_decide (va.toNat ≤ vb.toNat) rfl ht fun h => hf (Nat.lt_of_not_le h)

private theorem wp_jnz_ugt_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hf : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <|
    wp_jnz_decide (vb.toNat < va.toNat) rfl ht fun h => hf (Nat.le_of_not_lt h)

private theorem wp_jnz_ugt_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hf : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <|
    wp_jnz_decide (vb.toNat < va.toNat) rfl ht fun h => hf (Nat.le_of_not_lt h)

private theorem wp_jnz_uge_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hf : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <|
    wp_jnz_decide (vb.toNat ≤ va.toNat) rfl ht fun h => hf (Nat.lt_of_not_le h)

private theorem wp_jnz_uge_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hf : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <|
    wp_jnz_decide (vb.toNat ≤ va.toNat) rfl ht fun h => hf (Nat.lt_of_not_le h)

end MicroKit

/-! ## 6. WP Proofs for the `6` Output DAG Builders -/

public theorem rw_is_const_wp (Γ : Env) (hMask : Γ.Has "rw_mask64" rwMask64Spec) :
    ∀ xs m Q X, rwIsConstSpec xs m Q X → Func.wp Γ rw_is_const_body xs m Q X := by
  rintro ⟨stPtr, idx, w, ⟨⟩⟩ mem Q X ⟨cfg, s, R, rfl, _, hInv, hm, hidx, hQ⟩
  dsimp only [Func.wp, rw_is_const_body]
  refine wp_jnz_ugt_vi (fun _ => head_wp_ret rfl (hQ false fun h => Bool.noConfusion h))
    (fun hw64 => head_wp_call rfl (hMask (w, ()) mem _ X <|
      wp_ld_st 7 cfg.ok0Ptr (by decide) rfl hm <| wp_ld_ok0_u32 hInv hidx hm <|
      wp_ld_st 8 cfg.ok1Ptr (by decide) rfl hm <| wp_ld_ok1_u32 hInv hidx hm <|
      head_wp_or rfl rfl <| head_wp_and rfl rfl <| head_wp_cmp_eq rfl rfl <| head_wp_ret rfl ?_))
  refine hQ _ fun heq => ⟨hw64, ?_⟩
  simp only [Arg.val, beq_iff_eq] at heq
  simpa [list_getElem_eq_getD s.ok0 (outDag_ok_bounds hInv hidx).1 0#64,
    list_getElem_eq_getD s.ok1 (outDag_ok_bounds hInv hidx).2 0#64] using heq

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
  have hlt5 := fun (d : Nat) (hd : d < 5) => hndLen ▸ five_mul_add_lt hroom hd
  have hndNew0 : outNd'.getD (5 * s.nn) 0#32 = op := by
    simp only [outNd']
    rw [list_getD_set_ne (hne0 4 (by decide)), list_getD_set_ne (hne0 3 (by decide)),
      list_getD_set_ne (hne0 2 (by decide)), list_getD_set_ne (hne0 1 (by decide)),
      list_getD_set_eq (by simpa using hlt5 0 (by decide))]
  have hndNew1 : outNd'.getD (5 * s.nn + 1) 0#32 = w := by
    simp only [outNd']
    rw [list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_eq (by simp only [List.length_set]; exact hlt5 1 (by decide))]
  have hndNew2 : outNd'.getD (5 * s.nn + 2) 0#32 = a := by
    simp only [outNd']
    rw [list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_eq (by simp only [List.length_set]; exact hlt5 2 (by decide))]
  have hndNew3 : outNd'.getD (5 * s.nn + 3) 0#32 = b := by
    simp only [outNd']
    rw [list_getD_set_ne (add_ne_add_of_ne (by decide)),
      list_getD_set_eq (by simp only [List.length_set]; exact hlt5 3 (by decide))]
  have hndNew4 : outNd'.getD (5 * s.nn + 4) 0#32 = c := by
    simp only [outNd']
    exact list_getD_set_eq (by simp only [List.length_set]; exact hlt5 4 (by decide))
  have hnmSame : s'.ndMap.get? s.nn = some ndVal := radixTree_get?_insert_same s.ndMap ndVal hnn_u32
  have hnmOld : ∀ i < s.nn, s'.ndMap.get? i = s.ndMap.get? i := fun i hi =>
    radixTree_get?_insert_ne s.ndMap ndVal hnn_u32 (Nat.lt_trans hi hnn_u32) (Nat.ne_of_gt hi)
  have hExt : OutDagExt s s' := ⟨Nat.le_refl _, Nat.le_succ s.nn, fun _ _ => ⟨rfl, rfl⟩,
    fun i hi => ⟨hndEqOld i hi, hnmOld i hi⟩⟩
  have hndEqW0 : ∀ i < s.nn, ndW outNd' (5 * i) = ndW s.outNd (5 * i) := fun i hi => by
    unfold ndW; simpa using congrArg BitVec.toNat (hndEqOld i hi 0 (by decide))
  have hndEqW : ∀ i < s.nn, ∀ d < 5, ndW outNd' (5 * i + d) = ndW s.outNd (5 * i + d) :=
    fun i hi d hd => by unfold ndW; exact congrArg BitVec.toNat (hndEqOld i hi d hd)
  refine ⟨⟨hInv.ncLe, hroom, hInv.outCwLen, by simp [s', outNd', hndLen],
    by simp [s', hInv.ok0Len], by simp [s', hInv.ok1Len], by simp [s', hInv.htLen],
    hInv.cwGet, ?_, ?_⟩, hExt, hnmSame⟩
  · intro i hi; dsimp only [s'] at hi ⊢
    by_cases hlt : i < s.nn
    · rw [hndEqW0 i hlt, hndEqW i hlt 1 (by decide), hndEqW i hlt 2 (by decide),
        hndEqW i hlt 3 (by decide), hndEqW i hlt 4 (by decide)]
      exact nodeArgsOk_mono (Nat.le_refl _) (Nat.le_refl _)
        (fun j hj => hndEqOld j (Nat.lt_trans hj hlt)) (hInv.nodeWf i hlt)
    · obtain rfl : i = s.nn := nat_eq_of_ge_lt_succ (Nat.not_lt.mp hlt) hi
      unfold ndW; rw [hndNew0, hndNew1, hndNew2, hndNew3, hndNew4]
      exact nodeArgsOk_mono (Nat.le_refl _) (Nat.le_refl _) hndEqOld hwf
  · intro i hi; dsimp only [s'] at hi ⊢
    by_cases hlt : i < s.nn
    · obtain ⟨nd, hnd, hdec_i, hbv_i, hbl_i⟩ := hInv.nodeDec i hlt
      refine ⟨nd, by rwa [hnmOld i hlt], ?_, ?_, fun hge => hbl_i (hndEqW0 i hlt ▸ hge)⟩
      · rw [hndEqW0 i hlt, hndEqW i hlt 1 (by decide), hndEqW i hlt 2 (by decide),
          hndEqW i hlt 3 (by decide), hndEqW i hlt 4 (by decide),
          decodeNode_congr (hInv.nodeWf i hlt) (fun _ _ => rfl)
            (fun j hj => hnmOld j (Nat.lt_trans hj hlt))]
        exact hdec_i
      · intro hltOp; rw [hndEqW0 i hlt] at hltOp
        obtain ⟨e, he, hkb⟩ := hbv_i hltOp; rw [hndEqW i hlt 1 (by decide)]
        refine ⟨e, he, fun env => ?_⟩
        rw [list_getD_set_ne (Nat.ne_of_gt hlt), list_getD_set_ne (Nat.ne_of_gt hlt)]; exact hkb env
    · obtain rfl : i = s.nn := nat_eq_of_ge_lt_succ (Nat.not_lt.mp hlt) hi
      have hsort := decodeNode_sort hwf.1 hdec
      have hw0 : ndW outNd' (5 * s.nn) = op.toNat := by unfold ndW; rw [hndNew0]
      have hw1 : ndW outNd' (5 * s.nn + 1) = w.toNat := by unfold ndW; rw [hndNew1]
      refine ⟨ndVal, hnmSame, ?_, ?_, fun hge => hsort.2 (hw0 ▸ hge)⟩
      · unfold ndW; rw [hndNew0, hndNew1, hndNew2, hndNew3, hndNew4,
          decodeNode_congr hwf (fun _ _ => rfl) hnmOld]; exact hdec
      · intro hltOp; obtain ⟨e, he⟩ := hsort.1 (hw0 ▸ hltOp); rw [hw1]
        refine ⟨e, he, fun env => ?_⟩
        rw [list_getD_set_eq (hInv.ok0Len ▸ hroom), list_getD_set_eq (hInv.ok1Len ▸ hroom)]
        exact kb_top _ _

public theorem rw_emit_raw_wp (Γ : Env) :
    ∀ xs m Q X, rwEmitRawSpec xs m Q X → Func.wp Γ rw_emit_raw_body xs m Q X := by
  rintro ⟨stPtr, op, w, a, b, c, ⟨⟩⟩ mem Q X ⟨cfg, s, ndVal, R, rfl, hCfg, hInv, hm, hwf, hdec, hQ⟩
  dsimp only [Func.wp, rw_emit_raw_body]
  have hnn_lt32 : s.nn < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hInv.nnLe (Nat.lt_trans hCfg.ndCapLt (by decide))
  have hnn64 : (BitVec.ofNat 64 s.nn).toNat = s.nn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hnn_lt32 (by decide))]
  have hcap64 : (BitVec.ofNat 64 cfg.ndCap).toNat = cfg.ndCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hCfg.ndCapLt (by decide))]
  refine wp_ld_st 6 cfg.outNdPtr (by decide) rfl hm <|
    wp_ld_st 13 (BitVec.ofNat 64 s.nn) (by decide) rfl hm <|
    wp_ld_st 15 (BitVec.ofNat 64 4095) (by decide) rfl hm <|
    wp_join_state (ts := [i64]) (fun slot : BitVec 64 => (slot, ()))
      (fun slot mJ => mJ = mem ∧ slot.toNat < 4096) ?_ ?_
  · rintro _ slot mJ ⟨rfl, hslot⟩
    rw [Blocks.get_here]
    refine wp_ld_st 14 (BitVec.ofNat 64 cfg.ndCap) (by decide) rfl hm <| wp_jnz_uge_vv
      (fun _ => head_wp_ret rfl (hQ rwErr s mJ hInv (OutDagExt.refl s) hm fun h => (h rfl).elim))
      (fun hroom => ?_)
    rw [hnn64, hcap64] at hroom
    have hnn1_32_lt : s.nn + 1 < 2 ^ 32 :=
      Nat.lt_of_le_of_lt hroom (Nat.lt_trans hCfg.ndCapLt (by decide))
    have hnn1 : BitVec.ofNat 64 s.nn + 1#64 = BitVec.ofNat 64 (s.nn + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hnn64, show (1#64).toNat = 1 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hnn1_32_lt (by decide))]
    have hnn1_32 : (BitVec.ofNat 64 s.nn + 1#64).setWidth 32 = BitVec.ofNat 32 (s.nn + 1) := by
      rw [hnn1]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hnn1_32_lt (by decide)), Nat.mod_eq_of_lt hnn1_32_lt]
    have hnd_lt : ∀ d < 5, 5 * (BitVec.ofNat 64 s.nn).toNat + d < s.outNd.length := fun _ hd => by
      rw [hnn64, hInv.outNdLen]; exact five_mul_add_lt hroom hd
    have hok0_lt : s.nn < s.ok0.length := hInv.ok0Len ▸ hroom
    have hok1_lt : s.nn < s.ok1.length := hInv.ok1Len ▸ hroom
    have hht_lt : slot.toNat < s.ht.length := hInv.htLen ▸ hslot
    let outNd' := ((((s.outNd.set (5 * s.nn) op).set (5 * s.nn + 1) w).set (5 * s.nn + 2) a).set
      (5 * s.nn + 3) b).set (5 * s.nn + 4) c
    let sNew : RwState := {
      nc := s.nc, nn := s.nn + 1, outCw := s.outCw, outNd := outNd',
      ok0 := s.ok0.set s.nn 0#64, ok1 := s.ok1.set s.nn 0#64,
      ht := s.ht.set slot.toNat (BitVec.ofNat 32 (s.nn + 1)),
      cwMap := s.cwMap, ndMap := s.ndMap.insert s.nn ndVal }
    refine head_wp_mul (va := BitVec.ofNat 64 s.nn) (vb := 5#64) rfl rfl <|
      wp_st_nd_u64_0 hm (by simpa using hnd_lt 0 (by decide)) fun m1 hm1 =>
      wp_st_nd_u64_off 1 hm1 (by simp only [List.length_set]; exact hnd_lt 1 (by decide))
        fun m2 hm2 =>
      wp_st_nd_u64_off 2 hm2 (by simp only [List.length_set]; exact hnd_lt 2 (by decide))
        fun m3 hm3 =>
      wp_st_nd_u64_off 3 hm3 (by simp only [List.length_set]; exact hnd_lt 3 (by decide))
        fun m4 hm4 =>
      wp_st_nd_u64_off 4 hm4 (by simp only [List.length_set]; exact hnd_lt 4 (by decide))
        fun m5 hm5 =>
      wp_ld_st 7 cfg.ok0Ptr (by decide) rfl hm5 <|
      head_wp_mul (va := BitVec.ofNat 64 s.nn) (vb := 8#64) rfl rfl <|
      head_wp_add (va := cfg.ok0Ptr) (vb := BitVec.ofNat 64 s.nn * 8#64) rfl rfl <|
      head_wp_store (val := 0#64) rfl (by dsimp only [Arg.val]; rw [bv64_mul_eq _ 8, hnn64])
        (store_rwMem_ok0 hm5 hok0_lt 0#64) fun m6 hm6 =>
      wp_ld_st 8 cfg.ok1Ptr (by decide) rfl hm6 <|
      head_wp_mul (va := BitVec.ofNat 64 s.nn) (vb := 8#64) rfl rfl <|
      head_wp_add (va := cfg.ok1Ptr) (vb := BitVec.ofNat 64 s.nn * 8#64) rfl rfl <|
      head_wp_store (val := 0#64) rfl (by dsimp only [Arg.val]; rw [bv64_mul_eq _ 8, hnn64])
        (store_rwMem_ok1 hm6 hok1_lt 0#64) fun m7 hm7 =>
      head_wp_mul (va := 13#64) (vb := 8#64) rfl rfl <|
      head_wp_add (va := cfg.stPtr) (vb := 13#64 * 8#64) rfl rfl <|
      head_wp_add (va := BitVec.ofNat 64 s.nn) (vb := 1#64) rfl rfl <|
      head_wp_store (val := BitVec.ofNat 64 (s.nn + 1)) (by exact hnn1) rfl
        (store_rwMem_nn (s.nn + 1) hm7) fun m8 hm8 =>
      wp_join0 (fun m9 => (RwMem cfg sNew ⋆ R) m9)
        (fun _ m9 hm9 => by
          rw [Blocks.get_here]
          refine head_wp_trunc (va := BitVec.ofNat 64 s.nn) rfl (by decide) <| head_wp_ret rfl ?_
          obtain ⟨hInv', hExt', hnm'⟩ := outDagInv_append_node hCfg hInv hroom hslot hwf hdec
          have hres : (BitVec.setWidth 32 (BitVec.ofNat 64 s.nn)).toNat = s.nn := by
            rw [BitVec.toNat_setWidth, hnn64, Nat.mod_eq_of_lt hnn_lt32]
          exact hQ _ sNew m9 hInv' hExt' hm9 fun _ =>
            ⟨by dsimp only [Arg.val, sNew]; rw [hres]; exact Nat.lt_succ_self _,
             by dsimp only [Arg.val]; rw [hres]; exact hnm'⟩)
        (fun _ hJ =>
          head_wp_cmp_ugt (va := BitVec.ofNat 64 4095) (vb := 0#64) rfl rfl <|
          wp_jnz_true (by decide) <| wp_ld_st 9 cfg.htPtr (by decide) rfl hm8 <|
          head_wp_mul (va := slot) (vb := 4#64) rfl rfl <|
          head_wp_add (va := cfg.htPtr) (vb := slot * 4#64) rfl rfl <|
          head_wp_add (va := BitVec.ofNat 64 s.nn) (vb := 1#64) rfl rfl <|
          head_wp_trunc (va := BitVec.ofNat 64 s.nn + 1#64) rfl (by decide) <|
          head_wp_store (val := BitVec.ofNat 32 (s.nn + 1)) (by exact hnn1_32)
            (by dsimp only [Arg.val]; rw [bv64_mul_eq slot 4]) (store_rwMem_ht hm8 hht_lt _)
            fun m9 hm9 => head_wp_jump rfl rfl (hJ m9 (by
              unfold RwMem rwStWords at hm9 ⊢; dsimp only [sNew, outNd'] at hm9 ⊢
              simpa only [hnn64] using hm9)))
  · intro J hJ
    let h0 := op.setWidth 64 * 2654435761#64; let h1 := h0 ^^^ w.setWidth 64 * 2246822519#64
    let h2 := h1 ^^^ a.setWidth 64 * 3266489917#64; let h3 := h2 ^^^ b.setWidth 64 * 668265263#64
    let hv := h3 ^^^ c.setWidth 64 * 374761393#64; let slot : BitVec 64 := hv &&& 4095#64
    have hslot_lt : slot.toNat < 4096 := by
      rw [show slot = hv &&& 4095#64 from rfl, BitVec.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hht_lt : slot.toNat < s.ht.length := hInv.htLen ▸ hslot_lt
    have hld_ht : loadVal mem i32 (cfg.htPtr + slot * 4#64) = some (s.ht[slot.toNat]'hht_lt) := by
      unfold RwMem at hm; rw [sep_pull2] at hm
      rw [bv64_mul_eq slot 4]; exact loadVal_array (t := i32) (by decide) hht_lt hm
    refine head_wp_cmp_ugt (va := BitVec.ofNat 64 4095) (vb := 0#64) rfl rfl <|
      wp_jnz_true (by decide) <| head_wp_zext (va := op) rfl (by decide) <|
      head_wp_mul (va := op.setWidth 64) (vb := 2654435761#64) rfl rfl <|
      head_wp_zext (va := w) rfl (by decide) <|
      head_wp_mul (va := w.setWidth 64) (vb := 2246822519#64) rfl rfl <|
      head_wp_xor (va := h0) (vb := w.setWidth 64 * 2246822519#64) rfl rfl <|
      head_wp_zext (va := a) rfl (by decide) <|
      head_wp_mul (va := a.setWidth 64) (vb := 3266489917#64) rfl rfl <|
      head_wp_xor (va := h1) (vb := a.setWidth 64 * 3266489917#64) rfl rfl <|
      head_wp_zext (va := b) rfl (by decide) <|
      head_wp_mul (va := b.setWidth 64) (vb := 668265263#64) rfl rfl <|
      head_wp_xor (va := h2) (vb := b.setWidth 64 * 668265263#64) rfl rfl <|
      head_wp_zext (va := c) rfl (by decide) <|
      head_wp_mul (va := c.setWidth 64) (vb := 374761393#64) rfl rfl <|
      head_wp_xor (va := h3) (vb := c.setWidth 64 * 374761393#64) rfl rfl <|
      head_wp_and (va := hv) (vb := BitVec.ofNat 64 4095) rfl rfl <|
      wp_ld_st 9 cfg.htPtr (by decide) rfl hm <|
      head_wp_mul (va := slot) (vb := 4#64) rfl rfl <|
      head_wp_add (va := cfg.htPtr) (vb := slot * 4#64) rfl rfl <| head_wp_load rfl hld_ht <|
      wp_join0_eq
        (fun _ => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ slot mem ⟨rfl, hslot_lt⟩))
        (fun _ hJ2 => wp_jnz_ugt_vi (fun hent_pos => ?_) (fun _ => head_wp_jump rfl rfl hJ2))
    let ent := s.ht[slot.toNat]'hht_lt
    have hsub : (ent - 1#32).toNat = ent.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using Nat.succ_le_of_lt hent_pos))]
      rfl
    have hidx64 : ((ent - 1#32).setWidth 64).toNat = ent.toNat - 1 := by
      rw [bv32_zext64_toNat, hsub]
    refine head_wp_sub (va := ent) (vb := 1#32) rfl rfl <|
      head_wp_zext (va := ent - 1#32) rfl (by decide) <|
      wp_join0_eq (fun _ => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl hJ2)
        (fun _ hJ3 => wp_jnz_ult_vv (fun hlt => ?_) (fun _ => head_wp_jump rfl rfl hJ3))
    rw [hnn64] at hlt
    have hnd_lt : ∀ d < 5, 5 * ((ent - 1#32).setWidth 64).toNat + d < s.outNd.length :=
      fun _ hd => outDag_nd_off_lt hInv hlt hd
    refine head_wp_mul (va := (ent - 1#32).setWidth 64) (vb := 5#64) rfl rfl <|
      wp_ld_nd_u64_0 (by simpa using hnd_lt 0 (by decide)) hm <| wp_jnz_eq_vv (fun heq0 =>
      wp_ld_nd_u64_off 1 (hnd_lt 1 (by decide)) hm <| wp_jnz_eq_vv (fun heq1 =>
      wp_ld_nd_u64_off 2 (hnd_lt 2 (by decide)) hm <| wp_jnz_eq_vv (fun heq2 =>
      wp_ld_nd_u64_off 3 (hnd_lt 3 (by decide)) hm <| wp_jnz_eq_vv (fun heq3 =>
      wp_ld_nd_u64_off 4 (hnd_lt 4 (by decide)) hm <| wp_jnz_eq_vv (fun heq4 =>
      head_wp_trunc (va := (ent - 1#32).setWidth 64) rfl (by decide) <| head_wp_ret rfl ?_)
        (fun _ => head_wp_jump rfl rfl hJ3))
        (fun _ => head_wp_jump rfl rfl hJ3))
        (fun _ => head_wp_jump rfl rfl hJ3))
        (fun _ => head_wp_jump rfl rfl hJ3))
        (fun _ => head_wp_jump rfl rfl hJ3)
    obtain ⟨nd', hnd', hdec', _, _⟩ := hInv.nodeDec _ hlt
    rw [ndW_eq_of_getElem heq0, ndW_eq_of_getElem heq1, ndW_eq_of_getElem heq2,
      ndW_eq_of_getElem heq3, ndW_eq_of_getElem heq4, hdec] at hdec'
    cases hdec'
    have htr : (((ent - 1#32).setWidth 64).setWidth 32).toNat =
        ((ent - 1#32).setWidth 64).toNat := by
      rw [BitVec.toNat_setWidth, hidx64, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        ent.isLt)]
    exact hQ _ s mem hInv (OutDagExt.refl s) hm fun _ =>
      ⟨by dsimp only [Arg.val]; rw [htr]; exact hlt,
       by dsimp only [Arg.val]; rw [htr]; exact hnd'⟩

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
  have hcwLen := hInv.outCwLen
  have hnw_cases : nw = 0 ∨ nw = 1 ∨ nw = 2 := nat_le2_cases (div32_add31_le2 hw)
  have hnc_u32 : s.nc < u32Bound :=
    Nat.lt_of_le_of_lt hInv.ncLe (Nat.lt_trans hCfg.cwCapLt (by decide))
  have hnc1_u32 : s.nc + 1 < u32Bound :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hInv.ncLe hCfg.cwCapLt) 1) (by decide)
  have hlo_toNat : lo.toNat = v.toNat % 2 ^ 32 := by
    simp only [lo, BitVec.toNat_setWidth, BitVec.toNat_and,
      show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]
  have hhi_toNat : hi.toNat = v.toNat / 2 ^ 32 := by
    simp only [hi, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (show v.toNat < 2 ^ 32 * 2 ^ 32 from v.isLt))
  have hcwOld : ∀ j < s.nc,
      outCw'.getD j 0#32 = s.outCw.getD j 0#32 ∧ cwMap'.get? j = s.cwMap.get? j := fun j hj => by
    have hj_u32 : j < u32Bound := Nat.lt_trans hj hnc_u32
    rcases hnw_cases with h0 | h1 | h2
    · simp [outCw', cwMap', h0]
    · simp only [outCw', cwMap', h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      exact ⟨list_getD_set_ne (Nat.ne_of_gt hj),
        radixTree_get?_insert_ne _ _ hnc_u32 hj_u32 (Nat.ne_of_gt hj)⟩
    · simp only [outCw', cwMap', h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
        ↓reduceIte]
      exact ⟨by rw [list_getD_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hj)),
          list_getD_set_ne (Nat.ne_of_gt hj)],
        by rw [radixTree_get?_insert_ne _ _ hnc1_u32 hj_u32 (Nat.ne_of_gt (Nat.lt_succ_of_lt hj)),
          radixTree_get?_insert_ne _ _ hnc_u32 hj_u32 (Nat.ne_of_gt hj)]⟩
  have hcwLen' : outCw'.length = cfg.cwCap := by
    rcases hnw_cases with h | h | h <;> simp [outCw', h, hcwLen]
  have hcwGet' : ∀ j < s.nc + nw, cwMap'.get? j = some (outCw'.getD j 0#32).toNat := fun j hj => by
    by_cases hlt : j < s.nc
    · rw [(hcwOld j hlt).1, (hcwOld j hlt).2]; exact hInv.cwGet j hlt
    · rcases hnw_cases with h0 | h1 | h2
      · rw [h0, Nat.add_zero] at hj; exact absurd hj hlt
      · obtain rfl : j = s.nc := nat_eq_of_ge_lt_succ (Nat.not_lt.mp hlt) (h1 ▸ hj)
        simp only [outCw', cwMap', h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        have hnc_lt : s.nc < s.outCw.length :=
          hcwLen ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
            (show s.nc + 1 ≤ cfg.cwCap by rw [← h1]; exact hroom)
        rw [radixTree_get?_insert_same _ _ hnc_u32, list_getD_set_eq hnc_lt]
      · simp only [outCw', cwMap', h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
          ↓reduceIte]
        have hnc1_lt : s.nc + 1 < cfg.cwCap :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) (h2 ▸ hroom)
        by_cases hj1 : j = s.nc + 1
        · subst hj1
          rw [radixTree_get?_insert_same _ _ hnc1_u32,
            list_getD_set_eq (by rw [List.length_set, hcwLen]; exact hnc1_lt)]
        · obtain rfl : j = s.nc := nat_eq_of_ge_lt_succ (Nat.not_lt.mp hlt)
            (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (show j < s.nc + 2 by rw [← h2]; exact hj)) hj1)
          have hnc_lt : s.nc < s.outCw.length := hcwLen ▸ Nat.lt_trans (Nat.lt_succ_self _) hnc1_lt
          rw [radixTree_get?_insert_ne _ _ hnc1_u32 hnc_u32 (Nat.succ_ne_self _),
            radixTree_get?_insert_same _ _ hnc_u32,
            list_getD_set_ne (Nat.succ_ne_self _), list_getD_set_eq hnc_lt]
  have hExt : OutDagExt s s' :=
    ⟨Nat.le_add_right s.nc nw, Nat.le_refl _, hcwOld, fun _ _ => ⟨fun _ _ => rfl, rfl⟩⟩
  have hInv' : OutDagInv cfg s' := ⟨hroom, hInv.nnLe, hcwLen', hInv.outNdLen, hInv.ok0Len,
    hInv.ok1Len, hInv.htLen, hcwGet',
    fun i hi => nodeArgsOk_mono (Nat.le_add_right s.nc nw) (Nat.le_refl _) (fun _ _ _ _ => rfl)
      (hInv.nodeWf i hi),
    fun i hi => let ⟨nd, hnd, hdec_i, hbv_i, hbl_i⟩ := hInv.nodeDec i hi
      ⟨nd, hnd, by
        change decodeNode cfg.vars cwMap' s.ndMap _ _ _ _ _ = some nd
        rwa [decodeNode_congr (hInv.nodeWf i hi) (fun j hj => (hcwOld j hj).2) (fun _ _ => rfl)],
       hbv_i, hbl_i⟩⟩
  have hwfC : NodeArgsOk cfg.inBs s'.nc s'.nn s'.outNd opConst w s.nc 0 0 :=
    nodeArgsOk_const fun _ => ⟨Nat.le_add_right _ _, by
      dsimp only [s', nw]; rw [Nat.add_sub_cancel_left]; exact Nat.le_refl _⟩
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
          exact absurd h0 (Nat.ne_of_gt (Nat.div_pos
            (by rw [Nat.add_assoc]; exact Nat.le_add_left 32 k) (by decide)))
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
      rw [hhi_toNat, hlo_toNat, show u32Bound = 2 ^ 32 from rfl, Nat.mul_comm, Nat.div_add_mod]
  exact ⟨hInv', hExt, hwfC, hdecC⟩

private theorem outDagInv_set_kb {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {idx w : Nat} {e : BVExpr w} (hidx : idx < s.nn) (hget : s.ndMap.get? idx = some (.bv w e))
    {k0 k1 : BitVec 64} (hkb : ∀ env, KnownBitsSound w k0 k1 (e.eval env)) :
    let s' : RwState := { s with ok0 := s.ok0.set idx k0, ok1 := s.ok1.set idx k1 }
    OutDagInv cfg s' ∧ OutDagExt s s' := by
  intro s'
  refine ⟨⟨hInv.ncLe, hInv.nnLe, hInv.outCwLen, hInv.outNdLen, by simp [s', hInv.ok0Len],
    by simp [s', hInv.ok1Len], hInv.htLen, hInv.cwGet, hInv.nodeWf, fun i hi => ?_⟩,
    ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨fun _ _ => rfl, rfl⟩⟩⟩
  obtain ⟨nd, hnd, hdec, hbv, hbl⟩ := hInv.nodeDec i hi
  refine ⟨nd, hnd, hdec, fun hltOp => ?_, hbl⟩
  obtain ⟨ei, hei, hkbi⟩ := hbv hltOp; refine ⟨ei, hei, fun env => ?_⟩
  by_cases hEq : i = idx
  · subst hEq; rw [hget] at hnd; cases hnd; cases hei; dsimp only [s']
    rw [list_getD_set_eq (outDag_ok_bounds hInv hidx).1,
      list_getD_set_eq (outDag_ok_bounds hInv hidx).2]; exact hkb env
  · dsimp only [s']; rw [list_getD_set_ne (Ne.symm hEq), list_getD_set_ne (Ne.symm hEq)]
    exact hkbi env

private theorem emit_const64_arith (w : BitVec 32) (hw64 : w.toNat ≤ 64)
    {nc cap : Nat} (hnc : nc ≤ cap) (hcap : cap < 0x0FFFFFFF) :
    ((w.setWidth 64 + 31#64) >>> (5 : Nat)).toNat = (w.toNat + 31) / 32 ∧
    (BitVec.ofNat 64 nc).toNat = nc ∧
    (BitVec.ofNat 64 nc + ((w.setWidth 64 + 31#64) >>> (5 : Nat))).toNat =
      nc + (w.toNat + 31) / 32 ∧
    (BitVec.setWidth 32 (BitVec.ofNat 64 nc)).toNat = nc ∧
    (BitVec.ofNat 64 nc + 1#64).toNat = nc + 1 := by
  have hnc_lt : nc < 0x0FFFFFFF := Nat.lt_of_le_of_lt hnc hcap
  have hnw_le2 : (w.toNat + 31) / 32 ≤ 2 := div32_add31_le2 hw64
  have hnw64 : ((w.setWidth 64 + 31#64) >>> (5 : Nat)).toNat = (w.toNat + 31) / 32 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_setWidth,
      show (31#64).toNat = 31 from rfl, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hw64 (by decide) : w.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hw64 31) (by decide) :
        w.toNat + 31 < 2 ^ 64)]
  have hnc64 : (BitVec.ofNat 64 nc).toNat = nc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hnc_lt (by decide))]
  have hnc_add : (BitVec.ofNat 64 nc + ((w.setWidth 64 + 31#64) >>> (5 : Nat))).toNat =
      nc + (w.toNat + 31) / 32 := by
    rw [BitVec.toNat_add, hnc64, hnw64, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt hnc_lt) hnw_le2) (by decide))]
  have hnc32 : (BitVec.setWidth 32 (BitVec.ofNat 64 nc)).toNat = nc := by
    rw [BitVec.toNat_setWidth, hnc64, Nat.mod_eq_of_lt (Nat.lt_trans hnc_lt (by decide))]
  have hcw1_eq : (BitVec.ofNat 64 nc + 1#64).toNat = nc + 1 := by
    rw [BitVec.toNat_add, hnc64, show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hnc_lt 1) (by decide))]
  exact ⟨hnw64, hnc64, hnc_add, hnc32, hcw1_eq⟩

public theorem rw_emit_const64_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwEmitConst64Spec xs m Q X → Func.wp Γ rw_emit_const64_body xs m Q X := by
  rintro ⟨stPtr, w, val, ⟨⟩⟩ mem Q X ⟨cfg, s, R, rfl, hCfg, hInv, hm, hQ⟩
  dsimp only [Func.wp, rw_emit_const64_body]
  refine wp_jnz_ugt_vi
    (fun _ => head_wp_ret rfl (hQ rwErr s mem hInv (OutDagExt.refl s) hm fun h => (h rfl).elim))
    (fun hw64 => head_wp_call rfl (hMask (w, ()) mem _ X ?_))
  let m0 := mask64 w.toNat
  let v := val &&& m0
  let nw := (w.toNat + 31) / 32
  let lo : BitVec 32 := (v &&& 0xFFFFFFFF#64).setWidth 32
  let hi : BitVec 32 := (v >>> (32 : Nat)).setWidth 32
  obtain ⟨hnw64, hnc64, hnc_add, hnc32, hcw1_eq⟩ := emit_const64_arith w hw64 hInv.ncLe hCfg.cwCapLt
  have hcap64 : (BitVec.ofNat 64 cfg.cwCap).toNat = cfg.cwCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hCfg.cwCapLt (by decide))]
  refine head_wp_and (va := val) (vb := m0) rfl rfl <|
    head_wp_zext (va := w) rfl (by decide) <|
    head_wp_add (va := w.setWidth 64) (vb := 31#64) rfl rfl <|
    head_wp_sext_lit (v := 5#64) (by decide) (by decide) <|
    head_wp_lshr_imm (va := w.setWidth 64 + 31#64) (c := 5) rfl (by decide) <|
    wp_ld_st 11 (BitVec.ofNat 64 s.nc) (by decide) rfl hm <|
    head_wp_add (va := BitVec.ofNat 64 s.nc)
      (vb := (w.setWidth 64 + 31#64) >>> (5 : Nat)) rfl rfl <|
    wp_ld_st 12 (BitVec.ofNat 64 cfg.cwCap) (by decide) rfl hm <| wp_jnz_ugt_vv
      (fun _ => head_wp_ret rfl (hQ rwErr s mem hInv (OutDagExt.refl s) hm fun h => (h rfl).elim))
      (fun hroom => ?_)
  rw [hnc_add, hcap64] at hroom
  let outCw1 := if nw = 0 then s.outCw else s.outCw.set s.nc lo
  let outCw2 :=
    if nw = 0 then s.outCw else if nw = 1 then s.outCw.set s.nc lo
    else (s.outCw.set s.nc lo).set (s.nc + 1) hi
  let cwMap2 :=
    if nw = 0 then s.cwMap else if nw = 1 then s.cwMap.insert s.nc lo.toNat
    else (s.cwMap.insert s.nc lo.toNat).insert (s.nc + 1) hi.toNat
  let s01 : RwState := { s with outCw := outCw1 }
  let s02 : RwState := { s with outCw := outCw2 }
  let s1 : RwState := { s with nc := s.nc + nw, outCw := outCw2, cwMap := cwMap2 }
  have hnc_bv : BitVec.ofNat 64 s.nc + ((w.setWidth 64 + 31#64) >>> (5 : Nat)) =
      BitVec.ofNat 64 (s.nc + nw) := by
    apply BitVec.eq_of_toNat_eq; rw [hnc_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hroom (Nat.lt_trans hCfg.cwCapLt (by decide)))]
  refine wp_ld_st 5 cfg.outCwPtr (by decide) rfl hm <|
    wp_join0 (fun m1 => (RwMem cfg s01 ⋆ R) m1) ?_ ?_
  · intro _ m1 hm1
    rw [Blocks.get_here]
    refine wp_join0 (fun m2 => (RwMem cfg s02 ⋆ R) m2) ?_ ?_
    · intro _ m2 hm2
      rw [Blocks.get_here]
      refine head_wp_mul (va := 11#64) (vb := 8#64) rfl rfl <|
        head_wp_add (va := cfg.stPtr) (vb := 11#64 * 8#64) rfl rfl <|
        head_wp_add (va := BitVec.ofNat 64 s.nc)
          (vb := (w.setWidth 64 + 31#64) >>> (5 : Nat)) rfl rfl <|
        head_wp_store (val := BitVec.ofNat 64 (s.nc + nw)) (by exact hnc_bv) rfl
          (store_rwMem_nc (s.nc + nw) hm2) fun m3 hm3 =>
        head_wp_trunc (va := BitVec.ofNat 64 s.nc) rfl (by decide) <| head_wp_call rfl ?_
      obtain ⟨hInv1, hExt1, hwf1, hdec1⟩ := outDagInv_push_cw hCfg hInv hw64 v hroom
      refine hRaw (cfg.stPtr, 1#32, w, (BitVec.ofNat 64 s.nc).setWidth 32, 0#32, 0#32, ()) m3 _ X
        ⟨cfg, s1, .bv w.toNat (.const (BitVec.ofNat w.toNat v.toNat)), R, rfl, hCfg, hInv1, hm3,
          by rw [hnc32]; exact hwf1, by rw [hnc32]; exact hdec1, ?_⟩
      intro idx s2 m4 hInv2 hExt2 hm4 hres2
      refine wp_jnz_eq_vi (fun _ => head_wp_ret rfl (hQ rwErr s2 m4 hInv2 (hExt1.trans hExt2) hm4
        fun h => (h rfl).elim)) (fun hne => ?_)
      obtain ⟨hidx_lt, hidx_get⟩ := hres2 hne
      have hkb_c : ∀ env, KnownBitsSound w.toNat (~~~v &&& m0) v
          ((BVExpr.const (BitVec.ofNat w.toNat v.toNat)).eval env) := fun env => by
        have hcm : (~~~(val &&& m0) &&& m0) = (~~~val &&& m0) := by
          apply BitVec.eq_of_getElem_eq; intro i _hi
          simp only [BitVec.getElem_and, BitVec.getElem_not]
          cases val[i] <;> cases m0[i] <;> rfl
        have hv_eq : (BVExpr.const (BitVec.ofNat w.toNat v.toNat)).eval env =
            BitVec.ofNat w.toNat val.toNat := by
          simp only [BVExpr.eval, v, m0]; exact ofNat_and_mask64 hw64 val
        rw [hv_eq, hcm]; exact kb_const val
      have hok0_lt2 : idx.toNat < s2.ok0.length := (outDag_ok_bounds hInv2 hidx_lt).1
      have hok1_lt2 : idx.toNat < s2.ok1.length := (outDag_ok_bounds hInv2 hidx_lt).2
      refine wp_ld_st 7 cfg.ok0Ptr (by decide) rfl hm4 <|
        head_wp_zext (va := idx) rfl (by decide) <|
        head_wp_mul (va := idx.setWidth 64) (vb := 8#64) rfl rfl <|
        head_wp_add (va := cfg.ok0Ptr) (vb := idx.setWidth 64 * 8#64) rfl rfl <|
        head_wp_not_bits (va := v) rfl <| head_wp_and (va := ~~~v) (vb := m0) rfl rfl <|
        head_wp_store (val := ~~~v &&& m0) rfl (by dsimp only [Arg.val]; rw [bv32_zext64_mul8])
          (store_rwMem_ok0 hm4 hok0_lt2 (~~~v &&& m0)) fun m5 hm5 =>
        wp_ld_st 8 cfg.ok1Ptr (by decide) rfl hm5 <|
        wp_st_ok1_u32 hm5 hok1_lt2 fun m6 hm6 => head_wp_ret rfl ?_
      obtain ⟨hInv3, hExt3⟩ := outDagInv_set_kb hInv2 hidx_lt hidx_get hkb_c
      exact hQ idx _ m6 hInv3 ((hExt1.trans hExt2).trans hExt3) hm6 fun _ =>
        ⟨hw64, hidx_lt, .const (BitVec.ofNat w.toNat v.toNat), hidx_get, fun _ => by
          simp only [BVExpr.eval, v, m0]; exact ofNat_and_mask64 hw64 val⟩
    · intro _ hJ2
      refine wp_jnz_uge_vi (fun hge2 => ?_) (fun hlt2 => head_wp_jump rfl rfl (hJ2 m1 ?_))
      · rw [hnw64] at hge2
        have hnw2 : nw = 2 := Nat.le_antisymm (div32_add31_le2 hw64) hge2
        have hnc1_lt : s.nc + 1 < s01.outCw.length := by
          dsimp only [s01, outCw1]; rw [ite_eq_right (by rw [hnw2]; decide), List.length_set,
            hInv.outCwLen]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) (hnw2 ▸ hroom)
        refine head_wp_add (va := BitVec.ofNat 64 s.nc) (vb := 1#64) rfl rfl <|
          head_wp_mul (va := BitVec.ofNat 64 s.nc + 1#64) (vb := 4#64) rfl rfl <|
          head_wp_add (va := cfg.outCwPtr) (vb := (BitVec.ofNat 64 s.nc + 1#64) * 4#64) rfl rfl <|
          head_wp_sext_lit (v := 32#64) (by decide) (by decide) <|
          head_wp_lshr_imm (va := v) (c := 32) rfl (by decide) <|
          head_wp_trunc (va := v >>> (32 : Nat)) rfl (by decide) <|
          head_wp_store (val := hi) rfl (by dsimp only [Arg.val]; rw [bv64_mul_eq _ 4, hcw1_eq])
            (store_rwMem_cw hm1 hnc1_lt hi) fun m2 hm2 => head_wp_jump rfl rfl (hJ2 m2 ?_)
        simpa only [s02, s01, outCw2, outCw1, hnw2, show (2 : Nat) ≠ 0 by decide,
          show (2 : Nat) ≠ 1 by decide, ↓reduceIte] using hm2
      · rw [hnw64] at hlt2
        rcases Nat.lt_or_ge nw 1 with h0 | h1
        · have hnw0 : nw = 0 := Nat.lt_one_iff.mp h0
          simpa only [s02, s01, outCw2, outCw1, hnw0, ↓reduceIte] using hm1
        · have hnw1 : nw = 1 := nat_eq_of_ge_lt_succ h1 hlt2
          simpa only [s02, s01, outCw2, outCw1, hnw1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
            using hm1
  · intro _ hJ1
    refine wp_jnz_uge_vi (fun hge1 => ?_) (fun hlt1 => head_wp_jump rfl rfl (hJ1 mem ?_))
    · rw [hnw64] at hge1
      have hnw1 : nw ≠ 0 := Nat.ne_of_gt hge1
      have hnc_lt : s.nc < s.outCw.length := by
        rw [hInv.outCwLen]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hge1 s.nc) hroom
      refine head_wp_mul (va := BitVec.ofNat 64 s.nc) (vb := 4#64) rfl rfl <|
        head_wp_add (va := cfg.outCwPtr) (vb := BitVec.ofNat 64 s.nc * 4#64) rfl rfl <|
        head_wp_and (va := v) (vb := 0xFFFFFFFF#64) rfl rfl <|
        head_wp_trunc (va := v &&& 0xFFFFFFFF#64) rfl (by decide) <|
        head_wp_store (val := lo) rfl (by dsimp only [Arg.val]; rw [bv64_mul_eq _ 4, hnc64])
          (store_rwMem_cw hm hnc_lt lo) fun m1 hm1 => head_wp_jump rfl rfl (hJ1 m1 ?_)
      simpa only [s01, outCw1, hnw1, ↓reduceIte] using hm1
    · rw [hnw64] at hlt1
      have hnw0 : nw = 0 := Nat.lt_one_iff.mp hlt1
      simpa only [s01, outCw1, hnw0, ↓reduceIte] using hm

public theorem rw_emit_bconst_wp (Γ : Env)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwEmitBconstSpec xs m Q X → Func.wp Γ rw_emit_bconst_body xs m Q X := by
  rintro ⟨stPtr, bv, ⟨⟩⟩ mem Q X ⟨cfg, s, R, rfl, hCfg, hInv, hm, hQ⟩
  dsimp only [Func.wp, rw_emit_bconst_body]
  have hbit_lt : (bv &&& 1#32).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#32).toNat = 1 from rfl]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opBConst 1 (bv &&& 1#32).toNat 0 0 :=
    nodeArgsOk_bconst hbit_lt
  have hdec : decodeNode cfg.vars s.cwMap s.ndMap opBConst 1 (bv &&& 1#32).toNat 0 0 =
      some (.bool (.const (Nat.beq (bv &&& 1#32).toNat 1))) := by
    rw [show opBConst = 25 from rfl, decodeNode_bconst, Nat.blt_eq.mpr hbit_lt]; rfl
  refine head_wp_and (va := bv) (vb := 1#32) rfl rfl <|
    head_wp_call rfl (hRaw (cfg.stPtr, 25#32, 1#32, bv &&& 1#32, 0#32, 0#32, ()) mem _ X
      ⟨cfg, s, .bool (.const (Nat.beq (bv &&& 1#32).toNat 1)), R, rfl, hCfg, hInv, hm,
        hwf, hdec, fun res s' m' hInv' hExt' hm' hres => head_wp_ret rfl ?_⟩)
  refine hQ res s' m' hInv' hExt' hm' fun hne => ?_
  obtain ⟨hlt, hget⟩ := hres hne
  refine ⟨hlt, .const (Nat.beq (bv &&& 1#32).toNat 1), hget, fun _ => ?_⟩
  simp only [BVLogicalExpr.eval]
  by_cases h1 : (bv &&& 1#32).toNat = 1
  · have hne0 : bv &&& 1#32 ≠ 0#32 := fun hz => by
      have := congrArg BitVec.toNat hz; rw [h1] at this; cases this
    simp [h1, bne_iff_ne, hne0]
  · have h0 : (bv &&& 1#32).toNat = 0 :=
      Nat.lt_one_iff.mp (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hbit_lt) h1)
    have hz : bv &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq h0
    rw [h0, hz]; rfl

public theorem rw_finish_bv_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec) :
    ∀ xs m Q X, rwFinishBvSpec xs m Q X → Func.wp Γ rw_finish_bv_body xs m Q X := by
  rintro ⟨stPtr, idx, w, k0, k1, ⟨⟩⟩ mem Q X ⟨cfg, s, R, rfl, hCfg, hInv, hm, hpre, hQ⟩
  dsimp only [Func.wp, rw_finish_bv_body]
  refine wp_jnz_eq_vi
    (fun _ => head_wp_ret rfl (hQ rwErr s mem hInv (OutDagExt.refl s) hm fun h => (h rfl).elim))
    (fun hneErr => ?_)
  obtain ⟨hidx_lt, e0, he0_get, hkb_in⟩ := hpre hneErr
  refine wp_join0 (fun mJ => ∃ s', OutDagInv cfg s' ∧ OutDagExt s s' ∧ (RwMem cfg s' ⋆ R) mJ ∧
      s'.ndMap.get? idx.toNat = some (.bv w.toNat e0))
    (fun _ mJ ⟨s', hInv', hExt', hm', hget'⟩ => by
      rw [Blocks.get_here]
      exact head_wp_ret rfl (hQ idx s' mJ hInv' hExt' hm' fun _ =>
        ⟨hneErr, Nat.lt_of_lt_of_le hidx_lt hExt'.nnLe, e0, e0, he0_get, hget', fun _ => rfl⟩))
    (fun _ hJ => wp_jnz_ule_vi (fun hw64 => ?_)
      (fun _ => head_wp_jump rfl rfl (hJ mem ⟨s, hInv, OutDagExt.refl s, hm, he0_get⟩)))
  have hok0_lt := (outDag_ok_bounds hInv hidx_lt).1
  have hok1_lt := (outDag_ok_bounds hInv hidx_lt).2
  have ⟨_, _, hkb_old⟩ := outDag_bv_info hInv hidx_lt he0_get
  let m0 := mask64 w.toNat
  let z := (s.ok0[idx.toNat]'hok0_lt ||| k0) &&& m0
  let o := (s.ok1[idx.toNat]'hok1_lt ||| k1) &&& m0
  have hkb_z : ∀ env, KnownBitsSound w.toNat z o (e0.eval env) := fun env => by
    have h := kb_join_sound (hkb_old env) (hkb_in env)
    rwa [← list_getElem_eq_getD s.ok0 hok0_lt 0#64, ← list_getElem_eq_getD s.ok1 hok1_lt 0#64] at h
  refine head_wp_call rfl (hMask (w, ()) mem _ X <|
    wp_ld_st 7 cfg.ok0Ptr (by decide) rfl hm <| wp_ld_st 8 cfg.ok1Ptr (by decide) rfl hm <|
    wp_ld_ok0_u32 hInv hidx_lt hm <|
    head_wp_or (va := s.ok0[idx.toNat]'hok0_lt) (vb := k0) rfl rfl <|
    head_wp_and (va := s.ok0[idx.toNat]'hok0_lt ||| k0) (vb := m0) rfl rfl <|
    wp_ld_ok1_u32 hInv hidx_lt hm <|
    head_wp_or (va := s.ok1[idx.toNat]'hok1_lt) (vb := k1) rfl rfl <|
    head_wp_and (va := s.ok1[idx.toNat]'hok1_lt ||| k1) (vb := m0) rfl rfl <|
    head_wp_or (va := z) (vb := o) rfl rfl <|
    head_wp_and (va := z ||| o) (vb := m0) rfl rfl <| wp_jnz_eq_vv (fun hfull => ?_) (fun _ => ?_))
  · refine head_wp_call rfl (hConst (cfg.stPtr, w, o, ()) mem _ X
      ⟨cfg, s, R, rfl, hCfg, hInv, hm, fun res s' m' hInv' hExt' hm' hres => head_wp_ret rfl ?_⟩)
    refine hQ res s' m' hInv' hExt' hm' fun hne => ?_
    obtain ⟨_, hlt', e', he'_get, he'_eval⟩ := hres hne
    refine ⟨hneErr, hlt', e0, e', he0_get, he'_get, fun env => ?_⟩
    rw [he'_eval env]; exact (kb_is_const hw64 (hkb_z env) hfull).symm
  · refine wp_st_ok0_u32 hm hok0_lt fun m1 hm1 =>
      wp_st_ok1_u32 hm1 hok1_lt fun m2 hm2 => head_wp_jump rfl rfl ?_
    obtain ⟨hInv', hExt'⟩ := outDagInv_set_kb hInv hidx_lt he0_get hkb_z
    exact hJ m2 ⟨_, hInv', hExt', hm2, he0_get⟩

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

private theorem rw_is_neg_of_arm_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {cfg : RwCfg} {s : RwState} {cand other x w : BitVec 32}
    {eu ecand eother ex : BVExpr w.toNat} {R : Mem 64 → Prop} {mem : Mem 64}
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s) (hm : (RwMem cfg s ⋆ R) mem)
    (hw64 : w.toNat ≤ 64) (hcand : cand.toNat < s.nn) (hother : other.toNat < s.nn)
    (hgcand : s.ndMap.get? cand.toNat = some (.bv w.toNat ecand))
    (hgother : s.ndMap.get? other.toNat = some (.bv w.toNat eother))
    (hgx : s.ndMap.get? x.toNat = some (.bv w.toNat ex))
    (hsum : ∀ env, eu.eval env = eother.eval env + ecand.eval env)
    (hQ : ∀ b : Bool, (b = true → w.toNat ≤ 64 ∧ ∀ env, eu.eval env = -(ex.eval env)) →
      Q (b, ()) mem) (kFalse : Expr Val Cont [Ty.bool]) (hFail : wp Γ Q X kFalse mem) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var other, ())) fun x0 =>
      .let_ (Op.mk (.mul i64) (.var x0.1, .imm 5, ())) fun x1 =>
      .let_ (Op.mk (.mul i64) (.var x1.1, .imm 4, ())) fun x2 =>
      .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var x2.1, ())) fun x3 =>
      .load i32 (.var x3.1) fun l0 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var l0, .imm 10, ())) fun c0 => .jnz (.var c0.1)
        (.let_ (Op.mk (.zext 32 64) (.var other, ())) fun y0 =>
         .let_ (Op.mk (.mul i64) (.var y0.1, .imm 5, ())) fun y1 =>
         .let_ (Op.mk (.add i64) (.var y1.1, .imm 2, ())) fun y2 =>
         .let_ (Op.mk (.mul i64) (.var y2.1, .imm 4, ())) fun y3 =>
         .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var y3.1, ())) fun y4 =>
         .load i32 (.var y4.1) fun l1 =>
         .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var l1, .var x, ())) fun c1 => .jnz (.var c1.1)
           (.call (as := [i64, i32, i32]) (bs := [.bool]) "rw_is_const"
             (.var cfg.stPtr, .var cand, .var w, ()) fun r => .jnz (.var r.1)
             (.let_ (Op.mk (.zext 32 64) (.var cand, ())) fun z0 =>
              .let_ (Op.mk (.mul i64) (.var z0.1, .imm 8, ())) fun z1 =>
              .let_ (Op.mk (.add i64) (.var cfg.ok1Ptr, .var z1.1, ())) fun z2 =>
              .load i64 (.var z2.1) fun l2 =>
              .let_ (Op.mk (.and i64) (.var l2, .var (mask64 w.toNat), ())) fun z3 =>
              .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                (.var z3.1, .var (1#64 &&& mask64 w.toNat), ())) fun c2 =>
              .jnz (.var c2.1) (.ret (.imm true, ())) kFalse) kFalse) kFalse) kFalse) mem := by
  have h0 : 5 * (other.setWidth 64).toNat < s.outNd.length := by
    rw [bv32_zext64_toNat]; exact outDag_nd_off_lt hInv hother (d := 0) (by decide)
  have h2 : 5 * (other.setWidth 64).toNat + 2 < s.outNd.length := by
    rw [bv32_zext64_toNat]; exact outDag_nd_off_lt hInv hother (by decide)
  refine head_wp_zext (va := other) rfl (by decide) <|
    head_wp_mul (va := other.setWidth 64) (vb := 5#64) rfl rfl <|
    wp_ld_nd_u64_0 h0 hm <| wp_jnz_eq_vi (fun hop =>
    head_wp_zext (va := other) rfl (by decide) <|
    head_wp_mul (va := other.setWidth 64) (vb := 5#64) rfl rfl <|
    wp_ld_nd_u64_off 2 h2 hm <| wp_jnz_eq_vv (fun harg =>
      head_wp_call rfl (hIsC (cfg.stPtr, cand, w, ()) mem _ X
        ⟨cfg, s, R, rfl, hCfg, hInv, hm, hcand, fun isc hisc =>
          head_wp_jnz rfl (fun hisc_t =>
            wp_ld_ok1_u32 hInv hcand hm <| head_wp_and rfl rfl <|
            wp_jnz_eq_vv (fun h1eq => head_wp_ret rfl (hQ true fun _ =>
              ⟨hw64, is_neg_of_sound hInv hw64 hother hcand hgother hgcand hgx hsum
                (by rw [← bv32_zext64_toNat other]; exact ndW_eq_of_getElem hop)
                (by rw [← bv32_zext64_toNat other]; exact ndW_eq_of_getElem harg)
                (hisc hisc_t).2
                (by rw [← list_getElem_eq_getD s.ok1 (outDag_ok_bounds hInv hcand).2 0#64]
                    exact h1eq)⟩))
              (fun _ => hFail))
            (fun _ => hFail)⟩))
      (fun _ => hFail))
    (fun _ => hFail)

public theorem rw_is_neg_of_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec) :
    ∀ xs m Q X, rwIsNegOfSpec xs m Q X → Func.wp Γ rw_is_neg_of_body xs m Q X := by
  rintro ⟨stPtr, u, x, w, ⟨⟩⟩ mem Q X ⟨cfg, s, eu, ex, R, rfl, hCfg, hInv, hm, hu, _, hgu, hgx, hQ⟩
  dsimp only [Func.wp, rw_is_neg_of_body]
  have hu64 : (u.setWidth 64).toNat = u.toNat := bv32_zext64_toNat u
  have hnd0 : 5 * (u.setWidth 64).toNat < s.outNd.length := by
    rw [hu64]; exact outDag_nd_off_lt hInv hu (d := 0) (by decide)
  have hnd2 : 5 * (u.setWidth 64).toNat + 2 < s.outNd.length := by
    rw [hu64]; exact outDag_nd_off_lt hInv hu (by decide)
  have hnd3 : 5 * (u.setWidth 64).toNat + 3 < s.outNd.length := by
    rw [hu64]; exact outDag_nd_off_lt hInv hu (by decide)
  refine wp_jnz_ugt_vi (fun _ => head_wp_ret rfl (hQ false fun h => Bool.noConfusion h))
    (fun hw64 => wp_ld_st 6 cfg.outNdPtr (by decide) rfl hm <|
      head_wp_zext (va := u) rfl (by decide) <|
      head_wp_mul (va := u.setWidth 64) (vb := 5#64) rfl rfl <|
      wp_ld_nd_u64_0 hnd0 hm <| wp_jnz_ne_vi
        (fun _ => head_wp_ret rfl (hQ false fun h => Bool.noConfusion h)) (fun hop_add =>
      wp_ld_nd_u64_off 2 hnd2 hm <| wp_ld_nd_u64_off 3 hnd3 hm <|
      head_wp_call rfl (hMask (w, ()) mem _ X <|
      head_wp_and (va := 1#64) (vb := mask64 w.toNat) rfl rfl <|
      wp_ld_st 8 cfg.ok1Ptr (by decide) rfl hm <| ?_)))
  have hop_eq : ndW s.outNd (5 * u.toNat) = opAdd := by
    rw [← hu64]; exact ndW_eq_of_getElem hop_add
  obtain ⟨hua_lt, hub_lt, eua, eub, hgua, hgub, _, _, _, hadd_eval, _⟩ :=
    outDag_inv_bin hInv hu hgu hop_eq (by decide) (by decide)
  have hadd_ev := hadd_eval rfl
  let ua := s.outNd[5 * (u.setWidth 64).toNat + 2]'hnd2
  let ubb := s.outNd[5 * (u.setWidth 64).toNat + 3]'hnd3
  have hua_nat : ua.toNat = ndW s.outNd (5 * u.toNat + 2) := by
    rw [← hu64]; exact (ndW_eq_of_getElem (rfl : s.outNd[_]'hnd2 = ua)).symm
  have hub_nat : ubb.toNat = ndW s.outNd (5 * u.toNat + 3) := by
    rw [← hu64]; exact (ndW_eq_of_getElem (rfl : s.outNd[_]'hnd3 = ubb)).symm
  have hua_lt' : ua.toNat < s.nn := hua_nat ▸ Nat.lt_trans hua_lt hu
  have hub_lt' : ubb.toNat < s.nn := hub_nat ▸ Nat.lt_trans hub_lt hu
  have hgua' : s.ndMap.get? ua.toNat = some (.bv w.toNat eua) := hua_nat ▸ hgua
  have hgub' : s.ndMap.get? ubb.toNat = some (.bv w.toNat eub) := hub_nat ▸ hgub
  refine wp_join0_eq (fun _ => by
      rw [Blocks.get_here]
      exact rw_is_neg_of_arm_wp hIsC hCfg hInv hm hw64 hua_lt' hub_lt' hgua' hgub' hgx
        (fun env => by rw [hadd_ev env, BitVec.add_comm]) hQ _
        (head_wp_ret rfl (hQ false fun h => Bool.noConfusion h)))
    (fun _ hJ =>
      rw_is_neg_of_arm_wp hIsC hCfg hInv hm hw64 hub_lt' hua_lt' hgub' hgua' hgx hadd_ev hQ _
        (head_wp_jump rfl rfl hJ))

end

end LeanQbe.T.Examples.Bitblast.Rewrite
