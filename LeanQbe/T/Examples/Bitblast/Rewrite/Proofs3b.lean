/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs2a
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# `Bitblast.Rewrite.Proofs3b`: WP Proofs for `rw_opt_bnot`, `rw_opt_gate`, `rw_opt_ite`,
& `rw_opt_ult_lsb`

Exports all `5` predicate/boolean contracts (`rwOptEqSpec`, `rwOptUltLsbSpec`, `rwOptBnotSpec`,
`rwOptGateSpec`, `rwOptIteSpec`) plus shared boolean WP helpers (`OptBoolCtx`, `ret_bconst_wp`,
`ret_eq_raw_wp`) and proves `Func.wp` (`<= std3`, `0` `sorry`) for `rw_opt_bnot`, `rw_opt_gate`,
`rw_opt_ite`, and `rw_opt_ult_lsb`. (`rw_opt_eq_wp` is in `Rewrite.Proofs3c`.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T FC.Head
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Rewrite.Program

public section

/-! ## 1. Contracts for `rw_opt_eq`, `rw_opt_ult_lsb`, `rw_opt_bnot`, `rw_opt_gate`, `rw_opt_ite` -/

@[expose] def rwOptEqSpec : Spec [i64, i32, i32] [i32] :=
  fun ⟨stPtr, a, b, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (ew : Nat) (ea eb : BVExpr ew) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      a.toNat < s.nn ∧ b.toNat < s.nn ∧
      s.ndMap.get? a.toNat = some (.bv ew ea) ∧
      s.ndMap.get? b.toNat = some (.bv ew eb) ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧
          ∃ e' : BVLogicalExpr, s'.ndMap.get? res.toNat = some (.bool e') ∧
            ∀ env, e'.eval env = (ea.eval env == eb.eval env)) →
        Q (res, ()) mem'

@[expose] def rwOptUltLsbSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨stPtr, op, a, b, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (eT : BVLogicalExpr) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      (op.toNat = opUlt ∨ op.toNat = opGetLsbD) ∧
      NodeArgsOk cfg.inBs s.nc s.nn s.outNd op.toNat 1 a.toNat b.toNat 0 ∧
      decodeNode cfg.vars s.cwMap s.ndMap op.toNat 1 a.toNat b.toNat 0 = some (.bool eT) ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧
          ∃ e' : BVLogicalExpr, s'.ndMap.get? res.toNat = some (.bool e') ∧
            ∀ env, e'.eval env = eT.eval env) →
        Q (res, ()) mem'

@[expose] def rwOptBnotSpec : Spec [i64, i32] [i32] :=
  fun ⟨stPtr, a, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (ea : BVLogicalExpr) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      a.toNat < s.nn ∧ s.ndMap.get? a.toNat = some (.bool ea) ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧
          ∃ e' : BVLogicalExpr, s'.ndMap.get? res.toNat = some (.bool e') ∧
            ∀ env, e'.eval env = !(ea.eval env)) →
        Q (res, ()) mem'

@[expose] def rwOptGateSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨stPtr, op, a, b, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (eT : BVLogicalExpr) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      (opGateAnd ≤ op.toNat ∧ op.toNat ≤ opGateOr) ∧
      NodeArgsOk cfg.inBs s.nc s.nn s.outNd op.toNat 1 a.toNat b.toNat 0 ∧
      decodeNode cfg.vars s.cwMap s.ndMap op.toNat 1 a.toNat b.toNat 0 = some (.bool eT) ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧
          ∃ e' : BVLogicalExpr, s'.ndMap.get? res.toNat = some (.bool e') ∧
            ∀ env, e'.eval env = eT.eval env) →
        Q (res, ()) mem'

@[expose] def rwOptIteSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨stPtr, d, l, r, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (ed el er : BVLogicalExpr) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      d.toNat < s.nn ∧ l.toNat < s.nn ∧ r.toNat < s.nn ∧
      s.ndMap.get? d.toNat = some (.bool ed) ∧
      s.ndMap.get? l.toNat = some (.bool el) ∧
      s.ndMap.get? r.toNat = some (.bool er) ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧
          ∃ e' : BVLogicalExpr, s'.ndMap.get? res.toNat = some (.bool e') ∧
            ∀ env, e'.eval env = if ed.eval env then el.eval env else er.eval env) →
        Q (res, ()) mem'

/-! ## 2. Shared Boolean Target Box & WP Helpers (exported for `Proofs3c`) -/

structure OptBoolCtx (cfg : RwCfg) (s : RwState) (fT : BVExpr.Assignment → Bool)
    (R : Mem 64 → Prop) (Q : Post [i32]) : Prop where
  hCfg : RwCfgWf cfg
  hInv : OutDagInv cfg s
  hQ : ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
    OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
    (res ≠ rwErr → res.toNat < s'.nn ∧
      ∃ e' : BVLogicalExpr, s'.ndMap.get? res.toNat = some (.bool e') ∧
        ∀ env, e'.eval env = fT env) →
    Q (res, ()) mem'

theorem ret_bconst_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {fT : BVExpr.Assignment → Bool} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hBox : OptBoolCtx cfg s fT R Q) (hm : (RwMem cfg s ⋆ R) m) (v : BitVec 32)
    (hev : ∀ env, fT env = ((v &&& 1#32) != 0#32)) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := [i32]) "rw_emit_bconst"
      (Arg.var cfg.stPtr, Arg.var v, ())
      (fun r => Expr.ret (Arg.var r.fst, ()))) m := by
  refine wp_call_of_spec _ _ (hBConst (cfg.stPtr, v, ()) m _ X ?_)
  refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
  intro res s' m' hInv' hExt' hm' hres
  refine hBox.hQ res s' m' hInv' hExt' hm' ?_
  intro hne; obtain ⟨hlt, e', hgr, he'⟩ := hres hne
  exact ⟨hlt, e', hgr, fun env => by rw [he' env, ← hev env]⟩

theorem ret_eq_raw_wp {Γ : Env} {cfg : RwCfg} {s s1 : RwState}
    {fT : BVExpr.Assignment → Bool} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {ew : Nat} {ex ey : BVExpr ew} {x y : BitVec 32}
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hBox : OptBoolCtx cfg s fT R Q) (hInv1 : OutDagInv cfg s1) (hExt1 : OutDagExt s s1)
    (hm : (RwMem cfg s1 ⋆ R) m) (hx : x.toNat < s1.nn) (hy : y.toNat < s1.nn)
    (hgx : s1.ndMap.get? x.toNat = some (.bv ew ex))
    (hgy : s1.ndMap.get? y.toNat = some (.bv ew ey))
    (hev : ∀ env, (ex.eval env == ey.eval env) = fT env) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
      (Arg.var cfg.stPtr, Arg.imm 22, Arg.imm 1, Arg.var x, Arg.var y, Arg.imm 0, ())
      (fun r => Expr.ret (Arg.var r.fst, ()))) m := by
  have ⟨htx, hwx, _⟩ := outDag_bv_info hInv1 hx hgx
  have ⟨hty, hwy, _⟩ := outDag_bv_info hInv1 hy hgy
  have hwf := nodeArgsOk_predBin (inBs := cfg.inBs) (nc := s1.nc) (op := opEq)
    (by decide) (by decide) hx hy htx hty (by rw [hwx, hwy])
  have hdec : decodeNode cfg.vars s1.cwMap s1.ndMap 22 1 x.toNat y.toNat 0 =
      some (.bool (.literal (.bin ex .eq ey))) :=
    mkPredBin_eq_some.mpr ⟨rfl, _, _, _, hgx, hgy, rfl⟩
  refine wp_call_of_spec _ _ (hRaw (cfg.stPtr, 22#32, 1#32, x, y, 0#32, ()) m _ X ?_)
  refine ⟨cfg, s1, .bool (.literal (.bin ex .eq ey)), R,
    rfl, hBox.hCfg, hInv1, hm, hwf, hdec, ?_⟩
  intro res s2 m2 hInv2 hExt2 hm2 hres
  refine hBox.hQ res s2 m2 hInv2 (hExt1.trans hExt2) hm2 ?_
  intro hne; obtain ⟨hlt, hgr⟩ := hres hne
  exact ⟨hlt, .literal (.bin ex .eq ey), hgr, fun env => hev env⟩

end

/-! ## 3. Pure Decode, Arithmetic, & `FC.Head` Micro-Kit -/

private theorem eq_zero_or_one_of_lt_two {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 :=
  (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).imp Nat.lt_one_iff.mp id

private theorem gate_op_cases {n : Nat} (h1 : opGateAnd ≤ n) (h2 : n ≤ opGateOr) :
    n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 := by
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
  · exact .inl rfl
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1') with rfl | h2'
    · exact .inr (.inl rfl)
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h2') with rfl | h3'
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (Nat.le_antisymm h2 (Nat.succ_le_of_lt h3'))))

private theorem kb_getLsbD_bit {w b : Nat} {k0 k1 : BitVec 64} {v : BitVec w}
    (hw : w ≤ 64) (hb : b < w) (hkb : KnownBitsSound w k0 k1 v) :
    (((k0 >>> b) &&& 1#64) ≠ 0#64 → v.getLsbD b = false) ∧
    (((k1 >>> b) &&& 1#64) ≠ 0#64 → v.getLsbD b = true) := by
  have hbit : ∀ x : BitVec 64, ((x >>> b) &&& 1#64) ≠ 0#64 → x.getLsbD b = true := by
    intro x hne; cases hx : x.getLsbD b
    · exfalso; apply hne; apply BitVec.eq_of_getLsbD_eq; intro i _
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
      cases i with
      | zero => rw [Nat.add_zero, hx]; rfl
      | succ j =>
        have h1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
          rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_succ]
        rw [h1, Bool.and_false]
    · rfl
  exact ⟨fun h => (hkb hw b hb).1 (hbit k0 h), fun h => (hkb hw b hb).2 (hbit k1 h)⟩

private theorem decode_ult_lsb_eq {cfg : RwCfg} {s : RwState} {op a b : Nat}
    {eT : BVLogicalExpr} (hInv : OutDagInv cfg s)
    (hop : op = opUlt ∨ op = opGetLsbD)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd op 1 a b 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap op 1 a b 0 = some (.bool eT)) :
    a < s.nn ∧
    ∃ (aw : Nat) (ea : BVExpr aw),
      s.ndMap.get? a = some (.bv aw ea) ∧ ndW s.outNd (5 * a + 1) = aw ∧
      (op = opUlt → b < s.nn ∧ ∃ eb : BVExpr aw, s.ndMap.get? b = some (.bv aw eb) ∧
        ∀ env, eT.eval env = BitVec.ult (ea.eval env) (eb.eval env)) ∧
      (op = opGetLsbD → ∀ env, eT.eval env = (ea.eval env).getLsbD b) := by
  rcases hop with rfl | rfl
  · have ⟨ha, hb, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.1 ⟨by decide, by decide⟩
    rw [decodeNode_predBin _ _ _ (by decide) (by decide), mkPredBin_eq_some] at hdec
    obtain ⟨_, wb, ea, eb, hnda, hndb, hnd⟩ := hdec; cases hnd
    exact ⟨ha, wb, ea, hnda, (outDag_bv_info hInv ha hnda).2.1,
      fun _ => ⟨hb, eb, hndb, fun _ => rfl⟩, fun h => by cases h⟩
  · have ⟨ha, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    rw [show opGetLsbD = 24 from rfl, decodeNode_getLsbD] at hdec
    dsimp only at hdec
    match hnda : s.ndMap.get? a with
    | some (.bv wa ea) =>
      rw [hnda] at hdec; cases hdec
      exact ⟨ha, wa, ea, rfl, (outDag_bv_info hInv ha hnda).2.1,
        (fun h => by cases h), fun _ _ => rfl⟩
    | none | some (.bool _) => rw [hnda] at hdec; cases hdec

private theorem decode_gate_eq {cfg : RwCfg} {s : RwState} {op a b : Nat}
    {eT : BVLogicalExpr} (_hInv : OutDagInv cfg s)
    (hlo : opGateAnd ≤ op) (hhi : op ≤ opGateOr)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd op 1 a b 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap op 1 a b 0 = some (.bool eT)) :
    a < s.nn ∧ b < s.nn ∧
    ∃ ea eb : BVLogicalExpr,
      s.ndMap.get? a = some (.bool ea) ∧ s.ndMap.get? b = some (.bool eb) ∧
      (op = opGateAnd → ∀ env, eT.eval env = (ea.eval env && eb.eval env)) ∧
      (op = opGateXor → ∀ env, eT.eval env = (ea.eval env ^^ eb.eval env)) ∧
      (op = opGateBeq → ∀ env, eT.eval env = (ea.eval env == eb.eval env)) ∧
      (op = opGateOr → ∀ env, eT.eval env = (ea.eval env || eb.eval env)) := by
  have ⟨ha, hb, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hlo, hhi⟩
  rw [decodeNode_gate _ _ _ hlo hhi, mkGateNode_eq_some] at hdec
  obtain ⟨_, ea, eb, hnda, hndb, hnd⟩ := hdec; cases hnd
  refine ⟨ha, hb, ea, eb, hnda, hndb, ?_, ?_, ?_, ?_⟩ <;> rintro rfl _ <;> rfl

private theorem ndW_eq_of_getElem {nd : List (BitVec 32)} {k : Nat} {hk : k < nd.length}
    {c : BitVec 32} (h : nd[k]'hk = c) : ndW nd k = c.toNat := by
  rw [ndW_of_getElem hk, h]

private theorem outDag_ok_bounds {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x : Nat} (hx : x < s.nn) : x < s.ok0.length ∧ x < s.ok1.length := by
  rw [hInv.ok0Len, hInv.ok1Len]
  exact ⟨Nat.lt_of_lt_of_le hx hInv.nnLe, Nat.lt_of_lt_of_le hx hInv.nnLe⟩

private theorem outDag_nd_off_lt {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x d : Nat} (hx : x < s.nn) (hd : d < 5) : 5 * x + d < s.outNd.length := by
  have h5 : 5 * x + 5 ≤ 5 * cfg.ndCap := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 5 (Nat.lt_of_lt_of_le hx hInv.nnLe)
  rw [hInv.outNdLen]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _) h5

private theorem outDag_nd0_lt {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x : Nat} (hx : x < s.nn) : 5 * x < s.outNd.length :=
  outDag_nd_off_lt hInv hx (d := 0) (by decide)

private theorem bv32_zext64_eq_ofNat (x : BitVec 32) :
    x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem outDag_bconst_of_idx0 {cfg : RwCfg} {s : RwState} {x : BitVec 32}
    {ex : BVLogicalExpr} (hInv : OutDagInv cfg s)
    (hx : x.toNat < s.nn) (hgx : s.ndMap.get? x.toNat = some (.bool ex))
    {hbi : 5 * x.toNat < s.outNd.length} (h25 : s.outNd[5 * x.toNat]'hbi = 25#32) :
    ndW s.outNd (5 * x.toNat + 2) < 2 ∧
    ∀ env, ex.eval env = (ndW s.outNd (5 * x.toNat + 2) == 1) :=
  outDag_inv_bconst hInv hx hgx (by rw [ndW_of_getElem hbi, h25]; rfl)

private theorem outDag_bconst_of_beq {cfg : RwCfg} {s : RwState} {x : BitVec 32}
    {ex : BVLogicalExpr} (hInv : OutDagInv cfg s)
    (hx : x.toNat < s.nn) (hgx : s.ndMap.get? x.toNat = some (.bool ex))
    {hbi : 5 * x.toNat < s.outNd.length} (h : (s.outNd[5 * x.toNat]'hbi == 25#32) = true) :
    ndW s.outNd (5 * x.toNat + 2) < 2 ∧
    ∀ env, ex.eval env = (ndW s.outNd (5 * x.toNat + 2) == 1) :=
  outDag_bconst_of_idx0 hInv hx hgx (beq_iff_eq.mp h)

private theorem ndW_idx2_eq_of_eq {s : RwState} {x : BitVec 32} (c : BitVec 32)
    {hbi : 5 * x.toNat + 2 < s.outNd.length} (h : s.outNd[5 * x.toNat + 2]'hbi = c) :
    ndW s.outNd (5 * x.toNat + 2) = c.toNat := by
  rw [ndW_of_getElem hbi, h]

private theorem ndW_idx2_one_of_ne_zero {s : RwState} {x : BitVec 32}
    (hlt2 : ndW s.outNd (5 * x.toNat + 2) < 2)
    {hbi : 5 * x.toNat + 2 < s.outNd.length} (h : s.outNd[5 * x.toNat + 2]'hbi ≠ 0#32) :
    ndW s.outNd (5 * x.toNat + 2) = 1 := by
  rw [ndW_of_getElem hbi] at hlt2 ⊢
  have hne : (s.outNd[5 * x.toNat + 2]'hbi).toNat ≠ 0 :=
    fun hz => h (BitVec.eq_of_toNat_eq hz)
  exact Nat.le_antisymm (Nat.le_of_lt_succ hlt2) (Nat.pos_of_ne_zero hne)

private theorem ndW_idx2_zero_of_ne_one {s : RwState} {x : BitVec 32}
    (hlt2 : ndW s.outNd (5 * x.toNat + 2) < 2)
    {hbi : 5 * x.toNat + 2 < s.outNd.length} (h : s.outNd[5 * x.toNat + 2]'hbi ≠ 1#32) :
    ndW s.outNd (5 * x.toNat + 2) = 0 := by
  rw [ndW_of_getElem hbi] at hlt2 ⊢
  have hne : (s.outNd[5 * x.toNat + 2]'hbi).toNat ≠ 1 :=
    fun h1 => h (BitVec.eq_of_toNat_eq h1)
  exact Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt2) hne))

private theorem idx2_canon_eq {cap : Nat} {x : BitVec 32}
    (hCap : cap < 0x0FFFFFFF) (hx : x.toNat < cap) :
    (x.toNat % 18446744073709551616 * 5 + 2) * 4 % 18446744073709551616 / 4 =
      5 * x.toNat + 2 := by
  have hxlt : x.toNat < 0x0FFFFFFF := Nat.lt_trans hx hCap
  have hx64 : x.toNat < 18446744073709551616 := Nat.lt_trans hxlt (by decide)
  have h4 : (x.toNat * 5 + 2) * 4 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4
      (Nat.add_le_add_right (Nat.mul_le_mul_right 5 (Nat.le_of_lt hxlt)) 2)) (by decide)
  rw [Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt h4, Nat.mul_div_cancel _ (by decide), Nat.mul_comm]

private theorem idx2_lt_len {cap len x : Nat} (hx : x < cap) (hLen : len = 5 * cap) :
    5 * x + 2 < len := by
  rw [hLen]
  have h5 : 5 * x + 5 ≤ 5 * cap := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt hx)
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h5

public theorem ndW_idx2_eq_idx2 {s : RwState} {cap : Nat} {x y : BitVec 32}
    (hCap : cap < 0x0FFFFFFF) (hx : x.toNat < cap) (hy : y.toNat < cap)
    (hLen : s.outNd.length = 5 * cap)
    {hbx : (x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    {hby : (y.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    (h : s.outNd[(x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
        (4 % 2 ^ 64) % 2 ^ 64 / 4]'hbx =
      s.outNd[(y.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
        (4 % 2 ^ 64) % 2 ^ 64 / 4]'hby) :
    ndW s.outNd (5 * x.toNat + 2) = ndW s.outNd (5 * y.toNat + 2) := by
  have hx2 := idx2_canon_eq hCap hx
  have hy2 := idx2_canon_eq hCap hy
  rw [ndW_of_getElem (idx2_lt_len hx hLen), ndW_of_getElem (idx2_lt_len hy hLen)]
  exact congrArg BitVec.toNat (by simpa [hx2, hy2] using h)

private theorem ndW_idx2_eq_idx2_canon {s : RwState} {x y : BitVec 32}
    {hbx : 5 * x.toNat + 2 < s.outNd.length} {hby : 5 * y.toNat + 2 < s.outNd.length}
    (h : s.outNd[5 * x.toNat + 2]'hbx = s.outNd[5 * y.toNat + 2]'hby) :
    ndW s.outNd (5 * x.toNat + 2) = ndW s.outNd (5 * y.toNat + 2) := by
  rw [ndW_of_getElem hbx, ndW_of_getElem hby, h]

private theorem ndW_idx2_ne_idx2 {s : RwState} {x y : BitVec 32}
    {hbx : 5 * x.toNat + 2 < s.outNd.length} {hby : 5 * y.toNat + 2 < s.outNd.length}
    (h : s.outNd[5 * x.toNat + 2]'hbx ≠ s.outNd[5 * y.toNat + 2]'hby) :
    ndW s.outNd (5 * x.toNat + 2) ≠ ndW s.outNd (5 * y.toNat + 2) := by
  rw [ndW_of_getElem hbx, ndW_of_getElem hby]
  exact fun heq => h (BitVec.eq_of_toNat_eq heq)

private theorem outDag_bnot_comp_eq {cfg : RwCfg} {s : RwState} {u v : BitVec 32}
    {eu ev : BVLogicalExpr} (hInv : OutDagInv cfg s)
    (hu : u.toNat < s.nn) (hgu : s.ndMap.get? u.toNat = some (.bool eu))
    (hgv : s.ndMap.get? v.toNat = some (.bool ev))
    {hb0 : 5 * u.toNat < s.outNd.length} (h26 : s.outNd[5 * u.toNat]'hb0 = 26#32)
    {hb2 : 5 * u.toNat + 2 < s.outNd.length} (harg : s.outNd[5 * u.toNat + 2]'hb2 = v) :
    ∀ env, eu.eval env = !(ev.eval env) := by
  obtain ⟨_, ex, hgx, hevu⟩ := outDag_inv_bnot hInv hu hgu
    (by rw [ndW_of_getElem hb0, h26]; rfl)
  rw [ndW_of_getElem hb2, harg, hgv] at hgx; cases hgx
  exact hevu

section MicroKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem rwMem_st {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i64) cfg.stPtr (rwStWords cfg s) ⋆ R') m := by
  unfold RwMem at hm; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem rwMem_nd {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i32) cfg.outNdPtr s.outNd ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_assoc, sep_assoc, sep_comm (_ ⋆ _) (array (t := i32) cfg.outNdPtr s.outNd),
    sep_assoc] at hm; exact ⟨_, hm⟩

private theorem rwMem_ok0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i64) cfg.ok0Ptr s.ok0 ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_assoc, sep_comm _ (array (t := i64) cfg.ok0Ptr s.ok0), sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem rwMem_ok1 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i64) cfg.ok1Ptr s.ok1 ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_comm _ (array (t := i64) cfg.ok1Ptr s.ok1), sep_assoc] at hm; exact ⟨_, hm⟩

private theorem wp_ld_st {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {idx : BitVec 64}
    {k : Val i64 → Expr Val Cont rs} (hlt : idx.toNat < 16) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k ((rwStWords cfg s)[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm idx, .imm 8, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var cfg.stPtr, .var p1.1, ())) fun p2 =>
        .load i64 (.var p2.1) k) m := by
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl ?_ hk
  obtain ⟨R', hst⟩ := rwMem_st hm
  have haddr : cfg.stPtr + idx * 8#64 = cfg.stPtr + BitVec.ofNat 64 (i64.bytes * idx.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mul_comm]; rfl
  exact haddr ▸ loadVal_array (t := i64) (by decide) hlt hst

private theorem wp_ld_ok0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i64 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.ok0[x.toNat]'(outDag_ok_bounds hInv hx).1)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 8, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var cfg.ok0Ptr, .var p1.1, ())) fun p2 =>
          .load i64 (.var p2.1) k) m := by
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl ?_ hk
  obtain ⟨R', hok⟩ := rwMem_ok0 hm
  have haddr : cfg.ok0Ptr + x.setWidth 64 * 8#64 =
      cfg.ok0Ptr + BitVec.ofNat 64 (i64.bytes * x.toNat) := by
    congr 1; rw [bv32_zext64_eq_ofNat, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_mul, Nat.mul_comm]; rfl
  exact haddr ▸ loadVal_array (t := i64) (by decide) (outDag_ok_bounds hInv hx).1 hok

private theorem wp_ld_ok1 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i64 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.ok1[x.toNat]'(outDag_ok_bounds hInv hx).2)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 8, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var cfg.ok1Ptr, .var p1.1, ())) fun p2 =>
          .load i64 (.var p2.1) k) m := by
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl ?_ hk
  obtain ⟨R', hok⟩ := rwMem_ok1 hm
  have haddr : cfg.ok1Ptr + x.setWidth 64 * 8#64 =
      cfg.ok1Ptr + BitVec.ofNat 64 (i64.bytes * x.toNat) := by
    congr 1; rw [bv32_zext64_eq_ofNat, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_mul, Nat.mul_comm]; rfl
  exact haddr ▸ loadVal_array (t := i64) (by decide) (outDag_ok_bounds hInv hx).2 hok

private theorem wp_ld_bb0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat]'(outDag_nd0_lt hInv hx))) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var (x.setWidth 64 * 5#64), .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p1.1, ())) fun p2 =>
        .load i32 (.var p2.1) k) m := by
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl ?_ hk
  obtain ⟨R', hnd⟩ := rwMem_nd hm
  have haddr : cfg.outNdPtr + x.setWidth 64 * 5#64 * 4#64 =
      cfg.outNdPtr + BitVec.ofNat 64 (i32.bytes * (5 * x.toNat)) := by
    congr 1; rw [bv32_zext64_eq_ofNat, show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl,
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul,
      ← BitVec.ofNat_mul, Nat.mul_comm x.toNat 5, Nat.mul_comm _ 4]; rfl
  exact haddr ▸ loadVal_array (t := i32) (by decide) (outDag_nd0_lt hInv hx) hnd

private theorem wp_ld_bb_off {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    (d : Nat) {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hd : d < 5) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat + d]'(outDag_nd_off_lt hInv hx hd))) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var (x.setWidth 64 * 5#64), .imm (BitVec.ofNat 64 d), ()))
      fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
        .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p2.1, ())) fun p3 =>
          .load i32 (.var p3.1) k) m := by
  refine head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl ?_ hk
  obtain ⟨R', hnd⟩ := rwMem_nd hm
  have haddr : cfg.outNdPtr + (x.setWidth 64 * 5#64 + BitVec.ofNat 64 d) * 4#64 =
      cfg.outNdPtr + BitVec.ofNat 64 (i32.bytes * (5 * x.toNat + d)) := by
    congr 1; rw [bv32_zext64_eq_ofNat, show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl,
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul,
      Nat.mul_comm x.toNat 5, Nat.mul_comm _ 4]; rfl
  exact haddr ▸ loadVal_array (t := i32) (by decide) (outDag_nd_off_lt hInv hx hd) hnd

private theorem wp_ld_nd0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat]'(outDag_nd0_lt hInv hx))) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 5, ())) fun p1 =>
        .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
          .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p2.1, ())) fun p3 =>
            .load i32 (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| wp_ld_bb0 hInv hx hm hk

private theorem wp_ld_nd_off {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    (d : Nat) {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hd : d < 5) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat + d]'(outDag_nd_off_lt hInv hx hd))) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 5, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var p1.1, .imm (BitVec.ofNat 64 d), ())) fun p2 =>
          .let_ (Op.mk (.mul i64) (.var p2.1, .imm 4, ())) fun p3 =>
            .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p3.1, ())) fun p4 =>
              .load i32 (.var p4.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| wp_ld_bb_off d hInv hx hd hm hk

private theorem wp_join0_eq {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont []), wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m)
    (hentry : ∀ (J : Cont []), J () m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join0 (· = m) (fun J _ hm => hm ▸ hbody J) (fun J hJ => hentry J (hJ m rfl))

private theorem wp_join_ret32 {entry : Tup Cont [[i32]] → Expr Val Cont [i32]}
    {Q32 : Post [i32]}
    (hentry : ∀ (J : Cont [i32]), (∀ res m', Q32 (res, ()) m' → J (res, ()) m') →
      wp Γ Q32 X (entry (J, ())) m) :
    wp Γ Q32 X (eGrp1 [i32] (fun r => Expr.ret (.var r.fst, ())) entry) m :=
  wp_join_state (ts := [i32]) (fun r : BitVec 32 => (r, ())) (fun r m' => Q32 (r, ()) m')
    (fun _ _ _ h => head_wp_ret rfl h) hentry

private theorem wp_jnz_b {b : Bool} {e₁ e₂ : Expr Val Cont rs}
    (ht : b = true → wp Γ Q X e₁ m) (hf : b = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.jnz (.var b) e₁ e₂) m := head_wp_jnz rfl ht hf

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
  head_wp_cmp_ne rfl rfl <|
    wp_jnz_iff (va ≠ vb) bne_iff_ne ht (fun h => hf (Decidable.of_not_not h))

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

private theorem wp_jnz_ugt_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hf : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <|
    wp_jnz_decide (vb.toNat < va.toNat) rfl ht fun h => hf (Nat.le_of_not_lt h)

private theorem wp_jnz_uge_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hf : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <|
    wp_jnz_decide (vb.toNat ≤ va.toNat) rfl ht fun h => hf (Nat.lt_of_not_le h)

private theorem wp_cmp_eq_vi {n : Nat} {va vb : BitVec n} {k : K1 rs .bool}
    (h : wp Γ Q X (k (va == vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ())) k) m :=
  head_wp_cmp_eq rfl rfl h

private theorem wp_and_vv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va &&& vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and (.bits n)) (.var va, .var vb, ())) k) m := head_wp_and rfl rfl h

private theorem wp_and_vi {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va &&& vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and (.bits n)) (.var va, .imm vb, ())) k) m := head_wp_and rfl rfl h

private theorem wp_sub_iv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va - vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub (.bits n)) (.imm va, .var vb, ())) k) m := head_wp_sub rfl rfl h

private theorem wp_not_v {n : Nat} {va : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (~~~va, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.not (.bits n)) (.var va, ())) k) m := head_wp_not_bits rfl h

private theorem wp_mul_vi {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va * vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul (.bits n)) (.var va, .imm vb, ())) k) m := head_wp_mul rfl rfl h

private theorem wp_zext_v {n w : Nat} {va : BitVec n} {k : K1 rs (.bits w)} (hle : n ≤ w)
    (h : wp Γ Q X (k (va.setWidth w, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext n w) (.var va, ())) k) m := head_wp_zext rfl hle h

private theorem wp_call_mask64 {w : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hk : wp Γ Q X (k (mask64 w.toNat, ())) m) :
    wp Γ Q X (.call (as := [i32]) (bs := [i64]) "rw_mask64" (.var w, ()) k) m :=
  head_wp_call rfl (hMask (w, ()) m _ X hk)

private theorem wp_call_isConst {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {idx w : BitVec 32}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s) (hm : (RwMem cfg s ⋆ R) m)
    (hidx : idx.toNat < s.nn)
    (hk : ∀ b : Bool,
      (b = true → w.toNat ≤ 64 ∧
        ((s.ok0.getD idx.toNat 0#64 ||| s.ok1.getD idx.toNat 0#64) &&& mask64 w.toNat) =
          mask64 w.toNat) →
      wp Γ Q X (k (b, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "rw_is_const"
      (.var cfg.stPtr, .var idx, .var w, ()) k) m :=
  head_wp_call rfl (hIsC (cfg.stPtr, idx, w, ()) m _ X ⟨cfg, s, R, rfl, hCfg, hInv, hm, hidx, hk⟩)

end MicroKit

/-! ## 4. WP Proofs for `rw_opt_bnot`, `rw_opt_gate`, `rw_opt_ite`, `rw_opt_ult_lsb` -/

public theorem rw_opt_bnot_wp (Γ : Env)
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwOptBnotSpec xs m Q X → Func.wp Γ rw_opt_bnot_body xs m Q X := by
  rintro ⟨stPtr, a, ⟨⟩⟩ mem Q X ⟨cfg, s, ea, R, rfl, hCfg, hInv, hm, ha, hga, hQ⟩
  dsimp only [Func.wp, rw_opt_bnot_body]
  have ha_nd2 := outDag_nd_off_lt hInv ha (d := 2) (by decide)
  have hBox : OptBoolCtx cfg s (fun env => !(ea.eval env)) R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  refine wp_ld_st (by decide) hm <| wp_zext_v (by decide) <| wp_mul_vi <|
    wp_ld_bb0 hBox.hInv ha hm <| wp_jnz_eq_vi (fun hc => ?_) (fun _ => ?_)
  · refine wp_ld_bb_off 2 hBox.hInv ha (by decide) hm <| wp_and_vi <| wp_sub_iv ?_
    obtain ⟨hlt2, heva⟩ := outDag_inv_bconst hBox.hInv ha hga (ndW_eq_of_getElem hc)
    let v := s.outNd[5 * a.toNat + 2]'ha_nd2
    have hv_nat : v.toNat = ndW s.outNd (5 * a.toNat + 2) := (ndW_of_getElem ha_nd2).symm
    exact ret_bconst_wp hBConst hBox hm (1#32 - (v &&& 1#32)) fun env => by
      rw [heva env, ← hv_nat]
      rcases eq_zero_or_one_of_lt_two (hv_nat ▸ hlt2) with h | h
      · rw [BitVec.eq_of_toNat_eq (y := 0#32) h]; decide
      · rw [BitVec.eq_of_toNat_eq (y := 1#32) h]; decide
  · refine wp_ld_bb0 hBox.hInv ha hm <| wp_jnz_eq_vi (fun hc => ?_) (fun _ => ?_)
    · refine wp_ld_bb_off 2 hBox.hInv ha (by decide) hm <| head_wp_ret rfl ?_
      obtain ⟨hx_lt, ex, hgx, heva⟩ := outDag_inv_bnot hBox.hInv ha hga (ndW_eq_of_getElem hc)
      refine hBox.hQ (s.outNd[5 * a.toNat + 2]'ha_nd2) s mem hBox.hInv (OutDagExt.refl s) hm
        fun _ => ?_
      rw [← ndW_of_getElem ha_nd2]
      exact ⟨Nat.lt_trans hx_lt ha, ex, hgx, fun env => by rw [heva env, Bool.not_not]⟩
    · have ⟨hta, _⟩ := outDag_bool_info hBox.hInv ha hga
      have hwf := nodeArgsOk_bnot (inBs := cfg.inBs) (nc := s.nc) ha hta
      have hdec : decodeNode cfg.vars s.cwMap s.ndMap 26 1 a.toNat 0 0 =
          some (.bool (.not ea)) := by rw [decodeNode_bnot, hga]
      refine head_wp_call_ret rfl rfl (hRaw (cfg.stPtr, 26#32, 1#32, a, 0#32, 0#32, ()) mem _ X
        ⟨cfg, s, .bool (.not ea), R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩)
      intro res s' m' hInv' hExt' hm' hres
      refine hBox.hQ res s' m' hInv' hExt' hm' fun hne => ?_
      obtain ⟨hlt, hgr⟩ := hres hne; exact ⟨hlt, .not ea, hgr, fun _ => rfl⟩

private def gateXorBeqArmExpr (cfg : RwCfg) (a b : BitVec 32) (comp a_is_c b_is_c : Bool)
    (eqImm compImm idImm : BitVec 32) (JF3 : Cont []) : Expr Val Cont [i32] :=
  eLet2 (cmp32 .eq) (.var a) (.var b) fun p0 =>
  Expr.jnz (.var p0.fst)
    (callRet [i64, i32] "rw_emit_bconst" (.var cfg.stPtr, .imm eqImm, ()))
    (Expr.jnz (.var comp)
      (callRet [i64, i32] "rw_emit_bconst" (.var cfg.stPtr, .imm compImm, ()))
      (Expr.jnz (.var a_is_c)
        (eGrp1 [i32] (fun r => Expr.ret (.var r.fst, ())) fun Js =>
          ldBbOffExpr cfg.outNdPtr (BitVec.setWidth 64 a * 5#64) 2 fun ld =>
          eLet2 (cmp32 .eq) (.var ld) (.imm idImm) fun p1 =>
          Expr.jnz (.var p1.fst) (Expr.jump Js.fst (.var b, ()))
            (Expr.call (as := [i64, i32]) (bs := [i32]) "rw_opt_bnot"
              (.var cfg.stPtr, .var b, ()) fun r => Expr.jump Js.fst (.var r.fst, ())))
        (Expr.jnz (.var b_is_c)
          (eGrp1 [i32] (fun r => Expr.ret (.var r.fst, ())) fun Js =>
            ldBbOffExpr cfg.outNdPtr (BitVec.setWidth 64 b * 5#64) 2 fun ld =>
            eLet2 (cmp32 .eq) (.var ld) (.imm idImm) fun p1 =>
            Expr.jnz (.var p1.fst) (Expr.jump Js.fst (.var a, ()))
              (Expr.call (as := [i64, i32]) (bs := [i32]) "rw_opt_bnot"
                (.var cfg.stPtr, .var a, ()) fun r => Expr.jump Js.fst (.var r.fst, ())))
          (Expr.jump JF3 ()))))

private theorem opt_gate_xor_beq_arm_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {a b eqImm compImm idImm : BitVec 32} {comp a_is_c b_is_c : Bool}
    {ea eb eT : BVLogicalExpr} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i32]} {X : XPost} {JF3 : Cont []}
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hBNot : Γ.Has "rw_opt_bnot" rwOptBnotSpec)
    (hBox : OptBoolCtx cfg s (fun env => eT.eval env) R Q) (hm : (RwMem cfg s ⋆ R) m1)
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bool ea))
    (hgb : s.ndMap.get? b.toNat = some (.bool eb))
    (hcomp : comp = true → ∀ env, eb.eval env = !(ea.eval env))
    (ha_c : a_is_c = true → ndW s.outNd (5 * a.toNat + 2) < 2 ∧
      ∀ env, ea.eval env = (ndW s.outNd (5 * a.toNat + 2) == 1))
    (hb_c : b_is_c = true → ndW s.outNd (5 * b.toNat + 2) < 2 ∧
      ∀ env, eb.eval env = (ndW s.outNd (5 * b.toNat + 2) == 1))
    (hEq : ∀ env, ea.eval env = eb.eval env → eT.eval env = ((eqImm &&& 1#32) != 0#32))
    (hComp : ∀ env, eb.eval env = !(ea.eval env) → eT.eval env = ((compImm &&& 1#32) != 0#32))
    (hIdA : ∀ env, ea.eval env = (idImm.toNat == 1) → eb.eval env = eT.eval env)
    (hNotA : ∀ v < 2, v ≠ idImm.toNat → ∀ env,
      ea.eval env = (v == 1) → (!eb.eval env) = eT.eval env)
    (hIdB : ∀ env, eb.eval env = (idImm.toNat == 1) → ea.eval env = eT.eval env)
    (hNotB : ∀ v < 2, v ≠ idImm.toNat → ∀ env,
      eb.eval env = (v == 1) → (!ea.eval env) = eT.eval env)
    (hJF3 : JF3 () m1) :
    wp Γ Q X (gateXorBeqArmExpr cfg a b comp a_is_c b_is_c eqImm compImm idImm JF3) m1 := by
  dsimp only [gateXorBeqArmExpr]
  have hCallBNot : ∀ (x : BitVec 32) (ex : BVLogicalExpr) (hx : x.toNat < s.nn),
      s.ndMap.get? x.toNat = some (.bool ex) → (∀ env, (!ex.eval env) = eT.eval env) →
      ∀ (JR : Cont [i32]), (∀ res m', Q (res, ()) m' → JR (res, ()) m') →
      wp Γ Q X (Expr.call (as := [i64, i32]) (bs := [i32]) "rw_opt_bnot"
        (.var cfg.stPtr, .var x, ()) (fun r => Expr.jump JR (.var r.fst, ()))) m1 :=
    fun x ex hx hgx hev JR hJR => by
      refine head_wp_call rfl (hBNot (cfg.stPtr, x, ()) m1 _ X
        ⟨cfg, s, ex, R, rfl, hBox.hCfg, hBox.hInv, hm, hx, hgx, ?_⟩)
      intro res s' m' hInv' hExt' hm' hres
      refine head_wp_jump rfl rfl <| hJR res m' (hBox.hQ res s' m' hInv' hExt' hm' fun hne => ?_)
      obtain ⟨hlt, e', hgr, he'⟩ := hres hne
      exact ⟨hlt, e', hgr, fun env => by rw [he' env, hev env]⟩
  refine wp_jnz_eq_vv (fun hab => ?_) (fun _ => ?_)
  · subst hab; rw [hga] at hgb; cases hgb
    exact ret_bconst_wp hBConst hBox hm eqImm fun env => hEq env rfl
  refine wp_jnz_b
    (fun htc => ret_bconst_wp hBConst hBox hm compImm fun env => hComp env (hcomp htc env))
    fun _ => ?_
  refine wp_jnz_b (fun hta => ?_) (fun _ => wp_jnz_b (fun htb => ?_)
    (fun _ => head_wp_jump rfl rfl hJF3))
  · obtain ⟨hlt2, heva⟩ := ha_c hta
    refine wp_join_ret32 fun JR hJR => wp_ld_bb_off 2 hBox.hInv ha (by decide) hm <|
      wp_jnz_eq_vi (fun hc => head_wp_jump rfl rfl <| hJR b m1 <|
          hBox.hQ b s m1 hBox.hInv (OutDagExt.refl s) hm fun _ =>
            ⟨hb, eb, hgb, fun env => hIdA env (by rw [heva env, ndW_idx2_eq_of_eq idImm hc])⟩)
        (fun hne => hCallBNot b eb hb hgb (fun env =>
          hNotA (ndW s.outNd (5 * a.toNat + 2)) hlt2
            (fun heq => hne (BitVec.eq_of_toNat_eq (by rwa [← ndW_of_getElem _]))) env (heva env))
          JR hJR)
  · obtain ⟨hlt2, hevb⟩ := hb_c htb
    refine wp_join_ret32 fun JR hJR => wp_ld_bb_off 2 hBox.hInv hb (by decide) hm <|
      wp_jnz_eq_vi (fun hc => head_wp_jump rfl rfl <| hJR a m1 <|
          hBox.hQ a s m1 hBox.hInv (OutDagExt.refl s) hm fun _ =>
            ⟨ha, ea, hga, fun env => hIdB env (by rw [hevb env, ndW_idx2_eq_of_eq idImm hc])⟩)
        (fun hne => hCallBNot a ea ha hga (fun env =>
          hNotB (ndW s.outNd (5 * b.toNat + 2)) hlt2
            (fun heq => hne (BitVec.eq_of_toNat_eq (by rwa [← ndW_of_getElem _]))) env (hevb env))
          JR hJR)

public theorem rw_opt_gate_wp (Γ : Env)
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hBNot : Γ.Has "rw_opt_bnot" rwOptBnotSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwOptGateSpec xs m Q X → Func.wp Γ rw_opt_gate_body xs m Q X := by
  rintro ⟨stPtr, op, a0, b0, ⟨⟩⟩ mem Q X ⟨cfg, s, eT, R, rfl, hCfg, hInv, hm, hop, hwf, hdec, hQ⟩
  dsimp only [Func.wp, rw_opt_gate_body]
  obtain ⟨ha0, hb0, ea0, eb0, hga0, hgb0, hgAnd, hgXor, hgBeq, hgOr⟩ :=
    decode_gate_eq hInv hop.1 hop.2 hwf hdec
  have hBox : OptBoolCtx cfg s (fun env => eT.eval env) R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hwf hdec hQ
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p m0 => m0 = mem ∧ p.1.toNat < s.nn ∧ p.2.toNat < s.nn ∧
      ∃ ea eb : BVLogicalExpr,
        s.ndMap.get? p.1.toNat = some (.bool ea) ∧ s.ndMap.get? p.2.toNat = some (.bool eb) ∧
        ∀ env,
          (op.toNat = opGateAnd → eT.eval env = (ea.eval env && eb.eval env)) ∧
          (op.toNat = opGateXor → eT.eval env = (ea.eval env ^^ eb.eval env)) ∧
          (op.toNat = opGateBeq → eT.eval env = (ea.eval env == eb.eval env)) ∧
          (op.toNat = opGateOr → eT.eval env = (ea.eval env || eb.eval env))) ?_ ?_; rotate_left
  · intro J0 hJ0
    exact wp_jnz_ugt_vv
      (fun _ => head_wp_jump rfl rfl <|
        hJ0 (b0, a0) mem ⟨rfl, hb0, ha0, eb0, ea0, hgb0, hga0, fun env =>
          ⟨fun h => by rw [hgAnd h env, Bool.and_comm],
           fun h => by rw [hgXor h env]; cases ea0.eval env <;> cases eb0.eval env <;> rfl,
           fun h => by rw [hgBeq h env, Bool.beq_comm],
           fun h => by rw [hgOr h env, Bool.or_comm]⟩⟩)
      (fun _ => head_wp_jump rfl rfl <|
        hJ0 (a0, b0) mem ⟨rfl, ha0, hb0, ea0, eb0, hga0, hgb0,
          fun env => ⟨fun h => hgAnd h env, fun h => hgXor h env,
            fun h => hgBeq h env, fun h => hgOr h env⟩⟩)
  intro _J0 ⟨a, b⟩ m0 ⟨rfl, ha, hb, ea, eb, hga, hgb, hSem⟩
  dsimp only at ha hb ea eb hga hgb hSem ⊢
  refine wp_ld_st (by decide) hm <| wp_zext_v (by decide) <| wp_mul_vi <|
    wp_zext_v (by decide) <| wp_mul_vi <| wp_ld_bb0 hBox.hInv ha hm <| wp_cmp_eq_vi <|
    wp_ld_bb0 hBox.hInv hb hm <| wp_cmp_eq_vi ?_
  refine wp_join_state (ts := [Ty.bool]) (fun comp : Bool => (comp, ()))
    (fun comp m1 => m1 = m0 ∧ (comp = true → ∀ env, eb.eval env = !(ea.eval env))) ?_ ?_
  rotate_left
  · intro Jc hJc
    refine wp_join0_eq (fun _ => ?_) (fun Jc2 hJc2 => ?_)
    · exact wp_ld_bb0 hBox.hInv hb hm <| wp_jnz_eq_vi
        (fun hbn => wp_ld_bb_off 2 hBox.hInv hb (by decide) hm <| wp_jnz_eq_vv
          (fun hc => head_wp_jump rfl rfl <|
            hJc true m0 ⟨rfl, fun _ => outDag_bnot_comp_eq hBox.hInv hb hgb hga hbn hc⟩)
          (fun _ => head_wp_jump rfl rfl <| hJc false m0 ⟨rfl, fun h => by cases h⟩))
        (fun _ => head_wp_jump rfl rfl <| hJc false m0 ⟨rfl, fun h => by cases h⟩)
    · exact wp_ld_bb0 hBox.hInv ha hm <| wp_jnz_eq_vi
        (fun hbn => wp_ld_bb_off 2 hBox.hInv ha (by decide) hm <| wp_jnz_eq_vv
          (fun hc => head_wp_jump rfl rfl <|
            hJc true m0 ⟨rfl, fun _ env => by
              rw [outDag_bnot_comp_eq hBox.hInv ha hga hgb hbn hc env, Bool.not_not]⟩)
          (fun _ => head_wp_jump rfl rfl hJc2))
        (fun _ => head_wp_jump rfl rfl hJc2)
  intro _Jc comp m1 ⟨rfl, hcomp⟩
  refine wp_join0_eq (fun _ => ?_) (fun JF hJF => ?_)
  · have ⟨hta, _⟩ := outDag_bool_info hBox.hInv ha hga
    have ⟨htb, _⟩ := outDag_bool_info hBox.hInv hb hgb
    have hwf := nodeArgsOk_gate (inBs := cfg.inBs) (nc := s.nc) (op := op.toNat)
      hop.1 hop.2 ha hb hta htb
    let g := opToGate op.toNat
    have hdec : decodeNode cfg.vars s.cwMap s.ndMap op.toNat 1 a.toNat b.toNat 0 =
        some (.bool (.gate g ea eb)) := by
      rw [decodeNode_gate _ _ _ hop.1 hop.2]
      exact mkGateNode_eq_some.mpr ⟨rfl, _, _, hga, hgb, rfl⟩
    refine head_wp_call_ret rfl rfl (hRaw (cfg.stPtr, op, 1#32, a, b, 0#32, ()) m1 _ X
      ⟨cfg, s, .bool (.gate g ea eb), R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩)
    intro res s' m' hInv' hExt' hm' hres
    refine hBox.hQ res s' m' hInv' hExt' hm' fun hne => ?_
    obtain ⟨hlt, hgr⟩ := hres hne
    refine ⟨hlt, .gate g ea eb, hgr, fun env => ?_⟩
    rcases gate_op_cases hop.1 hop.2 with h | h | h | h
    · rw [(hSem env).1 h]; dsimp only [g]; rw [h]; rfl
    · rw [(hSem env).2.1 h]; dsimp only [g]; rw [h]; rfl
    · rw [(hSem env).2.2.1 h]; dsimp only [g]; rw [h]; rfl
    · rw [(hSem env).2.2.2 h]; dsimp only [g]; rw [h]; rfl
  have hRetA : (∀ env, ea.eval env = eT.eval env) → Q (a, ()) m1 := fun hev =>
    hBox.hQ a s m1 hBox.hInv (OutDagExt.refl s) hm fun _ => ⟨ha, ea, hga, hev⟩
  have hRetB : (∀ env, eb.eval env = eT.eval env) → Q (b, ()) m1 := fun hev =>
    hBox.hQ b s m1 hBox.hInv (OutDagExt.refl s) hm fun _ => ⟨hb, eb, hgb, hev⟩
  have ha_c := outDag_bconst_of_beq hBox.hInv ha hga (hbi := outDag_nd0_lt hBox.hInv ha)
  have hb_c := outDag_bconst_of_beq hBox.hInv hb hgb (hbi := outDag_nd0_lt hBox.hInv hb)
  refine wp_jnz_eq_vi (fun hop27 => ?_) (fun hne27 => ?_)
  · have h27 : op.toNat = opGateAnd := by rw [hop27]; rfl
    refine wp_jnz_eq_vv (fun hab => ?_) (fun _ => ?_)
    · dsimp only at hab; subst hab; rw [hga] at hgb; cases hgb
      exact head_wp_ret rfl <| hRetA fun env => by rw [(hSem env).1 h27, Bool.and_self]
    refine wp_jnz_b (fun htc => ret_bconst_wp hBConst hBox hm 0#32 fun env => by
        rw [(hSem env).1 h27, hcomp htc env]; cases ea.eval env <;> rfl) fun _ => ?_
    refine wp_jnz_b (fun hta => ?_) (fun _ => wp_jnz_b (fun htb => ?_)
      (fun _ => head_wp_jump rfl rfl hJF))
    · obtain ⟨hlt2, heva⟩ := ha_c hta
      refine wp_join_ret32 fun JR hJR => wp_ld_bb_off 2 hBox.hInv ha (by decide) hm <|
        wp_jnz_eq_vi
          (fun hc => head_wp_jump rfl rfl <| hJR a m1 <| hRetA fun env => by
            rw [(hSem env).1 h27, heva env, ndW_idx2_eq_of_eq 0#32 hc]; rfl)
          (fun hc => head_wp_jump rfl rfl <| hJR b m1 <| hRetB fun env => by
            rw [(hSem env).1 h27, heva env, ndW_idx2_one_of_ne_zero hlt2 hc]
            cases eb.eval env <;> rfl)
    · obtain ⟨hlt2, hevb⟩ := hb_c htb
      refine wp_join_ret32 fun JR hJR => wp_ld_bb_off 2 hBox.hInv hb (by decide) hm <|
        wp_jnz_eq_vi
          (fun hc => head_wp_jump rfl rfl <| hJR b m1 <| hRetB fun env => by
            rw [(hSem env).1 h27, hevb env, ndW_idx2_eq_of_eq 0#32 hc]
            cases ea.eval env <;> rfl)
          (fun hc => head_wp_jump rfl rfl <| hJR a m1 <| hRetA fun env => by
            rw [(hSem env).1 h27, hevb env, ndW_idx2_one_of_ne_zero hlt2 hc]
            cases ea.eval env <;> rfl)
  refine wp_join0_eq (fun _ => head_wp_jump rfl rfl hJF) fun JF2 hJF2 => ?_
  refine wp_jnz_eq_vi (fun hop30 => ?_) (fun hne30 => ?_)
  · have h30 : op.toNat = opGateOr := by rw [hop30]; rfl
    refine wp_jnz_eq_vv (fun hab => ?_) (fun _ => ?_)
    · dsimp only at hab; subst hab; rw [hga] at hgb; cases hgb
      exact head_wp_ret rfl <| hRetA fun env => by rw [(hSem env).2.2.2 h30, Bool.or_self]
    refine wp_jnz_b (fun htc => ret_bconst_wp hBConst hBox hm 1#32 fun env => by
        rw [(hSem env).2.2.2 h30, hcomp htc env]; cases ea.eval env <;> rfl) fun _ => ?_
    refine wp_jnz_b (fun hta => ?_) (fun _ => wp_jnz_b (fun htb => ?_)
      (fun _ => head_wp_jump rfl rfl hJF2))
    · obtain ⟨hlt2, heva⟩ := ha_c hta
      refine wp_join_ret32 fun JR hJR => wp_ld_bb_off 2 hBox.hInv ha (by decide) hm <|
        wp_jnz_eq_vi
          (fun hc => head_wp_jump rfl rfl <| hJR a m1 <| hRetA fun env => by
            rw [(hSem env).2.2.2 h30, heva env, ndW_idx2_eq_of_eq 1#32 hc]; rfl)
          (fun hc => head_wp_jump rfl rfl <| hJR b m1 <| hRetB fun env => by
            rw [(hSem env).2.2.2 h30, heva env, ndW_idx2_zero_of_ne_one hlt2 hc]
            cases eb.eval env <;> rfl)
    · obtain ⟨hlt2, hevb⟩ := hb_c htb
      refine wp_join_ret32 fun JR hJR => wp_ld_bb_off 2 hBox.hInv hb (by decide) hm <|
        wp_jnz_eq_vi
          (fun hc => head_wp_jump rfl rfl <| hJR b m1 <| hRetB fun env => by
            rw [(hSem env).2.2.2 h30, hevb env, ndW_idx2_eq_of_eq 1#32 hc]
            cases ea.eval env <;> rfl)
          (fun hc => head_wp_jump rfl rfl <| hJR a m1 <| hRetA fun env => by
            rw [(hSem env).2.2.2 h30, hevb env, ndW_idx2_zero_of_ne_one hlt2 hc]
            cases ea.eval env <;> rfl)
  refine wp_join0_eq (fun _ => head_wp_jump rfl rfl hJF2) fun JF3 hJF3 => ?_
  refine wp_jnz_eq_vi (fun hop28 => ?_) (fun hne28 => ?_)
  · have h28 : op.toNat = opGateXor := by rw [hop28]; rfl
    exact opt_gate_xor_beq_arm_wp hBConst hBNot hBox hm ha hb hga hgb hcomp ha_c hb_c
      (fun env heq => by rw [(hSem env).2.1 h28, heq]; cases eb.eval env <;> rfl)
      (fun env hcp => by rw [(hSem env).2.1 h28, hcp]; cases ea.eval env <;> rfl)
      (fun env he => by rw [(hSem env).2.1 h28, he]; cases eb.eval env <;> rfl)
      (fun v hv hne env he => by
        rcases eq_zero_or_one_of_lt_two hv with rfl | rfl
        · exact absurd rfl hne
        · rw [(hSem env).2.1 h28, he]; cases eb.eval env <;> rfl)
      (fun env he => by rw [(hSem env).2.1 h28, he]; cases ea.eval env <;> rfl)
      (fun v hv hne env he => by
        rcases eq_zero_or_one_of_lt_two hv with rfl | rfl
        · exact absurd rfl hne
        · rw [(hSem env).2.1 h28, he]; cases ea.eval env <;> rfl)
      hJF3
  · have h29 : op.toNat = opGateBeq := by
      rcases gate_op_cases hop.1 hop.2 with h | h | h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) hne27
      · exact absurd (BitVec.eq_of_toNat_eq h) hne28
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq h) hne30
    exact opt_gate_xor_beq_arm_wp hBConst hBNot hBox hm ha hb hga hgb hcomp ha_c hb_c
      (fun env heq => by rw [(hSem env).2.2.1 h29, heq]; cases eb.eval env <;> rfl)
      (fun env hcp => by rw [(hSem env).2.2.1 h29, hcp]; cases ea.eval env <;> rfl)
      (fun env he => by rw [(hSem env).2.2.1 h29, he]; cases eb.eval env <;> rfl)
      (fun v hv hne env he => by
        rcases eq_zero_or_one_of_lt_two hv with rfl | rfl
        · rw [(hSem env).2.2.1 h29, he]; cases eb.eval env <;> rfl
        · exact absurd rfl hne)
      (fun env he => by rw [(hSem env).2.2.1 h29, he]; cases ea.eval env <;> rfl)
      (fun v hv hne env he => by
        rcases eq_zero_or_one_of_lt_two hv with rfl | rfl
        · rw [(hSem env).2.2.1 h29, he]; cases ea.eval env <;> rfl
        · exact absurd rfl hne)
      hJF3

public theorem rw_opt_ite_wp (Γ : Env)
    (hBNot : Γ.Has "rw_opt_bnot" rwOptBnotSpec)
    (hGate : Γ.Has "rw_opt_gate" rwOptGateSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwOptIteSpec xs m Q X → Func.wp Γ rw_opt_ite_body xs m Q X := by
  rintro ⟨stPtr, d0, l0, r0, ⟨⟩⟩ mem Q X
    ⟨cfg, s, ed0, el0, er0, R, rfl, hCfg, hInv, hm, hd0, hl0, hr0, hgd0, hgl0, hgr0, hQ⟩
  dsimp only [Func.wp, rw_opt_ite_body]
  let fT : BVExpr.Assignment → Bool :=
    fun env => if ed0.eval env then el0.eval env else er0.eval env
  have hd0_nd2 := outDag_nd_off_lt hInv hd0 (d := 2) (by decide)
  have hBox : OptBoolCtx cfg s fT R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  refine wp_ld_st (by decide) hm ?_
  refine wp_join_state (ts := [i32, i32, i32])
    (fun p : BitVec 32 × BitVec 32 × BitVec 32 => (p.1, p.2.1, p.2.2, ()))
    (fun p m0 => m0 = mem ∧ p.1.toNat < s.nn ∧ p.2.1.toNat < s.nn ∧ p.2.2.toNat < s.nn ∧
      ∃ ed el er : BVLogicalExpr,
        s.ndMap.get? p.1.toNat = some (.bool ed) ∧
        s.ndMap.get? p.2.1.toNat = some (.bool el) ∧
        s.ndMap.get? p.2.2.toNat = some (.bool er) ∧
        ∀ env, (if ed.eval env then el.eval env else er.eval env) = fT env) ?_ ?_; rotate_left
  · intro J0 hJ0
    refine wp_ld_nd0 hBox.hInv hd0 hm <| wp_jnz_eq_vi (fun hc => ?_) (fun _ =>
      head_wp_jump rfl rfl <|
        hJ0 (d0, l0, r0) mem ⟨rfl, hd0, hl0, hr0, ed0, el0, er0, hgd0, hgl0, hgr0, fun _ => rfl⟩)
    refine wp_ld_nd_off 2 hBox.hInv hd0 (by decide) hm <| head_wp_jump rfl rfl ?_
    obtain ⟨hx_lt, ex, hgx, hevd⟩ := outDag_inv_bnot hBox.hInv hd0 hgd0 (ndW_eq_of_getElem hc)
    refine hJ0 (s.outNd[5 * d0.toNat + 2]'hd0_nd2, r0, l0) mem
      ⟨rfl, ?_, hr0, hl0, ex, er0, el0, ?_, hgr0, hgl0, ?_⟩
    · rw [← ndW_of_getElem hd0_nd2]; exact Nat.lt_trans hx_lt hd0
    · rw [← ndW_of_getElem hd0_nd2]; exact hgx
    · intro env; dsimp only [fT]; rw [hevd env]; cases ex.eval env <;> rfl
  intro _J0 ⟨d, l, r⟩ m0 ⟨rfl, hd, hl, hr, ed, el, er, hgd, hgl, hgr, hSem⟩
  dsimp only at hd hl hr ed el er hgd hgl hgr hSem ⊢
  have hCallGate : ∀ (op32 x y : BitVec 32) (s1 : RwState) (m1 : Mem 64)
      (ex ey : BVLogicalExpr) (g : Gate),
      OutDagInv cfg s1 → OutDagExt s s1 → (RwMem cfg s1 ⋆ R) m1 →
      (op32 = 27#32 ∧ g = .and ∨ op32 = 30#32 ∧ g = .or) →
      x.toNat < s1.nn → y.toNat < s1.nn →
      s1.ndMap.get? x.toNat = some (.bool ex) → s1.ndMap.get? y.toNat = some (.bool ey) →
      (∀ env, Gate.eval g (ex.eval env) (ey.eval env) = fT env) →
      wp Γ Q X (callRet [i64, i32, i32, i32] "rw_opt_gate"
        (.var cfg.stPtr, .var op32, .var x, .var y, ())) m1 :=
    fun op32 x y s1 m1 ex ey g hInv1 hExt1 hm1 hopg hx hy hgx hgy hev => by
      have ⟨htx, _⟩ := outDag_bool_info hInv1 hx hgx
      have ⟨hty, _⟩ := outDag_bool_info hInv1 hy hgy
      have hlo : opGateAnd ≤ op32.toNat := by rcases hopg with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      have hhi : op32.toNat ≤ opGateOr := by rcases hopg with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      have hwf := nodeArgsOk_gate (inBs := cfg.inBs) (nc := s1.nc) (op := op32.toNat)
        hlo hhi hx hy htx hty
      have hdec : decodeNode cfg.vars s1.cwMap s1.ndMap op32.toNat 1 x.toNat y.toNat 0 =
          some (.bool (.gate g ex ey)) := by
        rcases hopg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact mkGateNode_eq_some.mpr ⟨rfl, _, _, hgx, hgy, rfl⟩
      refine head_wp_call_ret rfl rfl (hGate (cfg.stPtr, op32, x, y, ()) m1 _ X
        ⟨cfg, s1, .gate g ex ey, R, rfl, hBox.hCfg, hInv1, hm1, ⟨hlo, hhi⟩, hwf, hdec, ?_⟩)
      intro res s2 m2 hInv2 hExt2 hm2 hres
      refine hBox.hQ res s2 m2 hInv2 (hExt1.trans hExt2) hm2 fun hne => ?_
      obtain ⟨hlt, e', hgr', he'⟩ := hres hne
      exact ⟨hlt, e', hgr', fun env => by rw [he' env]; exact hev env⟩
  refine wp_ld_nd0 hBox.hInv hd hm <| wp_jnz_eq_vi (fun hc => ?_) (fun _ => ?_)
  · obtain ⟨hlt2, hevd⟩ := outDag_bconst_of_idx0 hBox.hInv hd hgd hc
    refine wp_join_ret32 fun JR hJR => wp_ld_nd_off 2 hBox.hInv hd (by decide) hm <|
      wp_jnz_ne_vi
        (fun hne => head_wp_jump rfl rfl <| hJR l m0 <|
          hBox.hQ l s m0 hBox.hInv (OutDagExt.refl s) hm fun _ =>
            ⟨hl, el, hgl, fun env => by
              rw [← hSem env, hevd env, ndW_idx2_one_of_ne_zero hlt2 hne]; rfl⟩)
        (fun hz => head_wp_jump rfl rfl <| hJR r m0 <|
          hBox.hQ r s m0 hBox.hInv (OutDagExt.refl s) hm fun _ =>
            ⟨hr, er, hgr, fun env => by
              rw [← hSem env, hevd env, ndW_idx2_eq_of_eq 0#32 hz]; rfl⟩)
  refine wp_jnz_eq_vv (fun hlr => ?_) (fun _ => ?_)
  · dsimp only at hlr; subst hlr; rw [hgl] at hgr; cases hgr
    exact head_wp_ret rfl <| hBox.hQ l s m0 hBox.hInv (OutDagExt.refl s) hm fun _ =>
      ⟨hl, el, hgl, fun env => by rw [← hSem env]; cases ed.eval env <;> rfl⟩
  refine wp_ld_nd0 hBox.hInv hl hm <| wp_cmp_eq_vi <| wp_ld_nd0 hBox.hInv hr hm <| wp_cmp_eq_vi ?_
  have hl_c := outDag_bconst_of_beq hBox.hInv hl hgl (hbi := outDag_nd0_lt hBox.hInv hl)
  have hr_c := outDag_bconst_of_beq hBox.hInv hr hgr (hbi := outDag_nd0_lt hBox.hInv hr)
  refine wp_join0_eq (fun _ => ?_) (fun JE1 hJE1 => ?_); rotate_left
  · refine wp_jnz_b (fun hlc => wp_jnz_b (fun hrc => ?_) (fun _ => head_wp_jump rfl rfl hJE1))
      (fun _ => head_wp_jump rfl rfl hJE1)
    obtain ⟨hltl, hevl⟩ := hl_c hlc
    obtain ⟨hltr, hevr⟩ := hr_c hrc
    refine wp_ld_nd_off 2 hBox.hInv hl (by decide) hm <|
      wp_ld_nd_off 2 hBox.hInv hr (by decide) hm <| wp_jnz_eq_vv (fun hc => ?_) (fun hne => ?_)
    · exact head_wp_ret rfl <| hBox.hQ l s m0 hBox.hInv (OutDagExt.refl s) hm fun _ =>
        ⟨hl, el, hgl, fun env => by
          rw [← hSem env, hevl env, hevr env, ndW_idx2_eq_idx2_canon (x := l) (y := r) hc]
          cases ed.eval env <;> rfl⟩
    · have hne_v := ndW_idx2_ne_idx2 (x := l) (y := r) hne
      refine wp_join_ret32 fun JR hJR => wp_ld_nd_off 2 hBox.hInv hl (by decide) hm <|
        wp_jnz_ne_vi (fun hc => ?_) (fun hc => ?_)
      · have hvl1 := ndW_idx2_one_of_ne_zero (x := l) hltl hc
        have hvr0 : ndW s.outNd (5 * r.toNat + 2) = 0 := by
          rcases eq_zero_or_one_of_lt_two hltr with h | h
          · exact h
          · exact absurd (hvl1.trans h.symm) hne_v
        exact head_wp_jump rfl rfl <| hJR d m0 <|
          hBox.hQ d s m0 hBox.hInv (OutDagExt.refl s) hm fun _ =>
            ⟨hd, ed, hgd, fun env => by
              rw [← hSem env, hevl env, hevr env, hvl1, hvr0]; cases ed.eval env <;> rfl⟩
      · have hvl0 := ndW_idx2_eq_of_eq (x := l) 0#32 hc
        have hvr1 : ndW s.outNd (5 * r.toNat + 2) = 1 := by
          rcases eq_zero_or_one_of_lt_two hltr with h | h
          · exact absurd (hvl0.trans h.symm) hne_v
          · exact h
        refine head_wp_call rfl (hBNot (cfg.stPtr, d, ()) m0 _ X
          ⟨cfg, s, ed, R, rfl, hBox.hCfg, hBox.hInv, hm, hd, hgd, ?_⟩)
        intro res s' m' hInv' hExt' hm' hres
        refine head_wp_jump rfl rfl <| hJR res m' (hBox.hQ res s' m' hInv' hExt' hm' fun hne' => ?_)
        obtain ⟨hlt, e', hgr', he'⟩ := hres hne'
        exact ⟨hlt, e', hgr', fun env => by
          rw [he' env, ← hSem env, hevl env, hevr env, hvl0, hvr1]; cases ed.eval env <;> rfl⟩
  refine wp_jnz_b (fun hlc => ?_) (fun _ => wp_jnz_b (fun hrc => ?_) (fun _ => ?_))
  · obtain ⟨hltl, hevl⟩ := hl_c hlc
    refine wp_ld_nd_off 2 hBox.hInv hl (by decide) hm <| wp_jnz_ne_vi (fun hc => ?_) (fun hc => ?_)
    · exact hCallGate 30#32 d r s m0 ed er .or hBox.hInv (OutDagExt.refl s) hm
        (.inr ⟨rfl, rfl⟩) hd hr hgd hgr fun env => by
          rw [← hSem env, hevl env, ndW_idx2_one_of_ne_zero hltl hc]; cases ed.eval env <;> rfl
    · refine head_wp_call rfl (hBNot (cfg.stPtr, d, ()) m0 _ X
        ⟨cfg, s, ed, R, rfl, hBox.hCfg, hBox.hInv, hm, hd, hgd, ?_⟩)
      intro nd_d s1 m1a hInv1 hExt1 hm1 hres1
      refine wp_jnz_eq_vi
        (fun _ => head_wp_ret rfl <| hBox.hQ rwErr s1 m1a hInv1 hExt1 hm1 fun h => (h rfl).elim)
        (fun hne => ?_)
      obtain ⟨hnd_lt, end_d, hgnd, hevnd⟩ := hres1 hne
      have hr1 : r.toNat < s1.nn := Nat.lt_of_lt_of_le hr hExt1.nnLe
      have hgr1 : s1.ndMap.get? r.toNat = some (.bool er) := by
        rw [(hExt1.ndEq r.toNat hr).2]; exact hgr
      exact hCallGate 27#32 nd_d r s1 m1a end_d er .and hInv1 hExt1 hm1
        (.inl ⟨rfl, rfl⟩) hnd_lt hr1 hgnd hgr1 fun env => by
          rw [← hSem env, hevl env, ndW_idx2_eq_of_eq 0#32 hc, hevnd env]
          cases ed.eval env <;> rfl
  · obtain ⟨hltr, hevr⟩ := hr_c hrc
    refine wp_ld_nd_off 2 hBox.hInv hr (by decide) hm <| wp_jnz_eq_vi (fun hc => ?_) (fun hc => ?_)
    · exact hCallGate 27#32 d l s m0 ed el .and hBox.hInv (OutDagExt.refl s) hm
        (.inl ⟨rfl, rfl⟩) hd hl hgd hgl fun env => by
          rw [← hSem env, hevr env, ndW_idx2_eq_of_eq 0#32 hc]
          cases ed.eval env <;> cases el.eval env <;> rfl
    · refine head_wp_call rfl (hBNot (cfg.stPtr, d, ()) m0 _ X
        ⟨cfg, s, ed, R, rfl, hBox.hCfg, hBox.hInv, hm, hd, hgd, ?_⟩)
      intro nd_d s1 m1a hInv1 hExt1 hm1 hres1
      refine wp_jnz_eq_vi
        (fun _ => head_wp_ret rfl <| hBox.hQ rwErr s1 m1a hInv1 hExt1 hm1 fun h => (h rfl).elim)
        (fun hne => ?_)
      obtain ⟨hnd_lt, end_d, hgnd, hevnd⟩ := hres1 hne
      have hl1 : l.toNat < s1.nn := Nat.lt_of_lt_of_le hl hExt1.nnLe
      have hgl1 : s1.ndMap.get? l.toNat = some (.bool el) := by
        rw [(hExt1.ndEq l.toNat hl).2]; exact hgl
      exact hCallGate 30#32 nd_d l s1 m1a end_d el .or hInv1 hExt1 hm1
        (.inr ⟨rfl, rfl⟩) hnd_lt hl1 hgnd hgl1 fun env => by
          rw [← hSem env, hevr env, ndW_idx2_one_of_ne_zero hltr hc, hevnd env]
          cases ed.eval env <;> cases el.eval env <;> rfl
  · have ⟨htd, _⟩ := outDag_bool_info hBox.hInv hd hgd
    have ⟨htl, _⟩ := outDag_bool_info hBox.hInv hl hgl
    have ⟨htr, _⟩ := outDag_bool_info hBox.hInv hr hgr
    have hwf := nodeArgsOk_ite (inBs := cfg.inBs) (nc := s.nc) hd hl hr htd htl htr
    have hdec : decodeNode cfg.vars s.cwMap s.ndMap 31 1 d.toNat l.toNat r.toNat =
        some (.bool (.ite ed el er)) := by rw [decodeNode_ite, hgd, hgl, hgr]
    refine head_wp_call_ret rfl rfl (hRaw (cfg.stPtr, 31#32, 1#32, d, l, r, ()) m0 _ X
      ⟨cfg, s, .bool (.ite ed el er), R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩)
    intro res s' m' hInv' hExt' hm' hres
    refine hBox.hQ res s' m' hInv' hExt' hm' fun hne => ?_
    obtain ⟨hlt, hgr'⟩ := hres hne
    exact ⟨hlt, .ite ed el er, hgr', fun env => by
      rw [← hSem env]; dsimp only [BVLogicalExpr.eval]; cases ed.eval env <;> rfl⟩

public theorem rw_opt_ult_lsb_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hEq : Γ.Has "rw_opt_eq" rwOptEqSpec)
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwOptUltLsbSpec xs m Q X → Func.wp Γ rw_opt_ult_lsb_body xs m Q X := by
  rintro ⟨stPtr, op, a, b, ⟨⟩⟩ mem Q X ⟨cfg, s, eT, R, rfl, hCfg, hInv, hm, hop, hwf, hdec, hQ⟩
  dsimp only [Func.wp, rw_opt_ult_lsb_body]
  obtain ⟨ha, aw, ea, hga, hwa, hUlt, hLsb⟩ := decode_ult_lsb_eq hInv hop hwf hdec
  have ha_nd1 := outDag_nd_off_lt hInv ha (d := 1) (by decide)
  have ⟨ha_ok0, ha_ok1⟩ := outDag_ok_bounds hInv ha
  have haw_el : (s.outNd[5 * a.toNat + 1]'ha_nd1).toNat = aw := by
    rw [← ndW_of_getElem ha_nd1, hwa]
  have hBox : OptBoolCtx cfg s (fun env => eT.eval env) R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  refine wp_ld_st (by decide) hm <| wp_ld_nd_off 1 hBox.hInv ha (by decide) hm <|
    wp_ld_st (by decide) hm <| wp_ld_st (by decide) hm ?_
  generalize haw_eq : s.outNd[5 * a.toNat + 1]'ha_nd1 = aw32
  have haw_nat : aw32.toNat = aw := by rw [← haw_eq, haw_el]
  refine wp_jnz_eq_vi (fun hop23 => ?_) (fun hne23 => ?_)
  · have h23 : op.toNat = opUlt := by rw [hop23]; rfl
    obtain ⟨hb, eb, hgb, hevu⟩ := hUlt h23
    have ⟨hb_ok0, hb_ok1⟩ := outDag_ok_bounds hBox.hInv hb
    refine wp_jnz_eq_vv (fun hab => ?_) (fun _ => ?_)
    · subst hab; rw [hga] at hgb; cases hgb
      exact ret_bconst_wp hBConst hBox hm 0#32 fun env => by rw [hevu env, rw_ult_self]; rfl
    refine wp_join0_eq (fun _ => ?_) (fun JF hJF => ?_)
    · rw [h23] at hwf hdec
      refine head_wp_call_ret rfl rfl (hRaw (cfg.stPtr, 23#32, 1#32, a, b, 0#32, ()) mem _ X
        ⟨cfg, s, .bool eT, R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩)
      intro res s' m' hInv' hExt' hm' hres
      refine hBox.hQ res s' m' hInv' hExt' hm' fun hne => ?_
      obtain ⟨hlt, hgr⟩ := hres hne; exact ⟨hlt, eT, hgr, fun _ => rfl⟩
    refine wp_jnz_ule_vi (fun haw64' => ?_) (fun _ => head_wp_jump rfl rfl hJF)
    have haw64 : aw ≤ 64 := haw_nat ▸ haw64'
    have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
    have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.hInv hb hgb
    refine wp_call_mask64 hMask ?_
    rw [haw_nat]
    refine wp_ld_ok1 hBox.hInv ha hm <| wp_and_vv <|
      wp_ld_ok0 hBox.hInv ha hm <| wp_not_v <| wp_and_vv <|
      wp_ld_ok1 hBox.hInv hb hm <| wp_and_vv <|
      wp_ld_ok0 hBox.hInv hb hm <| wp_not_v <| wp_and_vv <|
      wp_jnz_ult_vv (fun hlt => ?_) (fun _ => wp_jnz_uge_vv (fun hge => ?_) (fun _ => ?_))
    · rw [ok_getElem_eq_getD ha_ok0, ok_getElem_eq_getD hb_ok1] at hlt
      exact ret_bconst_wp hBConst hBox hm 1#32 fun env => by
        rw [hevu env, kb_ult_true haw64 (hkba env) (hkbb env) hlt]; rfl
    · rw [ok_getElem_eq_getD hb_ok0, ok_getElem_eq_getD ha_ok1] at hge
      exact ret_bconst_wp hBConst hBox hm 0#32 fun env => by
        rw [hevu env, kb_ult_false haw64 (hkba env) (hkbb env) hge]; rfl
    · refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm ha fun isca hisca =>
        wp_jnz_b (fun hta => wp_jnz_eq_vi (fun hmin0 => ?_)
            (fun _ => head_wp_jump rfl rfl hJF))
          (fun _ => head_wp_jump rfl rfl hJF)
      rw [haw_nat] at hisca
      have ⟨_, hfa⟩ := hisca hta
      have hcva := outDag_const_val hBox.hInv ha haw64 hga hfa
      refine head_wp_call rfl (hEq (cfg.stPtr, b, a, ()) mem _ X
        ⟨cfg, s, aw, eb, ea, R, rfl, hBox.hCfg, hBox.hInv, hm, hb, ha, hgb, hga, ?_⟩)
      intro eq0 s1 m1 hInv1 hExt1 hm1 hres1
      refine wp_jnz_eq_vi
        (fun _ => head_wp_ret rfl <| hBox.hQ rwErr s1 m1 hInv1 hExt1 hm1 fun h => (h rfl).elim)
        (fun hne => ?_)
      obtain ⟨heq_lt, eeq, hgeq, heveq⟩ := hres1 hne
      have ⟨hteq, _⟩ := outDag_bool_info hInv1 heq_lt hgeq
      have hwf_bn := nodeArgsOk_bnot (inBs := cfg.inBs) (nc := s1.nc) heq_lt hteq
      have hdec_bn : decodeNode cfg.vars s1.cwMap s1.ndMap 26 1 eq0.toNat 0 0 =
          some (.bool (.not eeq)) := by rw [decodeNode_bnot, hgeq]
      refine head_wp_call_ret rfl rfl (hRaw (cfg.stPtr, 26#32, 1#32, eq0, 0#32, 0#32, ()) m1 _ X
        ⟨cfg, s1, .bool (.not eeq), R, rfl, hBox.hCfg, hInv1, hm1, hwf_bn, hdec_bn, ?_⟩)
      intro res s2 m2 hInv2 hExt2 hm2 hres2
      refine hBox.hQ res s2 m2 hInv2 (hExt1.trans hExt2) hm2 fun hner => ?_
      obtain ⟨hltr, hgr⟩ := hres2 hner
      refine ⟨hltr, .not eeq, hgr, fun env => ?_⟩
      change (!eeq.eval env) = eT.eval env
      dsimp only at hmin0
      rw [heveq env, hevu env, hcva env, ← ok_getElem_eq_getD ha_ok1, hmin0]
      exact (rw_zero_ult (eb.eval env)).symm
  · have h24 : op.toNat = opGetLsbD := by
      rcases hop with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) hne23
      · exact h
    have hevl := hLsb h24
    refine wp_jnz_uge_vv (fun hge' => ?_) (fun hblt' => ?_)
    · exact ret_bconst_wp hBConst hBox hm 0#32 fun env => by
        rw [hevl env, BitVec.getLsbD_of_ge _ _ (haw_nat ▸ hge')]; rfl
    have hblt : b.toNat < aw := haw_nat ▸ hblt'
    refine wp_join0_eq (fun _ => ?_) (fun JF hJF => ?_)
    · rw [h24] at hwf hdec
      refine head_wp_call_ret rfl rfl (hRaw (cfg.stPtr, 24#32, 1#32, a, b, 0#32, ()) mem _ X
        ⟨cfg, s, .bool eT, R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩)
      intro res s' m' hInv' hExt' hm' hres
      refine hBox.hQ res s' m' hInv' hExt' hm' fun hne => ?_
      obtain ⟨hlt, hgr⟩ := hres hne; exact ⟨hlt, eT, hgr, fun _ => rfl⟩
    refine wp_jnz_ule_vi (fun haw64' => ?_) (fun _ => head_wp_jump rfl rfl hJF)
    have haw64 : aw ≤ 64 := haw_nat ▸ haw64'
    have hb64 : b.toNat < 64 := Nat.lt_of_lt_of_le hblt haw64
    have hbmod : (b.setWidth 64).toNat % 64 = b.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hb64 (by decide)),
        Nat.mod_eq_of_lt hb64]
    have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
    refine wp_ld_ok0 hBox.hInv ha hm <| wp_zext_v (by decide) <|
      head_wp_lshr_imm rfl hbmod <| wp_and_vi <| wp_jnz_ne_vi (fun hne => ?_) (fun _ => ?_)
    · rw [ok_getElem_eq_getD ha_ok0] at hne
      exact ret_bconst_wp hBConst hBox hm 0#32 fun env => by
        rw [hevl env, (kb_getLsbD_bit haw64 hblt (hkba env)).1 hne]; rfl
    · refine wp_ld_ok1 hBox.hInv ha hm <| wp_zext_v (by decide) <|
        head_wp_lshr_imm rfl hbmod <| wp_and_vi <|
        wp_jnz_ne_vi (fun hne => ?_) (fun _ => head_wp_jump rfl rfl hJF)
      rw [ok_getElem_eq_getD ha_ok1] at hne
      exact ret_bconst_wp hBConst hBox hm 1#32 fun env => by
        rw [hevl env, (kb_getLsbD_bit haw64 hblt (hkba env)).2 hne]; rfl

end LeanQbe.T.Examples.Bitblast.Rewrite
