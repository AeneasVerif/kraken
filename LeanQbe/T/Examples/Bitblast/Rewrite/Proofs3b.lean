/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs2a
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.C0Step

/-!
# `Bitblast.Rewrite.Proofs3b`: WP Proofs for `rw_opt_bnot`, `rw_opt_gate`, `rw_opt_ite`,
& `rw_opt_ult_lsb`

Exports all `5` predicate/boolean contracts (`rwOptEqSpec`, `rwOptUltLsbSpec`, `rwOptBnotSpec`,
`rwOptGateSpec`, `rwOptIteSpec`) plus shared boolean WP helpers (`OptBoolCtx`, `ret_bconst_wp`,
`ret_eq_raw_wp`) and proves `Func.wp` (`<= std3`, `0` `sorry`) for `rw_opt_bnot`, `rw_opt_gate`,
`rw_opt_ite`, and `rw_opt_ult_lsb`. (`rw_opt_eq_wp` is in `Rewrite.Proofs3c`.)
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
  sym =>
    fsteps_nogrp
    ftactic =>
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
      some (.bool (.literal (.bin ex .eq ey))) := by
    rw [decodeNode_22]; unfold mkPredBin; simp [hgx, hgy]
  refine wp_call_of_spec _ _ (hRaw (cfg.stPtr, 22#32, 1#32, x, y, 0#32, ()) m _ X ?_)
  refine ⟨cfg, s1, .bool (.literal (.bin ex .eq ey)), R,
    rfl, hBox.hCfg, hInv1, hm, hwf, hdec, ?_⟩
  intro res s2 m2 hInv2 hExt2 hm2 hres
  sym =>
    fsteps_nogrp
    ftactic =>
      refine hBox.hQ res s2 m2 hInv2 (hExt1.trans hExt2) hm2 ?_
      intro hne; obtain ⟨hlt, hgr⟩ := hres hne
      exact ⟨hlt, .literal (.bin ex .eq ey), hgr, fun env => hev env⟩

end

/-! ## 3. Pure Decode & Bit Helpers -/

private theorem kb_getLsbD_bit {w b : Nat} {k0 k1 : BitVec 64} {v : BitVec w}
    (hw : w ≤ 64) (hb : b < w) (hkb : KnownBitsSound w k0 k1 v) :
    (((k0 >>> b) &&& 1#64) ≠ 0#64 → v.getLsbD b = false) ∧
    (((k1 >>> b) &&& 1#64) ≠ 0#64 → v.getLsbD b = true) := by
  have hbit : ∀ x : BitVec 64, ((x >>> b) &&& 1#64) ≠ 0#64 → x.getLsbD b = true := by
    intro x hne
    cases hx : x.getLsbD b
    · exfalso; apply hne; apply BitVec.eq_of_getLsbD_eq; intro j hj
      cases j with
      | zero => simp [hx]
      | succ k => simp [BitVec.getLsbD_and]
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
  · have ⟨ha, hb, _, _, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.1 ⟨by decide, by decide⟩
    rw [show opUlt = 23 from rfl, decodeNode_23] at hdec
    unfold mkPredBin at hdec
    cases hnda : s.ndMap.get? a with
    | none => rw [hnda] at hdec; cases hdec
    | some nda => cases nda with
      | bool _ => rw [hnda] at hdec; cases hdec
      | bv wa ea => cases hndb : s.ndMap.get? b with
        | none => rw [hnda, hndb] at hdec; cases hdec
        | some ndb => cases ndb with
          | bool _ => rw [hnda, hndb] at hdec; cases hdec
          | bv wb eb =>
            rw [hnda, hndb] at hdec; dsimp only at hdec
            split at hdec
            · rename_i heq; subst heq; cases hdec
              have hwa := (outDag_bv_info hInv ha hnda).2.1
              exact ⟨ha, wb, ea, rfl, hwa, fun _ => ⟨hb, eb, rfl, fun _ => rfl⟩,
                fun h => by cases h⟩
            · cases hdec
  · have ⟨ha, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    rw [show opGetLsbD = 24 from rfl, decodeNode_24] at hdec
    have h11 : Nat.beq 1 1 = true := rfl
    rw [h11] at hdec; dsimp only at hdec
    cases hnda : s.ndMap.get? a with
    | none => rw [hnda] at hdec; cases hdec
    | some nda => cases nda with
      | bool _ => rw [hnda] at hdec; cases hdec
      | bv wa ea =>
        rw [hnda] at hdec; cases hdec
        have hwa := (outDag_bv_info hInv ha hnda).2.1
        exact ⟨ha, wa, ea, rfl, hwa, (fun h => by cases h), fun _ _ => rfl⟩

private theorem decode_gate_eq {cfg : RwCfg} {s : RwState} {op a b : Nat}
    {eT : BVLogicalExpr} (hInv : OutDagInv cfg s)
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
  have ⟨ha, hb, hta, htb⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hlo, hhi⟩
  obtain ⟨nda, hnda, _, _, hbla⟩ := hInv.nodeDec a ha
  obtain ⟨ndb, hndb, _, _, hblb⟩ := hInv.nodeDec b hb
  obtain ⟨ea, rfl⟩ := hbla hta
  obtain ⟨eb, rfl⟩ := hblb htb
  refine ⟨ha, hb, ea, eb, hnda, hndb, ?_, ?_, ?_, ?_⟩
  · intro h; subst h; rw [show opGateAnd = 27 from rfl, decodeNode_27] at hdec
    unfold mkGateNode at hdec; simp [hnda, hndb] at hdec; subst hdec; intro _; rfl
  · intro h; subst h; rw [show opGateXor = 28 from rfl, decodeNode_28] at hdec
    unfold mkGateNode at hdec; simp [hnda, hndb] at hdec; subst hdec; intro _; rfl
  · intro h; subst h; rw [show opGateBeq = 29 from rfl, decodeNode_29] at hdec
    unfold mkGateNode at hdec; simp [hnda, hndb] at hdec; subst hdec; intro _; rfl
  · intro h; subst h; rw [show opGateOr = 30 from rfl, decodeNode_30] at hdec
    unfold mkGateNode at hdec; simp [hnda, hndb] at hdec; subst hdec; intro _; rfl

private theorem outDag_bconst_of_idx0 {cfg : RwCfg} {s : RwState} {x : BitVec 32}
    {ex : BVLogicalExpr} (hInv : OutDagInv cfg s) (hCap : cfg.ndCap < 0x0FFFFFFF)
    (hx : x.toNat < s.nn) (hgx : s.ndMap.get? x.toNat = some (.bool ex))
    {hbi : x.toNat % 2 ^ 64 * (5 % 2 ^ 64) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    (h25 : s.outNd[x.toNat % 2 ^ 64 * (5 % 2 ^ 64) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'hbi = 25#32) :
    ndW s.outNd (5 * x.toNat + 2) < 2 ∧
    ∀ env, ex.eval env = (ndW s.outNd (5 * x.toNat + 2) == 1) := by
  have hnnLe := hInv.nnLe; have hndLen := hInv.outNdLen
  have h0 : x.toNat * 5 * 4 % 18446744073709551616 / 4 = 5 * x.toNat := by omega
  have hbc : ndW s.outNd (5 * x.toNat) = opBConst := by
    rw [ndW_of_getElem (by omega)]
    exact congrArg BitVec.toNat (by simpa [h0] using h25)
  exact outDag_inv_bconst hInv hx hgx hbc

private theorem ndW_idx2_eq_of_eq {s : RwState} {cap : Nat} {x : BitVec 32}
    (hCap : cap < 0x0FFFFFFF) (hx : x.toNat < cap) (hLen : s.outNd.length = 5 * cap)
    (c : BitVec 32)
    {hbi : (x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    (h : s.outNd[(x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'hbi = c) :
    ndW s.outNd (5 * x.toNat + 2) = c.toNat := by
  have h2 : (x.toNat % 18446744073709551616 * 5 + 2) * 4 %
      18446744073709551616 / 4 = 5 * x.toNat + 2 := by omega
  rw [ndW_of_getElem (by omega)]
  exact congrArg BitVec.toNat (by simpa [h2] using h)

private theorem ndW_idx2_one_of_ne_zero {s : RwState} {cap : Nat} {x : BitVec 32}
    (hCap : cap < 0x0FFFFFFF) (hx : x.toNat < cap) (hLen : s.outNd.length = 5 * cap)
    (hlt2 : ndW s.outNd (5 * x.toNat + 2) < 2)
    {hbi : (x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    (h : s.outNd[(x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'hbi ≠ 0#32) :
    ndW s.outNd (5 * x.toNat + 2) = 1 := by
  have h2 : (x.toNat % 18446744073709551616 * 5 + 2) * 4 %
      18446744073709551616 / 4 = 5 * x.toNat + 2 := by omega
  have h' : s.outNd[5 * x.toNat + 2]'(by omega) ≠ 0#32 := by simpa [h2] using h
  rw [ndW_of_getElem (by omega)] at hlt2 ⊢
  have hne : (s.outNd[5 * x.toNat + 2]'(by omega)).toNat ≠ 0 :=
    fun hz => h' (BitVec.eq_of_toNat_eq hz)
  omega

private theorem ndW_idx2_zero_of_ne_one {s : RwState} {cap : Nat} {x : BitVec 32}
    (hCap : cap < 0x0FFFFFFF) (hx : x.toNat < cap) (hLen : s.outNd.length = 5 * cap)
    (hlt2 : ndW s.outNd (5 * x.toNat + 2) < 2)
    {hbi : (x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    (h : s.outNd[(x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'hbi ≠ 1#32) :
    ndW s.outNd (5 * x.toNat + 2) = 0 := by
  have h2 : (x.toNat % 18446744073709551616 * 5 + 2) * 4 %
      18446744073709551616 / 4 = 5 * x.toNat + 2 := by omega
  have h' : s.outNd[5 * x.toNat + 2]'(by omega) ≠ 1#32 := by simpa [h2] using h
  rw [ndW_of_getElem (by omega)] at hlt2 ⊢
  have hne : (s.outNd[5 * x.toNat + 2]'(by omega)).toNat ≠ 1 :=
    fun h1 => h' (BitVec.eq_of_toNat_eq h1)
  omega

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
  have hx2 : (x.toNat % 18446744073709551616 * 5 + 2) * 4 %
      18446744073709551616 / 4 = 5 * x.toNat + 2 := by omega
  have hy2 : (y.toNat % 18446744073709551616 * 5 + 2) * 4 %
      18446744073709551616 / 4 = 5 * y.toNat + 2 := by omega
  rw [ndW_of_getElem (by omega), ndW_of_getElem (by omega)]
  exact congrArg BitVec.toNat (by simpa [hx2, hy2] using h)

private theorem ndW_idx2_ne_idx2 {s : RwState} {cap : Nat} {x y : BitVec 32}
    (hCap : cap < 0x0FFFFFFF) (hx : x.toNat < cap) (hy : y.toNat < cap)
    (hLen : s.outNd.length = 5 * cap)
    {hbx : (x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    {hby : (y.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    (h : s.outNd[(x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
        (4 % 2 ^ 64) % 2 ^ 64 / 4]'hbx ≠
      s.outNd[(y.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
        (4 % 2 ^ 64) % 2 ^ 64 / 4]'hby) :
    ndW s.outNd (5 * x.toNat + 2) ≠ ndW s.outNd (5 * y.toNat + 2) := by
  have hx2 : (x.toNat % 18446744073709551616 * 5 + 2) * 4 %
      18446744073709551616 / 4 = 5 * x.toNat + 2 := by omega
  have hy2 : (y.toNat % 18446744073709551616 * 5 + 2) * 4 %
      18446744073709551616 / 4 = 5 * y.toNat + 2 := by omega
  have h' : s.outNd[5 * x.toNat + 2]'(by omega) ≠ s.outNd[5 * y.toNat + 2]'(by omega) := by
    simpa [hx2, hy2] using h
  rw [ndW_of_getElem (by omega), ndW_of_getElem (by omega)]
  exact fun heq => h' (BitVec.eq_of_toNat_eq heq)

private theorem outDag_bnot_comp_eq {cfg : RwCfg} {s : RwState} {u v : BitVec 32}
    {eu ev : BVLogicalExpr} (hInv : OutDagInv cfg s) (hCap : cfg.ndCap < 0x0FFFFFFF)
    (hu : u.toNat < s.nn) (hgu : s.ndMap.get? u.toNat = some (.bool eu))
    (hgv : s.ndMap.get? v.toNat = some (.bool ev))
    {hb0 : u.toNat % 2 ^ 64 * (5 % 2 ^ 64) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    (h26 : s.outNd[u.toNat % 2 ^ 64 * (5 % 2 ^ 64) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'hb0 = 26#32)
    {hb2 : (u.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    (harg : s.outNd[(u.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'hb2 = v) :
    ∀ env, eu.eval env = !(ev.eval env) := by
  have hnnLe := hInv.nnLe; have hndLen := hInv.outNdLen
  have h0 : u.toNat * 5 * 4 % 18446744073709551616 / 4 = 5 * u.toNat := by omega
  have h2 : (u.toNat % 18446744073709551616 * 5 + 2) * 4 %
      18446744073709551616 / 4 = 5 * u.toNat + 2 := by omega
  have hbn : ndW s.outNd (5 * u.toNat) = opBNot := by
    rw [ndW_of_getElem (by omega)]
    exact congrArg BitVec.toNat (by simpa [h0] using h26)
  obtain ⟨_, ex, hgx, hevu⟩ := outDag_inv_bnot hInv hu hgu hbn
  have hx_eq : ndW s.outNd (5 * u.toNat + 2) = v.toNat := by
    rw [ndW_of_getElem (by omega)]
    exact congrArg BitVec.toNat (by simpa [h2] using harg)
  rw [hx_eq, hgv] at hgx; cases hgx
  exact hevu

/-! ## 4. WP Proofs for `rw_opt_bnot`, `rw_opt_gate`, `rw_opt_ite`, `rw_opt_ult_lsb` -/

private abbrev eLet1b {t r : Ty} (c : OpCode [t] [r]) (a : Arg Val t)
    (k : Tup Val [r] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [t], code := c, args := (a, ()) } k

private abbrev eLet2b {t1 t2 r : Ty} (c : OpCode [t1, t2] [r]) (a1 : Arg Val t1) (a2 : Arg Val t2)
    (k : Tup Val [r] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [t1, t2], code := c, args := (a1, a2, ()) } k

private abbrev cmp32b (op : CmpOp) : OpCode [i32, i32] [.bool] :=
  OpCode.cmp op i32 .bool rfl

private abbrev eGrp1b (ts : List Ty) (b : Tup Val ts → Expr Val Cont [i32])
    (k : Tup Cont [ts] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (fun _ => Blocks.cons (ts := ts) b Blocks.nil) k

private abbrev ldBbOff3b (ndPtr : BitVec 64) (bb : BitVec 64) (off : BitVec 64)
    (k : BitVec 32 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  eLet2b (OpCode.add i64) (.var bb) (.imm off) fun p1 =>
  eLet2b (OpCode.mul i64) (.var p1.fst) (.imm 4) fun p2 =>
  eLet2b (OpCode.add i64) (.var ndPtr) (.var p2.fst) fun p3 =>
  Expr.load i32 (.var p3.fst) k

private abbrev ldNdOff3b (ndPtr : BitVec 64) (idx : BitVec 32) (off : BitVec 64)
    (k : BitVec 32 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  eLet1b (OpCode.zext 32 64) (.var idx) fun p0 =>
  eLet2b (OpCode.mul i64) (.var p0.fst) (.imm 5) fun p1 =>
  ldBbOff3b ndPtr p1.fst off k

private abbrev emitBconstRet3b (stPtr : BitVec 64) (v : BitVec 32) : Expr Val Cont [i32] :=
  Expr.call (as := [i64, i32]) (bs := [i32]) "rw_emit_bconst"
    (.var stPtr, .imm v, ()) fun r => Expr.ret (.var r.fst, ())

public theorem rw_opt_bnot_wp (Γ : Env)
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwOptBnotSpec xs m Q X → Func.wp Γ rw_opt_bnot_body xs m Q X := by
  rintro ⟨stPtr, a, ⟨⟩⟩ mem Q X ⟨cfg, s, ea, R, rfl, hCfg, hInv, hm, ha, hga, hQ⟩
  unfold Func.wp rw_opt_bnot_body
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe; have hndLen := hInv.outNdLen
  have hBox : OptBoolCtx cfg s (fun env => !(ea.eval env)) R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  obtain ⟨_, hda0, hma0, _, _, hda2, hma2, _, _, _, _⟩ :=
    rw_idx_arith hndCapLt (by omega : a.toNat < cfg.ndCap)
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : a.toNat * 5 * 4 % 18446744073709551616 / 4 = 5 * a.toNat := by omega
        have hbc : ndW s.outNd (5 * a.toNat) = opBConst := by
          rw [ndW_of_getElem (by omega)]
          exact congrArg BitVec.toNat (by simpa [h0] using hc)
        obtain ⟨hlt2, heva⟩ := outDag_inv_bconst hBox.hInv ha hga hbc
        let v := s.outNd[((BitVec.setWidth 64 a * 5#64 + 2#64) * 4#64).toNat / 4]'(by
          rw [hda2]; omega)
        have hv_nat : v.toNat = ndW s.outNd (5 * a.toNat + 2) := by
          rw [ndW_of_getElem (by omega)]; simp only [v, hda2]
        exact ret_bconst_wp hBConst hBox hm (1#32 - (v &&& 1#32)) (fun env => by
          rw [heva env, ← hv_nat]
          have hv2 : v.toNat = 0 ∨ v.toNat = 1 := by omega
          rcases hv2 with h | h
          · have hv0 : v = 0#32 := BitVec.eq_of_toNat_eq h
            rw [hv0]; decide
          · have hv1 : v = 1#32 := BitVec.eq_of_toNat_eq h
            rw [hv1]; decide)
    · ftactic =>
        have h0 : a.toNat * 5 * 4 % 18446744073709551616 / 4 = 5 * a.toNat := by omega
        have hbn : ndW s.outNd (5 * a.toNat) = opBNot := by
          rw [ndW_of_getElem (by omega)]
          exact congrArg BitVec.toNat (by simpa [h0] using hc)
        obtain ⟨hx_lt, ex, hgx, heva⟩ := outDag_inv_bnot hBox.hInv ha hga hbn
        have hx_nat : (s.outNd[((BitVec.setWidth 64 a * 5#64 + 2#64) * 4#64).toNat / 4]'(by
            rw [hda2]; omega)).toNat = ndW s.outNd (5 * a.toNat + 2) := by
          rw [ndW_of_getElem (by omega)]; simp only [hda2]
        refine hBox.hQ _ s mem hBox.hInv (OutDagExt.refl s) hm ?_
        intro _; rw [hx_nat]
        exact ⟨Nat.lt_trans hx_lt ha, ex, hgx, fun env => by rw [heva env, Bool.not_not]⟩
    · ftactic =>
        have ⟨hta, _⟩ := outDag_bool_info hBox.hInv ha hga
        have hwf := nodeArgsOk_bnot (inBs := cfg.inBs) (nc := s.nc) ha hta
        have hdec : decodeNode cfg.vars s.cwMap s.ndMap 26 1 a.toNat 0 0 =
            some (.bool (.not ea)) := by
          rw [decodeNode_26]; simp [hga]
        refine wp_call_of_spec _ _ (hRaw (cfg.stPtr, 26#32, 1#32, a, 0#32, 0#32, ()) mem _ X ?_)
        refine ⟨cfg, s, .bool (.not ea), R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩
        intro res s' m' hInv' hExt' hm' hres
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hBox.hQ res s' m' hInv' hExt' hm' ?_
            intro hne; obtain ⟨hlt, hgr⟩ := hres hne
            exact ⟨hlt, .not ea, hgr, fun _ => rfl⟩

private theorem outDag_bconst_of_beq {cfg : RwCfg} {s : RwState} {x : BitVec 32}
    {ex : BVLogicalExpr} (hInv : OutDagInv cfg s) (hCap : cfg.ndCap < 0x0FFFFFFF)
    (hx : x.toNat < s.nn) (hgx : s.ndMap.get? x.toNat = some (.bool ex))
    {hbi : (BitVec.setWidth 64 x * 5#64 * 4#64).toNat / 4 < s.outNd.length}
    (h : (s.outNd[(BitVec.setWidth 64 x * 5#64 * 4#64).toNat / 4]'hbi == 25#32) = true) :
    ndW s.outNd (5 * x.toNat + 2) < 2 ∧
    ∀ env, ex.eval env = (ndW s.outNd (5 * x.toNat + 2) == 1) := by
  have hnnLe := hInv.nnLe; have hndLen := hInv.outNdLen
  obtain ⟨_, hd0, _, _, _, _, _, _, _, _, _⟩ := rw_idx_arith hCap (by omega : x.toNat < cfg.ndCap)
  have hbc : ndW s.outNd (5 * x.toNat) = opBConst := by
    rw [ndW_of_getElem (by omega)]
    exact congrArg BitVec.toNat (by simpa only [hd0] using beq_iff_eq.mp h)
  exact outDag_inv_bconst hInv hx hgx hbc

private abbrev gateXorBeqArmExpr (cfg : RwCfg) (a b : BitVec 32) (comp a_is_c b_is_c : Bool)
    (eqImm compImm idImm : BitVec 32) (JF3 : Cont []) : Expr Val Cont [i32] :=
  eLet2b (cmp32b .eq) (.var a) (.var b) fun p0 =>
  Expr.jnz (.var p0.fst) (emitBconstRet3b cfg.stPtr eqImm)
    (Expr.jnz (.var comp) (emitBconstRet3b cfg.stPtr compImm)
      (Expr.jnz (.var a_is_c)
        (eGrp1b [i32] (fun r => Expr.ret (.var r.fst, ())) fun Js =>
          ldBbOff3b cfg.outNdPtr (BitVec.setWidth 64 a * 5#64) 2 fun ld =>
          eLet2b (cmp32b .eq) (.var ld) (.imm idImm) fun p1 =>
          Expr.jnz (.var p1.fst) (Expr.jump Js.fst (.var b, ()))
            (Expr.call (as := [i64, i32]) (bs := [i32]) "rw_opt_bnot"
              (.var cfg.stPtr, .var b, ()) fun r => Expr.jump Js.fst (.var r.fst, ())))
        (Expr.jnz (.var b_is_c)
          (eGrp1b [i32] (fun r => Expr.ret (.var r.fst, ())) fun Js =>
            ldBbOff3b cfg.outNdPtr (BitVec.setWidth 64 b * 5#64) 2 fun ld =>
            eLet2b (cmp32b .eq) (.var ld) (.imm idImm) fun p1 =>
            Expr.jnz (.var p1.fst) (Expr.jump Js.fst (.var a, ()))
              (Expr.call (as := [i64, i32]) (bs := [i32]) "rw_opt_bnot"
                (.var cfg.stPtr, .var a, ()) fun r => Expr.jump Js.fst (.var r.fst, ())))
          (Expr.jump JF3 ()))))

private abbrev gateXorBeqExpr (cfg : RwCfg) (op a b : BitVec 32) (comp a_is_c b_is_c : Bool)
    (JF3 : Cont []) : Expr Val Cont [i32] :=
  eLet2b (cmp32b .eq) (.var op) (.imm 28) fun p =>
  Expr.jnz (.var p.fst)
    (gateXorBeqArmExpr cfg a b comp a_is_c b_is_c 0 1 0 JF3)
    (gateXorBeqArmExpr cfg a b comp a_is_c b_is_c 1 0 1 JF3)

private theorem opt_gate_xor_beq_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {op a b : BitVec 32} {comp a_is_c b_is_c : Bool} {ea eb eT : BVLogicalExpr}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hBNot : Γ.Has "rw_opt_bnot" rwOptBnotSpec)
    (hBox : OptBoolCtx cfg s (fun env => eT.eval env) R Q) (hm : (RwMem cfg s ⋆ R) m1)
    (hop : opGateAnd ≤ op.toNat ∧ op.toNat ≤ opGateOr)
    (hne27 : op ≠ 27#32) (hne30 : op ≠ 30#32)
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bool ea))
    (hgb : s.ndMap.get? b.toNat = some (.bool eb))
    (hSem : ∀ env,
      (op.toNat = opGateAnd → eT.eval env = (ea.eval env && eb.eval env)) ∧
      (op.toNat = opGateXor → eT.eval env = (ea.eval env ^^ eb.eval env)) ∧
      (op.toNat = opGateBeq → eT.eval env = (ea.eval env == eb.eval env)) ∧
      (op.toNat = opGateOr → eT.eval env = (ea.eval env || eb.eval env)))
    (hcomp : comp = true → ∀ env, eb.eval env = !(ea.eval env))
    (ha_c : a_is_c = true → ndW s.outNd (5 * a.toNat + 2) < 2 ∧
      ∀ env, ea.eval env = (ndW s.outNd (5 * a.toNat + 2) == 1))
    (hb_c : b_is_c = true → ndW s.outNd (5 * b.toNat + 2) < 2 ∧
      ∀ env, eb.eval env = (ndW s.outNd (5 * b.toNat + 2) == 1))
    (JF3 : Cont []) (hJF3 : ∀ (u : Unit) (m' : Mem 64), m' = m1 → JF3 u m') :
    wp Γ Q X (gateXorBeqExpr cfg op a b comp a_is_c b_is_c JF3) m1 := by
  have hndCapLt := hBox.hCfg.ndCapLt; have hnnLe := hBox.hInv.nnLe
  have hndLen := hBox.hInv.outNdLen
  obtain ⟨_, _, _, _, _, hda2, hma2, _, _, _, _⟩ :=
    rw_idx_arith hndCapLt (by omega : a.toNat < cfg.ndCap)
  obtain ⟨_, _, _, _, _, hdb2, hmb2, _, _, _, _⟩ :=
    rw_idx_arith hndCapLt (by omega : b.toNat < cfg.ndCap)
  have hRetA : (∀ env, ea.eval env = eT.eval env) → Q (a, ()) m1 := fun hev =>
    hBox.hQ a s m1 hBox.hInv (OutDagExt.refl s) hm (fun _ => ⟨ha, ea, hga, hev⟩)
  have hRetB : (∀ env, eb.eval env = eT.eval env) → Q (b, ()) m1 := fun hev =>
    hBox.hQ b s m1 hBox.hInv (OutDagExt.refl s) hm (fun _ => ⟨hb, eb, hgb, hev⟩)
  have hCallBNot : ∀ (x : BitVec 32) (ex : BVLogicalExpr) (hx : x.toNat < s.nn),
      s.ndMap.get? x.toNat = some (.bool ex) → (∀ env, (!ex.eval env) = eT.eval env) →
      ∀ (JR : Cont [i32]), (∀ res m', Q (res, ()) m' → JR (res, ()) m') →
      @wp Γ [i32] Q X (Expr.call (as := [i64, i32]) (bs := [i32]) "rw_opt_bnot"
        (.var cfg.stPtr, .var x, ()) (fun r => Expr.jump JR (.var r.fst, ()))) m1 :=
    fun x ex hx hgx hev JR _hJR => by
      refine wp_call_of_spec _ _ (hBNot (cfg.stPtr, x, ()) m1 _ X ?_)
      refine ⟨cfg, s, ex, R, rfl, hBox.hCfg, hBox.hInv, hm, hx, hgx, ?_⟩
      intro res s' m' hInv' hExt' hm' hres
      sym =>
        fsteps_nogrp
        ftactic =>
          refine hBox.hQ res s' m' hInv' hExt' hm' ?_
          intro hne; obtain ⟨hlt, e', hgr, he'⟩ := hres hne
          exact ⟨hlt, e', hgr, fun env => by rw [he' env, hev env]⟩
  have h29Of : op ≠ 28#32 → op.toNat = opGateBeq := by
    intro h3; unfold opGateAnd opGateOr at hop
    have : op.toNat ≠ 27 := fun h => hne27 (BitVec.eq_of_toNat_eq h)
    have : op.toNat ≠ 30 := fun h => hne30 (BitVec.eq_of_toNat_eq h)
    have : op.toNat ≠ 28 := fun h => h3 (BitVec.eq_of_toNat_eq h)
    unfold opGateBeq; omega
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        subst ‹a = b›; rw [hga] at hgb; cases hgb
        exact ret_bconst_wp hBConst hBox hm 0#32 (fun env => by
          rw [(hSem env).2.1 (by rw [‹op = 28#32›]; rfl)]; cases ea.eval env <;> rfl)
    · ftactic =>
        exact ret_bconst_wp hBConst hBox hm 1#32 (fun env => by
          rw [(hSem env).2.1 (by rw [‹op = 28#32›]; rfl), hcomp ‹comp = true› env]
          cases ea.eval env <;> rfl)
    · ftactic =>
        obtain ⟨hlt2, heva⟩ := ha_c ‹a_is_c = true›
        refine wp_join_state (ts := [i32]) (fun r : BitVec 32 => (r, ()))
          (fun r m' => Q (r, ()) m') (by intro _ r m' h; exact h) ?_
        intro JR hJR; sym =>
          fsteps_nogrp
          · ftactic =>
              have hv0 := ndW_idx2_eq_of_eq (x := a) hndCapLt (by omega) hndLen 0#32 (by assumption)
              exact hRetB (fun env => by
                rw [(hSem env).2.1 (by rw [‹op = 28#32›]; rfl), heva env, hv0]; simp)
          · ftactic =>
              have hv1 :=
                ndW_idx2_one_of_ne_zero (x := a) hndCapLt (by omega) hndLen hlt2 (by assumption)
              exact hCallBNot b eb hb hgb (fun env => by
                rw [(hSem env).2.1 (by rw [‹op = 28#32›]; rfl), heva env, hv1]
                cases eb.eval env <;> rfl) JR hJR
    · ftactic =>
        obtain ⟨hlt2, hevb⟩ := hb_c ‹b_is_c = true›
        refine wp_join_state (ts := [i32]) (fun r : BitVec 32 => (r, ()))
          (fun r m' => Q (r, ()) m') (by intro _ r m' h; exact h) ?_
        intro JR hJR; sym =>
          fsteps_nogrp
          · ftactic =>
              have hv0 := ndW_idx2_eq_of_eq (x := b) hndCapLt (by omega) hndLen 0#32 (by assumption)
              exact hRetA (fun env => by
                rw [(hSem env).2.1 (by rw [‹op = 28#32›]; rfl), hevb env, hv0]; simp)
          · ftactic =>
              have hv1 :=
                ndW_idx2_one_of_ne_zero (x := b) hndCapLt (by omega) hndLen hlt2 (by assumption)
              exact hCallBNot a ea ha hga (fun env => by
                rw [(hSem env).2.1 (by rw [‹op = 28#32›]; rfl), hevb env, hv1]
                cases ea.eval env <;> rfl) JR hJR
    · ftactic => exact rfl
    · ftactic =>
        have h29 := h29Of ‹op ≠ 28#32›
        subst ‹a = b›; rw [hga] at hgb; cases hgb
        exact ret_bconst_wp hBConst hBox hm 1#32 (fun env => by rw [(hSem env).2.2.1 h29]; simp)
    · ftactic =>
        have h29 := h29Of ‹op ≠ 28#32›
        exact ret_bconst_wp hBConst hBox hm 0#32 (fun env => by
          rw [(hSem env).2.2.1 h29, hcomp ‹comp = true› env]; cases ea.eval env <;> rfl)
    · ftactic =>
        have h29 := h29Of ‹op ≠ 28#32›
        obtain ⟨hlt2, heva⟩ := ha_c ‹a_is_c = true›
        refine wp_join_state (ts := [i32]) (fun r : BitVec 32 => (r, ()))
          (fun r m' => Q (r, ()) m') (by intro _ r m' h; exact h) ?_
        intro JR hJR; sym =>
          fsteps_nogrp
          · ftactic =>
              have hv1 := ndW_idx2_eq_of_eq (x := a) hndCapLt (by omega) hndLen 1#32 (by assumption)
              exact hRetB (fun env => by
                rw [(hSem env).2.2.1 h29, heva env, hv1]; cases eb.eval env <;> rfl)
          · ftactic =>
              have hv0 :=
                ndW_idx2_zero_of_ne_one (x := a) hndCapLt (by omega) hndLen hlt2 (by assumption)
              exact hCallBNot b eb hb hgb (fun env => by
                rw [(hSem env).2.2.1 h29, heva env, hv0]; cases eb.eval env <;> rfl) JR hJR
    · ftactic =>
        have h29 := h29Of ‹op ≠ 28#32›
        obtain ⟨hlt2, hevb⟩ := hb_c ‹b_is_c = true›
        refine wp_join_state (ts := [i32]) (fun r : BitVec 32 => (r, ()))
          (fun r m' => Q (r, ()) m') (by intro _ r m' h; exact h) ?_
        intro JR hJR; sym =>
          fsteps_nogrp
          · ftactic =>
              have hv1 := ndW_idx2_eq_of_eq (x := b) hndCapLt (by omega) hndLen 1#32 (by assumption)
              exact hRetA (fun env => by
                rw [(hSem env).2.2.1 h29, hevb env, hv1]; cases ea.eval env <;> rfl)
          · ftactic =>
              have hv0 :=
                ndW_idx2_zero_of_ne_one (x := b) hndCapLt (by omega) hndLen hlt2 (by assumption)
              exact hCallBNot a ea ha hga (fun env => by
                rw [(hSem env).2.2.1 h29, hevb env, hv0]; cases ea.eval env <;> rfl) JR hJR
    · ftactic => exact rfl

private abbrev gateOrXorBeqExpr (cfg : RwCfg) (op a b : BitVec 32) (comp a_is_c b_is_c : Bool)
    (JF2 : Cont []) : Expr Val Cont [i32] :=
  eLet2b (cmp32b .eq) (.var op) (.imm 30) fun p0 =>
  Expr.jnz (.var p0.fst)
    (eLet2b (cmp32b .eq) (.var a) (.var b) fun p1 =>
    Expr.jnz (.var p1.fst) (Expr.ret (.var a, ()))
      (Expr.jnz (.var comp) (emitBconstRet3b cfg.stPtr 1)
        (Expr.jnz (.var a_is_c)
          (eGrp1b [i32] (fun r => Expr.ret (.var r.fst, ())) fun Js =>
            ldBbOff3b cfg.outNdPtr (BitVec.setWidth 64 a * 5#64) 2 fun ld =>
            eLet2b (cmp32b .eq) (.var ld) (.imm 1) fun p2 =>
            Expr.jnz (.var p2.fst) (Expr.jump Js.fst (.var a, ()))
              (Expr.jump Js.fst (.var b, ())))
          (Expr.jnz (.var b_is_c)
            (eGrp1b [i32] (fun r => Expr.ret (.var r.fst, ())) fun Js =>
              ldBbOff3b cfg.outNdPtr (BitVec.setWidth 64 b * 5#64) 2 fun ld =>
              eLet2b (cmp32b .eq) (.var ld) (.imm 1) fun p2 =>
              Expr.jnz (.var p2.fst) (Expr.jump Js.fst (.var b, ()))
                (Expr.jump Js.fst (.var a, ())))
            (Expr.jump JF2 ())))))
    (eGrp1b [] (fun _ => Expr.jump JF2 ()) fun Js =>
      gateXorBeqExpr cfg op a b comp a_is_c b_is_c Js.fst)

private theorem opt_gate_or_xor_beq_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {op a b : BitVec 32} {comp a_is_c b_is_c : Bool} {ea eb eT : BVLogicalExpr}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hBNot : Γ.Has "rw_opt_bnot" rwOptBnotSpec)
    (hBox : OptBoolCtx cfg s (fun env => eT.eval env) R Q) (hm : (RwMem cfg s ⋆ R) m1)
    (hop : opGateAnd ≤ op.toNat ∧ op.toNat ≤ opGateOr)
    (hne27 : op ≠ 27#32)
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bool ea))
    (hgb : s.ndMap.get? b.toNat = some (.bool eb))
    (hSem : ∀ env,
      (op.toNat = opGateAnd → eT.eval env = (ea.eval env && eb.eval env)) ∧
      (op.toNat = opGateXor → eT.eval env = (ea.eval env ^^ eb.eval env)) ∧
      (op.toNat = opGateBeq → eT.eval env = (ea.eval env == eb.eval env)) ∧
      (op.toNat = opGateOr → eT.eval env = (ea.eval env || eb.eval env)))
    (hcomp : comp = true → ∀ env, eb.eval env = !(ea.eval env))
    (ha_c : a_is_c = true → ndW s.outNd (5 * a.toNat + 2) < 2 ∧
      ∀ env, ea.eval env = (ndW s.outNd (5 * a.toNat + 2) == 1))
    (hb_c : b_is_c = true → ndW s.outNd (5 * b.toNat + 2) < 2 ∧
      ∀ env, eb.eval env = (ndW s.outNd (5 * b.toNat + 2) == 1))
    (JF2 : Cont []) (hJF2 : ∀ (u : Unit) (m' : Mem 64), m' = m1 → JF2 u m') :
    wp Γ Q X (gateOrXorBeqExpr cfg op a b comp a_is_c b_is_c JF2) m1 := by
  have hndCapLt := hBox.hCfg.ndCapLt; have hnnLe := hBox.hInv.nnLe
  have hndLen := hBox.hInv.outNdLen
  obtain ⟨_, _, _, _, _, hda2, hma2, _, _, _, _⟩ :=
    rw_idx_arith hndCapLt (by omega : a.toNat < cfg.ndCap)
  obtain ⟨_, _, _, _, _, hdb2, hmb2, _, _, _, _⟩ :=
    rw_idx_arith hndCapLt (by omega : b.toNat < cfg.ndCap)
  have hRetA : (∀ env, ea.eval env = eT.eval env) → Q (a, ()) m1 := fun hev =>
    hBox.hQ a s m1 hBox.hInv (OutDagExt.refl s) hm (fun _ => ⟨ha, ea, hga, hev⟩)
  have hRetB : (∀ env, eb.eval env = eT.eval env) → Q (b, ()) m1 := fun hev =>
    hBox.hQ b s m1 hBox.hInv (OutDagExt.refl s) hm (fun _ => ⟨hb, eb, hgb, hev⟩)
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        subst ‹a = b›; rw [hga] at hgb; cases hgb
        exact hRetA (fun env => by rw [(hSem env).2.2.2 (by rw [‹op = 30#32›]; rfl), Bool.or_self])
    · ftactic =>
        exact ret_bconst_wp hBConst hBox hm 1#32 (fun env => by
          rw [(hSem env).2.2.2 (by rw [‹op = 30#32›]; rfl), hcomp ‹comp = true› env]
          cases ea.eval env <;> rfl)
    · ftactic =>
        obtain ⟨hlt2, heva⟩ := ha_c ‹a_is_c = true›
        refine wp_join_state (ts := [i32]) (fun r : BitVec 32 => (r, ()))
          (fun r m' => Q (r, ()) m') (by intro _ r m' h; exact h) ?_
        intro JR hJR; sym =>
          fsteps_nogrp
          · ftactic =>
              have hv1 := ndW_idx2_eq_of_eq (x := a) hndCapLt (by omega) hndLen 1#32 (by assumption)
              exact hRetA (fun env => by
                rw [(hSem env).2.2.2 (by rw [‹op = 30#32›]; rfl), heva env, hv1]; rfl)
          · ftactic =>
              have hv0 :=
                ndW_idx2_zero_of_ne_one (x := a) hndCapLt (by omega) hndLen hlt2 (by assumption)
              exact hRetB (fun env => by
                rw [(hSem env).2.2.2 (by rw [‹op = 30#32›]; rfl), heva env, hv0]; simp)
    · ftactic =>
        obtain ⟨hlt2, hevb⟩ := hb_c ‹b_is_c = true›
        refine wp_join_state (ts := [i32]) (fun r : BitVec 32 => (r, ()))
          (fun r m' => Q (r, ()) m') (by intro _ r m' h; exact h) ?_
        intro JR hJR; sym =>
          fsteps_nogrp
          · ftactic =>
              have hv1 := ndW_idx2_eq_of_eq (x := b) hndCapLt (by omega) hndLen 1#32 (by assumption)
              exact hRetB (fun env => by
                rw [(hSem env).2.2.2 (by rw [‹op = 30#32›]; rfl), hevb env, hv1]; simp)
          · ftactic =>
              have hv0 :=
                ndW_idx2_zero_of_ne_one (x := b) hndCapLt (by omega) hndLen hlt2 (by assumption)
              exact hRetA (fun env => by
                rw [(hSem env).2.2.2 (by rw [‹op = 30#32›]; rfl), hevb env, hv0]; simp)
    · ftactic => exact rfl
    · ftactic =>
        refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mF3 => mF3 = m1)
          (by intro _ _ m' rfl; exact hJF2 () m' rfl) ?_
        intro JF3 hJF3
        exact opt_gate_xor_beq_wp hBConst hBNot hBox hm hop hne27 ‹op ≠ 30#32›
          ha hb hga hgb hSem hcomp ha_c hb_c JF3 hJF3

public theorem rw_opt_gate_wp (Γ : Env)
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hBNot : Γ.Has "rw_opt_bnot" rwOptBnotSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwOptGateSpec xs m Q X → Func.wp Γ rw_opt_gate_body xs m Q X := by
  rintro ⟨stPtr, op, a0, b0, ⟨⟩⟩ mem Q X ⟨cfg, s, eT, R, rfl, hCfg, hInv, hm, hop, hwf, hdec, hQ⟩
  unfold Func.wp rw_opt_gate_body
  obtain ⟨ha0, hb0, ea0, eb0, hga0, hgb0, hgAnd, hgXor, hgBeq, hgOr⟩ :=
    decode_gate_eq hInv hop.1 hop.2 hwf hdec
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe; have hndLen := hInv.outNdLen
  have hBox : OptBoolCtx cfg s (fun env => eT.eval env) R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hwf hdec hQ
  unfold RwMem rwStWords at hm
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p m0 => m0 = mem ∧ p.1.toNat < s.nn ∧ p.2.toNat < s.nn ∧
      ∃ ea eb : BVLogicalExpr,
        s.ndMap.get? p.1.toNat = some (.bool ea) ∧ s.ndMap.get? p.2.toNat = some (.bool eb) ∧
        ∀ env,
          (op.toNat = opGateAnd → eT.eval env = (ea.eval env && eb.eval env)) ∧
          (op.toNat = opGateXor → eT.eval env = (ea.eval env ^^ eb.eval env)) ∧
          (op.toNat = opGateBeq → eT.eval env = (ea.eval env == eb.eval env)) ∧
          (op.toNat = opGateOr → eT.eval env = (ea.eval env || eb.eval env))) ?_ ?_
  · intro _J0 ⟨a, b⟩ m0 ⟨rfl, ha, hb, ea, eb, hga, hgb, hSem⟩
    dsimp only at ha hb ea eb hga hgb hSem ⊢
    obtain ⟨_, hda0, hma0, _, _, hda2, hma2, _, _, _, _⟩ :=
      rw_idx_arith hndCapLt (by omega : a.toNat < cfg.ndCap)
    obtain ⟨_, hdb0, hmb0, _, _, hdb2, hmb2, _, _, _, _⟩ :=
      rw_idx_arith hndCapLt (by omega : b.toNat < cfg.ndCap)
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_state (ts := [Ty.bool]) (fun comp : Bool => (comp, ()))
          (fun comp m1 => m1 = m0 ∧ (comp = true → ∀ env, eb.eval env = !(ea.eval env))) ?_ ?_
        · intro _Jc comp m1 ⟨rfl, hcomp⟩
          refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mF => mF = m1) ?_ ?_
          · intro _JF _ mF rfl
            have ⟨hta, _⟩ := outDag_bool_info hBox.hInv ha hga
            have ⟨htb, _⟩ := outDag_bool_info hBox.hInv hb hgb
            have hwf := nodeArgsOk_gate (inBs := cfg.inBs) (nc := s.nc) (op := op.toNat)
              hop.1 hop.2 ha hb hta htb
            let g : Gate :=
              if op.toNat = opGateAnd then .and
              else if op.toNat = opGateXor then .xor
              else if op.toNat = opGateBeq then .beq else .or
            have h4 : op.toNat = 27 ∨ op.toNat = 28 ∨ op.toNat = 29 ∨ op.toNat = 30 := by
              unfold opGateAnd opGateOr at hop; omega
            have hdec : decodeNode cfg.vars s.cwMap s.ndMap op.toNat 1 a.toNat b.toNat 0 =
                some (.bool (.gate g ea eb)) := by
              rcases h4 with h | h | h | h
              · rw [h, decodeNode_27]; unfold mkGateNode
                dsimp only [g]; rw [h]; simp [opGateAnd, hga, hgb]
              · rw [h, decodeNode_28]; unfold mkGateNode
                dsimp only [g]; rw [h]; simp [opGateAnd, opGateXor, hga, hgb]
              · rw [h, decodeNode_29]; unfold mkGateNode
                dsimp only [g]; rw [h]; simp [opGateAnd, opGateXor, opGateBeq, hga, hgb]
              · rw [h, decodeNode_30]; unfold mkGateNode
                dsimp only [g]; rw [h]; simp [opGateAnd, opGateXor, opGateBeq, hga, hgb]
            refine wp_call_of_spec _ _ (hRaw (cfg.stPtr, op, 1#32, a, b, 0#32, ()) mF _ X ?_)
            refine ⟨cfg, s, .bool (.gate g ea eb), R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩
            intro res s' m' hInv' hExt' hm' hres
            sym =>
              fsteps_nogrp
              ftactic =>
                refine hBox.hQ res s' m' hInv' hExt' hm' ?_
                intro hne; obtain ⟨hlt, hgr⟩ := hres hne
                refine ⟨hlt, .gate g ea eb, hgr, fun env => ?_⟩
                rcases h4 with h | h | h | h
                · rw [(hSem env).1 h]; simp [g, opGateAnd, h, BVLogicalExpr.eval, Gate.eval]
                · rw [(hSem env).2.1 h]
                  simp [g, opGateAnd, opGateXor, h, BVLogicalExpr.eval, Gate.eval]
                · rw [(hSem env).2.2.1 h]
                  simp [g, opGateAnd, opGateXor, opGateBeq, h, BVLogicalExpr.eval, Gate.eval]
                · rw [(hSem env).2.2.2 h]
                  simp [g, opGateAnd, opGateXor, opGateBeq, h, BVLogicalExpr.eval, Gate.eval]
          · intro JF hJF
            have hRetA : (∀ env, ea.eval env = eT.eval env) → Q (a, ()) m1 := fun hev =>
              hBox.hQ a s m1 hBox.hInv (OutDagExt.refl s) hm (fun _ => ⟨ha, ea, hga, hev⟩)
            have hRetB : (∀ env, eb.eval env = eT.eval env) → Q (b, ()) m1 := fun hev =>
              hBox.hQ b s m1 hBox.hInv (OutDagExt.refl s) hm (fun _ => ⟨hb, eb, hgb, hev⟩)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hop27 : op = 27#32 := by assumption
                  have hab : a = b := by assumption
                  subst hab; rw [hga] at hgb; cases hgb
                  exact hRetA (fun env => by
                    rw [(hSem env).1 (by rw [hop27]; rfl), Bool.and_self])
              · ftactic =>
                  have hop27 : op = 27#32 := by assumption
                  have htc : comp = true := by assumption
                  exact ret_bconst_wp hBConst hBox hm 0#32 (fun env => by
                    rw [(hSem env).1 (by rw [hop27]; rfl), hcomp htc env]
                    cases ea.eval env <;> rfl)
              · ftactic =>
                  have hop27 : op = 27#32 := by assumption
                  obtain ⟨hlt2, heva⟩ :=
                    outDag_bconst_of_idx0 hBox.hInv hndCapLt ha hga (by assumption)
                  refine wp_join_state (ts := [i32]) (fun r : BitVec 32 => (r, ()))
                    (fun r m' => Q (r, ()) m') (by intro _ r m' h; exact h) ?_
                  intro JR hJR; sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hv0 : ndW s.outNd (5 * a.toNat + 2) = 0 :=
                          ndW_idx2_eq_of_eq hndCapLt (by omega) hndLen 0#32 (by assumption)
                        exact hRetA (fun env => by
                          rw [(hSem env).1 (by rw [hop27]; rfl), heva env, hv0]; rfl)
                    · ftactic =>
                        have hv1 : ndW s.outNd (5 * a.toNat + 2) = 1 :=
                          ndW_idx2_one_of_ne_zero hndCapLt (by omega) hndLen hlt2 (by assumption)
                        exact hRetB (fun env => by
                          rw [(hSem env).1 (by rw [hop27]; rfl), heva env, hv1]; simp)
              · ftactic =>
                  have hop27 : op = 27#32 := by assumption
                  obtain ⟨hlt2, hevb⟩ :=
                    outDag_bconst_of_idx0 hBox.hInv hndCapLt hb hgb (by assumption)
                  refine wp_join_state (ts := [i32]) (fun r : BitVec 32 => (r, ()))
                    (fun r m' => Q (r, ()) m') (by intro _ r m' h; exact h) ?_
                  intro JR hJR; sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hv0 : ndW s.outNd (5 * b.toNat + 2) = 0 :=
                          ndW_idx2_eq_of_eq hndCapLt (by omega) hndLen 0#32 (by assumption)
                        exact hRetB (fun env => by
                          rw [(hSem env).1 (by rw [hop27]; rfl), hevb env, hv0]; simp)
                    · ftactic =>
                        have hv1 : ndW s.outNd (5 * b.toNat + 2) = 1 :=
                          ndW_idx2_one_of_ne_zero hndCapLt (by omega) hndLen hlt2 (by assumption)
                        exact hRetA (fun env => by
                          rw [(hSem env).1 (by rw [hop27]; rfl), hevb env, hv1]; simp)
              · ftactic => exact hJF () m1 rfl
              · ftactic =>
                  refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mF2 => mF2 = m1)
                    (by intro _ _ m' rfl; sym => fsteps_nogrp; ftactic => exact hJF () m' rfl) ?_
                  intro JF2 hJF2
                  exact opt_gate_or_xor_beq_wp hBConst hBNot hBox hm hop ‹op ≠ 27#32›
                    ha hb hga hgb hSem hcomp
                    (outDag_bconst_of_beq hBox.hInv hndCapLt ha hga)
                    (outDag_bconst_of_beq hBox.hInv hndCapLt hb hgb)
                    JF2 hJF2
        · intro Jc hJc
          refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mC1 => mC1 = m0) ?_ ?_
          · intro _Jc2 _ mC1 rfl
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i hbn_hc
                  exact ⟨rfl, fun _ =>
                    outDag_bnot_comp_eq hBox.hInv hndCapLt hb hgb hga hbn_hc hc⟩
              · ftactic => exact ⟨rfl, fun h => by cases h⟩
              · ftactic => exact ⟨rfl, fun h => by cases h⟩
          · intro Jc2 hJc2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i hbn_hc
                  have h := outDag_bnot_comp_eq hBox.hInv hndCapLt ha hga hgb hbn_hc hc
                  exact ⟨rfl, fun _ env => by rw [h env, Bool.not_not]⟩
              · ftactic => exact hJc2 () m0 rfl
              · ftactic => exact hJc2 () m0 rfl
  · intro J0 hJ0
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hJ0 (b0, a0) mem ⟨rfl, hb0, ha0, eb0, ea0, hgb0, hga0, fun env =>
            ⟨fun h => by rw [hgAnd h env, Bool.and_comm],
             fun h => by rw [hgXor h env]; cases ea0.eval env <;> cases eb0.eval env <;> rfl,
             fun h => by rw [hgBeq h env, Bool.beq_comm],
             fun h => by rw [hgOr h env, Bool.or_comm]⟩⟩
      · ftactic =>
          exact hJ0 (a0, b0) mem ⟨rfl, ha0, hb0, ea0, eb0, hga0, hgb0,
            fun env => ⟨fun h => hgAnd h env, fun h => hgXor h env,
              fun h => hgBeq h env, fun h => hgOr h env⟩⟩

private abbrev iteBothConstExpr (cfg : RwCfg) (d l r : BitVec 32) (lc rc : Bool)
    (JE1 : Cont []) : Expr Val Cont [i32] :=
  Expr.jnz (.var lc)
    (Expr.jnz (.var rc)
      (ldNdOff3b cfg.outNdPtr l 2 fun vl =>
      ldNdOff3b cfg.outNdPtr r 2 fun vr =>
      eLet2b (cmp32b .eq) (.var vl) (.var vr) fun p0 =>
      Expr.jnz (.var p0.fst) (Expr.ret (.var l, ()))
        (eGrp1b [i32] (fun res => Expr.ret (.var res.fst, ())) fun Js =>
          ldNdOff3b cfg.outNdPtr l 2 fun vl2 =>
          eLet2b (cmp32b .ne) (.var vl2) (.imm 0) fun p1 =>
          Expr.jnz (.var p1.fst) (Expr.jump Js.fst (.var d, ()))
            (Expr.call (as := [i64, i32]) (bs := [i32]) "rw_opt_bnot"
              (.var cfg.stPtr, .var d, ()) fun res => Expr.jump Js.fst (.var res.fst, ()))))
      (Expr.jump JE1 ()))
    (Expr.jump JE1 ())

private theorem opt_ite_both_const_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {d l r : BitVec 32} {lc rc : Bool} {ed el er : BVLogicalExpr}
    {fT : BVExpr.Assignment → Bool} {R : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hBNot : Γ.Has "rw_opt_bnot" rwOptBnotSpec)
    (hBox : OptBoolCtx cfg s fT R Q) (hm : (RwMem cfg s ⋆ R) m0)
    (hd : d.toNat < s.nn) (hl : l.toNat < s.nn) (hr : r.toNat < s.nn)
    (hgd : s.ndMap.get? d.toNat = some (.bool ed))
    (hgl : s.ndMap.get? l.toNat = some (.bool el))
    (_hgr : s.ndMap.get? r.toNat = some (.bool er))
    (hSem : ∀ env, (if ed.eval env then el.eval env else er.eval env) = fT env)
    (hl_c : lc = true → ndW s.outNd (5 * l.toNat + 2) < 2 ∧
      ∀ env, el.eval env = (ndW s.outNd (5 * l.toNat + 2) == 1))
    (hr_c : rc = true → ndW s.outNd (5 * r.toNat + 2) < 2 ∧
      ∀ env, er.eval env = (ndW s.outNd (5 * r.toNat + 2) == 1))
    (JE1 : Cont []) (hJE1 : ∀ (u : Unit) (m' : Mem 64), m' = m0 → JE1 u m') :
    wp Γ Q X (iteBothConstExpr cfg d l r lc rc JE1) m0 := by
  have hndCapLt := hBox.hCfg.ndCapLt; have hnnLe := hBox.hInv.nnLe
  have hndLen := hBox.hInv.outNdLen
  obtain ⟨_, _, _, _, _, hdl2, hml2, _, _, _, _⟩ :=
    rw_idx_arith hndCapLt (by omega : l.toNat < cfg.ndCap)
  obtain ⟨_, _, _, _, _, hdr2, hmr2, _, _, _, _⟩ :=
    rw_idx_arith hndCapLt (by omega : r.toNat < cfg.ndCap)
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        obtain ⟨_, hevl⟩ := hl_c ‹lc = true›
        obtain ⟨_, hevr⟩ := hr_c ‹rc = true›
        have heq_v :=
          ndW_idx2_eq_idx2 (x := l) (y := r) hndCapLt (by omega) (by omega) hndLen (by assumption)
        exact hBox.hQ l s m0 hBox.hInv (OutDagExt.refl s) hm (fun _ =>
          ⟨hl, el, hgl, fun env => by
            rw [← hSem env, hevl env, hevr env, heq_v]; cases ed.eval env <;> rfl⟩)
    · ftactic =>
        obtain ⟨hltl, hevl⟩ := hl_c ‹lc = true›
        obtain ⟨hltr, hevr⟩ := hr_c ‹rc = true›
        have hne_v :=
          ndW_idx2_ne_idx2 (x := l) (y := r) hndCapLt (by omega) (by omega) hndLen (by assumption)
        refine wp_join_state (ts := [i32]) (fun res : BitVec 32 => (res, ()))
          (fun res m' => Q (res, ()) m') (by intro _ res m' h; exact h) ?_
        intro JR hJR; sym =>
          fsteps_nogrp
          · ftactic =>
              have hvl1 :=
                ndW_idx2_one_of_ne_zero (x := l) hndCapLt (by omega) hndLen hltl (by assumption)
              have hvr0 : ndW s.outNd (5 * r.toNat + 2) = 0 := by omega
              exact hBox.hQ d s m0 hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                ⟨hd, ed, hgd, fun env => by
                  rw [← hSem env, hevl env, hevr env, hvl1, hvr0]; cases ed.eval env <;> rfl⟩)
          · ftactic =>
              have hvl0 : ndW s.outNd (5 * l.toNat + 2) = 0 :=
                ndW_idx2_eq_of_eq (x := l) hndCapLt (by omega) hndLen 0#32 (by assumption)
              have hvr1 : ndW s.outNd (5 * r.toNat + 2) = 1 := by omega
              refine wp_call_of_spec _ _ (hBNot (cfg.stPtr, d, ()) m0 _ X ?_)
              refine ⟨cfg, s, ed, R, rfl, hBox.hCfg, hBox.hInv, hm, hd, hgd, ?_⟩
              intro res s' m' hInv' hExt' hm' hres
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine hBox.hQ res s' m' hInv' hExt' hm' ?_
                  intro hne; obtain ⟨hlt, e', hgr', he'⟩ := hres hne
                  exact ⟨hlt, e', hgr', fun env => by
                    rw [he' env, ← hSem env, hevl env, hevr env, hvl0, hvr1]
                    cases ed.eval env <;> rfl⟩
    · ftactic => exact rfl
    · ftactic => exact rfl

public theorem rw_opt_ite_wp (Γ : Env)
    (hBNot : Γ.Has "rw_opt_bnot" rwOptBnotSpec)
    (hGate : Γ.Has "rw_opt_gate" rwOptGateSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwOptIteSpec xs m Q X → Func.wp Γ rw_opt_ite_body xs m Q X := by
  rintro ⟨stPtr, d0, l0, r0, ⟨⟩⟩ mem Q X
    ⟨cfg, s, ed0, el0, er0, R, rfl, hCfg, hInv, hm, hd0, hl0, hr0, hgd0, hgl0, hgr0, hQ⟩
  unfold Func.wp rw_opt_ite_body
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe; have hndLen := hInv.outNdLen
  let fT : BVExpr.Assignment → Bool :=
    fun env => if ed0.eval env then el0.eval env else er0.eval env
  have hBox : OptBoolCtx cfg s fT R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  obtain ⟨_, hdd0, hmd0, _, _, hdd2, hmd2, _, _, _, _⟩ :=
    rw_idx_arith hndCapLt (by omega : d0.toNat < cfg.ndCap)
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (ts := [i32, i32, i32])
        (fun p : BitVec 32 × BitVec 32 × BitVec 32 => (p.1, p.2.1, p.2.2, ()))
        (fun p m0 => m0 = mem ∧ p.1.toNat < s.nn ∧ p.2.1.toNat < s.nn ∧ p.2.2.toNat < s.nn ∧
          ∃ ed el er : BVLogicalExpr,
            s.ndMap.get? p.1.toNat = some (.bool ed) ∧
            s.ndMap.get? p.2.1.toNat = some (.bool el) ∧
            s.ndMap.get? p.2.2.toNat = some (.bool er) ∧
            ∀ env, (if ed.eval env then el.eval env else er.eval env) = fT env) ?_ ?_
      · intro _J0 ⟨d, l, r⟩ m0 ⟨rfl, hd, hl, hr, ed, el, er, hgd, hgl, hgr, hSem⟩
        dsimp only at hd hl hr ed el er hgd hgl hgr hSem ⊢
        clear hdd0 hmd0 hdd2 hmd2
        obtain ⟨_, hdd0, hmd0, _, _, hdd2, hmd2, _, _, _, _⟩ :=
          rw_idx_arith hndCapLt (by omega : d.toNat < cfg.ndCap)
        obtain ⟨_, hdl0, hml0, _, _, hdl2, hml2, _, _, _, _⟩ :=
          rw_idx_arith hndCapLt (by omega : l.toNat < cfg.ndCap)
        obtain ⟨_, hdr0, hmr0, _, _, hdr2, hmr2, _, _, _, _⟩ :=
          rw_idx_arith hndCapLt (by omega : r.toNat < cfg.ndCap)
        have hCallGate : ∀ (op32 x y : BitVec 32) (s1 : RwState) (m1 : Mem 64)
            (ex ey : BVLogicalExpr) (g : Gate),
            OutDagInv cfg s1 → OutDagExt s s1 → (RwMem cfg s1 ⋆ R) m1 →
            (op32 = 27#32 ∧ g = .and ∨ op32 = 30#32 ∧ g = .or) →
            x.toNat < s1.nn → y.toNat < s1.nn →
            s1.ndMap.get? x.toNat = some (.bool ex) →
            s1.ndMap.get? y.toNat = some (.bool ey) →
            (∀ env, Gate.eval g (ex.eval env) (ey.eval env) = fT env) →
            @wp Γ [i32] Q X (Expr.call (as := [i64, i32, i32, i32]) (bs := [i32]) "rw_opt_gate"
              (Arg.var cfg.stPtr, Arg.var op32, Arg.var x, Arg.var y, ())
              (fun r => Expr.ret (Arg.var r.fst, ()))) m1 :=
          fun op32 x y s1 m1 ex ey g hInv1 hExt1 hm1 hopg hx hy hgx hgy hev => by
            have ⟨htx, _⟩ := outDag_bool_info hInv1 hx hgx
            have ⟨hty, _⟩ := outDag_bool_info hInv1 hy hgy
            have hlo : opGateAnd ≤ op32.toNat := by
              rcases hopg with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
            have hhi : op32.toNat ≤ opGateOr := by
              rcases hopg with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
            have hwf := nodeArgsOk_gate (inBs := cfg.inBs) (nc := s1.nc) (op := op32.toNat)
              hlo hhi hx hy htx hty
            have hdec : decodeNode cfg.vars s1.cwMap s1.ndMap op32.toNat 1 x.toNat y.toNat 0 =
                some (.bool (.gate g ex ey)) := by
              rcases hopg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [show (27#32).toNat = 27 from rfl, decodeNode_27]
                unfold mkGateNode; simp [hgx, hgy]
              · rw [show (30#32).toNat = 30 from rfl, decodeNode_30]
                unfold mkGateNode; simp [hgx, hgy]
            refine wp_call_of_spec _ _ (hGate (cfg.stPtr, op32, x, y, ()) m1 _ X ?_)
            refine ⟨cfg, s1, .gate g ex ey, R, rfl, hBox.hCfg, hInv1, hm1, ⟨hlo, hhi⟩,
              hwf, hdec, ?_⟩
            intro res s2 m2 hInv2 hExt2 hm2 hres
            sym =>
              fsteps_nogrp
              ftactic =>
                refine hBox.hQ res s2 m2 hInv2 (hExt1.trans hExt2) hm2 ?_
                intro hne; obtain ⟨hlt, e', hgr', he'⟩ := hres hne
                exact ⟨hlt, e', hgr', fun env => by rw [he' env]; exact hev env⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              obtain ⟨hlt2, hevd⟩ :=
                outDag_bconst_of_idx0 hBox.hInv hndCapLt hd hgd (by assumption)
              refine wp_join_state (ts := [i32]) (fun res : BitVec 32 => (res, ()))
                (fun res m' => Q (res, ()) m') (by intro _ res m' h; sym => fsteps_nogrp) ?_
              intro JR hJR; sym =>
                fsteps_nogrp
                · ftactic =>
                    have hv1 : ndW s.outNd (5 * d.toNat + 2) = 1 :=
                      ndW_idx2_one_of_ne_zero hndCapLt (by omega) hndLen hlt2 (by assumption)
                    exact hBox.hQ l s m0 hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                      ⟨hl, el, hgl, fun env => by rw [← hSem env, hevd env, hv1]; rfl⟩)
                · ftactic =>
                    have hv0 : ndW s.outNd (5 * d.toNat + 2) = 0 :=
                      ndW_idx2_eq_of_eq hndCapLt (by omega) hndLen 0#32 (by assumption)
                    exact hBox.hQ r s m0 hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                      ⟨hr, er, hgr, fun env => by rw [← hSem env, hevd env, hv0]; rfl⟩)
          · ftactic =>
              have hlr : l = r := by assumption
              subst hlr; rw [hgl] at hgr; cases hgr
              exact hBox.hQ l s m0 hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                ⟨hl, el, hgl, fun env => by rw [← hSem env]; cases ed.eval env <;> rfl⟩)
          · ftactic =>
              -- Join E1: after `if (lc && rc) { ... }`
              refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m1 => m1 = m0) ?_ ?_
              · intro _JE1 _ m1 rfl
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      obtain ⟨hltl, hevl⟩ :=
                        outDag_bconst_of_idx0 hBox.hInv hndCapLt hl hgl (by assumption)
                      have hvl1 : ndW s.outNd (5 * l.toNat + 2) = 1 :=
                        ndW_idx2_one_of_ne_zero hndCapLt (by omega) hndLen hltl (by assumption)
                      exact hCallGate 30#32 d r s m1 ed er .or hBox.hInv (OutDagExt.refl s) hm
                        (.inr ⟨rfl, rfl⟩) hd hr hgd hgr (fun env => by
                          rw [← hSem env, hevl env, hvl1]; cases ed.eval env <;> simp [Gate.eval])
                  · ftactic =>
                      obtain ⟨_, hevl⟩ :=
                        outDag_bconst_of_idx0 hBox.hInv hndCapLt hl hgl (by assumption)
                      have hvl0 : ndW s.outNd (5 * l.toNat + 2) = 0 :=
                        ndW_idx2_eq_of_eq hndCapLt (by omega) hndLen 0#32 (by assumption)
                      refine wp_call_of_spec _ _ (hBNot (cfg.stPtr, d, ()) m1 _ X ?_)
                      refine ⟨cfg, s, ed, R, rfl, hBox.hCfg, hBox.hInv, hm, hd, hgd, ?_⟩
                      intro nd_d s1 m1a hInv1 hExt1 hm1 hres1
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hBox.hQ rwErr s1 m1a hInv1 hExt1 hm1 (fun h => (h rfl).elim)
                        · ftactic =>
                            have hne : nd_d ≠ rwErr := by assumption
                            obtain ⟨hnd_lt, end_d, hgnd, hevnd⟩ := hres1 hne
                            have hr1 : r.toNat < s1.nn := Nat.lt_of_lt_of_le hr hExt1.nnLe
                            have hgr1 : s1.ndMap.get? r.toNat = some (.bool er) := by
                              rw [(hExt1.ndEq r.toNat hr).2]; exact hgr
                            exact hCallGate 27#32 nd_d r s1 m1a end_d er .and hInv1 hExt1 hm1
                              (.inl ⟨rfl, rfl⟩) hnd_lt hr1 hgnd hgr1 (fun env => by
                                rw [← hSem env, hevl env, hvl0, hevnd env]
                                cases ed.eval env <;> simp [Gate.eval])
                  · ftactic =>
                      obtain ⟨_, hevr⟩ :=
                        outDag_bconst_of_idx0 hBox.hInv hndCapLt hr hgr (by assumption)
                      have hvr0 : ndW s.outNd (5 * r.toNat + 2) = 0 :=
                        ndW_idx2_eq_of_eq hndCapLt (by omega) hndLen 0#32 (by assumption)
                      exact hCallGate 27#32 d l s m1 ed el .and hBox.hInv (OutDagExt.refl s) hm
                        (.inl ⟨rfl, rfl⟩) hd hl hgd hgl (fun env => by
                          rw [← hSem env, hevr env, hvr0]; cases ed.eval env <;> simp [Gate.eval])
                  · ftactic =>
                      obtain ⟨hltr, hevr⟩ :=
                        outDag_bconst_of_idx0 hBox.hInv hndCapLt hr hgr (by assumption)
                      have hvr1 : ndW s.outNd (5 * r.toNat + 2) = 1 :=
                        ndW_idx2_one_of_ne_zero hndCapLt (by omega) hndLen hltr (by assumption)
                      refine wp_call_of_spec _ _ (hBNot (cfg.stPtr, d, ()) m1 _ X ?_)
                      refine ⟨cfg, s, ed, R, rfl, hBox.hCfg, hBox.hInv, hm, hd, hgd, ?_⟩
                      intro nd_d s1 m1a hInv1 hExt1 hm1 hres1
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hBox.hQ rwErr s1 m1a hInv1 hExt1 hm1 (fun h => (h rfl).elim)
                        · ftactic =>
                            have hne : nd_d ≠ rwErr := by assumption
                            obtain ⟨hnd_lt, end_d, hgnd, hevnd⟩ := hres1 hne
                            have hl1 : l.toNat < s1.nn := Nat.lt_of_lt_of_le hl hExt1.nnLe
                            have hgl1 : s1.ndMap.get? l.toNat = some (.bool el) := by
                              rw [(hExt1.ndEq l.toNat hl).2]; exact hgl
                            exact hCallGate 30#32 nd_d l s1 m1a end_d el .or hInv1 hExt1 hm1
                              (.inr ⟨rfl, rfl⟩) hnd_lt hl1 hgnd hgl1 (fun env => by
                                rw [← hSem env, hevr env, hvr1, hevnd env]
                                cases ed.eval env <;> simp [Gate.eval])
                  · ftactic =>
                      have ⟨htd, _⟩ := outDag_bool_info hBox.hInv hd hgd
                      have ⟨htl, _⟩ := outDag_bool_info hBox.hInv hl hgl
                      have ⟨htr, _⟩ := outDag_bool_info hBox.hInv hr hgr
                      have hwf :=
                        nodeArgsOk_ite (inBs := cfg.inBs) (nc := s.nc) hd hl hr htd htl htr
                      have hdec : decodeNode cfg.vars s.cwMap s.ndMap 31 1 d.toNat l.toNat r.toNat =
                          some (.bool (.ite ed el er)) := by
                        rw [decodeNode_31]; simp [hgd, hgl, hgr]
                      refine wp_call_of_spec _ _
                        (hRaw (cfg.stPtr, 31#32, 1#32, d, l, r, ()) m1 _ X ?_)
                      refine ⟨cfg, s, .bool (.ite ed el er), R, rfl, hBox.hCfg, hBox.hInv, hm,
                        hwf, hdec, ?_⟩
                      intro res s' m' hInv' hExt' hm' hres
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine hBox.hQ res s' m' hInv' hExt' hm' ?_
                          intro hne; obtain ⟨hlt, hgr'⟩ := hres hne
                          exact ⟨hlt, .ite ed el er, hgr',
                            fun env => by simp [BVLogicalExpr.eval, hSem env]⟩
              · intro JE1 hJE1
                exact opt_ite_both_const_wp hBNot hBox hm hd hl hr hgd hgl hgr hSem
                  (outDag_bconst_of_beq hBox.hInv hndCapLt hl hgl)
                  (outDag_bconst_of_beq hBox.hInv hndCapLt hr hgr)
                  JE1 hJE1
      · intro J0 hJ0
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hd0' : d0.toNat * 5 * 4 % 18446744073709551616 / 4 = 5 * d0.toNat := by omega
              have hbn : ndW s.outNd (5 * d0.toNat) = opBNot := by
                rw [ndW_of_getElem (by omega)]
                exact congrArg BitVec.toNat (by simpa [hd0'] using hc)
              obtain ⟨hx_lt, ex, hgx, hevd⟩ := outDag_inv_bnot hBox.hInv hd0 hgd0 hbn
              have hx_nat : (s.outNd[((BitVec.setWidth 64 d0 * 5#64 + 2#64) * 4#64).toNat / 4]'(by
                  rw [hdd2]; omega)).toNat = ndW s.outNd (5 * d0.toNat + 2) := by
                rw [ndW_of_getElem (by omega)]; simp only [hdd2]
              refine hJ0 (_, r0, l0) mem ⟨rfl, ?_, hr0, hl0, ex, er0, el0, ?_, hgr0, hgl0, ?_⟩
              · rw [hx_nat]; exact Nat.lt_trans hx_lt hd0
              · rw [hx_nat]; exact hgx
              · intro env; dsimp only [fT]; rw [hevd env]; cases ex.eval env <;> rfl
          · ftactic =>
              exact hJ0 (d0, l0, r0) mem ⟨rfl, hd0, hl0, hr0, ed0, el0, er0,
                hgd0, hgl0, hgr0, fun _ => rfl⟩

public theorem rw_opt_ult_lsb_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hEq : Γ.Has "rw_opt_eq" rwOptEqSpec)
    (hBConst : Γ.Has "rw_emit_bconst" rwEmitBconstSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec) :
    ∀ xs m Q X, rwOptUltLsbSpec xs m Q X → Func.wp Γ rw_opt_ult_lsb_body xs m Q X := by
  rintro ⟨stPtr, op, a, b, ⟨⟩⟩ mem Q X ⟨cfg, s, eT, R, rfl, hCfg, hInv, hm, hop, hwf, hdec, hQ⟩
  unfold Func.wp rw_opt_ult_lsb_body
  obtain ⟨ha, aw, ea, hga, hwa, hUlt, hLsb⟩ := decode_ult_lsb_eq hInv hop hwf hdec
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen; have hok0Len := hInv.ok0Len; have hok1Len := hInv.ok1Len
  have hBox : OptBoolCtx cfg s (fun env => eT.eval env) R Q := ⟨hCfg, hInv, hQ⟩
  have hMeta : NodeArgsOk cfg.inBs s.nc s.nn s.outNd op.toNat 1 a.toNat b.toNat 0 ∧
      decodeNode cfg.vars s.cwMap s.ndMap op.toNat 1 a.toNat b.toNat 0 = some (.bool eT) :=
    ⟨hwf, hdec⟩
  clear hCfg hInv hwf hdec hQ
  obtain ⟨_, _, _, hda1, hma1, _, _, _, _, hda8, hma8⟩ :=
    rw_idx_arith hndCapLt (by omega : a.toNat < cfg.ndCap)
  have ha_ok0 : a.toNat < s.ok0.length := by rw [hok0Len]; omega
  have ha_ok1 : a.toNat < s.ok1.length := by rw [hok1Len]; omega
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hop23 : op = 23#32 := by assumption
        have h23 : op.toNat = opUlt := by rw [hop23]; rfl
        obtain ⟨hb, eb, hgb, hevu⟩ := hUlt h23
        have hab : a = b := by assumption
        subst hab; rw [hga] at hgb; cases hgb
        exact ret_bconst_wp hBConst hBox hm 0#32 (fun env => by
          rw [hevu env, rw_ult_self]; rfl)
    · ftactic =>
        have hop23 : op = 23#32 := by assumption
        have h23 : op.toNat = opUlt := by rw [hop23]; rfl
        obtain ⟨hb, eb, hgb, hevu⟩ := hUlt h23
        generalize haw_eq :
          s.outNd[((BitVec.setWidth 64 a * 5#64 + 1#64) * 4#64).toNat / 4]'(by
            rw [hda1]; omega) = aw32
        have haw_nat : aw32.toNat = aw := by
          rw [← haw_eq, ← hwa, ndW_of_getElem (by omega)]; simp only [hda1]
        obtain ⟨_, _, _, _, _, _, _, _, _, hdb8, hmb8⟩ :=
          rw_idx_arith hndCapLt (by omega : b.toNat < cfg.ndCap)
        have hb_ok0 : b.toNat < s.ok0.length := by rw [hok0Len]; omega
        have hb_ok1 : b.toNat < s.ok1.length := by rw [hok1Len]; omega
        refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mF => mF = mem) ?_ ?_
        · intro _JF _ mF rfl
          obtain ⟨hwf, hdec⟩ := hMeta
          rw [h23] at hwf hdec
          refine wp_call_of_spec _ _
            (hRaw (cfg.stPtr, 23#32, 1#32, a, b, 0#32, ()) mF _ X ?_)
          refine ⟨cfg, s, .bool eT, R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩
          intro res s' m' hInv' hExt' hm' hres
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hBox.hQ res s' m' hInv' hExt' hm' ?_
              intro hne; obtain ⟨hlt, hgr⟩ := hres hne
              exact ⟨hlt, eT, hgr, fun _ => rfl⟩
        · intro JF hJF
          sym =>
            fsteps_nogrp
            · ftactic =>
                have haw64 : aw ≤ 64 := by
                  have : aw32.toNat ≤ 64 := by bv_omega
                  omega
                refine wp_call_of_spec _ _ (hMask (aw32, ()) mem _ X ?_)
                dsimp only [rwMask64Spec]; rw [haw_nat]
                have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
                have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.hInv hb hgb
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hlt : (~~~s.ok0[a.toNat]'ha_ok0 &&& mask64 aw).toNat <
                          (s.ok1[b.toNat]'hb_ok1 &&& mask64 aw).toNat := by assumption
                      rw [ok_getElem_eq_getD ha_ok0, ok_getElem_eq_getD hb_ok1] at hlt
                      exact ret_bconst_wp hBConst hBox hm 1#32 (fun env => by
                        rw [hevu env, kb_ult_true haw64 (hkba env) (hkbb env) hlt]; rfl)
                  · ftactic =>
                      have hge : (~~~s.ok0[b.toNat]'hb_ok0 &&& mask64 aw).toNat ≤
                          (s.ok1[a.toNat]'ha_ok1 &&& mask64 aw).toNat := by assumption
                      rw [ok_getElem_eq_getD hb_ok0, ok_getElem_eq_getD ha_ok1] at hge
                      exact ret_bconst_wp hBConst hBox hm 0#32 (fun env => by
                        rw [hevu env, kb_ult_false haw64 (hkba env) (hkbb env) hge]; rfl)
                  · ftactic =>
                      refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, a, aw32, ()) mem _ X ?_)
                      refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ha, ?_⟩
                      intro isca hisca
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hta : isca = true := by assumption
                            rw [haw_nat] at hisca
                            have ⟨_, hfa⟩ := hisca hta
                            have hmin0 : (s.ok1[a.toNat]'ha_ok1 &&& mask64 aw) = 0#64 :=
                              by assumption
                            have hcva := outDag_const_val hBox.hInv ha haw64 hga hfa
                            refine wp_call_of_spec _ _
                              (hEq (cfg.stPtr, b, a, ()) mem _ X ?_)
                            refine ⟨cfg, s, aw, eb, ea, R, rfl, hBox.hCfg, hBox.hInv, hm,
                              hb, ha, hgb, hga, ?_⟩
                            intro eq0 s1 m1 hInv1 hExt1 hm1 hres1
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hBox.hQ rwErr s1 m1 hInv1 hExt1 hm1
                                    (fun h => (h rfl).elim)
                              · ftactic =>
                                  have hne : eq0 ≠ rwErr := by assumption
                                  obtain ⟨heq_lt, eeq, hgeq, heveq⟩ := hres1 hne
                                  have ⟨hteq, _⟩ := outDag_bool_info hInv1 heq_lt hgeq
                                  have hwf_bn := nodeArgsOk_bnot (inBs := cfg.inBs)
                                    (nc := s1.nc) heq_lt hteq
                                  have hdec_bn : decodeNode cfg.vars s1.cwMap s1.ndMap
                                      26 1 eq0.toNat 0 0 = some (.bool (.not eeq)) := by
                                    rw [decodeNode_26]; simp [hgeq]
                                  refine wp_call_of_spec _ _
                                    (hRaw (cfg.stPtr, 26#32, 1#32, eq0, 0#32, 0#32, ())
                                      m1 _ X ?_)
                                  refine ⟨cfg, s1, .bool (.not eeq), R,
                                    rfl, hBox.hCfg, hInv1, hm1, hwf_bn, hdec_bn, ?_⟩
                                  intro res s2 m2 hInv2 hExt2 hm2 hres2
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine hBox.hQ res s2 m2 hInv2
                                        (hExt1.trans hExt2) hm2 ?_
                                      intro hner; obtain ⟨hltr, hgr⟩ := hres2 hner
                                      refine ⟨hltr, .not eeq, hgr, fun env => ?_⟩
                                      change (!eeq.eval env) = eT.eval env
                                      rw [heveq env, hevu env, hcva env,
                                        ← ok_getElem_eq_getD ha_ok1, hmin0]
                                      exact (rw_zero_ult (eb.eval env)).symm
                        · ftactic => exact hJF () mem rfl
                        · ftactic => exact hJF () mem rfl
            · ftactic => exact hJF () mem rfl
    · ftactic =>
        have h24 : op.toNat = opGetLsbD := by
          have hne : op ≠ 23#32 := by assumption
          rcases hop with h | h
          · exact absurd (BitVec.eq_of_toNat_eq h) hne
          · exact h
        have hevl := hLsb h24
        have hge : aw ≤ b.toNat := by
          have h1 : (a.toNat % 18446744073709551616 * 5 + 1) * 4 %
              18446744073709551616 / 4 = 5 * a.toNat + 1 := by omega
          have h : (s.outNd[(a.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 1) % 2 ^ 64 *
              (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega)).toNat ≤ b.toNat := by assumption
          rw [← hwa, ndW_of_getElem (by omega)]; simpa [h1] using h
        exact ret_bconst_wp hBConst hBox hm 0#32 (fun env => by
          rw [hevl env, BitVec.getLsbD_of_ge _ _ hge]; rfl)
    · ftactic =>
        have h24 : op.toNat = opGetLsbD := by
          have hne : op ≠ 23#32 := by assumption
          rcases hop with h | h
          · exact absurd (BitVec.eq_of_toNat_eq h) hne
          · exact h
        have hevl := hLsb h24
        have hblt : b.toNat < aw := by
          have h1 : (a.toNat % 18446744073709551616 * 5 + 1) * 4 %
              18446744073709551616 / 4 = 5 * a.toNat + 1 := by omega
          have h : ¬ (s.outNd[(a.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 1) % 2 ^ 64 *
              (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega)).toNat ≤ b.toNat := by assumption
          rw [← hwa, ndW_of_getElem (by omega)]
          have h' : ¬ (s.outNd[5 * a.toNat + 1]'(by omega)).toNat ≤ b.toNat := by
            simpa [h1] using h
          omega
        refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mF => mF = mem) ?_ ?_
        · intro _JF _ mF rfl
          obtain ⟨hwf, hdec⟩ := hMeta
          rw [h24] at hwf hdec
          refine wp_call_of_spec _ _
            (hRaw (cfg.stPtr, 24#32, 1#32, a, b, 0#32, ()) mF _ X ?_)
          refine ⟨cfg, s, .bool eT, R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩
          intro res s' m' hInv' hExt' hm' hres
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hBox.hQ res s' m' hInv' hExt' hm' ?_
              intro hne; obtain ⟨hlt, hgr⟩ := hres hne
              exact ⟨hlt, eT, hgr, fun _ => rfl⟩
        · intro JF hJF
          sym =>
            fsteps_nogrp
            · ftactic =>
                have haw64 : aw ≤ 64 := by
                  have h1 : (a.toNat % 18446744073709551616 * 5 + 1) * 4 %
                      18446744073709551616 / 4 = 5 * a.toNat + 1 := by omega
                  have h : (s.outNd[(a.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 1) % 2 ^ 64 *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega)).toNat ≤ 64 := by bv_omega
                  rw [← hwa, ndW_of_getElem (by omega)]; simpa [h1] using h
                have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
                have hne : ((s.ok0.getD a.toNat 0#64 >>> b.toNat) &&& 1#64) ≠ 0#64 := by
                  have hbmod : b.toNat % 18446744073709551616 % 64 = b.toNat := by omega
                  simpa [ok_getElem_eq_getD ha_ok0, hbmod] using hc
                exact ret_bconst_wp hBConst hBox hm 0#32 (fun env => by
                  rw [hevl env, (kb_getLsbD_bit haw64 hblt (hkba env)).1 hne]; rfl)
            · ftactic =>
                have haw64 : aw ≤ 64 := by
                  have h1 : (a.toNat % 18446744073709551616 * 5 + 1) * 4 %
                      18446744073709551616 / 4 = 5 * a.toNat + 1 := by omega
                  have h : (s.outNd[(a.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 1) % 2 ^ 64 *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega)).toNat ≤ 64 := by bv_omega
                  rw [← hwa, ndW_of_getElem (by omega)]; simpa [h1] using h
                have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
                have hne : ((s.ok1.getD a.toNat 0#64 >>> b.toNat) &&& 1#64) ≠ 0#64 := by
                  have hbmod : b.toNat % 18446744073709551616 % 64 = b.toNat := by omega
                  simpa [ok_getElem_eq_getD ha_ok1, hbmod] using hc
                exact ret_bconst_wp hBConst hBox hm 1#32 (fun env => by
                  rw [hevl env, (kb_getLsbD_bit haw64 hblt (hkba env)).2 hne]; rfl)
            · ftactic => exact hJF () mem rfl
            · ftactic => exact hJF () mem rfl

end LeanQbe.T.Examples.Bitblast.Rewrite
