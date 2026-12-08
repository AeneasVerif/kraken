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
# `Bitblast.Rewrite.Proofs2b`: WP Proofs for `rw_opt_add`, `rw_opt_mul`, `rw_opt_divmod`

Proves `Func.wp` (`<= std3`, `0` `sorry`) for `rw_opt_add`, `rw_opt_mul`, and `rw_opt_divmod`,
covering exact monotone-carry KnownBits addition, double-negation elimination, pow2
`mul`/`udiv`/`umod` -> `append`/`extract` strength reduction, and trailing-zero KnownBits
propagation for multiplication.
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

/-- Contract for `rw_opt_divmod(st, op, w, a, b)` (`op ∈ {opUdiv, opUmod}`). -/
@[expose] def rwOptDivmodSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun ⟨stPtr, op, w, a, b, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (ea eb : BVExpr w.toNat) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      (op.toNat = opUdiv ∨ op.toNat = opUmod) ∧
      a.toNat < s.nn ∧ b.toNat < s.nn ∧
      s.ndMap.get? a.toNat = some (.bv w.toNat ea) ∧
      s.ndMap.get? b.toNat = some (.bv w.toNat eb) ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧
          ∃ e' : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e') ∧
            ∀ env, e'.eval env =
              if op.toNat = opUdiv then ea.eval env / eb.eval env
              else ea.eval env % eb.eval env) →
        Q (res, ()) mem'

end

/-! ## 1. Pure Soundness & Helper Lemmas -/

private structure OptBin2Ctx (evalOp : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w)
    (cfg : RwCfg) (s : RwState) (w : BitVec 32) (ea0 eb0 : BVExpr w.toNat)
    (R : Mem 64 → Prop) (Q : Post [i32]) where
  hCfg : RwCfgWf cfg
  hInv : OutDagInv cfg s
  hQ   : ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
    OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
    (res ≠ rwErr → res.toNat < s'.nn ∧
      ∃ e' : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e') ∧
        ∀ env, e'.eval env = evalOp (ea0.eval env) (eb0.eval env)) →
    Q (res, ()) mem'

private theorem ret_c64_wp {evalOp : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w}
    {cfg : RwCfg} {s : RwState} {w : BitVec 32} {ea0 eb0 : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64}
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hBox : OptBin2Ctx evalOp cfg s w ea0 eb0 R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (cval : BitVec 64)
    (heq : ∀ env, evalOp (ea0.eval env) (eb0.eval env) = BitVec.ofNat w.toNat cval.toNat) :
    wp Γ Q X (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
      (Arg.var cfg.stPtr, Arg.var w, Arg.var cval, ())
      fun r => Expr.ret (Arg.var r.fst, ())) mem := by
  refine wp_call_of_spec _ _ (hConst (cfg.stPtr, w, cval, ()) mem _ X ?_)
  refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
  intro res s' m' hInv' hExt' hm' hres
  sym => fsteps_nogrp; ftactic =>
  refine hBox.hQ res s' m' hInv' hExt' hm' ?_
  intro hne; obtain ⟨_, hlt, e', hget, hev⟩ := hres hne
  exact ⟨hlt, e', hget, fun env => by rw [hev env, heq env]⟩

private theorem emit_bin2_fin_wp {evalOp : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w}
    {cfg : RwCfg} {s : RwState} {w a b : BitVec 32} {ea0 eb0 ea eb : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64}
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBin2Ctx evalOp cfg s w ea0 eb0 R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (op : BitVec 32) (bop : BVBinOp) (k0 k1 : BitVec 64)
    (hlo : opAnd ≤ op.toNat) (hhi : op.toNat ≤ opUmod)
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w.toNat ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv w.toNat eb))
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap op.toNat w.toNat a.toNat b.toNat 0 =
      some (.bv w.toNat (.bin ea bop eb)))
    (hev : ∀ env, (BVExpr.bin ea bop eb).eval env = evalOp (ea0.eval env) (eb0.eval env))
    (hkb : ∀ env, KnownBitsSound w.toNat k0 k1 (evalOp (ea0.eval env) (eb0.eval env))) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
        (Arg.var cfg.stPtr, Arg.var op, Arg.var w, Arg.var a, Arg.var b, Arg.imm 0, ()) fun r =>
      Expr.call (as := [i64, i32, i32, i64, i64]) (bs := [i32]) "rw_finish_bv"
        (Arg.var cfg.stPtr, Arg.var r.fst, Arg.var w, Arg.var k0, Arg.var k1, ()) fun r2 =>
        Expr.ret (Arg.var r2.fst, ())) mem := by
  have ⟨hta, hwa, _⟩ := outDag_bv_info hBox.hInv ha hga
  have ⟨htb, hwb, _⟩ := outDag_bv_info hBox.hInv hb hgb
  have hwf := nodeArgsOk_bvBin (inBs := cfg.inBs) (nc := s.nc) hlo hhi ha hb hta htb hwa hwb
  refine wp_call_of_spec _ _ (hRaw (cfg.stPtr, op, w, a, b, 0#32, ()) mem _ X ?_)
  refine ⟨cfg, s, .bv w.toNat (.bin ea bop eb), R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩
  intro idx s1 m1 hInv1 hExt1 hm1 hres1
  refine wp_call_of_spec _ _ (hFin (cfg.stPtr, idx, w, k0, k1, ()) m1 _ X ?_)
  refine ⟨cfg, s1, R, rfl, hBox.hCfg, hInv1, hm1, ?_, ?_⟩
  · intro hne
    obtain ⟨hlt1, hget1⟩ := hres1 hne
    exact ⟨hlt1, .bin ea bop eb, hget1, fun env => by rw [hev env]; exact hkb env⟩
  · intro res s2 m2 hInv2 hExt2 hm2 hres2
    sym => fsteps_nogrp; ftactic =>
    refine hBox.hQ res s2 m2 hInv2 (hExt1.trans hExt2) hm2 ?_
    intro hne
    obtain ⟨hne1, hlt2, e0, e', hget0, hget', hev'⟩ := hres2 hne
    obtain ⟨_, hget1⟩ := hres1 hne1
    rw [hget1] at hget0; cases hget0
    exact ⟨hlt2, e', hget', fun env => by rw [hev' env, hev env]⟩

private theorem opt_add_not_pair {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {w : Nat} {a b : BitVec 32} {ea eb : BVExpr w} (ha : a.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv w eb))
    (hop : ndW s.outNd (5 * a.toNat) = opNot) (harg : ndW s.outNd (5 * a.toNat + 2) = b.toNat) :
    ∀ env, ea.eval env + eb.eval env = BitVec.allOnes w := by
  obtain ⟨_, eb', hgb', hev⟩ := outDag_inv_not hInv ha hga hop
  rw [harg, hgb] at hgb'; cases hgb'
  intro env; rw [hev env, BitVec.add_comm, rw_add_not_self]

private theorem opt_add_double_neg {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {w : Nat} (hw64 : w ≤ 64) {a b : BitVec 32} {ea eb : BVExpr w}
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv w eb))
    (hnot_a : ndW s.outNd (5 * a.toNat) = opNot)
    (hfull_b : ((s.ok0.getD b.toNat 0#64 ||| s.ok1.getD b.toNat 0#64) &&& mask64 w) = mask64 w)
    (hone_b : (s.ok1.getD b.toNat 0#64 &&& mask64 w) = 1#64 &&& mask64 w)
    (hadd_in : ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2)) = opAdd)
    {ia ib : Nat}
    (hia_ib : (ia = ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 2) ∧
               ib = ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 3)) ∨
              (ia = ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 3) ∧
               ib = ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 2)))
    (hnot_ia : ndW s.outNd (5 * ia) = opNot)
    (hfull_ib : ((s.ok0.getD ib 0#64 ||| s.ok1.getD ib 0#64) &&& mask64 w) = mask64 w)
    (hone_ib : (s.ok1.getD ib 0#64 &&& mask64 w) = 1#64 &&& mask64 w) :
    let x := ndW s.outNd (5 * ia + 2)
    x < s.nn ∧ ∃ ex : BVExpr w, s.ndMap.get? x = some (.bv w ex) ∧
      ∀ env, ex.eval env = ea.eval env + eb.eval env := by
  obtain ⟨hin_lt, ein, hgin, hev_a⟩ := outDag_inv_not hInv ha hga hnot_a
  have hin_nn : ndW s.outNd (5 * a.toNat + 2) < s.nn := Nat.lt_trans hin_lt ha
  obtain ⟨h2lt, h3lt, e2, e3, hg2, hg3, _, _, _, hadd_ev, _⟩ :=
    outDag_inv_bin hInv hin_nn hgin hadd_in (by decide) (by decide)
  have hcb := outDag_const_val hInv hb hw64 hgb hfull_b
  rcases hia_ib with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hia_nn : ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 2) < s.nn :=
      Nat.lt_trans h2lt hin_nn
    have hib_nn : ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 3) < s.nn :=
      Nat.lt_trans h3lt hin_nn
    obtain ⟨hx_lt, ex, hgx, hev_ia⟩ := outDag_inv_not hInv hia_nn hg2 hnot_ia
    have hcib := outDag_const_val hInv hib_nn hw64 hg3 hfull_ib
    refine ⟨Nat.lt_trans hx_lt hia_nn, ex, hgx, fun env => ?_⟩
    rw [hev_a env, hcb env, hone_b, ofNat_and_mask64 hw64, hadd_ev rfl env, hev_ia env,
      hcib env, hone_ib, ofNat_and_mask64 hw64]
    change ex.eval env = ~~~(~~~(ex.eval env) + 1#w) + 1#w
    exact (rw_neg_neg (ex.eval env)).symm
  · have hia_nn : ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 3) < s.nn :=
      Nat.lt_trans h3lt hin_nn
    have hib_nn : ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 2) < s.nn :=
      Nat.lt_trans h2lt hin_nn
    obtain ⟨hx_lt, ex, hgx, hev_ia⟩ := outDag_inv_not hInv hia_nn hg3 hnot_ia
    have hcib := outDag_const_val hInv hib_nn hw64 hg2 hfull_ib
    refine ⟨Nat.lt_trans hx_lt hia_nn, ex, hgx, fun env => ?_⟩
    rw [hev_a env, hcb env, hone_b, ofNat_and_mask64 hw64, hadd_ev rfl env, BitVec.add_comm,
      hev_ia env, hcib env, hone_ib, ofNat_and_mask64 hw64]
    change ex.eval env = 1#w + ~~~(1#w + ~~~(ex.eval env))
    rw [BitVec.add_comm 1#w (~~~(ex.eval env)), BitVec.add_comm 1#w]
    exact (rw_neg_neg (ex.eval env)).symm

private theorem ctz64_lt_known0 {w : Nat} (hw : w ≤ 64) {k0 k1 : BitVec 64} {v : BitVec w}
    (hkb : KnownBitsSound w k0 k1 v) :
    v.toNat % 2 ^ min (ctz64 (~~~k0 &&& mask64 w)) w = 0 := by
  let x := ~~~k0 &&& mask64 w
  have hbit0 : ∀ j < min (ctz64 x) w, v.getLsbD j = false := by
    intro j hj
    have hjw : j < w := by omega
    have hj64 : j < 64 := by omega
    have hxj : x.getLsbD j = false := by
      by_cases hx0 : x = 0#64
      · simp [hx0]
      · have hctz : ctz64 x = ctz64Aux 64 x 0 := by unfold ctz64; simp [hx0]
        have hsp := ctz64Aux_spec 64 x 0 x.isLt hx0
        have hmod : x.toNat % 2 ^ ctz64 x = 0 := by simpa [hctz] using hsp.2.1
        have hlt_c : j < ctz64 x := by omega
        rw [← BitVec.testBit_toNat]
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
        rw [hq]
        have hpow : 2 ^ ctz64 x = 2 ^ j * 2 ^ (ctz64 x - j) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, Nat.mul_assoc, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
        have hsub : ctz64 x - j = (ctz64 x - j - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
        simp [Nat.and_comm 1, Nat.and_one_is_mod]
    have hk0j : k0.getLsbD j = true := by
      simp only [x, BitVec.getLsbD_and, BitVec.getLsbD_not, mask64_getLsbD, hjw, hj64,
        and_self, decide_true, Bool.and_true, Bool.true_and] at hxj
      cases h : k0.getLsbD j <;> simp [h] at hxj; rfl
    exact (hkb hw j hjw).1 hk0j
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hi : i < min (ctz64 x) w
  · simp [BitVec.testBit_toNat, hbit0 i hi]
  · simp [x, hi]

private theorem kb_mul_tz {w : Nat} (hw : w ≤ 64) {k0a k1a k0b k1b : BitVec 64}
    {va vb : BitVec w} (ha : KnownBitsSound w k0a k1a va) (hb : KnownBitsSound w k0b k1b vb) :
    let tz := min (ctz64 (~~~k0a &&& mask64 w) + ctz64 (~~~k0b &&& mask64 w)) w
    KnownBitsSound w (mask64 tz) 0#64 (va * vb) := by
  intro tz _ j hj
  refine ⟨fun htz => ?_, fun h => by simp at h⟩
  simp only [mask64_getLsbD, decide_eq_true_eq] at htz
  have hjtz : j < tz := htz.1
  have hda : 2 ^ min (ctz64 (~~~k0a &&& mask64 w)) w ∣ va.toNat :=
    Nat.dvd_of_mod_eq_zero (ctz64_lt_known0 hw ha)
  have hdb : 2 ^ min (ctz64 (~~~k0b &&& mask64 w)) w ∣ vb.toNat :=
    Nat.dvd_of_mod_eq_zero (ctz64_lt_known0 hw hb)
  have hmul_dvd : 2 ^ tz ∣ (va * vb).toNat := by
    rw [BitVec.toNat_mul]
    have hpow_le :
        tz ≤ min (ctz64 (~~~k0a &&& mask64 w)) w + min (ctz64 (~~~k0b &&& mask64 w)) w := by
      have : tz = min (ctz64 (~~~k0a &&& mask64 w) + ctz64 (~~~k0b &&& mask64 w)) w := rfl; omega
    have hprod : 2 ^ (min (ctz64 (~~~k0a &&& mask64 w)) w + min (ctz64 (~~~k0b &&& mask64 w)) w) ∣
        va.toNat * vb.toNat := by rw [Nat.pow_add]; exact Nat.mul_dvd_mul hda hdb
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (Nat.min_le_right _ _))).mpr
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 hpow_le) hprod)
  obtain ⟨q, hq⟩ := hmul_dvd
  rw [← BitVec.testBit_toNat, hq]
  have hpow : 2 ^ tz = 2 ^ j * 2 ^ (tz - j) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  rw [hpow, Nat.mul_assoc, Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
  have hsub : tz - j = (tz - j - 1) + 1 := by omega
  rw [hsub, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
  simp [Nat.and_comm 1, Nat.and_one_is_mod]

private theorem opt_add_dneg_ret {cfg : RwCfg} {s : RwState} {w : BitVec 32}
    {ea0 eb0 : BVExpr w.toNat} {R : Mem 64 → Prop} {Q : Post [i32]} {mem : Mem 64}
    (hBox : OptBin2Ctx (· + ·) cfg s w ea0 eb0 R Q) (hw64 : w.toNat ≤ 64)
    (hm : (RwMem cfg s ⋆ R) mem) {x y : BitVec 32} {ex0 ey0 : BVExpr w.toNat}
    (hx : x.toNat < s.nn) (hy : y.toNat < s.nn)
    (hgx0 : s.ndMap.get? x.toNat = some (.bv w.toNat ex0))
    (hgy0 : s.ndMap.get? y.toNat = some (.bv w.toNat ey0))
    (hcomm' : ∀ env, ex0.eval env + ey0.eval env = ea0.eval env + eb0.eval env)
    (hnot_x : ndW s.outNd (5 * x.toNat) = opNot) (hy_ok1 : y.toNat < s.ok1.length)
    (hfull_y : ((s.ok0.getD y.toNat 0#64 ||| s.ok1.getD y.toNat 0#64) &&& mask64 w.toNat) =
      mask64 w.toNat)
    (hone_y : (s.ok1[y.toNat]'hy_ok1 &&& mask64 w.toNat) = 1#64 &&& mask64 w.toNat)
    (hadd_in : ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2)) = opAdd) (u v : BitVec 32)
    (hia_ib : (u.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 2) ∧
               v.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 3)) ∨
              (u.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 3) ∧
               v.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 2)))
    (hnot_u : ndW s.outNd (5 * u.toNat) = opNot) (hv_ok1 : v.toNat < s.ok1.length)
    (hfull_v : ((s.ok0.getD v.toNat 0#64 ||| s.ok1.getD v.toNat 0#64) &&& mask64 w.toNat) =
      mask64 w.toNat)
    (hone_v : (s.ok1[v.toNat]'hv_ok1 &&& mask64 w.toNat) = 1#64 &&& mask64 w.toNat)
    {idx : Nat} {hidx : idx < s.outNd.length} (hidx_eq : idx = 5 * u.toNat + 2) :
    Q (s.outNd[idx]'hidx, ()) mem := by
  obtain ⟨hx_nn, ex, hgx, hev_dn⟩ := opt_add_double_neg hBox.hInv hw64 hx hy hgx0 hgy0
    hnot_x hfull_y (by simpa [ok_getElem_eq_getD hy_ok1] using hone_y) hadd_in hia_ib
    hnot_u hfull_v (by simpa [ok_getElem_eq_getD hv_ok1] using hone_v)
  have hres_nat : (s.outNd[idx]'hidx).toNat = ndW s.outNd (5 * u.toNat + 2) := by
    subst hidx_eq; exact (ndW_of_getElem hidx).symm
  refine hBox.hQ (s.outNd[idx]'hidx) s mem hBox.hInv (OutDagExt.refl s) hm fun _ => ?_
  rw [hres_nat]; exact ⟨hx_nn, ex, hgx, fun env => by rw [hev_dn env, hcomm' env]⟩

private abbrev dnegLeafExpr (cfg : RwCfg) (w u v : BitVec 32) (J : Cont []) :
    Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var u, ()) } fun p1 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p1.fst, Arg.imm 5, ()) }
      fun p2 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p2.fst, Arg.imm 4, ()) }
        fun p3 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var cfg.outNdPtr, Arg.var p3.fst, ()) } fun p4 =>
          Expr.load i32 (Arg.var p4.fst) fun ld0 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                args := (Arg.var ld0, Arg.imm 10, ()) } fun p5 =>
              Expr.jnz (Arg.var p5.fst)
                (Expr.call (as := [i64, i32, i32]) (bs := [Ty.bool]) "rw_is_const"
                  (Arg.var cfg.stPtr, Arg.var v, Arg.var w, ()) fun pc =>
                  Expr.jnz (Arg.var pc.fst)
                    (Expr.let_
                      { sig := [i32], code := .zext 32 64, args := (.var v, ()) } fun pv1 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var pv1.fst, Arg.imm 8, ()) } fun pv2 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var cfg.ok1Ptr, Arg.var pv2.fst, ()) } fun pv3 =>
                          Expr.load i64 (Arg.var pv3.fst) fun ldv =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.and i64,
                                args := (Arg.var ldv, Arg.var (mask64 w.toNat), ()) } fun pv4 =>
                              Expr.let_
                                { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                  args := (Arg.var pv4.fst,
                                    Arg.var (1#64 &&& mask64 w.toNat), ()) } fun pv5 =>
                                Expr.jnz (Arg.var pv5.fst)
                                  (Expr.let_
                                    { sig := [i32], code := OpCode.zext 32 64,
                                      args := (Arg.var u, ()) } fun pu1 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var pu1.fst, Arg.imm 5, ()) } fun pu2 =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var pu2.fst, Arg.imm 2, ()) } fun pu3 =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.mul i64,
                                            args := (Arg.var pu3.fst, Arg.imm 4, ()) } fun pu4 =>
                                          Expr.let_
                                            { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var cfg.outNdPtr, Arg.var pu4.fst, ()) }
                                            fun pu5 =>
                                            Expr.load i32 (Arg.var pu5.fst) fun ldu2 =>
                                              Expr.ret (Arg.var ldu2, ()))
                                  (Expr.jump J ()))
                    (Expr.jump J ()))
                (Expr.jump J ())

private theorem wp_add_dneg_leaf {cfg : RwCfg} {s : RwState} {w x y u v : BitVec 32}
    {ea0 eb0 ex0 ey0 : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64} {J : Cont []}
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hBox : OptBin2Ctx (· + ·) cfg s w ea0 eb0 R Q) (hw64 : w.toNat ≤ 64)
    (hm : (RwMem cfg s ⋆ R) mem)
    (hx : x.toNat < s.nn) (hy : y.toNat < s.nn)
    (hgx0 : s.ndMap.get? x.toNat = some (.bv w.toNat ex0))
    (hgy0 : s.ndMap.get? y.toNat = some (.bv w.toNat ey0))
    (hcomm' : ∀ env, ex0.eval env + ey0.eval env = ea0.eval env + eb0.eval env)
    (hnot_x : ndW s.outNd (5 * x.toNat) = opNot) (hy_ok1 : y.toNat < s.ok1.length)
    (hfull_y : ((s.ok0.getD y.toNat 0#64 ||| s.ok1.getD y.toNat 0#64) &&& mask64 w.toNat) =
      mask64 w.toNat)
    (hone_y : (s.ok1[y.toNat]'hy_ok1 &&& mask64 w.toNat) = 1#64 &&& mask64 w.toNat)
    (hadd_in : ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2)) = opAdd)
    (hu_nn : u.toNat < s.nn) (hv_nn : v.toNat < s.nn)
    (hia_ib : (u.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 2) ∧
               v.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 3)) ∨
              (u.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 3) ∧
               v.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 2)))
    (hJ : ∀ u m', m' = mem → J u m') :
    wp Γ Q X (dnegLeafExpr cfg w u v J) mem := by
  have hndCapLt := hBox.hCfg.ndCapLt; have hnnLe := hBox.hInv.nnLe
  have hndLen := hBox.hInv.outNdLen; have hok1Len := hBox.hInv.ok1Len
  have huCap : u.toNat < cfg.ndCap := by omega
  have hvCap : v.toNat < cfg.ndCap := by omega
  obtain ⟨_, hdu0, hmu0, _, _, hdu2, hmu2, _, _, _, _⟩ := rw_idx_arith hndCapLt huCap
  obtain ⟨_, _, _, _, _, _, _, _, _, hdv8, hmv8⟩ := rw_idx_arith hndCapLt hvCap
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hnot_u := ndW_idx0_eq hndCapLt huCap hndLen 10#32 hc
      refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, v, w, ()) mem _ X ?_)
      refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hv_nn, ?_⟩
      intro iscv hiscv; sym =>
        fsteps_nogrp
        · ftactic =>
          exact opt_add_dneg_ret hBox hw64 hm hx hy hgx0 hgy0 hcomm' hnot_x hy_ok1 hfull_y hone_y
            hadd_in u v hia_ib hnot_u (by rw [hok1Len]; omega)
            (hiscv (by assumption)).2 (by assumption) hdu2
        · ftactic => exact rfl
        · ftactic => exact rfl
    · ftactic => exact rfl

private abbrev dnegInnerExpr (cfg : RwCfg) (w inner : BitVec 32) (J7 : Cont []) :
    Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var inner, ()) } fun p1 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p1.fst, Arg.imm 5, ()) }
      fun p2 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p2.fst, Arg.imm 4, ()) }
        fun p3 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var cfg.outNdPtr, Arg.var p3.fst, ()) } fun p4 =>
          Expr.load i32 (Arg.var p4.fst) fun ld0 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                args := (Arg.var ld0, Arg.imm 6, ()) } fun p5 =>
              Expr.jnz (Arg.var p5.fst)
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var inner, ()) }
                  fun pa1 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var pa1.fst, Arg.imm 5, ()) } fun pa2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var pa2.fst, Arg.imm 2, ()) } fun pa3 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var pa3.fst, Arg.imm 4, ()) } fun pa4 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var cfg.outNdPtr, Arg.var pa4.fst, ()) } fun pa5 =>
                          Expr.load i32 (Arg.var pa5.fst) fun ia =>
                            Expr.let_
                              { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var inner, ()) } fun pb1 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var pb1.fst, Arg.imm 5, ()) } fun pb2 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var pb2.fst, Arg.imm 3, ()) } fun pb3 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.mul i64,
                                      args := (Arg.var pb3.fst, Arg.imm 4, ()) } fun pb4 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var cfg.outNdPtr, Arg.var pb4.fst, ()) }
                                      fun pb5 =>
                                      Expr.load i32 (Arg.var pb5.fst) fun ib =>
                                        Expr.group (sig := [[]])
                                          (fun _Js8 =>
                                            Blocks.cons (ts := [])
                                              (fun _ => dnegLeafExpr cfg w ib ia J7)
                                              Blocks.nil)
                                          fun Js8 => dnegLeafExpr cfg w ia ib Js8.fst)
                (Expr.jump J7 ())

private theorem wp_add_dneg_inner {cfg : RwCfg} {s : RwState} {w x y inner : BitVec 32}
    {ea0 eb0 ex0 ey0 : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64} {J7 : Cont []}
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hBox : OptBin2Ctx (· + ·) cfg s w ea0 eb0 R Q) (hw64 : w.toNat ≤ 64)
    (hm : (RwMem cfg s ⋆ R) mem)
    (hx : x.toNat < s.nn) (hy : y.toNat < s.nn)
    (hgx0 : s.ndMap.get? x.toNat = some (.bv w.toNat ex0))
    (hgy0 : s.ndMap.get? y.toNat = some (.bv w.toNat ey0))
    (hcomm' : ∀ env, ex0.eval env + ey0.eval env = ea0.eval env + eb0.eval env)
    (hnot_x : ndW s.outNd (5 * x.toNat) = opNot) (hy_ok1 : y.toNat < s.ok1.length)
    (hfull_y : ((s.ok0.getD y.toNat 0#64 ||| s.ok1.getD y.toNat 0#64) &&& mask64 w.toNat) =
      mask64 w.toNat)
    (hone_y : (s.ok1[y.toNat]'hy_ok1 &&& mask64 w.toNat) = 1#64 &&& mask64 w.toNat)
    (hin_nat : inner.toNat = ndW s.outNd (5 * x.toNat + 2))
    (hin_nn : inner.toNat < s.nn)
    (hJ7 : ∀ u m', m' = mem → J7 u m') :
    wp Γ Q X (dnegInnerExpr cfg w inner J7) mem := by
  have hndCapLt := hBox.hCfg.ndCapLt; have hnnLe := hBox.hInv.nnLe
  have hndLen := hBox.hInv.outNdLen
  have hinCap : inner.toNat < cfg.ndCap := by omega
  obtain ⟨_, hdi0, hmi0, _, _, hdi2, hmi2, hdi3, hmi3, _, _⟩ := rw_idx_arith hndCapLt hinCap
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hadd_in : ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2)) = opAdd := by
        rw [← hin_nat]; exact ndW_idx0_eq hndCapLt hinCap hndLen 6#32 hc
      have hwf_in := (hBox.hInv.nodeWf inner.toNat hin_nn).2.2.2.2.1
        ⟨by rw [← hin_nat] at hadd_in; rw [hadd_in]; decide,
         by rw [← hin_nat] at hadd_in; rw [hadd_in]; decide⟩
      generalize hia_eq :
        s.outNd[((BitVec.setWidth 64 inner * 5#64 + 2#64) * 4#64).toNat / 4]'(by
          rw [hdi2]; omega) = ia
      generalize hib_eq :
        s.outNd[((BitVec.setWidth 64 inner * 5#64 + 3#64) * 4#64).toNat / 4]'(by
          rw [hdi3]; omega) = ib
      have hia_nat : ia.toNat = ndW s.outNd (5 * inner.toNat + 2) := by
        rw [← hia_eq, ndW_of_getElem (by omega)]; simp only [hdi2]
      have hib_nat : ib.toNat = ndW s.outNd (5 * inner.toNat + 3) := by
        rw [← hib_eq, ndW_of_getElem (by omega)]; simp only [hdi3]
      have hia_nn : ia.toNat < s.nn := by rw [hia_nat]; omega
      have hib_nn : ib.toNat < s.nn := by rw [hib_nat]; omega
      refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m8 => m8 = mem) ?_ ?_
      · intro _J8 _ m8 rfl
        exact wp_add_dneg_leaf hIsC hBox hw64 hm hx hy hgx0 hgy0 hcomm' hnot_x hy_ok1 hfull_y
          hone_y hadd_in hib_nn hia_nn
          (.inr ⟨by rw [← hin_nat, hib_nat], by rw [← hin_nat, hia_nat]⟩) hJ7
      · intro J8 hJ8
        exact wp_add_dneg_leaf hIsC hBox hw64 hm hx hy hgx0 hgy0 hcomm' hnot_x hy_ok1 hfull_y
          hone_y hadd_in hia_nn hib_nn
          (.inl ⟨by rw [← hin_nat, hia_nat], by rw [← hin_nat, hib_nat]⟩) hJ8
    · ftactic => exact rfl

private theorem wp_add_dneg_outer {cfg : RwCfg} {s : RwState} {w x y : BitVec 32}
    {ea0 eb0 ex0 ey0 : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64} {J : Cont []}
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hBox : OptBin2Ctx (· + ·) cfg s w ea0 eb0 R Q) (hw64 : w.toNat ≤ 64)
    (hm : (RwMem cfg s ⋆ R) mem)
    (hx : x.toNat < s.nn) (hy : y.toNat < s.nn)
    (hgx0 : s.ndMap.get? x.toNat = some (.bv w.toNat ex0))
    (hgy0 : s.ndMap.get? y.toNat = some (.bv w.toNat ey0))
    (hcomm' : ∀ env, ex0.eval env + ey0.eval env = ea0.eval env + eb0.eval env)
    (hJ : ∀ u m', m' = mem → J u m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var (BitVec.setWidth 64 x * 5#64), Arg.imm 4, ()) } fun p1 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var cfg.outNdPtr, Arg.var p1.fst, ()) } fun p2 =>
          Expr.load i32 (Arg.var p2.fst) fun ld0 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                args := (Arg.var ld0, Arg.imm 10, ()) } fun p3 =>
              Expr.jnz (Arg.var p3.fst)
                (Expr.call (as := [i64, i32, i32]) (bs := [Ty.bool]) "rw_is_const"
                  (Arg.var cfg.stPtr, Arg.var y, Arg.var w, ()) fun pc =>
                  Expr.jnz (Arg.var pc.fst)
                    (Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var y, ()) }
                      fun py1 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var py1.fst, Arg.imm 8, ()) } fun py2 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var cfg.ok1Ptr, Arg.var py2.fst, ()) } fun py3 =>
                          Expr.load i64 (Arg.var py3.fst) fun ldy =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.and i64,
                                args := (Arg.var ldy, Arg.var (mask64 w.toNat), ()) } fun py4 =>
                              Expr.let_
                                { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                  args := (Arg.var py4.fst,
                                    Arg.var (1#64 &&& mask64 w.toNat), ()) } fun py5 =>
                                Expr.jnz (Arg.var py5.fst)
                                  (Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var (BitVec.setWidth 64 x * 5#64),
                                        Arg.imm 2, ()) } fun px1 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var px1.fst, Arg.imm 4, ()) } fun px2 =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var cfg.outNdPtr, Arg.var px2.fst, ()) }
                                        fun px3 =>
                                        Expr.load i32 (Arg.var px3.fst) fun inner =>
                                          Expr.group (sig := [[]])
                                            (fun _Js =>
                                              Blocks.cons (ts := []) (fun _ => Expr.jump J ())
                                                Blocks.nil)
                                            fun Js7 => dnegInnerExpr cfg w inner Js7.fst)
                                  (Expr.jump J ()))
                    (Expr.jump J ()))
                (Expr.jump J ())) mem := by
  have hndCapLt := hBox.hCfg.ndCapLt; have hnnLe := hBox.hInv.nnLe
  have hndLen := hBox.hInv.outNdLen; have hok1Len := hBox.hInv.ok1Len
  have hxCap : x.toNat < cfg.ndCap := by omega
  have hyCap : y.toNat < cfg.ndCap := by omega
  have hy_ok1 : y.toNat < s.ok1.length := by rw [hok1Len]; omega
  obtain ⟨_, hdx0, hmx0, _, _, hdx2, hmx2, _, _, _, _⟩ := rw_idx_arith hndCapLt hxCap
  obtain ⟨_, _, _, _, _, _, _, _, _, hdy8, hmy8⟩ := rw_idx_arith hndCapLt hyCap
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hnot_x := ndW_idx0_eq hndCapLt hxCap hndLen 10#32 hc
      refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, y, w, ()) mem _ X ?_)
      refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hy, ?_⟩; intro iscy hiscy
      sym =>
        fsteps_nogrp
        · ftactic =>
          have ⟨_, hfully⟩ := hiscy (by assumption)
          have hone_y :
              (s.ok1[y.toNat]'hy_ok1 &&& mask64 w.toNat) = 1#64 &&& mask64 w.toNat := by assumption
          obtain ⟨hin_lt, _, _, _⟩ := outDag_inv_not hBox.hInv hx hgx0 hnot_x
          generalize hin_eq :
            s.outNd[((BitVec.setWidth 64 x * 5#64 + 2#64) * 4#64).toNat / 4]'(by
              rw [hdx2]; omega) = inner
          have hin_nat : inner.toNat = ndW s.outNd (5 * x.toNat + 2) := by
            rw [← hin_eq, ndW_of_getElem (by omega)]; simp only [hdx2]
          have hin_nn : inner.toNat < s.nn := by rw [hin_nat]; omega
          refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m7 => m7 = mem) ?_ ?_
          · intro _ _ m7 rfl; sym => fsteps_nogrp; ftactic => exact rfl
          intro J7 hJ7
          exact wp_add_dneg_inner hIsC hBox hw64 hm hx hy hgx0 hgy0 hcomm'
            hnot_x hy_ok1 hfully hone_y hin_nat hin_nn hJ7
        · ftactic => exact rfl
        · ftactic => exact rfl
    · ftactic => exact rfl

private theorem wp_mul_allOnes_branch {cfg : RwCfg} {s : RwState} {w a1 : BitVec 32}
    {cb : BitVec 64} {ea0 eb0 ea1 eb1 : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {m1 : Mem 64} {JP : Cont []}
    (hNot : Γ.Has "rw_opt_not" rwOptNotSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hAdd : Γ.Has "rw_opt_add" rwOptAddSpec)
    (hBox : OptBin2Ctx (· * ·) cfg s w ea0 eb0 R Q)
    (hw64 : w.toNat ≤ 64) (hm : (RwMem cfg s ⋆ R) m1)
    (ha1 : a1.toNat < s.nn)
    (hga1 : s.ndMap.get? a1.toNat = some (.bv w.toNat ea1))
    (hcomm1 : ∀ env, ea1.eval env * eb1.eval env = ea0.eval env * eb0.eval env)
    (hcvb1 : ∀ env, eb1.eval env = BitVec.ofNat w.toNat cb.toNat)
    (hJP : ∀ u m', m' = m1 → JP u m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
          args := (Arg.var cb, Arg.var (mask64 w.toNat), ()) } fun p1 =>
        Expr.jnz (Arg.var p1.fst)
          (Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
              args := (Arg.var w, Arg.imm 2, ()) } fun p2 =>
            Expr.jnz (Arg.var p2.fst)
              (Expr.call (as := [i64, i32, i32]) (bs := [i32]) "rw_opt_not"
                (Arg.var cfg.stPtr, Arg.var w, Arg.var a1, ()) fun pn =>
                Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
                  (Arg.var cfg.stPtr, Arg.var w, Arg.imm 1, ()) fun pc1 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                      args := (Arg.var pn.fst, Arg.imm 4294967295, ()) } fun pe1 =>
                    Expr.jnz (Arg.var pe1.fst) (Expr.ret (Arg.imm 4294967295, ()))
                      (Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                          args := (Arg.var pc1.fst, Arg.imm 4294967295, ()) } fun pe2 =>
                        Expr.jnz (Arg.var pe2.fst) (Expr.ret (Arg.imm 4294967295, ()))
                          (Expr.call (as := [i64, i32, i32, i32]) (bs := [i32]) "rw_opt_add"
                            (Arg.var cfg.stPtr, Arg.var w, Arg.var pn.fst, Arg.var pc1.fst, ())
                            fun r => Expr.ret (Arg.var r.fst, ()))))
              (Expr.jump JP ()))
          (Expr.jump JP ())) m1 := by
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hm_eq : cb = mask64 w.toNat := by assumption
      refine wp_call_of_spec _ _ (hNot (cfg.stPtr, w, a1, ()) m1 _ X ?_)
      refine ⟨cfg, s, ea1, R, rfl, hBox.hCfg, hBox.hInv, hm, ha1, hga1, ?_⟩
      intro na s1 m1a hInv1 hExt1 hm1a hres1
      refine wp_call_of_spec _ _ (hConst (cfg.stPtr, w, 1#64, ()) m1a _ X ?_)
      refine ⟨cfg, s1, R, rfl, hBox.hCfg, hInv1, hm1a, ?_⟩
      intro c1 s2 m2a hInv2 hExt2 hm2a hres2
      sym =>
        fsteps_nogrp
        · ftactic =>
          exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
        · ftactic =>
          exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
        · ftactic =>
          obtain ⟨hna_lt1, ena, hgna1, hevna⟩ := hres1 (by assumption)
          obtain ⟨_, hc1_lt2, ec1, hgc1, hevc1⟩ := hres2 (by assumption)
          have hna_lt2 : na.toNat < s2.nn := Nat.lt_of_lt_of_le hna_lt1 hExt2.nnLe
          have hgna2 : s2.ndMap.get? na.toNat = some (.bv w.toNat ena) := by
            rw [(hExt2.ndEq na.toNat hna_lt1).2]; exact hgna1
          refine wp_call_of_spec _ _ (hAdd (cfg.stPtr, w, na, c1, ()) m2a _ X ?_)
          refine ⟨cfg, s2, ena, ec1, R, rfl, hBox.hCfg, hInv2, hm2a,
            hna_lt2, hc1_lt2, hgna2, hgc1, ?_⟩
          intro res s3 m3a hInv3 hExt3 hm3a hres3
          sym => fsteps_nogrp; ftactic =>
          refine hBox.hQ res s3 m3a hInv3 ((hExt1.trans hExt2).trans hExt3) hm3a ?_
          intro hner; obtain ⟨hltr, er, hgr, hevr⟩ := hres3 hner
          exact ⟨hltr, er, hgr, fun env => by
            rw [hevr env, hevna env, hevc1 env, ← hcomm1 env, hcvb1 env,
              hm_eq, ofNat_mask64_eq_allOnes hw64]
            change ~~~(ea1.eval env) + 1#w.toNat = ea1.eval env * BitVec.allOnes w.toNat
            exact (rw_mul_allOnes _).symm⟩
    · ftactic => exact rfl
    · ftactic => exact rfl

private theorem wp_mul_pow2_branch {cfg : RwCfg} {s : RwState} {w a1 : BitVec 32}
    {cb : BitVec 64} {ea0 eb0 ea1 eb1 : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mP : Mem 64} {JP2 : Cont []}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hPow2 : Γ.Has "rw_is_pow2" rwIsPow2Spec)
    (hCtz : Γ.Has "rw_ctz64" rwCtz64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBin2Ctx (· * ·) cfg s w ea0 eb0 R Q)
    (hm : (RwMem cfg s ⋆ R) mP)
    (ha1 : a1.toNat < s.nn)
    (hga1 : s.ndMap.get? a1.toNat = some (.bv w.toNat ea1))
    (hcomm1 : ∀ env, ea1.eval env * eb1.eval env = ea0.eval env * eb0.eval env)
    (hcvb1 : ∀ env, eb1.eval env = BitVec.ofNat w.toNat cb.toNat)
    (hJP2 : ∀ u m', m' = mP → JP2 u m') :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [Ty.bool]) "rw_is_pow2" (Arg.var cb, ()) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call (as := [i64]) (bs := [i32]) "rw_ctz64" (Arg.var cb, ()) fun pk =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                args := (Arg.var pk.fst, Arg.imm 0, ()) } fun p1 =>
              Expr.jnz (Arg.var p1.fst)
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                    args := (Arg.var pk.fst, Arg.var w, ()) } fun p2 =>
                  Expr.jnz (Arg.var p2.fst)
                    (Expr.let_
                      { sig := [i32, i32], code := OpCode.sub i32,
                        args := (Arg.var w, Arg.var pk.fst, ()) } fun p3 =>
                      Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
                        (Arg.var cfg.stPtr, Arg.imm 2, Arg.var p3.fst, Arg.imm 0,
                          Arg.var a1, Arg.imm 0, ()) fun p4 =>
                        Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
                          (Arg.var cfg.stPtr, Arg.var pk.fst, Arg.imm 0, ()) fun p5 =>
                          Expr.let_
                            { sig := [i32, i32],
                              code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                              args := (Arg.var p4.fst, Arg.imm 4294967295, ()) } fun p6 =>
                            Expr.jnz (Arg.var p6.fst) (Expr.ret (Arg.imm 4294967295, ()))
                              (Expr.let_
                                { sig := [i32, i32],
                                  code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                  args := (Arg.var p5.fst, Arg.imm 4294967295, ()) } fun p7 =>
                                Expr.jnz (Arg.var p7.fst) (Expr.ret (Arg.imm 4294967295, ()))
                                  (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32])
                                    "rw_emit_raw"
                                    (Arg.var cfg.stPtr, Arg.imm 17, Arg.var w, Arg.var p4.fst,
                                      Arg.var p5.fst, Arg.imm 0, ()) fun p8 =>
                                    Expr.call (as := [i32]) (bs := [i64]) "rw_mask64"
                                      (Arg.var pk.fst, ()) fun pm =>
                                      Expr.call (as := [i64, i32, i32, i64, i64]) (bs := [i32])
                                        "rw_finish_bv"
                                        (Arg.var cfg.stPtr, Arg.var p8.fst, Arg.var w,
                                          Arg.var pm.fst, Arg.imm 0, ())
                                        fun r => Expr.ret (Arg.var r.fst, ()))))
                    (Expr.jump JP2 ()))
                (Expr.jump JP2 ()))
          (Expr.jump JP2 ())) mP := by
  refine wp_call_of_spec _ _ (hPow2 (cb, ()) mP _ X ?_)
  dsimp only [rwIsPow2Spec]
  sym =>
    fsteps_nogrp
    · ftactic =>
      obtain ⟨hctz_lt, hcb_pow⟩ := isPow2_64_eq_shl (by assumption : isPow2_64 cb = true)
      refine wp_call_of_spec _ _ (hCtz (cb, ()) mP _ X ?_)
      dsimp only [rwCtz64Spec]
      let k32 : BitVec 32 := BitVec.ofNat 32 (ctz64 cb)
      have hk32_nat : k32.toNat = ctz64 cb := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hk_pos : 0 < ctz64 cb := by
            rw [← hk32_nat]; exact (by assumption : (0 : BitVec 32).toNat < k32.toNat)
          have hk_lt : ctz64 cb < w.toNat := by
            rw [← hk32_nat]; exact (by assumption : k32.toNat < w.toNat)
          have hwk_nat : (w - k32).toNat = w.toNat - ctz64 cb := by
            rw [BitVec.toNat_sub, hk32_nat]; omega
          have ⟨hta1, _, _⟩ := outDag_bv_info hBox.hInv ha1 hga1
          have hwf_hi := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s.nc)
            (w := (w - k32).toNat) (a := 0) ha1 hta1
          have hdec_hi :
              decodeNode cfg.vars s.cwMap s.ndMap 2 (w - k32).toNat 0 a1.toNat 0 =
                some (.bv (w - k32).toNat (.extract 0 (w - k32).toNat ea1)) := by
            rw [decodeNode_2, hga1]
          refine wp_call_of_spec _ _
            (hRaw (cfg.stPtr, 2#32, w - k32, 0#32, a1, 0#32, ()) mP _ X ?_)
          refine ⟨cfg, s, .bv (w - k32).toNat (.extract 0 (w - k32).toNat ea1), R, rfl,
            hBox.hCfg, hBox.hInv, hm, hwf_hi, hdec_hi, ?_⟩
          intro hi s1 m1a hInv1 hExt1 hm1a hres_hi
          refine wp_call_of_spec _ _ (hConst (cfg.stPtr, k32, 0#64, ()) m1a _ X ?_)
          refine ⟨cfg, s1, R, rfl, hBox.hCfg, hInv1, hm1a, ?_⟩
          intro lo s2 m2a hInv2 hExt2 hm2a hres_lo
          sym =>
            fsteps_nogrp
            · ftactic =>
              exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
            · ftactic =>
              exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
            · ftactic =>
              obtain ⟨hhi_lt1, hghi1⟩ := hres_hi (by assumption)
              obtain ⟨_, hlo_lt2, elo, hglo, hevlo⟩ := hres_lo (by assumption)
              have hhi_lt2 : hi.toNat < s2.nn := Nat.lt_of_lt_of_le hhi_lt1 hExt2.nnLe
              have hghi2 : s2.ndMap.get? hi.toNat =
                  some (.bv (w - k32).toNat (.extract 0 (w - k32).toNat ea1)) := by
                rw [(hExt2.ndEq hi.toNat hhi_lt1).2]; exact hghi1
              have ⟨ht_hi, hw_hi, _⟩ := outDag_bv_info hInv2 hhi_lt2 hghi2
              have ⟨ht_lo, hw_lo, _⟩ := outDag_bv_info hInv2 hlo_lt2 hglo
              have hsum : w.toNat = (w - k32).toNat + k32.toNat := by
                rw [BitVec.toNat_sub, hk32_nat]; omega
              have hwf_app := nodeArgsOk_append (inBs := cfg.inBs) (nc := s2.nc)
                (w := w.toNat) hhi_lt2 hlo_lt2 ht_hi ht_lo (by rw [hw_hi, hw_lo]; omega)
              have hdec_app :
                  decodeNode cfg.vars s2.cwMap s2.ndMap 17 w.toNat hi.toNat lo.toNat 0 =
                    some (.bv w.toNat
                      (.append (.extract 0 (w - k32).toNat ea1) elo hsum)) := by
                rw [decodeNode_17, hghi2, hglo]; simp only [hsum, ↓reduceDIte]
              refine wp_call_of_spec _ _
                (hRaw (cfg.stPtr, 17#32, w, hi, lo, 0#32, ()) m2a _ X ?_)
              refine ⟨cfg, s2, .bv w.toNat
                (.append (.extract 0 (w - k32).toNat ea1) elo hsum), R,
                rfl, hBox.hCfg, hInv2, hm2a, hwf_app, hdec_app, ?_⟩
              intro idx s3 m3a hInv3 hExt3 hm3a hres_app
              refine wp_call_of_spec _ _ (hMask (k32, ()) m3a _ X ?_)
              dsimp only [rwMask64Spec]
              have happ_ev : ∀ env,
                  (BVExpr.append (.extract 0 (w - k32).toNat ea1) elo hsum).eval env =
                    ea0.eval env * eb0.eval env := fun env => by
                rw [← hcomm1 env, hcvb1 env, hcb_pow,
                  rw_mul_pow2_append hk_pos hk_lt (ea1.eval env)]
                apply BitVec.eq_of_getLsbD_eq; intro j hj
                rw [bv_eval_append_getLsbD, bv_cast_getLsbD (by omega),
                  BitVec.getLsbD_append, hevlo env, hk32_nat]
                by_cases hjk : j < ctz64 cb
                · simp [hjk]
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hjk),
                    ite_eq_right_of_eq_false _ _ (eq_false hjk)]
                  simp only [BVExpr.eval, BitVec.getLsbD_extractLsb',
                    hwk_nat, show j - ctz64 cb < w.toNat - ctz64 cb by omega,
                    decide_true, Bool.true_and]
              refine wp_call_of_spec _ _
                (hFin (cfg.stPtr, idx, w, mask64 k32.toNat, 0#64, ()) m3a _ X ?_)
              refine ⟨cfg, s3, R, rfl, hBox.hCfg, hInv3, hm3a, ?_, ?_⟩
              · intro hne_idx
                obtain ⟨hidx_lt, hgidx⟩ := hres_app hne_idx
                refine ⟨hidx_lt, .append (.extract 0 (w - k32).toNat ea1) elo hsum,
                  hgidx, fun env => ?_⟩
                apply kb_low_zeros; intro j hjk
                rw [bv_eval_append_getLsbD]; simp [hjk, hevlo env]
              · intro res s4 m4a hInv4 hExt4 hm4a hres_fin
                sym => fsteps_nogrp; ftactic =>
                refine hBox.hQ res s4 m4a hInv4
                  (((hExt1.trans hExt2).trans hExt3).trans hExt4) hm4a ?_
                intro hner
                obtain ⟨hnei, hltr, e0, er, hg0, hgr, hevr⟩ := hres_fin hner
                obtain ⟨_, hgi⟩ := hres_app hnei; rw [hgi] at hg0; cases hg0
                exact ⟨hltr, er, hgr, fun env => by rw [hevr env, happ_ev env]⟩
        · ftactic => exact rfl
        · ftactic => exact rfl
    · ftactic => exact rfl

private theorem udiv_pow2_append_ev {w k lw : Nat} (hsum : w = k + lw)
    (hk_pos : 0 < k) (hk_lt : k < w) (ehi : BVExpr k) (ea : BVExpr w)
    (hhi0 : ∀ env, ehi.eval env = 0#k) (env : BVExpr.Assignment) :
    (BVExpr.append ehi (.extract k lw ea) hsum).eval env =
      ea.eval env / BitVec.ofNat w (2 ^ k) := by
  rw [rw_udiv_pow2_append hk_pos hk_lt (ea.eval env)]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [bv_eval_append_getLsbD, bv_cast_getLsbD (by omega), BitVec.getLsbD_append, hhi0 env]
  have hlw : lw = w - k := by omega
  subst hlw; by_cases hjk : j < w - k <;> simp [hjk, BVExpr.eval]

private theorem umod_pow2_append_ev {w hw_ k : Nat} (hsum : w = hw_ + k)
    (hk_pos : 0 < k) (hk_lt : k < w) (ehi : BVExpr hw_) (ea : BVExpr w)
    (hhi0 : ∀ env, ehi.eval env = 0#hw_) (env : BVExpr.Assignment) :
    (BVExpr.append ehi (.extract 0 k ea) hsum).eval env =
      ea.eval env % BitVec.ofNat w (2 ^ k) := by
  rw [rw_umod_pow2_append hk_pos hk_lt (ea.eval env)]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [bv_eval_append_getLsbD, bv_cast_getLsbD (by omega), BitVec.getLsbD_append, hhi0 env]
  by_cases hjk : j < k <;> simp [hjk, BVExpr.eval]

private theorem wp_divmod_pow2_branch
    {evalOp : ∀ {n : Nat}, BitVec n → BitVec n → BitVec n}
    {cfg : RwCfg} {s : RwState} {op w a : BitVec 32} {cb : BitVec 64}
    {ea eb : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {m2 : Mem 64} {JP : Cont []}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hPow2 : Γ.Has "rw_is_pow2" rwIsPow2Spec)
    (hCtz : Γ.Has "rw_ctz64" rwCtz64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBin2Ctx evalOp cfg s w ea eb R Q) (hm : (RwMem cfg s ⋆ R) m2)
    (heval : ∀ {n : Nat} (x y : BitVec n),
      evalOp x y = if op.toNat = opUdiv then x / y else x % y)
    (ha : a.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w.toNat ea))
    (hcvb : ∀ env, eb.eval env = BitVec.ofNat w.toNat cb.toNat)
    (hJP : ∀ u m', m' = m2 → JP u m') :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [Ty.bool]) "rw_is_pow2" (Arg.var cb, ()) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call (as := [i64]) (bs := [i32]) "rw_ctz64" (Arg.var cb, ()) fun pk =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                args := (Arg.var pk.fst, Arg.imm 0, ()) } fun p1 =>
              Expr.jnz (Arg.var p1.fst)
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                    args := (Arg.var pk.fst, Arg.var w, ()) } fun p2 =>
                  Expr.jnz (Arg.var p2.fst)
                    (Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                        args := (Arg.var op, Arg.imm 8, ()) } fun p3 =>
                      Expr.jnz (Arg.var p3.fst)
                        (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
                          (Arg.var cfg.stPtr, Arg.var pk.fst, Arg.imm 0, ()) fun p4 =>
                          Expr.let_
                            { sig := [i32, i32], code := OpCode.sub i32,
                              args := (Arg.var w, Arg.var pk.fst, ()) } fun p5 =>
                            Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32])
                              "rw_emit_raw"
                              (Arg.var cfg.stPtr, Arg.imm 2, Arg.var p5.fst, Arg.var pk.fst,
                                Arg.var a, Arg.imm 0, ()) fun p6 =>
                              Expr.let_
                                { sig := [i32, i32],
                                  code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                  args := (Arg.var p4.fst, Arg.imm 4294967295, ()) } fun p7 =>
                                Expr.jnz (Arg.var p7.fst) (Expr.ret (Arg.imm 4294967295, ()))
                                  (Expr.let_
                                    { sig := [i32, i32],
                                      code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                      args := (Arg.var p6.fst, Arg.imm 4294967295, ()) } fun p8 =>
                                    Expr.jnz (Arg.var p8.fst) (Expr.ret (Arg.imm 4294967295, ()))
                                      (Expr.call (as := [i64, i32, i32, i32, i32, i32])
                                        (bs := [i32]) "rw_emit_raw"
                                        (Arg.var cfg.stPtr, Arg.imm 17, Arg.var w, Arg.var p4.fst,
                                          Arg.var p6.fst, Arg.imm 0, ()) fun p9 =>
                                        Expr.let_
                                          { sig := [i32, i32], code := OpCode.sub i32,
                                            args := (Arg.var w, Arg.var pk.fst, ()) } fun ps =>
                                          Expr.call (as := [i32]) (bs := [i64]) "rw_mask64"
                                            (Arg.var ps.fst, ()) fun pm =>
                                            Expr.let_
                                              { sig := [i64], code := OpCode.not i64,
                                                args := (Arg.var pm.fst, ()) } fun pn =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.and i64,
                                                  args := (Arg.var pn.fst,
                                                    Arg.var (mask64 w.toNat), ()) } fun pa =>
                                                Expr.call (as := [i64, i32, i32, i64, i64])
                                                  (bs := [i32]) "rw_finish_bv"
                                                  (Arg.var cfg.stPtr, Arg.var p9.fst, Arg.var w,
                                                    Arg.var pa.fst, Arg.imm 0, ())
                                                  fun r => Expr.ret (Arg.var r.fst, ()))))
                        (Expr.let_
                          { sig := [i32, i32], code := OpCode.sub i32,
                            args := (Arg.var w, Arg.var pk.fst, ()) } fun p4 =>
                          Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
                            (Arg.var cfg.stPtr, Arg.var p4.fst, Arg.imm 0, ()) fun p5 =>
                            Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32])
                              "rw_emit_raw"
                              (Arg.var cfg.stPtr, Arg.imm 2, Arg.var pk.fst, Arg.imm 0,
                                Arg.var a, Arg.imm 0, ()) fun p6 =>
                              Expr.let_
                                { sig := [i32, i32],
                                  code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                  args := (Arg.var p5.fst, Arg.imm 4294967295, ()) } fun p7 =>
                                Expr.jnz (Arg.var p7.fst) (Expr.ret (Arg.imm 4294967295, ()))
                                  (Expr.let_
                                    { sig := [i32, i32],
                                      code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                      args := (Arg.var p6.fst, Arg.imm 4294967295, ()) } fun p8 =>
                                    Expr.jnz (Arg.var p8.fst) (Expr.ret (Arg.imm 4294967295, ()))
                                      (Expr.call (as := [i64, i32, i32, i32, i32, i32])
                                        (bs := [i32]) "rw_emit_raw"
                                        (Arg.var cfg.stPtr, Arg.imm 17, Arg.var w, Arg.var p5.fst,
                                          Arg.var p6.fst, Arg.imm 0, ()) fun p9 =>
                                        Expr.call (as := [i32]) (bs := [i64]) "rw_mask64"
                                          (Arg.var pk.fst, ()) fun pm =>
                                          Expr.let_
                                            { sig := [i64], code := OpCode.not i64,
                                              args := (Arg.var pm.fst, ()) } fun pn =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.and i64,
                                                args := (Arg.var pn.fst,
                                                  Arg.var (mask64 w.toNat), ()) } fun pa =>
                                              Expr.call (as := [i64, i32, i32, i64, i64])
                                                (bs := [i32]) "rw_finish_bv"
                                                (Arg.var cfg.stPtr, Arg.var p9.fst, Arg.var w,
                                                  Arg.var pa.fst, Arg.imm 0, ())
                                                fun r => Expr.ret (Arg.var r.fst, ())))))
                    (Expr.jump JP ()))
                (Expr.jump JP ()))
          (Expr.jump JP ())) m2 := by
  let m := mask64 w.toNat
  refine wp_call_of_spec _ _ (hPow2 (cb, ()) m2 _ X ?_); dsimp only [rwIsPow2Spec]
  sym =>
    fsteps_nogrp
    · ftactic =>
      obtain ⟨hctz_lt, hcb_pow⟩ := isPow2_64_eq_shl (by assumption : isPow2_64 cb = true)
      refine wp_call_of_spec _ _ (hCtz (cb, ()) m2 _ X ?_); dsimp only [rwCtz64Spec]
      let k32 : BitVec 32 := BitVec.ofNat 32 (ctz64 cb)
      have hk32_nat : k32.toNat = ctz64 cb := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hk_pos : 0 < ctz64 cb := by
            rw [← hk32_nat]; exact (by assumption : (0 : BitVec 32).toNat < k32.toNat)
          have hk_lt : ctz64 cb < w.toNat := by
            rw [← hk32_nat]; exact (by assumption : k32.toNat < w.toNat)
          have hu : op.toNat = opUdiv := by rw [(by assumption : op = 8#32)]; rfl
          have hwk_nat : (w - k32).toNat = w.toNat - ctz64 cb := by
            rw [BitVec.toNat_sub, hk32_nat]; omega
          refine wp_call_of_spec _ _ (hConst (cfg.stPtr, k32, 0#64, ()) m2 _ X ?_)
          refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
          intro hi s1 m1a hInv1 hExt1 hm1a hres_hi
          have ha1 : a.toNat < s1.nn := Nat.lt_of_lt_of_le ha hExt1.nnLe
          have hga1 : s1.ndMap.get? a.toNat = some (.bv w.toNat ea) := by
            rw [(hExt1.ndEq a.toNat ha).2]; exact hga
          have ⟨hta1, _, _⟩ := outDag_bv_info hInv1 ha1 hga1
          have hwf_lo := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s1.nc)
            (w := (w - k32).toNat) (a := k32.toNat) ha1 hta1
          have hdec_lo :
              decodeNode cfg.vars s1.cwMap s1.ndMap 2 (w - k32).toNat k32.toNat a.toNat 0 =
                some (.bv (w - k32).toNat (.extract k32.toNat (w - k32).toNat ea)) := by
            rw [decodeNode_2, hga1]
          refine wp_call_of_spec _ _
            (hRaw (cfg.stPtr, 2#32, w - k32, k32, a, 0#32, ()) m1a _ X ?_)
          refine ⟨cfg, s1, .bv (w - k32).toNat (.extract k32.toNat (w - k32).toNat ea), R,
            rfl, hBox.hCfg, hInv1, hm1a, hwf_lo, hdec_lo, ?_⟩
          intro lo s2 m2a hInv2 hExt2 hm2a hres_lo
          sym =>
            fsteps_nogrp
            · ftactic =>
              exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
            · ftactic =>
              exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
            · ftactic =>
              obtain ⟨_, hhi_lt1, ehi, hghi1, hevhi⟩ := hres_hi (by assumption)
              obtain ⟨hlo_lt2, hglo⟩ := hres_lo (by assumption)
              have hhi_lt2 : hi.toNat < s2.nn := Nat.lt_of_lt_of_le hhi_lt1 hExt2.nnLe
              have hghi2 : s2.ndMap.get? hi.toNat = some (.bv k32.toNat ehi) := by
                rw [(hExt2.ndEq hi.toNat hhi_lt1).2]; exact hghi1
              have ⟨ht_hi, hw_hi, _⟩ := outDag_bv_info hInv2 hhi_lt2 hghi2
              have ⟨ht_lo, hw_lo, _⟩ := outDag_bv_info hInv2 hlo_lt2 hglo
              have hsum : w.toNat = k32.toNat + (w - k32).toNat := by omega
              have hwf_app := nodeArgsOk_append (inBs := cfg.inBs) (nc := s2.nc)
                (w := w.toNat) hhi_lt2 hlo_lt2 ht_hi ht_lo (by rw [hw_hi, hw_lo]; omega)
              have hdec_app :
                  decodeNode cfg.vars s2.cwMap s2.ndMap 17 w.toNat hi.toNat lo.toNat 0 =
                    some (.bv w.toNat
                      (.append ehi (.extract k32.toNat (w - k32).toNat ea) hsum)) := by
                rw [decodeNode_17, hghi2, hglo]; simp only [hsum, ↓reduceDIte]
              refine wp_call_of_spec _ _
                (hRaw (cfg.stPtr, 17#32, w, hi, lo, 0#32, ()) m2a _ X ?_)
              refine ⟨cfg, s2, .bv w.toNat
                (.append ehi (.extract k32.toNat (w - k32).toNat ea) hsum), R,
                rfl, hBox.hCfg, hInv2, hm2a, hwf_app, hdec_app, ?_⟩
              intro idx s3 m3a hInv3 hExt3 hm3a hres_app
              refine wp_call_of_spec _ _ (hMask (w - k32, ()) m3a _ X ?_)
              dsimp only [rwMask64Spec]
              have happ_ev : ∀ env,
                  (BVExpr.append ehi (.extract k32.toNat (w - k32).toNat ea) hsum).eval
                    env = evalOp (ea.eval env) (eb.eval env) := fun env => by
                rw [heval]; simp only [hu, ↓reduceIte, hcvb env, hcb_pow, ← hk32_nat]
                exact udiv_pow2_append_ev hsum (by omega) (by omega) ehi ea hevhi env
              refine wp_call_of_spec _ _ (hFin (cfg.stPtr, idx, w,
                ~~~(mask64 (w - k32).toNat) &&& m, 0#64, ()) m3a _ X ?_)
              refine ⟨cfg, s3, R, rfl, hBox.hCfg, hInv3, hm3a, ?_, ?_⟩
              · intro hne_idx; obtain ⟨hidx_lt, hgidx⟩ := hres_app hne_idx
                refine ⟨hidx_lt, .append ehi (.extract k32.toNat (w - k32).toNat ea) hsum,
                  hgidx, fun env => kb_high_zeros fun j hjge _hjlt => ?_⟩
                rw [bv_eval_append_getLsbD,
                  ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hevhi env]; simp
              · intro res s4 m4a hInv4 hExt4 hm4a hres_fin
                sym => fsteps_nogrp; ftactic =>
                refine hBox.hQ res s4 m4a hInv4
                  (((hExt1.trans hExt2).trans hExt3).trans hExt4) hm4a fun hner => ?_
                obtain ⟨hnei, hltr, e0, er, hg0, hgr, hevr⟩ := hres_fin hner
                obtain ⟨_, hgi⟩ := hres_app hnei; rw [hgi] at hg0; cases hg0
                exact ⟨hltr, er, hgr, fun env => by rw [hevr env, happ_ev env]⟩
        · ftactic =>
          have hk_pos : 0 < ctz64 cb := by
            rw [← hk32_nat]; exact (by assumption : (0 : BitVec 32).toNat < k32.toNat)
          have hk_lt : ctz64 cb < w.toNat := by
            rw [← hk32_nat]; exact (by assumption : k32.toNat < w.toNat)
          have hnu : op.toNat ≠ opUdiv := fun h =>
            (by assumption : op ≠ 8#32) (BitVec.eq_of_toNat_eq h)
          refine wp_call_of_spec _ _ (hConst (cfg.stPtr, w - k32, 0#64, ()) m2 _ X ?_)
          refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
          intro hi s1 m1a hInv1 hExt1 hm1a hres_hi
          have ha1 : a.toNat < s1.nn := Nat.lt_of_lt_of_le ha hExt1.nnLe
          have hga1 : s1.ndMap.get? a.toNat = some (.bv w.toNat ea) := by
            rw [(hExt1.ndEq a.toNat ha).2]; exact hga
          have ⟨hta1, _, _⟩ := outDag_bv_info hInv1 ha1 hga1
          have hwf_lo := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s1.nc)
            (w := k32.toNat) (a := 0) ha1 hta1
          have hdec_lo :
              decodeNode cfg.vars s1.cwMap s1.ndMap 2 k32.toNat 0 a.toNat 0 =
                some (.bv k32.toNat (.extract 0 k32.toNat ea)) := by
            rw [decodeNode_2, hga1]
          refine wp_call_of_spec _ _
            (hRaw (cfg.stPtr, 2#32, k32, 0#32, a, 0#32, ()) m1a _ X ?_)
          refine ⟨cfg, s1, .bv k32.toNat (.extract 0 k32.toNat ea), R,
            rfl, hBox.hCfg, hInv1, hm1a, hwf_lo, hdec_lo, ?_⟩
          intro lo s2 m2a hInv2 hExt2 hm2a hres_lo
          sym =>
            fsteps_nogrp
            · ftactic =>
              exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
            · ftactic =>
              exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
            · ftactic =>
              obtain ⟨_, hhi_lt1, ehi, hghi1, hevhi⟩ := hres_hi (by assumption)
              obtain ⟨hlo_lt2, hglo⟩ := hres_lo (by assumption)
              have hhi_lt2 : hi.toNat < s2.nn := Nat.lt_of_lt_of_le hhi_lt1 hExt2.nnLe
              have hghi2 : s2.ndMap.get? hi.toNat = some (.bv (w - k32).toNat ehi) := by
                rw [(hExt2.ndEq hi.toNat hhi_lt1).2]; exact hghi1
              have ⟨ht_hi, hw_hi, _⟩ := outDag_bv_info hInv2 hhi_lt2 hghi2
              have ⟨ht_lo, hw_lo, _⟩ := outDag_bv_info hInv2 hlo_lt2 hglo
              have hsum : w.toNat = (w - k32).toNat + k32.toNat := by
                rw [BitVec.toNat_sub, hk32_nat]; omega
              have hwf_app := nodeArgsOk_append (inBs := cfg.inBs) (nc := s2.nc)
                (w := w.toNat) hhi_lt2 hlo_lt2 ht_hi ht_lo (by rw [hw_hi, hw_lo]; omega)
              have hdec_app :
                  decodeNode cfg.vars s2.cwMap s2.ndMap 17 w.toNat hi.toNat lo.toNat 0 =
                    some (.bv w.toNat
                      (.append ehi (.extract 0 k32.toNat ea) hsum)) := by
                rw [decodeNode_17, hghi2, hglo]; simp only [hsum, ↓reduceDIte]
              refine wp_call_of_spec _ _
                (hRaw (cfg.stPtr, 17#32, w, hi, lo, 0#32, ()) m2a _ X ?_)
              refine ⟨cfg, s2, .bv w.toNat
                (.append ehi (.extract 0 k32.toNat ea) hsum), R,
                rfl, hBox.hCfg, hInv2, hm2a, hwf_app, hdec_app, ?_⟩
              intro idx s3 m3a hInv3 hExt3 hm3a hres_app
              refine wp_call_of_spec _ _ (hMask (k32, ()) m3a _ X ?_)
              dsimp only [rwMask64Spec]
              have happ_ev : ∀ env,
                  (BVExpr.append ehi (.extract 0 k32.toNat ea) hsum).eval env =
                    evalOp (ea.eval env) (eb.eval env) := fun env => by
                rw [heval]; simp only [hnu, ↓reduceIte, hcvb env, hcb_pow, ← hk32_nat]
                exact umod_pow2_append_ev hsum (by omega) (by omega) ehi ea hevhi env
              refine wp_call_of_spec _ _ (hFin (cfg.stPtr, idx, w,
                ~~~(mask64 k32.toNat) &&& m, 0#64, ()) m3a _ X ?_)
              refine ⟨cfg, s3, R, rfl, hBox.hCfg, hInv3, hm3a, ?_, ?_⟩
              · intro hne_idx; obtain ⟨hidx_lt, hgidx⟩ := hres_app hne_idx
                refine ⟨hidx_lt, .append ehi (.extract 0 k32.toNat ea) hsum,
                  hgidx, fun env => kb_high_zeros fun j hjge _hjlt => ?_⟩
                rw [bv_eval_append_getLsbD,
                  ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hevhi env]; simp
              · intro res s4 m4a hInv4 hExt4 hm4a hres_fin
                sym => fsteps_nogrp; ftactic =>
                refine hBox.hQ res s4 m4a hInv4
                  (((hExt1.trans hExt2).trans hExt3).trans hExt4) hm4a fun hner => ?_
                obtain ⟨hnei, hltr, e0, er, hg0, hgr, hevr⟩ := hres_fin hner
                obtain ⟨_, hgi⟩ := hres_app hnei; rw [hgi] at hg0; cases hg0
                exact ⟨hltr, er, hgr, fun env => by rw [hevr env, happ_ev env]⟩
        · ftactic => exact rfl
        · ftactic => exact rfl
    · ftactic => exact rfl

private theorem bv_ofNat_udiv_mask64 {w : Nat} (hw : w ≤ 64) (a b : BitVec 64) :
    BitVec.ofNat w (a &&& mask64 w).toNat / BitVec.ofNat w (b &&& mask64 w).toNat =
      BitVec.ofNat w (if (b &&& mask64 w) = 0#64 then 0#64 else
        (a &&& mask64 w) / (b &&& mask64 w)).toNat := by
  have ha_lt : (a &&& mask64 w).toNat < 2 ^ w := by
    rw [toNat_and_mask64 hw]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb_lt : (b &&& mask64 w).toNat < 2 ^ w := by
    rw [toNat_and_mask64 hw]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  split
  · rename_i h; rw [h]; change _ / 0#w = 0#w; exact rw_udiv_zero _
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt,
      Nat.mod_eq_of_lt hb_lt]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha_lt)).symm

private theorem bv_ofNat_umod_mask64 {w : Nat} (hw : w ≤ 64) (a b : BitVec 64) :
    BitVec.ofNat w (a &&& mask64 w).toNat % BitVec.ofNat w (b &&& mask64 w).toNat =
      BitVec.ofNat w (if (b &&& mask64 w) = 0#64 then a &&& mask64 w else
        (a &&& mask64 w) % (b &&& mask64 w)).toNat := by
  have ha_lt : (a &&& mask64 w).toNat < 2 ^ w := by
    rw [toNat_and_mask64 hw]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb_lt : (b &&& mask64 w).toNat < 2 ^ w := by
    rw [toNat_and_mask64 hw]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  split
  · rename_i h; rw [h]; change _ % 0#w = _; exact rw_umod_zero _
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt,
      Nat.mod_eq_of_lt hb_lt]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha_lt)).symm

/-! ## 2. WP Proof for `rw_opt_add` -/

public theorem rw_opt_add_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hKb0 : Γ.Has "rw_kb_add_k0" rwKbAddK0Spec)
    (hKb1 : Γ.Has "rw_kb_add_k1" rwKbAddK1Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hIsNeg : Γ.Has "rw_is_neg_of" rwIsNegOfSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec) :
    ∀ xs m Q X, rwOptAddSpec xs m Q X → Func.wp Γ rw_opt_add_body xs m Q X := by
  rintro ⟨stPtr, w, a0, b0, ⟨⟩⟩ mem Q X
    ⟨cfg, s, ea0, eb0, R, rfl, hCfg, hInv, hm, ha0, hb0, hga0, hgb0, hQ⟩
  unfold Func.wp rw_opt_add_body
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen; have hok0Len := hInv.ok0Len; have hok1Len := hInv.ok1Len
  have hBox : OptBin2Ctx (· + ·) cfg s w ea0 eb0 R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ; sym => fsteps_nogrp; ftactic =>
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p mJ => mJ = mem ∧ p.1.toNat < s.nn ∧ p.2.toNat < s.nn ∧
      ∃ ea eb : BVExpr w.toNat,
        s.ndMap.get? p.1.toNat = some (.bv w.toNat ea) ∧
        s.ndMap.get? p.2.toNat = some (.bv w.toNat eb) ∧
        ∀ env, ea.eval env + eb.eval env = ea0.eval env + eb0.eval env) ?_ ?_; rotate_left
  · intro J hJ; sym =>
      fsteps_nogrp
      · ftactic =>
        exact hJ (b0, a0) mem ⟨rfl, hb0, ha0, eb0, ea0, hgb0, hga0, fun _ => BitVec.add_comm _ _⟩
      · ftactic => exact hJ (a0, b0) mem ⟨rfl, ha0, hb0, ea0, eb0, hga0, hgb0, fun _ => rfl⟩
  intro _J ⟨a, b⟩ mJ ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm⟩; dsimp only at ha hb hga hgb ⊢
  have hSem : s.ndMap.get? a.toNat = some (.bv w.toNat ea) ∧
      s.ndMap.get? b.toNat = some (.bv w.toNat eb) ∧
      ∀ env, ea.eval env + eb.eval env = ea0.eval env + eb0.eval env := ⟨hga, hgb, hcomm⟩
  clear hga hgb hcomm ha0 hb0 hga0 hgb0
  obtain ⟨_, hda0, hma0, _, _, hda2, hma2, _, _, hda8, hma8⟩ :=
    rw_idx_arith hndCapLt (by omega : a.toNat < cfg.ndCap)
  obtain ⟨_, hdb0, hmb0, _, _, hdb2, hmb2, _, _, hdb8, hmb8⟩ :=
    rw_idx_arith hndCapLt (by omega : b.toNat < cfg.ndCap)
  unfold RwMem rwStWords at hm; sym => fsteps_nogrp; ftactic =>
  refine wp_join_state (ts := [i64, i64])
    (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (fun p mJ4 => mJ4 = mJ ∧
      ∀ env, KnownBitsSound w.toNat p.1 p.2 (ea0.eval env + eb0.eval env)) ?_ ?_
  · intro _J4 ⟨k0, k1⟩ mJ4 ⟨rfl, hkb⟩
    obtain ⟨hga, hgb, hcomm⟩ := hSem
    exact emit_bin2_fin_wp hRaw hFin hBox hm 6#32 .add k0 k1
      (by decide) (by decide) ha hb hga hgb
      (by rw [show (6#32).toNat = 6 from rfl, decodeNode_6]; simp [mkBvBin, hga, hgb])
      hcomm hkb
  intro J4 hJ4
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hw64 : w.toNat ≤ 64 := by bv_omega
      have ha_ok0 : a.toNat < s.ok0.length := by rw [hok0Len]; omega
      have hb_ok0 : b.toNat < s.ok0.length := by rw [hok0Len]; omega
      have ha_ok1 : a.toNat < s.ok1.length := by rw [hok1Len]; omega
      have hb_ok1 : b.toNat < s.ok1.length := by rw [hok1Len]; omega
      refine wp_call_of_spec _ _ (hMask (w, ()) mJ _ X ?_); dsimp only [rwMask64Spec]
      sym => fsteps_nogrp; ftactic =>
      refine wp_call_of_spec _ _ (hKb0 (w, s.ok0[a.toNat]'ha_ok0, s.ok1[a.toNat]'ha_ok1,
        s.ok0[b.toNat]'hb_ok0, s.ok1[b.toNat]'hb_ok1, ()) mJ _ X ?_); dsimp only [rwKbAddK0Spec]
      sym => fsteps_nogrp; ftactic =>
      refine wp_call_of_spec _ _ (hKb1 (w, s.ok0[a.toNat]'ha_ok0, s.ok1[a.toNat]'ha_ok1,
        s.ok0[b.toNat]'hb_ok0, s.ok1[b.toNat]'hb_ok1, ()) mJ _ X ?_); dsimp only [rwKbAddK1Spec]
      obtain ⟨hga, hgb, hcomm⟩ := hSem
      have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
      have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.hInv hb hgb; let m := mask64 w.toNat
      let k0 := kbAddK0 w.toNat (s.ok0[a.toNat]'ha_ok0)
        (s.ok1[a.toNat]'ha_ok1) (s.ok0[b.toNat]'hb_ok0) (s.ok1[b.toNat]'hb_ok1)
      let k1 := kbAddK1 w.toNat (s.ok0[a.toNat]'ha_ok0)
        (s.ok1[a.toNat]'ha_ok1) (s.ok0[b.toNat]'hb_ok0) (s.ok1[b.toNat]'hb_ok1)
      have hkb_ab : ∀ env, KnownBitsSound w.toNat k0 k1
          (ea0.eval env + eb0.eval env) := fun env => by
        rw [← hcomm env]
        simp only [k0, k1, ok_getElem_eq_getD ha_ok0, ok_getElem_eq_getD ha_ok1,
          ok_getElem_eq_getD hb_ok0, ok_getElem_eq_getD hb_ok1]
        exact kb_add (hkba env) (hkbb env)
      clear hkba hkbb; sym =>
        fsteps_nogrp
        · ftactic =>
          exact ret_c64_wp hConst hBox hm k1 (fun env => kb_is_const hw64 (hkb_ab env) hc)
        · ftactic =>
          refine wp_join_state (ts := []) (fun _ : Unit => ())
            (fun _ m1 => m1 = mJ) ?_ ?_; rotate_left
          · intro J1 hJ1
            refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, a, w, ()) mJ _ X ?_)
            refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ha, ?_⟩; intro isca hisca
            sym =>
              fsteps_nogrp
              · ftactic =>
                have ⟨_, hfulla⟩ := hisca (by assumption)
                have hz : (s.ok1[a.toNat]'ha_ok1 &&& m) = 0#64 := by assumption
                have hcva := outDag_const_val hBox.hInv ha hw64 hga hfulla
                have hz' : (s.ok1.getD a.toNat 0#64 &&& m) = 0#64 := by
                  simpa [ok_getElem_eq_getD ha_ok1] using hz
                exact hBox.hQ b s mJ hBox.hInv (OutDagExt.refl s) hm
                  (fun _ => ⟨hb, eb, hgb, fun env => by
                    rw [← hcomm env, hcva env, hz']
                    change eb.eval env = 0#w.toNat + eb.eval env; rw [BitVec.zero_add]⟩)
              · ftactic => exact hJ1 () mJ rfl
              · ftactic => exact hJ1 () mJ rfl
          intro _J1 _ m1 rfl
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state (ts := []) (fun _ : Unit => ())
            (fun _ m2 => m2 = m1) ?_ ?_; rotate_left
          · intro J2 hJ2
            refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, b, w, ()) m1 _ X ?_)
            refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hb, ?_⟩; intro iscb hiscb
            sym =>
              fsteps_nogrp
              · ftactic =>
                have ⟨_, hfullb⟩ := hiscb (by assumption)
                have hz : (s.ok1[b.toNat]'hb_ok1 &&& m) = 0#64 := by assumption
                have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfullb
                have hz' : (s.ok1.getD b.toNat 0#64 &&& m) = 0#64 := by
                  simpa [ok_getElem_eq_getD hb_ok1] using hz
                exact hBox.hQ a s m1 hBox.hInv (OutDagExt.refl s) hm
                  (fun _ => ⟨ha, ea, hga, fun env => by
                    rw [← hcomm env, hcvb env, hz']
                    change ea.eval env = ea.eval env + 0#w.toNat; rw [rw_add_zero]⟩)
              · ftactic => exact hJ2 () m1 rfl
              · ftactic => exact hJ2 () m1 rfl
          intro _J2 _ m2 rfl; sym => fsteps_nogrp; ftactic =>
          refine wp_join_state (ts := []) (fun _ : Unit => ())
            (fun _ mZ => mZ = m2 ∧
              ∀ env, ea0.eval env + eb0.eval env = BitVec.allOnes w.toNat) ?_ ?_
          · intro _JZ _ mZ ⟨rfl, hall⟩; sym => fsteps_nogrp; ftactic =>
            exact ret_c64_wp hConst hBox hm m (fun env => by
              rw [hall env, ofNat_mask64_eq_allOnes hw64])
          intro JZ hJZ
          have haCap : a.toNat < cfg.ndCap := by omega
          have hbCap : b.toNat < cfg.ndCap := by omega
          refine wp_join_state (ts := []) (fun _ : Unit => ())
            (fun _ mN => mN = m2) ?_ ?_; rotate_left
          · intro JN hJN; sym =>
              fsteps_nogrp
              · ftactic =>
                exact hJZ () m2 ⟨rfl, fun env => by
                  rw [← hcomm env]
                  exact opt_add_not_pair hBox.hInv ha hga hgb
                    (ndW_idx0_eq hndCapLt haCap hndLen 10#32 (by assumption))
                    (ndW_idx2_eq hndCapLt haCap hndLen b hc) env⟩
              · ftactic => exact hJN () m2 rfl
              · ftactic => exact hJN () m2 rfl
          intro _JN _ mN rfl; sym => fsteps_nogrp; ftactic =>
          refine wp_join_state (ts := []) (fun _ : Unit => ())
            (fun _ m3 => m3 = mN) ?_ ?_; rotate_left
          · intro J3 hJ3; sym =>
              fsteps_nogrp
              · ftactic =>
                exact hJZ () mN ⟨rfl, fun env => by
                  rw [← hcomm env, BitVec.add_comm]
                  exact opt_add_not_pair hBox.hInv hb hgb hga
                    (ndW_idx0_eq hndCapLt hbCap hndLen 10#32 (by assumption))
                    (ndW_idx2_eq hndCapLt hbCap hndLen a hc) env⟩
              · ftactic => exact hJ3 () mN rfl
              · ftactic => exact hJ3 () mN rfl
          intro _J3 _ m3 rfl; sym => fsteps_nogrp; ftactic =>
          refine wp_join_state (ts := []) (fun _ : Unit => ())
            (fun _ mZ0 => mZ0 = m3 ∧
              ∀ env, ea0.eval env + eb0.eval env = 0#w.toNat) ?_ ?_
          · intro _JZ0 _ mZ0 ⟨rfl, hzero⟩; sym => fsteps_nogrp; ftactic =>
            exact ret_c64_wp hConst hBox hm 0#64 (fun env => by rw [hzero env]; rfl)
          intro JZ0 hJZ0
          refine wp_call_of_spec _ _ (hIsNeg (cfg.stPtr, a, b, w, ()) m3 _ X ?_)
          refine ⟨cfg, s, ea, eb, R, rfl, hBox.hCfg, hBox.hInv, hm, ha, hb, hga, hgb, ?_⟩
          intro r1 hr1; sym =>
            fsteps_nogrp
            · ftactic =>
              have ⟨_, hneg⟩ := hr1 (by assumption)
              exact hJZ0 () m3 ⟨rfl, fun env => by
                rw [← hcomm env, hneg env, BitVec.add_comm,
                  ← BitVec.sub_eq_add_neg, BitVec.sub_self]⟩
            · ftactic =>
              refine wp_call_of_spec _ _ (hIsNeg (cfg.stPtr, b, a, w, ()) m3 _ X ?_)
              refine ⟨cfg, s, eb, ea, R, rfl, hBox.hCfg, hBox.hInv, hm, hb, ha, hgb, hga, ?_⟩
              intro r2 hr2; sym =>
                fsteps_nogrp
                · ftactic =>
                  have ⟨_, hneg⟩ := hr2 (by assumption)
                  exact hJZ0 () m3 ⟨rfl, fun env => by
                    rw [← hcomm env, hneg env, ← BitVec.sub_eq_add_neg, BitVec.sub_self]⟩
                · ftactic =>
                  refine wp_join_state (ts := []) (fun _ : Unit => ())
                    (fun _ m5 => m5 = m3) ?_ ?_; rotate_left
                  · intro J5 hJ5
                    exact wp_add_dneg_outer hIsC hBox hw64 hm ha hb hga hgb hcomm hJ5
                  intro _J5 _ m5 rfl
                  sym => fsteps_nogrp; ftactic =>
                  refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m6 => m6 = m5) ?_ ?_
                  · intro _J6 _ m6 rfl
                    sym => fsteps_nogrp; ftactic => exact hJ4 (k0, k1) m6 ⟨rfl, hkb_ab⟩
                  intro J6 hJ6
                  exact wp_add_dneg_outer hIsC hBox hw64 hm hb ha hgb hga
                    (fun env => by rw [BitVec.add_comm, hcomm env]) hJ6
    · ftactic => exact hJ4 (0#64, 0#64) mJ ⟨rfl, fun _ => kb_top _ _⟩

/-! ## 3. WP Proof for `rw_opt_mul` -/

public theorem rw_opt_mul_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hPow2 : Γ.Has "rw_is_pow2" rwIsPow2Spec)
    (hCtz : Γ.Has "rw_ctz64" rwCtz64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hNot : Γ.Has "rw_opt_not" rwOptNotSpec)
    (hAdd : Γ.Has "rw_opt_add" rwOptAddSpec) :
    ∀ xs m Q X, rwOptMulSpec xs m Q X → Func.wp Γ rw_opt_mul_body xs m Q X := by
  rintro ⟨stPtr, w, a0, b0, ⟨⟩⟩ mem Q X
    ⟨cfg, s, ea0, eb0, R, rfl, hCfg, hInv, hm, ha0, hb0, hga0, hgb0, hQ⟩
  unfold Func.wp rw_opt_mul_body
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen; have hok0Len := hInv.ok0Len; have hok1Len := hInv.ok1Len
  have hBox : OptBin2Ctx (· * ·) cfg s w ea0 eb0 R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p mJ => mJ = mem ∧ p.1.toNat < s.nn ∧ p.2.toNat < s.nn ∧
      ∃ ea eb : BVExpr w.toNat,
        s.ndMap.get? p.1.toNat = some (.bv w.toNat ea) ∧
        s.ndMap.get? p.2.toNat = some (.bv w.toNat eb) ∧
        ∀ env, ea.eval env * eb.eval env = ea0.eval env * eb0.eval env) ?_ ?_; rotate_left
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hJ (b0, a0) mem ⟨rfl, hb0, ha0, eb0, ea0, hgb0, hga0, fun _ => BitVec.mul_comm _ _⟩
      · ftactic => exact hJ (a0, b0) mem ⟨rfl, ha0, hb0, ea0, eb0, hga0, hgb0, fun _ => rfl⟩
  intro _J ⟨a, b⟩ mJ ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm⟩
  dsimp only at ha hb hga hgb ⊢
  have hSem : s.ndMap.get? a.toNat = some (.bv w.toNat ea) ∧
      s.ndMap.get? b.toNat = some (.bv w.toNat eb) ∧
      ∀ env, ea.eval env * eb.eval env = ea0.eval env * eb0.eval env := ⟨hga, hgb, hcomm⟩
  clear hga hgb hcomm ha0 hb0 hga0 hgb0
  unfold RwMem rwStWords at hm
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state (ts := [i32, i32, i64])
    (fun p : BitVec 32 × BitVec 32 × BitVec 64 => (p.1, p.2.1, p.2.2, ()))
    (fun p mF => mF = mJ ∧ p.1.toNat < s.nn ∧ p.2.1.toNat < s.nn ∧
      ∃ ea' eb' : BVExpr w.toNat,
        s.ndMap.get? p.1.toNat = some (.bv w.toNat ea') ∧
        s.ndMap.get? p.2.1.toNat = some (.bv w.toNat eb') ∧
        (∀ env, ea'.eval env * eb'.eval env = ea0.eval env * eb0.eval env) ∧
        (∀ env, KnownBitsSound w.toNat p.2.2 0#64 (ea0.eval env * eb0.eval env))) ?_ ?_
  · intro _JF ⟨af, bf, k0⟩ mF ⟨rfl, haf, hbf, eaf, ebf, hgaf, hgbf, hcf, hkbf⟩
    dsimp only at haf hbf hgaf hgbf hcf hkbf ⊢
    exact emit_bin2_fin_wp hRaw hFin hBox hm 7#32 .mul k0 0#64
      (by decide) (by decide) haf hbf hgaf hgbf
      (by rw [show (7#32).toNat = 7 from rfl, decodeNode_7]; simp [mkBvBin, hgaf, hgbf])
      hcf hkbf
  intro JF hJF
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hw64 : w.toNat ≤ 64 := by bv_omega
      refine wp_call_of_spec _ _ (hMask (w, ()) mJ _ X ?_)
      dsimp only [rwMask64Spec]
      let m := mask64 w.toNat
      refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, a, w, ()) mJ _ X ?_)
      refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ha, ?_⟩
      intro ac hac
      refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, b, w, ()) mJ _ X ?_)
      refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hb, ?_⟩
      intro bc hbc
      obtain ⟨_, _, _, _, _, _, _, _, _, hda8, hma8⟩ :=
        rw_idx_arith hndCapLt (by omega : a.toNat < cfg.ndCap)
      obtain ⟨_, _, _, _, _, _, _, _, _, hdb8, hmb8⟩ :=
        rw_idx_arith hndCapLt (by omega : b.toNat < cfg.ndCap)
      have ha_ok1 : a.toNat < s.ok1.length := by rw [hok1Len]; omega
      have hb_ok1 : b.toNat < s.ok1.length := by rw [hok1Len]; omega
      refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m0 => m0 = mJ) ?_ ?_; rotate_left
      · intro J0 hJ0
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hta : ac = true := by assumption
            have htb : bc = true := by assumption
            have ⟨_, hfa⟩ := hac hta; have ⟨_, hfb⟩ := hbc htb
            obtain ⟨hga, hgb, hcomm⟩ := hSem
            have hcva := outDag_const_val hBox.hInv ha hw64 hga hfa
            have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfb
            exact ret_c64_wp hConst hBox hm
              (((s.ok1[a.toNat]'ha_ok1 &&& m) * (s.ok1[b.toNat]'hb_ok1 &&& m)) &&& m)
              (fun env => by
                rw [← hcomm env, hcva env, hcvb env, ofNat_and_mask64 hw64]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, toNat_and_mask64 hw64,
                  m, ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD hb_ok1]
                rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw64), Nat.mul_mod]
                simp)
          · ftactic => exact hJ0 () mJ rfl
          · ftactic => exact hJ0 () mJ rfl
      intro _J0 _ m0 rfl
      sym => fsteps_nogrp; ftactic =>
      refine wp_join_state (ts := [i32, i32, Ty.bool])
        (fun p : BitVec 32 × BitVec 32 × Bool => (p.1, p.2.1, p.2.2, ()))
        (fun p m1 => m1 = m0 ∧ p.1.toNat < s.nn ∧ p.2.1.toNat < s.nn ∧
          ∃ ea1 eb1 : BVExpr w.toNat,
            s.ndMap.get? p.1.toNat = some (.bv w.toNat ea1) ∧
            s.ndMap.get? p.2.1.toNat = some (.bv w.toNat eb1) ∧
            (∀ env, ea1.eval env * eb1.eval env = ea0.eval env * eb0.eval env) ∧
            (p.2.2 = true →
              ((s.ok0.getD p.2.1.toNat 0#64 |||
                s.ok1.getD p.2.1.toNat 0#64) &&& m) = m)) ?_ ?_; rotate_left
      · intro J1 hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hta : ac = true := by assumption
            have ⟨_, hfa⟩ := hac hta
            obtain ⟨hga, hgb, hcomm⟩ := hSem
            exact hJ1 (b, a, true) m0 ⟨rfl, hb, ha, eb, ea, hgb, hga,
              fun env => by rw [BitVec.mul_comm, hcomm env], fun _ => hfa⟩
          · ftactic =>
            obtain ⟨hga, hgb, hcomm⟩ := hSem
            exact hJ1 (a, b, bc) m0 ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm,
              fun htb => (hbc htb).2⟩
      intro _J1 ⟨a1, b1, bc1⟩ m1 ⟨rfl, ha1, hb1, ea1, eb1, hga1, hgb1, hcomm1, hbc1⟩
      dsimp only at ha1 hb1 hga1 hgb1 hcomm1 hbc1 ⊢
      clear hda8 hma8 hdb8 hmb8 ha_ok1 hb_ok1
      obtain ⟨_, _, _, _, _, _, _, _, _, hda1_8, hma1_8⟩ :=
        rw_idx_arith hndCapLt (by omega : a1.toNat < cfg.ndCap)
      obtain ⟨_, _, _, _, _, _, _, _, _, hdb1_8, hmb1_8⟩ :=
        rw_idx_arith hndCapLt (by omega : b1.toNat < cfg.ndCap)
      have ha1_ok0 : a1.toNat < s.ok0.length := by rw [hok0Len]; omega
      have hb1_ok0 : b1.toNat < s.ok0.length := by rw [hok0Len]; omega
      have hb1_ok1 : b1.toNat < s.ok1.length := by rw [hok1Len]; omega
      -- Join after `if (bc)`
      refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m2 => m2 = m1) ?_ ?_
      · intro _J2 _ m2 rfl
        -- Trailing zeros computation -> jump JF (a1, b1, k0)
        sym => fsteps_nogrp; ftactic =>
        refine wp_call_of_spec _ _ (hCtz (~~~(s.ok0[a1.toNat]'ha1_ok0) &&& m, ()) m2 _ X ?_)
        dsimp only [rwCtz64Spec]
        sym => fsteps_nogrp; ftactic =>
        refine wp_call_of_spec _ _ (hCtz (~~~(s.ok0[b1.toNat]'hb1_ok0) &&& m, ()) m2 _ X ?_)
        dsimp only [rwCtz64Spec]
        let tza := ctz64 (~~~(s.ok0[a1.toNat]'ha1_ok0) &&& m)
        let tzb := ctz64 (~~~(s.ok0[b1.toNat]'hb1_ok0) &&& m)
        have htza_le : tza ≤ 64 := by
          unfold tza ctz64; split
          · exact Nat.le_refl _
          · exact ctz64Aux_le 64 _ 0
        have htzb_le : tzb ≤ 64 := by
          unfold tzb ctz64; split
          · exact Nat.le_refl _
          · exact ctz64Aux_le 64 _ 0
        have hsum32 : (BitVec.ofNat 32 tza + BitVec.ofNat 32 tzb).toNat = tza + tzb := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : tza < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : tzb < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : tza + tzb < 2 ^ 32)]
        sym => fsteps_nogrp; ftactic =>
        refine wp_join_state (ts := [i32]) (fun tz : BitVec 32 => (tz, ()))
          (fun tz m3 => m3 = m2 ∧ tz.toNat = min (tza + tzb) w.toNat) ?_ ?_; rotate_left
        · intro J3 hJ3
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hgt : w.toNat < tza + tzb := by
                have h1 : w.toNat < (tza + tzb) % 2 ^ 32 := hc
                omega
              exact ⟨rfl, by omega⟩
            · ftactic =>
              have hle : tza + tzb ≤ w.toNat := by
                have h1 : ¬ w.toNat < (tza + tzb) % 2 ^ 32 := hc
                omega
              exact ⟨rfl, by rw [hsum32]; omega⟩
        intro _J3 tz m3 ⟨rfl, htz⟩
        sym => fsteps_nogrp; ftactic =>
        refine wp_join_state (ts := [i64]) (fun k0 : BitVec 64 => (k0, ()))
          (fun k0 m4 => m4 = m3 ∧
            ∀ env, KnownBitsSound w.toNat k0 0#64 (ea0.eval env * eb0.eval env)) ?_ ?_
        · intro _J4 k0 m4 ⟨rfl, hk0⟩
          sym => fsteps_nogrp; ftactic =>
          exact hJF (a1, b1, k0) m4 ⟨rfl, ha1, hb1, ea1, eb1, hga1, hgb1, hcomm1, hk0⟩
        intro J4 hJ4
        sym =>
          fsteps_nogrp
          · ftactic =>
            refine wp_call_of_spec _ _ (hMask (tz, ()) m3 _ X ?_)
            dsimp only [rwMask64Spec]
            have ⟨_, _, hkba1⟩ := outDag_bv_info hBox.hInv ha1 hga1
            have ⟨_, _, hkbb1⟩ := outDag_bv_info hBox.hInv hb1 hgb1
            sym => fsteps_nogrp; ftactic =>
            refine ⟨rfl, fun env => ?_⟩
            rw [← hcomm1 env, htz]
            simp only [tza, tzb, m, ok_getElem_eq_getD ha1_ok0, ok_getElem_eq_getD hb1_ok0]
            exact kb_mul_tz hw64 (hkba1 env) (hkbb1 env)
          · ftactic => exact ⟨rfl, fun _ => kb_top _ _⟩
      intro J2 hJ2
      sym =>
        fsteps_nogrp
        · ftactic =>
          -- bc1 == true, cb == 0 -> const 0
          have htb1 : bc1 = true := by assumption
          have hfb1 := hbc1 htb1
          have hcvb1 := outDag_const_val hBox.hInv hb1 hw64 hgb1 hfb1
          let cb := s.ok1[b1.toNat]'hb1_ok1 &&& m
          have hz : cb = 0#64 := by assumption
          exact ret_c64_wp hConst hBox hm 0#64 (fun env => by
            rw [← hcomm1 env, hcvb1 env, ← ok_getElem_eq_getD hb1_ok1,
              show s.ok1[b1.toNat]'hb1_ok1 &&& mask64 w.toNat = cb from rfl, hz]
            exact rw_mul_zero _)
        · ftactic =>
          -- bc1 == true, cb == 1 -> return a1
          have htb1 : bc1 = true := by assumption
          have hfb1 := hbc1 htb1
          have hcvb1 := outDag_const_val hBox.hInv hb1 hw64 hgb1 hfb1
          let cb := s.ok1[b1.toNat]'hb1_ok1 &&& m
          have h1 : cb = 1#64 := by assumption
          exact hBox.hQ a1 s m1 hBox.hInv (OutDagExt.refl s) hm (fun _ =>
            ⟨ha1, ea1, hga1, fun env => by
              rw [← hcomm1 env, hcvb1 env, ← ok_getElem_eq_getD hb1_ok1,
                show s.ok1[b1.toNat]'hb1_ok1 &&& mask64 w.toNat = cb from rfl, h1]
              change ea1.eval env = ea1.eval env * 1#w.toNat
              exact (rw_mul_one _).symm⟩)
        · ftactic =>
          -- Join after `if (cb == m && w >= 2)` -> `if (rw_is_pow2(cb))`
          have htb1 : bc1 = true := by assumption
          have hfb1 := hbc1 htb1
          have hcvb1 := outDag_const_val hBox.hInv hb1 hw64 hgb1 hfb1
          let cb := s.ok1[b1.toNat]'hb1_ok1 &&& m
          have hcb_gd : cb = s.ok1.getD b1.toNat 0#64 &&& m := by
            simp only [cb, ok_getElem_eq_getD hb1_ok1]
          refine wp_join_state (ts := []) (fun _ : Unit => ())
            (fun _ mP => mP = m1) ?_ ?_; rotate_left
          · intro JP hJP
            exact wp_mul_allOnes_branch hNot hConst hAdd hBox hw64 hm ha1 hga1 hcomm1
              (fun env => by rw [hcvb1 env, ← hcb_gd]) hJP
          intro _JP _ mP rfl
          refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mP2 => mP2 = mP) ?_ ?_
          · intro _JP2 _ mP2 rfl
            sym => fsteps_nogrp; ftactic => exact hJ2 () mP2 rfl
          intro JP2 hJP2
          exact wp_mul_pow2_branch hMask hPow2 hCtz hRaw hConst hFin hBox hm ha1 hga1 hcomm1
            (fun env => by rw [hcvb1 env, ← hcb_gd]) hJP2
        · ftactic => exact hJ2 () m1 rfl
    · ftactic =>
      obtain ⟨hga, hgb, hcomm⟩ := hSem
      exact hJF (a, b, 0#64) mJ ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm, fun _ => kb_top _ _⟩

/-! ## 4. WP Proof for `rw_opt_divmod` -/

public theorem rw_opt_divmod_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hPow2 : Γ.Has "rw_is_pow2" rwIsPow2Spec)
    (hCtz : Γ.Has "rw_ctz64" rwCtz64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec) :
    ∀ xs m Q X, rwOptDivmodSpec xs m Q X → Func.wp Γ rw_opt_divmod_body xs m Q X := by
  rintro ⟨stPtr, op, w, a, b, ⟨⟩⟩ mem Q X
    ⟨cfg, s, ea, eb, R, rfl, hCfg, hInv, hm, hop, ha, hb, hga, hgb, hQ⟩
  unfold Func.wp rw_opt_divmod_body
  let evalOp : ∀ {n : Nat}, BitVec n → BitVec n → BitVec n :=
    if op.toNat = opUdiv then (· / ·) else (· % ·)
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen; have hok0Len := hInv.ok0Len; have hok1Len := hInv.ok1Len
  have hBox : OptBin2Ctx evalOp cfg s w ea eb R Q :=
    ⟨hCfg, hInv, fun res s' m' hi he hm' hr => hQ res s' m' hi he hm' (by
      intro hne; obtain ⟨hlt, e', hgr, hev⟩ := hr hne
      refine ⟨hlt, e', hgr, fun env => ?_⟩
      by_cases hu : op.toNat = opUdiv <;> simpa only [evalOp, hu, ↓reduceIte] using hev env)⟩
  have hSem : s.ndMap.get? a.toNat = some (.bv w.toNat ea) ∧
      s.ndMap.get? b.toNat = some (.bv w.toNat eb) := ⟨hga, hgb⟩
  clear hCfg hInv hga hgb hQ
  obtain ⟨_, _, _, _, _, _, _, _, _, hda8, hma8⟩ :=
    rw_idx_arith hndCapLt (by omega : a.toNat < cfg.ndCap)
  obtain ⟨_, _, _, _, _, _, _, _, _, hdb8, hmb8⟩ :=
    rw_idx_arith hndCapLt (by omega : b.toNat < cfg.ndCap)
  have ha_ok1 : a.toNat < s.ok1.length := by rw [hok1Len]; omega
  have hb_ok1 : b.toNat < s.ok1.length := by rw [hok1Len]; omega
  unfold RwMem rwStWords at hm
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mF => mF = mem) ?_ ?_
  · intro _JF _ mF rfl
    obtain ⟨hga, hgb⟩ := hSem
    have ⟨hta, hwa, _⟩ := outDag_bv_info hBox.hInv ha hga
    have ⟨htb, hwb, _⟩ := outDag_bv_info hBox.hInv hb hgb
    have hwf := nodeArgsOk_bvBin (inBs := cfg.inBs) (nc := s.nc) (op := op.toNat)
      (by rcases hop with h | h <;> rw [h] <;> decide)
      (by rcases hop with h | h <;> rw [h] <;> decide) ha hb hta htb hwa hwb
    let bop : BVBinOp := if op.toNat = opUdiv then .udiv else .umod
    have hdec : decodeNode cfg.vars s.cwMap s.ndMap op.toNat w.toNat a.toNat b.toNat 0 =
        some (.bv w.toNat (.bin ea bop eb)) := by
      rcases hop with h | h
      · rw [h, show opUdiv = 8 from rfl, decodeNode_8]
        simp only [bop, h, ↓reduceIte, mkBvBin, hga, hgb, ↓reduceDIte]
      · rw [h, show opUmod = 9 from rfl, decodeNode_9]
        have hne : opUmod ≠ opUdiv := by decide
        simp only [bop, h, hne, ↓reduceIte, mkBvBin, hga, hgb, ↓reduceDIte]
    refine wp_call_of_spec _ _ (hRaw (cfg.stPtr, op, w, a, b, 0#32, ()) mF _ X ?_)
    refine ⟨cfg, s, .bv w.toNat (.bin ea bop eb), R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩
    intro res s' m' hInv' hExt' hm' hres
    sym => fsteps_nogrp; ftactic =>
    refine hBox.hQ res s' m' hInv' hExt' hm' ?_
    intro hne; obtain ⟨hlt, hget⟩ := hres hne
    refine ⟨hlt, .bin ea bop eb, hget, fun env => ?_⟩
    by_cases hu : op.toNat = opUdiv <;> simp [evalOp, bop, hu, BVExpr.eval, BVBinOp.eval]
  intro JF hJF
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hw64 : w.toNat ≤ 64 := by bv_omega
      refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_); dsimp only [rwMask64Spec]
      let m := mask64 w.toNat
      refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, a, w, ()) mem _ X ?_)
      refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ha, ?_⟩; intro ac hac
      refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, b, w, ()) mem _ X ?_)
      refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hb, ?_⟩; intro bc hbc
      refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m0 => m0 = mem) ?_ ?_; rotate_left
      · intro J0 hJ0
        sym =>
          fsteps_nogrp
          · ftactic =>
            have ⟨_, hfa⟩ := hac (by assumption); have ⟨_, hfb⟩ := hbc (by assumption)
            obtain ⟨hga, hgb⟩ := hSem
            have hcva := outDag_const_val hBox.hInv ha hw64 hga hfa
            have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfb
            have hu : op.toNat = opUdiv := by rw [(by assumption : op = 8#32)]; rfl
            refine wp_join_state (ts := [i64]) (fun rv : BitVec 64 => (rv, ()))
              (fun rv mC => mC = mem ∧
                ∀ env, evalOp (ea.eval env) (eb.eval env) = BitVec.ofNat w.toNat rv.toNat) ?_ ?_
            · intro _JC rv mC ⟨rfl, hev⟩; exact ret_c64_wp hConst hBox hm rv hev
            intro JC hJC
            have hev_div := bv_ofNat_udiv_mask64 hw64 (s.ok1[a.toNat]'ha_ok1)
              (s.ok1[b.toNat]'hb_ok1)
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hbz : (s.ok1[b.toNat]'hb_ok1 &&& mask64 w.toNat) = 0#64 := by assumption
                refine ⟨rfl, fun env => ?_⟩
                simp only [evalOp, hu, ↓reduceIte, hcva env, hcvb env,
                  ← ok_getElem_eq_getD ha_ok1, ← ok_getElem_eq_getD hb_ok1]
                rw [hev_div]; simp only [hbz, ↓reduceIte]; rfl
              · ftactic =>
                have hbnz : (s.ok1[b.toNat]'hb_ok1 &&& mask64 w.toNat) ≠ 0#64 := by assumption
                refine ⟨rfl, fun env => ?_⟩
                simp only [evalOp, hu, ↓reduceIte, hcva env, hcvb env,
                  ← ok_getElem_eq_getD ha_ok1, ← ok_getElem_eq_getD hb_ok1]
                rw [hev_div]; simp only [hbnz, ↓reduceIte]
          · ftactic =>
            have ⟨_, hfa⟩ := hac (by assumption); have ⟨_, hfb⟩ := hbc (by assumption)
            obtain ⟨hga, hgb⟩ := hSem
            have hcva := outDag_const_val hBox.hInv ha hw64 hga hfa
            have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfb
            have hnu : op.toNat ≠ opUdiv := fun h =>
              (by assumption : op ≠ 8#32) (BitVec.eq_of_toNat_eq h)
            refine wp_join_state (ts := [i64]) (fun rv : BitVec 64 => (rv, ()))
              (fun rv mC => mC = mem ∧
                ∀ env, evalOp (ea.eval env) (eb.eval env) = BitVec.ofNat w.toNat rv.toNat) ?_ ?_
            · intro _JC rv mC ⟨rfl, hev⟩; exact ret_c64_wp hConst hBox hm rv hev
            intro JC hJC
            have hev_mod := bv_ofNat_umod_mask64 hw64 (s.ok1[a.toNat]'ha_ok1)
              (s.ok1[b.toNat]'hb_ok1)
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hbz : (s.ok1[b.toNat]'hb_ok1 &&& mask64 w.toNat) = 0#64 := by assumption
                refine ⟨rfl, fun env => ?_⟩
                simp only [evalOp, hnu, ↓reduceIte, hcva env, hcvb env,
                  ← ok_getElem_eq_getD ha_ok1, ← ok_getElem_eq_getD hb_ok1]
                rw [hev_mod]; simp only [hbz, ↓reduceIte]
              · ftactic =>
                have hbnz : (s.ok1[b.toNat]'hb_ok1 &&& mask64 w.toNat) ≠ 0#64 := by assumption
                refine ⟨rfl, fun env => ?_⟩
                simp only [evalOp, hnu, ↓reduceIte, hcva env, hcvb env,
                  ← ok_getElem_eq_getD ha_ok1, ← ok_getElem_eq_getD hb_ok1]
                rw [hev_mod]; simp only [hbnz, ↓reduceIte]
          · ftactic => exact hJ0 () mem rfl
          · ftactic => exact hJ0 () mem rfl
      intro _J0 _ m0 rfl
      refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m1 => m1 = m0) ?_ ?_; rotate_left
      · intro J1 hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
            have ⟨_, hfa⟩ := hac (by assumption)
            have hz : (s.ok1[a.toNat]'ha_ok1 &&& m) = 0#64 := by assumption
            obtain ⟨hga, _⟩ := hSem
            have hcva := outDag_const_val hBox.hInv ha hw64 hga hfa
            have hz' : (s.ok1.getD a.toNat 0#64 &&& mask64 w.toNat) = 0#64 := by
              simpa [m, ok_getElem_eq_getD ha_ok1] using hz
            exact ret_c64_wp hConst hBox hm 0#64 (fun env => by
              by_cases hu : op.toNat = opUdiv <;>
                simp only [evalOp, hu, ↓reduceIte, hcva env, hz']
              · change 0#w.toNat / eb.eval env = 0#w.toNat; exact rw_zero_udiv _
              · change 0#w.toNat % eb.eval env = 0#w.toNat; exact rw_zero_umod _)
          · ftactic => exact hJ1 () m0 rfl
          · ftactic => exact hJ1 () m0 rfl
      intro _J1 _ m1 rfl
      refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m2 => m2 = m1) ?_ ?_; rotate_left
      · intro J2 hJ2
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hnu : op.toNat ≠ opUdiv := by rw [(by assumption : op = 9#32)]; decide
            have hab : a = b := by assumption
            subst hab; obtain ⟨hga, hgb⟩ := hSem; rw [hga] at hgb; cases hgb
            exact ret_c64_wp hConst hBox hm 0#64 (fun env => by
              simp only [evalOp, hnu, ↓reduceIte]
              change ea.eval env % ea.eval env = 0#w.toNat; exact rw_umod_self _)
          · ftactic => exact hJ2 () m1 rfl
          · ftactic => exact hJ2 () m1 rfl
      intro _J2 _ m2 rfl
      refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m3 => m3 = m2) ?_ ?_
      · intro _J3 _ m3 rfl; sym => fsteps_nogrp; ftactic => exact hJF () m3 rfl
      intro J3 hJ3
      sym =>
        fsteps_nogrp
        · ftactic =>
          have ⟨_, hfb⟩ := hbc (by assumption); obtain ⟨hga, hgb⟩ := hSem
          have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfb
          let cb := s.ok1[b.toNat]'hb_ok1 &&& m
          have hcb_gd : cb = s.ok1.getD b.toNat 0#64 &&& mask64 w.toNat := by
            simp only [cb, m, ok_getElem_eq_getD hb_ok1]
          have hz : cb = 0#64 := by assumption
          refine wp_join_state (ts := [i32]) (fun res : BitVec 32 => (res, ()))
            (fun res mR => Q (res, ()) mR) ?_ ?_
          · intro _JR res mR hQR; sym => fsteps_nogrp
          intro JR hJR
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hu : op.toNat = opUdiv := by rw [(by assumption : op = 8#32)]; rfl
              refine wp_call_of_spec _ _ (hConst (cfg.stPtr, w, 0#64, ()) m2 _ X ?_)
              refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
              intro res s' m' hInv' hExt' hm' hres
              sym => fsteps_nogrp; ftactic =>
              refine hBox.hQ res s' m' hInv' hExt' hm' fun hne => ?_
              obtain ⟨_, hlt, e', hgr, he'⟩ := hres hne
              refine ⟨hlt, e', hgr, fun env => ?_⟩
              rw [he' env]; simp only [evalOp, hu, ↓reduceIte, hcvb env, ← hcb_gd, hz]
              change 0#w.toNat = ea.eval env / 0#w.toNat; exact (rw_udiv_zero _).symm
            · ftactic =>
              have hnu : op.toNat ≠ opUdiv := fun h =>
                (by assumption : op ≠ 8#32) (BitVec.eq_of_toNat_eq h)
              exact hBox.hQ a s m2 hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                ⟨ha, ea, hga, fun env => by
                  simp only [evalOp, hnu, ↓reduceIte, hcvb env, ← hcb_gd, hz]
                  change ea.eval env = ea.eval env % 0#w.toNat; exact (rw_umod_zero _).symm⟩)
        · ftactic =>
          have ⟨_, hfb⟩ := hbc (by assumption); obtain ⟨hga, hgb⟩ := hSem
          have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfb
          let cb := s.ok1[b.toNat]'hb_ok1 &&& m
          have hcb_gd : cb = s.ok1.getD b.toNat 0#64 &&& mask64 w.toNat := by
            simp only [cb, m, ok_getElem_eq_getD hb_ok1]
          have h1 : cb = 1#64 := by assumption
          refine wp_join_state (ts := [i32]) (fun res : BitVec 32 => (res, ()))
            (fun res mR => Q (res, ()) mR) ?_ ?_
          · intro _JR res mR hQR; sym => fsteps_nogrp
          intro JR hJR
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hu : op.toNat = opUdiv := by rw [(by assumption : op = 8#32)]; rfl
              exact hBox.hQ a s m2 hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                ⟨ha, ea, hga, fun env => by
                  simp only [evalOp, hu, ↓reduceIte, hcvb env, ← hcb_gd, h1]
                  change ea.eval env = ea.eval env / 1#w.toNat; exact (rw_udiv_one _).symm⟩)
            · ftactic =>
              have hnu : op.toNat ≠ opUdiv := fun h =>
                (by assumption : op ≠ 8#32) (BitVec.eq_of_toNat_eq h)
              refine wp_call_of_spec _ _ (hConst (cfg.stPtr, w, 0#64, ()) m2 _ X ?_)
              refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
              intro res s' m' hInv' hExt' hm' hres
              sym => fsteps_nogrp; ftactic =>
              refine hBox.hQ res s' m' hInv' hExt' hm' fun hne => ?_
              obtain ⟨_, hlt, e', hgr, he'⟩ := hres hne
              refine ⟨hlt, e', hgr, fun env => ?_⟩
              rw [he' env]; simp only [evalOp, hnu, ↓reduceIte, hcvb env, ← hcb_gd, h1]
              change 0#w.toNat = ea.eval env % 1#w.toNat; exact (rw_umod_one _).symm
        · ftactic =>
          have ⟨_, hfb⟩ := hbc (by assumption); obtain ⟨hga, hgb⟩ := hSem
          have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfb
          let cb := s.ok1[b.toNat]'hb_ok1 &&& m
          have hcb_gd : cb = s.ok1.getD b.toNat 0#64 &&& mask64 w.toNat := by
            simp only [cb, m, ok_getElem_eq_getD hb_ok1]
          refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mP => mP = m2) ?_ ?_
          · intro _JP _ mP rfl; sym => fsteps_nogrp; ftactic => exact hJ3 () mP rfl
          intro JP hJP
          exact wp_divmod_pow2_branch hMask hPow2 hCtz hRaw hConst hFin hBox hm
            (fun x y => by by_cases hu : op.toNat = opUdiv <;> simp [evalOp, hu]) ha hga
            (fun env => by rw [hcvb env, ← hcb_gd]) hJP
        · ftactic => exact hJ3 () m2 rfl
    · ftactic => exact hJF () mem rfl

end LeanQbe.T.Examples.Bitblast.Rewrite
