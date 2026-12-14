/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCombineProofs
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe

/-!
# `GrindCheckers.CommRing.IntEvalProofs`: Profile B RPN Evaluator & Hypothesis Loader WP Proofs

Coalesces Profile B's pure evaluator postcondition lemmas and WP proofs (`<= std3`, `0` sorry):
* `crp_int_eval_step_wp` (`PUSH_VAR`, `PUSH_INT64`, and `op >= 2` via `CrpRpnKit.eval_step_ge2_wp`)
* `crp_int_eval_rpn_wp` (via `CrpRpnKit.eval_rpn_wp`)
* `crp_int_load_hyps_wp` (via `CrpRpnKit.load_hyps_wp`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

local fc_recipe! eval_load_hdr (idx hsep) := "
  refine wp_mul_add (wp_load_array64 (i := $idx) (addr_mul8_imm work $idx) (hhL ▸ by decide)
    $hsep ?_)
"

local fc_recipe! eval_store_slot (off hlt hmem m hm) := "
  refine wp_add_mul_add (wp_store_array64 (addr_add_c_mul8 work $off _ (by decide) hspLt')
    $hlt $hmem fun $m $hm => ?_)
"

local fc_recipe! eval_store_hdr_inc (idx hlt hmem m hm) := "
  refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work $idx)
    $hlt $hmem fun $m $hm => ?_))
"

/-! ## 1. Pure Polymorphic Evaluator Helpers -/

private theorem intStkList_ext {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' : List (BitVec 64)}
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hpL : pool.length = 3 * unit) (hpL' : pool'.length = 3 * unit)
    (htmL : tmon.length = unit) (htmL' : tmon'.length = unit)
    (htcL : tcoef.length = unit) (htcL' : tcoef'.length = unit)
    (hbpL : bnPool.length = 4 * unit) (hbpL' : bnPool'.length = 4 * unit)
    (hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool')
    (hwf' : IntStateWf unit hdr' pool' tmon' tcoef' bnPool')
    {α : Type} [CommRing α] (ctx : Context α) :
    ∀ k ≤ (hdr.getD 2 0#64).toNat,
      (∀ s < k, hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64) →
      intStkList ctx hdr' pool' tmon' tcoef' bnPool' k =
        intStkList ctx hdr pool tmon tcoef bnPool k
  | 0, _, _ => rfl
  | k + 1, hk, hstk => by
    dsimp only [intStkList]; have htop := hstk k (Nat.lt_succ_self k)
    rw [intExtends_stkDen hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL' hext hwf'
        (by omega) htop.1 htop.2 ctx,
      intStkList_ext hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL' hext hwf' ctx k (by omega)
        (fun s hs => hstk s (Nat.lt_succ_of_lt hs))]

private theorem int_denoteInt56K_eq (w : BitVec 64) :
    let sv := w.sshiftRight 8
    (-(2 ^ 55 : Int) ≤ sv.toInt ∧ sv.toInt < 2 ^ 55) ∧
    (∀ {α : Type} [CommRing α],
      denoteInt56K (α := α) (Nat.shiftRight w.toNat 8) = Int.cast sv.toInt) ∧
    (∀ (bnPool : List (BitVec 64)) (btop : Nat),
      CoefValid bnPool btop ((sv <<< 1#64) ||| 1#64) ∧
      coefVal bnPool ((sv <<< 1#64) ||| 1#64) = sv.toInt) := by
  intro sv; have hwlt := w.isLt; have harg := shiftRight8_lt_of_lt64 w.toNat hwlt
  have hsvInt : sv.toInt = w.toInt / (2 ^ 8 : Nat) := by
    dsimp only [sv]; rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hcoefEq :
      coef56K (Nat.shiftRight w.toNat 8) = sv.toInt ∧
      -(2 ^ 55 : Int) ≤ sv.toInt ∧ sv.toInt < 2 ^ 55 := by
    unfold coef56K
    rw [show Nat.shiftRight w.toNat 8 = w.toNat / 2 ^ 8 from Nat.shiftRight_eq_div_pow w.toNat 8,
      hsvInt]
    cases hb : Nat.blt (w.toNat / 2 ^ 8) 36028797018963968
    · have hge : 36028797018963968 ≤ w.toNat / 2 ^ 8 := by
        have : ¬ (w.toNat / 2 ^ 8 < 36028797018963968) := fun h => by
          have := Nat.blt_eq.mpr h; rw [hb] at this; cases this
        omega
      have htoInt : w.toInt = (w.toNat : Int) - 2 ^ 64 := by
        rw [BitVec.toInt_eq_msb_cond,
          show w.msb = true by rw [BitVec.msb_eq_decide]; simp only [decide_eq_true_eq]; omega]
        simp
      have hns : Int.negSucc (Nat.sub 72057594037927935 (w.toNat / 2 ^ 8)) =
          ((w.toNat / 2 ^ 8 : Nat) : Int) - 72057594037927936 := by
        rw [Int.negSucc_eq]
        change -(((72057594037927935 - w.toNat / 2 ^ 8 : Nat) : Int) + 1) = _; omega
      dsimp only; rw [hns, htoInt]; omega
    · have hlt := Nat.blt_eq.mp hb
      have htoInt : w.toInt = (w.toNat : Int) := by
        rw [BitVec.toInt_eq_msb_cond,
          show w.msb = false by
            rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not]; omega]
        simp
      dsimp only; rw [Int.ofNat_eq_natCast, htoInt]; omega
  refine ⟨hcoefEq.2, fun {α} _ => by rw [denoteInt56K_eq_intCast _ harg, hcoefEq.1],
    fun bnPool btop => ?_⟩
  have hsh : (BitVec.ofInt 64 sv.toInt <<< 1) = (sv <<< 1#64) := by rw [BitVec.ofInt_toInt]; rfl
  simpa only [hsh] using coefVal_small_tag bnPool btop sv.toInt (by omega) (by omega)

private theorem rpnStepK_op01 {α : Type} [CommRing α] (ctx : Context α) (w : BitVec 64)
    (stk : List α) :
    let op := (w &&& 255#64).toNat; let arg := (w >>> 8#64).toNat
    (op = 0 → rpnStepK ctx w.toNat stk = ctx.get arg :: stk) ∧
    (op = 1 → rpnStepK ctx w.toNat stk = (Int.cast (w.sshiftRight 8).toInt : α) :: stk) := by
  have hland : (w &&& 255#64).toNat = Nat.land w.toNat 255 := by rw [BitVec.toNat_and]; rfl
  have hushr : (w >>> 8#64).toNat = Nat.shiftRight w.toNat 8 := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]; rfl
  exact ⟨fun h => by unfold rpnStepK; rw [← hland, h, ← hushr]; rfl,
    fun h => by unfold rpnStepK; rw [← hland, h, ← (int_denoteInt56K_eq w).2.1]; rfl⟩

private theorem int_polySlice_one_set {tm tc : List (BitVec 64)} {k : Nat} {m c : BitVec 64}
    (htm : k < tm.length) (htc : k < tc.length) :
    polySlice (tm.set k m) (tc.set k c) k 1 = [(m, c)] := by
  rw [show (1 : Nat) = 0 + 1 from rfl, polySlice_succ _ _ _ _ (by simp; omega) (by simp; omega),
    polySlice_zero, List.nil_append, bv64_getElem_getD0 _ (by simp; omega) (Nat.add_zero _),
    bv64_getElem_getD0 _ (by simp; omega) (Nat.add_zero _),
    bv64_getD_set_self _ _ _ htm, bv64_getD_set_self _ _ _ htc]

private theorem int_tcV_set_top {unit : Nat} {hdr pool pool' tmon tcoef bnPool : List (BitVec 64)}
    {mtop' ttop : BitVec 64} (m c : BitVec 64) (htmL : tmon.length = unit)
    (htcL : tcoef.length = unit) (hpL' : pool'.length = 3 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ mtop'.toNat) (hmU : mtop'.toNat ≤ 3 * unit)
    (hpPref : pool'.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (httLt : ttop.toNat < unit) (htEq : ttop = hdr.getD 1 0#64)
    (ht1 : (ttop + 1#64).toNat = ttop.toNat + 1)
    (hmNew : MonValid pool' mtop'.toNat m.toNat)
    (hcNew : CoefValid bnPool (hdr.getD 7 0#64).toNat c) :
    ∀ k < (ttop + 1#64).toNat,
      MonValid pool' mtop'.toNat ((tmon.set ttop.toNat m).getD k 0#64).toNat ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat ((tcoef.set ttop.toNat c).getD k 0#64) := by
  intro k hk; rw [ht1] at hk
  by_cases hlt : k < ttop.toNat
  · rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
    have h0 := hwf.2.2.2.2.2.2.2.2.2.1 k (by rw [← htEq]; exact hlt)
    exact ⟨(monValid_prefix hpPref hmLe (by omega) h0.1).1, h0.2⟩
  · have hke : k = ttop.toNat := by omega
    subst hke; rw [bv64_getD_set_self _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
    exact ⟨hmNew, hcNew⟩

private theorem int_stk_top_update {unit spK : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' : List (BitVec 64)}
    {base' len' id' : BitVec 64} (hpL : pool.length = 3 * unit) (hpL' : pool'.length = 3 * unit)
    (htmL : tmon.length = unit) (htmL' : tmon'.length = unit)
    (htcL : tcoef.length = unit) (htcL' : tcoef'.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool)
    (hspK : spK ≤ (hdr.getD 2 0#64).toNat) (hspKlt : spK < 64)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ (hdr'.getD 0 0#64).toNat)
    (hmU : (hdr'.getD 0 0#64).toNat ≤ 3 * unit)
    (hpPref : pool'.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (htLe : (hdr.getD 1 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat)
    (htU : (hdr'.getD 1 0#64).toNat ≤ unit)
    (htmPref : tmon'.take (hdr.getD 1 0#64).toNat = tmon.take (hdr.getD 1 0#64).toNat)
    (htcPref : tcoef'.take (hdr.getD 1 0#64).toNat = tcoef.take (hdr.getD 1 0#64).toNat)
    (hg2 : (hdr'.getD 2 0#64).toNat = spK + 1) (hgB : hdr'.getD (64 + spK) 0#64 = base')
    (hgL : hdr'.getD (128 + spK) 0#64 = len') (hgI : hdr'.getD (192 + spK) 0#64 = id')
    (hg3 : hdr'.getD 3 0#64 = hdr.getD 3 0#64) (hg4 : hdr'.getD 4 0#64 = hdr.getD 4 0#64)
    (hg7 : hdr'.getD 7 0#64 = hdr.getD 7 0#64)
    (hstk : ∀ s < spK, hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64)
    (hhyp : ∀ i, hdr'.getD (256 + i) 0#64 = hdr.getD (256 + i) 0#64 ∧
      hdr'.getD (512 + i) 0#64 = hdr.getD (512 + i) 0#64)
    (hstep : ∀ i, hdr'.getD (768 + i) 0#64 = hdr.getD (768 + i) 0#64 ∧
      hdr'.getD (1280 + i) 0#64 = hdr.getD (1280 + i) 0#64)
    (htcV' : ∀ k < (hdr'.getD 1 0#64).toNat,
      MonValid pool' (hdr'.getD 0 0#64).toNat (tmon'.getD k 0#64).toNat ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat (tcoef'.getD k 0#64))
    (hbnd' : base'.toNat + len'.toNat ≤ (hdr'.getD 1 0#64).toNat) (hid01 : id' = 0#64 ∨ id' = 1#64)
    (hidSound : ∀ {α : Type} [CommRing α] (ctx : Context α),
      (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) →
      id' = 1#64 → polyDenB ctx pool' bnPool (polySlice tmon' tcoef' base'.toNat len'.toNat) = 0) :
    IntStateWf unit hdr' pool' tmon' tcoef' bnPool ∧
    IntIdealSound hdr' pool' tmon' tcoef' bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkList ctx hdr' pool' tmon' tcoef' bnPool (hdr'.getD 2 0#64).toNat =
        polyDenB ctx pool' bnPool (polySlice tmon' tcoef' base'.toNat len'.toNat) ::
          intStkList ctx hdr pool tmon tcoef bnPool spK) := by
  have hm1 := hwf.1; have hp0 := hwf.2.2.1; have hb1 := hwf.2.2.2.1
  have hbU := hwf.2.2.2.2.1; have hnhLe := hwf.2.2.2.2.2.2.2.1
  have hnsLe := hwf.2.2.2.2.2.2.2.2.1; have hstkWf := hwf.2.2.2.2.2.2.2.2.2.2.1
  have hhypWf := hwf.2.2.2.2.2.2.2.2.2.2.2.1; have hstepWf := hwf.2.2.2.2.2.2.2.2.2.2.2.2
  have hwf' : IntStateWf unit hdr' pool' tmon' tcoef' bnPool :=
    ⟨Nat.le_trans hm1 hmLe, hmU,
      by rw [list_getD_prefix 0#64 hpPref hm1 (by omega) (by omega)]; exact hp0,
      by rw [hg7]; exact hb1, by rw [hg7]; exact hbU, htU, by omega, by rw [hg3]; exact hnhLe,
      by rw [hg4]; exact hnsLe, fun k hk => by rw [hg7]; exact htcV' k hk,
      fun s hs => by
        rw [hg2] at hs; by_cases hlt : s < spK
        · rw [(hstk s hlt).1, (hstk s hlt).2.1, (hstk s hlt).2.2]
          have := hstkWf s (Nat.lt_of_lt_of_le hlt hspK); exact ⟨Nat.le_trans this.1 htLe, this.2⟩
        · have hse : s = spK := by omega
          subst hse; rw [hgB, hgL, hgI]; exact ⟨hbnd', hid01⟩,
      fun h hh => by
        rw [hg3] at hh; rw [(hhyp h).1, (hhyp h).2]
        exact Nat.le_trans (hhypWf h hh) htLe,
      fun t ht => by
        rw [hg4] at ht; rw [(hstep t).1, (hstep t).2]
        exact Nat.le_trans (hstepWf t ht) htLe⟩
  have hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool :=
    ⟨hmLe, htLe, by rw [hg7]; exact Nat.le_refl _, hpPref, htmPref, htcPref, rfl, hg3,
      by rw [hg4]; exact Nat.le_refl _, fun h _ => hhyp h, fun t _ => hstep t⟩
  refine ⟨hwf', fun {α} _ ctx hhyps => ?_, hext, hg4, fun {α} _ ctx => ?_⟩
  · have hh0 : ∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0 :=
      fun h hh => by
        rw [← intExtends_hypDen hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL hext hwf' hh ctx]
        exact hhyps h (by rw [hg3]; exact hh)
    have hb := hideal ctx hh0
    refine ⟨fun s hs hid => ?_, fun t ht => by
      rw [hg4] at ht
      rw [intExtends_stepDen hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL hext hwf' ht ctx]
      exact hb.2 t ht⟩
    rw [hg2] at hs; by_cases hlt : s < spK
    · rw [(hstk s hlt).2.2] at hid
      rw [intExtends_stkDen hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL hext hwf'
        (Nat.lt_of_lt_of_le hlt hspK) (hstk s hlt).1 (hstk s hlt).2.1 ctx]
      exact hb.1 s (Nat.lt_of_lt_of_le hlt hspK) hid
    · have hse : s = spK := by omega
      subst hse; rw [hgI] at hid; unfold intStkDen; rw [hgB, hgL]
      exact hidSound ctx hh0 hid
  · rw [hg2]; dsimp only [intStkList]; congr 1
    · unfold intStkDen; rw [hgB, hgL]
    · exact intStkList_ext hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL hext hwf' ctx spK hspK
        fun s hs => ⟨(hstk s hs).1, (hstk s hs).2.1⟩

private theorem int_eval_push_post {unit : Nat}
    {hdr pool tmon tcoef bnPool pool' tmon' tcoef' hdr' : List (BitVec 64)}
    {mtop' ttop' base' len' id' : BitVec 64} (hhL : hdr.length = 2048)
    (hpL : pool.length = 3 * unit) (hpL' : pool'.length = 3 * unit)
    (htmL : tmon.length = unit) (htmL' : tmon'.length = unit)
    (htcL : tcoef.length = unit) (htcL' : tcoef'.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool) (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ mtop'.toNat) (hmU : mtop'.toNat ≤ 3 * unit)
    (hpPref : pool'.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (htLe : (hdr.getD 1 0#64).toNat ≤ ttop'.toNat) (htU : ttop'.toNat ≤ unit)
    (htmPref : tmon'.take (hdr.getD 1 0#64).toNat = tmon.take (hdr.getD 1 0#64).toNat)
    (htcPref : tcoef'.take (hdr.getD 1 0#64).toNat = tcoef.take (hdr.getD 1 0#64).toNat)
    (htcV' : ∀ k < ttop'.toNat, MonValid pool' mtop'.toNat (tmon'.getD k 0#64).toNat ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat (tcoef'.getD k 0#64))
    (hbnd' : base'.toNat + len'.toNat ≤ ttop'.toNat) (hid01 : id' = 0#64 ∨ id' = 1#64)
    (hidSound : ∀ {α : Type} [CommRing α] (ctx : Context α),
      (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) →
      id' = 1#64 → polyDenB ctx pool' bnPool (polySlice tmon' tcoef' base'.toNat len'.toNat) = 0)
    (hhdr' : hdr' = (((((hdr.set 0 mtop').set 1 ttop').set (64 + (hdr.getD 2 0#64).toNat) base').set
      (128 + (hdr.getD 2 0#64).toNat) len').set (192 + (hdr.getD 2 0#64).toNat) id').set
      2 (hdr.getD 2 0#64 + 1#64)) :
    IntStateWf unit hdr' pool' tmon' tcoef' bnPool ∧
    IntIdealSound hdr' pool' tmon' tcoef' bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (hdr'.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat + 1 ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkList ctx hdr' pool' tmon' tcoef' bnPool (hdr'.getD 2 0#64).toNat =
        polyDenB ctx pool' bnPool (polySlice tmon' tcoef' base'.toNat len'.toNat) ::
          intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat) := by
  subst hhdr'
  let sp := (hdr.getD 2 0#64).toNat
  obtain ⟨hg0, hg1, hg2e, hg3, hg4, hgB, hgL, hgI, hstk, hhyp, hstep⟩ :=
    hdr_set6_push_slots (v0 := mtop') (v1 := ttop') (v2 := base') (v3 := len') (v4 := id')
      (v5 := hdr.getD 2 0#64 + 1#64) hhL hspLt
  have hg7 : ((((((hdr.set 0 mtop').set 1 ttop').set (64 + sp) base').set (128 + sp) len').set
      (192 + sp) id').set 2 (hdr.getD 2 0#64 + 1#64)).getD 7 0#64 = hdr.getD 7 0#64 := by
    rw [bv64_getD_set_ne _ 2 7 _ (by decide),
      bv64_getD_set_ne _ (192 + sp) 7 _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide)
        (Nat.le_add_right 192 sp))),
      bv64_getD_set_ne _ (128 + sp) 7 _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide)
        (Nat.le_add_right 128 sp))),
      bv64_getD_set_ne _ (64 + sp) 7 _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide)
        (Nat.le_add_right 64 sp))),
      bv64_getD_set_ne _ 1 7 _ (by decide), bv64_getD_set_ne _ 0 7 _ (by decide)]
  have hg2 : (((((((hdr.set 0 mtop').set 1 ttop').set (64 + sp) base').set (128 + sp) len').set
      (192 + sp) id').set 2 (hdr.getD 2 0#64 + 1#64)).getD 2 0#64).toNat = sp + 1 := by
    rw [hg2e]; exact bv64_add1_toNat _ (by omega)
  have hres := int_stk_top_update (spK := sp) (base' := base') (len' := len') (id' := id')
    hpL hpL' htmL htmL' htcL htcL' hbpL hwf hideal (Nat.le_refl _) hspLt
    (by rw [hg0]; exact hmLe) (by rw [hg0]; exact hmU) hpPref (by rw [hg1]; exact htLe)
    (by rw [hg1]; exact htU) htmPref htcPref hg2 hgB hgL hgI hg3 hg4 hg7 hstk hhyp hstep
    (fun k hk => by rw [hg0]; rw [hg1] at hk; exact htcV' k hk) (by rw [hg1]; exact hbnd')
    hid01 hidSound
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hg2, hres.2.2.2.2⟩

private theorem int_eval_op0_finish {unit : Nat}
    {hdr pool tmon tcoef bnPool pkP2 pkM pkC pkH6 : List (BitVec 64)} {mtop ttop w : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 3 * unit) (htmL : tmon.length = unit)
    (htcL : tcoef.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool) (_hu58 : 2048 + 16 * unit < 2 ^ 58)
    (hop0 : (w &&& 255#64).toNat = 0) (hargLt : (w >>> 8#64).toNat < 2 ^ 32)
    (hspLt : (hdr.getD 2 0#64).toNat < 64) (hmtopFit : (hdr.getD 0 0#64).toNat + 2 ≤ 3 * unit)
    (httLt : (hdr.getD 1 0#64).toNat < unit) (hmEq : mtop = hdr.getD 0 0#64)
    (htEq : ttop = hdr.getD 1 0#64)
    (hpkP2 : pkP2 = (pool.set mtop.toNat 1#64).set (mtop.toNat + 1) (packMonWord (w >>> 8#64) 1#64))
    (hpkM : pkM = tmon.set ttop.toNat mtop) (hpkC : pkC = tcoef.set ttop.toNat 3#64)
    (hpkH6 : pkH6 = (((((hdr.set 0 (mtop + 2#64)).set 1 (ttop + 1#64)).set
      (64 + (hdr.getD 2 0#64).toNat) ttop).set (128 + (hdr.getD 2 0#64).toNat) 1#64).set
      (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64)) :
    IntStateWf unit pkH6 pkP2 pkM pkC bnPool ∧ IntIdealSound pkH6 pkP2 pkM pkC bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool pkH6 pkP2 pkM pkC bnPool ∧
    (pkH6.getD 4 0#64 = hdr.getD 4 0#64 ∧ ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkList ctx pkH6 pkP2 pkM pkC bnPool (pkH6.getD 2 0#64).toNat =
        rpnStepK ctx w.toNat
          (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat)) := by
  have hpkP2L : pkP2.length = 3 * unit := by rw [hpkP2]; simp [hpL]
  have hm2 : (mtop + 2#64).toNat = mtop.toNat + 2 := by
    rw [bv64_add_toNat mtop 2#64
      (by rw [hmEq, show (2#64 : BitVec 64).toNat = 2 from rfl]; omega)]; rfl
  have ht1 : (ttop + 1#64).toNat = ttop.toNat + 1 := bv64_add1_toNat ttop (by rw [htEq]; omega)
  have hpPref : pkP2.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat := by
    rw [hpkP2, ← hmEq, bv64_take_set_ge _ _ _ _ (by omega),
      bv64_take_set_ge _ _ _ _ (Nat.le_refl _)]
  have hpG0 : pkP2.getD mtop.toNat 0#64 = 1#64 := by
    rw [hpkP2, bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by rw [hpL, hmEq]; omega)]
  have htcV' := int_tcV_set_top mtop 3#64 htmL htcL hpkP2L hwf (by rw [hm2, hmEq]; omega)
    (by rw [hm2, hmEq]; omega) hpPref (by rw [htEq]; exact httLt) htEq ht1
    ⟨by rw [hm2]; omega, by rw [hpkP2L, hm2, hmEq]; omega, by rw [hpG0, hm2]; simp⟩
    (Or.inl (by decide))
  have hpost := int_eval_push_post (tmon' := pkM) (tcoef' := pkC) hhL hpL hpkP2L htmL
    (by rw [hpkM]; simp [htmL]) htcL (by rw [hpkC]; simp [htcL]) hbpL hwf hideal hspLt
    (by rw [hm2, hmEq]; omega) (by rw [hm2, hmEq]; omega) hpPref (by rw [ht1, htEq]; omega)
    (by rw [ht1, htEq]; omega)
    (by rw [hpkM, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    (by rw [hpkC, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    (by rw [hpkM, hpkC]; exact htcV') (by rw [ht1]; simp) (Or.inl rfl)
    (fun _ _ h => absurd h (by decide)) hpkH6
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, fun {α} _ ctx => ?_⟩
  rw [hpost.2.2.2.2.2 ctx, (rpnStepK_op01 ctx w _).1 hop0]; congr 1
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hpkM, hpkC,
    int_polySlice_one_set (by rw [htmL, htEq]; omega) (by rw [htcL, htEq]; omega)]
  have hc3 : coefVal bnPool 3#64 = 1 := by unfold coefVal; rfl
  simp only [polyDenB, hc3, AddCommMonoid.add_zero]
  rw [Ring.zsmul_eq_intCast_mul, Ring.intCast_one, Semiring.one_mul]
  exact monWordsDen_single_var ctx pkP2 mtop.toNat (w >>> 8#64).toNat hargLt hpG0
    (by rw [hpkP2L, hmEq]; omega)
    (by
      rw [hpkP2, bv64_getD_set_self _ _ _ (by rw [List.length_set, hpL, hmEq]; omega),
      BitVec.ofNat_toNat]; rfl)

private theorem int_eval_op1z_finish {unit : Nat}
    {hdr pool tmon tcoef bnPool pkH4 : List (BitVec 64)} {ttop w : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 3 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool) (hop1 : (w &&& 255#64).toNat = 1)
    (hcw : w.sshiftRight 8 = 0#64) (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (htEq : ttop = hdr.getD 1 0#64)
    (hpkH4 : pkH4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat) ttop).set
      (128 + (hdr.getD 2 0#64).toNat) 0#64).set (192 + (hdr.getD 2 0#64).toNat) 0#64).set
      2 (hdr.getD 2 0#64 + 1#64)) :
    IntStateWf unit pkH4 pool tmon tcoef bnPool ∧ IntIdealSound pkH4 pool tmon tcoef bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool pkH4 pool tmon tcoef bnPool ∧
    (pkH4.getD 4 0#64 = hdr.getD 4 0#64 ∧ ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkList ctx pkH4 pool tmon tcoef bnPool (pkH4.getD 2 0#64).toNat =
        rpnStepK ctx w.toNat
          (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat)) := by
  have hpost := int_eval_push_post (mtop' := hdr.getD 0 0#64) (ttop' := hdr.getD 1 0#64)
    (hdr' := pkH4) (base' := ttop) (len' := 0#64) (id' := 0#64) hhL hpL hpL htmL htmL htcL htcL
    hbpL hwf hideal hspLt (Nat.le_refl _) hwf.2.1 rfl (Nat.le_refl _) hwf.2.2.2.2.2.1 rfl rfl
    hwf.2.2.2.2.2.2.2.2.2.1 (by rw [htEq]; simp) (Or.inl rfl) (fun _ _ h => absurd h (by decide))
    (by rw [hdr_set_noop hdr 0 (by omega), hdr_set_noop hdr 1 (by omega), hpkH4])
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, fun {α} _ ctx => ?_⟩
  rw [hpost.2.2.2.2.2 ctx, (rpnStepK_op01 ctx w _).2 hop1, hcw]
  simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, show (0#64 : BitVec 64).toInt = 0 from rfl,
    polySlice_zero, polyDenB, Ring.intCast_zero]

private theorem int_eval_op1nz_finish {unit : Nat}
    {hdr pool tmon tcoef bnPool pkM pkC pkH5 : List (BitVec 64)} {ttop w : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 3 * unit) (htmL : tmon.length = unit)
    (htcL : tcoef.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool) (_hu58 : 2048 + 16 * unit < 2 ^ 58)
    (hop1 : (w &&& 255#64).toNat = 1) (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (httLt : (hdr.getD 1 0#64).toNat < unit) (htEq : ttop = hdr.getD 1 0#64)
    (hpkM : pkM = tmon.set ttop.toNat 0#64)
    (hpkC : pkC = tcoef.set ttop.toNat ((w.sshiftRight 8 <<< 1#64) ||| 1#64))
    (hpkH5 : pkH5 = ((((hdr.set 1 (ttop + 1#64)).set (64 + (hdr.getD 2 0#64).toNat) ttop).set
      (128 + (hdr.getD 2 0#64).toNat) 1#64).set (192 + (hdr.getD 2 0#64).toNat) 0#64).set
      2 (hdr.getD 2 0#64 + 1#64)) :
    IntStateWf unit pkH5 pool pkM pkC bnPool ∧ IntIdealSound pkH5 pool pkM pkC bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool pkH5 pool pkM pkC bnPool ∧
    (pkH5.getD 4 0#64 = hdr.getD 4 0#64 ∧ ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkList ctx pkH5 pool pkM pkC bnPool (pkH5.getD 2 0#64).toNat =
        rpnStepK ctx w.toNat
          (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat)) := by
  have ht1 : (ttop + 1#64).toNat = ttop.toNat + 1 := bv64_add1_toNat ttop (by rw [htEq]; omega)
  have htag := (int_denoteInt56K_eq w).2.2 bnPool (hdr.getD 7 0#64).toNat
  have hm1 := hwf.1; have hp0' : (pool.getD 0 0#64).toNat = 0 := by rw [hwf.2.2.1]; rfl
  have htcV' := int_tcV_set_top 0#64 ((w.sshiftRight 8 <<< 1#64) ||| 1#64) htmL htcL hpL hwf
    (Nat.le_refl _) hwf.2.1 rfl (by rw [htEq]; exact httLt) htEq ht1
    ⟨by change 0 < _; omega, by rw [hpL]; exact hwf.2.1,
      by change 0 + 1 + (pool.getD 0 0#64).toNat ≤ _; omega⟩ htag.1
  have hpost := int_eval_push_post (tmon' := pkM) (tcoef' := pkC) (mtop' := hdr.getD 0 0#64)
    (ttop' := ttop + 1#64) (hdr' := pkH5) (base' := ttop) (len' := 1#64) (id' := 0#64)
    hhL hpL hpL htmL (by rw [hpkM]; simp [htmL]) htcL (by rw [hpkC]; simp [htcL]) hbpL hwf hideal
    hspLt (Nat.le_refl _) hwf.2.1 rfl (by rw [ht1, htEq]; omega) (by rw [ht1, htEq]; omega)
    (by rw [hpkM, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    (by rw [hpkC, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    (by rw [hpkM, hpkC]; exact htcV') (by rw [ht1]; simp) (Or.inl rfl)
    (fun _ _ h => absurd h (by decide)) (by rw [hdr_set_noop hdr 0 (by omega), hpkH5])
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, fun {α} _ ctx => ?_⟩
  rw [hpost.2.2.2.2.2 ctx, (rpnStepK_op01 ctx w _).2 hop1]; congr 1
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hpkM, hpkC,
    int_polySlice_one_set (by rw [htmL, htEq]; omega) (by rw [htcL, htEq]; omega),
    polyDenB_const ctx pool bnPool _ hwf.2.2.1, htag.2]

/-! ## 2. `crp_int_eval_step_wp` (`op < 2` and `op >= 2`) -/

private theorem addr_add_c_mul8 (p : BitVec 64) (c : Nat) (x : BitVec 64)
    (hc : c ≤ 256) (hx : x.toNat < 64) :
    p + (BitVec.ofNat 64 c + x) * 8 = p + BitVec.ofNat 64 (8 * (c + x.toNat)) := by
  have hadd : (BitVec.ofNat 64 c + x).toNat = c + x.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_of_le_of_lt hc hx) (by decide))]
  exact Common.addr_mul8 p _ _ hadd

private theorem eval_step_op01_wp (Γ : Env) (work unit w allow_cert : BitVec 64)
    (mem : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hopLt2 : (w &&& 255#64).toNat < 2)
    (hspec : intEvalStepSpec (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_int_eval_step_body (work, unit, w, allow_cert, ()) mem Q X := by
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mem hm
      (fun h => absurd rfl h)
  have hspE := intWorkMem_split_hptc hm
  have hhL := hspE.1; have hpL := hspE.2.1; have htmL := hspE.2.2.1
  have htcL := hspE.2.2.2.1; have hbpL := hspE.2.2.2.2.1; have hu58 := hspE.2.2.2.2.2.2.1
  rcases hspE.2.2.2.2.2.2.2 with ⟨Rrest, hsep, hre⟩
  clear hspE
  unfold Func.wp crp_int_eval_step_body
  dsimp only [op1, op2]
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add (wp_step_mul_i64
    (wp_step_and_i64 (wp_step_lshr_i64 (wp_jnz_eq (fun hcOp0 => ?_) fun hcOpNe0 => ?_)))))))
  · -- op == 0 (`PUSH_VAR`)
    have hop0 : (w &&& 255#64).toNat = 0 := by
      dsimp only [Arg.val] at hcOp0
      change (w &&& 255).toNat = 0; rw [hcOp0]; rfl
    clear hcOp0 hopLt2
    refine wp_jnz_uge (fun _ => hfail) fun hargLt => ?_
    frecipe eval_load_hdr 2 (sep4_1 hsep)
    frecipe eval_load_hdr 0 (sep4_1 hsep)
    frecipe eval_load_hdr 1 (sep4_1 hsep)
    refine wp_jnz_uge (fun _ => hfail) fun hspLt' => ?_
    refine wp_step_add_i64 (wp_jnz_ugt (fun _ => hfail) fun hcM => ?_)
    refine wp_jnz_uge (fun _ => hfail) fun httLt' => ?_
    have hmEq : hdr[0]'(hhL ▸ by decide) = hdr.getD 0 0#64 :=
      bv64_getElem_getD0 hdr (hhL ▸ by decide) rfl
    have htEq : hdr[1]'(hhL ▸ by decide) = hdr.getD 1 0#64 :=
      bv64_getElem_getD0 hdr (hhL ▸ by decide) rfl
    have hsEq : hdr[2]'(hhL ▸ by decide) = hdr.getD 2 0#64 :=
      bv64_getElem_getD0 hdr (hhL ▸ by decide) rfl
    have hspLt : (hdr.getD 2 0#64).toNat < 64 := hsEq ▸ hspLt'
    have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := htEq ▸ httLt'
    have hmtopFit' : (hdr[0]'(hhL ▸ by decide)).toNat + 2 ≤ 3 * unit.toNat := by
      have h3u : (3 * unit).toNat = 3 * unit.toNat := by
        rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt
            (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 16))
              (Nat.le_add_left _ 2048)) hu58) (by decide))]
      have hm2 : (hdr[0]'(hhL ▸ by decide) + 2).toNat =
          (hdr[0]'(hhL ▸ by decide)).toNat + 2 := by
        have hmLe : (hdr[0]'(hhL ▸ by decide)).toNat ≤ 3 * unit.toNat :=
          hmEq.symm ▸ hwf.2.1
        rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right
            (Nat.lt_of_le_of_lt hmLe (Nat.lt_of_le_of_lt
              (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 16))
                (Nat.le_add_left _ 2048)) hu58)) 2) (by decide))]
      dsimp only [Arg.val] at hcM
      rwa [h3u, hm2] at hcM
    have hmtopFit : (hdr.getD 0 0#64).toNat + 2 ≤ 3 * unit.toNat := hmEq ▸ hmtopFit'
    have hm1eq : (hdr[0]'(hhL ▸ by decide) + 1).toNat =
        (hdr[0]'(hhL ▸ by decide)).toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hmtopFit')
          (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 16))
            (Nat.le_add_left _ 2048)) hu58)) (by decide))]
    refine wp_mul_add (wp_store_array64 (addr_mul8_var (intPtrPool work) _)
      (hpL ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hmtopFit')
      (sep4_2 hsep) fun m1 hm1 => ?_)
    refine wp_add_mul_add (wp_step_shl_i64 (wp_step_or_i64
      (wp_store_array64 (Common.addr_mul8 (intPtrPool work) _ _ hm1eq)
        (set_lt (hpL ▸ hmtopFit')) hm1 fun m2 hm2 => ?_)))
    refine wp_mul_add (wp_store_array64 (addr_mul8_var (intPtrTmon work unit) _)
      (htmL ▸ httLt') (sep4_3 (sep4_2_back hm2)) fun m3 hm3 => ?_)
    refine wp_mul_add (wp_store_array64 (addr_mul8_var (intPtrTcoef work unit) _)
      (htcL ▸ httLt') (sep4_4 (sep4_3_back hm3)) fun m4 hm4 => ?_)
    have hh0 : 0 < hdr.length := hhL ▸ by decide
    have hh1 : 1 < hdr.length := hhL ▸ by decide
    have hh2 : 2 < hdr.length := hhL ▸ by decide
    have hhB : 64 + (hdr[2]'hh2).toNat < hdr.length :=
      hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspLt' 64) (by decide)
    have hhLv : 128 + (hdr[2]'hh2).toNat < hdr.length :=
      hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspLt' 128) (by decide)
    have hhI : 192 + (hdr[2]'hh2).toNat < hdr.length :=
      hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspLt' 192) (by decide)
    frecipe eval_store_hdr_inc 0 hh0 (sep4_1 (sep4_4_back hm4)) m5 hm5
    frecipe eval_store_hdr_inc 1 (set_lt hh1) hm5 m6 hm6
    frecipe eval_store_slot 64 (set_lt (set_lt hhB)) hm6 m7 hm7
    frecipe eval_store_slot 128 (set_lt (set_lt (set_lt hhLv))) hm7 m8 hm8
    frecipe eval_store_slot 192 (set_lt (set_lt (set_lt (set_lt hhI)))) hm8 m9 hm9
    frecipe eval_store_hdr_inc 2 (set_lt (set_lt (set_lt (set_lt (set_lt hh2))))) hm9 mF hmF
    dsimp only [Arg.val] at hmF
    have hpkH6 : ((((((hdr.set 0 (hdr[0]'hh0 + 2)).set 1 (hdr[1]'hh1 + 1)).set
        (64 + (hdr[2]'hh2).toNat) (hdr[1]'hh1)).set
        (128 + (hdr[2]'hh2).toNat) 1).set (192 + (hdr[2]'hh2).toNat) 0).set
        2 (hdr[2]'hh2 + 1)) =
        (((((hdr.set 0 (hdr[0]'hh0 + 2#64)).set 1 (hdr[1]'hh1 + 1#64)).set
          (64 + (hdr.getD 2 0#64).toNat) (hdr[1]'hh1)).set
          (128 + (hdr.getD 2 0#64).toNat) 1#64).set
          (192 + (hdr.getD 2 0#64).toNat) 0#64).set
          2 (hdr.getD 2 0#64 + 1#64) := by
      rw [hsEq]; rfl
    obtain ⟨hwf', hideal', hext', hpost4⟩ := int_eval_op0_finish hhL hpL htmL htcL hbpL
      hwf hideal hu58 hop0 hargLt hspLt hmtopFit httLt hmEq htEq rfl rfl rfl hpkH6
    have hwmF := hre _ _ _ _ mF
      (len_set (len_set (len_set (len_set (len_set (len_set hhL))))))
      (len_set (len_set hpL)) (len_set htmL) (len_set htcL) (sep4_1_back hmF)
    exact hQ 1#64 _ _ _ _ tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mF hwmF
      fun _ => ⟨hwf', hideal', hext', fun _ => hpost4⟩
  · -- op != 0 -> op == 1 (`PUSH_INT64`)
    have hopNe0 : (w &&& 255#64).toNat ≠ 0 := by
      dsimp only [Arg.val] at hcOpNe0
      intro hz; exact hcOpNe0 (BitVec.eq_of_toNat_eq hz)
    have hop1 : (w &&& 255#64).toNat = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ hopLt2) (Nat.pos_of_ne_zero hopNe0)
    clear hcOpNe0 hopNe0 hopLt2
    refine wp_jnz_eq (fun _ => ?_) fun hcOpNe1 => by
      dsimp only [Arg.val] at hcOpNe1
      exact absurd (BitVec.eq_of_toNat_eq hop1) hcOpNe1
    have hh1 : 1 < hdr.length := hhL ▸ by decide
    have hh2 : 2 < hdr.length := hhL ▸ by decide
    frecipe eval_load_hdr 2 (sep4_1 hsep)
    frecipe eval_load_hdr 1 (sep4_1 hsep)
    refine wp_jnz_uge (fun _ => hfail) fun hspLt' => ?_
    refine wp_jnz_uge (fun _ => hfail) fun httLt' => ?_
    have htEq : hdr[1]'hh1 = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr hh1 rfl
    have hsEq : hdr[2]'hh2 = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr hh2 rfl
    have hspLt : (hdr.getD 2 0#64).toNat < 64 := hsEq ▸ hspLt'
    have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := htEq ▸ httLt'
    have hhB : 64 + (hdr[2]'hh2).toNat < hdr.length :=
      hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspLt' 64) (by decide)
    have hhLv : 128 + (hdr[2]'hh2).toNat < hdr.length :=
      hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspLt' 128) (by decide)
    have hhI : 192 + (hdr[2]'hh2).toNat < hdr.length :=
      hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspLt' 192) (by decide)
    refine wp_step_sext32_64 (wp_step_ashr_i64 (wp_step_sext32_64
      (wp_jnz_eq (fun hcSv0 => ?_) fun _ => ?_)))
    · -- sv == 0
      frecipe eval_store_slot 64 hhB (sep4_1 hsep) m1 hm1
      frecipe eval_store_slot 128 (set_lt hhLv) hm1 m2 hm2
      frecipe eval_store_slot 192 (set_lt (set_lt hhI)) hm2 m3 hm3
      frecipe eval_store_hdr_inc 2 (set_lt (set_lt (set_lt hh2))) hm3 mF hmF
      dsimp only [Arg.val] at hcSv0 hmF
      have hpkH4 : ((((hdr.set (64 + (hdr[2]'hh2).toNat) (hdr[1]'hh1)).set
          (128 + (hdr[2]'hh2).toNat) 0).set (192 + (hdr[2]'hh2).toNat) 0).set
          2 (hdr[2]'hh2 + 1)) =
          (((hdr.set (64 + (hdr.getD 2 0#64).toNat) (hdr.getD 1 0#64)).set
            (128 + (hdr.getD 2 0#64).toNat) 0#64).set
            (192 + (hdr.getD 2 0#64).toNat) 0#64).set
            2 (hdr.getD 2 0#64 + 1#64) := by
        rw [hsEq, htEq]; rfl
      obtain ⟨hwf', hideal', hext', hpost4⟩ := int_eval_op1z_finish hhL hpL htmL htcL hbpL
        hwf hideal hop1 hcSv0 hspLt rfl hpkH4
      have hwmF := hre _ pool tmon tcoef mF
        (len_set (len_set (len_set (len_set hhL))))
        hpL htmL htcL (sep4_1_back hmF)
      exact hQ 1#64 _ pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mF hwmF
        fun _ => ⟨hwf', hideal', hext', fun _ => hpost4⟩
    · -- sv != 0
      refine wp_mul_add (wp_store_array64 (addr_mul8_var (intPtrTmon work unit) _)
        (htmL ▸ httLt') (sep4_3 hsep) fun m1 hm1 => ?_)
      refine wp_mul_add (wp_step_shl_i64 (wp_step_or_i64
        (wp_store_array64 (addr_mul8_var (intPtrTcoef work unit) _)
          (htcL ▸ httLt') (sep4_4 (sep4_3_back hm1)) fun m2 hm2 => ?_)))
      frecipe eval_store_hdr_inc 1 hh1 (sep4_1 (sep4_4_back hm2)) m3 hm3
      frecipe eval_store_slot 64 (set_lt hhB) hm3 m4 hm4
      frecipe eval_store_slot 128 (set_lt (set_lt hhLv)) hm4 m5 hm5
      frecipe eval_store_slot 192 (set_lt (set_lt (set_lt hhI))) hm5 m6 hm6
      frecipe eval_store_hdr_inc 2 (set_lt (set_lt (set_lt (set_lt hh2)))) hm6 mF hmF
      dsimp only [Arg.val] at hmF
      have hpkH5 : (((((hdr.set 1 (hdr[1]'hh1 + 1)).set
          (64 + (hdr[2]'hh2).toNat) (hdr[1]'hh1)).set
          (128 + (hdr[2]'hh2).toNat) 1).set (192 + (hdr[2]'hh2).toNat) 0).set
          2 (hdr[2]'hh2 + 1)) =
          ((((hdr.set 1 (hdr.getD 1 0#64 + 1#64)).set
            (64 + (hdr.getD 2 0#64).toNat) (hdr.getD 1 0#64)).set
            (128 + (hdr.getD 2 0#64).toNat) 1#64).set
            (192 + (hdr.getD 2 0#64).toNat) 0#64).set
            2 (hdr.getD 2 0#64 + 1#64) := by
        rw [hsEq, htEq]; rfl
      have hpkM : tmon.set (hdr[1]'hh1).toNat 0 = tmon.set (hdr.getD 1 0#64).toNat 0#64 := by
        rw [htEq]; rfl
      have hpkC : tcoef.set (hdr[1]'hh1).toNat
          ((w.sshiftRight (((8 : BitVec 32).signExtend 64).toNat % 64)) <<<
            (((1 : BitVec 64).toNat) % 64) ||| 1) =
          tcoef.set (hdr.getD 1 0#64).toNat ((w.sshiftRight 8 <<< 1#64) ||| 1#64) := by
        rw [htEq]; rfl
      obtain ⟨hwf', hideal', hext', hpost4⟩ := int_eval_op1nz_finish hhL hpL htmL htcL hbpL
        hwf hideal hu58 hop1 hspLt httLt rfl hpkM hpkC hpkH5
      have hwmF := hre _ pool _ _ mF
        (len_set (len_set (len_set (len_set (len_set hhL)))))
        hpL (len_set htmL) (len_set htcL) (sep4_1_back hmF)
      exact hQ 1#64 _ pool _ _ tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mF hwmF
        fun _ => ⟨hwf', hideal', hext', fun _ => hpost4⟩

private theorem func_wp_eval_step_ge2_renameCalls (Γ : Env)
    (work unit w allow_cert : BitVec 64) (mem : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hopGe2 : 2 ≤ (w &&& 255#64).toNat)
    (hwp : Func.wp (fun s => Γ (bv64ToIntSym s)) crp_bv64_eval_step_body
      (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_int_eval_step_body (work, unit, w, allow_cert, ()) mem Q X := by
  have hc0 : decide ((w &&& 255) = 0) = false :=
    decide_eq_false fun h => by
      rw [show (w &&& 255#64) = (w &&& 255) from rfl, h] at hopGe2; simp at hopGe2
  have hc1 : decide ((w &&& 255) = 1) = false :=
    decide_eq_false fun h => by
      rw [show (w &&& 255#64) = (w &&& 255) from rfl, h] at hopGe2; simp at hopGe2
  unfold Func.wp crp_bv64_eval_step_body at hwp
  unfold Func.wp crp_int_eval_step_body
  have htail := (hwp.2 hc0).2 hc1
  exact ⟨fun ht => absurd (hc0.symm.trans ht) Bool.false_ne_true,
    fun _ => ⟨fun ht => absurd (hc1.symm.trans ht) Bool.false_ne_true,
      fun _ => (wp_renameCalls bv64ToIntSym Γ Q X _ mem).mpr htail⟩⟩

private theorem eval_step_ge2_int_wp (Γ : Env)
    (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec)
    (hNeg : Γ.Has "crp_int_op_neg" intOpNegSpec)
    (hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec)
    (hPow : Γ.Has "crp_int_op_pow" intOpPowSpec)
    (work unit w allow_cert : BitVec 64) (mem : Mem 64)
    (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hopGe2 : 2 ≤ (w &&& 255#64).toNat)
    (hspec : intEvalStepSpec (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_int_eval_step_body (work, unit, w, allow_cert, ()) mem Q X := by
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, hQ⟩
  refine func_wp_eval_step_ge2_renameCalls Γ work unit w allow_cert mem Q X hopGe2 ?_
  refine intRpnKit.eval_step_ge2_wp (fun s => Γ (bv64ToIntSym s)) (int_has_opAddSub hAdd)
    (int_has_opNeg hNeg) (int_has_mulSlices hMul) (int_has_opPow hPow)
    work unit w allow_cert mem Q X hopGe2
    ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩, R,
      hm, hwf, (intRpnKit_ideal_iff _ _).mpr hideal,
      fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
          st'.ix st'.ix2 st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', hrpn⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mp hideal', hext', fun h0 =>
    ⟨(hrpn h0).1, fun {α : Type} [inst : CommRing α] ctx => by
      have h := (hrpn h0).2 ⟨α, inst⟩ ctx
      rwa [intRpnKit_stkList_eq, intRpnKit_stkList_eq] at h⟩⟩

/-- `crp_int_eval_step` satisfies `intEvalStepSpec`. -/
public theorem crp_int_eval_step_wp (Γ : Env)
    (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec)
    (hNeg : Γ.Has "crp_int_op_neg" intOpNegSpec)
    (hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec)
    (hPow : Γ.Has "crp_int_op_pow" intOpPowSpec) :
    ∀ xs m Q X, intEvalStepSpec xs m Q X → Func.wp Γ crp_int_eval_step_body xs m Q X := by
  rintro ⟨work, unit, w, allow_cert, ⟨⟩⟩ mem Q X hspec
  by_cases h2 : (w &&& 255#64).toNat < 2
  · exact eval_step_op01_wp Γ work unit w allow_cert mem Q X h2 hspec
  · exact eval_step_ge2_int_wp Γ hAdd hNeg hMul hPow work unit w allow_cert mem Q X
      (by omega) hspec

/-! ## 3. `crp_int_eval_rpn_wp` & `crp_int_load_hyps_wp` -/

/-- `crp_int_eval_rpn` satisfies `intEvalRpnSpec`. -/
public theorem crp_int_eval_rpn_wp (Γ : Env)
    (hStep : Γ.Has "crp_int_eval_step" intEvalStepSpec) :
    ∀ xs m Q X, intEvalRpnSpec xs m Q X → Func.wp Γ crp_int_eval_rpn_body xs m Q X := by
  rintro ⟨work, unit, code, len, allow_cert, ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    cs, R, hs⟩
  rcases hs with ⟨hm, hlenLe, hcsLt, hwf, hideal, hQ⟩
  refine func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_eval_rpn_body crp_int_eval_rpn_body
    (work, unit, code, len, allow_cert, ()) mem Q X rfl ?_
  refine intRpnKit.eval_rpn_wp (fun s => Γ (bv64ToIntSym s)) (int_has_evalStep hStep)
    (work, unit, code, len, allow_cert, ()) mem Q X
    ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩, cs, R, hm,
      hlenLe, hcsLt, hwf, (intRpnKit_ideal_iff _ _).mpr hideal,
      fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
          st'.ix st'.ix2 st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', hrpn⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mp hideal', hext', fun h0 =>
    ⟨(hrpn h0).1, fun {α : Type} [inst : CommRing α] ctx => by
      have h := (hrpn h0).2 ⟨α, inst⟩ ctx
      rwa [intRpnKit_stkList_eq, intRpnKit_stkList_eq] at h⟩⟩

/-- `crp_int_load_hyps` satisfies `intLoadHypsSpec`. -/
public theorem crp_int_load_hyps_wp (Γ : Env)
    (hEval : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec) :
    ∀ xs m Q X, intLoadHypsSpec xs m Q X → Func.wp Γ crp_int_load_hyps_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, m, ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    ps, R, hs⟩
  rcases hs with ⟨hm, hpsL, hps58, hps2, hm256, hsp0, hnh0, hns0, hwf, hideal, hQ⟩
  refine func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_load_hyps_body crp_int_load_hyps_body
    (prob, pwords, work, unit, m, ()) mem Q X rfl ?_
  refine intRpnKit.load_hyps_wp (fun s => Γ (bv64ToIntSym s)) (int_has_evalRpn hEval)
    (prob, pwords, work, unit, m, ()) mem Q X
    ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩, ps, R,
      hm, hpsL, hps58, hps2, hm256, hsp0, hnh0, hns0, hwf, (intRpnKit_ideal_iff _ _).mpr hideal,
      fun pos hdr' st' m' hm' hpost =>
        hQ pos hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon
          st'.tmpCoef st'.ix st'.ix2 st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm' fun hpos => ?_⟩
  obtain ⟨hpLe, hwf', hideal', h2, h3, hskip, hhyps⟩ := hpost hpos
  exact ⟨hpLe, hwf', (intRpnKit_ideal_iff _ _).mp hideal', h2, h3, hskip,
    fun {α : Type} [inst : CommRing α] ctx hh h hlt => hhyps ⟨α, inst⟩ ctx hh h hlt⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
