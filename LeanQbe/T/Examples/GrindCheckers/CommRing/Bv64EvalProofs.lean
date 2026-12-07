/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64MulProofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.Bv64EvalProofs`: Profile A RPN Evaluator & Hypothesis Loader WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_bv64_eval_step_wp`
* `crp_bv64_eval_rpn_wp`
* `crp_bv64_load_hyps_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. `bv64StkList` & Pure Postcondition Helpers -/

public theorem bv64StkList_ext {unit : Nat}
    {hdr pool tmon tcoef hdr' pool' tmon' tcoef' : List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hpL : pool.length = 2 * unit) (hpL' : pool'.length = 2 * unit)
    (htmL : tmon.length = unit) (htmL' : tmon'.length = unit)
    (htcL : tcoef.length = unit) (htcL' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef')
    (ctx : Context (BitVec 64)) :
    ∀ k ≤ (hdr.getD 2 0#64).toNat,
      (∀ s < k,
        hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64) →
      bv64StkList ctx hdr' pool' tmon' tcoef' k = bv64StkList ctx hdr pool tmon tcoef k
  | 0, _, _ => rfl
  | k + 1, hk, hstk => by
    simp only [bv64StkList]
    have htop := hstk k (Nat.lt_succ_self k)
    have hhd := bv64Extends_stkDen hwf hpL hpL' htmL htmL' htcL htcL' hext hwf'
      (by omega : k < (hdr.getD 2 0#64).toNat) htop.1 htop.2 ctx
    have htl := bv64StkList_ext hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' ctx k (by omega)
      (fun s hs => hstk s (Nat.lt_succ_of_lt hs))
    rw [hhd, htl]

public theorem bv64_land_255 (w : BitVec 64) : (w &&& 255#64).toNat = Nat.land w.toNat 255 := by
  rw [BitVec.toNat_and]; rfl

public theorem bv64_ushr_8 (w : BitVec 64) : (w >>> 8#64).toNat = Nat.shiftRight w.toNat 8 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]; rfl

public theorem rpnStepK_op (ctx : Context (BitVec 64)) (w : BitVec 64) (stk : List (BitVec 64)) :
    let op := (w &&& 255#64).toNat
    let arg := (w >>> 8#64).toNat
    (op = 0 → rpnStepK ctx w.toNat stk = ctx.get arg :: stk) ∧
    (op = 1 → rpnStepK ctx w.toNat stk = w.sshiftRight 8 :: stk) ∧
    (op = 2 → ∀ b a t, stk = b :: a :: t → rpnStepK ctx w.toNat stk = (a + b) :: t) ∧
    (op = 3 → ∀ b a t, stk = b :: a :: t → rpnStepK ctx w.toNat stk = (a - b) :: t) ∧
    (op = 4 → ∀ a t, stk = a :: t → rpnStepK ctx w.toNat stk = (-a) :: t) ∧
    (op = 5 → ∀ b a t, stk = b :: a :: t → rpnStepK ctx w.toNat stk = (a * b) :: t) ∧
    (op = 6 → ∀ a t, stk = a :: t → rpnStepK ctx w.toNat stk = (a ^ arg) :: t) := by
  have hland := bv64_land_255 w
  have hushr := bv64_ushr_8 w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; unfold rpnStepK; rw [← hland, h, ← hushr]; rfl
  · intro h; unfold rpnStepK; rw [← hland, h, ← bv64_denoteInt56K_eq_sshiftRight w]; rfl
  · intro h b a t hstk; subst hstk; unfold rpnStepK; rw [← hland, h]; rfl
  · intro h b a t hstk; subst hstk; unfold rpnStepK; rw [← hland, h]; rfl
  · intro h a t hstk; subst hstk; unfold rpnStepK; rw [← hland, h]; rfl
  · intro h b a t hstk; subst hstk; unfold rpnStepK; rw [← hland, h]; rfl
  · intro h a t hstk; subst hstk; unfold rpnStepK; rw [← hland, h, ← hushr]; rfl

private theorem bv64_eval_push_post {unit : Nat}
    {hdr pool tmon tcoef pool' tmon' tcoef' hdr' : List (BitVec 64)}
    {mtop' ttop' base' len' id' : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit) (hpL' : pool'.length = 2 * unit)
    (htmL : tmon.length = unit) (htmL' : tmon'.length = unit)
    (htcL : tcoef.length = unit) (htcL' : tcoef'.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ mtop'.toNat) (hmU : mtop'.toNat ≤ 2 * unit)
    (hpPref : pool'.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (htLe : (hdr.getD 1 0#64).toNat ≤ ttop'.toNat) (htU : ttop'.toNat ≤ unit)
    (htmPref : tmon'.take (hdr.getD 1 0#64).toNat = tmon.take (hdr.getD 1 0#64).toNat)
    (htcPref : tcoef'.take (hdr.getD 1 0#64).toNat = tcoef.take (hdr.getD 1 0#64).toNat)
    (hmV' : ∀ k < ttop'.toNat, MonValid pool' mtop'.toNat (tmon'.getD k 0#64).toNat)
    (hbnd' : base'.toNat + len'.toNat ≤ ttop'.toNat)
    (hid01 : id' = 0#64 ∨ id' = 1#64)
    (hidSound : ∀ ctx : Context (BitVec 64),
      (∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64) →
      id' = 1#64 → polyDenA ctx pool' (polySlice tmon' tcoef' base'.toNat len'.toNat) = 0#64)
    (hhdr' : hdr' = (((((hdr.set 0 mtop').set 1 ttop').set (64 + (hdr.getD 2 0#64).toNat) base').set
      (128 + (hdr.getD 2 0#64).toNat) len').set (192 + (hdr.getD 2 0#64).toNat) id').set
      2 (hdr.getD 2 0#64 + 1#64)) :
    Bv64StateWf unit hdr' pool' tmon' tcoef' ∧
    Bv64IdealSound hdr' pool' tmon' tcoef' ∧
    Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef' ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (hdr'.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat + 1 ∧
    (∀ ctx : Context (BitVec 64),
      bv64StkList ctx hdr' pool' tmon' tcoef' (hdr'.getD 2 0#64).toNat =
        polyDenA ctx pool' (polySlice tmon' tcoef' base'.toNat len'.toNat) ::
          bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat) := by
  let sp := (hdr.getD 2 0#64).toNat
  have hsp1 : (hdr.getD 2 0#64 + 1#64).toNat = sp + 1 := bv64_add1_toNat _ (by omega)
  have hg2 : hdr'.getD 2 0#64 = hdr.getD 2 0#64 + 1#64 := by
    rw [hhdr', bv64_getD_set_self _ _ _ (by simp only [List.length_set, hhL]; omega)]
  have hg0 : hdr'.getD 0 0#64 = mtop' := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
  have hg1 : hdr'.getD 1 0#64 = ttop' := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by rw [List.length_set, hhL]; omega)]
  have hgB : hdr'.getD (64 + sp) 0#64 = base' := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp only [List.length_set, hhL]; omega)]
  have hgL : hdr'.getD (128 + sp) 0#64 = len' := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp only [List.length_set, hhL]; omega)]
  have hgI : hdr'.getD (192 + sp) 0#64 = id' := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp only [List.length_set, hhL]; omega)]
  have hgOth : ∀ u, u ≠ 0 → u ≠ 1 → u ≠ 2 → u ≠ 64 + sp → u ≠ 128 + sp → u ≠ 192 + sp →
      hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u h0 h1 h2 hB hL hI => by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
  have hp0' : pool'.getD 0 0#64 = 0#64 := by
    rw [list_getD_prefix 0#64 hpPref (by exact hwf.1) (by have := hwf.2.1; omega) (by omega)]
    exact hwf.2.2.1
  have hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef' := by
    refine ⟨by rw [hg0]; have := hwf.1; omega, by rw [hg0]; exact hmU, hp0',
      by rw [hg1]; exact htU, by rw [hg2, hsp1]; omega,
      by rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
         exact hwf.2.2.2.2.2.1,
      by rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
         exact hwf.2.2.2.2.2.2.1,
      fun k hk => by rw [hg0]; rw [hg1] at hk; exact hmV' k hk,
      fun s hs => by
        rw [hg2, hsp1] at hs; rw [hg1]
        by_cases hlt : s < sp
        · rw [hgOth (64 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            hgOth (128 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            hgOth (192 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
          have hss := hwf.2.2.2.2.2.2.2.2.1 s hlt; exact ⟨by omega, hss.2⟩
        · have hse : s = sp := by omega
          subst hse; rw [hgB, hgL, hgI]; exact ⟨hbnd', hid01⟩,
      fun h hh => by
        rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hh
        rw [hgOth (256 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hgOth (512 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hg1]
        have := hwf.2.2.2.2.2.2.2.2.2.1 h hh; omega,
      fun t ht => by
        rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at ht
        rw [hgOth (768 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hgOth (1280 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hg1]
        have := hwf.2.2.2.2.2.2.2.2.2.2 t ht; omega⟩
  have hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef' :=
    ⟨by rw [hg0]; exact hmLe, by rw [hg1]; exact htLe, hpPref, htmPref, htcPref,
      hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      by rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
         exact Nat.le_refl _,
      fun h _ => ⟨hgOth (256 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hgOth (512 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
      fun t _ => ⟨hgOth (768 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hgOth (1280 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩⟩
  have hideal' : Bv64IdealSound hdr' pool' tmon' tcoef' := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := by
      intro h hh
      rw [← bv64Extends_hypDen hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' hh ctx]
      exact hhyps h (by
          rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact hh)
    have hb := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2, hsp1] at hs
      by_cases hlt : s < sp
      · rw [hgOth (192 + s) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)] at hid
        rw [bv64Extends_stkDen hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' hlt
          (hgOth (64 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (hgOth (128 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ctx]
        exact hb.1 s hlt hid
      · have hse : s = sp := by omega
        subst hse; rw [hgI] at hid
        unfold bv64StkDen; rw [hgB, hgL]; exact hidSound ctx hhyps0 hid
    · rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at ht
      rw [bv64Extends_stepDen hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' ht ctx]
      exact hb.2 t ht
  refine ⟨hwf', hideal', hext,
    hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    by rw [hg2, hsp1], fun ctx => ?_⟩
  rw [hg2, hsp1]
  simp only [bv64StkList]
  congr 1
  · unfold bv64StkDen; rw [hgB, hgL]
  · exact bv64StkList_ext hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' ctx sp (Nat.le_refl _)
      fun s hs => ⟨hgOth (64 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hgOth (128 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

private theorem bv64_eval_op5_post {unit : Nat}
    {hdr pool tmon tcoef hdr1 pool1 tm1 tc1 hdr' : List (BitVec 64)} {aid bid : BitVec 64}
    (hh1L : hdr1.length = 2048) (hpL : pool.length = 2 * unit) (hp1L : pool1.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hwf1 : Bv64StateWf unit hdr1 pool1 tm1 tc1) (hideal1 : Bv64IdealSound hdr1 pool1 tm1 tc1)
    (hext1 : Bv64Extends hdr pool tmon tcoef hdr1 pool1 tm1 tc1)
    (hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat)
    (hspEq1 : hdr1.getD 2 0#64 = hdr.getD 2 0#64)
    (hnsEq1 : hdr1.getD 4 0#64 = hdr.getD 4 0#64)
    (hstk1 : ∀ s < (hdr.getD 2 0#64).toNat,
      hdr1.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr1.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr1.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64)
    (h56 : (hdr1.getD 5 0#64).toNat + (hdr1.getD 6 0#64).toNat ≤ (hdr1.getD 1 0#64).toNat)
    (haid : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (hbid : bid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (hden : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm1 tc1 (hdr1.getD 5 0#64).toNat (hdr1.getD 6 0#64).toNat) =
        bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) *
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1))
    (hhdr' : hdr' = (((hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
        (64 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 5 0#64)).set
        (128 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 6 0#64)).set
        (192 + ((hdr.getD 2 0#64).toNat - 2)) (aid ||| bid)) :
    Bv64StateWf unit hdr' pool1 tm1 tc1 ∧
    Bv64IdealSound hdr' pool1 tm1 tc1 ∧
    Bv64Extends hdr pool tmon tcoef hdr' pool1 tm1 tc1 ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ ctx : Context (BitVec 64),
      bv64StkList ctx hdr' pool1 tm1 tc1 (hdr'.getD 2 0#64).toNat =
        (bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) *
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) ::
          bv64StkList ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2)) := by
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
  let sp2 := (hdr.getD 2 0#64).toNat - 2
  have hspSub : (hdr.getD 2 0#64 - 1#64).toNat = sp2 + 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (1#64 : BitVec 64).toNat =
        1 from rfl]; omega)),
      show (1#64 : BitVec 64).toNat = 1 from rfl]; dsimp only [sp2]; omega
  have hg2 : hdr'.getD 2 0#64 = hdr.getD 2 0#64 - 1#64 := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
  have hgB : hdr'.getD (64 + sp2) 0#64 = hdr1.getD 5 0#64 := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by rw [List.length_set, hh1L]; omega)]
  have hgL : hdr'.getD (128 + sp2) 0#64 = hdr1.getD 6 0#64 := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by rw [List.length_set, List.length_set, hh1L]; omega)]
  have hgI : hdr'.getD (192 + sp2) 0#64 = aid ||| bid := by
    rw [hhdr', bv64_getD_set_self _ _ _
      (by rw [List.length_set, List.length_set, List.length_set, hh1L]; omega)]
  have hgOth : ∀ u, u ≠ 2 → u ≠ 64 + sp2 → u ≠ 128 + sp2 → u ≠ 192 + sp2 →
      hdr'.getD u 0#64 = hdr1.getD u 0#64 := fun u h2 hB hL hI => by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
  have ha01 : aid = 0#64 ∨ aid = 1#64 := by
    rw [haid]; exact (hwf.2.2.2.2.2.2.2.2.1 sp2 (by omega)).2
  have hb01 : bid = 0#64 ∨ bid = 1#64 := by
    rw [hbid]; exact (hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1) (by omega)).2
  have hor01 : (aid ||| bid) = 0#64 ∨ (aid ||| bid) = 1#64 := by
    rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> simp
  have hwf' : Bv64StateWf unit hdr' pool1 tm1 tc1 := by
    refine ⟨by rw [hgOth 0 (by omega) (by omega) (by omega) (by omega)]; exact hwf1.1,
      by rw [hgOth 0 (by omega) (by omega) (by omega) (by omega)]; exact hwf1.2.1, hwf1.2.2.1,
      by rw [hgOth 1 (by omega) (by omega) (by omega) (by omega)]; exact hwf1.2.2.2.1,
      by rw [hg2, hspSub]; omega,
      by rw [hgOth 3 (by omega) (by omega) (by omega) (by omega)]; exact hwf1.2.2.2.2.2.1,
      by rw [hgOth 4 (by omega) (by omega) (by omega) (by omega)]; exact hwf1.2.2.2.2.2.2.1,
      fun k hk => by
        rw [hgOth 0 (by omega) (by omega) (by omega) (by omega)]
        rw [hgOth 1 (by omega) (by omega) (by omega) (by omega)] at hk
        exact hwf1.2.2.2.2.2.2.2.1 k hk,
      fun s hs => by
        rw [hg2, hspSub] at hs; rw [hgOth 1 (by omega) (by omega) (by omega) (by omega)]
        by_cases hlt : s < sp2
        · rw [hgOth (64 + s) (by omega) (by omega) (by omega) (by omega),
            hgOth (128 + s) (by omega) (by omega) (by omega) (by omega),
            hgOth (192 + s) (by omega) (by omega) (by omega) (by omega)]
          exact hwf1.2.2.2.2.2.2.2.2.1 s (by rw [hspEq1]; omega)
        · have hse : s = sp2 := by omega
          subst hse; rw [hgB, hgL, hgI]; exact ⟨h56, hor01⟩,
      fun h hh => by
        rw [hgOth 3 (by omega) (by omega) (by omega) (by omega)] at hh
        rw [hgOth (256 + h) (by omega) (by omega) (by omega) (by omega),
          hgOth (512 + h) (by omega) (by omega) (by omega) (by omega),
          hgOth 1 (by omega) (by omega) (by omega) (by omega)]
        exact hwf1.2.2.2.2.2.2.2.2.2.1 h hh,
      fun t ht => by
        rw [hgOth 4 (by omega) (by omega) (by omega) (by omega)] at ht
        rw [hgOth (768 + t) (by omega) (by omega) (by omega) (by omega),
          hgOth (1280 + t) (by omega) (by omega) (by omega) (by omega),
          hgOth 1 (by omega) (by omega) (by omega) (by omega)]
        exact hwf1.2.2.2.2.2.2.2.2.2.2 t ht⟩
  have hext1' : Bv64Extends hdr1 pool1 tm1 tc1 hdr' pool1 tm1 tc1 :=
    ⟨by rw [hgOth 0 (by omega) (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
      by rw [hgOth 1 (by omega) (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
      rfl, rfl, rfl,
      by rw [hgOth 3 (by omega) (by omega) (by omega) (by omega)],
      by rw [hgOth 4 (by omega) (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
      fun h _ => ⟨hgOth (256 + h) (by omega) (by omega) (by omega) (by omega),
        hgOth (512 + h) (by omega) (by omega) (by omega) (by omega)⟩,
      fun t _ => ⟨hgOth (768 + t) (by omega) (by omega) (by omega) (by omega),
        hgOth (1280 + t) (by omega) (by omega) (by omega) (by omega)⟩⟩
  have hext := bv64Extends_trans hext1 hext1'
  have hideal' : Bv64IdealSound hdr' pool1 tm1 tc1 := by
    intro ctx hhyps
    have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, bv64HypDen ctx hdr1 pool1 tm1 tc1 h = 0#64 := by
      intro h hh
      rw [← bv64Extends_hypDen hwf1 hp1L hp1L htm1L htm1L htc1L htc1L hext1' hwf' hh ctx]
      exact hhyps h (by rw [hgOth 3 (by omega) (by omega) (by omega) (by omega)]; exact hh)
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := by
      intro h hh
      rw [← bv64Extends_hypDen hwf hpL hp1L htmL htm1L htcL htc1L hext1 hwf1 hh ctx]
      exact hhyps1 h (by rw [hext1.2.2.2.2.2.1]; exact hh)
    have hb1 := hideal1 ctx hhyps1
    have hb0 := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2, hspSub] at hs
      by_cases hlt : s < sp2
      · rw [hgOth (192 + s) (by omega) (by omega) (by omega) (by omega)] at hid
        rw [bv64Extends_stkDen hwf1 hp1L hp1L htm1L htm1L htc1L htc1L hext1' hwf'
          (by rw [hspEq1]; omega)
          (hgOth (64 + s) (by omega) (by omega) (by omega) (by omega))
          (hgOth (128 + s) (by omega) (by omega) (by omega) (by omega)) ctx]
        exact hb1.1 s (by rw [hspEq1]; omega) hid
      · have hse : s = sp2 := by omega
        subst hse; rw [hgI] at hid
        unfold bv64StkDen; rw [hgB, hgL, hden ctx]
        rcases ha01 with rfl | rfl
        · rcases hb01 with rfl | rfl
          · exact absurd hid (by decide)
          · rw [hb0.1 ((hdr.getD 2 0#64).toNat - 1) (by omega) (by rw [← hbid]), BitVec.mul_zero]
        · rw [hb0.1 sp2 (by omega) (by rw [← haid]), BitVec.zero_mul]
    · rw [hgOth 4 (by omega) (by omega) (by omega) (by omega)] at ht
      rw [bv64Extends_stepDen hwf1 hp1L hp1L htm1L htm1L htc1L htc1L hext1' hwf' ht ctx]
      exact hb1.2 t ht
  refine ⟨hwf', hideal', hext,
    by rw [hgOth 4 (by omega) (by omega) (by omega) (by omega), hnsEq1], fun ctx => ?_⟩
  rw [hg2, hspSub]
  simp only [bv64StkList]
  congr 1
  · unfold bv64StkDen; rw [hgB, hgL]; exact hden ctx
  · exact bv64StkList_ext hwf hpL hp1L htmL htm1L htcL htc1L hext hwf' ctx sp2 (by omega)
      fun s hs => ⟨by
          rw [hgOth (64 + s) (by omega) (by omega) (by omega) (by omega),
          (hstk1 s (by omega)).1],
        by
          rw [hgOth (128 + s) (by omega) (by omega) (by omega) (by omega),
          (hstk1 s (by omega)).2.1]⟩

private theorem bv64_eval_op9_post {unit : Nat}
    {hdr pool tmon tcoef hdr' : List (BitVec 64)}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat) (hnsLt : (hdr.getD 4 0#64).toNat < 512)
    (hid1 : hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 = 1#64)
    (hhdr' : hdr' = (((hdr.set (768 + (hdr.getD 4 0#64).toNat)
        (hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
        (1280 + (hdr.getD 4 0#64).toNat)
        (hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
        4 (hdr.getD 4 0#64 + 1#64)).set 2 (hdr.getD 2 0#64 - 1#64)) :
    Bv64StateWf unit hdr' pool tmon tcoef ∧
    Bv64IdealSound hdr' pool tmon tcoef ∧
    Bv64Extends hdr pool tmon tcoef hdr' pool tmon tcoef := by
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
  have hnhLe : (hdr.getD 3 0#64).toNat ≤ 256 := hwf.2.2.2.2.2.1
  let sp := (hdr.getD 2 0#64).toNat
  let ns := (hdr.getD 4 0#64).toNat
  have hns1 : (hdr.getD 4 0#64 + 1#64).toNat = ns + 1 := bv64_add1_toNat _ (by omega)
  have hspSub : (hdr.getD 2 0#64 - 1#64).toNat = sp - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (1#64 : BitVec 64).toNat =
        1 from rfl]; omega)),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  have hg2 : hdr'.getD 2 0#64 = hdr.getD 2 0#64 - 1#64 := by
    rw [hhdr', bv64_getD_set_self _ _ _
      (by rw [List.length_set, List.length_set, List.length_set, hhL]; omega)]
  have hg4 : hdr'.getD 4 0#64 = hdr.getD 4 0#64 + 1#64 := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by rw [List.length_set, List.length_set, hhL]; omega)]
  have hgSB : hdr'.getD (768 + ns) 0#64 = hdr.getD (64 + (sp - 1)) 0#64 := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
  have hgSL : hdr'.getD (1280 + ns) 0#64 = hdr.getD (128 + (sp - 1)) 0#64 := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by rw [List.length_set, hhL]; omega)]
  have hgOth : ∀ u, u ≠ 2 → u ≠ 4 → u ≠ 768 + ns → u ≠ 1280 + ns →
      hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u h2 h4 hB hL => by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
  have hwf' : Bv64StateWf unit hdr' pool tmon tcoef := by
    refine ⟨by rw [hgOth 0 (by omega) (by omega) (by omega) (by omega)]; exact hwf.1,
      by rw [hgOth 0 (by omega) (by omega) (by omega) (by omega)]; exact hwf.2.1, hwf.2.2.1,
      by rw [hgOth 1 (by omega) (by omega) (by omega) (by omega)]; exact hwf.2.2.2.1,
      by rw [hg2, hspSub]; omega,
      by rw [hgOth 3 (by omega) (by omega) (by omega) (by omega)]; exact hwf.2.2.2.2.2.1,
      by rw [hg4, hns1]; omega,
      fun k hk => by
        rw [hgOth 0 (by omega) (by omega) (by omega) (by omega)]
        rw [hgOth 1 (by omega) (by omega) (by omega) (by omega)] at hk
        exact hwf.2.2.2.2.2.2.2.1 k hk,
      fun s hs => by
        rw [hg2, hspSub] at hs
        rw [hgOth (64 + s) (by omega) (by omega) (by omega) (by omega),
          hgOth (128 + s) (by omega) (by omega) (by omega) (by omega),
          hgOth (192 + s) (by omega) (by omega) (by omega) (by omega),
          hgOth 1 (by omega) (by omega) (by omega) (by omega)]
        exact hwf.2.2.2.2.2.2.2.2.1 s (by omega),
      fun h hh => by
        rw [hgOth 3 (by omega) (by omega) (by omega) (by omega)] at hh
        rw [hgOth (256 + h) (by omega) (by omega) (by omega) (by omega),
          hgOth (512 + h) (by omega) (by omega) (by omega) (by omega),
          hgOth 1 (by omega) (by omega) (by omega) (by omega)]
        exact hwf.2.2.2.2.2.2.2.2.2.1 h hh,
      fun t ht => by
        rw [hg4, hns1] at ht; rw [hgOth 1 (by omega) (by omega) (by omega) (by omega)]
        by_cases hlt : t < ns
        · rw [hgOth (768 + t) (by omega) (by omega) (by omega) (by omega),
            hgOth (1280 + t) (by omega) (by omega) (by omega) (by omega)]
          exact hwf.2.2.2.2.2.2.2.2.2.2 t hlt
        · have hte : t = ns := by omega
          subst hte; rw [hgSB, hgSL]; exact (hwf.2.2.2.2.2.2.2.2.1 (sp - 1) (by omega)).1⟩
  have hext : Bv64Extends hdr pool tmon tcoef hdr' pool tmon tcoef :=
    ⟨by rw [hgOth 0 (by omega) (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
      by rw [hgOth 1 (by omega) (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
      rfl, rfl, rfl,
      by rw [hgOth 3 (by omega) (by omega) (by omega) (by omega)],
      by rw [hg4, hns1]; omega,
      fun h _ => ⟨hgOth (256 + h) (by omega) (by omega) (by omega) (by omega),
        hgOth (512 + h) (by omega) (by omega) (by omega) (by omega)⟩,
      fun t ht => ⟨hgOth (768 + t) (by omega) (by omega) (by omega) (by omega),
        hgOth (1280 + t) (by omega) (by omega) (by omega) (by omega)⟩⟩
  have hideal' : Bv64IdealSound hdr' pool tmon tcoef := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := by
      intro h hh
      rw [← bv64Extends_hypDen hwf hpL hpL htmL htmL htcL htcL hext hwf' hh ctx]
      exact hhyps h (by rw [hgOth 3 (by omega) (by omega) (by omega) (by omega)]; exact hh)
    have hb := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2, hspSub] at hs
      rw [hgOth (192 + s) (by omega) (by omega) (by omega) (by omega)] at hid
      rw [bv64Extends_stkDen hwf hpL hpL htmL htmL htcL htcL hext hwf' (by omega)
        (hgOth (64 + s) (by omega) (by omega) (by omega) (by omega))
        (hgOth (128 + s) (by omega) (by omega) (by omega) (by omega)) ctx]
      exact hb.1 s (by omega) hid
    · rw [hg4, hns1] at ht
      by_cases hlt : t < ns
      · rw [bv64Extends_stepDen hwf hpL hpL htmL htmL htcL htcL hext hwf' hlt ctx]
        exact hb.2 t hlt
      · have hte : t = ns := by omega
        subst hte; unfold bv64StepDen; rw [hgSB, hgSL]
        exact hb.1 (sp - 1) (by omega) hid1
  exact ⟨hwf', hideal', hext⟩

/-! ## 2. `crp_bv64_eval_step_wp` -/

private abbrev EvalPtrsEq (work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64) : Prop :=
  pP = bv64PtrPool work ∧ pTM = bv64PtrTmon work unit ∧ pTC = bv64PtrTcoef work unit ∧
  pTmpM = bv64PtrTmpMon work unit ∧ pTmpC = bv64PtrTmpCoef work unit ∧
  pIx = bv64PtrIx work unit ∧ pIx2 = bv64PtrIx2 work unit

private theorem evalWorkMem_of_ptrs {work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hp : EvalPtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (hh : hdr.length = 2048) (hpl : pool.length = 2 * unit.toNat)
    (htm : tmon.length = unit.toNat) (htc : tcoef.length = unit.toNat)
    (htmpM : tmpMon.length = unit.toNat) (htmpC : tmpCoef.length = unit.toNat)
    (hix : ix.length = unit.toNat) (hix2 : ix2.length = unit.toNat)
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hsep : (array64 work hdr ⋆ array64 pP pool ⋆ array64 pTM tmon ⋆ array64 pTC tcoef ⋆
      array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆ array64 pIx2 ix2 ⋆ R) m) :
    (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m := by
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact bv64WorkMem_of_sep hh hpl htm htc htmpM htmpC hix hix2 hu64 hu58 hsep

private theorem bv64_set_self_noop (l : List (BitVec 64)) (k : Nat) (hk : k < l.length) :
    l.set k (l.getD k 0#64) = l := by
  apply List.ext_getElem (by simp)
  intro i _ _
  by_cases h : i = k
  · subst h; rw [List.getElem_set_self, bv64_getElem_getD0 l hk rfl]
  · rw [List.getElem_set_ne (Ne.symm h)]

private theorem bv64_eval_op0_finish {unit : Nat}
    {hdr pool tmon tcoef pkP2 pkM pkC pkH6 : List (BitVec 64)} {mtop ttop w : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (hop0 : (w &&& 255#64).toNat = 0) (hargLt : (w >>> 8#64).toNat < 2 ^ 32)
    (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (hmtopFit : (hdr.getD 0 0#64).toNat + 2 ≤ 2 * unit)
    (httLt : (hdr.getD 1 0#64).toNat < unit)
    (hmEq : mtop = hdr.getD 0 0#64) (htEq : ttop = hdr.getD 1 0#64)
    (hpkP2 : pkP2 = (pool.set mtop.toNat 1#64).set (mtop.toNat + 1) (packMonWord (w >>> 8#64) 1#64))
    (hpkM : pkM = tmon.set ttop.toNat mtop) (hpkC : pkC = tcoef.set ttop.toNat 1#64)
    (hpkH6 : pkH6 = (((((hdr.set 0 (mtop + 2#64)).set 1 (ttop + 1#64)).set
      (64 + (hdr.getD 2 0#64).toNat) ttop).set (128 + (hdr.getD 2 0#64).toNat) 1#64).set
      (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64)) :
    Bv64StateWf unit pkH6 pkP2 pkM pkC ∧
    Bv64IdealSound pkH6 pkP2 pkM pkC ∧
    Bv64Extends hdr pool tmon tcoef pkH6 pkP2 pkM pkC ∧
    (pkH6.getD 4 0#64 = hdr.getD 4 0#64 ∧
      ∀ ctx : Context (BitVec 64),
        bv64StkList ctx pkH6 pkP2 pkM pkC (pkH6.getD 2 0#64).toNat =
          rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat)) := by
  have hpkP2L : pkP2.length = 2 * unit := by rw [hpkP2]; simp [hpL]
  have hpkML : pkM.length = unit := by rw [hpkM]; simp [htmL]
  have hpkCL : pkC.length = unit := by rw [hpkC]; simp [htcL]
  have hm2 : (mtop + 2#64).toNat = mtop.toNat + 2 := by
    rw [bv64_add_toNat mtop 2#64 (by rw [hmEq, show (2#64 : BitVec 64).toNat = 2 from rfl]; omega)]
    rfl
  have ht1 : (ttop + 1#64).toNat = ttop.toNat + 1 := bv64_add1_toNat ttop (by rw [htEq]; omega)
  have hpPref : pkP2.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat := by
    rw [hpkP2, ← hmEq, bv64_take_set_ge _ _ _ _ (by omega), bv64_take_set_ge _ _ _ _
        (Nat.le_refl _)]
  have hmV' : ∀ k < (ttop + 1#64).toNat, MonValid pkP2 (mtop + 2#64).toNat
      (pkM.getD k 0#64).toNat := by
    intro k hk; rw [ht1] at hk; rw [hpkM]
    by_cases hlt : k < ttop.toNat
    · rw [bv64_getD_set_ne _ _ _ _ (by omega)]
      exact (monValid_prefix hpPref (by rw [hm2, hmEq]; omega) (by rw [hpkP2L, hm2, hmEq]; omega)
        (hwf.2.2.2.2.2.2.2.1 k (by rw [← htEq]; exact hlt))).1
    · have hke : k = ttop.toNat := by omega
      subst hke; rw [bv64_getD_set_self _ _ _ (by rw [htmL, htEq]; omega)]
      have hlen1 : pkP2.getD mtop.toNat 0#64 = 1#64 := by
        rw [hpkP2, bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by
            rw [hpL, hmEq];
            omega)]
      refine ⟨by rw [hm2]; omega, by rw [hpkP2L, hm2, hmEq]; omega, ?_⟩
      rw [hlen1, hm2]; simp
  have hpost := bv64_eval_push_post hhL hpL hpkP2L htmL hpkML htcL hpkCL hwf hideal
    hspLt (by rw [hm2, hmEq]; omega) (by rw [hm2, hmEq]; omega) hpPref
    (by rw [ht1, htEq]; omega) (by rw [ht1, htEq]; omega)
    (by rw [hpkM, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    (by rw [hpkC, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    hmV' (by rw [ht1]; simp) (Or.inl rfl) (fun _ _ h => absurd h (by decide)) hpkH6
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, fun ctx => ?_⟩
  rw [hpost.2.2.2.2.2 ctx, (rpnStepK_op ctx w _).1 hop0]
  congr 1
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, show (1 : Nat) = 0 + 1 from rfl,
    polySlice_succ _ _ _ _ (by rw [hpkML, htEq]; omega) (by rw [hpkCL, htEq]; omega),
    polySlice_zero, List.nil_append]
  have h1 : pkM[ttop.toNat + 0]'(by rw [hpkML, htEq]; omega) = mtop := by
    rw [bv64_getElem_getD0 pkM (by rw [hpkML, htEq]; omega) (Nat.add_zero _),
      hpkM, bv64_getD_set_self _ _ _ (by rw [htmL, htEq]; omega)]
  have h2 : pkC[ttop.toNat + 0]'(by rw [hpkCL, htEq]; omega) = 1#64 := by
    rw [bv64_getElem_getD0 pkC (by rw [hpkCL, htEq]; omega) (Nat.add_zero _),
      hpkC, bv64_getD_set_self _ _ _ (by rw [htcL, htEq]; omega)]
  rw [h1, h2]; simp only [polyDenA, BitVec.add_zero, BitVec.one_mul]
  have hpG0 : pkP2.getD mtop.toNat 0#64 = 1#64 := by
    rw [hpkP2, bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by
        rw [hpL, hmEq];
        omega)]
  have hpG1 : pkP2.getD (mtop.toNat + 1) 0#64 = packMonWord (BitVec.ofNat 64
      (w >>> 8#64).toNat) 1#64 := by
    rw [hpkP2, bv64_getD_set_self _ _ _ (by rw [List.length_set, hpL, hmEq]; omega),
      BitVec.ofNat_toNat]
    rfl
  exact monWordsDen_single_var ctx pkP2 mtop.toNat (w >>> 8#64).toNat hargLt hpG0
    (by rw [hpkP2L, hmEq]; omega) hpG1

private theorem bv64_eval_op1z_finish {unit : Nat}
    {hdr pool tmon tcoef pkH4 : List (BitVec 64)} {ttop w : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hop1 : (w &&& 255#64).toNat = 1) (hcw : w.sshiftRight 8 = 0#64)
    (hspLt : (hdr.getD 2 0#64).toNat < 64) (htEq : ttop = hdr.getD 1 0#64)
    (hpkH4 : pkH4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat) ttop).set
      (128 + (hdr.getD 2 0#64).toNat) 0#64).set (192 + (hdr.getD 2 0#64).toNat) 0#64).set
      2 (hdr.getD 2 0#64 + 1#64)) :
    Bv64StateWf unit pkH4 pool tmon tcoef ∧
    Bv64IdealSound pkH4 pool tmon tcoef ∧
    Bv64Extends hdr pool tmon tcoef pkH4 pool tmon tcoef ∧
    (pkH4.getD 4 0#64 = hdr.getD 4 0#64 ∧
      ∀ ctx : Context (BitVec 64),
        bv64StkList ctx pkH4 pool tmon tcoef (pkH4.getD 2 0#64).toNat =
          rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat)) := by
  have hfull : pkH4 = (((((hdr.set 0 (hdr.getD 0 0#64)).set 1 (hdr.getD 1 0#64)).set
      (64 + (hdr.getD 2 0#64).toNat) ttop).set (128 + (hdr.getD 2 0#64).toNat) 0#64).set
      (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
    rw [bv64_set_self_noop hdr 0 (by omega), bv64_set_self_noop hdr 1 (by omega), hpkH4]
  have hpost := bv64_eval_push_post hhL hpL hpL htmL htmL htcL htcL hwf hideal
    hspLt (Nat.le_refl _) hwf.2.1 rfl (Nat.le_refl _) hwf.2.2.2.1 rfl rfl
    hwf.2.2.2.2.2.2.2.1 (by rw [htEq]; simp) (Or.inl rfl)
    (fun _ _ h => absurd h (by decide)) hfull
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, fun ctx => ?_⟩
  rw [hpost.2.2.2.2.2 ctx, (rpnStepK_op ctx w _).2.1 hop1, hcw]
  simp [polySlice_zero, polyDenA]

private theorem bv64_eval_op1nz_finish {unit : Nat}
    {hdr pool tmon tcoef pkM pkC pkH5 : List (BitVec 64)} {ttop w : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (hop1 : (w &&& 255#64).toNat = 1)
    (hspLt : (hdr.getD 2 0#64).toNat < 64) (httLt : (hdr.getD 1 0#64).toNat < unit)
    (htEq : ttop = hdr.getD 1 0#64)
    (hpkM : pkM = tmon.set ttop.toNat 0#64) (hpkC : pkC = tcoef.set ttop.toNat (w.sshiftRight 8))
    (hpkH5 : pkH5 = ((((hdr.set 1 (ttop + 1#64)).set (64 + (hdr.getD 2 0#64).toNat) ttop).set
      (128 + (hdr.getD 2 0#64).toNat) 1#64).set (192 + (hdr.getD 2 0#64).toNat) 0#64).set
      2 (hdr.getD 2 0#64 + 1#64)) :
    Bv64StateWf unit pkH5 pool pkM pkC ∧
    Bv64IdealSound pkH5 pool pkM pkC ∧
    Bv64Extends hdr pool tmon tcoef pkH5 pool pkM pkC ∧
    (pkH5.getD 4 0#64 = hdr.getD 4 0#64 ∧
      ∀ ctx : Context (BitVec 64),
        bv64StkList ctx pkH5 pool pkM pkC (pkH5.getD 2 0#64).toNat =
          rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat)) := by
  have hfull : pkH5 = (((((hdr.set 0 (hdr.getD 0 0#64)).set 1 (ttop + 1#64)).set
      (64 + (hdr.getD 2 0#64).toNat) ttop).set (128 + (hdr.getD 2 0#64).toNat) 1#64).set
      (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
    rw [bv64_set_self_noop hdr 0 (by omega), hpkH5]
  have hpkML : pkM.length = unit := by rw [hpkM]; simp [htmL]
  have hpkCL : pkC.length = unit := by rw [hpkC]; simp [htcL]
  have ht1 : (ttop + 1#64).toNat = ttop.toNat + 1 := bv64_add1_toNat ttop (by rw [htEq]; omega)
  have hmV' : ∀ k < (ttop + 1#64).toNat, MonValid pool (hdr.getD 0 0#64).toNat
      (pkM.getD k 0#64).toNat := by
    intro k hk; rw [ht1] at hk; rw [hpkM]
    by_cases hlt : k < ttop.toNat
    · rw [bv64_getD_set_ne _ _ _ _ (by omega)]
      exact hwf.2.2.2.2.2.2.2.1 k (by rw [← htEq]; exact hlt)
    · have hke : k = ttop.toNat := by omega
      subst hke; rw [bv64_getD_set_self _ _ _ (by rw [htmL, htEq]; omega)]
      have hm1 := hwf.1
      have hp0' : (pool.getD 0 0#64).toNat = 0 := by rw [hwf.2.2.1]; rfl
      refine ⟨by change 0 < _; omega, by rw [hpL]; exact hwf.2.1, ?_⟩
      change 0 + 1 + (pool.getD 0 0#64).toNat ≤ _; omega
  have hpost := bv64_eval_push_post hhL hpL hpL htmL hpkML htcL hpkCL hwf hideal
    hspLt (Nat.le_refl _) hwf.2.1 rfl (by rw [ht1, htEq]; omega) (by rw [ht1, htEq]; omega)
    (by rw [hpkM, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    (by rw [hpkC, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    hmV' (by rw [ht1]; simp) (Or.inl rfl) (fun _ _ h => absurd h (by decide)) hfull
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, fun ctx => ?_⟩
  rw [hpost.2.2.2.2.2 ctx, (rpnStepK_op ctx w _).2.1 hop1]
  congr 1
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, show (1 : Nat) = 0 + 1 from rfl,
    polySlice_succ _ _ _ _ (by rw [hpkML, htEq]; omega) (by rw [hpkCL, htEq]; omega),
    polySlice_zero, List.nil_append]
  have h1 : pkM[ttop.toNat + 0]'(by rw [hpkML, htEq]; omega) = 0#64 := by
    rw [bv64_getElem_getD0 pkM (by rw [hpkML, htEq]; omega) (Nat.add_zero _),
      hpkM, bv64_getD_set_self _ _ _ (by rw [htmL, htEq]; omega)]
  have h2 : pkC[ttop.toNat + 0]'(by rw [hpkCL, htEq]; omega) = w.sshiftRight 8 := by
    rw [bv64_getElem_getD0 pkC (by rw [hpkCL, htEq]; omega) (Nat.add_zero _),
      hpkC, bv64_getD_set_self _ _ _ (by rw [htcL, htEq]; omega)]
  rw [h1, h2]; exact polyDenA_const ctx pool (w.sshiftRight 8) hwf.2.2.1

private theorem bv64_eval_addsub_stk {unit : Nat}
    {hdr pool tmon tcoef hdr' tm' tc' : List (BitVec 64)} {w neg_b : BitVec 64}
    (hpL : pool.length = 2 * unit) (htmL : tmon.length = unit) (htm'L : tm'.length = unit)
    (htcL : tcoef.length = unit) (htc'L : tc'.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hwf' : Bv64StateWf unit hdr' pool tm' tc')
    (hext' : Bv64Extends hdr pool tmon tcoef hdr' pool tm' tc')
    (hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat) (hsp' : (hdr'.getD 2 0#64).toNat =
        (hdr.getD 2 0#64).toNat - 1)
    (hstk' : ∀ s < (hdr.getD 2 0#64).toNat - 2,
      hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64)
    (htop : ∀ ctx : Context (BitVec 64),
      bv64StkDen ctx hdr' pool tm' tc' ((hdr.getD 2 0#64).toNat - 2) =
        if neg_b ≠ 0#64 then
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) -
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)
        else
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) +
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1))
    (hop : (neg_b = 0#64 ∧ (w &&& 255#64).toNat = 2) ∨ (neg_b = 1#64 ∧ (w &&& 255#64).toNat = 3))
    (ctx : Context (BitVec 64)) :
    bv64StkList ctx hdr' pool tm' tc' (hdr'.getD 2 0#64).toNat =
      rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat) := by
  have hspEq : (hdr.getD 2 0#64).toNat = ((hdr.getD 2 0#64).toNat - 2) + 2 := by omega
  have hsp1 : (hdr'.getD 2 0#64).toNat = ((hdr.getD 2 0#64).toNat - 2) + 1 := by omega
  have hstk0 : bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat =
      bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1) ::
      bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) ::
      bv64StkList ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) := by
    conv => lhs; rw [hspEq]
    simp only [bv64StkList]
    rw [show (hdr.getD 2 0#64).toNat - 2 + 1 = (hdr.getD 2 0#64).toNat - 1 by omega]
  have htl := bv64StkList_ext hwf hpL hpL htmL htm'L htcL htc'L hext' hwf' ctx
    ((hdr.getD 2 0#64).toNat - 2) (by omega) (fun s hs => ⟨(hstk' s hs).1, (hstk' s hs).2.1⟩)
  rcases hop with ⟨rfl, hop2⟩ | ⟨rfl, hop3⟩
  · rw [hsp1, (rpnStepK_op ctx w _).2.2.1 hop2 _ _ _ hstk0]
    simp only [bv64StkList]; rw [htl]; congr 1; simpa using htop ctx
  · rw [hsp1, (rpnStepK_op ctx w _).2.2.2.1 hop3 _ _ _ hstk0]
    simp only [bv64StkList]; rw [htl]; congr 1; simpa using htop ctx

private theorem bv64_eval_unop_stk {unit : Nat}
    {hdr pool tmon tcoef hdr' pool' tm' tc' : List (BitVec 64)} {w : BitVec 64}
    (hpL : pool.length = 2 * unit) (hp'L : pool'.length = 2 * unit)
    (htmL : tmon.length = unit) (htm'L : tm'.length = unit)
    (htcL : tcoef.length = unit) (htc'L : tc'.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hwf' : Bv64StateWf unit hdr' pool' tm' tc')
    (hext' : Bv64Extends hdr pool tmon tcoef hdr' pool' tm' tc')
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat) (hsp' : hdr'.getD 2 0#64 = hdr.getD 2 0#64)
    (hstk' : ∀ s < (hdr.getD 2 0#64).toNat - 1,
      hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64)
    (hop : ((w &&& 255#64).toNat = 4 ∧
        ∀ ctx : Context (BitVec 64),
          bv64StkDen ctx hdr' pool' tm' tc' ((hdr.getD 2 0#64).toNat - 1) =
            - bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) ∨
      ((w &&& 255#64).toNat = 6 ∧
        ∀ ctx : Context (BitVec 64),
          bv64StkDen ctx hdr' pool' tm' tc' ((hdr.getD 2 0#64).toNat - 1) =
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1) ^ (w >>> 8#64).toNat))
    (ctx : Context (BitVec 64)) :
    bv64StkList ctx hdr' pool' tm' tc' (hdr'.getD 2 0#64).toNat =
      rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat) := by
  have hspEq : (hdr.getD 2 0#64).toNat = ((hdr.getD 2 0#64).toNat - 1) + 1 := by omega
  have hstk0 : bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat =
      bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1) ::
      bv64StkList ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1) := by
    conv => lhs; rw [hspEq]; simp only [bv64StkList]
  have htl := bv64StkList_ext hwf hpL hp'L htmL htm'L htcL htc'L hext' hwf' ctx
    ((hdr.getD 2 0#64).toNat - 1) (by omega) (fun s hs => ⟨(hstk' s hs).1, (hstk' s hs).2.1⟩)
  rcases hop with ⟨hop4, htop⟩ | ⟨hop6, htop⟩
  · rw [hsp', (rpnStepK_op ctx w _).2.2.2.2.1 hop4 _ _ hstk0]
    conv => lhs; rw [hspEq]; simp only [bv64StkList]
    rw [htop ctx, htl]
  · rw [hsp', (rpnStepK_op ctx w _).2.2.2.2.2.2 hop6 _ _ hstk0]
    conv => lhs; rw [hspEq]; simp only [bv64StkList]
    rw [htop ctx, htl]

private theorem bv64_eval_op78_finish {unit : Nat}
    {hdr pool tmon tcoef pk4 : List (BitVec 64)} {b l : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (hbnd : b.toNat + l.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hzero : ∀ ctx : Context (BitVec 64),
      (∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64) →
      polyDenA ctx pool (polySlice tmon tcoef b.toNat l.toNat) = 0#64)
    (hpk4 : pk4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat) b).set
      (128 + (hdr.getD 2 0#64).toNat) l).set (192 + (hdr.getD 2 0#64).toNat) 1#64).set
      2 (hdr.getD 2 0#64 + 1#64)) :
    Bv64StateWf unit pk4 pool tmon tcoef ∧
    Bv64IdealSound pk4 pool tmon tcoef ∧
    Bv64Extends hdr pool tmon tcoef pk4 pool tmon tcoef := by
  have hfull : pk4 = (((((hdr.set 0 (hdr.getD 0 0#64)).set 1 (hdr.getD 1 0#64)).set
      (64 + (hdr.getD 2 0#64).toNat) b).set (128 + (hdr.getD 2 0#64).toNat) l).set
      (192 + (hdr.getD 2 0#64).toNat) 1#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
    rw [bv64_set_self_noop hdr 0 (by omega), bv64_set_self_noop hdr 1 (by omega), hpk4]
  have hpost := bv64_eval_push_post hhL hpL hpL htmL htmL htcL htcL hwf hideal
    hspLt (Nat.le_refl _) hwf.2.1 rfl (Nat.le_refl _) hwf.2.2.2.1 rfl rfl
    hwf.2.2.2.2.2.2.2.1 hbnd (Or.inr rfl) (fun ctx hh _ => hzero ctx hh) hfull
  exact ⟨hpost.1, hpost.2.1, hpost.2.2.1⟩

private theorem crp_bv64_eval_step_op01_wp (Γ : Env) :
    ∀ work unit w allow_cert m Q X, (w &&& 255#64).toNat < 2 →
      bv64EvalStepSpec (work, unit, w, allow_cert, ()) m Q X →
      Func.wp Γ crp_bv64_eval_step_body (work, unit, w, allow_cert, ()) m Q X := by
  rintro work unit w allow_cert mem Q X hopLt2
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
  have hmtopLe : (hdr.getD 0 0#64).toNat ≤ 2 * unit.toNat := hwf.2.1
  have httopLe : (hdr.getD 1 0#64).toNat ≤ unit.toNat := hwf.2.2.2.1
  have hnhLe : (hdr.getD 3 0#64).toNat ≤ 256 := hwf.2.2.2.2.2.1
  have hnsLe : (hdr.getD 4 0#64).toNat ≤ 512 := hwf.2.2.2.2.2.2.1
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
  unfold Func.wp crp_bv64_eval_step_body
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep
    · -- op == 0 (PUSH_VAR)
      tactic =>
        have hop0 : (w &&& 255#64).toNat = 0 := by
          rw [show (w &&& 255#64) = (w &&& 255) from rfl, hc]; rfl
        generalize hpIx2 : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 + unit * 8 = pIx2 at hsep ⊢
        generalize hpIx : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pIx at hsep ⊢
        generalize hpTmpC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pTmpC at hsep ⊢
        generalize hpTmpM : work + 2048 * 8 + 2 * unit * 8 + unit * 8 +
            unit * 8 = pTmpM at hsep ⊢
        generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep ⊢
        generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep ⊢
        generalize hpP : work + 2048 * 8 = pP at hsep ⊢
        have hptrs : EvalPtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
          ⟨hpP.symm, hpTM.symm, hpTC.symm, hpTmpM.symm, hpTmpC.symm, hpIx.symm, hpIx2.symm⟩
        clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hm
        sym =>
          fsteps_nogrp
          · tactic => exact hfail
          · tactic => exact hfail
          · tactic => exact hfail
          · tactic => exact hfail
          · ftactic =>
              rename_i _ hcArg hcSp hcM
              have hcT := hc
              have hargLt : (w >>> 8#64).toNat < 2 ^ 32 := by
                change ¬(4294967296#64 : BitVec 64).toNat ≤ (w >>> (8 : Nat)).toNat at hcArg
                have hsh : (w >>> 8#64).toNat = (w >>> (8 : Nat)).toNat := by
                  rw [BitVec.ushiftRight_eq']; rfl
                rw [show (4294967296#64 : BitVec 64).toNat = 4294967296 from rfl] at hcArg
                omega
              have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                rw [bv64_getElem_getD0 hdr (by omega : 16 / 8 < hdr.length) rfl] at hcSp
                change ¬64 ≤ (hdr.getD 2 0#64).toNat at hcSp; omega
              have hmtopFit : (hdr.getD 0 0#64).toNat + 2 ≤ 2 * unit.toNat := by
                rw [bv64_getElem_getD0 hdr (by omega : 0 / 8 < hdr.length) rfl] at hcM
                have h2u : (2 * unit).toNat = 2 * unit.toNat := by
                  rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hm2 : (hdr.getD 0 0#64 + 2#64).toNat = (hdr.getD 0 0#64).toNat + 2 := by
                  rw [bv64_add_toNat _ 2#64 (by
                      rw [show (2#64 : BitVec 64).toNat = 2 from rfl];
                      omega)]
                  rfl
                change ¬(2 * unit).toNat < (hdr.getD 0 0#64 + 2#64).toNat at hcM
                rw [h2u, hm2] at hcM; omega
              have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := by
                rw [bv64_getElem_getD0 hdr (by omega : 8 / 8 < hdr.length) rfl] at hcT
                change ¬unit.toNat ≤ (hdr.getD 1 0#64).toNat at hcT; omega
              generalize hmV : hdr[0 / 8]'(by omega) = mtop at ⊢
              generalize htV : hdr[8 / 8]'(by omega) = ttop at ⊢
              generalize hsV : hdr[16 / 8]'(by omega) = sp at ⊢
              have hmEq : mtop = hdr.getD 0 0#64 :=
                hmV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
              have htEq : ttop = hdr.getD 1 0#64 :=
                htV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
              have hsEq : sp = hdr.getD 2 0#64 :=
                hsV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
              have hmIdx0 : (mtop * 8#64).toNat / 8 = mtop.toNat :=
                bv64_mul8_div8 mtop (by rw [hmEq]; omega)
              have hmIdx1 : ((mtop + 1#64) * 8#64).toNat / 8 = mtop.toNat + 1 := by
                rw [bv64_add_mul8_div8 mtop 1#64 (by
                    rw [hmEq];
                    rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)]
                rfl
              have htIdx : (ttop * 8#64).toNat / 8 = ttop.toNat :=
                bv64_mul8_div8 ttop (by rw [htEq]; omega)
              have hsB : ((64#64 + sp) * 8#64).toNat / 8 = 64 + sp.toNat := by
                rw [bv64_add_mul8_div8 64#64 sp (by
                    rw [hsEq];
                    rw [show (64#64 : BitVec 64).toNat = 64 from rfl]; omega)]
                rfl
              have hsL : ((128#64 + sp) * 8#64).toNat / 8 = 128 + sp.toNat := by
                rw [bv64_add_mul8_div8 128#64 sp (by
                    rw [hsEq];
                    rw [show (128#64 : BitVec 64).toNat = 128 from rfl]; omega)]
                rfl
              have hsI : ((192#64 + sp) * 8#64).toNat / 8 = 192 + sp.toNat := by
                rw [bv64_add_mul8_div8 192#64 sp (by
                    rw [hsEq];
                    rw [show (192#64 : BitVec 64).toNat = 192 from rfl]; omega)]
                rfl
              have hmIdx0Lt : (mtop * 8#64).toNat / 8 < pool.length := by rw [hmIdx0, hmEq]; omega
              have hmIdx1Lt : ((mtop + 1#64) * 8#64).toNat / 8 < pool.length := by
                rw [hmIdx1, hmEq]; omega
              have htIdxLt : (ttop * 8#64).toNat / 8 < tmon.length := by rw [htIdx, htEq]; omega
              have htcIdxLt : (ttop * 8#64).toNat / 8 < tcoef.length := by rw [htIdx, htEq]; omega
              have hsBLt : ((64#64 + sp) * 8#64).toNat / 8 < hdr.length := by rw [hsB, hsEq]; omega
              have hsLLt : ((128#64 + sp) * 8#64).toNat / 8 < hdr.length := by rw [hsL, hsEq]; omega
              have hsILt : ((192#64 + sp) * 8#64).toNat / 8 < hdr.length := by rw [hsI, hsEq]; omega
            fsteps_nogrp
            tactic =>
              rename_i _ pkP1 hpkP1 _ _ _ pkP2 hpkP2 _ _ _ pkM hpkM _ _ _ pkC hpkC _ _
                _ pkH1 hpkH1 _ _ _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ _ pkH4 hpkH4 _ _
                _ pkH5 hpkH5 _ _ mF pkH6 hpkH6 _ _
              have hpkP2' : pkP2 = (pool.set mtop.toNat 1#64).set (mtop.toNat + 1)
                  (packMonWord (w >>> 8#64) 1#64) := by
                rw [hpkP2, hpkP1, hmIdx0, hmIdx1]; rfl
              have hpkM' : pkM = tmon.set ttop.toNat mtop := hpkM.trans (by rw [htIdx])
              have hpkC' : pkC = tcoef.set ttop.toNat 1#64 := hpkC.trans (by rw [htIdx])
              have hpkH6' : pkH6 = (((((hdr.set 0 (mtop + 2#64)).set 1 (ttop + 1#64)).set
                  (64 + (hdr.getD 2 0#64).toNat) ttop).set (128 + (hdr.getD 2 0#64).toNat)
                  1#64).set (192 + (hdr.getD 2 0#64).toNat) 0#64).set
                  2 (hdr.getD 2 0#64 + 1#64) := by
                rw [hpkH6, hpkH5, hpkH4, hpkH3, hpkH2, hpkH1, hsB, hsL, hsI, hsEq]
              have hwmF : (Bv64WorkMem work unit.toNat pkH6 pkP2 pkM pkC tmpMon tmpCoef ix ix2 ⋆
                  R) mF :=
                evalWorkMem_of_ptrs hptrs (by rw [hpkH6']; simp [hhL]) (by rw [hpkP2']; simp [hpL])
                  (by rw [hpkM']; simp [htmL]) (by rw [hpkC']; simp [htcL])
                  htmpML htmpCL hixL hix2L hu64 hu58 (by framecalc)
              have hpost := bv64_eval_op0_finish hhL hpL htmL htcL hwf hideal hu58 hop0 hargLt
                hspLt hmtopFit httLt hmEq htEq hpkP2' hpkM' hpkC' hpkH6'
              exact hQ 1#64 pkH6 pkP2 pkM pkC tmpMon tmpCoef ix ix2 mF hwmF fun _ =>
                ⟨hpost.1, hpost.2.1, hpost.2.2.1, fun _ => hpost.2.2.2⟩
    · -- op == 1 (PUSH_INT64, since op < 2 and op != 0)
      tactic =>
        have hopNe0 : (w &&& 255#64).toNat ≠ 0 := fun hz =>
          hc (BitVec.eq_of_toNat_eq (by rw [show (w &&& 255) = (w &&& 255#64) from rfl, hz]; rfl))
        have hop1 : (w &&& 255#64).toNat = 1 := by omega
        have hop1BV : (w &&& 255 : BitVec 64) = 1#64 :=
          BitVec.eq_of_toNat_eq (by rw [show (w &&& 255) = (w &&& 255#64) from rfl, hop1]; rfl)
        clear hopLt2 hopNe0 hc
        sym =>
          fstep; fstep
          · -- op == 1 (PUSH_INT64)
            tactic =>
              generalize hpIx2 : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
                  unit * 8 + unit * 8 = pIx2 at hsep ⊢
              generalize hpIx : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
                  unit * 8 = pIx at hsep ⊢
              generalize hpTmpC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 +
                  unit * 8 = pTmpC at hsep ⊢
              generalize hpTmpM : work + 2048 * 8 + 2 * unit * 8 + unit * 8 +
                  unit * 8 = pTmpM at hsep ⊢
              generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep ⊢
              generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep ⊢
              generalize hpP : work + 2048 * 8 = pP at hsep ⊢
              have hptrs : EvalPtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
                ⟨hpP.symm, hpTM.symm, hpTC.symm, hpTmpM.symm, hpTmpC.symm, hpIx.symm, hpIx2.symm⟩
              clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hm
              sym =>
                fsteps_nogrp
                · tactic => exact hfail
                · tactic => exact hfail
                · -- c == 0 (already stepped to return 1!)
                  tactic =>
                    rename_i _ hcSp _ _ pkH1 hpkH1 _ _ _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ mF pkH4
                        hpkH4 _ _
                    have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                      rw [bv64_getElem_getD0 hdr (by omega : 16 / 8 < hdr.length) rfl] at hcSp
                      change ¬64 ≤ (hdr.getD 2 0#64).toNat at hcSp; omega
                    have hsEq : hdr[2]'(by omega) = hdr.getD 2 0#64 :=
                        bv64_getElem_getD0 hdr (by omega) rfl
                    have htEq : hdr[1]'(by omega) = hdr.getD 1 0#64 :=
                        bv64_getElem_getD0 hdr (by omega) rfl
                    have hsB : ((64#64 + hdr[2]'(by omega)) * 8#64).toNat / 8 =
                        64 + (hdr.getD 2 0#64).toNat := by
                      rw [hsEq, bv64_add_mul8_div8 64#64 _ (by
                          rw [show (64#64 : BitVec 64).toNat =
                          64 from rfl]; omega)]; rfl
                    have hsL : ((128#64 + hdr[2]'(by omega)) * 8#64).toNat / 8 =
                        128 + (hdr.getD 2 0#64).toNat := by
                      rw [hsEq, bv64_add_mul8_div8 128#64 _ (by
                          rw [show
                          (128#64 : BitVec 64).toNat = 128 from rfl]; omega)]; rfl
                    have hsI : ((192#64 + hdr[2]'(by omega)) * 8#64).toNat / 8 =
                        192 + (hdr.getD 2 0#64).toNat := by
                      rw [hsEq, bv64_add_mul8_div8 192#64 _ (by
                          rw [show
                          (192#64 : BitVec 64).toNat = 192 from rfl]; omega)]; rfl
                    have hpkH4' : pkH4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat)
                        (hdr.getD 1 0#64)).set (128 + (hdr.getD 2 0#64).toNat) 0#64).set
                        (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
                      rw [hpkH4, hpkH3, hpkH2, hpkH1, hsB, hsL, hsI, hsEq, htEq]
                    have hwmF : (Bv64WorkMem work unit.toNat pkH4 pool tmon tcoef tmpMon tmpCoef
                        ix ix2 ⋆ R) mF :=
                      evalWorkMem_of_ptrs hptrs (by rw [hpkH4']; simp [hhL]) hpL htmL htcL
                        htmpML htmpCL hixL hix2L hu64 hu58 (by framecalc)
                    have hpost := bv64_eval_op1z_finish hhL hpL htmL htcL hwf hideal hop1 hc
                      hspLt rfl hpkH4'
                    exact hQ 1#64 pkH4 pool tmon tcoef tmpMon tmpCoef ix ix2 mF hwmF fun _ =>
                      ⟨hpost.1, hpost.2.1, hpost.2.2.1, fun _ => hpost.2.2.2⟩
                · -- c != 0 (already stepped to return 1!)
                  tactic =>
                    rename_i hcSp hcT _ pkM hpkM _ _ _ pkC hpkC _ _ _ pkH1 hpkH1 _ _
                      _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ _ pkH4 hpkH4 _ _ mF pkH5 hpkH5 _ _
                    have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                      rw [bv64_getElem_getD0 hdr (by omega : 16 / 8 < hdr.length) rfl] at hcSp
                      change ¬64 ≤ (hdr.getD 2 0#64).toNat at hcSp; omega
                    have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := by
                      rw [bv64_getElem_getD0 hdr (by omega : 8 / 8 < hdr.length) rfl] at hcT
                      change ¬unit.toNat ≤ (hdr.getD 1 0#64).toNat at hcT; omega
                    have hsEq : hdr[2]'(by omega) = hdr.getD 2 0#64 :=
                        bv64_getElem_getD0 hdr (by omega) rfl
                    have htEq : hdr[1]'(by omega) = hdr.getD 1 0#64 :=
                        bv64_getElem_getD0 hdr (by omega) rfl
                    have htIdx : (hdr[1]'(by omega) * 8#64).toNat / 8 = (hdr.getD 1 0#64).toNat :=
                        by
                      rw [htEq]; exact bv64_mul8_div8 _ (by omega)
                    have hsB : ((64#64 + hdr[2]'(by omega)) * 8#64).toNat / 8 =
                        64 + (hdr.getD 2 0#64).toNat := by
                      rw [hsEq, bv64_add_mul8_div8 64#64 _ (by
                          rw [show (64#64 : BitVec 64).toNat =
                          64 from rfl]; omega)]; rfl
                    have hsL : ((128#64 + hdr[2]'(by omega)) * 8#64).toNat / 8 =
                        128 + (hdr.getD 2 0#64).toNat := by
                      rw [hsEq, bv64_add_mul8_div8 128#64 _ (by
                          rw [show
                          (128#64 : BitVec 64).toNat = 128 from rfl]; omega)]; rfl
                    have hsI : ((192#64 + hdr[2]'(by omega)) * 8#64).toNat / 8 =
                        192 + (hdr.getD 2 0#64).toNat := by
                      rw [hsEq, bv64_add_mul8_div8 192#64 _ (by
                          rw [show
                          (192#64 : BitVec 64).toNat = 192 from rfl]; omega)]; rfl
                    have hpkM' : pkM = tmon.set (hdr.getD 1 0#64).toNat 0#64 :=
                        hpkM.trans (by rw [htIdx])
                    have hpkC' : pkC = tcoef.set (hdr.getD 1 0#64).toNat (w.sshiftRight 8) :=
                      hpkC.trans (by rw [htIdx])
                    have hpkH5' : pkH5 = ((((hdr.set 1 (hdr.getD 1 0#64 + 1#64)).set
                        (64 + (hdr.getD 2 0#64).toNat) (hdr.getD 1 0#64)).set
                        (128 + (hdr.getD 2 0#64).toNat) 1#64).set
                        (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
                      rw [hpkH5, hpkH4, hpkH3, hpkH2, hpkH1, hsB, hsL, hsI, hsEq, htEq]
                    have hwmF : (Bv64WorkMem work unit.toNat pkH5 pool pkM pkC tmpMon tmpCoef
                        ix ix2 ⋆ R) mF :=
                      evalWorkMem_of_ptrs hptrs (by rw [hpkH5']; simp [hhL]) hpL
                        (by rw [hpkM']; simp [htmL]) (by rw [hpkC']; simp [htcL])
                        htmpML htmpCL hixL hix2L hu64 hu58 (by framecalc)
                    have hpost := bv64_eval_op1nz_finish hhL hpL htmL htcL hwf hideal hu58 hop1
                      hspLt httLt rfl hpkM' hpkC' hpkH5'
                    exact hQ 1#64 pkH5 pool pkM pkC tmpMon tmpCoef ix ix2 mF hwmF fun _ =>
                      ⟨hpost.1, hpost.2.1, hpost.2.2.1, fun _ => hpost.2.2.2⟩

private theorem crp_bv64_eval_step_op26_wp (Γ : Env)
    (hAdd : Γ.Has "crp_bv64_op_addsub" bv64OpAddSubSpec)
    (hNeg : Γ.Has "crp_bv64_op_neg" bv64OpNegSpec)
    (hMul : Γ.Has "crp_bv64_mul_slices" bv64MulSlicesSpec)
    (hPow : Γ.Has "crp_bv64_op_pow" bv64OpPowSpec) :
    ∀ work unit w allow_cert m Q X,
      2 ≤ (w &&& 255#64).toNat → (w &&& 255#64).toNat < 7 →
      bv64EvalStepSpec (work, unit, w, allow_cert, ()) m Q X →
      Func.wp Γ crp_bv64_eval_step_body (work, unit, w, allow_cert, ()) m Q X := by
  rintro work unit w allow_cert mem Q X hopGe2 hopLt
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
  have hmtopLe : (hdr.getD 0 0#64).toNat ≤ 2 * unit.toNat := hwf.2.1
  have httopLe : (hdr.getD 1 0#64).toNat ≤ unit.toNat := hwf.2.2.2.1
  have hnhLe : (hdr.getD 3 0#64).toNat ≤ 256 := hwf.2.2.2.2.2.1
  have hnsLe : (hdr.getD 4 0#64).toNat ≤ 512 := hwf.2.2.2.2.2.2.1
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
  unfold Func.wp crp_bv64_eval_step_body
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep
    · -- op == 2 (ADD)
      tactic =>
        have hop2 : (w &&& 255#64).toNat = 2 := by
          rw [show (w &&& 255#64) = (w &&& 255) from rfl, hc]; rfl
        sym =>
          fcall hAdd using hm
          rename_i r hdr' tm' tc' tmpM' tmpC' ix' ix2' m' hpost
          fsteps_nogrp
          tactic =>
            refine hQ r hdr' pool tm' tc' tmpM' tmpC' ix' ix2' m' hm fun hr => ?_
            obtain ⟨hsp2, hwf', hideal', hext', hsp', hns', hstk', htop⟩ := hpost hr
            obtain ⟨_, _, htm'L, htc'L, _, _, _, _, _, _, _⟩ := bv64WorkMem_to_sep hm
            exact ⟨hwf', hideal', hext', fun _ => ⟨hns',
              bv64_eval_addsub_stk hpL htmL htm'L htcL htc'L hwf hwf' hext' hsp2 hsp'
                hstk' htop (Or.inl ⟨rfl, hop2⟩)⟩⟩
    · -- op != 2 -> op == 3..9
      tactic =>
        sym =>
          fstep; fstep
          · -- op == 3 (SUB)
            tactic =>
              have hop3 : (w &&& 255#64).toNat = 3 := by
                rw [show (w &&& 255#64) = (w &&& 255) from rfl, hc]; rfl
              sym =>
                fcall hAdd using hm
                rename_i r hdr' tm' tc' tmpM' tmpC' ix' ix2' m' hpost
                fsteps_nogrp
                tactic =>
                  refine hQ r hdr' pool tm' tc' tmpM' tmpC' ix' ix2' m' hm fun hr => ?_
                  obtain ⟨hsp2, hwf', hideal', hext', hsp', hns', hstk',
                      htop⟩ := hpost hr
                  obtain ⟨_, _, htm'L, htc'L, _, _, _, _, _, _,
                      _⟩ := bv64WorkMem_to_sep hm
                  exact ⟨hwf', hideal', hext', fun _ => ⟨hns',
                    bv64_eval_addsub_stk hpL htmL htm'L htcL htc'L hwf hwf' hext' hsp2
                      hsp' hstk' htop (Or.inr ⟨rfl, hop3⟩)⟩⟩
          · -- op != 3 -> op == 4..9
            tactic =>
              sym =>
                fstep; fstep
                · -- op == 4 (NEG)
                  tactic =>
                    have hop4 : (w &&& 255#64).toNat = 4 := by
                      rw [show (w &&& 255#64) = (w &&& 255) from rfl, hc]; rfl
                    sym =>
                      fcall hNeg using hm
                      rename_i r hdr' tm' tc' m' hpost
                      fsteps_nogrp
                      tactic =>
                        refine hQ r hdr' pool tm' tc' tmpMon tmpCoef ix ix2 m' hm
                          fun hr => ?_
                        obtain ⟨hsp1, hwf', hideal', hext', hsp', hns', hstk', htop⟩ :=
                          hpost hr
                        obtain ⟨_, _, htm'L, htc'L, _, _, _, _, _, _, _⟩ :=
                          bv64WorkMem_to_sep hm
                        exact ⟨hwf', hideal', hext', fun _ => ⟨hns',
                          bv64_eval_unop_stk hpL hpL htmL htm'L htcL htc'L hwf hwf'
                            hext' hsp1 hsp' hstk' (Or.inl ⟨hop4, htop⟩)⟩⟩
                · -- op != 4 -> op == 5..9
                  tactic =>
                    sym =>
                      fstep; fstep
                      · -- op == 5 (MUL)
                        tactic =>
                          have hop5 : (w &&& 255#64).toNat = 5 := by
                            rw [show (w &&& 255#64) = (w &&& 255) from rfl, hc]; rfl
                          sym =>
                            fsteps_nogrp
                            · tactic => exact hfail
                            · ftactic =>
                                have hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat := by
                                  rw [bv64_getElem_getD0 hdr
                                      (by omega : 16 / 8 < hdr.length) rfl] at hc
                                  change ¬(hdr.getD 2 0#64).toNat < 2 at hc; omega
                                generalize hsV : hdr[16 / 8]'(by omega) = sp at ⊢
                                have hsEq : sp = hdr.getD 2 0#64 :=
                                  hsV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
                                have hiAB : ((64#64 + sp - 2#64) * 8#64).toNat / 8 =
                                    64 + ((hdr.getD 2 0#64).toNat - 2) := by
                                  rw [hsEq]; exact bv64_slot_idx 64 2 _
                                      (by omega) hsp2 hspLe
                                have hiAL : ((128#64 + sp - 2#64) * 8#64).toNat / 8 =
                                    128 + ((hdr.getD 2 0#64).toNat - 2) := by
                                  rw [hsEq]; exact bv64_slot_idx 128 2 _
                                      (by omega) hsp2 hspLe
                                have hiAI : ((192#64 + sp - 2#64) * 8#64).toNat / 8 =
                                    192 + ((hdr.getD 2 0#64).toNat - 2) := by
                                  rw [hsEq]; exact bv64_slot_idx 192 2 _
                                      (by omega) hsp2 hspLe
                                have hiBB : ((64#64 + sp - 1#64) * 8#64).toNat / 8 =
                                    64 + ((hdr.getD 2 0#64).toNat - 1) := by
                                  rw [hsEq]; exact bv64_slot_idx 64 1 _ (by omega)
                                      (by omega) hspLe
                                have hiBL : ((128#64 + sp - 1#64) * 8#64).toNat / 8 =
                                    128 + ((hdr.getD 2 0#64).toNat - 1) := by
                                  rw [hsEq]; exact bv64_slot_idx 128 1 _ (by omega)
                                      (by omega) hspLe
                                have hiBI : ((192#64 + sp - 1#64) * 8#64).toNat / 8 =
                                    192 + ((hdr.getD 2 0#64).toNat - 1) := by
                                  rw [hsEq]; exact bv64_slot_idx 192 1 _ (by omega)
                                      (by omega) hspLe
                              fsteps_nogrp
                              ftactic =>
                                have habnd : (hdr[((64#64 + sp - 2#64) *
                                    8#64).toNat / 8]'(by
                                    rw [hiAB]; omega)).toNat +
                                    (hdr[((128#64 + sp - 2#64) * 8#64).toNat / 8]'(by
                                    rw [hiAL]; omega)).toNat ≤
                                        (hdr.getD 1 0#64).toNat := by
                                  rw [bv64_getElem_getD0 hdr (by rw [hiAB]; omega) hiAB,
                                    bv64_getElem_getD0 hdr (by rw [hiAL]; omega) hiAL]
                                  exact (hwf.2.2.2.2.2.2.2.2.1
                                      ((hdr.getD 2 0#64).toNat - 2) (by omega)).1
                                have hbbnd : (hdr[((64#64 + sp - 1#64) *
                                    8#64).toNat / 8]'(by
                                    rw [hiBB]; omega)).toNat +
                                    (hdr[((128#64 + sp - 1#64) * 8#64).toNat / 8]'(by
                                    rw [hiBL]; omega)).toNat ≤
                                        (hdr.getD 1 0#64).toNat := by
                                  rw [bv64_getElem_getD0 hdr (by rw [hiBB]; omega) hiBB,
                                    bv64_getElem_getD0 hdr (by rw [hiBL]; omega) hiBL]
                                  exact (hwf.2.2.2.2.2.2.2.2.1
                                      ((hdr.getD 2 0#64).toNat - 1) (by omega)).1
                              fcall hMul using hm
                              rename_i r1 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 mem1
                                  hmulP
                              fsteps_nogrp
                              · tactic =>
                                  exact hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1
                                    mem1 hm (fun h => absurd rfl h)
                              · ftactic =>
                                  obtain ⟨hwf1, hideal1, hext1, hsp1, hns1, hstk1, _,
                                      h56,
                                    hden1⟩ := hmulP hc
                                  obtain ⟨hh1L, hp1L, htm1L, htc1L, htmpM1L, htmpC1L,
                                    hix1L, hix21L, _, _, hsep1⟩ := bv64WorkMem_to_sep hm
                                  clear hm
                                fsteps_nogrp
                                tactic =>
                                  rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _
                                    mF pk4 hpk4 _ _
                                  have hpk1' : pk1 =
                                      hdr1.set 2 (hdr.getD 2 0#64 - 1#64) := by
                                    rw [hpk1, hsEq]
                                  have hg5_pk1 : pk1[5]'(by rw [hpk1']; simp [hh1L]) =
                                      hdr1.getD 5 0#64 := by
                                    rw [bv64_getElem_getD0 pk1 (by
                                        rw [hpk1'];
                                        simp [hh1L]) rfl,
                                      hpk1', bv64_getD_set_ne _ _ _ _ (by omega)]
                                  have hpk2' : pk2 =
                                      (hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
                                      (64 + ((hdr.getD 2 0#64).toNat - 2))
                                          (hdr1.getD 5 0#64) := by
                                    rw [hpk2, hiAB, hg5_pk1, hpk1']
                                  have hg6_pk2 : pk2[6]'(by rw [hpk2']; simp [hh1L]) =
                                      hdr1.getD 6 0#64 := by
                                    rw [bv64_getElem_getD0 pk2 (by
                                        rw [hpk2'];
                                        simp [hh1L]) rfl,
                                      hpk2', bv64_getD_set_ne _ _ _ _ (by omega),
                                      bv64_getD_set_ne _ _ _ _ (by omega)]
                                  have hpk3' : pk3 =
                                      ((hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
                                      (64 + ((hdr.getD 2 0#64).toNat - 2))
                                          (hdr1.getD 5 0#64)).set
                                      (128 + ((hdr.getD 2 0#64).toNat - 2))
                                          (hdr1.getD 6 0#64) := by
                                    rw [hpk3, hiAL, hg6_pk2, hpk2']
                                  have hpk4' : pk4 =
                                      (((hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
                                      (64 + ((hdr.getD 2 0#64).toNat - 2))
                                          (hdr1.getD 5 0#64)).set
                                      (128 + ((hdr.getD 2 0#64).toNat - 2))
                                          (hdr1.getD 6 0#64)).set
                                      (192 + ((hdr.getD 2 0#64).toNat - 2))
                                      (hdr.getD (192 +
                                          ((hdr.getD 2 0#64).toNat - 2)) 0#64 |||
                                       hdr.getD (192 +
                                           ((hdr.getD 2 0#64).toNat - 1)) 0#64) := by
                                    rw [hpk4, hpk3',
                                      bv64_getElem_getD0 hdr (by
                                        rw [hiAI]; omega) hiAI,
                                      bv64_getElem_getD0 hdr (by rw [hiBI]; omega) hiBI,
                                      hiAI]
                                  have hwmF : (Bv64WorkMem work unit.toNat pk4 pool1 tm1
                                      tc1
                                      tmpM1 tmpC1 ix1 ix2_1 ⋆ R) mF :=
                                    bv64WorkMem_of_sep (by rw [hpk4']; simp [hh1L]) hp1L
                                      htm1L htc1L htmpM1L htmpC1L hix1L hix21L hu64 hu58
                                      (by framecalc)
                                  have hpost := bv64_eval_op5_post hh1L hpL hp1L htmL
                                      htcL
                                    htm1L htc1L hwf hideal hwf1 hideal1 hext1 hsp2 hsp1
                                    hns1 hstk1 h56 rfl rfl
                                    (fun ctx => by
                                      have h := hden1 ctx
                                      rw [bv64_getElem_getD0 hdr (by
                                          rw [hiAB];
                                          omega) hiAB,
                                        bv64_getElem_getD0 hdr (by
                                            rw [hiAL];
                                            omega) hiAL,
                                        bv64_getElem_getD0 hdr (by
                                            rw [hiBB];
                                            omega) hiBB,
                                        bv64_getElem_getD0 hdr (by
                                            rw [hiBL];
                                            omega) hiBL] at h
                                      exact h) hpk4'
                                  refine hQ 1#64 pk4 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1
                                    mF hwmF fun _ =>
                                    ⟨hpost.1, hpost.2.1, hpost.2.2.1,
                                     fun _ => ⟨hpost.2.2.2.1, fun ctx => ?_⟩⟩
                                  have hspEq : (hdr.getD 2 0#64).toNat =
                                      ((hdr.getD 2 0#64).toNat - 2) + 2 := by omega
                                  have hstk0 : bv64StkList ctx hdr pool tmon tcoef
                                      (hdr.getD 2 0#64).toNat =
                                      bv64StkDen ctx hdr pool tmon tcoef
                                          ((hdr.getD 2 0#64).toNat - 1) ::
                                      bv64StkDen ctx hdr pool tmon tcoef
                                          ((hdr.getD 2 0#64).toNat - 2) ::
                                      bv64StkList ctx hdr pool tmon tcoef
                                          ((hdr.getD 2 0#64).toNat - 2) := by
                                    conv => lhs; rw [hspEq]; simp only [bv64StkList]
                                    rw [show (hdr.getD 2 0#64).toNat - 2 + 1 =
                                        (hdr.getD 2 0#64).toNat - 1 by omega]
                                  rw [hpost.2.2.2.2 ctx,
                                    (rpnStepK_op ctx w _).2.2.2.2.2.1 hop5 _ _ _ hstk0]
                      · -- op != 5 -> op == 6..9
                        tactic =>
                          sym =>
                            fstep; fstep
                            · -- op == 6 (POW)
                              tactic =>
                                have hop6 : (w &&& 255#64).toNat = 6 := by
                                  rw [show (w &&& 255#64) = (w &&& 255) from rfl, hc];
                                      rfl
                                sym =>
                                  fcall hPow using hm
                                  rename_i r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m'
                                      hpost
                                  fsteps_nogrp
                                  tactic =>
                                    refine hQ r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2'
                                      m' hm fun hr => ?_
                                    obtain ⟨hsp1, hwf', hideal', hext', hsp', hns',
                                      hstk', htop⟩ := hpost hr
                                    obtain ⟨_, hp'L, htm'L, htc'L, _, _, _, _, _, _,
                                        _⟩ :=
                                      bv64WorkMem_to_sep hm
                                    exact ⟨hwf', hideal', hext', fun _ => ⟨hns',
                                      bv64_eval_unop_stk hpL hp'L htmL htm'L htcL htc'L
                                        hwf hwf' hext' hsp1 hsp' hstk'
                                        (Or.inr ⟨hop6, fun ctx => by
                                          simpa [BitVec.ushiftRight_eq'] using htop
                                              ctx⟩)⟩⟩

private theorem crp_bv64_eval_step_cert_wp (Γ : Env) :
    ∀ work unit w allow_cert m Q X, 7 ≤ (w &&& 255#64).toNat →
      bv64EvalStepSpec (work, unit, w, allow_cert, ()) m Q X →
      Func.wp Γ crp_bv64_eval_step_body (work, unit, w, allow_cert, ()) m Q X := by
  rintro work unit w allow_cert mem Q X hopGe
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
  have hnhLe : (hdr.getD 3 0#64).toNat ≤ 256 := hwf.2.2.2.2.2.1
  have hnsLe : (hdr.getD 4 0#64).toNat ≤ 512 := hwf.2.2.2.2.2.2.1
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
  clear hm
  unfold Func.wp crp_bv64_eval_step_body
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep
    · -- op != 6 -> allow_cert, then op == 7, 8, 9
              tactic =>
                                sym =>
                  fstep; fstep
                  · fsteps_nogrp
                    tactic => exact hfail
                  · tactic =>
                      have hallowNe : allow_cert ≠ 0#64 := hc
                      have hspAdd : ∀ c (sp : BitVec 64), c < 2000 → sp.toNat < 64 →
                          ((BitVec.ofNat 64 c + sp) * 8#64).toNat / 8 = c + sp.toNat := by
                        intro c sp hc hsp
                        rw [bv64_add_mul8_div8 _ sp (by
                            rw [BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega)]; omega),
                          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have haAdd : ∀ c (a : BitVec 64), c < 2000 → a.toNat < 512 →
                          ((BitVec.ofNat 64 c + a) * 8#64).toNat / 8 = c + a.toNat := by
                        intro c a hc ha
                        rw [bv64_add_mul8_div8 _ a (by
                            rw [BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega)]; omega),
                          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      sym =>
                        fstep; fstep
                        · -- op == 7 (PUSH_HYP)
                          tactic =>
                            sym =>
                              fsteps_nogrp
                              · tactic => exact hfail
                              · tactic => exact hfail
                              · ftactic =>
                                  rename_i _ hcSp; have hcArg := hc
                                  have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                                    rw [bv64_getElem_getD0 hdr
                                        (by omega : 16 / 8 < hdr.length) rfl] at hcSp
                                    change ¬64 ≤ (hdr.getD 2 0#64).toNat at hcSp; omega
                                  have hargLt : (w >>> (8 : Nat)).toNat < (hdr.getD 3 0#64).toNat :=
                                      by
                                    rw [bv64_getElem_getD0 hdr
                                        (by omega : 24 / 8 < hdr.length) rfl] at hcArg
                                    change ¬(hdr.getD 3 0#64).toNat ≤ (w >>>
                                        (8 : Nat)).toNat at hcArg; omega
                                  generalize hsV : hdr[16 / 8]'(by omega) = sp at ⊢
                                  have hsEq : sp = hdr.getD 2 0#64 :=
                                      hsV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
                                  have hsB := hspAdd 64 sp (by omega) (by rw [hsEq]; exact hspLt)
                                  have hsL := hspAdd 128 sp (by omega) (by rw [hsEq]; exact hspLt)
                                  have hsI := hspAdd 192 sp (by omega) (by rw [hsEq]; exact hspLt)
                                  have haB := haAdd 256 (w >>> (8 : Nat)) (by omega) (by omega)
                                  have haL := haAdd 512 (w >>> (8 : Nat)) (by omega) (by omega)
                                fsteps_nogrp
                                tactic =>
                                  rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ mF pk4 hpk4
                                      _ _
                                  have hpk1' : pk1 = hdr.set (64 + (hdr.getD 2 0#64).toNat)
                                      (hdr.getD (256 + (w >>> (8 : Nat)).toNat) 0#64) := by
                                    rw [hpk1, hsB, hsEq, bv64_getElem_getD0 hdr (by
                                        rw [haB];
                                        omega) haB]
                                  have hpk2' : pk2 = pk1.set (128 + (hdr.getD 2 0#64).toNat)
                                      (hdr.getD (512 + (w >>> (8 : Nat)).toNat) 0#64) := by
                                    rw [hpk2, hsL, hsEq,
                                      bv64_getElem_getD0 pk1 (by
                                          rw [hpk1', List.length_set, hhL,
                                          haL]; omega) haL,
                                      hpk1', bv64_getD_set_ne _ _ _ _ (by omega)]
                                  have hpk4' : pk4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat)
                                      (hdr.getD (256 + (w >>> (8 : Nat)).toNat) 0#64)).set
                                      (128 + (hdr.getD 2 0#64).toNat)
                                      (hdr.getD (512 + (w >>> (8 : Nat)).toNat) 0#64)).set
                                      (192 + (hdr.getD 2 0#64).toNat) 1#64).set 2 (hdr.getD 2 0#64 +
                                          1#64) := by
                                    rw [hpk4, hpk3, hsI, hsEq, hpk2', hpk1']
                                  have hwmF : (Bv64WorkMem work unit.toNat pk4 pool tmon tcoef
                                      tmpMon tmpCoef ix ix2 ⋆ R) mF :=
                                    bv64WorkMem_of_sep (by
                                        rw [hpk4'];
                                        simp [hhL]) hpL htmL htcL htmpML htmpCL hixL hix2L hu64 hu58
                                        (by framecalc)
                                  have hpost := bv64_eval_op78_finish hhL hpL htmL htcL hwf hideal
                                      hspLt
                                    (hwf.2.2.2.2.2.2.2.2.2.1 _ hargLt) (fun ctx hhyps =>
                                        hhyps _ hargLt) hpk4'
                                  exact hQ 1#64 pk4 pool tmon tcoef tmpMon tmpCoef ix ix2 mF hwmF
                                      fun _ =>
                                    ⟨hpost.1, hpost.2.1, hpost.2.2, fun h0 => absurd h0 hallowNe⟩
                        · -- op != 7 -> op == 8, 9
                          tactic =>
                            sym =>
                              fstep; fstep
                              · -- op == 8 (PUSH_STEP)
                                tactic =>
                                  sym =>
                                    fsteps_nogrp
                                    · tactic => exact hfail
                                    · tactic => exact hfail
                                    · ftactic =>
                                        rename_i _ hcSp; have hcArg := hc
                                        have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                                          rw [bv64_getElem_getD0 hdr
                                              (by omega : 16 / 8 < hdr.length) rfl] at hcSp
                                          change ¬64 ≤ (hdr.getD 2 0#64).toNat at hcSp; omega
                                        have hargLt : (w >>> (8 : Nat)).toNat <
                                            (hdr.getD 4 0#64).toNat := by
                                          rw [bv64_getElem_getD0 hdr
                                              (by omega : 32 / 8 < hdr.length) rfl] at hcArg
                                          change ¬(hdr.getD 4 0#64).toNat ≤ (w >>>
                                              (8 : Nat)).toNat at hcArg; omega
                                        generalize hsV : hdr[16 / 8]'(by omega) = sp at ⊢
                                        have hsEq : sp = hdr.getD 2 0#64 :=
                                            hsV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
                                        have hsB := hspAdd 64 sp (by omega) (by
                                            rw [hsEq];
                                            exact hspLt)
                                        have hsL := hspAdd 128 sp (by omega) (by
                                            rw [hsEq];
                                            exact hspLt)
                                        have hsI := hspAdd 192 sp (by omega) (by
                                            rw [hsEq];
                                            exact hspLt)
                                        have haB := haAdd 768 (w >>> (8 : Nat)) (by omega)
                                            (by omega)
                                        have haL := haAdd 1280 (w >>> (8 : Nat)) (by omega)
                                            (by omega)
                                      fsteps_nogrp
                                      tactic =>
                                        rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ mF pk4
                                            hpk4 _ _
                                        have hpk1' : pk1 = hdr.set (64 + (hdr.getD 2 0#64).toNat)
                                            (hdr.getD (768 + (w >>> (8 : Nat)).toNat) 0#64) := by
                                          rw [hpk1, hsB, hsEq, bv64_getElem_getD0 hdr (by
                                              rw [haB];
                                              omega) haB]
                                        have hpk2' : pk2 = pk1.set (128 + (hdr.getD 2 0#64).toNat)
                                            (hdr.getD (1280 + (w >>> (8 : Nat)).toNat) 0#64) := by
                                          rw [hpk2, hsL, hsEq,
                                            bv64_getElem_getD0 pk1 (by
                                                rw [hpk1', List.length_set,
                                                hhL, haL]; omega) haL,
                                            hpk1', bv64_getD_set_ne _ _ _ _ (by omega)]
                                        have hpk4' : pk4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat)
                                            (hdr.getD (768 + (w >>> (8 : Nat)).toNat) 0#64)).set
                                            (128 + (hdr.getD 2 0#64).toNat)
                                            (hdr.getD (1280 + (w >>> (8 : Nat)).toNat) 0#64)).set
                                            (192 + (hdr.getD 2 0#64).toNat) 1#64).set 2
                                                (hdr.getD 2 0#64 + 1#64) := by
                                          rw [hpk4, hpk3, hsI, hsEq, hpk2', hpk1']
                                        have hwmF : (Bv64WorkMem work unit.toNat pk4 pool tmon tcoef
                                            tmpMon tmpCoef ix ix2 ⋆ R) mF :=
                                          bv64WorkMem_of_sep (by rw [hpk4']; simp [hhL]) hpL htmL
                                            htcL htmpML htmpCL hixL hix2L hu64 hu58 (by framecalc)
                                        have hpost := bv64_eval_op78_finish hhL hpL htmL htcL hwf
                                            hideal hspLt
                                          (hwf.2.2.2.2.2.2.2.2.2.2 _ hargLt) (fun ctx hhyps =>
                                              (hideal ctx hhyps).2 _ hargLt) hpk4'
                                        exact hQ 1#64 pk4 pool tmon tcoef tmpMon tmpCoef ix ix2 mF
                                            hwmF fun _ =>
                                          ⟨hpost.1, hpost.2.1, hpost.2.2,
                                              fun h0 => absurd h0 hallowNe⟩
                              · -- op != 8 -> op == 9 (STORE_STEP) or invalid
                                tactic =>
                                  sym =>
                                    fstep; fstep
                                    · -- op == 9 (STORE_STEP)
                                      tactic =>
                                        sym =>
                                          fsteps_nogrp
                                          · tactic => exact hfail
                                          · tactic => exact hfail
                                          · ftactic =>
                                              rename_i _ hcSp; have hcNs := hc
                                              have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := by
                                                rw [bv64_getElem_getD0 hdr
                                                    (by omega : 16 / 8 < hdr.length) rfl] at hcSp
                                                change ¬(hdr.getD 2 0#64).toNat < 1 at hcSp; omega
                                              have hnsLt : (hdr.getD 4 0#64).toNat < 512 := by
                                                rw [bv64_getElem_getD0 hdr
                                                    (by omega : 32 / 8 < hdr.length) rfl] at hcNs
                                                change ¬512 ≤ (hdr.getD 4 0#64).toNat at hcNs; omega
                                              generalize hsV : hdr[16 / 8]'(by omega) = sp at ⊢
                                              generalize hnV : hdr[32 / 8]'(by omega) = ns at ⊢
                                              have hsEq : sp = hdr.getD 2 0#64 :=
                                                  hsV.symm.trans (bv64_getElem_getD0 hdr
                                                  (by omega) rfl)
                                              have hnEq : ns = hdr.getD 4 0#64 :=
                                                  hnV.symm.trans (bv64_getElem_getD0 hdr
                                                  (by omega) rfl)
                                              have hiB : ((64#64 + sp - 1#64) * 8#64).toNat / 8 =
                                                  64 + ((hdr.getD 2 0#64).toNat - 1) := by
                                                rw [hsEq]; exact bv64_slot_idx 64 1 _
                                                    (by omega) hsp1 hspLe
                                              have hiL : ((128#64 + sp - 1#64) * 8#64).toNat / 8 =
                                                  128 + ((hdr.getD 2 0#64).toNat - 1) := by
                                                rw [hsEq]; exact bv64_slot_idx 128 1 _
                                                    (by omega) hsp1 hspLe
                                              have hiI : ((192#64 + sp - 1#64) * 8#64).toNat / 8 =
                                                  192 + ((hdr.getD 2 0#64).toNat - 1) := by
                                                rw [hsEq]; exact bv64_slot_idx 192 1 _
                                                    (by omega) hsp1 hspLe
                                              have hsB := haAdd 768 ns (by omega) (by
                                                  rw [hnEq];
                                                  exact hnsLt)
                                              have hsL := haAdd 1280 ns (by omega) (by
                                                  rw [hnEq];
                                                  exact hnsLt)
                                            fsteps_nogrp
                                            · tactic => exact hfail
                                            · tactic =>
                                                rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _
                                                    _ mF pk4 hpk4 _ _
                                                have hid1 : hdr.getD (192 +
                                                    ((hdr.getD 2 0#64).toNat - 1)) 0#64 = 1#64 := by
                                                  have hidx : (2 ^ 64 - 1 % 2 ^ 64 + (192 +
                                                      sp.toNat)) % 2 ^ 64 *
                                                      (8 % 2 ^ 64) % 2 ^ 64 / 8 =
                                                          192 + ((hdr.getD 2 0#64).toNat - 1) := by
                                                    rw [hsEq]; omega
                                                  simp only [hidx] at hc
                                                  rw [← bv64_getElem_getD0 hdr (by omega) rfl];
                                                      exact hc
                                                have hpk1' : pk1 =
                                                    hdr.set (768 + (hdr.getD 4 0#64).toNat)
                                                    (hdr.getD (64 +
                                                        ((hdr.getD 2 0#64).toNat - 1)) 0#64) := by
                                                  rw [hpk1, hsB, hnEq,
                                                      bv64_getElem_getD0 hdr (by
                                                        rw [hiB]; omega) hiB]
                                                have hpk2' : pk2 =
                                                    pk1.set (1280 + (hdr.getD 4 0#64).toNat)
                                                    (hdr.getD (128 +
                                                        ((hdr.getD 2 0#64).toNat - 1)) 0#64) := by
                                                  rw [hpk2, hsL, hnEq,
                                                    bv64_getElem_getD0 pk1 (by
                                                        rw [hpk1',
                                                        List.length_set, hhL, hiL]; omega) hiL,
                                                    hpk1', bv64_getD_set_ne _ _ _ _ (by omega)]
                                                have hpk4' : pk4 =
                                                    (((hdr.set (768 + (hdr.getD 4 0#64).toNat)
                                                    (hdr.getD (64 +
                                                        ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
                                                    (1280 + (hdr.getD 4 0#64).toNat)
                                                    (hdr.getD (128 +
                                                        ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
                                                    4 (hdr.getD 4 0#64 + 1#64)).set 2
                                                        (hdr.getD 2 0#64 - 1#64) := by
                                                  rw [hpk4, hpk3, hsEq, hnEq, hpk2', hpk1']
                                                have hwmF : (Bv64WorkMem work unit.toNat pk4 pool
                                                    tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mF :=
                                                  bv64WorkMem_of_sep (by rw [hpk4']; simp [hhL]) hpL
                                                    htmL htcL htmpML htmpCL hixL hix2L hu64 hu58
                                                    (by framecalc)
                                                have hpost :=
                                                    bv64_eval_op9_post hhL hpL htmL htcL hwf hideal
                                                    hsp1 hnsLt hid1 hpk4'
                                                exact hQ 1#64 pk4 pool tmon tcoef tmpMon tmpCoef ix
                                                    ix2 mF hwmF fun _ =>
                                                  ⟨hpost.1, hpost.2.1, hpost.2.2,
                                                      fun h0 => absurd h0 hallowNe⟩
                                    · -- op >= 10 -> return 0
                                      tactic =>
                                        sym =>
                                          fsteps_nogrp
                                          tactic => exact hfail


/-- `crp_bv64_eval_step` satisfies `bv64EvalStepSpec`. -/
public theorem crp_bv64_eval_step_wp (Γ : Env)
    (hAdd : Γ.Has "crp_bv64_op_addsub" bv64OpAddSubSpec)
    (hNeg : Γ.Has "crp_bv64_op_neg" bv64OpNegSpec)
    (hMul : Γ.Has "crp_bv64_mul_slices" bv64MulSlicesSpec)
    (hPow : Γ.Has "crp_bv64_op_pow" bv64OpPowSpec) :
    ∀ xs m Q X, bv64EvalStepSpec xs m Q X → Func.wp Γ crp_bv64_eval_step_body xs m Q X := by
  rintro ⟨work, unit, w, allow_cert, ⟨⟩⟩ mem Q X hspec
  by_cases h2 : (w &&& 255#64).toNat < 2
  · exact crp_bv64_eval_step_op01_wp Γ work unit w allow_cert mem Q X h2 hspec
  · by_cases h7 : (w &&& 255#64).toNat < 7
    · exact crp_bv64_eval_step_op26_wp Γ hAdd hNeg hMul hPow work unit w allow_cert mem Q X
        (by omega) h7 hspec
    · exact crp_bv64_eval_step_cert_wp Γ work unit w allow_cert mem Q X (by omega) hspec

/-! ## 3. `crp_bv64_eval_rpn_wp` & `crp_bv64_load_hyps_wp` -/

private theorem rpnLoopK_step_drop {α : Type} [Ring α] (ctx : Context α)
    (cs : List (BitVec 64)) (pc len : Nat) (hlt : pc < len) (hlen : len ≤ cs.length)
        (stk : List α) :
    rpnLoopK ctx (len - pc) (wordStream (cs.drop pc)) stk =
      rpnLoopK ctx (len - (pc + 1)) (wordStream (cs.drop (pc + 1)))
        (rpnStepK ctx (cs[pc]'(by omega)).toNat stk) := by
  have hsub : len - pc = (len - (pc + 1)) + 1 := by omega
  rw [hsub]
  change rpnLoopK ctx (len - (pc + 1)) (next64 (wordStream (cs.drop pc)))
      (rpnStepK ctx (low64 (wordStream (cs.drop pc))) stk) = _
  rw [List.drop_eq_getElem_cons (by omega : pc < cs.length),
    low64_wordStream_cons, next64_wordStream_cons]

/-- `crp_bv64_eval_rpn` satisfies `bv64EvalRpnSpec`. -/
public theorem crp_bv64_eval_rpn_wp (Γ : Env)
    (hStep : Γ.Has "crp_bv64_eval_step" bv64EvalStepSpec) :
    ∀ xs m Q X, bv64EvalRpnSpec xs m Q X → Func.wp Γ crp_bv64_eval_rpn_body xs m Q X := by
  rintro ⟨work, unit, code, len, allow_cert, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, cs, R, hm, hlenLe, hcsLt, hwf, hideal, hQ⟩
  unfold Func.wp crp_bv64_eval_rpn_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (pc, ()) ml =>
          ∃ (hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 : List (BitVec 64)),
            (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ⋆
              array64 code cs ⋆ R) ml ∧
            pc.toNat ≤ len.toNat ∧
            Bv64StateWf unit.toNat hdr1 pool1 tm1 tc1 ∧
            Bv64IdealSound hdr1 pool1 tm1 tc1 ∧
            Bv64Extends hdr pool tmon tcoef hdr1 pool1 tm1 tc1 ∧
            (allow_cert = 0#64 →
              hdr1.getD 4 0#64 = hdr.getD 4 0#64 ∧
              ∀ ctx : Context (BitVec 64),
                rpnLoopK ctx (len.toNat - pc.toNat) (wordStream (cs.drop pc.toNat))
                  (bv64StkList ctx hdr1 pool1 tm1 tc1 (hdr1.getD 2 0#64).toNat) =
                rpnLoopK ctx len.toNat (wordStream cs)
                  (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat)))
        (fun (pc, ()) _ => len.toNat - pc.toNat)
        (fun J hJ => ?_) (fun J (pc, ()) ml hinv ih => ?_)
      · sym =>
          fsteps_nogrp
          tactic =>
            exact ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, hm, Nat.zero_le _,
              hwf, hideal, bv64Extends_refl hdr pool tmon tcoef, fun _ => ⟨rfl, fun _ => by simp⟩⟩
      · rcases hinv with ⟨hdr1, pool1, tm1, tc1, tmpM1, tmpC1, ix1, ix2_1, hml, hpcle,
          hwf1, hideal1, hext1, hrpn1⟩
        sym =>
          fstep; fstep
          · -- pc < len
            ftactic =>
              have hpclt : pc.toNat < len.toNat := hc
              have hidx : (pc * 8#64).toNat / 8 = pc.toNat := bv64_mul8_div8 pc (by omega)
              have hml' : (array64 code cs ⋆ (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1
                  tmpM1 tmpC1 ix1 ix2_1 ⋆ R)) ml := by framecalc
              clear hml
              have hidxLt : (pc * 8#64).toNat / 8 < cs.length := by rw [hidx]; omega
            fsteps_nogrp
            ftactic =>
              have hwm1 : (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ⋆
                  (array64 code cs ⋆ R)) ml := by framecalc using hml'
              clear hml'
            fcall hStep using hwm1
            rename_i r hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b mem2 hstepP
            fsteps_nogrp
            · tactic =>
                exact hQ 0#64 hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b mem2 (by framecalc)
                  (fun h => absurd rfl h)
            · tactic =>
                have : (pc + 1).toNat = pc.toNat + 1 := bv64_add1_toNat pc (by omega)
                omega
            · tactic =>
                obtain ⟨hwf2, hideal2, hext2, hstk2⟩ := hstepP hc
                have hpc1 : (pc + 1).toNat = pc.toNat + 1 := bv64_add1_toNat pc (by omega)
                refine ⟨hdr2, pool2, tm2, tc2, tmpM2, tmpC2, ix2_a, ix2_b, by framecalc, by omega,
                  hwf2, hideal2, bv64Extends_trans hext1 hext2, fun h0 =>
                    ⟨(hstk2 h0).1.trans (hrpn1 h0).1, fun ctx => ?_⟩⟩
                rw [hpc1, (hstk2 h0).2 ctx]
                have hcsEq : cs[(pc * 8#64).toNat / 8]'(by omega) = cs[pc.toNat]'(by omega) := by
                  congr 1
                rw [hcsEq, ← rpnLoopK_step_drop ctx cs pc.toNat len.toNat hpclt hlenLe,
                  (hrpn1 h0).2 ctx]
          · -- pc == len
            fsteps_nogrp
            tactic =>
              have hpceq : pc.toNat = len.toNat := by omega
              refine hQ 1#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ml hml fun _ =>
                ⟨hwf1, hideal1, hext1, fun h0 => ⟨(hrpn1 h0).1, fun ctx => ?_⟩⟩
              have h := (hrpn1 h0).2 ctx
              rw [hpceq, Nat.sub_self] at h
              exact h

private theorem bv64_load_hyp_post {unit : Nat}
    {hdr pool tmon tcoef hdr1 pool1 tm1 tc1 hdr' : List (BitVec 64)} {hi : Nat}
    (hh1L : hdr1.length = 2048) (hpL : pool.length = 2 * unit) (hp1L : pool1.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hwf1 : Bv64StateWf unit hdr1 pool1 tm1 tc1)
    (hext1 : Bv64Extends hdr pool tmon tcoef hdr1 pool1 tm1 tc1)
    (hhiLt : hi < 256)
    (hnh0 : (hdr.getD 3 0#64).toNat = hi) (hnh1 : hdr1.getD 3 0#64 = hdr.getD 3 0#64)
    (hns1 : hdr1.getD 4 0#64 = 0#64) (hsp1 : hdr1.getD 2 0#64 = 1#64)
    (hhdr' : hdr' = (((hdr1.set (256 + hi) (hdr1.getD 64 0#64)).set
        (512 + hi) (hdr1.getD 128 0#64)).set 2 0#64).set 3 (BitVec.ofNat 64 hi + 1#64)) :
    Bv64StateWf unit hdr' pool1 tm1 tc1 ∧
    Bv64IdealSound hdr' pool1 tm1 tc1 ∧
    hdr'.getD 2 0#64 = 0#64 ∧
    hdr'.getD 3 0#64 = BitVec.ofNat 64 hi + 1#64 ∧
    hdr'.getD 4 0#64 = 0#64 ∧
    (∀ h < hi, ∀ ctx : Context (BitVec 64),
      bv64HypDen ctx hdr' pool1 tm1 tc1 h = bv64HypDen ctx hdr pool tmon tcoef h) ∧
    (∀ ctx : Context (BitVec 64),
      bv64HypDen ctx hdr' pool1 tm1 tc1 hi = bv64StkDen ctx hdr1 pool1 tm1 tc1 0) := by
  have hhi1 : (BitVec.ofNat 64 hi + 1#64).toNat = hi + 1 := by
    rw [bv64_add_toNat _ 1#64 (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp;
        omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  have hg3 : hdr'.getD 3 0#64 = BitVec.ofNat 64 hi + 1#64 := by
    rw [hhdr', bv64_getD_set_self _ _ _ (by simp only [List.length_set, hh1L]; omega)]
  have hg2 : hdr'.getD 2 0#64 = 0#64 := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp only [List.length_set, hh1L]; omega)]
  have hgHB : hdr'.getD (256 + hi) 0#64 = hdr1.getD 64 0#64 := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
  have hgHL : hdr'.getD (512 + hi) 0#64 = hdr1.getD 128 0#64 := by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by rw [List.length_set, hh1L]; omega)]
  have hgOth : ∀ u, u ≠ 2 → u ≠ 3 → u ≠ 256 + hi → u ≠ 512 + hi →
      hdr'.getD u 0#64 = hdr1.getD u 0#64 := fun u h2 h3 hB hL => by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
  have hwf' : Bv64StateWf unit hdr' pool1 tm1 tc1 := by
    refine ⟨by rw [hgOth 0 (by omega) (by omega) (by omega) (by omega)]; exact hwf1.1,
      by rw [hgOth 0 (by omega) (by omega) (by omega) (by omega)]; exact hwf1.2.1, hwf1.2.2.1,
      by rw [hgOth 1 (by omega) (by omega) (by omega) (by omega)]; exact hwf1.2.2.2.1,
      by rw [hg2]; simp, by rw [hg3, hhi1]; omega,
      by rw [hgOth 4 (by omega) (by omega) (by omega) (by omega), hns1]; simp,
      fun k hk => by
        rw [hgOth 0 (by omega) (by omega) (by omega) (by omega)]
        rw [hgOth 1 (by omega) (by omega) (by omega) (by omega)] at hk
        exact hwf1.2.2.2.2.2.2.2.1 k hk,
      fun s hs => by rw [hg2] at hs; simp at hs,
      fun h hh => by
        rw [hg3, hhi1] at hh; rw [hgOth 1 (by omega) (by omega) (by omega) (by omega)]
        by_cases hlt : h < hi
        · rw [hgOth (256 + h) (by omega) (by omega) (by omega) (by omega),
            hgOth (512 + h) (by omega) (by omega) (by omega) (by omega)]
          exact hwf1.2.2.2.2.2.2.2.2.2.1 h (by rw [hnh1, hnh0]; exact hlt)
        · have hhe : h = hi := by omega
          subst hhe; rw [hgHB, hgHL]
          exact (hwf1.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1,
      fun t ht => by
          rw [hgOth 4 (by omega) (by omega) (by omega) (by omega), hns1] at ht;
          simp at ht⟩
  have hideal' : Bv64IdealSound hdr' pool1 tm1 tc1 := fun _ _ =>
    ⟨fun s hs => by rw [hg2] at hs; simp at hs,
     fun t ht => by
         rw [hgOth 4 (by omega) (by omega) (by omega) (by omega), hns1] at ht;
         simp at ht⟩
  refine ⟨hwf', hideal', hg2, hg3,
    by rw [hgOth 4 (by omega) (by omega) (by omega) (by omega), hns1], fun h hh ctx => ?_,
    fun ctx => by unfold bv64HypDen bv64StkDen; rw [hgHB, hgHL]⟩
  unfold bv64HypDen
  rw [hgOth (256 + h) (by omega) (by omega) (by omega) (by omega),
    hgOth (512 + h) (by omega) (by omega) (by omega) (by omega)]
  exact bv64Extends_hypDen hwf hpL hp1L htmL htm1L htcL htc1L hext1 hwf1 (by omega) ctx

private theorem denoteHypsStreamK_split {α : Type} [Ring α] (ctx : Context α) :
    ∀ (k : Nat) (r : Nat),
      denoteHypsStreamK ctx (k + 1) r ↔
        denoteHypsStreamK ctx k r ∧ denoteHeadExprK ctx (skipExprsK k r) = 0
  | 0, r => by
    change (denoteHeadExprK ctx r = 0 ∧ True) ↔ (True ∧ denoteHeadExprK ctx r = 0)
    exact and_comm
  | k + 1, r => by
    change (denoteHeadExprK ctx r = 0 ∧ denoteHypsStreamK ctx (k + 1) (skipOneExprK r)) ↔
      (denoteHeadExprK ctx r = 0 ∧ denoteHypsStreamK ctx k (skipOneExprK r)) ∧
      denoteHeadExprK ctx (skipExprsK k (skipOneExprK r)) = 0
    rw [denoteHypsStreamK_split ctx k (skipOneExprK r), and_assoc]

private theorem skipExprsK_succ_end :
    ∀ (k : Nat) (r : Nat), skipExprsK (k + 1) r = skipOneExprK (skipExprsK k r)
  | 0, _ => rfl
  | k + 1, r => skipExprsK_succ_end k (skipOneExprK r)

/-- `crp_bv64_load_hyps` satisfies `bv64LoadHypsSpec`. -/
public theorem crp_bv64_load_hyps_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec) :
    ∀ xs m Q X, bv64LoadHypsSpec xs m Q X → Func.wp Γ crp_bv64_load_hyps_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, m, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, ps, R, hm, hpsL, hps58, hps2, hm256,
     hsp0, hnh0, hns0, hwf, hideal, hQ⟩
  unfold Func.wp crp_bv64_load_hyps_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (pos, hi, ()) ml =>
          ∃ (hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 : List (BitVec 64)),
            (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ⋆
              array64 prob ps ⋆ R) ml ∧
            2 ≤ pos.toNat ∧ pos.toNat ≤ ps.length ∧ hi.toNat ≤ m.toNat ∧
            Bv64StateWf unit.toNat hdr1 pool1 tm1 tc1 ∧
            Bv64IdealSound hdr1 pool1 tm1 tc1 ∧
            hdr1.getD 2 0#64 = 0#64 ∧ hdr1.getD 3 0#64 = hi ∧ hdr1.getD 4 0#64 = 0#64 ∧
            skipExprsK hi.toNat (probBody (wordStream ps)) = wordStream (ps.drop pos.toNat) ∧
            (∀ ctx : Context (BitVec 64),
              denoteHypsStreamK ctx hi.toNat (probBody (wordStream ps)) →
              ∀ h < hi.toNat, bv64HypDen ctx hdr1 pool1 tm1 tc1 h = 0#64))
        (fun (_, hi, ()) _ => m.toNat - hi.toNat)
        (fun J hJ => ?_) (fun J (pos, hi, ()) ml hinv ih => ?_)
      · sym =>
          fsteps_nogrp
          tactic =>
            exact ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, hm, Nat.le_refl _, hps2,
              Nat.zero_le _, hwf, hideal, hsp0, hnh0, hns0, probBody_wordStream ps,
              fun _ _ _ hh => by simp at hh⟩
      · rcases hinv with ⟨hdr1, pool1, tm1, tc1, tmpM1, tmpC1, ix1, ix2_1, hml, hpos2, hposLe,
          hhile, hwf1, hideal1, hsp1, hnh1, hns1, hskip1, hhyps1⟩
        sym =>
          fstep; fstep
          · -- hi < m
            ftactic =>
              have hhilt : hi.toNat < m.toNat := hc
              have hml' : (array64 prob ps ⋆ (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1
                  tmpM1 tmpC1 ix1 ix2_1 ⋆ R)) ml := by framecalc
              clear hml
            fsteps_nogrp
            · tactic =>
                exact hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ml (by framecalc)
                  (fun h => absurd rfl h)
            · tactic =>
                exact hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ml (by framecalc)
                  (fun h => absurd rfl h)
            · ftactic =>
                rename_i _ hcPos
                have hposLt : pos.toNat < ps.length := by
                  change ¬pwords.toNat ≤ pos.toNat at hcPos; omega
                have hposIdx : (pos * 8#64).toNat / 8 = pos.toNat := bv64_mul8_div8 pos (by omega)
                have hposIdxLt : (pos * 8#64).toNat / 8 < ps.length := by rw [hposIdx]; exact hposLt
                generalize hliV : ps[(pos * 8#64).toNat / 8]'(by omega) = li at ⊢
                have hliEq : li = ps[pos.toNat]'hposLt := hliV.symm.trans (by congr 1)
                have hliFit : pos.toNat + 1 + li.toNat ≤ ps.length := by
                  have hidxM : pos.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = (pos * 8#64).toNat / 8 := by
                    rw [BitVec.toNat_mul]; rfl
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                  simp only [hidxM, hliV, h1] at hc
                  omega
                have hsplit := array64_split prob ps (pos.toNat + 1) (by omega) (by omega)
                have hptrEq : prob + (pos + 1#64) * 8#64 =
                    prob + BitVec.ofNat 64 (8 * (pos.toNat + 1)) := by
                  congr 1
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul,
                    bv64_add_toNat pos 1#64 (by
                        rw [show (1#64 : BitVec 64).toNat = 1 from rfl];
                        omega),
                    show (1#64 : BitVec 64).toNat = 1 from rfl,
                    show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                have hwmE : (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ⋆
                    array64 (prob + (pos + 1#64) * 8#64) (ps.drop (pos.toNat + 1)) ⋆
                    (array64 prob (ps.take (pos.toNat + 1)) ⋆ R)) ml := by
                  rw [hptrEq]
                  have hml2 := hml'
                  rw [hsplit] at hml2
                  framecalc
                have hliLe : li.toNat ≤ (ps.drop (pos.toNat + 1)).length := by simp; omega
                have hdropLt : (ps.drop (pos.toNat + 1)).length < 2 ^ 59 := by simp; omega
              fcall hEval using hwmE
              rename_i r hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b mem2 hevalP
              ftactic =>
                have hml2 : (Bv64WorkMem work unit.toNat hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a
                    ix2_b ⋆ array64 prob ps ⋆ R) mem2 := by
                  rw [hsplit]; rw [hptrEq] at hm; framecalc
              fsteps_nogrp
              · tactic =>
                  exact hQ 0#64 hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b mem2 hml2
                    (fun h => absurd rfl h)
              · ftactic =>
                  obtain ⟨hwf2, hideal2, hext2, hstk2⟩ := hevalP hc
                  have hml2' : (Bv64WorkMem work unit.toNat hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a
                      ix2_b ⋆ (array64 prob ps ⋆ R)) mem2 := by framecalc using hml2
                  obtain ⟨hh2L, hp2L, htm2L, htc2L, htmpM2L, htmpC2L, hix2aL, hix2bL, hu64, hu58,
                      hsep2⟩ := bv64WorkMem_to_sep hml2'
                  clear hm hml2'
                fsteps_nogrp
                · tactic =>
                    exact hQ 0#64 hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b mem2 hml2
                      (fun h => absurd rfl h)
                · tactic =>
                    have : (hi + 1).toNat = hi.toNat + 1 := bv64_add1_toNat hi (by omega)
                    omega
                · tactic =>
                    rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ m3 pk4 hpk4 _ _
                    have hsp2 : hdr2.getD 2 0#64 = 1#64 := by
                      rw [← bv64_getElem_getD0 hdr2 (by omega : 16 / 8 < hdr2.length) rfl]; exact hc
                    have hnh2 : hdr2.getD 3 0#64 = hdr1.getD 3 0#64 := hext2.2.2.2.2.2.1
                    have hns2 : hdr2.getD 4 0#64 = 0#64 := (hstk2 rfl).1.trans hns1
                    have hhiB : ((256#64 + hi) * 8#64).toNat / 8 = 256 + hi.toNat := by
                      rw [bv64_add_mul8_div8 256#64 hi (by
                          rw [show (256#64 : BitVec 64).toNat =
                          256 from rfl]; omega)]; rfl
                    have hhiL : ((512#64 + hi) * 8#64).toNat / 8 = 512 + hi.toNat := by
                      rw [bv64_add_mul8_div8 512#64 hi (by
                          rw [show (512#64 : BitVec 64).toNat =
                          512 from rfl]; omega)]; rfl
                    have hpk1' : pk1 = hdr2.set (256 + hi.toNat) (hdr2.getD 64 0#64) := by
                      rw [hpk1, hhiB, bv64_getElem_getD0 hdr2 (by omega) rfl]
                    have hpk2' : pk2 = pk1.set (512 + hi.toNat) (hdr2.getD 128 0#64) := by
                      rw [hpk2, hhiL,
                        bv64_getElem_getD0 pk1 (by rw [hpk1']; simp [hh2L]) rfl,
                        hpk1', bv64_getD_set_ne _ _ _ _ (by omega)]
                    have hpk4' : pk4 = (((hdr2.set (256 + hi.toNat) (hdr2.getD 64 0#64)).set
                        (512 + hi.toNat) (hdr2.getD 128 0#64)).set 2 0#64).set
                        3 (BitVec.ofNat 64 hi.toNat + 1#64) := by
                      rw [hpk4, hpk3, hpk2', hpk1', BitVec.ofNat_toNat]; rfl
                    have hwm3 : (Bv64WorkMem work unit.toNat pk4 pool2 tm2 tc2 tmpM2 tmpC2
                        ix2_a ix2_b ⋆ array64 prob ps ⋆ R) m3 := by
                      have h : (Bv64WorkMem work unit.toNat pk4 pool2 tm2 tc2 tmpM2 tmpC2
                          ix2_a ix2_b ⋆ (array64 prob ps ⋆ R)) m3 :=
                        bv64WorkMem_of_sep (by rw [hpk4']; simp [hh2L]) hp2L htm2L htc2L
                          htmpM2L htmpC2L hix2aL hix2bL hu64 hu58 (by framecalc)
                      framecalc using h
                    obtain ⟨_, hp1L, htm1L, htc1L, _, _, _, _, _, _, _⟩ :=
                      bv64WorkMem_to_sep (by framecalc using hml' :
                        (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ⋆
                          (array64 prob ps ⋆ R)) ml)
                    have hpost := bv64_load_hyp_post hh2L hp1L hp2L htm1L htc1L htm2L htc2L
                      hwf1 hwf2 hext2 (by omega) (by rw [hnh1]) hnh2 hns2 hsp2 hpk4'
                    have hposNew : (pos + 1 + li).toNat = pos.toNat + 1 + li.toNat := by
                      rw [bv64_add_toNat _ li (by rw [bv64_add1_toNat pos (by omega)]; omega),
                        bv64_add1_toNat pos (by omega)]
                    have hhiNew : (hi + 1).toNat = hi.toNat + 1 := bv64_add1_toNat hi (by omega)
                    refine ⟨pk4, pool2, tm2, tc2, tmpM2, tmpC2, ix2_a, ix2_b, hwm3,
                      by omega, by omega, by omega, hpost.1, hpost.2.1, hpost.2.2.1,
                      by rw [hpost.2.2.2.1, BitVec.ofNat_toNat]; rfl, hpost.2.2.2.2.1, ?_,
                      fun ctx hhyps h hh => ?_⟩
                    · rw [hhiNew, skipExprsK_succ_end, hskip1,
                        skipOneExprK_wordStream ps pos.toNat hposLt, ← hliEq, hposNew]
                    · rw [hhiNew] at hhyps hh
                      rw [denoteHypsStreamK_split] at hhyps
                      by_cases hlt : h < hi.toNat
                      · rw [hpost.2.2.2.2.2.1 h hlt ctx]
                        exact hhyps1 ctx hhyps.1 h hlt
                      · have hhe : h = hi.toNat := by omega
                        subst hhe
                        rw [hpost.2.2.2.2.2.2 ctx]
                        have hs := (hstk2 rfl).2 ctx
                        rw [hsp2, hsp1] at hs
                        simp only [show (1#64 : BitVec 64).toNat = 1 from rfl,
                          show (0#64 : BitVec 64).toNat = 0 from rfl, bv64StkList] at hs
                        have hhead : bv64StkDen ctx hdr2 pool2 tm2 tc2 0 =
                            denoteExprK ctx li.toNat (wordStream (ps.drop (pos.toNat + 1))) := by
                          unfold denoteExprK; rw [← hs]
                        rw [hhead, hliEq, ← denoteHeadExprK_wordStream ctx ps pos.toNat hposLt,
                          ← hskip1]
                        exact hhyps.2
          · -- hi == m -> return pos
            fsteps_nogrp
            tactic =>
              have hhieq : hi.toNat = m.toNat := by omega
              have hhiEqBV : hi = m := BitVec.eq_of_toNat_eq hhieq
              refine hQ pos hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ml hml fun _ =>
                ⟨hposLe, hwf1, hideal1, hsp1, by rw [hnh1, hhiEqBV], by rw [← hhieq]; exact hskip1,
                 fun ctx hhyps h hh => hhyps1 ctx (by rw [hhieq]; exact hhyps) h (by omega)⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
