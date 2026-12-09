/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64MulProofs
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.CommRing.Bv64EvalProofs`: Profile A RPN Evaluator & Hypothesis Loader WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_bv64_eval_step_wp`
* `crp_bv64_eval_rpn_wp`
* `crp_bv64_load_hyps_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. `bv64StkList` & Pure Postcondition Helpers -/

private theorem eval_len_set {l : List (BitVec 64)} {i n : Nat} {v : BitVec 64}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

private theorem eval_eq_len_le {a b u : Nat} (h : a ≤ u) (he : b = u) : a ≤ b := he ▸ h

private theorem eval_eq_len_lt {a b u : Nat} (h : a < u) (he : b = u) : a < b := he ▸ h

private theorem eval_eq_of_lt_succ_not_lt {u i : Nat} (hu : u < i + 1) (hn : ¬u < i) : u = i :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp hu) (Nat.not_lt.mp hn)

private theorem eval_sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by framecalc

private theorem eval_sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by framecalc

private theorem eval_sep_swap1 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by framecalc

private theorem eval_sep_swap1_inv {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by framecalc

private theorem eval_sep_swap1_2r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ (B ⋆ C)) m := by framecalc

private theorem eval_sep_swap23 {W A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ (B ⋆ (A ⋆ R))) m) : (W ⋆ (A ⋆ B) ⋆ R) m := by framecalc

private theorem eval_sep_extract_mid {A B W R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (W ⋆ R)) m) : (W ⋆ B ⋆ (A ⋆ R)) m := by framecalc

private theorem eval_op0_hmtop_fit {unit mtop : BitVec 64} (hu : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hle : mtop.toNat ≤ 2 * unit.toNat) (hnc : ¬(2 * unit).toNat < (mtop + 2#64).toNat) :
    mtop.toNat + 2 ≤ 2 * unit.toNat := by
  have h2u : (2 * unit).toNat = 2 * unit.toNat := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hm2 : (mtop + 2#64).toNat = mtop.toNat + 2 :=
    bv64_add_toNat mtop 2#64 (by rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; omega)
  rw [h2u, hm2] at hnc
  exact Nat.not_lt.mp hnc

private theorem eval_lt_pow58 {u k : Nat}
    (hu : 2048 + 8 * u < 2 ^ 58) (hk : k ≤ u) : k < 2 ^ 59 := by
  omega

private theorem eval_lt_2p64 {u k : Nat}
    (hu : 2048 + 8 * u < 2 ^ 58) (hk : k ≤ u) : k < 2 ^ 64 :=
  Nat.lt_trans (eval_lt_pow58 hu hk) (by decide)

private theorem eval_hdr_op5_slots {sp : Nat} (h2 : 2 ≤ sp) (h64 : sp ≤ 64) :
    sp + 62 = 64 + (sp - 2) ∧ sp + 126 = 128 + (sp - 2) ∧ sp + 190 = 192 + (sp - 2) ∧
    sp + 63 = 64 + (sp - 1) ∧ sp + 127 = 128 + (sp - 1) ∧ sp + 191 = 192 + (sp - 1) := by
  omega

private theorem eval_hdr_op9_slots {sp : Nat} (h1 : 1 ≤ sp) (h64 : sp ≤ 64) :
    sp + 63 = 64 + (sp - 1) ∧ sp + 127 = 128 + (sp - 1) ∧ sp + 191 = 192 + (sp - 1) := by
  omega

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
    dsimp only [bv64StkList]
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
  obtain ⟨hg0, hg1, hg2, hg3, hg4, hgB, hgL, hgI, hgStk, hgHyp, hgStp⟩ :=
    hdr_set6_push_slots (sp := sp) (v0 := mtop') (v1 := ttop') (v2 := base')
      (v3 := len') (v4 := id') (v5 := hdr.getD 2 0#64 + 1#64) hhL hspLt
  rw [← hhdr'] at hg0 hg1 hg2 hg3 hg4 hgB hgL hgI hgStk hgHyp hgStp
  have hp0' : pool'.getD 0 0#64 = 0#64 := by
    rw [list_getD_prefix 0#64 hpPref hwf.1 (by have := hwf.2.1; omega) (by omega)]
    exact hwf.2.2.1
  have hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef' := by
    rcases hwf with ⟨hm1, _, _, _, _, hnh, hns, _, hstk, hhyp, hstp⟩
    refine ⟨by rw [hg0]; omega, by rw [hg0]; exact hmU, hp0',
      by rw [hg1]; exact htU, by rw [hg2, hsp1]; omega,
      by rw [hg3]; exact hnh, by rw [hg4]; exact hns,
      fun k hk => by rw [hg0]; rw [hg1] at hk; exact hmV' k hk,
      fun s hs => by
        rw [hg2, hsp1] at hs; rw [hg1]
        by_cases hlt : s < sp
        · obtain ⟨a, b, c⟩ := hgStk s hlt; rw [a, b, c]
          have hss := hstk s hlt; exact ⟨by omega, hss.2⟩
        · have hse : s = sp := by omega
          subst hse; rw [hgB, hgL, hgI]; exact ⟨hbnd', hid01⟩,
      fun h hh => by
        rw [hg3] at hh; obtain ⟨a, b⟩ := hgHyp h; rw [a, b, hg1]
        have := hhyp h hh; omega,
      fun t ht => by
        rw [hg4] at ht; obtain ⟨a, b⟩ := hgStp t; rw [a, b, hg1]
        have := hstp t ht; omega⟩
  have hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef' :=
    ⟨by rw [hg0]; exact hmLe, by rw [hg1]; exact htLe, hpPref, htmPref, htcPref,
      hg3, by rw [hg4]; exact Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have hideal' : Bv64IdealSound hdr' pool' tmon' tcoef' := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 :=
      fun h hh => by
        rw [← bv64Extends_hypDen hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' hh ctx]
        exact hhyps h (by rw [hg3]; exact hh)
    have hb := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2, hsp1] at hs
      by_cases hlt : s < sp
      · obtain ⟨a, b, c⟩ := hgStk s hlt; rw [c] at hid
        rw [bv64Extends_stkDen hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' hlt a b ctx]
        exact hb.1 s hlt hid
      · have hse : s = sp := by omega
        subst hse; rw [hgI] at hid; unfold bv64StkDen; rw [hgB, hgL]; exact hidSound ctx hhyps0 hid
    · rw [hg4] at ht
      rw [bv64Extends_stepDen hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' ht ctx]
      exact hb.2 t ht
  refine ⟨hwf', hideal', hext, hg4, by rw [hg2, hsp1], fun ctx => ?_⟩
  rw [hg2, hsp1]
  dsimp only [bv64StkList]
  congr 1
  · unfold bv64StkDen; rw [hgB, hgL]
  · exact bv64StkList_ext hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' ctx sp (Nat.le_refl _)
      fun s hs => ⟨(hgStk s hs).1, (hgStk s hs).2.1⟩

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
    rw [bv64_sub_ofNat_toNat _ 1 (by omega)]; dsimp only [sp2]; omega
  obtain ⟨⟨hg0, hg3, hg4, hgHyp, hgStp⟩, hg1, _, hg2, hgB, hgL, hgI, hgStk⟩ :=
    hdr_set4_op5_slots (sp2 := sp2) (v2 := hdr.getD 2 0#64 - 1#64)
      (v3 := hdr1.getD 5 0#64) (v4 := hdr1.getD 6 0#64) (v5 := aid ||| bid) hh1L (by omega)
  rw [← hhdr'] at hg0 hg3 hg4 hgHyp hgStp hg1 hg2 hgB hgL hgI hgStk
  have ha01 : aid = 0#64 ∨ aid = 1#64 := by
    rw [haid]; exact (hwf.2.2.2.2.2.2.2.2.1 sp2 (by omega)).2
  have hb01 : bid = 0#64 ∨ bid = 1#64 := by
    rw [hbid]; exact (hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1) (by omega)).2
  have hbor := bv64_bor_ideal_eq1 ha01 hb01
  have hwf' : Bv64StateWf unit hdr' pool1 tm1 tc1 := by
    rcases hwf1 with ⟨hm1, hmle, hp0, ht1, _, hnh, hns, hmV, hstk, hhyp, hstp⟩
    refine ⟨by rw [hg0]; exact hm1, by rw [hg0]; exact hmle, hp0,
      by rw [hg1]; exact ht1, by rw [hg2, hspSub]; omega,
      by rw [hg3]; exact hnh, by rw [hg4]; exact hns,
      fun k hk => by rw [hg0]; rw [hg1] at hk; exact hmV k hk,
      fun s hs => by
        rw [hg2, hspSub] at hs; rw [hg1]
        by_cases hlt : s < sp2
        · obtain ⟨a, b, c⟩ := hgStk s hlt; rw [a, b, c]
          exact hstk s (by rw [hspEq1]; omega)
        · have hse : s = sp2 := by omega
          subst hse; rw [hgB, hgL, hgI]; exact ⟨h56, hbor.1⟩,
      fun h hh => by
        rw [hg3] at hh; obtain ⟨a, b⟩ := hgHyp h; rw [a, b, hg1]; exact hhyp h hh,
      fun t ht => by
        rw [hg4] at ht; obtain ⟨a, b⟩ := hgStp t; rw [a, b, hg1]; exact hstp t ht⟩
  have hext1' : Bv64Extends hdr1 pool1 tm1 tc1 hdr' pool1 tm1 tc1 :=
    ⟨by rw [hg0]; exact Nat.le_refl _, by rw [hg1]; exact Nat.le_refl _, rfl, rfl, rfl,
      hg3, by rw [hg4]; exact Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have hext := bv64Extends_trans hext1 hext1'
  have hideal' : Bv64IdealSound hdr' pool1 tm1 tc1 := by
    intro ctx hhyps
    have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, bv64HypDen ctx hdr1 pool1 tm1 tc1 h = 0#64 :=
      fun h hh => by
        rw [← bv64Extends_hypDen hwf1 hp1L hp1L htm1L htm1L htc1L htc1L hext1' hwf' hh ctx]
        exact hhyps h (by rw [hg3]; exact hh)
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 :=
      fun h hh => by
        rw [← bv64Extends_hypDen hwf hpL hp1L htmL htm1L htcL htc1L hext1 hwf1 hh ctx]
        exact hhyps1 h (by rw [hext1.2.2.2.2.2.1]; exact hh)
    have hb1 := hideal1 ctx hhyps1
    have hb0 := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2, hspSub] at hs
      by_cases hlt : s < sp2
      · obtain ⟨a, b, c⟩ := hgStk s hlt; rw [c] at hid
        rw [bv64Extends_stkDen hwf1 hp1L hp1L htm1L htm1L htc1L htc1L hext1' hwf'
          (by rw [hspEq1]; omega) a b ctx]
        exact hb1.1 s (by rw [hspEq1]; omega) hid
      · have hse : s = sp2 := by omega
        subst hse; rw [hgI] at hid; unfold bv64StkDen; rw [hgB, hgL, hden ctx]
        rcases hbor.2.mp hid with rfl | rfl
        · rw [hb0.1 sp2 (by omega) (by rw [← haid]), BitVec.zero_mul]
        · rw [hb0.1 ((hdr.getD 2 0#64).toNat - 1) (by omega) (by rw [← hbid]), BitVec.mul_zero]
    · rw [hg4] at ht
      rw [bv64Extends_stepDen hwf1 hp1L hp1L htm1L htm1L htc1L htc1L hext1' hwf' ht ctx]
      exact hb1.2 t ht
  refine ⟨hwf', hideal', hext, hg4.trans hnsEq1, fun ctx => ?_⟩
  rw [hg2, hspSub]
  dsimp only [bv64StkList]
  congr 1
  · unfold bv64StkDen; rw [hgB, hgL]; exact hden ctx
  · exact bv64StkList_ext hwf hpL hp1L htmL htm1L htcL htc1L hext hwf' ctx sp2 (by omega)
      fun s hs => ⟨(hgStk s hs).1.trans (hstk1 s (by omega)).1,
        (hgStk s hs).2.1.trans (hstk1 s (by omega)).2.1⟩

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
  have hspSub : (hdr.getD 2 0#64 - 1#64).toNat = sp - 1 := bv64_sub_ofNat_toNat _ 1 hsp1
  obtain ⟨hg0, hg1, hg2, hg3, hg4, _, hgSB, hgSL, hgStk, hgHyp, hgStp⟩ :=
    hdr_set4_op9_slots (ns := ns) (v1 := hdr.getD (64 + (sp - 1)) 0#64)
      (v2 := hdr.getD (128 + (sp - 1)) 0#64) (v3 := hdr.getD 4 0#64 + 1#64)
      (v4 := hdr.getD 2 0#64 - 1#64) hhL hnsLt
  rw [← hhdr'] at hg0 hg1 hg2 hg3 hg4 hgSB hgSL hgStk hgHyp hgStp
  have hwf' : Bv64StateWf unit hdr' pool tmon tcoef := by
    rcases hwf with ⟨hm1, hmle, hp0, ht1, _, hnh, _, hmV, hstk, hhyp, hstp⟩
    refine ⟨by rw [hg0]; exact hm1, by rw [hg0]; exact hmle, hp0,
      by rw [hg1]; exact ht1, by rw [hg2, hspSub]; omega,
      by rw [hg3]; exact hnh, by rw [hg4, hns1]; omega,
      fun k hk => by rw [hg0]; rw [hg1] at hk; exact hmV k hk,
      fun s hs => by
        rw [hg2, hspSub] at hs
        obtain ⟨a, b, c⟩ := hgStk s (by omega); rw [a, b, c, hg1]
        exact hstk s (by omega),
      fun h hh => by
        rw [hg3] at hh; obtain ⟨a, b⟩ := hgHyp h (by omega); rw [a, b, hg1]; exact hhyp h hh,
      fun t ht => by
        rw [hg4, hns1] at ht; rw [hg1]
        by_cases hlt : t < ns
        · obtain ⟨a, b⟩ := hgStp t hlt; rw [a, b]; exact hstp t hlt
        · have hte : t = ns := by omega
          subst hte; rw [hgSB, hgSL]; exact (hstk (sp - 1) (by omega)).1⟩
  have hext : Bv64Extends hdr pool tmon tcoef hdr' pool tmon tcoef :=
    ⟨by rw [hg0]; exact Nat.le_refl _, by rw [hg1]; exact Nat.le_refl _, rfl, rfl, rfl,
      hg3, by rw [hg4, hns1]; omega,
      fun h hh => hgHyp h (by omega), fun t ht => hgStp t ht⟩
  have hideal' : Bv64IdealSound hdr' pool tmon tcoef := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 :=
      fun h hh => by
        rw [← bv64Extends_hypDen hwf hpL hpL htmL htmL htcL htcL hext hwf' hh ctx]
        exact hhyps h (by rw [hg3]; exact hh)
    have hb := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2, hspSub] at hs
      obtain ⟨a, b, c⟩ := hgStk s (by omega); rw [c] at hid
      rw [bv64Extends_stkDen hwf hpL hpL htmL htmL htcL htcL hext hwf' (by omega) a b ctx]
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
  have hpkP2L : pkP2.length = 2 * unit := by
    rw [hpkP2]; exact eval_len_set (eval_len_set hpL)
  have hpkML : pkM.length = unit := by rw [hpkM]; exact eval_len_set htmL
  have hpkCL : pkC.length = unit := by rw [hpkC]; exact eval_len_set htcL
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
    rw [hdr_set_noop hdr 0 (by omega), hdr_set_noop hdr 1 (by omega), hpkH4]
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
    rw [hdr_set_noop hdr 0 (by omega), hpkH5]
  have hpkML : pkM.length = unit := by rw [hpkM]; exact eval_len_set htmL
  have hpkCL : pkC.length = unit := by rw [hpkC]; exact eval_len_set htcL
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
    dsimp only [bv64StkList]
    rw [show (hdr.getD 2 0#64).toNat - 2 + 1 = (hdr.getD 2 0#64).toNat - 1 by omega]
  have htl := bv64StkList_ext hwf hpL hpL htmL htm'L htcL htc'L hext' hwf' ctx
    ((hdr.getD 2 0#64).toNat - 2) (by omega) (fun s hs => ⟨(hstk' s hs).1, (hstk' s hs).2.1⟩)
  rcases hop with ⟨rfl, hop2⟩ | ⟨rfl, hop3⟩
  · rw [hsp1, (rpnStepK_op ctx w _).2.2.1 hop2 _ _ _ hstk0]
    dsimp only [bv64StkList]; rw [htl]; congr 1; simpa using htop ctx
  · rw [hsp1, (rpnStepK_op ctx w _).2.2.2.1 hop3 _ _ _ hstk0]
    dsimp only [bv64StkList]; rw [htl]; congr 1; simpa using htop ctx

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
    conv => lhs; rw [hspEq]; dsimp only [bv64StkList]
  have htl := bv64StkList_ext hwf hpL hp'L htmL htm'L htcL htc'L hext' hwf' ctx
    ((hdr.getD 2 0#64).toNat - 1) (by omega) (fun s hs => ⟨(hstk' s hs).1, (hstk' s hs).2.1⟩)
  rcases hop with ⟨hop4, htop⟩ | ⟨hop6, htop⟩
  · rw [hsp', (rpnStepK_op ctx w _).2.2.2.2.1 hop4 _ _ hstk0]
    conv => lhs; rw [hspEq]; dsimp only [bv64StkList]
    rw [htop ctx, htl]
  · rw [hsp', (rpnStepK_op ctx w _).2.2.2.2.2.2 hop6 _ _ hstk0]
    conv => lhs; rw [hspEq]; dsimp only [bv64StkList]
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
    rw [hdr_set_noop hdr 0 (by omega), hdr_set_noop hdr 1 (by omega), hpk4]
  have hpost := bv64_eval_push_post hhL hpL hpL htmL htmL htcL htcL hwf hideal
    hspLt (Nat.le_refl _) hwf.2.1 rfl (Nat.le_refl _) hwf.2.2.2.1 rfl rfl
    hwf.2.2.2.2.2.2.2.1 hbnd (Or.inr rfl) (fun ctx hh _ => hzero ctx hh) hfull
  exact ⟨hpost.1, hpost.2.1, hpost.2.2.1⟩

private theorem bv64_eval_op0_wrap {work unit mtop ttop sp w allow_cert : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 pkP1 pkP2 pkM pkC
      pkH1 pkH2 pkH3 pkH4 pkH5 pkH6 : List (BitVec 64)}
    {pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {R : Mem 64 → Prop} {mF : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    (hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit.toNat)
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htmpML : tmpMon.length = unit.toNat) (htmpCL : tmpCoef.length = unit.toNat)
    (hixL : ix.length = unit.toNat) (hix2L : ix2.length = unit.toNat)
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hwf : Bv64StateWf unit.toNat hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hop0 : (w &&& 255#64).toNat = 0) (hargLt : (w >>> 8#64).toNat < 2 ^ 32)
    (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (hmtopFit : (hdr.getD 0 0#64).toNat + 2 ≤ 2 * unit.toNat)
    (httLt : (hdr.getD 1 0#64).toNat < unit.toNat)
    (hmEq : mtop = hdr.getD 0 0#64) (htEq : ttop = hdr.getD 1 0#64)
    (hsEq : sp = hdr.getD 2 0#64)
    (hpkP1 : pkP1 = pool.set mtop.toNat 1#64)
    (hpkP2 : pkP2 = pkP1.set (mtop.toNat + 1) (packMonWord (w >>> 8#64) 1#64))
    (hpkM : pkM = tmon.set ttop.toNat mtop) (hpkC : pkC = tcoef.set ttop.toNat 1#64)
    (hpkH1 : pkH1 = hdr.set 0 (mtop + 2#64))
    (hpkH2 : pkH2 = pkH1.set 1 (ttop + 1#64))
    (hpkH3 : pkH3 = pkH2.set (sp.toNat + 64) ttop)
    (hpkH4 : pkH4 = pkH3.set (sp.toNat + 128) 1#64)
    (hpkH5 : pkH5 = pkH4.set (sp.toNat + 192) 0#64)
    (hpkH6 : pkH6 = pkH5.set 2 (sp + 1#64))
    (hmF : (array64 work pkH6 ⋆ array64 pP pkP2 ⋆ array64 pTM pkM ⋆ array64 pTC pkC ⋆
      array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆ array64 pIx2 ix2 ⋆ R) mF)
    (hQ : ∀ (r : BitVec 64) (hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' : List (BitVec 64))
      (mem' : Mem 64),
      (Bv64WorkMem work unit.toNat hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' ⋆ R) mem' →
      (r ≠ 0#64 → Bv64StateWf unit.toNat hdr' pool' tm' tc' ∧ Bv64IdealSound hdr' pool' tm' tc' ∧
        Bv64Extends hdr pool tmon tcoef hdr' pool' tm' tc' ∧ (allow_cert = 0#64 → hdr'.getD 4 0#64 =
          hdr.getD 4 0#64 ∧ ∀ ctx : Context (BitVec 64),
          bv64StkList ctx hdr' pool' tm' tc' (hdr'.getD 2 0#64).toNat =
            rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat))) →
      Q (r, ()) mem') :
    Q (1#64, ()) mF := by
  have hpkP2' : pkP2 = (pool.set mtop.toNat 1#64).set (mtop.toNat + 1)
      (packMonWord (w >>> 8#64) 1#64) := by rw [hpkP2, hpkP1]
  have hpkH6' : pkH6 = (((((hdr.set 0 (mtop + 2#64)).set 1 (ttop + 1#64)).set
      (64 + (hdr.getD 2 0#64).toNat) ttop).set (128 + (hdr.getD 2 0#64).toNat) 1#64).set
      (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
    rw [hpkH6, hpkH5, hpkH4, hpkH3, hpkH2, hpkH1, hsEq,
      Nat.add_comm _ 64, Nat.add_comm _ 128, Nat.add_comm _ 192]
  have hwmF : (Bv64WorkMem work unit.toNat pkH6 pkP2 pkM pkC tmpMon tmpCoef ix ix2 ⋆ R) mF :=
    bv64WorkMem_of_ptrs hptrs (hpkH6' ▸ eval_len_set (eval_len_set (eval_len_set
      (eval_len_set (eval_len_set (eval_len_set hhL))))))
      (hpkP2' ▸ eval_len_set (eval_len_set hpL)) (hpkM ▸ eval_len_set htmL)
      (hpkC ▸ eval_len_set htcL) htmpML htmpCL hixL hix2L hu64 hu58 hmF
  have hpost := bv64_eval_op0_finish hhL hpL htmL htcL hwf hideal hu58 hop0 hargLt
    hspLt hmtopFit httLt hmEq htEq hpkP2' hpkM hpkC hpkH6'
  exact hQ 1#64 pkH6 pkP2 pkM pkC tmpMon tmpCoef ix ix2 mF hwmF fun _ =>
    ⟨hpost.1, hpost.2.1, hpost.2.2.1, fun _ => hpost.2.2.2⟩

private theorem bv64_eval_op1z_wrap {work unit w allow_cert : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 pkH1 pkH2 pkH3 pkH4 : List (BitVec 64)}
    {pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {R : Mem 64 → Prop} {mF : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    (hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit.toNat)
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htmpML : tmpMon.length = unit.toNat) (htmpCL : tmpCoef.length = unit.toNat)
    (hixL : ix.length = unit.toNat) (hix2L : ix2.length = unit.toNat)
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hwf : Bv64StateWf unit.toNat hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hop1 : (w &&& 255#64).toNat = 1) (hcw : w.sshiftRight 8 = 0#64)
    (hspLt : (hdr.getD 2 0#64).toNat < 64)
    {h1L : 1 < hdr.length} {h2L : 2 < hdr.length}
    (hpkH1 : pkH1 = hdr.set ((hdr[2]'h2L).toNat + 64) (hdr[1]'h1L))
    (hpkH2 : pkH2 = pkH1.set ((hdr[2]'h2L).toNat + 128) 0#64)
    (hpkH3 : pkH3 = pkH2.set ((hdr[2]'h2L).toNat + 192) 0#64)
    (hpkH4 : pkH4 = pkH3.set 2 (hdr[2]'h2L + 1#64))
    (hmF : (array64 work pkH4 ⋆ array64 pP pool ⋆ array64 pTM tmon ⋆ array64 pTC tcoef ⋆
      array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆ array64 pIx2 ix2 ⋆ R) mF)
    (hQ : ∀ (r : BitVec 64) (hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' : List (BitVec 64))
      (mem' : Mem 64),
      (Bv64WorkMem work unit.toNat hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' ⋆ R) mem' →
      (r ≠ 0#64 → Bv64StateWf unit.toNat hdr' pool' tm' tc' ∧ Bv64IdealSound hdr' pool' tm' tc' ∧
        Bv64Extends hdr pool tmon tcoef hdr' pool' tm' tc' ∧ (allow_cert = 0#64 → hdr'.getD 4 0#64 =
          hdr.getD 4 0#64 ∧ ∀ ctx : Context (BitVec 64),
          bv64StkList ctx hdr' pool' tm' tc' (hdr'.getD 2 0#64).toNat =
            rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat))) →
      Q (r, ()) mem') :
    Q (1#64, ()) mF := by
  have hsEq : hdr[2]'h2L = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr h2L rfl
  have htEq : hdr[1]'h1L = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr h1L rfl
  have hpkH4' : pkH4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat) (hdr.getD 1 0#64)).set
      (128 + (hdr.getD 2 0#64).toNat) 0#64).set (192 + (hdr.getD 2 0#64).toNat) 0#64).set
      2 (hdr.getD 2 0#64 + 1#64) := by
    rw [hpkH4, hpkH3, hpkH2, hpkH1, hsEq, htEq,
      Nat.add_comm _ 64, Nat.add_comm _ 128, Nat.add_comm _ 192]
  have hwmF : (Bv64WorkMem work unit.toNat pkH4 pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mF :=
    bv64WorkMem_of_ptrs hptrs
      (hpkH4' ▸ eval_len_set (eval_len_set (eval_len_set (eval_len_set hhL))))
      hpL htmL htcL htmpML htmpCL hixL hix2L hu64 hu58 hmF
  have hpost := bv64_eval_op1z_finish hhL hpL htmL htcL hwf hideal hop1 hcw hspLt rfl hpkH4'
  exact hQ 1#64 pkH4 pool tmon tcoef tmpMon tmpCoef ix ix2 mF hwmF fun _ =>
    ⟨hpost.1, hpost.2.1, hpost.2.2.1, fun _ => hpost.2.2.2⟩

private theorem bv64_eval_op1nz_wrap {work unit w allow_cert : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 pkM pkC pkH1 pkH2 pkH3 pkH4 pkH5 : List (BitVec 64)}
    {pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {R : Mem 64 → Prop} {mF : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    (hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit.toNat)
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htmpML : tmpMon.length = unit.toNat) (htmpCL : tmpCoef.length = unit.toNat)
    (hixL : ix.length = unit.toNat) (hix2L : ix2.length = unit.toNat)
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hwf : Bv64StateWf unit.toNat hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hop1 : (w &&& 255#64).toNat = 1)
    (hspLt : (hdr.getD 2 0#64).toNat < 64) (httLt : (hdr.getD 1 0#64).toNat < unit.toNat)
    {h1L : 1 < hdr.length} {h2L : 2 < hdr.length}
    (hpkM : pkM = tmon.set (hdr[1]'h1L).toNat 0#64)
    (hpkC : pkC = tcoef.set (hdr[1]'h1L).toNat (w.sshiftRight 8))
    (hpkH1 : pkH1 = hdr.set 1 (hdr[1]'h1L + 1#64))
    (hpkH2 : pkH2 = pkH1.set ((hdr[2]'h2L).toNat + 64) (hdr[1]'h1L))
    (hpkH3 : pkH3 = pkH2.set ((hdr[2]'h2L).toNat + 128) 1#64)
    (hpkH4 : pkH4 = pkH3.set ((hdr[2]'h2L).toNat + 192) 0#64)
    (hpkH5 : pkH5 = pkH4.set 2 (hdr[2]'h2L + 1#64))
    (hmF : (array64 work pkH5 ⋆ array64 pP pool ⋆ array64 pTM pkM ⋆ array64 pTC pkC ⋆
      array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆ array64 pIx2 ix2 ⋆ R) mF)
    (hQ : ∀ (r : BitVec 64) (hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' : List (BitVec 64))
      (mem' : Mem 64),
      (Bv64WorkMem work unit.toNat hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' ⋆ R) mem' →
      (r ≠ 0#64 → Bv64StateWf unit.toNat hdr' pool' tm' tc' ∧ Bv64IdealSound hdr' pool' tm' tc' ∧
        Bv64Extends hdr pool tmon tcoef hdr' pool' tm' tc' ∧ (allow_cert = 0#64 → hdr'.getD 4 0#64 =
          hdr.getD 4 0#64 ∧ ∀ ctx : Context (BitVec 64),
          bv64StkList ctx hdr' pool' tm' tc' (hdr'.getD 2 0#64).toNat =
            rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat))) →
      Q (r, ()) mem') :
    Q (1#64, ()) mF := by
  have hsEq : hdr[2]'h2L = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr h2L rfl
  have htEq : hdr[1]'h1L = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr h1L rfl
  have hpkM' : pkM = tmon.set (hdr.getD 1 0#64).toNat 0#64 := by rw [hpkM, htEq]
  have hpkC' : pkC = tcoef.set (hdr.getD 1 0#64).toNat (w.sshiftRight 8) := by rw [hpkC, htEq]
  have hpkH5' : pkH5 = ((((hdr.set 1 (hdr.getD 1 0#64 + 1#64)).set
      (64 + (hdr.getD 2 0#64).toNat) (hdr.getD 1 0#64)).set
      (128 + (hdr.getD 2 0#64).toNat) 1#64).set
      (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
    rw [hpkH5, hpkH4, hpkH3, hpkH2, hpkH1, hsEq, htEq,
      Nat.add_comm _ 64, Nat.add_comm _ 128, Nat.add_comm _ 192]
  have hwmF : (Bv64WorkMem work unit.toNat pkH5 pool pkM pkC tmpMon tmpCoef ix ix2 ⋆ R) mF :=
    bv64WorkMem_of_ptrs hptrs (hpkH5' ▸ eval_len_set (eval_len_set (eval_len_set (eval_len_set
      (eval_len_set hhL))))) hpL (hpkM' ▸ eval_len_set htmL) (hpkC' ▸ eval_len_set htcL)
      htmpML htmpCL hixL hix2L hu64 hu58 hmF
  have hpost := bv64_eval_op1nz_finish hhL hpL htmL htcL hwf hideal hu58 hop1 hspLt httLt
    rfl hpkM' hpkC' hpkH5'
  exact hQ 1#64 pkH5 pool pkM pkC tmpMon tmpCoef ix ix2 mF hwmF fun _ =>
    ⟨hpost.1, hpost.2.1, hpost.2.2.1, fun _ => hpost.2.2.2⟩

private theorem crp_bv64_eval_step_op01_wp (Γ : Env) :
    ∀ (work unit w allow_cert : BitVec 64) m Q X, (w &&& 255#64).toNat < 2 →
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
  dsimp only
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
        have hptrs := bv64PtrsEq_mk hpP.symm hpTM.symm hpTC.symm hpTmpM.symm hpTmpC.symm
          hpIx.symm hpIx2.symm
        clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hm
        sym =>
          fsteps
          · tactic => exact hfail
          · tactic => exact hfail
          · tactic => exact hfail
          · tactic => exact hfail
          · ftactic =>
              rename_i _ hcArg hcSp hcM
              have hcT := hc
              have hargLt : (w >>> 8#64).toNat < 2 ^ 32 := by
                change ¬(4294967296#64 : BitVec 64).toNat ≤ (w >>> (8 : Nat)).toNat at hcArg
                rw [BitVec.ushiftRight_eq']
                exact Nat.lt_of_not_le hcArg
              have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                rw [bv64_getElem_getD0 hdr (hhL ▸ by decide : 2 < hdr.length) rfl] at hcSp
                change ¬64 ≤ (hdr.getD 2 0#64).toNat at hcSp
                exact Nat.lt_of_not_le hcSp
              have hmtopFit : (hdr.getD 0 0#64).toNat + 2 ≤ 2 * unit.toNat := by
                rw [bv64_getElem_getD0 hdr (hhL ▸ by decide : 0 < hdr.length) rfl] at hcM
                exact eval_op0_hmtop_fit hu58 hmtopLe hcM
              have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := by
                rw [bv64_getElem_getD0 hdr (hhL ▸ by decide : 1 < hdr.length) rfl] at hcT
                change ¬unit.toNat ≤ (hdr.getD 1 0#64).toNat at hcT
                exact Nat.lt_of_not_le hcT
              generalize hmV : hdr[0]'(hhL ▸ by decide) = mtop at ⊢
              generalize htV : hdr[1]'(hhL ▸ by decide) = ttop at ⊢
              generalize hsV : hdr[2]'(hhL ▸ by decide) = sp at ⊢
              have hmEq : mtop = hdr.getD 0 0#64 :=
                hmV.symm.trans (bv64_getElem_getD0 hdr (hhL ▸ by decide) rfl)
              have htEq : ttop = hdr.getD 1 0#64 :=
                htV.symm.trans (bv64_getElem_getD0 hdr (hhL ▸ by decide) rfl)
              have hsEq : sp = hdr.getD 2 0#64 :=
                hsV.symm.trans (bv64_getElem_getD0 hdr (hhL ▸ by decide) rfl)
              have hmLt1 : mtop.toNat + 1 < pool.length :=
                Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (eval_eq_len_le (hmEq ▸ hmtopFit) hpL)
              have htLt : ttop.toNat < tmon.length :=
                eval_eq_len_lt (htEq ▸ httLt) htmL
              have hspLt' : sp.toNat < 64 := by rw [hsEq]; exact hspLt
            fsteps
            tactic =>
              rename_i _ pkP1 hpkP1 _ _ _ pkP2 hpkP2 _ _ _ pkM hpkM _ _ _ pkC hpkC _ _
                _ pkH1 hpkH1 _ _ _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ _ pkH4 hpkH4 _ _
                _ pkH5 hpkH5 _ _ mF pkH6 hpkH6 _ _
              exact bv64_eval_op0_wrap hptrs hhL hpL htmL htcL htmpML htmpCL hixL hix2L hu64 hu58
                hwf hideal hop0 hargLt hspLt hmtopFit httLt hmEq htEq hsEq hpkP1 hpkP2 hpkM hpkC
                hpkH1 hpkH2 hpkH3 hpkH4 hpkH5 hpkH6 (by framecalc) hQ
    · -- op == 1 (PUSH_INT64, since op < 2 and op != 0)
      tactic =>
        have hopNe0 : (w &&& 255#64).toNat ≠ 0 := fun hz =>
          hc (BitVec.eq_of_toNat_eq (by rw [show (w &&& 255) = (w &&& 255#64) from rfl, hz]; rfl))
        have hop1 : (w &&& 255#64).toNat = 1 :=
          Nat.le_antisymm (Nat.le_of_lt_succ hopLt2) (Nat.pos_of_ne_zero hopNe0)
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
              have hptrs := bv64PtrsEq_mk hpP.symm hpTM.symm hpTC.symm hpTmpM.symm hpTmpC.symm
                hpIx.symm hpIx2.symm
              clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hm
              sym =>
                fsteps
                · tactic => exact hfail
                · tactic => exact hfail
                · -- c == 0 (already stepped to return 1!)
                  tactic =>
                    rename_i _ hcSp _ _ pkH1 hpkH1 _ _ _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ mF pkH4
                        hpkH4 _ _
                    have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                      rw [bv64_getElem_getD0 hdr (hhL ▸ by decide : 2 < hdr.length) rfl] at hcSp
                      exact Nat.lt_of_not_le hcSp
                    exact bv64_eval_op1z_wrap hptrs hhL hpL htmL htcL htmpML htmpCL hixL hix2L
                      hu64 hu58 hwf hideal hop1 hc hspLt hpkH1 hpkH2 hpkH3 hpkH4 (by framecalc) hQ
                · -- c != 0 (already stepped to return 1!)
                  tactic =>
                    rename_i hcSp hcT _ pkM hpkM _ _ _ pkC hpkC _ _ _ pkH1 hpkH1 _ _
                      _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ _ pkH4 hpkH4 _ _ mF pkH5 hpkH5 _ _
                    have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                      rw [bv64_getElem_getD0 hdr (hhL ▸ by decide : 2 < hdr.length) rfl] at hcSp
                      exact Nat.lt_of_not_le hcSp
                    have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := by
                      rw [bv64_getElem_getD0 hdr (hhL ▸ by decide : 1 < hdr.length) rfl] at hcT
                      exact Nat.lt_of_not_le hcT
                    exact bv64_eval_op1nz_wrap hptrs hhL hpL htmL htcL htmpML htmpCL hixL hix2L
                      hu64 hu58 hwf hideal hop1 hspLt httLt hpkM hpkC hpkH1 hpkH2 hpkH3 hpkH4
                      hpkH5 (by framecalc) hQ

private theorem bv64_eval_op23_ret {work unit : BitVec 64}
    {hdr pool tmon tcoef hdr' tm' tc' tmpM' tmpC' ix' ix2' : List (BitVec 64)}
    {r w neg_b allow_cert : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    (hpL : pool.length = 2 * unit.toNat) (htmL : tmon.length = unit.toNat)
    (htcL : tcoef.length = unit.toNat) (hwf : Bv64StateWf unit.toNat hdr pool tmon tcoef)
    (hm' : (Bv64WorkMem work unit.toNat hdr' pool tm' tc' tmpM' tmpC' ix' ix2' ⋆ R) m')
    (hop : (neg_b = 0#64 ∧ (w &&& 255#64).toNat = 2) ∨ (neg_b = 1#64 ∧ (w &&& 255#64).toNat = 3))
    (hpost : r ≠ 0#64 →
      2 ≤ (hdr.getD 2 0#64).toNat ∧ Bv64StateWf unit.toNat hdr' pool tm' tc' ∧
      Bv64IdealSound hdr' pool tm' tc' ∧ Bv64Extends hdr pool tmon tcoef hdr' pool tm' tc' ∧
      (hdr'.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1 ∧
      hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
      (∀ s < (hdr.getD 2 0#64).toNat - 2,
        hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
        hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
      ∀ ctx : Context (BitVec 64),
        bv64StkDen ctx hdr' pool tm' tc' ((hdr.getD 2 0#64).toNat - 2) =
          if neg_b ≠ 0#64 then
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) -
              bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)
          else
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) +
              bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1))
    (hQ : ∀ (r : BitVec 64) (hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' : List (BitVec 64))
      (mem' : Mem 64),
      (Bv64WorkMem work unit.toNat hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' ⋆ R) mem' →
      (r ≠ 0#64 → Bv64StateWf unit.toNat hdr' pool' tm' tc' ∧ Bv64IdealSound hdr' pool' tm' tc' ∧
        Bv64Extends hdr pool tmon tcoef hdr' pool' tm' tc' ∧ (allow_cert = 0#64 → hdr'.getD 4 0#64 =
          hdr.getD 4 0#64 ∧ ∀ ctx : Context (BitVec 64),
          bv64StkList ctx hdr' pool' tm' tc' (hdr'.getD 2 0#64).toNat =
            rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat))) →
      Q (r, ()) mem') :
    Q (r, ()) m' := by
  refine hQ r hdr' pool tm' tc' tmpM' tmpC' ix' ix2' m' hm' fun hr => ?_
  obtain ⟨hsp2, hwf', hideal', hext', hsp', hns', hstk', htop⟩ := hpost hr
  obtain ⟨_, _, htm'L, htc'L, _, _, _, _, _, _, _⟩ := bv64WorkMem_to_sep hm'
  exact ⟨hwf', hideal', hext', fun _ => ⟨hns',
    bv64_eval_addsub_stk hpL htmL htm'L htcL htc'L hwf hwf' hext' hsp2 hsp'
      hstk' htop hop⟩⟩

private theorem bv64_eval_op46_ret {work unit : BitVec 64}
    {hdr pool tmon tcoef hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' : List (BitVec 64)}
    {r w allow_cert : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    (hpL : pool.length = 2 * unit.toNat) (htmL : tmon.length = unit.toNat)
    (htcL : tcoef.length = unit.toNat) (hwf : Bv64StateWf unit.toNat hdr pool tmon tcoef)
    (hm' : (Bv64WorkMem work unit.toNat hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' ⋆ R) m')
    (hpost : r ≠ 0#64 →
      1 ≤ (hdr.getD 2 0#64).toNat ∧ Bv64StateWf unit.toNat hdr' pool' tm' tc' ∧
      Bv64IdealSound hdr' pool' tm' tc' ∧ Bv64Extends hdr pool tmon tcoef hdr' pool' tm' tc' ∧
      hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧ hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
      (∀ s < (hdr.getD 2 0#64).toNat - 1,
        hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
        hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
      (((w &&& 255#64).toNat = 4 ∧
          ∀ ctx : Context (BitVec 64),
            bv64StkDen ctx hdr' pool' tm' tc' ((hdr.getD 2 0#64).toNat - 1) =
              - bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) ∨
        ((w &&& 255#64).toNat = 6 ∧
          ∀ ctx : Context (BitVec 64),
            bv64StkDen ctx hdr' pool' tm' tc' ((hdr.getD 2 0#64).toNat - 1) =
              bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1) ^
                (w >>> 8#64).toNat)))
    (hQ : ∀ (r : BitVec 64) (hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' : List (BitVec 64))
      (mem' : Mem 64),
      (Bv64WorkMem work unit.toNat hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' ⋆ R) mem' →
      (r ≠ 0#64 → Bv64StateWf unit.toNat hdr' pool' tm' tc' ∧ Bv64IdealSound hdr' pool' tm' tc' ∧
        Bv64Extends hdr pool tmon tcoef hdr' pool' tm' tc' ∧ (allow_cert = 0#64 → hdr'.getD 4 0#64 =
          hdr.getD 4 0#64 ∧ ∀ ctx : Context (BitVec 64),
          bv64StkList ctx hdr' pool' tm' tc' (hdr'.getD 2 0#64).toNat =
            rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat))) →
      Q (r, ()) mem') :
    Q (r, ()) m' := by
  refine hQ r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' fun hr => ?_
  obtain ⟨hsp1, hwf', hideal', hext', hsp', hns', hstk', hop⟩ := hpost hr
  obtain ⟨_, hp'L, htm'L, htc'L, _, _, _, _, _, _, _⟩ := bv64WorkMem_to_sep hm'
  exact ⟨hwf', hideal', hext', fun _ => ⟨hns',
    bv64_eval_unop_stk hpL hp'L htmL htm'L htcL htc'L hwf hwf' hext' hsp1 hsp' hstk' hop⟩⟩

private theorem bv64_eval_op5_wrap {work unit : BitVec 64}
    {hdr pool tmon tcoef hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1
      pk1 pk2 pk3 pk4 : List (BitVec 64)} {w sp allow_cert : BitVec 64}
    {R : Mem 64 → Prop} {mF : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    (_hhL : hdr.length = 2048) (hh1L : hdr1.length = 2048)
    (hpL : pool.length = 2 * unit.toNat) (hp1L : pool1.length = 2 * unit.toNat)
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htm1L : tm1.length = unit.toNat) (htc1L : tc1.length = unit.toNat)
    (htmpM1L : tmpM1.length = unit.toNat) (htmpC1L : tmpC1.length = unit.toNat)
    (hix1L : ix1.length = unit.toNat) (hix21L : ix2_1.length = unit.toNat)
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hwf : Bv64StateWf unit.toNat hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hwf1 : Bv64StateWf unit.toNat hdr1 pool1 tm1 tc1) (hideal1 : Bv64IdealSound hdr1 pool1 tm1 tc1)
    (hext1 : Bv64Extends hdr pool tmon tcoef hdr1 pool1 tm1 tc1)
    (hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat) (_hspLe : (hdr.getD 2 0#64).toNat ≤ 64)
    (hsEq : sp = hdr.getD 2 0#64) (hop5 : (w &&& 255#64).toNat = 5)
    (hsp1 : hdr1.getD 2 0#64 = hdr.getD 2 0#64)
    (hns1 : hdr1.getD 4 0#64 = hdr.getD 4 0#64)
    (hstk1 : ∀ s < (hdr.getD 2 0#64).toNat,
      hdr1.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr1.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr1.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64)
    (h56 : (hdr1.getD 5 0#64).toNat + (hdr1.getD 6 0#64).toNat ≤ (hdr1.getD 1 0#64).toNat)
    {h62_lt : sp.toNat + 62 < hdr.length} {h126_lt : sp.toNat + 126 < hdr.length}
    {h190_lt : sp.toNat + 190 < hdr.length}
    {h63_lt : sp.toNat + 63 < hdr.length} {h127_lt : sp.toNat + 127 < hdr.length}
    {h191_lt : sp.toNat + 191 < hdr.length}
    (h62 : sp.toNat + 62 = 64 + ((hdr.getD 2 0#64).toNat - 2))
    (h126 : sp.toNat + 126 = 128 + ((hdr.getD 2 0#64).toNat - 2))
    (h190 : sp.toNat + 190 = 192 + ((hdr.getD 2 0#64).toNat - 2))
    (h63 : sp.toNat + 63 = 64 + ((hdr.getD 2 0#64).toNat - 1))
    (h127 : sp.toNat + 127 = 128 + ((hdr.getD 2 0#64).toNat - 1))
    (h191 : sp.toNat + 191 = 192 + ((hdr.getD 2 0#64).toNat - 1))
    (hden1 : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm1 tc1 (hdr1.getD 5 0#64).toNat (hdr1.getD 6 0#64).toNat) =
        polyDenA ctx pool (polySlice tmon tcoef (hdr[sp.toNat + 62]'h62_lt).toNat
          (hdr[sp.toNat + 126]'h126_lt).toNat) *
        polyDenA ctx pool (polySlice tmon tcoef (hdr[sp.toNat + 63]'h63_lt).toNat
          (hdr[sp.toNat + 127]'h127_lt).toNat))
    {hg5_lt : 5 < pk1.length} {hg6_lt : 6 < pk2.length}
    (hpk1 : pk1 = hdr1.set 2 (sp - 1#64))
    (hpk2 : pk2 = pk1.set (sp.toNat + 62) (pk1[5]'hg5_lt))
    (hpk3 : pk3 = pk2.set (sp.toNat + 126) (pk2[6]'hg6_lt))
    (hpk4 : pk4 = pk3.set (sp.toNat + 190)
      (hdr[sp.toNat + 190]'h190_lt ||| hdr[sp.toNat + 191]'h191_lt))
    (hmF : (array64 work pk4 ⋆
      array64 (work + 2048#64 * 8#64) pool1 ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64) tm1 ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 + unit * 8#64) tc1 ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 + unit * 8#64 + unit * 8#64) tmpM1 ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 +
        unit * 8#64 + unit * 8#64 + unit * 8#64) tmpC1 ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 +
        unit * 8#64 + unit * 8#64 + unit * 8#64 + unit * 8#64) ix1 ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 +
        unit * 8#64 + unit * 8#64 + unit * 8#64 + unit * 8#64 + unit * 8#64) ix2_1 ⋆ R) mF)
    (hQ : ∀ (r : BitVec 64) (hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' : List (BitVec 64))
      (mem' : Mem 64),
      (Bv64WorkMem work unit.toNat hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' ⋆ R) mem' →
      (r ≠ 0#64 → Bv64StateWf unit.toNat hdr' pool' tm' tc' ∧ Bv64IdealSound hdr' pool' tm' tc' ∧
        Bv64Extends hdr pool tmon tcoef hdr' pool' tm' tc' ∧ (allow_cert = 0#64 → hdr'.getD 4 0#64 =
          hdr.getD 4 0#64 ∧ ∀ ctx : Context (BitVec 64),
          bv64StkList ctx hdr' pool' tm' tc' (hdr'.getD 2 0#64).toNat =
            rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat))) →
      Q (r, ()) mem') :
    Q (1#64, ()) mF := by
  have hpk1' : pk1 = hdr1.set 2 (hdr.getD 2 0#64 - 1#64) := by rw [hpk1, hsEq]
  have hpk1L : pk1.length = 2048 := hpk1' ▸ eval_len_set hh1L
  have hg5_pk1 : pk1[5]'hg5_lt = hdr1.getD 5 0#64 := by
    rw [bv64_getElem_getD0 pk1 hg5_lt rfl, hpk1', bv64_getD_set_ne _ _ _ _ (by decide)]
  have hpk2' : pk2 = (hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
      (64 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 5 0#64) := by
    rw [hpk2, h62, hg5_pk1, hpk1']
  have hpk2L : pk2.length = 2048 := hpk2' ▸ eval_len_set (eval_len_set hh1L)
  have h62_ne6 : 64 + ((hdr.getD 2 0#64).toNat - 2) ≠ 6 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 6 < 64) (Nat.le_add_right 64 _))
  have hg6_pk2 : pk2[6]'hg6_lt = hdr1.getD 6 0#64 := by
    rw [bv64_getElem_getD0 pk2 hg6_lt rfl, hpk2',
      bv64_getD_set_ne _ _ _ _ h62_ne6, bv64_getD_set_ne _ _ _ _ (by decide)]
  have hpk3' : pk3 = ((hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
      (64 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 5 0#64)).set
      (128 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 6 0#64) := by
    rw [hpk3, h126, hg6_pk2, hpk2']
  have hpk4' : pk4 = (((hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
      (64 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 5 0#64)).set
      (128 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 6 0#64)).set
      (192 + ((hdr.getD 2 0#64).toNat - 2))
      (hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 |||
       hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64) := by
    rw [hpk4, hpk3', bv64_getElem_getD0 hdr h190_lt h190, bv64_getElem_getD0 hdr h191_lt h191, h190]
  have hwmF : (Bv64WorkMem work unit.toNat pk4 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ⋆ R) mF :=
    bv64WorkMem_of_sep (hpk4' ▸ eval_len_set (eval_len_set (eval_len_set (eval_len_set hh1L))))
      hp1L htm1L htc1L htmpM1L htmpC1L hix1L hix21L hu64 hu58 hmF
  have hpost := bv64_eval_op5_post hh1L hpL hp1L htmL htcL htm1L htc1L hwf hideal hwf1 hideal1
    hext1 hsp2 hsp1 hns1 hstk1 h56 rfl rfl (fun ctx => by
      have h := hden1 ctx
      rw [bv64_getElem_getD0 hdr h62_lt h62, bv64_getElem_getD0 hdr h126_lt h126,
        bv64_getElem_getD0 hdr h63_lt h63, bv64_getElem_getD0 hdr h127_lt h127] at h
      exact h) hpk4'
  refine hQ 1#64 pk4 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 mF hwmF fun _ =>
    ⟨hpost.1, hpost.2.1, hpost.2.2.1, fun _ => ⟨hpost.2.2.2.1, fun ctx => ?_⟩⟩
  have hspEq : (hdr.getD 2 0#64).toNat = ((hdr.getD 2 0#64).toNat - 2) + 2 :=
    (Nat.sub_add_cancel hsp2).symm
  have hspSub1 : (hdr.getD 2 0#64).toNat - 2 + 1 = (hdr.getD 2 0#64).toNat - 1 := by omega
  have hstk0 : bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat =
      bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1) ::
      bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) ::
      bv64StkList ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) := by
    conv => lhs; rw [hspEq]; dsimp only [bv64StkList]
    rw [hspSub1]
  rw [hpost.2.2.2.2 ctx, (rpnStepK_op ctx w _).2.2.2.2.2.1 hop5 _ _ _ hstk0]

private theorem crp_bv64_eval_step_op26_wp (Γ : Env)
    (hAdd : Γ.Has "crp_bv64_op_addsub" bv64OpAddSubSpec)
    (hNeg : Γ.Has "crp_bv64_op_neg" bv64OpNegSpec)
    (hMul : Γ.Has "crp_bv64_mul_slices" bv64MulSlicesSpec)
    (hPow : Γ.Has "crp_bv64_op_pow" bv64OpPowSpec) :
    ∀ (work unit w allow_cert : BitVec 64) m Q X,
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
  dsimp only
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
          fsteps
          tactic => exact bv64_eval_op23_ret hpL htmL htcL hwf hm (Or.inl ⟨rfl, hop2⟩) hpost hQ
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
                fsteps
                tactic =>
                  exact bv64_eval_op23_ret hpL htmL htcL hwf hm (Or.inr ⟨rfl, hop3⟩) hpost hQ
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
                      fsteps
                      tactic =>
                        exact bv64_eval_op46_ret hpL htmL htcL hwf hm (fun hr =>
                          let h := hpost hr
                          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
                            h.2.2.2.2.2.2.1, Or.inl ⟨hop4, h.2.2.2.2.2.2.2⟩⟩) hQ
                · -- op != 4 -> op == 5..9
                  tactic =>
                    sym =>
                      fstep; fstep
                      · -- op == 5 (MUL)
                        tactic =>
                          have hop5 : (w &&& 255#64).toNat = 5 := by
                            rw [show (w &&& 255#64) = (w &&& 255) from rfl, hc]; rfl
                          sym =>
                            fsteps
                            · tactic => exact hfail
                            · ftactic =>
                                have h2_L : 2 < hdr.length := hhL ▸ by decide
                                have hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat := by
                                  rw [bv64_getElem_getD0 hdr h2_L rfl] at hc
                                  exact Nat.not_lt.mp hc
                                generalize hsV : hdr[2]'h2_L = sp at ⊢
                                have hsEq : sp = hdr.getD 2 0#64 :=
                                  hsV.symm.trans (bv64_getElem_getD0 hdr h2_L rfl)
                                have hspLe' : sp.toNat ≤ 64 := by rw [hsEq]; exact hspLe
                                have hsp2' : 2 ≤ sp.toNat := by rw [hsEq]; exact hsp2
                                obtain ⟨h62r, h126r, h190r, h63r, h127r, h191r⟩ :=
                                  eval_hdr_op5_slots hsp2 hspLe
                                have h62 : sp.toNat + 62 = 64 + ((hdr.getD 2 0#64).toNat - 2) := by
                                  rw [hsEq]; exact h62r
                                have h126 : sp.toNat + 126 =
                                    128 + ((hdr.getD 2 0#64).toNat - 2) := by
                                  rw [hsEq]; exact h126r
                                have h190 : sp.toNat + 190 =
                                    192 + ((hdr.getD 2 0#64).toNat - 2) := by
                                  rw [hsEq]; exact h190r
                                have h63 : sp.toNat + 63 =
                                    64 + ((hdr.getD 2 0#64).toNat - 1) := by
                                  rw [hsEq]; exact h63r
                                have h127 : sp.toNat + 127 =
                                    128 + ((hdr.getD 2 0#64).toNat - 1) := by
                                  rw [hsEq]; exact h127r
                                have h191 : sp.toNat + 191 =
                                    192 + ((hdr.getD 2 0#64).toNat - 1) := by
                                  rw [hsEq]; exact h191r
                                have hsp2m :
                                    (hdr.getD 2 0#64).toNat - 2 < (hdr.getD 2 0#64).toNat :=
                                  Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide)
                                have hsp1m :
                                    (hdr.getD 2 0#64).toNat - 1 < (hdr.getD 2 0#64).toNat :=
                                  Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) Nat.zero_lt_one
                                have h62_lt : sp.toNat + 62 < hdr.length :=
                                  h62 ▸ hhL ▸ Nat.lt_of_le_of_lt
                                    (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le _ _) hspLe) 64)
                                    (by decide)
                                have h126_lt : sp.toNat + 126 < hdr.length :=
                                  h126 ▸ hhL ▸ Nat.lt_of_le_of_lt
                                    (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le _ _) hspLe) 128)
                                    (by decide)
                                have h190_lt : sp.toNat + 190 < hdr.length :=
                                  h190 ▸ hhL ▸ Nat.lt_of_le_of_lt
                                    (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le _ _) hspLe) 192)
                                    (by decide)
                                have h63_lt : sp.toNat + 63 < hdr.length :=
                                  h63 ▸ hhL ▸ Nat.lt_of_le_of_lt
                                    (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le _ _) hspLe) 64)
                                    (by decide)
                                have h127_lt : sp.toNat + 127 < hdr.length :=
                                  h127 ▸ hhL ▸ Nat.lt_of_le_of_lt
                                    (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le _ _) hspLe) 128)
                                    (by decide)
                                have h191_lt : sp.toNat + 191 < hdr.length :=
                                  h191 ▸ hhL ▸ Nat.lt_of_le_of_lt
                                    (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le _ _) hspLe) 192)
                                    (by decide)
                              fsteps
                              ftactic =>
                                have habnd : (hdr[sp.toNat + 62]'h62_lt).toNat +
                                    (hdr[sp.toNat + 126]'h126_lt).toNat ≤
                                        (hdr.getD 1 0#64).toNat := by
                                  rw [bv64_getElem_getD0 hdr h62_lt h62,
                                    bv64_getElem_getD0 hdr h126_lt h126]
                                  exact (hwf.2.2.2.2.2.2.2.2.1
                                    ((hdr.getD 2 0#64).toNat - 2) hsp2m).1
                                have hbbnd : (hdr[sp.toNat + 63]'h63_lt).toNat +
                                    (hdr[sp.toNat + 127]'h127_lt).toNat ≤
                                        (hdr.getD 1 0#64).toNat := by
                                  rw [bv64_getElem_getD0 hdr h63_lt h63,
                                    bv64_getElem_getD0 hdr h127_lt h127]
                                  exact (hwf.2.2.2.2.2.2.2.2.1
                                    ((hdr.getD 2 0#64).toNat - 1) hsp1m).1
                              fcall hMul using hm
                              rename_i r1 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 mem1
                                  hmulP
                              fsteps
                              · tactic =>
                                  exact hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1
                                    mem1 hm (fun h => absurd rfl h)
                              · ftactic =>
                                  obtain ⟨hwf1, hideal1, hext1, hsp1, hns1, hstk1, _, h56,
                                    hden1⟩ := hmulP hc
                                  obtain ⟨hh1L, hp1L, htm1L, htc1L, htmpM1L, htmpC1L,
                                    hix1L, hix21L, _, _, hsep1⟩ := bv64WorkMem_to_sep hm
                                  clear hm hMul hAdd hNeg hPow hfail hmtopLe httopLe
                                    hnhLe hnsLe
                                fsteps
                                tactic =>
                                  rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _
                                    mF pk4 hpk4 _ _
                                  exact bv64_eval_op5_wrap hhL hh1L hpL hp1L htmL htcL htm1L htc1L
                                    htmpM1L htmpC1L hix1L hix21L hu64 hu58 hwf hideal hwf1 hideal1
                                    hext1 hsp2 hspLe hsEq hop5 hsp1 hns1 hstk1 h56 h62 h126 h190
                                    h63 h127 h191 hden1 hpk1 hpk2 hpk3 hpk4 (by framecalc) hQ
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
                                  fsteps
                                  tactic =>
                                    exact bv64_eval_op46_ret hpL htmL htcL hwf hm (fun hr =>
                                      let h := hpost hr
                                      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
                                        h.2.2.2.2.2.2.1, Or.inr ⟨hop6, fun ctx => by
                                          rw [BitVec.ushiftRight_eq']
                                          exact h.2.2.2.2.2.2.2 ctx⟩⟩) hQ

private theorem bv64_eval_op78_wrap {work unit w allow_cert sp : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 pk1 pk2 pk3 pk4 : List (BitVec 64)}
    {off1 off2 : Nat}
    {R : Mem 64 → Prop} {mF : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit.toNat)
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htmpML : tmpMon.length = unit.toNat) (htmpCL : tmpCoef.length = unit.toNat)
    (hixL : ix.length = unit.toNat) (hix2L : ix2.length = unit.toNat)
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hwf : Bv64StateWf unit.toNat hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hallowNe : allow_cert ≠ 0#64) (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (_hoff1_le : off1 + (w >>> 8#64).toNat < 2048)
    (_hoff2_le : off2 + (w >>> 8#64).toNat < 2048)
    (hoff1_ne : 64 + (hdr.getD 2 0#64).toNat ≠ off2 + (w >>> 8#64).toNat)
    {h2L : w.toNat / 256 + off1 < hdr.length}
    {h3L : w.toNat / 256 + off2 < pk1.length}
    (hbnd : (hdr.getD (off1 + (w >>> 8#64).toNat) 0#64).toNat +
      (hdr.getD (off2 + (w >>> 8#64).toNat) 0#64).toNat ≤ (hdr.getD 1 0#64).toNat)
    (hzero : ∀ ctx : Context (BitVec 64),
      (∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64) →
      polyDenA ctx pool (polySlice tmon tcoef
        (hdr.getD (off1 + (w >>> 8#64).toNat) 0#64).toNat
        (hdr.getD (off2 + (w >>> 8#64).toNat) 0#64).toNat) = 0#64)
    (hsEq : sp = hdr.getD 2 0#64)
    (hpk1 : pk1 = hdr.set (sp.toNat + 64) (hdr[w.toNat / 256 + off1]'h2L))
    (hpk2 : pk2 = pk1.set (sp.toNat + 128) (pk1[w.toNat / 256 + off2]'h3L))
    (hpk3 : pk3 = pk2.set (sp.toNat + 192) 1#64)
    (hpk4 : pk4 = pk3.set 2 (sp + 1#64))
    (hmF : (array64 work pk4 ⋆
      array64 (work + 2048#64 * 8#64) pool ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64) tmon ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 + unit * 8#64) tcoef ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 + unit * 8#64 + unit * 8#64) tmpMon ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 +
        unit * 8#64 + unit * 8#64 + unit * 8#64) tmpCoef ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 +
        unit * 8#64 + unit * 8#64 + unit * 8#64 + unit * 8#64) ix ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 +
        unit * 8#64 + unit * 8#64 + unit * 8#64 + unit * 8#64 + unit * 8#64) ix2 ⋆ R) mF)
    (hQ : ∀ (r : BitVec 64) (hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' : List (BitVec 64))
      (mem' : Mem 64),
      (Bv64WorkMem work unit.toNat hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' ⋆ R) mem' →
      (r ≠ 0#64 → Bv64StateWf unit.toNat hdr' pool' tm' tc' ∧ Bv64IdealSound hdr' pool' tm' tc' ∧
        Bv64Extends hdr pool tmon tcoef hdr' pool' tm' tc' ∧
        (allow_cert = 0#64 → hdr'.getD 4 0#64 =
          hdr.getD 4 0#64 ∧ ∀ ctx : Context (BitVec 64),
          bv64StkList ctx hdr' pool' tm' tc' (hdr'.getD 2 0#64).toNat =
            rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat))) →
      Q (r, ()) mem') :
    Q (1#64, ()) mF := by
  have hw8 : w.toNat / 256 = (w >>> (8 : Nat)).toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hsh : w.toNat / 256 + off1 = off1 + (w >>> 8#64).toNat := by
    rw [hw8, Nat.add_comm]; rfl
  have hsh2 : w.toNat / 256 + off2 = off2 + (w >>> 8#64).toNat := by
    rw [hw8, Nat.add_comm]; rfl
  have hpk1' : pk1 = hdr.set (64 + (hdr.getD 2 0#64).toNat)
      (hdr.getD (off1 + (w >>> 8#64).toNat) 0#64) := by
    rw [hpk1, hsEq, Nat.add_comm _ 64, bv64_getElem_getD0 hdr h2L hsh]
  have hpk1L : pk1.length = 2048 := hpk1' ▸ eval_len_set hhL
  have hpk2' : pk2 = pk1.set (128 + (hdr.getD 2 0#64).toNat)
      (hdr.getD (off2 + (w >>> 8#64).toNat) 0#64) := by
    rw [hpk2, hsEq, Nat.add_comm _ 128, bv64_getElem_getD0 pk1 h3L hsh2, hpk1',
      bv64_getD_set_ne _ _ _ _ hoff1_ne]
  have hpk4' : pk4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat)
      (hdr.getD (off1 + (w >>> 8#64).toNat) 0#64)).set (128 + (hdr.getD 2 0#64).toNat)
      (hdr.getD (off2 + (w >>> 8#64).toNat) 0#64)).set (192 + (hdr.getD 2 0#64).toNat) 1#64).set
      2 (hdr.getD 2 0#64 + 1#64) := by
    rw [hpk4, hpk3, hsEq, Nat.add_comm _ 192, hpk2', hpk1']
  have hwmF : (Bv64WorkMem work unit.toNat pk4 pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mF :=
    bv64WorkMem_of_sep (hpk4' ▸ eval_len_set (eval_len_set (eval_len_set (eval_len_set hhL))))
      hpL htmL htcL htmpML htmpCL hixL hix2L hu64 hu58 hmF
  have hpost := bv64_eval_op78_finish hhL hpL htmL htcL hwf hideal hspLt hbnd hzero hpk4'
  exact hQ 1#64 pk4 pool tmon tcoef tmpMon tmpCoef ix ix2 mF hwmF fun _ =>
    ⟨hpost.1, hpost.2.1, hpost.2.2, fun h0 => absurd h0 hallowNe⟩

private theorem bv64_eval_op9_wrap {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 pk1 pk2 pk3 pk4 : List (BitVec 64)}
    {sp ns allow_cert w : BitVec 64} {R : Mem 64 → Prop} {mF : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit.toNat)
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htmpML : tmpMon.length = unit.toNat) (htmpCL : tmpCoef.length = unit.toNat)
    (hixL : ix.length = unit.toNat) (hix2L : ix2.length = unit.toNat)
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hwf : Bv64StateWf unit.toNat hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hallowNe : allow_cert ≠ 0#64)
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat) (hnsLt : (hdr.getD 4 0#64).toNat < 512)
    (hsEq : sp = hdr.getD 2 0#64) (hnEq : ns = hdr.getD 4 0#64)
    {h63_lt : sp.toNat + 63 < hdr.length} {h127_lt : sp.toNat + 127 < pk1.length}
    {h191_lt : sp.toNat + 191 < hdr.length}
    (h63 : sp.toNat + 63 = 64 + ((hdr.getD 2 0#64).toNat - 1))
    (h127 : sp.toNat + 127 = 128 + ((hdr.getD 2 0#64).toNat - 1))
    (h191 : sp.toNat + 191 = 192 + ((hdr.getD 2 0#64).toNat - 1))
    (hc : hdr[sp.toNat + 191]'h191_lt = 1#64)
    (hpk1 : pk1 = hdr.set (ns.toNat + 768) (hdr[sp.toNat + 63]'h63_lt))
    (hpk2 : pk2 = pk1.set (ns.toNat + 1280) (pk1[sp.toNat + 127]'h127_lt))
    (hpk3 : pk3 = pk2.set 4 (ns + 1#64)) (hpk4 : pk4 = pk3.set 2 (sp - 1#64))
    (hmF : (array64 work pk4 ⋆
      array64 (work + 2048#64 * 8#64) pool ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64) tmon ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 + unit * 8#64) tcoef ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 + unit * 8#64 + unit * 8#64) tmpMon ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 +
        unit * 8#64 + unit * 8#64 + unit * 8#64) tmpCoef ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 +
        unit * 8#64 + unit * 8#64 + unit * 8#64 + unit * 8#64) ix ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 +
        unit * 8#64 + unit * 8#64 + unit * 8#64 + unit * 8#64 + unit * 8#64) ix2 ⋆ R) mF)
    (hQ : ∀ (r : BitVec 64) (hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' : List (BitVec 64))
      (mem' : Mem 64),
      (Bv64WorkMem work unit.toNat hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' ⋆ R) mem' →
      (r ≠ 0#64 → Bv64StateWf unit.toNat hdr' pool' tm' tc' ∧ Bv64IdealSound hdr' pool' tm' tc' ∧
        Bv64Extends hdr pool tmon tcoef hdr' pool' tm' tc' ∧
        (allow_cert = 0#64 → hdr'.getD 4 0#64 =
          hdr.getD 4 0#64 ∧ ∀ ctx : Context (BitVec 64),
          bv64StkList ctx hdr' pool' tm' tc' (hdr'.getD 2 0#64).toNat =
            rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat))) →
      Q (r, ()) mem') :
    Q (1#64, ()) mF := by
  have hid1 : hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr h191_lt h191]; exact hc
  have hpk1' : pk1 = hdr.set (768 + (hdr.getD 4 0#64).toNat)
      (hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64) := by
    rw [hpk1, hnEq, Nat.add_comm _ 768, bv64_getElem_getD0 hdr h63_lt h63]
  have hne1 : 768 + (hdr.getD 4 0#64).toNat ≠ 128 + ((hdr.getD 2 0#64).toNat - 1) :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.le_trans (Nat.sub_le _ _) hwf.2.2.2.2.1) 128) (by decide : 128 + 64 < 768))
      (Nat.le_add_right 768 _))
  have hpk2' : pk2 = pk1.set (1280 + (hdr.getD 4 0#64).toNat)
      (hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64) := by
    rw [hpk2, hnEq, Nat.add_comm _ 1280, bv64_getElem_getD0 pk1 h127_lt h127, hpk1',
      bv64_getD_set_ne _ _ _ _ hne1]
  have hpk4' : pk4 = (((hdr.set (768 + (hdr.getD 4 0#64).toNat)
      (hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
      (1280 + (hdr.getD 4 0#64).toNat)
      (hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
      4 (hdr.getD 4 0#64 + 1#64)).set 2 (hdr.getD 2 0#64 - 1#64) := by
    rw [hpk4, hpk3, hsEq, hnEq, hpk2', hpk1']
  have hwmF : (Bv64WorkMem work unit.toNat pk4 pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mF :=
    bv64WorkMem_of_sep (hpk4' ▸ eval_len_set (eval_len_set (eval_len_set (eval_len_set hhL))))
      hpL htmL htcL htmpML htmpCL hixL hix2L hu64 hu58 hmF
  have hpost := bv64_eval_op9_post hhL hpL htmL htcL hwf hideal hsp1 hnsLt hid1 hpk4'
  exact hQ 1#64 pk4 pool tmon tcoef tmpMon tmpCoef ix ix2 mF hwmF fun _ =>
    ⟨hpost.1, hpost.2.1, hpost.2.2, fun h0 => absurd h0 hallowNe⟩

private theorem crp_bv64_eval_step_cert_wp (Γ : Env) :
    ∀ (work unit w allow_cert : BitVec 64) m Q X, 7 ≤ (w &&& 255#64).toNat →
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
  dsimp only
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep
    · -- op != 6 -> allow_cert, then op == 7, 8, 9
              tactic =>
                                sym =>
                  fstep; fstep
                  · fsteps
                    tactic => exact hfail
                  · tactic =>
                      have hallowNe : allow_cert ≠ 0#64 := hc
                      sym =>
                        fstep; fstep
                        · -- op == 7 (PUSH_HYP)
                          tactic =>
                            sym =>
                              fsteps
                              · tactic => exact hfail
                              · tactic => exact hfail
                              · ftactic =>
                                  rename_i _ hcSp; have hcArg := hc
                                  have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                                    rw [bv64_getElem_getD0 hdr (hhL ▸ by decide : 2 < hdr.length)
                                      rfl] at hcSp
                                    exact Nat.lt_of_not_le hcSp
                                  have hargLt : (w >>> (8 : Nat)).toNat <
                                      (hdr.getD 3 0#64).toNat := by
                                    rw [bv64_getElem_getD0 hdr (hhL ▸ by decide : 3 < hdr.length)
                                      rfl] at hcArg
                                    exact Nat.lt_of_not_le hcArg
                                  generalize hsV : hdr[2]'(hhL ▸ by decide) = sp at ⊢
                                  have hsEq : sp = hdr.getD 2 0#64 :=
                                    hsV.symm.trans (bv64_getElem_getD0 hdr (hhL ▸ by decide) rfl)
                                  have hspLt' : sp.toNat < 64 := by rw [hsEq]; exact hspLt
                                fsteps
                                tactic =>
                                  rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ mF pk4 hpk4
                                      _ _
                                  have harg256 := Nat.lt_of_lt_of_le hargLt hnhLe
                                  exact bv64_eval_op78_wrap hhL hpL htmL htcL htmpML htmpCL
                                    hixL hix2L hu64 hu58 hwf hideal hallowNe hspLt
                                    (Nat.lt_trans (Nat.add_lt_add_left harg256 256) (by decide))
                                    (Nat.lt_trans (Nat.add_lt_add_left harg256 512) (by decide))
                                    (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hspLt 64)
                                      (Nat.le_trans (by decide) (Nat.le_add_right 512 _))))
                                    (hwf.2.2.2.2.2.2.2.2.2.1 _ hargLt)
                                    (fun ctx hhyps => hhyps _ hargLt)
                                    hsEq hpk1 hpk2 hpk3 hpk4 (by framecalc) hQ
                        · -- op != 7 -> op == 8, 9
                          tactic =>
                            sym =>
                              fstep; fstep
                              · -- op == 8 (PUSH_STEP)
                                tactic =>
                                  sym =>
                                    fsteps
                                    · tactic => exact hfail
                                    · tactic => exact hfail
                                    · ftactic =>
                                        rename_i _ hcSp; have hcArg := hc
                                        have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                                          rw [bv64_getElem_getD0 hdr
                                            (hhL ▸ by decide : 2 < hdr.length) rfl] at hcSp
                                          exact Nat.lt_of_not_le hcSp
                                        have hargLt : (w >>> (8 : Nat)).toNat <
                                            (hdr.getD 4 0#64).toNat := by
                                          rw [bv64_getElem_getD0 hdr
                                            (hhL ▸ by decide : 4 < hdr.length) rfl] at hcArg
                                          exact Nat.lt_of_not_le hcArg
                                        generalize hsV : hdr[2]'(hhL ▸ by decide) = sp at ⊢
                                        have hsEq : sp = hdr.getD 2 0#64 :=
                                          hsV.symm.trans
                                            (bv64_getElem_getD0 hdr (hhL ▸ by decide) rfl)
                                        have hspLt' : sp.toNat < 64 := by rw [hsEq]; exact hspLt
                                      fsteps
                                      tactic =>
                                        rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ mF pk4
                                            hpk4 _ _
                                        have harg512 := Nat.lt_of_lt_of_le hargLt hnsLe
                                        exact bv64_eval_op78_wrap hhL hpL htmL htcL htmpML htmpCL
                                          hixL hix2L hu64 hu58 hwf hideal hallowNe hspLt
                                          (Nat.lt_trans (Nat.add_lt_add_left harg512 768)
                                            (by decide))
                                          (Nat.lt_trans (Nat.add_lt_add_left harg512 1280)
                                            (by decide))
                                          (Nat.ne_of_lt (Nat.lt_of_lt_of_le
                                            (Nat.add_lt_add_left hspLt 64)
                                            (Nat.le_trans (by decide) (Nat.le_add_right 1280 _))))
                                          (hwf.2.2.2.2.2.2.2.2.2.2 _ hargLt)
                                          (fun ctx hhyps => (hideal ctx hhyps).2 _ hargLt)
                                          hsEq hpk1 hpk2 hpk3 hpk4 (by framecalc) hQ
                              · -- op != 8 -> op == 9 (STORE_STEP) or invalid
                                tactic =>
                                  sym =>
                                    fstep; fstep
                                    · -- op == 9 (STORE_STEP)
                                      tactic =>
                                        sym =>
                                          fsteps
                                          · tactic => exact hfail
                                          · tactic => exact hfail
                                          · ftactic =>
                                              rename_i _ hcSp; have hcNs := hc
                                              have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := by
                                                rw [bv64_getElem_getD0 hdr
                                                  (hhL ▸ by decide : 2 < hdr.length) rfl] at hcSp
                                                exact Nat.not_lt.mp hcSp
                                              have hnsLt : (hdr.getD 4 0#64).toNat < 512 := by
                                                rw [bv64_getElem_getD0 hdr
                                                  (hhL ▸ by decide : 4 < hdr.length) rfl] at hcNs
                                                exact Nat.lt_of_not_le hcNs
                                              generalize hsV : hdr[2]'(hhL ▸ by decide) = sp at ⊢
                                              generalize hnV : hdr[4]'(hhL ▸ by decide) = ns at ⊢
                                              have hsEq : sp = hdr.getD 2 0#64 :=
                                                hsV.symm.trans
                                                  (bv64_getElem_getD0 hdr (hhL ▸ by decide) rfl)
                                              have hnEq : ns = hdr.getD 4 0#64 :=
                                                hnV.symm.trans
                                                  (bv64_getElem_getD0 hdr (hhL ▸ by decide) rfl)
                                              have hspLe' : sp.toNat ≤ 64 := by
                                                rw [hsEq]; exact hspLe
                                              have hsp1' : 1 ≤ sp.toNat := by rw [hsEq]; exact hsp1
                                              have hnsLt' : ns.toNat < 512 := by
                                                rw [hnEq]; exact hnsLt
                                              obtain ⟨h63r, h127r, h191r⟩ :=
                                                eval_hdr_op9_slots hsp1 hspLe
                                              have h63 : sp.toNat + 63 = 64 +
                                                  ((hdr.getD 2 0#64).toNat - 1) := by
                                                rw [hsEq]; exact h63r
                                              have h127 : sp.toNat + 127 = 128 +
                                                  ((hdr.getD 2 0#64).toNat - 1) := by
                                                rw [hsEq]; exact h127r
                                              have h191 : sp.toNat + 191 = 192 +
                                                  ((hdr.getD 2 0#64).toNat - 1) := by
                                                rw [hsEq]; exact h191r
                                              have hsp1m := Nat.lt_of_lt_of_le
                                                (Nat.sub_lt hsp1 Nat.zero_lt_one) hspLe
                                              have h63_lt : sp.toNat + 63 < hdr.length :=
                                                h63 ▸ hhL ▸ Nat.lt_trans
                                                  (Nat.add_lt_add_left hsp1m 64) (by decide)
                                              have h127_lt : sp.toNat + 127 < hdr.length :=
                                                h127 ▸ hhL ▸ Nat.lt_trans
                                                  (Nat.add_lt_add_left hsp1m 128) (by decide)
                                              have h191_lt : sp.toNat + 191 < hdr.length :=
                                                h191 ▸ hhL ▸ Nat.lt_trans
                                                  (Nat.add_lt_add_left hsp1m 192) (by decide)
                                            fsteps
                                            · tactic => exact hfail
                                            · tactic =>
                                                rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _
                                                    _ mF pk4 hpk4 _ _
                                                exact bv64_eval_op9_wrap hhL hpL htmL htcL htmpML
                                                  htmpCL hixL hix2L hu64 hu58 hwf hideal hallowNe
                                                  hsp1 hnsLt hsEq hnEq h63 h127 h191 hc hpk1 hpk2
                                                  hpk3 hpk4 (by framecalc) hQ
                                    · -- op >= 10 -> return 0
                                      tactic =>
                                        sym =>
                                          fsteps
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
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (code : BitVec 64), (len : BitVec 64),
    (allow_cert : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, cs, R, hm, hlenLe, hcsLt, hwf, hideal, hQ⟩
  unfold Func.wp crp_bv64_eval_rpn_body
  dsimp only
  sym =>
    fsteps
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
        (fun J hJ => ?_) (fun J ((pc : BitVec 64), ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, hm, Nat.zero_le _,
              hwf, hideal, bv64Extends_refl hdr pool tmon tcoef, fun _ =>
                ⟨rfl, fun _ => by
                  rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero, List.drop_zero]⟩⟩
      · rcases hinv with ⟨hdr1, pool1, tm1, tc1, tmpM1, tmpC1, ix1, ix2_1, hml, hpcle,
          hwf1, hideal1, hext1, hrpn1⟩
        sym =>
          fstep; fstep
          · -- pc < len
            ftactic =>
              have hpclt : pc.toNat < len.toNat := hc
              have hml' : (array64 code cs ⋆ (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1
                  tmpM1 tmpC1 ix1 ix2_1 ⋆ R)) ml := eval_sep_swap1 hml
              clear hml
            fsteps_nogrp
            ftactic =>
              have hwm1 : (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ⋆
                  (array64 code cs ⋆ R)) ml := eval_sep_swap1_2r hml'
              clear hml'
            fcall hStep using hwm1
            rename_i r hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b mem2 hstepP
            fsteps
            · tactic =>
                exact hQ 0#64 hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b mem2 (by framecalc)
                  (fun h => absurd rfl h)
            · tactic => exact bv64_dec_measure hpclt
            · tactic =>
                obtain ⟨hwf2, hideal2, hext2, hstk2⟩ := hstepP hc
                have hpc1 : (pc + 1).toNat = pc.toNat + 1 :=
                  bv64_add1_toNat pc (Nat.lt_trans (Nat.lt_of_le_of_lt
                    (Nat.le_trans (Nat.succ_le_of_lt hpclt) hlenLe) hcsLt) (by decide))
                refine ⟨hdr2, pool2, tm2, tc2, tmpM2, tmpC2, ix2_a, ix2_b, by framecalc,
                  hpc1 ▸ Nat.succ_le_of_lt hpclt,
                  hwf2, hideal2, bv64Extends_trans hext1 hext2, fun h0 =>
                    ⟨(hstk2 h0).1.trans (hrpn1 h0).1, fun ctx => ?_⟩⟩
                rw [hpc1, (hstk2 h0).2 ctx,
                  ← rpnLoopK_step_drop ctx cs pc.toNat len.toNat hpclt hlenLe,
                  (hrpn1 h0).2 ctx]
          · -- pc == len
            fsteps
            tactic =>
              have hpceq : pc.toNat = len.toNat := Nat.le_antisymm hpcle (Nat.not_lt.mp hc)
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
    rw [bv64_add_ofNat_toNat (BitVec.ofNat 64 hi) 1 (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hg0, hg1, hg2, hg3, hg4, _, hgHB, hgHL, hgHyp, hgStp⟩ :=
    hdr_set4_loadHyp_slots (hi := hi) (v1 := hdr1.getD 64 0#64) (v2 := hdr1.getD 128 0#64)
      (v3 := BitVec.ofNat 64 hi + 1#64) hh1L hhiLt
  rw [← hhdr'] at hg0 hg1 hg2 hg3 hg4 hgHB hgHL hgHyp hgStp
  have hwf' : Bv64StateWf unit hdr' pool1 tm1 tc1 := by
    rcases hwf1 with ⟨hm1, hmle, hp0, ht1, _, _, _, hmV, hstk, hhyp, _⟩
    refine ⟨by rw [hg0]; exact hm1, by rw [hg0]; exact hmle, hp0,
      by rw [hg1]; exact ht1, by rw [hg2]; decide, by rw [hg3, hhi1]; omega,
      by rw [hg4, hns1]; decide,
      fun k hk => by rw [hg0]; rw [hg1] at hk; exact hmV k hk,
      fun s hs => by rw [hg2] at hs; simp at hs,
      fun h hh => by
        rw [hg3, hhi1] at hh; rw [hg1]
        by_cases hlt : h < hi
        · obtain ⟨a, b⟩ := hgHyp h hlt; rw [a, b]
          exact hhyp h (by rw [hnh1, hnh0]; exact hlt)
        · have hhe : h = hi := by omega
          subst hhe; rw [hgHB, hgHL]
          exact (hstk 0 (by rw [hsp1]; decide)).1,
      fun t ht => by rw [hg4, hns1] at ht; simp at ht⟩
  have hideal' : Bv64IdealSound hdr' pool1 tm1 tc1 := fun _ _ =>
    ⟨fun s hs => by rw [hg2] at hs; simp at hs,
     fun t ht => by rw [hg4, hns1] at ht; simp at ht⟩
  refine ⟨hwf', hideal', hg2, hg3, hg4.trans hns1, fun h hh ctx => ?_,
    fun ctx => by unfold bv64HypDen bv64StkDen; rw [hgHB, hgHL]⟩
  unfold bv64HypDen
  obtain ⟨a, b⟩ := hgHyp h hh; rw [a, b]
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

private theorem bv64_load_hyps_step_wrap {work unit prob pwords pos hi m li : BitVec 64}
    {hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b
      ps pk1 pk2 pk3 pk4 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml m3 : Mem 64}
    (_hpsL : ps.length = pwords.toNat) (hps58 : ps.length < 2 ^ 58)
    (hm256 : m.toNat ≤ 256) (hpos2 : 2 ≤ pos.toNat) (hposLt : pos.toNat < ps.length)
    (hliEq : li = ps[pos.toNat]'hposLt) (hliFit : pos.toNat + 1 + li.toNat ≤ ps.length)
    (hhilt : hi.toNat < m.toNat) (hwf1 : Bv64StateWf unit.toNat hdr1 pool1 tm1 tc1)
    (hnh1 : hdr1.getD 3 0#64 = hi) (hns1 : hdr1.getD 4 0#64 = 0#64) (hsp1 : hdr1.getD 2 0#64 = 0#64)
    (hskip1 : skipExprsK hi.toNat (probBody (wordStream ps)) = wordStream (ps.drop pos.toNat))
    (hhyps1 : ∀ ctx : Context (BitVec 64),
      denoteHypsStreamK ctx hi.toNat (probBody (wordStream ps)) →
      ∀ h < hi.toNat, bv64HypDen ctx hdr1 pool1 tm1 tc1 h = 0#64)
    (hh2L : hdr2.length = 2048) (hp2L : pool2.length = 2 * unit.toNat)
    (htm2L : tm2.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (htmpM2L : tmpM2.length = unit.toNat) (htmpC2L : tmpC2.length = unit.toNat)
    (hix2aL : ix2_a.length = unit.toNat) (hix2bL : ix2_b.length = unit.toNat)
    (hu64 : 64 ≤ unit.toNat) (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hwf2 : Bv64StateWf unit.toNat hdr2 pool2 tm2 tc2)
    (_hideal2 : Bv64IdealSound hdr2 pool2 tm2 tc2)
    (hext2 : Bv64Extends hdr1 pool1 tm1 tc1 hdr2 pool2 tm2 tc2)
    (hstk2 : hdr2.getD 4 0#64 = hdr1.getD 4 0#64 ∧ ∀ ctx : Context (BitVec 64),
      bv64StkList ctx hdr2 pool2 tm2 tc2 (hdr2.getD 2 0#64).toNat =
        rpnLoopK ctx li.toNat (wordStream (ps.drop (pos.toNat + 1)))
          (bv64StkList ctx hdr1 pool1 tm1 tc1 (hdr1.getD 2 0#64).toNat))
    {h2_lt : 2 < hdr2.length} {h64_lt : 64 < hdr2.length} {h128_lt : 128 < pk1.length}
    (hc : hdr2[2]'h2_lt = 1#64)
    (hml' : (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ⋆
      (array64 prob ps ⋆ R)) ml)
    (hpk1 : pk1 = hdr2.set (hi.toNat + 256) (hdr2[64]'h64_lt))
    (hpk2 : pk2 = pk1.set (hi.toNat + 512) (pk1[128]'h128_lt))
    (hpk3 : pk3 = pk2.set 2 0#64)
    (hpk4 : pk4 = pk3.set 3 (hi + 1#64))
    (hm3 : (array64 work pk4 ⋆
      array64 (work + 2048#64 * 8#64) pool2 ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64) tm2 ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 + unit * 8#64) tc2 ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 + unit * 8#64 + unit * 8#64) tmpM2 ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 +
        unit * 8#64 + unit * 8#64 + unit * 8#64) tmpC2 ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 +
        unit * 8#64 + unit * 8#64 + unit * 8#64 + unit * 8#64) ix2_a ⋆
      array64 (work + 2048#64 * 8#64 + 2#64 * unit * 8#64 +
        unit * 8#64 + unit * 8#64 + unit * 8#64 + unit * 8#64 + unit * 8#64) ix2_b ⋆
      (array64 prob ps ⋆ R)) m3) :
    ∃ (hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 : List (BitVec 64)),
      (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ⋆
        array64 prob ps ⋆ R) m3 ∧
      2 ≤ (pos + 1#64 + li).toNat ∧ (pos + 1#64 + li).toNat ≤ ps.length ∧
      (hi + 1#64).toNat ≤ m.toNat ∧
      Bv64StateWf unit.toNat hdr1 pool1 tm1 tc1 ∧ Bv64IdealSound hdr1 pool1 tm1 tc1 ∧
      hdr1.getD 2 0#64 = 0#64 ∧ hdr1.getD 3 0#64 = hi + 1#64 ∧ hdr1.getD 4 0#64 = 0#64 ∧
      skipExprsK (hi + 1#64).toNat (probBody (wordStream ps)) =
        wordStream (ps.drop (pos + 1#64 + li).toNat) ∧
      (∀ ctx : Context (BitVec 64),
        denoteHypsStreamK ctx (hi + 1#64).toNat (probBody (wordStream ps)) →
        ∀ h < (hi + 1#64).toNat, bv64HypDen ctx hdr1 pool1 tm1 tc1 h = 0#64) := by
  have hsp2 : hdr2.getD 2 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr2 h2_lt rfl]; exact hc
  have hnh2 : hdr2.getD 3 0#64 = hdr1.getD 3 0#64 := hext2.2.2.2.2.2.1
  have hns2 : hdr2.getD 4 0#64 = 0#64 := hstk2.1.trans hns1
  have hpk1' : pk1 = hdr2.set (256 + hi.toNat) (hdr2.getD 64 0#64) := by
    rw [hpk1, Nat.add_comm _ 256, bv64_getElem_getD0 hdr2 h64_lt rfl]
  have hpk1L : pk1.length = 2048 := hpk1' ▸ eval_len_set hh2L
  have hpk2' : pk2 = pk1.set (512 + hi.toNat) (hdr2.getD 128 0#64) := by
    rw [hpk2, Nat.add_comm _ 512, bv64_getElem_getD0 pk1 h128_lt rfl, hpk1',
      bv64_getD_set_ne _ _ _ _ (by omega)]
  have hpk4' : pk4 = (((hdr2.set (256 + hi.toNat) (hdr2.getD 64 0#64)).set
      (512 + hi.toNat) (hdr2.getD 128 0#64)).set 2 0#64).set
      3 (BitVec.ofNat 64 hi.toNat + 1#64) := by
    rw [hpk4, hpk3, hpk2', hpk1', BitVec.ofNat_toNat]; rfl
  have hwm3 : (Bv64WorkMem work unit.toNat pk4 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b ⋆
      array64 prob ps ⋆ R) m3 :=
    eval_sep_assoc_l (bv64WorkMem_of_sep (hpk4' ▸ eval_len_set (eval_len_set (eval_len_set
      (eval_len_set hh2L)))) hp2L htm2L htc2L htmpM2L htmpC2L hix2aL hix2bL hu64 hu58 hm3)
  obtain ⟨_, hp1L, htm1L, htc1L, _, _, _, _, _, _, _⟩ := bv64WorkMem_to_sep hml'
  have hhiLt256 : hi.toNat < 256 := Nat.lt_of_lt_of_le hhilt hm256
  have hpost := bv64_load_hyp_post hh2L hp1L hp2L htm1L htc1L htm2L htc2L
    hwf1 hwf2 hext2 hhiLt256 (by rw [hnh1]) hnh2 hns2 hsp2 hpk4'
  have hps2p64 : ps.length < 2 ^ 64 := Nat.lt_trans hps58 (by decide)
  have hpos1Lt : pos.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hposLt) hps2p64
  have hposNew : (pos + 1#64 + li).toNat = pos.toNat + 1 + li.toNat := by
    rw [bv64_add_toNat _ li (by
        rw [show (pos + 1#64 : BitVec 64) = pos + 1 from rfl, bv64_add1_toNat pos hpos1Lt]
        exact Nat.lt_of_le_of_lt hliFit hps2p64),
      show (pos + 1#64 : BitVec 64) = pos + 1 from rfl, bv64_add1_toNat pos hpos1Lt]
  have hhiNew : (hi + 1#64).toNat = hi.toNat + 1 :=
    bv64_add1_toNat hi (Nat.lt_trans (Nat.succ_lt_succ hhiLt256) (by decide))
  refine ⟨pk4, pool2, tm2, tc2, tmpM2, tmpC2, ix2_a, ix2_b, hwm3,
    (by
      rw [hposNew]
      exact Nat.le_trans hpos2
        (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _))),
    hposNew ▸ hliFit, hhiNew ▸ Nat.succ_le_of_lt hhilt,
    hpost.1, hpost.2.1, hpost.2.2.1,
    by rw [hpost.2.2.2.1, BitVec.ofNat_toNat]; rfl, hpost.2.2.2.2.1, ?_,
    fun ctx hhyps h hh => ?_⟩
  · rw [hhiNew, skipExprsK_succ_end, hskip1,
      skipOneExprK_wordStream ps pos.toNat hposLt, ← hliEq, hposNew]
  · rw [hhiNew] at hhyps hh
    rw [denoteHypsStreamK_split] at hhyps
    by_cases hlt : h < hi.toNat
    · rw [hpost.2.2.2.2.2.1 h hlt ctx]
      exact hhyps1 ctx hhyps.1 h hlt
    · have hhe : h = hi.toNat := eval_eq_of_lt_succ_not_lt hh hlt
      subst hhe
      rw [hpost.2.2.2.2.2.2 ctx]
      have hs := hstk2.2 ctx
      rw [hsp2, hsp1] at hs
      simp only [show (1#64 : BitVec 64).toNat = 1 from rfl,
        show (0#64 : BitVec 64).toNat = 0 from rfl] at hs
      dsimp only [bv64StkList] at hs
      have hhead : bv64StkDen ctx hdr2 pool2 tm2 tc2 0 =
          denoteExprK ctx li.toNat (wordStream (ps.drop (pos.toNat + 1))) := by
        unfold denoteExprK; rw [← hs]
      rw [hhead, hliEq, ← denoteHeadExprK_wordStream ctx ps pos.toNat hposLt, ← hskip1]
      exact hhyps.2

/-- `crp_bv64_load_hyps` satisfies `bv64LoadHypsSpec`. -/
public theorem crp_bv64_load_hyps_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec) :
    ∀ xs m Q X, bv64LoadHypsSpec xs m Q X → Func.wp Γ crp_bv64_load_hyps_body xs m Q X := by
  rintro ⟨(prob : BitVec 64), (pwords : BitVec 64), (work : BitVec 64), (unit : BitVec 64),
    (m : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, ps, R, hm, hpsL, hps58, hps2, hm256,
     hsp0, hnh0, hns0, hwf, hideal, hQ⟩
  unfold Func.wp crp_bv64_load_hyps_body
  dsimp only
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
        (fun J hJ => ?_) (fun J ((pos : BitVec 64), (hi : BitVec 64), ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, hm, Nat.le_refl _, hps2,
              Nat.zero_le _, hwf, hideal, hsp0, hnh0, hns0, probBody_wordStream ps,
              fun _ _ _ hh => absurd hh (Nat.not_lt_zero _)⟩
      · rcases hinv with ⟨hdr1, pool1, tm1, tc1, tmpM1, tmpC1, ix1, ix2_1, hml, hpos2, hposLe,
          hhile, hwf1, hideal1, hsp1, hnh1, hns1, hskip1, hhyps1⟩
        sym =>
          fstep; fstep
          · -- hi < m
            ftactic =>
              have hhilt : hi.toNat < m.toNat := hc
              have hml' : (array64 prob ps ⋆ (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1
                  tmpM1 tmpC1 ix1 ix2_1 ⋆ R)) ml := eval_sep_swap1 hml
              clear hml
            fsteps
            · tactic =>
                exact hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ml (eval_sep_swap1_inv hml')
                  (fun h => absurd rfl h)
            · tactic =>
                exact hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ml (eval_sep_swap1_inv hml')
                  (fun h => absurd rfl h)
            · ftactic =>
                rename_i _ hcPos
                have hposLt : pos.toNat < ps.length := by
                  change ¬pwords.toNat ≤ pos.toNat at hcPos; rw [hpsL]; exact Nat.lt_of_not_le hcPos
                generalize hliV : ps[pos.toNat]'hposLt = li at ⊢
                have hliEq : li = ps[pos.toNat]'hposLt := hliV.symm
                have hliFit : pos.toNat + 1 + li.toNat ≤ ps.length := by
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                  simp only [hliV, h1] at hc
                  omega
                have hpos2p64 : ps.length < 2 ^ 64 := Nat.lt_trans hps58 (by decide)
                have hpos1Lt : pos.toNat + 1 < 2 ^ 64 :=
                  Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hposLt) hpos2p64
                have hsplit := array64_split prob ps (pos.toNat + 1)
                  (Nat.le_trans (Nat.le_add_right _ _) hliFit)
                  (Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_of_lt hps58)) (by decide))
                have hptrEq : prob + (pos + 1#64) * 8#64 =
                    prob + BitVec.ofNat 64 (8 * (pos.toNat + 1)) := by
                  rw [← bv64_ptr_add_mul8, bv64_add_ofNat_toNat pos 1 hpos1Lt]
                have hwmE : (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ⋆
                    array64 (prob + (pos + 1#64) * 8#64) (ps.drop (pos.toNat + 1)) ⋆
                    (array64 prob (ps.take (pos.toNat + 1)) ⋆ R)) ml := by
                  rw [hptrEq]
                  have hml2 := hml'
                  rw [hsplit] at hml2
                  exact eval_sep_extract_mid hml2
                have hliLe : li.toNat ≤ (ps.drop (pos.toNat + 1)).length := by
                  rw [List.length_drop]; exact Nat.le_sub_of_add_le' hliFit
                have hdropLt : (ps.drop (pos.toNat + 1)).length < 2 ^ 59 := by
                  rw [List.length_drop]
                  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans hps58 (by decide))
              fcall hEval using hwmE
              rename_i r hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b mem2 hevalP
              ftactic =>
                have hml2 : (Bv64WorkMem work unit.toNat hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a
                    ix2_b ⋆ array64 prob ps ⋆ R) mem2 := by
                  rw [hsplit]; rw [hptrEq] at hm; exact eval_sep_swap23 hm
              fsteps
              · tactic =>
                  exact hQ 0#64 hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b mem2 hml2
                    (fun h => absurd rfl h)
              · ftactic =>
                  obtain ⟨hwf2, hideal2, hext2, hstk2⟩ := hevalP hc
                  obtain ⟨hh2L, hp2L, htm2L, htc2L, htmpM2L, htmpC2L, hix2aL, hix2bL, hu64, hu58,
                      hsep2⟩ := bv64WorkMem_to_sep (eval_sep_assoc_r hml2)
                fsteps
                · tactic =>
                    exact hQ 0#64 hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2_a ix2_b mem2 hml2
                      (fun h => absurd rfl h)
                · tactic => exact bv64_dec_measure hhilt
                · tactic =>
                    rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ m3 pk4 hpk4 _ _
                    exact bv64_load_hyps_step_wrap hpsL hps58 hm256 hpos2 hposLt hliEq hliFit
                      hhilt hwf1 hnh1 hns1 hsp1 hskip1 hhyps1 hh2L hp2L htm2L htc2L htmpM2L htmpC2L
                      hix2aL hix2bL hu64 hu58 hwf2 hideal2 hext2 (hstk2 rfl) hc
                      (eval_sep_swap1_2r hml') hpk1 hpk2 hpk3 hpk4 (by framecalc)
          · -- hi == m -> return pos
            fsteps
            tactic =>
              have hhieq : hi.toNat = m.toNat := Nat.le_antisymm hhile (Nat.not_lt.mp hc)
              have hhiEqBV : hi = m := BitVec.eq_of_toNat_eq hhieq
              refine hQ pos hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1 ix2_1 ml hml fun _ =>
                ⟨hposLe, hwf1, hideal1, hsp1, by rw [hnh1, hhiEqBV], by rw [← hhieq]; exact hskip1,
                 fun ctx hhyps h hh => hhyps1 ctx (hhieq ▸ hhyps) h (hhieq ▸ hh)⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
