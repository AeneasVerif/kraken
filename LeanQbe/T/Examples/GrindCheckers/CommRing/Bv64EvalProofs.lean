/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64MulProofs
import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnEvalStepKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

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

private theorem eval_sep_assoc_l9 {A B C D E F G H R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ R)))))))) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem eval_eq_len_le {a b u : Nat} (h : a ≤ u) (he : b = u) : a ≤ b := he ▸ h

private theorem eval_eq_len_lt {a b u : Nat} (h : a < u) (he : b = u) : a < b := he ▸ h

private theorem eval_op0_hmtop_fit {unit mtop : BitVec 64} (hu : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hle : mtop.toNat ≤ 2 * unit.toNat) (hnc : ¬(2 * unit).toNat < (mtop + 2#64).toNat) :
    mtop.toNat + 2 ≤ 2 * unit.toNat := by
  have h2u : (2 * unit).toNat = 2 * unit.toNat := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hm2 : (mtop + 2#64).toNat = mtop.toNat + 2 :=
    bv64_add_toNat mtop 2#64 (by rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; omega)
  rw [h2u, hm2] at hnc
  exact Nat.not_lt.mp hnc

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
                hpkH1 hpkH2 hpkH3 hpkH4 hpkH5 hpkH6 (eval_sep_assoc_l9 (by assumption)) hQ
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
                      hu64 hu58 hwf hideal hop1 hc hspLt hpkH1 hpkH2 hpkH3 hpkH4
                      (eval_sep_assoc_l9 (by assumption)) hQ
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
                      hpkH5 (eval_sep_assoc_l9 (by assumption)) hQ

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
  · rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
    refine bv64RpnKit.eval_step_ge2_wp Γ (bv64_has_opAddSub hAdd) (bv64_has_opNeg hNeg)
      (bv64_has_mulSlices hMul) (bv64_has_opPow hPow) work unit w allow_cert mem Q X (by omega)
      ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩, R, hm, hwf,
        (bv64RpnKit_ideal_iff _ _).mpr hideal,
        fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
          st'.ix st'.ix2 m' hm' fun hr => ?_⟩
    obtain ⟨hwf', hideal', hext', hrpn⟩ := hpost hr
    exact ⟨hwf', (bv64RpnKit_ideal_iff _ _).mp hideal', hext', fun h0 =>
      ⟨(hrpn h0).1, fun ctx => by
        have h := (hrpn h0).2 ⟨⟩ ctx
        rwa [bv64RpnKit_stkList_eq, bv64RpnKit_stkList_eq] at h⟩⟩

/-! ## 3. `crp_bv64_eval_rpn_wp` & `crp_bv64_load_hyps_wp` -/

/-- `crp_bv64_eval_rpn` satisfies `bv64EvalRpnSpec`. -/
public theorem crp_bv64_eval_rpn_wp (Γ : Env)
    (hStep : Γ.Has "crp_bv64_eval_step" bv64EvalStepSpec) :
    ∀ xs m Q X, bv64EvalRpnSpec xs m Q X → Func.wp Γ crp_bv64_eval_rpn_body xs m Q X := by
  rintro ⟨work, unit, code, len, allow_cert, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, cs, R, hm, hlenLe, hcsLt, hwf, hideal, hQ⟩
  refine bv64RpnKit.eval_rpn_wp Γ (bv64_has_evalStep hStep) (work, unit, code, len, allow_cert, ())
    mem Q X ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩, cs, R, hm, hlenLe, hcsLt, hwf,
      (bv64RpnKit_ideal_iff _ _).mpr hideal,
      fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
        st'.ix st'.ix2 m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', hrpn⟩ := hpost hr
  exact ⟨hwf', (bv64RpnKit_ideal_iff _ _).mp hideal', hext', fun h0 =>
    ⟨(hrpn h0).1, fun ctx => by
      have h := (hrpn h0).2 ⟨⟩ ctx
      rwa [bv64RpnKit_stkList_eq, bv64RpnKit_stkList_eq] at h⟩⟩

/-- `crp_bv64_load_hyps` satisfies `bv64LoadHypsSpec`. -/
public theorem crp_bv64_load_hyps_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec) :
    ∀ xs m Q X, bv64LoadHypsSpec xs m Q X → Func.wp Γ crp_bv64_load_hyps_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, m, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, ps, R, hm, hpsL, hps58, hps2, hm256,
     hsp0, hnh0, hns0, hwf, hideal, hQ⟩
  refine bv64RpnKit.load_hyps_wp Γ (bv64_has_evalRpn hEval) (prob, pwords, work, unit, m, ())
    mem Q X ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩, ps, R, hm, hpsL, hps58, hps2,
      hm256, hsp0, hnh0, hns0, hwf, (bv64RpnKit_ideal_iff _ _).mpr hideal,
      fun pos hdr' st' m' hm' hpost => hQ pos hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon
        st'.tmpCoef st'.ix st'.ix2 m' hm' fun hpos => ?_⟩
  obtain ⟨hpLe, hwf', hideal', h2, h3, hskip, hhyps⟩ := hpost hpos
  exact ⟨hpLe, hwf', (bv64RpnKit_ideal_iff _ _).mp hideal', h2, h3, hskip,
    fun ctx hh h hlt => hhyps ⟨⟩ ctx hh h hlt⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
