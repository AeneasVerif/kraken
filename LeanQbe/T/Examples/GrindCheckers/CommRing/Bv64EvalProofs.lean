/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64MulProofs
import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnEvalStepKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit

/-!
# `GrindCheckers.CommRing.Bv64EvalProofs`: Profile A RPN Evaluator & Hypothesis Loader WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_bv64_eval_step_wp`
* `crp_bv64_eval_rpn_wp`
* `crp_bv64_load_hyps_wp`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. `bv64StkList` & Pure Postcondition Helpers -/

private theorem eval_len_set {l : List (BitVec 64)} {i n : Nat} {v : BitVec 64}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

private theorem set_len {l : List (BitVec 64)} {i k : Nat} {v : BitVec 64}
    (h : k < l.length) : k < (l.set i v).length := by
  rw [List.length_set]; exact h

private theorem sep4_1 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_1_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_2 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_2_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_3 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_3_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_4 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_4_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem bv64WorkMem_split_hptc4 {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 2 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ 2048 + 8 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (bv64PtrPool work) pool ⋆
       array64 (bv64PtrTmon work unit) tmon ⋆ array64 (bv64PtrTcoef work unit) tcoef ⋆ Rrest) m ∧
      ∀ (hdr' pool' tm' tc' : List (BitVec 64)) (m' : Mem 64),
        hdr'.length = 2048 → pool'.length = 2 * unit.toNat →
        tm'.length = unit.toNat → tc'.length = unit.toNat →
        (array64 work hdr' ⋆ array64 (bv64PtrPool work) pool' ⋆
         array64 (bv64PtrTmon work unit) tm' ⋆ array64 (bv64PtrTcoef work unit) tc' ⋆ Rrest) m' →
        (Bv64WorkMem work unit.toNat hdr' pool' tm' tc' tmpMon tmpCoef ix ix2 ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩ := bv64WorkMem_to_sep hm
  let tailP : Mem 64 → Prop :=
    array64 (bv64PtrTmpMon work unit) tmpMon ⋆
    array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
    array64 (bv64PtrIx work unit) ix ⋆
    array64 (bv64PtrIx2 work unit) ix2 ⋆ R
  refine ⟨h1, h2, h3, h4, h10, tailP, ?_, fun _ _ _ _ _ hh' hp' htm' htc' hm' => ?_⟩
  · simp only [tailP, sep_assoc] at hsep ⊢; exact hsep
  · refine bv64WorkMem_of_sep hh' hp' htm' htc' h5 h6 h7 h8 h9 h10 ?_
    simp only [tailP, sep_assoc] at hm' ⊢; exact hm'

private theorem bv64StkList_ext {unit : Nat}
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

private theorem bv64_land_255 (w : BitVec 64) : (w &&& 255#64).toNat = Nat.land w.toNat 255 := by
  rw [BitVec.toNat_and]; rfl

private theorem bv64_ushr_8 (w : BitVec 64) : (w >>> 8#64).toNat = Nat.shiftRight w.toNat 8 := by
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
    rcases hwf with ⟨_, _, _, _, _, hnh, hns, _, hstk, hhyp, hstp⟩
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
            rw [hpL, hmEq]; omega)]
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
        rw [hpL, hmEq]; omega)]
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

private theorem crp_bv64_eval_step_op01_wp (Γ : Env) :
    ∀ (work unit w allow_cert : BitVec 64) m Q X, (w &&& 255#64).toNat < 2 →
      bv64EvalStepSpec (work, unit, w, allow_cert, ()) m Q X →
      Func.wp Γ crp_bv64_eval_step_body (work, unit, w, allow_cert, ()) m Q X := by
  rintro work unit w allow_cert mem Q X hopLt2
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
  obtain ⟨hhL, hpL, htmL, htcL, hu58, Rrest, hsep, hre⟩ := bv64WorkMem_split_hptc4 hm
  clear hm
  unfold Func.wp crp_bv64_eval_step_body; dsimp only [op1, op2]
  refine kit_wp_mul_add (kit_wp_step_mul_i64 (kit_wp_mul_add (kit_wp_mul_add
    (kit_wp_step_mul_i64 (kit_wp_step_and_i64 (kit_wp_step_lshr8_i64
      (kit_wp_jnz_eq (fun hcOp0 => ?_) fun hcOpNe0 => ?_)))))))
  · -- op == 0 (`PUSH_VAR`)
    have hop0 : (w &&& 255#64).toNat = 0 := by
      dsimp only [Arg.val] at hcOp0
      change (w &&& 255).toNat = 0; rw [hcOp0]; rfl
    clear hcOp0 hopLt2
    refine kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfail) fun hargLt' => ?_
    refine kit_wp_mul_add (wp_load_array64 (i := 2) (kit_addr_mul8_imm work 2) (hhL ▸ by decide)
      (sep4_1 hsep) ?_)
    refine kit_wp_mul_add (wp_load_array64 (i := 0) (kit_addr_mul8_imm work 0) (hhL ▸ by decide)
      (sep4_1 hsep) ?_)
    refine kit_wp_mul_add (wp_load_array64 (i := 1) (kit_addr_mul8_imm work 1) (hhL ▸ by decide)
      (sep4_1 hsep) ?_)
    refine kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfail) fun hspLt' => ?_
    refine kit_wp_step_add_i64
      (kit_wp_jnz_ugt (fun _ => by rw [wp_ret]; exact hfail) fun hcM => ?_)
    refine kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfail) fun httLt' => ?_
    dsimp only [Arg.val] at hargLt' hspLt' hcM httLt'
    have hargLt : (w >>> 8#64).toNat < 2 ^ 32 := by
      rw [BitVec.ushiftRight_eq']; exact hargLt'
    have hh0 : 0 < hdr.length := hhL ▸ by decide
    have hh1 : 1 < hdr.length := hhL ▸ by decide
    have hh2 : 2 < hdr.length := hhL ▸ by decide
    have hmEq : hdr[0]'hh0 = hdr.getD 0 0#64 := bv64_getElem_getD0 hdr hh0 rfl
    have htEq : hdr[1]'hh1 = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr hh1 rfl
    have hsEq : hdr[2]'hh2 = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr hh2 rfl
    have hspLt : (hdr.getD 2 0#64).toNat < 64 := hsEq ▸ hspLt'
    have hsp1024 : (hdr[2]'hh2).toNat < 1024 := Nat.lt_trans hspLt' (by decide)
    have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := htEq ▸ httLt'
    have hmtopFit' : (hdr[0]'hh0).toNat + 2 ≤ 2 * unit.toNat := by
      have h2u : (2 * unit).toNat = 2 * unit.toNat := by
        rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hm2 : (hdr[0]'hh0 + 2).toNat = (hdr[0]'hh0).toNat + 2 := by
        have hmLe : (hdr[0]'hh0).toNat ≤ 2 * unit.toNat := hmEq.symm ▸ hwf.2.1
        rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      rwa [h2u, hm2] at hcM
    have hmtopFit : (hdr.getD 0 0#64).toNat + 2 ≤ 2 * unit.toNat := hmEq ▸ hmtopFit'
    have hm1eq : (hdr[0]'hh0 + 1).toNat = (hdr[0]'hh0).toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_var (bv64PtrPool work) (hdr[0]'hh0))
      (hpL ▸ by omega) (sep4_2 hsep) fun m1 hm1 => ?_)
    refine kit_wp_add_mul_add (kit_wp_step_shl_i64 (kit_wp_step_or_i64
      (wp_store_array64 (Common.addr_mul8 (bv64PtrPool work) _ _ hm1eq)
        (set_len (hpL ▸ hmtopFit')) hm1 fun m2 hm2 => ?_)))
    refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_var (bv64PtrTmon work unit) _)
      (htmL ▸ httLt') (sep4_3 (sep4_2_back hm2)) fun m3 hm3 => ?_)
    refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_var (bv64PtrTcoef work unit) _)
      (htcL ▸ httLt') (sep4_4 (sep4_3_back hm3)) fun m4 hm4 => ?_)
    have hhB : 64 + (hdr[2]'hh2).toNat < hdr.length := by rw [hhL, hsEq]; omega
    have hhLv : 128 + (hdr[2]'hh2).toNat < hdr.length := by rw [hhL, hsEq]; omega
    have hhI : 192 + (hdr[2]'hh2).toNat < hdr.length := by rw [hhL, hsEq]; omega
    refine kit_wp_mul_add (kit_wp_step_add_i64 (wp_store_array64 (kit_addr_mul8_imm work 0) hh0
      (sep4_1 (sep4_4_back hm4)) fun m5 hm5 => ?_))
    refine kit_wp_mul_add (kit_wp_step_add_i64 (wp_store_array64 (kit_addr_mul8_imm work 1)
      (set_len hh1) hm5 fun m6 hm6 => ?_))
    refine kit_wp_add_mul_add (wp_store_array64
      (kit_addr_add_c_mul8 work 64 _ (by decide) hsp1024)
      (set_len (set_len hhB)) hm6 fun m7 hm7 => ?_)
    refine kit_wp_add_mul_add (wp_store_array64
      (kit_addr_add_c_mul8 work 128 _ (by decide) hsp1024)
      (set_len (set_len (set_len hhLv))) hm7 fun m8 hm8 => ?_)
    refine kit_wp_add_mul_add (wp_store_array64
      (kit_addr_add_c_mul8 work 192 _ (by decide) hsp1024)
      (set_len (set_len (set_len (set_len hhI)))) hm8 fun m9 hm9 => ?_)
    refine kit_wp_mul_add (kit_wp_step_add_i64 (wp_store_array64 (kit_addr_mul8_imm work 2)
      (set_len (set_len (set_len (set_len (set_len hh2))))) hm9 fun mF hmF => ?_))
    rw [wp_ret]; dsimp only [Arg.val] at hmF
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
    obtain ⟨hwf', hideal', hext', hpost4⟩ := bv64_eval_op0_finish hhL hpL htmL htcL
      hwf hideal hu58 hop0 hargLt hspLt hmtopFit httLt hmEq htEq rfl rfl rfl hpkH6
    have hwmF := hre _ _ _ _ mF
      (eval_len_set (eval_len_set (eval_len_set (eval_len_set (eval_len_set (eval_len_set hhL))))))
      (eval_len_set (eval_len_set hpL)) (eval_len_set htmL) (eval_len_set htcL) (sep4_1_back hmF)
    exact hQ 1#64 _ _ _ _ tmpMon tmpCoef ix ix2 mF hwmF
      fun _ => ⟨hwf', hideal', hext', fun _ => hpost4⟩
  · -- op != 0 -> op == 1 (`PUSH_INT64`)
    have hopNe0 : (w &&& 255#64).toNat ≠ 0 := by
      dsimp only [Arg.val] at hcOpNe0
      intro hz; exact hcOpNe0 (BitVec.eq_of_toNat_eq hz)
    have hop1 : (w &&& 255#64).toNat = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ hopLt2) (Nat.pos_of_ne_zero hopNe0)
    clear hcOpNe0 hopNe0 hopLt2
    refine kit_wp_jnz_eq (fun _ => ?_) fun hcOpNe1 => by
      dsimp only [Arg.val] at hcOpNe1
      exact absurd (BitVec.eq_of_toNat_eq hop1) hcOpNe1
    have hh1 : 1 < hdr.length := hhL ▸ by decide
    have hh2 : 2 < hdr.length := hhL ▸ by decide
    refine kit_wp_mul_add (wp_load_array64 (i := 2) (kit_addr_mul8_imm work 2) hh2
      (sep4_1 hsep) ?_)
    refine kit_wp_mul_add (wp_load_array64 (i := 1) (kit_addr_mul8_imm work 1) hh1
      (sep4_1 hsep) ?_)
    refine kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfail) fun hspLt' => ?_
    refine kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfail) fun httLt' => ?_
    dsimp only [Arg.val] at hspLt' httLt'
    have htEq : hdr[1]'hh1 = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr hh1 rfl
    have hsEq : hdr[2]'hh2 = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr hh2 rfl
    have hspLt : (hdr.getD 2 0#64).toNat < 64 := hsEq ▸ hspLt'
    have hsp1024 : (hdr[2]'hh2).toNat < 1024 := Nat.lt_trans hspLt' (by decide)
    have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := htEq ▸ httLt'
    have hhB : 64 + (hdr[2]'hh2).toNat < hdr.length := by rw [hhL, hsEq]; omega
    have hhLv : 128 + (hdr[2]'hh2).toNat < hdr.length := by rw [hhL, hsEq]; omega
    have hhI : 192 + (hdr[2]'hh2).toNat < hdr.length := by rw [hhL, hsEq]; omega
    refine kit_wp_step_sext32_64 (kit_wp_step_ashr_i64
      (kit_wp_jnz_eq (fun hcC0 => ?_) fun _ => ?_))
    · -- c == 0
      refine kit_wp_add_mul_add (wp_store_array64
        (kit_addr_add_c_mul8 work 64 _ (by decide) hsp1024) hhB (sep4_1 hsep) fun m1 hm1 => ?_)
      refine kit_wp_add_mul_add (wp_store_array64
        (kit_addr_add_c_mul8 work 128 _ (by decide) hsp1024) (set_len hhLv) hm1 fun m2 hm2 => ?_)
      refine kit_wp_add_mul_add (wp_store_array64
        (kit_addr_add_c_mul8 work 192 _ (by decide) hsp1024)
        (set_len (set_len hhI)) hm2 fun m3 hm3 => ?_)
      refine kit_wp_mul_add (kit_wp_step_add_i64 (wp_store_array64 (kit_addr_mul8_imm work 2)
        (set_len (set_len (set_len hh2))) hm3 fun mF hmF => ?_))
      rw [wp_ret]; dsimp only [Arg.val] at hcC0 hmF
      have hpkH4 : ((((hdr.set (64 + (hdr[2]'hh2).toNat) (hdr[1]'hh1)).set
          (128 + (hdr[2]'hh2).toNat) 0).set (192 + (hdr[2]'hh2).toNat) 0).set
          2 (hdr[2]'hh2 + 1)) =
          (((hdr.set (64 + (hdr.getD 2 0#64).toNat) (hdr.getD 1 0#64)).set
            (128 + (hdr.getD 2 0#64).toNat) 0#64).set
            (192 + (hdr.getD 2 0#64).toNat) 0#64).set
            2 (hdr.getD 2 0#64 + 1#64) := by
        rw [hsEq, htEq]; rfl
      obtain ⟨hwf', hideal', hext', hpost4⟩ := bv64_eval_op1z_finish hhL hpL htmL htcL
        hwf hideal hop1 hcC0 hspLt rfl hpkH4
      have hwmF := hre _ pool tmon tcoef mF
        (eval_len_set (eval_len_set (eval_len_set (eval_len_set hhL))))
        hpL htmL htcL (sep4_1_back hmF)
      exact hQ 1#64 _ pool tmon tcoef tmpMon tmpCoef ix ix2 mF hwmF
        fun _ => ⟨hwf', hideal', hext', fun _ => hpost4⟩
    · -- c != 0
      refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_var (bv64PtrTmon work unit) _)
        (htmL ▸ httLt') (sep4_3 hsep) fun m1 hm1 => ?_)
      refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_var (bv64PtrTcoef work unit) _)
        (htcL ▸ httLt') (sep4_4 (sep4_3_back hm1)) fun m2 hm2 => ?_)
      refine kit_wp_mul_add (kit_wp_step_add_i64 (wp_store_array64 (kit_addr_mul8_imm work 1) hh1
        (sep4_1 (sep4_4_back hm2)) fun m3 hm3 => ?_))
      refine kit_wp_add_mul_add (wp_store_array64
        (kit_addr_add_c_mul8 work 64 _ (by decide) hsp1024) (set_len hhB) hm3 fun m4 hm4 => ?_)
      refine kit_wp_add_mul_add (wp_store_array64
        (kit_addr_add_c_mul8 work 128 _ (by decide) hsp1024)
        (set_len (set_len hhLv)) hm4 fun m5 hm5 => ?_)
      refine kit_wp_add_mul_add (wp_store_array64
        (kit_addr_add_c_mul8 work 192 _ (by decide) hsp1024)
        (set_len (set_len (set_len hhI))) hm5 fun m6 hm6 => ?_)
      refine kit_wp_mul_add (kit_wp_step_add_i64 (wp_store_array64 (kit_addr_mul8_imm work 2)
        (set_len (set_len (set_len (set_len hh2)))) hm6 fun mF hmF => ?_))
      rw [wp_ret]; dsimp only [Arg.val] at hmF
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
          (w.sshiftRight (((8 : BitVec 32).signExtend 64).toNat % 64)) =
          tcoef.set (hdr.getD 1 0#64).toNat (w.sshiftRight 8) := by
        rw [htEq]; rfl
      obtain ⟨hwf', hideal', hext', hpost4⟩ := bv64_eval_op1nz_finish hhL hpL htmL htcL
        hwf hideal hu58 hop1 hspLt httLt rfl hpkM hpkC hpkH5
      have hwmF := hre _ pool _ _ mF
        (eval_len_set (eval_len_set (eval_len_set (eval_len_set (eval_len_set hhL)))))
        hpL (eval_len_set htmL) (eval_len_set htcL) (sep4_1_back hmF)
      exact hQ 1#64 _ pool _ _ tmpMon tmpCoef ix ix2 mF hwmF
        fun _ => ⟨hwf', hideal', hext', fun _ => hpost4⟩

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
