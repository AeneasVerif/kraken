/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64MulProofs
import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnEvalStepKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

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

private theorem bv64_2u_lt64 {u : Nat} (hu : 2048 + 8 * u < 2 ^ 58) : 2 * u < 2 ^ 64 := by
  have h1 : 2 * u ≤ 8 * u := Nat.mul_le_mul_right u (by decide)
  exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_add_left _ _)) hu) (by decide)

private theorem bv64_u_lt64 {u : Nat} (hu : 2048 + 8 * u < 2 ^ 58) : u < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left u (by decide : 0 < 2)) (bv64_2u_lt64 hu)

private theorem bv64_hdr_slot_lt {h : List (BitVec 64)} (hh : h.length = 2048)
    {c s : Nat} (hc : c ≤ 192) (hs : s < 64) : c + s < h.length :=
  hh ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hc hs) (by decide)

private theorem bv64_polySlice_set1 (tm tc : List (BitVec 64)) (t : Nat) (vm vc : BitVec 64)
    (htm : t < tm.length) (htc : t < tc.length) :
    polySlice (tm.set t vm) (tc.set t vc) t 1 = [(vm, vc)] := by
  have htm1 : t + 1 ≤ (tm.set t vm).length := by rw [List.length_set]; exact htm
  have htc1 : t + 1 ≤ (tc.set t vc).length := by rw [List.length_set]; exact htc
  rw [show (1 : Nat) = 0 + 1 from rfl, polySlice_succ _ _ _ _ htm1 htc1,
    polySlice_zero, List.nil_append]
  have h1 : (tm.set t vm)[t + 0]'(by rw [List.length_set]; exact htm) = vm := by
    rw [bv64_getElem_getD0 _ _ (Nat.add_zero _), bv64_getD_set_self _ _ _ htm]
  have h2 : (tc.set t vc)[t + 0]'(by rw [List.length_set]; exact htc) = vc := by
    rw [bv64_getElem_getD0 _ _ (Nat.add_zero _), bv64_getD_set_self _ _ _ htc]
  rw [h1, h2]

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
    array64 (bv64PtrTmpMon work unit) tmpMon ⋆ array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
    array64 (bv64PtrIx work unit) ix ⋆ array64 (bv64PtrIx2 work unit) ix2 ⋆ R
  refine ⟨h1, h2, h3, h4, h10, tailP, ?_, fun _ _ _ _ _ hh' hp' htm' htc' hm' => ?_⟩
  · dsimp only [tailP]; fperm hsep
  · refine bv64WorkMem_of_sep hh' hp' htm' htc' h5 h6 h7 h8 h9 h10 ?_
    dsimp only [tailP] at hm'; fperm hm'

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
      hk htop.1 htop.2 ctx
    have htl := bv64StkList_ext hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' ctx k
      (Nat.le_of_succ_le hk) (fun s hs => hstk s (Nat.lt_succ_of_lt hs))
    rw [hhd, htl]

private theorem bv64_land_255 (w : BitVec 64) : (w &&& 255#64).toNat = Nat.land w.toNat 255 := by
  rw [BitVec.toNat_and]; rfl

private theorem bv64_ushr_8 (w : BitVec 64) : (w >>> 8#64).toNat = Nat.shiftRight w.toNat 8 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]; rfl

private theorem rpnStepK_op (ctx : Context (BitVec 64)) (w : BitVec 64) (stk : List (BitVec 64)) :
    let op := (w &&& 255#64).toNat
    let arg := (w >>> 8#64).toNat
    (op = 0 → rpnStepK ctx w.toNat stk = ctx.get arg :: stk) ∧
    (op = 1 → rpnStepK ctx w.toNat stk = w.sshiftRight 8 :: stk) ∧
    (op = 2 → ∀ b a t, stk = b :: a :: t → rpnStepK ctx w.toNat stk = (a + b) :: t) ∧
    (op = 3 → ∀ b a t, stk = b :: a :: t → rpnStepK ctx w.toNat stk = (a - b) :: t) ∧
    (op = 4 → ∀ a t, stk = a :: t → rpnStepK ctx w.toNat stk = (-a) :: t) ∧
    (op = 5 → ∀ b a t, stk = b :: a :: t → rpnStepK ctx w.toNat stk = (a * b) :: t) ∧
    (op = 6 → ∀ a t, stk = a :: t → rpnStepK ctx w.toNat stk = (a ^ arg) :: t) := by
  have hland := bv64_land_255 w; have hushr := bv64_ushr_8 w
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
  have hsp1 : (hdr.getD 2 0#64 + 1#64).toNat = sp + 1 :=
    bv64_add1_toNat _ (Nat.lt_trans (Nat.succ_lt_succ hspLt) (by decide))
  obtain ⟨hg0, hg1, hg2, hg3, hg4, hgB, hgL, hgI, hgStk, hgHyp, hgStp⟩ :=
    hdr_set6_push_slots (sp := sp) (v0 := mtop') (v1 := ttop') (v2 := base')
      (v3 := len') (v4 := id') (v5 := hdr.getD 2 0#64 + 1#64) hhL hspLt
  rw [← hhdr'] at hg0 hg1 hg2 hg3 hg4 hgB hgL hgI hgStk hgHyp hgStp
  rcases hwf with ⟨hm1, hm0U, hp0, ht0U, hspLe, hnh, hns, hmV, hstk, hhyp, hstp⟩
  have hp0' : pool'.getD 0 0#64 = 0#64 := by
    rw [list_getD_prefix 0#64 hpPref hm1 (hpL ▸ hm0U) (hpL' ▸ hm0U)]; exact hp0
  have hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef' := by
    refine ⟨hg0 ▸ Nat.lt_of_lt_of_le hm1 hmLe, hg0 ▸ hmU, hp0', hg1 ▸ htU,
      by rw [hg2, hsp1]; exact hspLt, hg3 ▸ hnh, hg4 ▸ hns,
      fun k hk => by rw [hg0]; rw [hg1] at hk; exact hmV' k hk,
      fun s hs => by
        rw [hg2, hsp1] at hs; rw [hg1]
        by_cases hlt : s < sp
        · obtain ⟨a, b, c⟩ := hgStk s hlt; rw [a, b, c]
          exact ⟨Nat.le_trans (hstk s hlt).1 htLe, (hstk s hlt).2⟩
        · rw [eq_of_lt_succ_not_lt hs hlt, hgB, hgL, hgI]; exact ⟨hbnd', hid01⟩,
      fun h hh => by
        rw [hg3] at hh; obtain ⟨a, b⟩ := hgHyp h; rw [a, b, hg1]
        exact Nat.le_trans (hhyp h hh) htLe,
      fun t ht => by
        rw [hg4] at ht; obtain ⟨a, b⟩ := hgStp t; rw [a, b, hg1]
        exact Nat.le_trans (hstp t ht) htLe⟩
  have hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef' :=
    ⟨hg0 ▸ hmLe, hg1 ▸ htLe, hpPref, htmPref, htcPref,
      hg3, hg4 ▸ Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have hwf0 : Bv64StateWf unit hdr pool tmon tcoef :=
    ⟨hm1, hm0U, hp0, ht0U, hspLe, hnh, hns, hmV, hstk, hhyp, hstp⟩
  have hideal' : Bv64IdealSound hdr' pool' tmon' tcoef' := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 :=
      fun h hh => by
        rw [← bv64Extends_hypDen hwf0 hpL hpL' htmL htmL' htcL htcL' hext hwf' hh ctx]
        exact hhyps h (hg3.symm ▸ hh)
    have hb := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2, hsp1] at hs
      by_cases hlt : s < sp
      · obtain ⟨a, b, c⟩ := hgStk s hlt; rw [c] at hid
        rw [bv64Extends_stkDen hwf0 hpL hpL' htmL htmL' htcL htcL' hext hwf' hlt a b ctx]
        exact hb.1 s hlt hid
      · rw [eq_of_lt_succ_not_lt hs hlt] at hid ⊢
        rw [hgI] at hid; unfold bv64StkDen; rw [hgB, hgL]; exact hidSound ctx hhyps0 hid
    · rw [hg4] at ht
      rw [bv64Extends_stepDen hwf0 hpL hpL' htmL htmL' htcL htcL' hext hwf' ht ctx]
      exact hb.2 t ht
  refine ⟨hwf', hideal', hext, hg4, by rw [hg2, hsp1], fun ctx => ?_⟩
  rw [hg2, hsp1]; dsimp only [bv64StkList]; congr 1
  · unfold bv64StkDen; rw [hgB, hgL]
  · exact bv64StkList_ext hwf0 hpL hpL' htmL htmL' htcL htcL' hext hwf' ctx sp (Nat.le_refl _)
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
  have hpkP2L : pkP2.length = 2 * unit := hpkP2 ▸ len_set (len_set hpL)
  have hpkML : pkM.length = unit := hpkM ▸ len_set htmL
  have hpkCL : pkC.length = unit := hpkC ▸ len_set htcL
  have hmFit : mtop.toNat + 2 ≤ 2 * unit := hmEq ▸ hmtopFit
  have htFit : ttop.toNat < unit := htEq ▸ httLt
  have hm2 : (mtop + 2#64).toNat = mtop.toNat + 2 :=
    bv64_add_toNat mtop 2#64 (Nat.lt_of_le_of_lt hmFit (bv64_2u_lt64 hu58))
  have ht1 : (ttop + 1#64).toNat = ttop.toNat + 1 :=
    bv64_add1_toNat ttop (Nat.lt_of_le_of_lt htFit (bv64_u_lt64 hu58))
  have hmLtPool : mtop.toNat < pool.length :=
    hpL ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) hmFit
  have hm1LtPool : mtop.toNat + 1 < (pool.set mtop.toNat 1#64).length := by
    rw [List.length_set, hpL]; exact hmFit
  have hpPref : pkP2.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat := by
    rw [hpkP2, ← hmEq, bv64_take_set_ge _ _ _ _ (Nat.le_succ _),
      bv64_take_set_ge _ _ _ _ (Nat.le_refl _)]
  have hpG0 : pkP2.getD mtop.toNat 0#64 = 1#64 := by
    rw [hpkP2, bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self _)),
      bv64_getD_set_self _ _ _ hmLtPool]
  have hmV' : ∀ k < (ttop + 1#64).toNat, MonValid pkP2 (mtop + 2#64).toNat
      (pkM.getD k 0#64).toNat := by
    intro k hk; rw [ht1] at hk; rw [hpkM]
    by_cases hlt : k < ttop.toNat
    · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt hlt)]
      exact (monValid_prefix hpPref (hm2.symm ▸ hmEq ▸ Nat.le_add_right _ 2)
        (hpkP2L.symm ▸ hm2.symm ▸ hmFit) (hwf.2.2.2.2.2.2.2.1 k (htEq ▸ hlt))).1
    · rw [eq_of_lt_succ_not_lt hk hlt, bv64_getD_set_self _ _ _ (htmL ▸ htFit)]
      refine ⟨hm2.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _),
        hpkP2L.symm ▸ hm2.symm ▸ hmFit, ?_⟩
      rw [hpG0, hm2]; exact Nat.le_refl _
  have hpost := bv64_eval_push_post hhL hpL hpkP2L htmL hpkML htcL hpkCL hwf hideal
    hspLt (hm2.symm ▸ hmEq ▸ Nat.le_add_right _ 2) (hm2.symm ▸ hmFit) hpPref
    (ht1.symm ▸ htEq ▸ Nat.le_succ _) (ht1.symm ▸ htFit)
    (by rw [hpkM, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    (by rw [hpkC, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    hmV' (ht1.symm ▸ Nat.le_refl _) (Or.inl rfl) (fun _ _ h => absurd h (by decide)) hpkH6
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, fun ctx => ?_⟩
  rw [hpost.2.2.2.2.2 ctx, (rpnStepK_op ctx w _).1 hop0]; congr 1
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hpkM, hpkC,
    bv64_polySlice_set1 tmon tcoef ttop.toNat mtop 1#64 (htmL ▸ htFit) (htcL ▸ htFit)]
  simp only [polyDenA, BitVec.add_zero, BitVec.one_mul]
  have hpG1 : pkP2.getD (mtop.toNat + 1) 0#64 =
      packMonWord (BitVec.ofNat 64 (w >>> 8#64).toNat) 1#64 := by
    rw [hpkP2, bv64_getD_set_self _ _ _ hm1LtPool, BitVec.ofNat_toNat]; rfl
  exact monWordsDen_single_var ctx pkP2 mtop.toNat (w >>> 8#64).toNat hargLt hpG0
    (hpkP2L.symm ▸ hmFit) hpG1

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
    rw [hdr_set_noop hdr 0 (hhL ▸ by decide), hdr_set_noop hdr 1 (hhL ▸ by decide), hpkH4]
  have hpost := bv64_eval_push_post hhL hpL hpL htmL htmL htcL htcL hwf hideal
    hspLt (Nat.le_refl _) hwf.2.1 rfl (Nat.le_refl _) hwf.2.2.2.1 rfl rfl
    hwf.2.2.2.2.2.2.2.1 (by rw [htEq]; exact Nat.le_refl _) (Or.inl rfl)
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
    rw [hdr_set_noop hdr 0 (hhL ▸ by decide), hpkH5]
  have hpkML : pkM.length = unit := hpkM ▸ len_set htmL
  have hpkCL : pkC.length = unit := hpkC ▸ len_set htcL
  have htFit : ttop.toNat < unit := htEq ▸ httLt
  have ht1 : (ttop + 1#64).toNat = ttop.toNat + 1 :=
    bv64_add1_toNat ttop (Nat.lt_of_le_of_lt htFit (bv64_u_lt64 hu58))
  have hmV' : ∀ k < (ttop + 1#64).toNat, MonValid pool (hdr.getD 0 0#64).toNat
      (pkM.getD k 0#64).toNat := by
    intro k hk; rw [ht1] at hk; rw [hpkM]
    by_cases hlt : k < ttop.toNat
    · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt hlt)]
      exact hwf.2.2.2.2.2.2.2.1 k (htEq ▸ hlt)
    · rw [eq_of_lt_succ_not_lt hk hlt, bv64_getD_set_self _ _ _ (htmL ▸ htFit)]
      have hp0' : (pool.getD 0 0#64).toNat = 0 := by rw [hwf.2.2.1]; rfl
      refine ⟨hwf.1, hpL.symm ▸ hwf.2.1, ?_⟩
      change 0 + 1 + (pool.getD 0 0#64).toNat ≤ _; rw [hp0']; exact hwf.1
  have hpost := bv64_eval_push_post hhL hpL hpL htmL hpkML htcL hpkCL hwf hideal
    hspLt (Nat.le_refl _) hwf.2.1 rfl (ht1.symm ▸ htEq ▸ Nat.le_succ _) (ht1.symm ▸ htFit)
    (by rw [hpkM, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    (by rw [hpkC, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    hmV' (ht1.symm ▸ Nat.le_refl _) (Or.inl rfl) (fun _ _ h => absurd h (by decide)) hfull
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, fun ctx => ?_⟩
  rw [hpost.2.2.2.2.2 ctx, (rpnStepK_op ctx w _).2.1 hop1]; congr 1
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hpkM, hpkC,
    bv64_polySlice_set1 tmon tcoef ttop.toNat 0#64 (w.sshiftRight 8) (htmL ▸ htFit) (htcL ▸ htFit)]
  exact polyDenA_const ctx pool (w.sshiftRight 8) hwf.2.2.1

private theorem wp_bv64_hdr_push4_ret {Γ : Env} {Q : Post [i64]} {X : XPost}
    {work sp : BitVec 64} {vB vL vI : Arg Val i64}
    {hdr : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hhL : hdr.length = 2048) (hspLt : sp.toNat < 64)
    (hm : (array64 work hdr ⋆ R) m)
    (hQ : ∀ mF, (array64 work ((((hdr.set (64 + sp.toNat) vB.val).set (128 + sp.toNat) vL.val).set
        (192 + sp.toNat) vI.val).set 2 (sp + 1)) ⋆ R) mF → Q (1#64, ()) mF) :
    wp Γ Q X
      (.let_ (op2 (.add i64) (.imm 64#64) (.var sp)) fun p1 =>
       .let_ (op2 (.mul i64) (.var p1.1) (.imm 8#64)) fun p2 =>
       .let_ (op2 (.add i64) (.var work) (.var p2.1)) fun p3 =>
       .store vB (.var p3.1)
      (.let_ (op2 (.add i64) (.imm 128#64) (.var sp)) fun p4 =>
       .let_ (op2 (.mul i64) (.var p4.1) (.imm 8#64)) fun p5 =>
       .let_ (op2 (.add i64) (.var work) (.var p5.1)) fun p6 =>
       .store vL (.var p6.1)
      (.let_ (op2 (.add i64) (.imm 192#64) (.var sp)) fun p7 =>
       .let_ (op2 (.mul i64) (.var p7.1) (.imm 8#64)) fun p8 =>
       .let_ (op2 (.add i64) (.var work) (.var p8.1)) fun p9 =>
       .store vI (.var p9.1)
      (.let_ (op2 (.mul i64) (.imm 2#64) (.imm 8#64)) fun pa =>
       .let_ (op2 (.add i64) (.var work) (.var pa.1)) fun pb =>
       .let_ (op2 (.add i64) (.var sp) (.imm 1#64)) fun pc =>
       .store (.var pc.1) (.var pb.1) (.ret (.imm 1#64, ())))))) m := by
  have h1024 := Nat.lt_trans hspLt (by decide : 64 < 1024)
  refine wp_add_mul_add (wp_store_array64 (kit_addr_add_c_mul8 work 64 sp (by decide) h1024)
    (bv64_hdr_slot_lt hhL (by decide) hspLt) hm fun m1 hm1 => ?_)
  refine wp_add_mul_add (wp_store_array64 (kit_addr_add_c_mul8 work 128 sp (by decide) h1024)
    (set_lt (bv64_hdr_slot_lt hhL (by decide) hspLt)) hm1 fun m2 hm2 => ?_)
  refine wp_add_mul_add (wp_store_array64 (kit_addr_add_c_mul8 work 192 sp (by decide) h1024)
    (set_lt (set_lt (bv64_hdr_slot_lt hhL (by decide) hspLt))) hm2 fun m3 hm3 => ?_)
  refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 2)
    (set_lt (set_lt (set_lt (hhL ▸ by decide)))) hm3 fun mF hmF => ?_))
  rw [wp_ret]; exact hQ mF hmF

private theorem crp_bv64_eval_step_op01_wp (Γ : Env) :
    ∀ (work unit w allow_cert : BitVec 64) m Q X, (w &&& 255#64).toNat < 2 →
      bv64EvalStepSpec (work, unit, w, allow_cert, ()) m Q X →
      Func.wp Γ crp_bv64_eval_step_body (work, unit, w, allow_cert, ()) m Q X := by
  rintro work unit w allow_cert mem Q X hopLt2
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
  have hret0 : wp Γ Q X (.ret (.imm (t := i64) 0#64, ())) mem := by rw [wp_ret]; exact hfail
  obtain ⟨hhL, hpL, htmL, htcL, hu58, Rrest, hsep, hre⟩ := bv64WorkMem_split_hptc4 hm
  clear hm
  have hh0 : 0 < hdr.length := hhL ▸ by decide
  have hh1 : 1 < hdr.length := hhL ▸ by decide
  have hh2 : 2 < hdr.length := hhL ▸ by decide
  have hmEq : hdr[0]'hh0 = hdr.getD 0 0#64 := bv64_getElem_getD0 hdr hh0 rfl
  have htEq : hdr[1]'hh1 = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr hh1 rfl
  have hsEq : hdr[2]'hh2 = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr hh2 rfl
  unfold Func.wp crp_bv64_eval_step_body; dsimp only [op1, op2]
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add
    (wp_step_mul_i64 (wp_step_and_i64 (kit_wp_step_lshr8_i64
      (wp_jnz_eq (fun hcOp0 => ?_) fun hcOpNe0 => ?_)))))))
  · -- op == 0 (`PUSH_VAR`)
    have hop0 : (w &&& 255#64).toNat = 0 := by
      dsimp only [Arg.val] at hcOp0; change (w &&& 255).toNat = 0; rw [hcOp0]; rfl
    clear hcOp0 hopLt2
    refine wp_jnz_uge (fun _ => hret0) fun hargLt' => ?_
    refine wp_mul_add (wp_load_array64 (i := 2) (addr_mul8_imm work 2) hh2 (sep4_1 hsep) ?_)
    refine wp_mul_add (wp_load_array64 (i := 0) (addr_mul8_imm work 0) hh0 (sep4_1 hsep) ?_)
    refine wp_mul_add (wp_load_array64 (i := 1) (addr_mul8_imm work 1) hh1 (sep4_1 hsep) ?_)
    refine wp_jnz_uge (fun _ => hret0) fun hspLt' => ?_
    refine wp_step_add_i64 (wp_jnz_ugt (fun _ => hret0) fun hcM => ?_)
    refine wp_jnz_uge (fun _ => hret0) fun httLt' => ?_
    dsimp only [Arg.val] at hargLt' hspLt' hcM httLt'
    have hargLt : (w >>> 8#64).toNat < 2 ^ 32 := by rw [BitVec.ushiftRight_eq']; exact hargLt'
    have hspLt : (hdr.getD 2 0#64).toNat < 64 := hsEq ▸ hspLt'
    have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := htEq ▸ httLt'
    have h2uLt64 := bv64_2u_lt64 hu58
    have hmLe : (hdr[0]'hh0).toNat ≤ 2 * unit.toNat := hmEq.symm ▸ hwf.2.1
    have hm2Lt64 : (hdr[0]'hh0).toNat + 2 < 2 ^ 64 := by
      have h1 : 2 * unit.toNat + 2 < 2 ^ 58 := by
        have h2u : 2 * unit.toNat ≤ 8 * unit.toNat := Nat.mul_le_mul_right _ (by decide)
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h2u 2)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 2048) _)
            (Nat.add_comm 2048 _ ▸ hu58))
      exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_le_add_right hmLe 2) h1) (by decide)
    have hmtopFit' : (hdr[0]'hh0).toNat + 2 ≤ 2 * unit.toNat := by
      have h2u : (2 * unit).toNat = 2 * unit.toNat := by
        rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h2uLt64]
      have hm2 : (hdr[0]'hh0 + 2).toNat = (hdr[0]'hh0).toNat + 2 := by
        rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt hm2Lt64]
      rwa [h2u, hm2] at hcM
    have hmtopFit : (hdr.getD 0 0#64).toNat + 2 ≤ 2 * unit.toNat := hmEq ▸ hmtopFit'
    have hm1eq : (hdr[0]'hh0 + 1).toNat = (hdr[0]'hh0).toNat + 1 :=
      bv64_add1_toNat _ (Nat.lt_trans (Nat.lt_succ_self _) hm2Lt64)
    have hmLtP : (hdr[0]'hh0).toNat < pool.length :=
      hpL ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) hmtopFit'
    refine wp_mul_add (wp_store_array64 (addr_mul8_var (bv64PtrPool work) (hdr[0]'hh0))
      hmLtP (sep4_2 hsep) fun m1 hm1 => ?_)
    refine wp_add_mul_add (wp_step_shl_i64 (wp_step_or_i64
      (wp_store_array64 (Common.addr_mul8 (bv64PtrPool work) _ _ hm1eq)
        (set_lt (hpL ▸ hmtopFit')) hm1 fun m2 hm2 => ?_)))
    refine wp_mul_add (wp_store_array64 (addr_mul8_var (bv64PtrTmon work unit) _)
      (htmL ▸ httLt') (sep4_3 (sep4_2_back hm2)) fun m3 hm3 => ?_)
    refine wp_mul_add (wp_store_array64 (addr_mul8_var (bv64PtrTcoef work unit) _)
      (htcL ▸ httLt') (sep4_4 (sep4_3_back hm3)) fun m4 hm4 => ?_)
    refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 0) hh0
      (sep4_1 (sep4_4_back hm4)) fun m5 hm5 => ?_))
    refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 1)
      (set_lt hh1) hm5 fun m6 hm6 => ?_))
    refine wp_bv64_hdr_push4_ret (len_set (len_set hhL)) hspLt' hm6 fun mF hmF => ?_
    dsimp only [Arg.val] at hmF; rw [hsEq] at hmF
    obtain ⟨hwf', hideal', hext', hpost4⟩ := bv64_eval_op0_finish hhL hpL htmL htcL
      hwf hideal hu58 hop0 hargLt hspLt hmtopFit httLt hmEq htEq rfl rfl rfl rfl
    have hwmF := hre _ _ _ _ mF
      (len_set (len_set (len_set (len_set (len_set (len_set hhL))))))
      (len_set (len_set hpL)) (len_set htmL) (len_set htcL) (sep4_1_back hmF)
    exact hQ 1#64 _ _ _ _ tmpMon tmpCoef ix ix2 mF hwmF
      fun _ => ⟨hwf', hideal', hext', fun _ => hpost4⟩
  · -- op != 0 -> op == 1 (`PUSH_INT64`)
    have hop1 : (w &&& 255#64).toNat = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ hopLt2) (Nat.pos_of_ne_zero fun hz => by
        dsimp only [Arg.val] at hcOpNe0; exact hcOpNe0 (BitVec.eq_of_toNat_eq hz))
    clear hcOpNe0 hopLt2
    refine wp_jnz_eq (fun _ => ?_) fun hcOpNe1 => by
      dsimp only [Arg.val] at hcOpNe1; exact absurd (BitVec.eq_of_toNat_eq hop1) hcOpNe1
    refine wp_mul_add (wp_load_array64 (i := 2) (addr_mul8_imm work 2) hh2 (sep4_1 hsep) ?_)
    refine wp_mul_add (wp_load_array64 (i := 1) (addr_mul8_imm work 1) hh1 (sep4_1 hsep) ?_)
    refine wp_jnz_uge (fun _ => hret0) fun hspLt' => wp_jnz_uge (fun _ => hret0) fun httLt' => ?_
    dsimp only [Arg.val] at hspLt' httLt'
    have hspLt : (hdr.getD 2 0#64).toNat < 64 := hsEq ▸ hspLt'
    have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := htEq ▸ httLt'
    refine wp_step_sext32_64 (wp_step_ashr_i64 (wp_jnz_eq (fun hcC0 => ?_) fun _ => ?_))
    · refine wp_bv64_hdr_push4_ret hhL hspLt' (sep4_1 hsep) fun mF hmF => ?_
      dsimp only [Arg.val] at hcC0 hmF; rw [hsEq, htEq] at hmF
      obtain ⟨hwf', hideal', hext', hpost4⟩ := bv64_eval_op1z_finish hhL hpL htmL htcL
        hwf hideal hop1 hcC0 hspLt rfl rfl
      have hwmF := hre _ pool tmon tcoef mF
        (len_set (len_set (len_set (len_set hhL)))) hpL htmL htcL (sep4_1_back hmF)
      exact hQ 1#64 _ pool tmon tcoef tmpMon tmpCoef ix ix2 mF hwmF
        fun _ => ⟨hwf', hideal', hext', fun _ => hpost4⟩
    · refine wp_mul_add (wp_store_array64 (addr_mul8_var (bv64PtrTmon work unit) _)
        (htmL ▸ httLt') (sep4_3 hsep) fun m1 hm1 => ?_)
      refine wp_mul_add (wp_store_array64 (addr_mul8_var (bv64PtrTcoef work unit) _)
        (htcL ▸ httLt') (sep4_4 (sep4_3_back hm1)) fun m2 hm2 => ?_)
      refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 1) hh1
        (sep4_1 (sep4_4_back hm2)) fun m3 hm3 => ?_))
      refine wp_bv64_hdr_push4_ret (len_set hhL) hspLt' hm3 fun mF hmF => ?_
      dsimp only [Arg.val] at hmF; rw [hsEq, htEq] at hmF
      obtain ⟨hwf', hideal', hext', hpost4⟩ := bv64_eval_op1nz_finish hhL hpL htmL htcL
        hwf hideal hu58 hop1 hspLt httLt rfl rfl rfl rfl
      have hwmF := hre _ pool _ _ mF (len_set (len_set (len_set (len_set (len_set hhL)))))
        hpL (len_set htmL) (len_set htcL) (sep4_1_back hmF)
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
      (bv64_has_mulSlices hMul) (bv64_has_opPow hPow) work unit w allow_cert mem Q X
      (Nat.not_lt.mp h2) ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩, R, hm, hwf,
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
