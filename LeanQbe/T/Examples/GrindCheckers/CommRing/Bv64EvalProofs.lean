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

Proves (`<= std3`):
* `crp_bv64_eval_step_wp`
* `crp_bv64_eval_rpn_wp`
* `crp_bv64_load_hyps_wp`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 0. Linear-Size Combinators & Pure Arithmetic Helpers -/

private theorem ex9_elim {α : Type} {C : Prop}
    {P : α → α → α → α → α → α → α → α → (Mem 64 → Prop) → Prop}
    (h : ∃ a b c d e f g i R, P a b c d e f g i R)
    (k : ∀ a b c d e f g i R, P a b c d e f g i R → C) : C :=
  let ⟨a, b, c, d, e, f, g, i, R, hp⟩ := h; k a b c d e f g i R hp

private theorem ex10_elim {α : Type} {C : Prop}
    {P : α → α → α → α → α → α → α → α → α → (Mem 64 → Prop) → Prop}
    (h : ∃ a b c d e f g i j R, P a b c d e f g i j R)
    (k : ∀ a b c d e f g i j R, P a b c d e f g i j R → C) : C :=
  let ⟨a, b, c, d, e, f, g, i, j, R, hp⟩ := h; k a b c d e f g i j R hp

private theorem and4_elim {A1 A2 A3 A4 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4)
    (k : A1 → A2 → A3 → A4 → G) : G := k h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem and6_elim {A1 A2 A3 A4 A5 A6 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

private theorem and7_elim {A1 A2 A3 A4 A5 A6 A7 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2

private theorem and11_elim {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2

private theorem sep_group5 {X E F G H R : Mem 64 → Prop} :
    (X ⋆ E ⋆ F ⋆ G ⋆ H ⋆ R) = (X ⋆ (E ⋆ F ⋆ G ⋆ H ⋆ R)) := by
  rw [sep_assoc X E F, sep_assoc X _ G, sep_assoc X _ H, sep_assoc X _ R]

private theorem bv64_2u_lt64 {u : Nat} (hu : 2048 + 8 * u < 2 ^ 58) : 2 * u < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right u (by decide))
    (Nat.le_add_left _ _)) hu) (by decide)
private theorem bv64_u_lt64 {u : Nat} (hu : 2048 + 8 * u < 2 ^ 58) : u < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left u (by decide : 0 < 2)) (bv64_2u_lt64 hu)
private theorem bv64_hdr_slot_lt {h : List (BitVec 64)} (hh : h.length = 2048)
    {c s : Nat} (hc : c ≤ 192) (hs : s < 64) : c + s < h.length :=
  hh ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hc hs) (by decide)

private theorem bv64_polySlice_set1 (tm tc : List (BitVec 64)) (t : Nat) (vm vc : BitVec 64)
    (htm : t < tm.length) (htc : t < tc.length) :
    polySlice (tm.set t vm) (tc.set t vc) t 1 = [(vm, vc)] := by
  have htm1 : t + 1 ≤ (tm.set t vm).length := List.length_set.symm ▸ htm
  have htc1 : t + 1 ≤ (tc.set t vc).length := List.length_set.symm ▸ htc
  rw [show (1 : Nat) = 0 + 1 from rfl, polySlice_succ _ _ _ _ htm1 htc1,
    polySlice_zero, List.nil_append,
    bv64_getElem_getD0 (i := t + 0) _ htm1 (Nat.add_zero _), bv64_getD_set_self _ _ _ htm,
    bv64_getElem_getD0 (i := t + 0) _ htc1 (Nat.add_zero _), bv64_getD_set_self _ _ _ htc]

/-! ## 1. `bv64StkList` & Pure Postcondition Helpers -/

private def Bv64StepPost (unit : Nat) (w allow_cert : BitVec 64)
    (hdr pool tmon tcoef hdr' pool' tmon' tcoef' : List (BitVec 64)) : Prop :=
  Bv64StateWf unit hdr' pool' tmon' tcoef' ∧ Bv64IdealSound hdr' pool' tmon' tcoef' ∧
  Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef' ∧
  (allow_cert = 0#64 → hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    ∀ ctx : Context (BitVec 64),
      bv64StkList ctx hdr' pool' tmon' tcoef' (hdr'.getD 2 0#64).toNat =
        rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat))

private theorem bv64WorkMem_with_hptc4 {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {P : Prop}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m)
    (k : hdr.length = 2048 → pool.length = 2 * unit.toNat →
      tmon.length = unit.toNat → tcoef.length = unit.toNat → 2048 + 8 * unit.toNat < 2 ^ 58 →
      ∀ Rrest : Mem 64 → Prop,
        (array64 work hdr ⋆ array64 (bv64PtrPool work) pool ⋆
         array64 (bv64PtrTmon work unit) tmon ⋆ array64 (bv64PtrTcoef work unit) tcoef ⋆ Rrest) m →
        (∀ hdr' pool' tm' tc' m',
          hdr'.length = 2048 → pool'.length = 2 * unit.toNat →
          tm'.length = unit.toNat → tc'.length = unit.toNat →
          (array64 work hdr' ⋆ array64 (bv64PtrPool work) pool' ⋆
           array64 (bv64PtrTmon work unit) tm' ⋆ array64 (bv64PtrTcoef work unit) tc' ⋆ Rrest) m' →
          (Bv64WorkMem work unit.toNat hdr' pool' tm' tc' tmpMon tmpCoef ix ix2 ⋆ R) m') → P) : P :=
  and11_elim (bv64WorkMem_to_sep hm) fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hsep =>
    k h1 h2 h3 h4 h10 _ (sep_group5 ▸ hsep) fun _ _ _ _ _ hh' hp' htm' htc' hm' =>
      bv64WorkMem_of_sep hh' hp' htm' htc' h5 h6 h7 h8 h9 h10 (sep_group5.symm ▸ hm')

private theorem bv64StkList_ext {unit : Nat}
    {hdr pool tmon tcoef hdr' pool' tmon' tcoef' : List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hpL : pool.length = 2 * unit) (hpL' : pool'.length = 2 * unit)
    (htmL : tmon.length = unit) (htmL' : tmon'.length = unit)
    (htcL : tcoef.length = unit) (htcL' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef') (ctx : Context (BitVec 64)) :
    ∀ k ≤ (hdr.getD 2 0#64).toNat,
      (∀ s < k, hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64) →
      bv64StkList ctx hdr' pool' tmon' tcoef' k = bv64StkList ctx hdr pool tmon tcoef k
  | 0, _, _ => rfl
  | k + 1, hk, hstk => by
    dsimp only [bv64StkList]
    have htop := hstk k (Nat.lt_succ_self k)
    rw [bv64Extends_stkDen hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' hk htop.1 htop.2 ctx,
      bv64StkList_ext hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' ctx k (Nat.le_of_succ_le hk)
        fun s hs => hstk s (Nat.lt_succ_of_lt hs)]

private theorem rpnStepK_op0 (ctx : Context (BitVec 64)) (w : BitVec 64) (stk : List (BitVec 64))
    (h : (w &&& 255#64).toNat = 0) :
    rpnStepK ctx w.toNat stk = ctx.get (w >>> 8#64).toNat :: stk := by
  have hland : (w &&& 255#64).toNat = Nat.land w.toNat 255 := by rw [BitVec.toNat_and]; rfl
  have hushr : (w >>> 8#64).toNat = Nat.shiftRight w.toNat 8 := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]; rfl
  unfold rpnStepK; rw [← hland, h, ← hushr]; rfl

private theorem rpnStepK_op1 (ctx : Context (BitVec 64)) (w : BitVec 64) (stk : List (BitVec 64))
    (h : (w &&& 255#64).toNat = 1) : rpnStepK ctx w.toNat stk = w.sshiftRight 8 :: stk := by
  have hland : (w &&& 255#64).toNat = Nat.land w.toNat 255 := by rw [BitVec.toNat_and]; rfl
  unfold rpnStepK; rw [← hland, h, ← bv64_denoteInt56K_eq_sshiftRight w]; rfl

private theorem bv64_eval_push_post {unit : Nat}
    {hdr pool tmon tcoef pool' tmon' tcoef' hdr' : List (BitVec 64)}
    {mtop' ttop' base' len' w allow_cert : BitVec 64}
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
    (hhdr' : hdr' = (((((hdr.set 0 mtop').set 1 ttop').set (64 + (hdr.getD 2 0#64).toNat) base').set
      (128 + (hdr.getD 2 0#64).toNat) len').set (192 + (hdr.getD 2 0#64).toNat) 0#64).set
      2 (hdr.getD 2 0#64 + 1#64))
    (hrpn : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool' (polySlice tmon' tcoef' base'.toNat len'.toNat) ::
        bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat =
      rpnStepK ctx w.toNat (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat)) :
    Bv64StepPost unit w allow_cert hdr pool tmon tcoef hdr' pool' tmon' tcoef' := by
  let sp := (hdr.getD 2 0#64).toNat
  have hsp1 : (hdr.getD 2 0#64 + 1#64).toNat = sp + 1 :=
    bv64_add1_toNat _ (Nat.lt_trans (Nat.succ_lt_succ hspLt) (by decide))
  have hs := hdr_set6_push_slots (sp := sp) (v0 := mtop') (v1 := ttop') (v2 := base')
    (v3 := len') (v4 := 0#64) (v5 := hdr.getD 2 0#64 + 1#64) hhL hspLt
  rw [← hhdr'] at hs
  refine and11_elim hs fun hg0 hg1 hg2 hg3 hg4 hgB hgL hgI hgStk hgHyp hgStp => ?_
  refine and11_elim hwf fun hm1 hm0U hp0 _ _ hnh hns _ hstk hhyp hstp => ?_
  have hp0' : pool'.getD 0 0#64 = 0#64 := by
    rw [list_getD_prefix 0#64 hpPref hm1 (hpL ▸ hm0U) (hpL' ▸ hm0U)]; exact hp0
  have hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef' :=
    ⟨hg0 ▸ Nat.lt_of_lt_of_le hm1 hmLe, hg0 ▸ hmU, hp0', hg1 ▸ htU,
      by rw [hg2, hsp1]; exact hspLt, hg3 ▸ hnh, hg4 ▸ hns,
      fun k hk => by rw [hg0]; rw [hg1] at hk; exact hmV' k hk,
      fun s hs => by
        rw [hg2, hsp1] at hs; rw [hg1]
        by_cases hlt : s < sp
        · have q := hgStk s hlt; rw [q.1, q.2.1, q.2.2]
          exact ⟨Nat.le_trans (hstk s hlt).1 htLe, (hstk s hlt).2⟩
        · rw [eq_of_lt_succ_not_lt hs hlt, hgB, hgL, hgI]; exact ⟨hbnd', Or.inl rfl⟩,
      fun h hh => by
        rw [hg3] at hh; have q := hgHyp h; rw [q.1, q.2, hg1]
        exact Nat.le_trans (hhyp h hh) htLe,
      fun t ht => by
        rw [hg4] at ht; have q := hgStp t; rw [q.1, q.2, hg1]
        exact Nat.le_trans (hstp t ht) htLe⟩
  have hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef' :=
    ⟨hg0 ▸ hmLe, hg1 ▸ htLe, hpPref, htmPref, htcPref,
      hg3, hg4 ▸ Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have hideal' : Bv64IdealSound hdr' pool' tmon' tcoef' := fun ctx hhyps => by
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 :=
      fun h hh => by
        rw [← bv64Extends_hypDen hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' hh ctx]
        exact hhyps h (hg3.symm ▸ hh)
    have hb := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2, hsp1] at hs
      by_cases hlt : s < sp
      · have q := hgStk s hlt; rw [q.2.2] at hid
        rw [bv64Extends_stkDen hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' hlt q.1 q.2.1 ctx]
        exact hb.1 s hlt hid
      · rw [eq_of_lt_succ_not_lt hs hlt, hgI] at hid; exact absurd hid (by decide)
    · rw [hg4] at ht
      rw [bv64Extends_stepDen hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' ht ctx]
      exact hb.2 t ht
  refine ⟨hwf', hideal', hext, fun _ => ⟨hg4, fun ctx => ?_⟩⟩
  rw [hg2, hsp1]; dsimp only [bv64StkList]
  rw [show bv64StkDen ctx hdr' pool' tmon' tcoef' sp =
      polyDenA ctx pool' (polySlice tmon' tcoef' base'.toNat len'.toNat) by
        unfold bv64StkDen; rw [hgB, hgL],
    bv64StkList_ext hwf hpL hpL' htmL htmL' htcL htcL' hext hwf' ctx sp (Nat.le_refl _)
      fun s hs => ⟨(hgStk s hs).1, (hgStk s hs).2.1⟩]
  exact hrpn ctx

/-! ## 2. `crp_bv64_eval_step_wp` -/

private theorem bv64_eval_op0_finish {unit : Nat}
    {hdr pool tmon tcoef pkP2 pkM pkC pkH6 : List (BitVec 64)} {w allow_cert : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (hop0 : (w &&& 255#64).toNat = 0) (hargLt : (w >>> 8#64).toNat < 2 ^ 32)
    (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (hmFit : (hdr.getD 0 0#64).toNat + 2 ≤ 2 * unit)
    (httLt : (hdr.getD 1 0#64).toNat < unit)
    (hpkP2 : pkP2 = (pool.set (hdr.getD 0 0#64).toNat 1#64).set ((hdr.getD 0 0#64).toNat + 1)
      (packMonWord (w >>> 8#64) 1#64))
    (hpkM : pkM = tmon.set (hdr.getD 1 0#64).toNat (hdr.getD 0 0#64))
    (hpkC : pkC = tcoef.set (hdr.getD 1 0#64).toNat 1#64)
    (hpkH6 : pkH6 = (((((hdr.set 0 (hdr.getD 0 0#64 + 2#64)).set 1 (hdr.getD 1 0#64 + 1#64)).set
      (64 + (hdr.getD 2 0#64).toNat) (hdr.getD 1 0#64)).set (128 + (hdr.getD 2 0#64).toNat)
      1#64).set (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64)) :
    Bv64StepPost unit w allow_cert hdr pool tmon tcoef pkH6 pkP2 pkM pkC := by
  have hpkP2L : pkP2.length = 2 * unit := hpkP2 ▸ len_set (len_set hpL)
  have hm2 : (hdr.getD 0 0#64 + 2#64).toNat = (hdr.getD 0 0#64).toNat + 2 :=
    bv64_add_toNat _ 2#64 (Nat.lt_of_le_of_lt hmFit (bv64_2u_lt64 hu58))
  have ht1 : (hdr.getD 1 0#64 + 1#64).toNat = (hdr.getD 1 0#64).toNat + 1 :=
    bv64_add1_toNat _ (Nat.lt_of_le_of_lt httLt (bv64_u_lt64 hu58))
  have hmLtPool : (hdr.getD 0 0#64).toNat < pool.length :=
    hpL ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) hmFit
  have hm1LtPool : (hdr.getD 0 0#64).toNat + 1 < (pool.set (hdr.getD 0 0#64).toNat 1#64).length :=
    len_set hpL ▸ hmFit
  have hpPref : pkP2.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat := by
    rw [hpkP2, bv64_take_set_ge _ _ _ _ (Nat.le_succ _), bv64_take_set_ge _ _ _ _ (Nat.le_refl _)]
  have hpG0 : pkP2.getD (hdr.getD 0 0#64).toNat 0#64 = 1#64 := by
    rw [hpkP2, bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self _)),
      bv64_getD_set_self _ _ _ hmLtPool]
  have hmV' : ∀ k < (hdr.getD 1 0#64 + 1#64).toNat, MonValid pkP2 (hdr.getD 0 0#64 + 2#64).toNat
      (pkM.getD k 0#64).toNat := by
    intro k hk; rw [ht1] at hk; rw [hpkM]
    by_cases hlt : k < (hdr.getD 1 0#64).toNat
    · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt hlt)]
      exact (monValid_prefix hpPref (hm2.symm ▸ Nat.le_add_right _ 2)
        (hpkP2L.symm ▸ hm2.symm ▸ hmFit) (hwf.2.2.2.2.2.2.2.1 k hlt)).1
    · rw [eq_of_lt_succ_not_lt hk hlt, bv64_getD_set_self _ _ _ (htmL ▸ httLt)]
      refine ⟨hm2.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _),
        hpkP2L.symm ▸ hm2.symm ▸ hmFit, ?_⟩
      rw [hpG0, hm2]; exact Nat.le_refl _
  refine bv64_eval_push_post hhL hpL hpkP2L htmL (hpkM ▸ len_set htmL) htcL (hpkC ▸ len_set htcL)
    hwf hideal hspLt (hm2.symm ▸ Nat.le_add_right _ 2) (hm2.symm ▸ hmFit) hpPref
    (ht1.symm ▸ Nat.le_succ _) (ht1.symm ▸ httLt)
    (hpkM ▸ bv64_take_set_ge _ _ _ _ (Nat.le_refl _))
    (hpkC ▸ bv64_take_set_ge _ _ _ _ (Nat.le_refl _))
    hmV' (by rw [ht1]; exact Nat.le_refl _) hpkH6 fun ctx => ?_
  rw [rpnStepK_op0 ctx w _ hop0]; congr 1
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hpkM, hpkC,
    bv64_polySlice_set1 tmon tcoef (hdr.getD 1 0#64).toNat (hdr.getD 0 0#64) 1#64
      (htmL ▸ httLt) (htcL ▸ httLt)]
  simp only [polyDenA, BitVec.add_zero, BitVec.one_mul]
  have hpG1 : pkP2.getD ((hdr.getD 0 0#64).toNat + 1) 0#64 =
      packMonWord (BitVec.ofNat 64 (w >>> 8#64).toNat) 1#64 := by
    rw [hpkP2, bv64_getD_set_self _ _ _ hm1LtPool, BitVec.ofNat_toNat]; rfl
  exact monWordsDen_single_var ctx pkP2 (hdr.getD 0 0#64).toNat (w >>> 8#64).toNat hargLt hpG0
    (hpkP2L.symm ▸ hmFit) hpG1

private theorem bv64_eval_op1z_finish {unit : Nat}
    {hdr pool tmon tcoef pkH4 : List (BitVec 64)} {w allow_cert : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hop1 : (w &&& 255#64).toNat = 1) (hcw : w.sshiftRight 8 = 0#64)
    (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (hpkH4 : pkH4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat) (hdr.getD 1 0#64)).set
      (128 + (hdr.getD 2 0#64).toNat) 0#64).set (192 + (hdr.getD 2 0#64).toNat) 0#64).set
      2 (hdr.getD 2 0#64 + 1#64)) :
    Bv64StepPost unit w allow_cert hdr pool tmon tcoef pkH4 pool tmon tcoef := by
  have hfull : pkH4 = (((((hdr.set 0 (hdr.getD 0 0#64)).set 1 (hdr.getD 1 0#64)).set
      (64 + (hdr.getD 2 0#64).toNat) (hdr.getD 1 0#64)).set (128 + (hdr.getD 2 0#64).toNat)
      0#64).set (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
    rw [hdr_set_noop hdr 0 (hhL ▸ by decide), hdr_set_noop hdr 1 (hhL ▸ by decide), hpkH4]
  refine bv64_eval_push_post hhL hpL hpL htmL htmL htcL htcL hwf hideal hspLt (Nat.le_refl _)
    hwf.2.1 rfl (Nat.le_refl _) hwf.2.2.2.1 rfl rfl hwf.2.2.2.2.2.2.2.1 (Nat.le_refl _) hfull
    fun ctx => ?_
  rw [rpnStepK_op1 ctx w _ hop1, hcw, show (0#64 : BitVec 64).toNat = 0 from rfl, polySlice_zero]
  rfl

private theorem bv64_eval_op1nz_finish {unit : Nat}
    {hdr pool tmon tcoef pkM pkC pkH5 : List (BitVec 64)} {w allow_cert : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hu58 : 2048 + 8 * unit < 2 ^ 58) (hop1 : (w &&& 255#64).toNat = 1)
    (hspLt : (hdr.getD 2 0#64).toNat < 64) (httLt : (hdr.getD 1 0#64).toNat < unit)
    (hpkM : pkM = tmon.set (hdr.getD 1 0#64).toNat 0#64)
    (hpkC : pkC = tcoef.set (hdr.getD 1 0#64).toNat (w.sshiftRight 8))
    (hpkH5 : pkH5 = ((((hdr.set 1 (hdr.getD 1 0#64 + 1#64)).set (64 + (hdr.getD 2 0#64).toNat)
      (hdr.getD 1 0#64)).set (128 + (hdr.getD 2 0#64).toNat) 1#64).set
      (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64)) :
    Bv64StepPost unit w allow_cert hdr pool tmon tcoef pkH5 pool pkM pkC := by
  have hfull : pkH5 = (((((hdr.set 0 (hdr.getD 0 0#64)).set 1 (hdr.getD 1 0#64 + 1#64)).set
      (64 + (hdr.getD 2 0#64).toNat) (hdr.getD 1 0#64)).set (128 + (hdr.getD 2 0#64).toNat)
      1#64).set (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
    rw [hdr_set_noop hdr 0 (hhL ▸ by decide), hpkH5]
  have ht1 : (hdr.getD 1 0#64 + 1#64).toNat = (hdr.getD 1 0#64).toNat + 1 :=
    bv64_add1_toNat _ (Nat.lt_of_le_of_lt httLt (bv64_u_lt64 hu58))
  have hmV' : ∀ k < (hdr.getD 1 0#64 + 1#64).toNat, MonValid pool (hdr.getD 0 0#64).toNat
      (pkM.getD k 0#64).toNat := by
    intro k hk; rw [ht1] at hk; rw [hpkM]
    by_cases hlt : k < (hdr.getD 1 0#64).toNat
    · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt hlt)]; exact hwf.2.2.2.2.2.2.2.1 k hlt
    · rw [eq_of_lt_succ_not_lt hk hlt, bv64_getD_set_self _ _ _ (htmL ▸ httLt)]
      have hp0' : (pool.getD 0 0#64).toNat = 0 := by rw [hwf.2.2.1]; rfl
      refine ⟨hwf.1, hpL.symm ▸ hwf.2.1, ?_⟩
      change 0 + 1 + (pool.getD 0 0#64).toNat ≤ _; rw [hp0']; exact hwf.1
  refine bv64_eval_push_post hhL hpL hpL htmL (hpkM ▸ len_set htmL) htcL (hpkC ▸ len_set htcL)
    hwf hideal hspLt (Nat.le_refl _) hwf.2.1 rfl (ht1.symm ▸ Nat.le_succ _) (ht1.symm ▸ httLt)
    (hpkM ▸ bv64_take_set_ge _ _ _ _ (Nat.le_refl _))
    (hpkC ▸ bv64_take_set_ge _ _ _ _ (Nat.le_refl _))
    hmV' (by rw [ht1]; exact Nat.le_refl _) hfull fun ctx => ?_
  rw [rpnStepK_op1 ctx w _ hop1]; congr 1
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hpkM, hpkC,
    bv64_polySlice_set1 tmon tcoef (hdr.getD 1 0#64).toNat 0#64 (w.sshiftRight 8)
      (htmL ▸ httLt) (htcL ▸ httLt)]
  exact polyDenA_const ctx pool (w.sshiftRight 8) hwf.2.2.1

/-! ### Fused Opaque PHOAS WP Steppers for `eval_step` (`op < 2`) -/

private theorem wp_load_hdr_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < hdr.length) (hm : (array64 work hdr ⋆ R) m)
    {k : Val i64 → Expr Val Cont rs} (hk : wp Γ Q X (k (hdr.getD i 0#64)) m) :
    wp Γ Q X (.let_ (op2 (.mul i64) (.imm (BitVec.ofNat 64 i)) (.imm 8#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var work) (.var p1.1)) fun p2 =>
      .load i64 (.var p2.1) k) m :=
  wp_mul_add (wp_load_array64 (addr_mul8_imm work i) hi hm
    ((bv64_getElem_getD0 hdr hi rfl).symm ▸ hk))

private theorem wp_bv64_hdr_push4_ret {Γ : Env} {Q : Post [i64]} {X : XPost}
    {work sp : BitVec 64} {vB vL vI : Arg Val i64}
    {hdr : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hhL : hdr.length = 2048) (hspLt : sp.toNat < 64) (hm : (array64 work hdr ⋆ R) m)
    (hQ : ∀ mF, (array64 work ((((hdr.set (64 + sp.toNat) vB.val).set (128 + sp.toNat) vL.val).set
        (192 + sp.toNat) vI.val).set 2 (sp + 1#64)) ⋆ R) mF → Q (1#64, ()) mF) :
    wp Γ Q X
      (.let_ (op2 (.add i64) (.imm 64#64) (.var sp)) fun p1 =>
       .let_ (op2 (.mul i64) (.var p1.1) (.imm 8#64)) fun p2 =>
       .let_ (op2 (.add i64) (.var work) (.var p2.1)) fun p3 => .store vB (.var p3.1)
      (.let_ (op2 (.add i64) (.imm 128#64) (.var sp)) fun p4 =>
       .let_ (op2 (.mul i64) (.var p4.1) (.imm 8#64)) fun p5 =>
       .let_ (op2 (.add i64) (.var work) (.var p5.1)) fun p6 => .store vL (.var p6.1)
      (.let_ (op2 (.add i64) (.imm 192#64) (.var sp)) fun p7 =>
       .let_ (op2 (.mul i64) (.var p7.1) (.imm 8#64)) fun p8 =>
       .let_ (op2 (.add i64) (.var work) (.var p8.1)) fun p9 => .store vI (.var p9.1)
      (.let_ (op2 (.mul i64) (.imm 2#64) (.imm 8#64)) fun pa =>
       .let_ (op2 (.add i64) (.var work) (.var pa.1)) fun pb =>
       .let_ (op2 (.add i64) (.var sp) (.imm 1#64)) fun pc =>
       .store (.var pc.1) (.var pb.1) (.ret (.imm 1#64, ())))))) m := by
  dsimp only [op2]
  have h1024 := Nat.lt_trans hspLt (by decide : 64 < 1024)
  refine wp_add_mul_add (wp_store_array64 (kit_addr_add_c_mul8 work 64 sp (by decide) h1024)
    (bv64_hdr_slot_lt hhL (by decide) hspLt) hm fun m1 hm1 => ?_)
  refine wp_add_mul_add (wp_store_array64 (kit_addr_add_c_mul8 work 128 sp (by decide) h1024)
    (set_lt (bv64_hdr_slot_lt hhL (by decide) hspLt)) hm1 fun m2 hm2 => ?_)
  refine wp_add_mul_add (wp_store_array64 (kit_addr_add_c_mul8 work 192 sp (by decide) h1024)
    (set_lt (set_lt (bv64_hdr_slot_lt hhL (by decide) hspLt))) hm2 fun m3 hm3 => ?_)
  exact wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 2)
    (set_lt (set_lt (set_lt (hhL ▸ by decide)))) hm3 hQ))

private theorem wp_bv64_eval_step_dispatch {Γ : Env} {Q : Post [i64]} {X : XPost}
    {work unit w : BitVec 64} {m : Mem 64}
    {k0 : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
      Expr Val Cont [i64]}
    {k1 krest : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hopLt2 : (w &&& 255#64).toNat < 2)
    (h0 : (w &&& 255#64).toNat = 0 →
      wp Γ Q X (k0 (bv64PtrPool work, ()) (bv64PtrTmon work unit, ())
        (bv64PtrTcoef work unit, ()) (2 * unit, ()) (w >>> 8, ())) m)
    (h1 : (w &&& 255#64).toNat = 1 →
      wp Γ Q X (k1 (bv64PtrTmon work unit, ()) (bv64PtrTcoef work unit, ())) m) :
    wp Γ Q X
      (.let_ (op2 (.mul i64) (.imm 2048#64) (.imm 8#64)) fun p1 =>
       .let_ (op2 (.add i64) (.var work) (.var p1.1)) fun poolP =>
       .let_ (op2 (.mul i64) (.imm 2#64) (.var unit)) fun p2 =>
       .let_ (op2 (.mul i64) (.var p2.1) (.imm 8#64)) fun p3 =>
       .let_ (op2 (.add i64) (.var poolP.1) (.var p3.1)) fun tmonP =>
       .let_ (op2 (.mul i64) (.var unit) (.imm 8#64)) fun p4 =>
       .let_ (op2 (.add i64) (.var tmonP.1) (.var p4.1)) fun tcoefP =>
       .let_ (op2 (.mul i64) (.imm 2#64) (.var unit)) fun mcap =>
       .let_ (op2 (.and i64) (.var w) (.imm 255#64)) fun op =>
       .let_ (op2 (.lshr i64) (.var w) (.imm 8#64)) fun arg =>
       .let_ (op2 (.cmp .eq i64 .bool rfl) (.var op.1) (.imm 0#64)) fun c0 =>
       .jnz (.var c0.1) (k0 poolP tmonP tcoefP mcap arg)
         (.let_ (op2 (.cmp .eq i64 .bool rfl) (.var op.1) (.imm 1#64)) fun c1 =>
          .jnz (.var c1.1) (k1 tmonP tcoefP) (krest op arg))) m := by
  dsimp only [op2]
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add
    (wp_step_mul_i64 (wp_step_and_i64 (kit_wp_step_lshr8_i64
      (wp_jnz_eq (fun hc0 => h0 (congrArg BitVec.toNat hc0)) fun hcNe0 => ?_)))))))
  have hop1 : (w &&& 255#64).toNat = 1 :=
    Nat.le_antisymm (Nat.le_of_lt_succ hopLt2) (Nat.pos_of_ne_zero fun hz =>
      hcNe0 (BitVec.eq_of_toNat_eq hz))
  exact wp_jnz_eq (fun _ => h1 hop1) fun hcNe1 => absurd (BitVec.eq_of_toNat_eq hop1) hcNe1

private theorem crp_bv64_eval_step_op01_wp (Γ : Env) :
    ∀ (work unit w allow_cert : BitVec 64) m Q X, (w &&& 255#64).toNat < 2 →
      bv64EvalStepSpec (work, unit, w, allow_cert, ()) m Q X →
      Func.wp Γ crp_bv64_eval_step_body (work, unit, w, allow_cert, ()) m Q X := fun
    work unit w allow_cert mem Q X hopLt2 hspec =>
  ex9_elim hspec fun hdr pool tmon tcoef tmpMon tmpCoef ix ix2 R hp =>
  and4_elim hp fun hm hwf hideal hQ => by
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
  refine bv64WorkMem_with_hptc4 hm fun hhL hpL htmL htcL hu58 Rrest hsep hre => ?_
  clear hm
  dsimp only [Func.wp, crp_bv64_eval_step_body]
  refine wp_bv64_eval_step_dispatch hopLt2 (fun hop0 => ?_) (fun hop1 => ?_)
  · dsimp only [op2]
    refine wp_jnz_uge (fun _ => hfail) fun hargLt' => ?_
    refine wp_load_hdr_imm 2 (hhL ▸ by decide) (sep4_1 hsep) ?_
    refine wp_load_hdr_imm 0 (hhL ▸ by decide) (sep4_1 hsep) ?_
    refine wp_load_hdr_imm 1 (hhL ▸ by decide) (sep4_1 hsep) ?_
    refine wp_jnz_uge (fun _ => hfail) fun hspLt =>
      wp_step_add_i64 (wp_jnz_ugt (fun _ => hfail) fun hcM =>
        wp_jnz_uge (fun _ => hfail) fun httLt => ?_)
    dsimp only [Arg.val] at hargLt' hspLt hcM httLt
    have hargLt : (w >>> 8#64).toNat < 2 ^ 32 := by rw [BitVec.ushiftRight_eq']; exact hargLt'
    have hm2Lt64 : (hdr.getD 0 0#64).toNat + 2 < 2 ^ 64 := by
      have h1 : 2 * unit.toNat + 2 < 2 ^ 58 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) 2)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 2048) _)
            (Nat.add_comm 2048 _ ▸ hu58))
      exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_le_add_right hwf.2.1 2) h1) (by decide)
    have hmFit : (hdr.getD 0 0#64).toNat + 2 ≤ 2 * unit.toNat := by
      have h2u : (2 * unit).toNat = 2 * unit.toNat := by
        rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (bv64_2u_lt64 hu58)]
      rwa [h2u, bv64_add_toNat _ 2 hm2Lt64] at hcM
    have hmLtP : (hdr.getD 0 0#64).toNat < pool.length :=
      hpL ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) hmFit
    have hm1eq : (hdr.getD 0 0#64 + 1#64).toNat = (hdr.getD 0 0#64).toNat + 1 :=
      bv64_add1_toNat _ (Nat.lt_trans (Nat.lt_succ_self _) hm2Lt64)
    refine wp_mul_add (wp_store_array64 (addr_mul8_var (bv64PtrPool work) _) hmLtP (sep4_2 hsep)
      fun m1 hm1 => ?_)
    refine wp_add_mul_add (wp_step_shl_i64 (wp_step_or_i64
      (wp_store_array64 (Common.addr_mul8 (bv64PtrPool work) _ _ hm1eq) (set_lt (hpL ▸ hmFit)) hm1
        fun m2 hm2 => ?_)))
    refine wp_mul_add (wp_store_array64 (addr_mul8_var (bv64PtrTmon work unit) _) (htmL ▸ httLt)
      (sep4_3 (sep4_2_back hm2)) fun m3 hm3 => ?_)
    refine wp_mul_add (wp_store_array64 (addr_mul8_var (bv64PtrTcoef work unit) _) (htcL ▸ httLt)
      (sep4_4 (sep4_3_back hm3)) fun m4 hm4 => ?_)
    refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 0) (hhL ▸ by decide)
      (sep4_1 (sep4_4_back hm4)) fun m5 hm5 => ?_))
    refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 1)
      (set_lt (hhL ▸ by decide)) hm5 fun m6 hm6 => ?_))
    refine wp_bv64_hdr_push4_ret (len_set (len_set hhL)) hspLt hm6 fun mF hmF => ?_
    exact hQ 1#64 _ _ _ _ tmpMon tmpCoef ix ix2 mF
      (hre _ _ _ _ mF (len_set (len_set (len_set (len_set (len_set (len_set hhL))))))
        (len_set (len_set hpL)) (len_set htmL) (len_set htcL) (sep4_1_back hmF)) fun _ =>
        bv64_eval_op0_finish hhL hpL htmL htcL hwf hideal hu58 hop0 hargLt hspLt hmFit httLt
          rfl rfl rfl rfl
  · dsimp only [op1, op2]
    refine wp_load_hdr_imm 2 (hhL ▸ by decide) (sep4_1 hsep) ?_
    refine wp_load_hdr_imm 1 (hhL ▸ by decide) (sep4_1 hsep) ?_
    refine wp_jnz_uge (fun _ => hfail) fun hspLt => wp_jnz_uge (fun _ => hfail) fun httLt => ?_
    refine wp_step_sext32_64 (wp_step_ashr_i64 (wp_jnz_eq (fun hc0 => ?_) fun _ => ?_))
    · refine wp_bv64_hdr_push4_ret hhL hspLt (sep4_1 hsep) fun mF hmF => ?_
      exact hQ 1#64 _ pool tmon tcoef tmpMon tmpCoef ix ix2 mF
        (hre _ pool tmon tcoef mF (len_set (len_set (len_set (len_set hhL)))) hpL htmL htcL
          (sep4_1_back hmF)) fun _ =>
          bv64_eval_op1z_finish hhL hpL htmL htcL hwf hideal hop1 hc0 hspLt rfl
    · refine wp_mul_add (wp_store_array64 (addr_mul8_var (bv64PtrTmon work unit) _) (htmL ▸ httLt)
        (sep4_3 hsep) fun m1 hm1 => ?_)
      refine wp_mul_add (wp_store_array64 (addr_mul8_var (bv64PtrTcoef work unit) _) (htcL ▸ httLt)
        (sep4_4 (sep4_3_back hm1)) fun m2 hm2 => ?_)
      refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 1) (hhL ▸ by decide)
        (sep4_1 (sep4_4_back hm2)) fun m3 hm3 => ?_))
      refine wp_bv64_hdr_push4_ret (len_set hhL) hspLt hm3 fun mF hmF => ?_
      exact hQ 1#64 _ pool _ _ tmpMon tmpCoef ix ix2 mF
        (hre _ pool _ _ mF (len_set (len_set (len_set (len_set (len_set hhL))))) hpL
          (len_set htmL) (len_set htcL) (sep4_1_back hmF)) fun _ =>
          bv64_eval_op1nz_finish hhL hpL htmL htcL hwf hideal hu58 hop1 hspLt httLt rfl rfl rfl

private theorem bv64_kit_stk_post {hdr hdr' : List (BitVec 64)} (st st' : Bv64RpnSt)
    (f : Context (BitVec 64) → List (BitVec 64) → List (BitVec 64))
    (h : ∀ (_ : PUnit) (ctx : Context (BitVec 64)),
      bv64RpnKit.stkList ⟨⟩ ctx hdr' st' (hdr'.getD 2 0#64).toNat =
        f ctx (bv64RpnKit.stkList ⟨⟩ ctx hdr st (hdr.getD 2 0#64).toNat))
    (ctx : Context (BitVec 64)) :
    bv64StkList ctx hdr' st'.pool st'.tmon st'.tcoef (hdr'.getD 2 0#64).toNat =
      f ctx (bv64StkList ctx hdr st.pool st.tmon st.tcoef (hdr.getD 2 0#64).toNat) :=
  (bv64RpnKit_stkList_eq ctx hdr' st' _).symm.trans
    ((h ⟨⟩ ctx).trans (congrArg (f ctx) (bv64RpnKit_stkList_eq ctx hdr st _)))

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
  · exact ex9_elim hspec fun hdr pool tmon tcoef tmpMon tmpCoef ix ix2 R hp =>
      and4_elim hp fun hm hwf hideal hQ =>
      let st : Bv64RpnSt := ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩
      bv64RpnKit.eval_step_ge2_wp Γ (bv64_has_opAddSub hAdd) (bv64_has_opNeg hNeg)
        (bv64_has_mulSlices hMul) (bv64_has_opPow hPow) work unit w allow_cert mem Q X
        (Nat.not_lt.mp h2) ⟨hdr, st, R, hm, hwf, (bv64RpnKit_ideal_iff _ _).mpr hideal,
          fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon
            st'.tmpCoef st'.ix st'.ix2 m' hm' fun hr =>
            and4_elim (hpost hr) fun hwf' hideal' hext' hrpn =>
              ⟨hwf', (bv64RpnKit_ideal_iff _ _).mp hideal', hext', fun h0 =>
                ⟨(hrpn h0).1, bv64_kit_stk_post st st' (fun ctx => rpnStepK ctx w.toNat)
                  (hrpn h0).2⟩⟩⟩

/-! ## 3. `crp_bv64_eval_rpn_wp` & `crp_bv64_load_hyps_wp` -/

/-- `crp_bv64_eval_rpn` satisfies `bv64EvalRpnSpec`. -/
public theorem crp_bv64_eval_rpn_wp (Γ : Env)
    (hStep : Γ.Has "crp_bv64_eval_step" bv64EvalStepSpec) :
    ∀ xs m Q X, bv64EvalRpnSpec xs m Q X → Func.wp Γ crp_bv64_eval_rpn_body xs m Q X :=
  fun ⟨work, unit, code, len, allow_cert, ()⟩ mem Q X hspec =>
  ex10_elim hspec fun hdr pool tmon tcoef tmpMon tmpCoef ix ix2 cs R hp =>
  and6_elim hp fun hm hlenLe hcsLt hwf hideal hQ =>
  let st : Bv64RpnSt := ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩
  bv64RpnKit.eval_rpn_wp Γ (bv64_has_evalStep hStep) (work, unit, code, len, allow_cert, ())
    mem Q X ⟨hdr, st, cs, R, hm, hlenLe, hcsLt, hwf, (bv64RpnKit_ideal_iff _ _).mpr hideal,
      fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
        st'.ix st'.ix2 m' hm' fun hr =>
        and4_elim (hpost hr) fun hwf' hideal' hext' hrpn =>
          ⟨hwf', (bv64RpnKit_ideal_iff _ _).mp hideal', hext', fun h0 =>
            ⟨(hrpn h0).1, bv64_kit_stk_post st st'
              (fun ctx => rpnLoopK ctx len.toNat (wordStream cs)) (hrpn h0).2⟩⟩⟩

/-- `crp_bv64_load_hyps` satisfies `bv64LoadHypsSpec`. -/
public theorem crp_bv64_load_hyps_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec) :
    ∀ xs m Q X, bv64LoadHypsSpec xs m Q X → Func.wp Γ crp_bv64_load_hyps_body xs m Q X :=
  fun ⟨prob, pwords, work, unit, m, ()⟩ mem Q X hspec =>
  ex10_elim hspec fun hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ps R hp =>
  and11_elim hp fun hm hpsL hps58 hps2 hm256 hsp0 hnh0 hns0 hwf hideal hQ =>
  bv64RpnKit.load_hyps_wp Γ (bv64_has_evalRpn hEval) (prob, pwords, work, unit, m, ())
    mem Q X ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩, ps, R, hm, hpsL, hps58, hps2,
      hm256, hsp0, hnh0, hns0, hwf, (bv64RpnKit_ideal_iff _ _).mpr hideal,
      fun pos hdr' st' m' hm' hpost => hQ pos hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon
        st'.tmpCoef st'.ix st'.ix2 m' hm' fun hpos =>
        and7_elim (hpost hpos) fun hpLe hwf' hideal' h2 h3 hskip hhyps =>
          ⟨hpLe, hwf', (bv64RpnKit_ideal_iff _ _).mp hideal', h2, h3, hskip,
            fun ctx hh h hlt => hhyps ⟨⟩ ctx hh h hlt⟩⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
