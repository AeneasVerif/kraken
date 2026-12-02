/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_recompute_and_promote
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_recompute_and_promote`
(`Proofs.Vivify.kissat_recompute_and_promote`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem rec_nodup_subset_len :
    ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hx : x ∈ l2 := hsub x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ∈ l2.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun he => by subst he; exact hnd.1 hy)).mpr
        (hsub y (List.mem_cons_of_mem _ hy))
    have hle := rec_nodup_subset_len xs (l2.erase x) hnd.2 hxs
    have hlen : (l2.erase x).length = l2.length - 1 := List.length_erase_of_mem hx
    have hpos : 0 < l2.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

private theorem rec_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivRecomputeArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
       array (t := i32) h.frame_trail vs.frame_trail ⋆
       array (t := i32) h.min_clr vs.min_clr) := by
  simp only [ArrSet, vivRecomputeArrs, List.map, ArrSet.sepL, arrAtom, sep_emp, sep_assoc]

private def RecMarkOk (h : FullHdr) (vs : ArrVals) (ng : Nat)
    (ftrl' mclr' : List (BitVec 32)) : Prop :=
  ng ≤ h.max_vars.toNat ∧
  ftrl'.length = h.max_vars.toNat + 1 ∧
  mclr'.length = h.max_vars.toNat ∧
  (∀ j < ng,
    (mclr'[j]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
    ftrl'[(mclr'[j]?.getD 0#32).toNat]?.getD 0#32 =
      ((vs.frame_trail[(mclr'[j]?.getD 0#32).toNat]?.getD 0#32) ||| 0x80000000#32)) ∧
  (∀ i < h.max_vars.toNat + 1,
    (∀ j < ng, (mclr'[j]?.getD 0#32).toNat ≠ i) →
    ftrl'[i]? = vs.frame_trail[i]?) ∧
  (∀ j1 j2, j1 < j2 → j2 < ng →
    (mclr'[j1]?.getD 0#32).toNat ≠ (mclr'[j2]?.getD 0#32).toNat)

private theorem rec_markOk_init {h : FullHdr} {vs : ArrVals}
    (hftrl : vs.frame_trail.length = h.max_vars.toNat + 1)
    (hmclr : vs.min_clr.length = h.max_vars.toNat) :
    RecMarkOk h vs 0 vs.frame_trail vs.min_clr :=
  ⟨Nat.zero_le _, hftrl, hmclr, (fun _ h => absurd h (Nat.not_lt_zero _)),
   (fun _ _ _ => rfl), (fun _ _ _ h => absurd h (Nat.not_lt_zero _))⟩

private theorem rec_mark_step {h : FullHdr} {vs : ArrVals} {ng : Nat}
    {ftrl' mclr' : List (BitVec 32)} {kl : BitVec 32}
    (hftrl0 : vs.frame_trail.length = h.max_vars.toNat + 1)
    (hok : RecMarkOk h vs ng ftrl' mclr')
    (hng_lt : ng < h.max_vars.toNat)
    (hkl_le : kl.toNat ≤ h.cur_level.toNat)
    (hkl_ft : kl.toNat < ftrl'.length)
    (hclr : (ftrl'[kl.toNat]'hkl_ft &&& 0x80000000#32) = 0#32) :
    RecMarkOk h vs (ng + 1)
      (ftrl'.set kl.toNat (ftrl'[kl.toNat]'hkl_ft ||| 0x80000000#32))
      (mclr'.set ng (BitVec.setWidth 32 (BitVec.setWidth 64 kl))) := by
  obtain ⟨_, hftrl, hmclr, hmk, hunm, hdist⟩ := hok
  have hng_mc : ng < mclr'.length := by omega
  have hkl_ft0 : kl.toNat < vs.frame_trail.length := by rw [hftrl0]; omega
  have hkl32 : (BitVec.setWidth 32 (BitVec.setWidth 64 kl)).toNat = kl.toNat := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans kl.isLt (by decide)), Nat.mod_eq_of_lt kl.isLt]
  have hkl_fresh : ∀ j < ng, (mclr'[j]?.getD 0#32).toNat ≠ kl.toNat := by
    intro j hj heq
    have h1 := (hmk j hj).2
    rw [heq, List.getElem?_eq_getElem hkl_ft, Option.getD_some] at h1
    have hnz : (ftrl'[kl.toNat]'hkl_ft &&& 0x80000000#32) ≠ 0#32 := by
      rw [h1]; exact viv_bv32_bit31_set_nz
    exact hnz hclr
  have hft_eq : ftrl'[kl.toNat]'hkl_ft = vs.frame_trail[kl.toNat]'hkl_ft0 := by
    have h1 := hunm kl.toNat (by omega) hkl_fresh
    rw [List.getElem?_eq_getElem hkl_ft, List.getElem?_eq_getElem hkl_ft0] at h1
    exact Option.some.inj h1
  refine ⟨by omega, by simp [hftrl], by simp [hmclr], ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjn : j = ng
    · subst hjn
      rw [List.getElem?_set_self hng_mc, Option.getD_some, hkl32,
        List.getElem?_set_self hkl_ft, Option.getD_some,
        List.getElem?_eq_getElem hkl_ft0, Option.getD_some, hft_eq]
      exact ⟨hkl_le, rfl⟩
    · have hj_lt : j < ng := by omega
      rw [List.getElem?_set_ne (Ne.symm hjn)]
      rw [List.getElem?_set_ne (Ne.symm (hkl_fresh j hj_lt))]
      exact hmk j hj_lt
  · intro i hi hall
    have hne_i : kl.toNat ≠ i := by
      have h1 := hall ng (by omega)
      rwa [List.getElem?_set_self hng_mc, Option.getD_some, hkl32] at h1
    rw [List.getElem?_set_ne hne_i]
    refine hunm i hi fun j hj => ?_
    have h1 := hall j (by omega)
    rwa [List.getElem?_set_ne (by omega : ng ≠ j)] at h1
  · intro j1 j2 h12 hj2
    by_cases h2n : j2 = ng
    · subst h2n
      rw [List.getElem?_set_self hng_mc, Option.getD_some, hkl32,
        List.getElem?_set_ne (by omega)]
      exact hkl_fresh j1 (by omega)
    · rw [List.getElem?_set_ne (by omega : ng ≠ j1),
        List.getElem?_set_ne (by omega : ng ≠ j2)]
      exact hdist j1 j2 h12 (by omega)

private def RecRestOk (h : FullHdr) (vs : ArrVals) (ng : Nat)
    (mclr' : List (BitVec 32)) (ui : Nat) (fu : List (BitVec 32)) : Prop :=
  ui ≤ ng ∧
  fu.length = h.max_vars.toNat + 1 ∧
  (∀ j, ui ≤ j → j < ng →
    fu[(mclr'[j]?.getD 0#32).toNat]?.getD 0#32 =
      ((vs.frame_trail[(mclr'[j]?.getD 0#32).toNat]?.getD 0#32) ||| 0x80000000#32)) ∧
  (∀ i < h.max_vars.toNat + 1,
    (∀ j, ui ≤ j → j < ng → (mclr'[j]?.getD 0#32).toNat ≠ i) →
    fu[i]? = vs.frame_trail[i]?)

private theorem rec_restOk_of_markOk {h : FullHdr} {vs : ArrVals} {ng : Nat}
    {ftrl' mclr' : List (BitVec 32)} (hok : RecMarkOk h vs ng ftrl' mclr') :
    RecRestOk h vs ng mclr' 0 ftrl' :=
  ⟨Nat.zero_le _, hok.2.1, fun j _ hj => (hok.2.2.2.1 j hj).2,
   fun i hi hall => hok.2.2.2.2.1 i hi fun j hj => hall j (Nat.zero_le _) hj⟩

private theorem rec_rest_step {h : FullHdr} {vs : ArrVals} {ng ui : Nat}
    {ftrl' mclr' fu : List (BitVec 32)} {idx : Nat}
    (hmx : h.max_vars.toNat < 2 * dimacsBound)
    (hftrl0 : vs.frame_trail.length = h.max_vars.toNat + 1)
    (hftrl_le : ∀ L ≤ h.cur_level.toNat, (vs.frame_trail[L]?.getD 0#32).toNat ≤ h.max_vars.toNat)
    (hmrk : RecMarkOk h vs ng ftrl' mclr')
    (hrest : RecRestOk h vs ng mclr' ui fu)
    (hui_lt : ui < ng)
    (hui_mc : ui < mclr'.length)
    (hidx : idx = (mclr'[ui]'hui_mc).toNat)
    (hidx_ft : idx < fu.length) :
    RecRestOk h vs ng mclr' (ui + 1)
      (fu.set idx (fu[idx]'hidx_ft &&& 0x7FFFFFFF#32)) := by
  obtain ⟨_, _, hmclr, hmk, _, hdist⟩ := hmrk
  obtain ⟨_, hfu_len, hmk_u, hunm_u⟩ := hrest
  have hml_lvl : idx ≤ h.cur_level.toNat := by
    have h1 := (hmk ui hui_lt).1
    rwa [List.getElem?_eq_getElem hui_mc, Option.getD_some, ← hidx] at h1
  have hml_ft0 : idx < vs.frame_trail.length := by rw [hftrl0]; omega
  have hft0_lt : (vs.frame_trail[idx]?.getD 0#32).toNat < 2 ^ 31 := by
    have h1 := hftrl_le idx hml_lvl
    unfold dimacsBound at hmx; omega
  have hfu_ml : fu[idx]'hidx_ft = ((vs.frame_trail[idx]'hml_ft0) ||| 0x80000000#32) := by
    have h1 := hmk_u ui (Nat.le_refl _) hui_lt
    rwa [List.getElem?_eq_getElem hui_mc, Option.getD_some, ← hidx,
      List.getElem?_eq_getElem hidx_ft, Option.getD_some,
      List.getElem?_eq_getElem hml_ft0, Option.getD_some] at h1
  have hclr_eq : ((fu[idx]'hidx_ft) &&& 0x7FFFFFFF#32) = vs.frame_trail[idx]'hml_ft0 := by
    rw [hfu_ml]
    refine viv_bv32_or_and_cancel (viv_bv32_bit31_clr_of_lt ?_)
    rwa [List.getElem?_eq_getElem hml_ft0, Option.getD_some] at hft0_lt
  refine ⟨by omega, by simp [hfu_len], ?_, ?_⟩
  · intro j hj1 hj2
    have hne : idx ≠ (mclr'[j]?.getD 0#32).toNat := by
      have h1 := hdist ui j (by omega) hj2
      rwa [List.getElem?_eq_getElem hui_mc, Option.getD_some, ← hidx] at h1
    rw [List.getElem?_set_ne hne]
    exact hmk_u j (by omega) hj2
  · intro i hi hall
    by_cases him : i = idx
    · subst him
      rw [List.getElem?_set_self hidx_ft, List.getElem?_eq_getElem hml_ft0]
      exact congrArg some hclr_eq
    · rw [List.getElem?_set_ne (Ne.symm him)]
      refine hunm_u i hi fun j hj1 hj2 => ?_
      by_cases hju : j = ui
      · subst hju
        simpa [hidx, List.getElem?_eq_getElem hui_mc, Option.getD_some] using Ne.symm him
      · exact hall j (by omega) hj2

private theorem rec_rest_done {h : FullHdr} {vs : ArrVals} {ng ui : Nat}
    {mclr' fu : List (BitVec 32)}
    (hftrl0 : vs.frame_trail.length = h.max_vars.toNat + 1)
    (hrest : RecRestOk h vs ng mclr' ui fu) (hge : ng ≤ ui) :
    fu = vs.frame_trail := by
  apply List.ext_getElem (by rw [hrest.2.1, hftrl0])
  intro i hi1 hi2
  have h1 := hrest.2.2.2 i (by rw [← hrest.2.1]; exact hi1) (fun j hj1 hj2 => by omega)
  rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at h1
  exact Option.some.inj h1

private theorem rec_promote_post {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {cref : BitVec 32} {ng : BitVec 64}
    (hal_cap : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcr0_lt : cref.toNat < vs.arena.length)
    (hng_lt : ng.toNat < (vs.arena[cref.toNat]'hcr0_lt &&& 0x7FFFF#32).toNat) :
    let nhdr := (vs.arena[cref.toNat]'hcr0_lt &&& ~~~0x7FFFF#32) ||| BitVec.setWidth 32 ng
    let ar' := vs.arena.set cref.toNat nhdr
    ar'.length = h.arena_cap.toNat ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' ∧
    ArenaVarsNodup h.arena_len.toNat ar' ∧
    VivArenaGluePres h.arena_len.toNat vs.arena ar' := by
  intro nhdr ar'
  have hglue_lt : (vs.arena[cref.toNat]'hcr0_lt &&& 0x7FFFF#32).toNat < 2 ^ 19 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hng19 : (BitVec.setWidth 32 ng).toNat < 2 ^ 19 := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
  have hbits := viv_bv32_set_glue_pres (hdr := vs.arena[cref.toNat]'hcr0_lt) hng19
  have hhdr_eq : arenaHdr vs.arena cref.toNat = vs.arena[cref.toNat]'hcr0_lt := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr0_lt, Option.getD_some]
  have hup := viv_arena_hdr_update_glue_pres (v := nhdr) (by omega) ha hnd href hcr0_lt
    (by rw [hhdr_eq]; exact hbits.1) (by rw [hhdr_eq]; exact hbits.2.1)
    (by rw [hhdr_eq]; exact hbits.2.2.1) (by rw [hhdr_eq]; exact hbits.2.2.2.1)
    (by rw [hhdr_eq]; exact hbits.2.2.2.2)
  exact ⟨by simp [ar', har_len], hup.1, hup.2.1, hup.2.2⟩

private structure RecSt where
  ng : BitVec 64
  k : BitVec 32
  ftrl : List (BitVec 32)
  mclr : List (BitVec 32)

private structure RecStepSt where
  ng : BitVec 64
  ftrl : List (BitVec 32)
  mclr : List (BitVec 32)

private structure RecRestSt where
  ui : BitVec 64
  fu : List (BitVec 32)

private theorem rec_lit_lt {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {cref : BitVec 32} {k : Nat}
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hbd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length)
    (hk : k < arenaClauseSize vs.arena cref.toNat)
    (hidx : cref.toNat + 3 + k < vs.arena.length) :
    (vs.arena[cref.toNat + 3 + k]'hidx).toNat < 2 * h.cur_vars.toNat := by
  have hmem : (vs.arena[cref.toNat + 3 + k]'hidx).toNat ∈
      arenaClauseLits vs.arena cref.toNat := by
    unfold arenaClauseLits
    refine List.mem_map.mpr ⟨vs.arena[cref.toNat + 3 + k]'hidx, ?_, rfl⟩
    have hlen : k < (List.take (arenaClauseSize vs.arena cref.toNat)
        (vs.arena.drop (cref.toNat + 3))).length := by
      rw [List.length_take, List.length_drop]
      have : arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length - (cref.toNat + 3) := by
        unfold arenaClauseSize at hbd ⊢; omega
      rw [Nat.min_eq_left this]; exact hk
    have hget := List.getElem_mem hlen
    rw [List.getElem_take, List.getElem_drop] at hget
    exact hget
  exact ha.lits_lt cref.toNat href hng _ hmem

public theorem kissat_recompute_and_promote_wp (Γ : Env) :
    ∀ a m Q X, vivRecomputePromoteSpec a m Q X →
      Func.wp Γ kissat_recompute_and_promote_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m0 Q X
    ⟨F_cur, h, vs, R, hmx, harc, hcv, hal_cap, hcl_mv, hlen, ha, hnd, hftrl_le, href, hng,
      hm0, hQ⟩
  have hmx' : h.max_vars.toNat < 2 * dimacsBound := hmx
  unfold dimacsBound at hmx harc
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hlvl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hftrl_len : vs.frame_trail.length = h.max_vars.toNat + 1 := hlen .frame_trail (by decide)
  have hmclr_len : vs.min_clr.length = h.max_vars.toNat := hlen .min_clr (by decide)
  have hwf := ha.refs_wf cref.toNat href
  have hcr0_lt : cref.toNat < vs.arena.length := by omega
  have hcr2_lt : cref.toNat + 2 < vs.arena.length := by omega
  let hdr := vs.arena[cref.toNat]'hcr0_lt
  let sz := vs.arena[cref.toNat + 2]'hcr2_lt
  have hsz_eq : sz.toNat = arenaClauseSize vs.arena cref.toNat := by
    unfold arenaClauseSize; dsimp only [sz]
    rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
  have hbd : cref.toNat + 3 + sz.toNat ≤ vs.arena.length := by
    rw [hsz_eq]; have := hwf.2.2.1; have := hwf.2.2.2.1; omega
  have hsz_le_cv : sz.toNat ≤ h.cur_vars.toNat := by
    have hlits_len : (arenaClauseLits vs.arena cref.toNat).length = sz.toNat := by
      rw [hsz_eq]; unfold arenaClauseLits arenaClauseSize
      unfold arenaClauseSize at hwf
      rw [List.length_map, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    have hnd_c : ((arenaClauseLits vs.arena cref.toNat).map (· / 2)).Nodup :=
      hnd cref.toNat href hng
    have hlt_c : ∀ v ∈ (arenaClauseLits vs.arena cref.toNat).map (· / 2),
        v ∈ List.range h.cur_vars.toNat := by
      intro v hv
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
      have := ha.lits_lt cref.toNat href hng l hl
      exact List.mem_range.mpr (by omega)
    have hle := rec_nodup_subset_len _ (List.range h.cur_vars.toNat) hnd_c hlt_c
    rw [List.length_map, List.length_range, hlits_len] at hle
    exact hle
  have hsz_le_mv : sz.toNat ≤ h.max_vars.toNat := Nat.le_trans hsz_le_cv hcv
  have hEarly : Q () m0 :=
    hQ vs.arena vs.min_clr m0 har_len hmclr_len ha hnd
      (viv_arenaGluePres_refl h.arena_len.toNat vs.arena) hm0
  unfold Func.wp kissat_recompute_and_promote_body
  rw [rec_arrSet_eq] at hm0
  simp only [sep_assoc] at hm0
  sym =>
    fsteps_nogrp
    · ftactic => exact hEarly
    · ftactic => exact hEarly
    · ftactic => exact hEarly
    · ftactic =>
        refine wp_while_break_state (rs := []) (brkTs := [i64, i32]) (lpTs := [i64, i32])
          (fun st : RecSt => (st.ng, st.k, ()))
          (fun st mk => st.ng.toNat ≤ sz.toNat ∧ RecMarkOk h vs st.ng.toNat st.ftrl st.mclr ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
              array (t := i32) h.frame_trail st.ftrl ⋆ array (t := i32) h.min_clr st.mclr ⋆ R)
              mk)
          (fun st : RecSt => (st.ng, st.k, ()))
          (fun st => sz.toNat - st.k.toNat)
          (fun st mk => st.k.toNat ≤ sz.toNat ∧ st.ng.toNat ≤ st.k.toNat ∧
            RecMarkOk h vs st.ng.toNat st.ftrl st.mclr ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
              array (t := i32) h.frame_trail st.ftrl ⋆ array (t := i32) h.min_clr st.mclr ⋆ R)
              mk)
          ?_ ?_ ?_
        · intro B st mb ⟨hng_sz, hmrk, hmb⟩
          rw [Blocks.get_here]; dsimp only
          have hng_mv : st.ng.toNat ≤ h.max_vars.toNat := Nat.le_trans hng_sz hsz_le_mv
          refine wp_while_state1 (t := i64) (α := RecRestSt)
            (fun rs => rs.ui)
            (fun rs => st.ng.toNat - rs.ui.toNat)
            (fun rs mu => RecRestOk h vs st.ng.toNat st.mclr rs.ui.toNat rs.fu ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
                array (t := i32) h.level vs.level ⋆
                array (t := i32) h.frame_trail rs.fu ⋆
                array (t := i32) h.min_clr st.mclr ⋆ R) mu)
            ?_ ?_
          · intro Ju hJu
            sym =>
              fsteps_nogrp
              ftactic => exact hJu ⟨0#64, st.ftrl⟩ mb ⟨rec_restOk_of_markOk hmrk, hmb⟩
          · intro Ju rs mu ⟨hrest, hmu⟩ hih
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hui_lt : rs.ui.toNat < st.ng.toNat := by assumption
                  have hui_mc : rs.ui.toNat < st.mclr.length := by rw [hmrk.2.2.1]; omega
                  let ml := st.mclr[rs.ui.toNat]'hui_mc
                  have hml_lvl : ml.toNat ≤ h.cur_level.toNat := by
                    have h1 := (hmrk.2.2.2.1 rs.ui.toNat hui_lt).1
                    rwa [List.getElem?_eq_getElem hui_mc, Option.getD_some] at h1
                  have hml_ft : ml.toNat < rs.fu.length := by rw [hrest.2.1]; omega
                  have hui1 : (rs.ui + 1).toNat = rs.ui.toNat + 1 := by grind (instances := 0)
                  have hml64 : (BitVec.setWidth 64 ml).toNat = ml.toNat := by
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ml.isLt (by decide))]
                  have hrest' := rec_rest_step hmx' hftrl_len hftrl_le hmrk hrest
                    hui_lt hui_mc rfl hml_ft
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine hih ⟨rs.ui + 1, rs.fu.set ml.toNat (rs.fu[ml.toNat]'hml_ft &&&
                        0x7FFFFFFF#32)⟩ _ (by dsimp only; rw [hui1]; omega)
                        ⟨by dsimp only; rw [hui1]; exact hrest', ?_⟩
                      try simp only [hml64] at *
                      framecalc
              · ftactic =>
                  have hui_ge : st.ng.toNat ≤ rs.ui.toNat := by omega
                  have hfu_eq : rs.fu = vs.frame_trail := rec_rest_done hftrl_len hrest hui_ge
                  rw [hfu_eq] at hmu
                  refine wp_join0 (fun mf => ∃ ar' : List (BitVec 32),
                      ar'.length = h.arena_cap.toNat ∧
                      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' ∧
                      ArenaVarsNodup h.arena_len.toNat ar' ∧
                      VivArenaGluePres h.arena_len.toNat vs.arena ar' ∧
                      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar' ⋆
                        array (t := i32) h.level vs.level ⋆
                        array (t := i32) h.frame_trail vs.frame_trail ⋆
                        array (t := i32) h.min_clr st.mclr ⋆ R) mf) ?_ ?_
                  · rintro _ mf ⟨ar', har', ha', hnd', hgp', hmf⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hQ ar' st.mclr mf har' hmrk.2.2.1 ha' hnd' hgp'
                          (by rw [rec_arrSet_eq]; simpa only [sep_assoc] using hmf)
                  · intro Jg0 hJg0
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hng_g : st.ng.toNat < (hdr &&& 0x7FFFF#32).toNat := by
                            have h1 : st.ng.toNat < (hdr &&& 0x7FFFF#32).toNat % 2 ^ 64 := by
                              assumption
                            have hlt64 : (hdr &&& 0x7FFFF#32).toNat < 2 ^ 64 := by
                              rw [BitVec.toNat_and]
                              exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                            rwa [Nat.mod_eq_of_lt hlt64] at h1
                          have hpost := rec_promote_post hal_cap har_len ha hnd href hcr0_lt hng_g
                          refine ⟨_, hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2, ?_⟩
                          framecalc
                      · ftactic =>
                          refine ⟨vs.arena, har_len, ha, hnd,
                            viv_arenaGluePres_refl h.arena_len.toNat vs.arena, ?_⟩
                          framecalc
                      · ftactic =>
                          refine ⟨vs.arena, har_len, ha, hnd,
                            viv_arenaGluePres_refl h.arena_len.toNat vs.arena, ?_⟩
                          framecalc
        · intro B L st mk hB hL ⟨hk_le, hng_le, hmrk, hmk⟩
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hk_lt : st.k.toNat < sz.toNat := by assumption
                have hk1 : (st.k + 1).toNat = st.k.toNat + 1 := by
                  have : st.k.toNat < h.max_vars.toNat := by omega
                  grind (instances := 0)
                have hidx_lt : cref.toNat + 3 + st.k.toNat < vs.arena.length := by omega
                have hlit_lt := rec_lit_lt ha href hng (hsz_eq ▸ hbd) (hsz_eq ▸ hk_lt) hidx_lt
                refine wp_join_state1 (t := i64) (α := RecStepSt)
                  (fun s => s.ng)
                  (fun s mk' => s.ng.toNat ≤ st.k.toNat + 1 ∧
                    RecMarkOk h vs s.ng.toNat s.ftrl s.mclr ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
                      array (t := i32) h.level vs.level ⋆
                      array (t := i32) h.frame_trail s.ftrl ⋆
                      array (t := i32) h.min_clr s.mclr ⋆ R) mk')
                  ?_ ?_
                · intro J2 s mk' ⟨hsng, hsmrk, hsm⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hL ⟨s.ng, st.k + 1, s.ftrl, s.mclr⟩ mk' (by dsimp only; rw [hk1]; omega)
                        ⟨by dsimp only; rw [hk1]; exact hk_lt,
                         by dsimp only; rw [hk1]; exact hsng, hsmrk, hsm⟩
                · intro J2 hJ2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_state1 (t := i64) (α := RecStepSt)
                          (fun s => s.ng)
                          (fun s mk' => s.ng.toNat ≤ st.k.toNat + 1 ∧
                            RecMarkOk h vs s.ng.toNat s.ftrl s.mclr ∧
                            (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
                              array (t := i32) h.level vs.level ⋆
                              array (t := i32) h.frame_trail s.ftrl ⋆
                              array (t := i32) h.min_clr s.mclr ⋆ R) mk')
                          ?_ ?_
                        · intro J3 s mk' hs
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic => exact hs
                        · intro J3 hJ3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hng_lt_m : st.ng.toNat < h.max_vars.toNat := by omega
                                have hng1 : (st.ng + 1).toNat = st.ng.toNat + 1 := by
                                  grind (instances := 0)
                                have hidx_ca : cref.toNat + st.k.toNat + 3 < vs.arena.length := by
                                  omega
                                have hlit_ca :
                                    (vs.arena[cref.toNat + st.k.toNat + 3]'hidx_ca).toNat <
                                    2 * h.cur_vars.toNat := by
                                  simpa only [Nat.add_right_comm] using hlit_lt
                                have hkl_v_lt :
                                    (vs.arena[cref.toNat + st.k.toNat + 3]'hidx_ca >>>
                                      (1 : BitVec 32)).toNat < vs.level.length := by
                                  rw [hlvl_len]
                                  have : (vs.arena[cref.toNat + st.k.toNat + 3]'hidx_ca).toNat <
                                      2 * h.max_vars.toNat := by omega
                                  grind (instances := 0)
                                let kl : BitVec 32 :=
                                  vs.level[(vs.arena[cref.toNat + st.k.toNat + 3]'hidx_ca >>>
                                    (1 : BitVec 32)).toNat]'hkl_v_lt
                                have hkl_le : kl.toNat ≤ h.cur_level.toNat := by
                                  have h1 : kl.toNat % 2 ^ 64 ≤ h.cur_level.toNat := by assumption
                                  rwa [Nat.mod_eq_of_lt (Nat.lt_trans kl.isLt (by decide))] at h1
                                have hkl_ft : kl.toNat < st.ftrl.length := by
                                  rw [hmrk.2.1]; omega
                                have hng_mc : st.ng.toNat < st.mclr.length := by
                                  rw [hmrk.2.2.1]; omega
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hstep := rec_mark_step hftrl_len hmrk
                                        hng_lt_m hkl_le hkl_ft (by assumption)
                                      refine hB ⟨st.ng + 1, st.k,
                                          st.ftrl.set kl.toNat (st.ftrl[kl.toNat]'hkl_ft |||
                                            0x80000000#32),
                                          st.mclr.set st.ng.toNat
                                            (BitVec.setWidth 32 (BitVec.setWidth 64 kl))⟩ _
                                        ⟨by dsimp only; rw [hng1]; omega, ?_, ?_⟩
                                      · simpa only [hng1] using hstep
                                      · framecalc
                                  · ftactic =>
                                      have hstep := rec_mark_step hftrl_len hmrk
                                        hng_lt_m hkl_le hkl_ft (by assumption)
                                      refine hJ3 ⟨st.ng + 1,
                                          st.ftrl.set kl.toNat (st.ftrl[kl.toNat]'hkl_ft |||
                                            0x80000000#32),
                                          st.mclr.set st.ng.toNat
                                            (BitVec.setWidth 32 (BitVec.setWidth 64 kl))⟩ _
                                        ⟨by dsimp only; rw [hng1]; omega, ?_, ?_⟩
                                      · simpa only [hng1] using hstep
                                      · framecalc
                                  · ftactic =>
                                      exact hJ3 ⟨st.ng, st.ftrl, st.mclr⟩ mk
                                        ⟨Nat.le_succ_of_le hng_le, hmrk, hmk⟩
                            · ftactic =>
                                exact hJ3 ⟨st.ng, st.ftrl, st.mclr⟩ mk
                                  ⟨Nat.le_succ_of_le hng_le, hmrk, hmk⟩
                            · ftactic =>
                                exact hJ3 ⟨st.ng, st.ftrl, st.mclr⟩ mk
                                  ⟨Nat.le_succ_of_le hng_le, hmrk, hmk⟩
                    · ftactic =>
                        exact hJ2 ⟨st.ng, st.ftrl, st.mclr⟩ mk
                          ⟨Nat.le_succ_of_le hng_le, hmrk, hmk⟩
            · ftactic => exact ⟨Nat.le_trans hng_le hk_le, hmrk, hmk⟩
        · intro B L _ hL
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hL ⟨0#64, 0#32, vs.frame_trail, vs.min_clr⟩ m0
                ⟨Nat.zero_le _, Nat.zero_le _, rec_markOk_init hftrl_len hmclr_len, ?_⟩
              framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
