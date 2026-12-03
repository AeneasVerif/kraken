/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_add_cone
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Cone Invariants, Transitions, & Sub-Block WP Proofs (`Proofs.Sweep.ConeHelpers`)

Small-footprint `ArrSet h sweepConeArrs vs` helpers and shared WP sub-blocks
(`coneBinUnitCallExpr`, `coneRollbackLoopExpr`, `coneAddClauseBlockExpr`) for
`kissat_sweep_add_cone` (`0` `Proof.*` imports, `0` hub imports, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

/-! ## 1. Initialization, Push/Pop Rollback, `add_clause`, & Scan Transitions -/

public theorem cone_init_ok {F_cur : List (List Nat)} {h : FullHdr} {vs0 : ArrVals}
    {gu1 scr1 : List (BitVec 32)} {mvC root_v rsVal : BitVec 32}
    (hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hlen0 : ArrLensOk h sweepConeArrs vs0)
    (hrv : root_v.toNat < h.cur_vars.toNat) (htmk0 : SweepTmkZero h.cur_vars.toNat vs0.tarjan_mark)
    (hmv_pos : 256 ≤ mvC.toNat) (hmv_le : mvC.toNat ≤ kittenMaxVars h.scratch_cap.toNat)
    (hinit : KittenInitFullPost h mvC vs0.glue_used vs0.scratch_buf gu1 scr1) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let scr2 := scr1.set (L.k6Base + 25) rsVal
    let vs1 : ArrVals :=
      { vs0 with
        work_stk1 := vs0.work_stk1.set 0 root_v
        tarjan_mark := vs0.tarjan_mark.set root_v.toNat 1#32
        glue_used := gu1
        scratch_buf := scr2 }
    L.k6Base + 25 < scr1.length ∧
    ArrLensOk h sweepConeArrs vs1 ∧ ConeRoEq vs0 vs1 ∧ ConeGuOk h vs0 1 vs1 ∧
    ConeInv F_cur mvC h vs1 1 0 := by
  intro L scr2 vs1
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin
  have hscr1_L : scr1.length = L.scrLen := hinit.scr_len.trans hL_scr.symm
  obtain ⟨h25, hscr2_len, hks2⟩ := cone_scr_set_25 hL hscr1_L rsVal
  let ks1 := kittenStateOfScratch L scr1
  have hinv1 := hinit.inv (ConeModelSet F_cur vs1.work_stk1 1)
  have hsh2 : { ks1 with hdrTail := ks1.hdrTail.set 0 rsVal }.ShapesOk
      (kittenSubOf L ks1.max_v.toNat) :=
    { hinv1.shapes with hdrTail_len := by rw [List.length_set]; exact hinv1.shapes.hdrTail_len }
  have hinv2 : KittenInv L (ConeModelSet F_cur vs1.work_stk1 1) (kittenStateOfScratch L scr2) := by
    rw [hks2]
    exact kittenInv_cast hinv1 hsh2
  have hsync2 : KittenTrailSynced (kittenStateOfScratch L scr2) := by
    rw [hks2]; exact kittenTrailSynced_cast hinit.sync
  have hcl_wf0 : ∀ cid < (kittenStateOfScratch L scr2).nc.toNat, False := fun cid hcid => by
    rw [hks2, hinit.nc_eq] at hcid; simp at hcid
  have htrl_emp : ∀ l ∈ kittenTrailLits (kittenStateOfScratch L scr2), l < 2 * 1 := fun l hl => by
    unfold kittenTrailLits at hl; rw [hks2, hinit.te_eq] at hl; simp at hl
  have hcv_le := hb.dense.cur_vars_le
  have hws0_len := cone_len_ws1 hlen0
  have htm0_len := cone_len_tmk hlen0
  have hgu0_len := cone_len_gu hlen0
  have hsc0_len := cone_len_scr hlen0
  have hlen1 : ArrLensOk h sweepConeArrs vs1 :=
    cone_arrLens_set_gu_scr
      (cone_arrLens_set_ws1_tmk hlen0 List.length_set List.length_set)
      (hinit.gu_len.trans hgu0_len.symm)
      ((hscr2_len.trans hinit.scr_len).trans hsc0_len.symm)
  have hro1 : ConeRoEq vs0 vs1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, fun a ha => by
      cases a <;> first | exact absurd (by decide : _ ∈ sweepConeArrs) ha | rfl⟩
  have hhwm2 : KittenHwmClean L (gu1[swpGuHwm]?.getD 0#32) (kittenStateOfScratch L scr2) := by
    rw [hks2]
    rcases hinit.hwmClean with hff | ⟨h1, h2, h3, h4, hcl⟩
    · exact Or.inl hff
    · exact Or.inr ⟨h1, h2, h3, h4, hcl⟩
  have hgu1 : ConeGuOk h vs0 1 vs1 := ⟨hinit.gu_len, hinit.gu_other, hhwm2, fun h => by omega⟩
  have hmv_pos1 : 1 ≤ h.cur_vars.toNat := by omega
  refine ⟨h25, hlen1, hro1, hgu1, ?_⟩
  exact
    { nv_ge1 := by omega
      nv_le_mvC := by omega
      mvC_leMax := hmv_le
      nv_le_cv := hmv_pos1
      nc_le := by omega
      scr_len := hscr2_len.trans hinit.scr_len
      k_inv := hinv2
      k_sync := hsync2
      k_nv := by rw [hks2]; exact hinit.nv_eq
      k_lvl := by rw [hks2]; exact hinit.lvl_eq
      k_na := by rw [hks2]; exact hinit.nassump_eq
      k_bdd := ⟨fun cid hc => absurd hc (hcl_wf0 cid), fun w hw => by
        have hnc0 : (kittenStateOfScratch L scr2).nc = 0#32 := by rw [hks2]; exact hinit.nc_eq
        rw [hnc0] at hw; simp at hw⟩
      k_trl_bdd := htrl_emp
      fwd := fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0
        have hws0 : (vs1.work_stk1[0]?.getD 0#32).toNat = root_v.toNat := by
          dsimp only [vs1]; rw [List.getElem?_set_self (by omega), Option.getD_some]
        refine ⟨by dsimp only [vs1]; rw [hws0]; exact hrv, ?_⟩
        dsimp only [vs1]; rw [List.getElem?_set_self (by omega), Option.getD_some,
          List.getElem?_set_self (by omega), Option.getD_some]
      rev := fun v hv => by
        dsimp only [vs1]
        by_cases hvr : v = root_v.toNat
        · subst hvr; right; refine ⟨0, by omega, ?_, ?_⟩
          · rw [List.getElem?_set_self (by omega), Option.getD_some]
          · rw [List.getElem?_set_self (by omega), Option.getD_some]
        · left; rw [List.getElem?_set_ne (Ne.symm hvr)]; exact htmk0 v hv }

private theorem cone_kInv_mono_P {L : KittenLayout} {P1 P2 : (Nat → Bool) → Prop} {ks : KittenState}
    (hinv : KittenInv L P1 ks) (hm : ∀ β, P2 β → P1 β) : KittenInv L P2 ks :=
  { hinv with
    clauses :=
      { hinv.clauses with
        cl_wf := fun cid hc =>
          let w := hinv.clauses.cl_wf cid hc
          ⟨w.1, w.2.1, w.2.2.1, fun β hβ => w.2.2.2 β (hm β hβ)⟩
        incons_ok := fun hi β hβ => hinv.clauses.incons_ok hi β (hm β hβ) }
    assign :=
      { hinv.assign with
        lvl0_ok := fun i hi hl0 =>
          let w := hinv.assign.lvl0_ok i hi hl0
          ⟨w.1, w.2.1, fun β hβ => w.2.2 β (hm β hβ)⟩ } }

public theorem cone_push_var_ok {F_cur : List (List Nat)} {h : FullHdr} {mvC : BitVec 32}
    {vs0 vs : ArrVals} {ws0 scr0 : List (BitVec 32)}
    {cv qi_l savedNv nv ov : BitVec 32} {nc : Nat}
    (hb : SweepHdrBounds h)
    (hsb : ConeSavedBase F_cur mvC h vs0 vs cv qi_l savedNv ws0 scr0 nv.toNat nc)
    (hnv_lt : nv.toNat < mvC.toNat) (hov : ov.toNat < h.cur_vars.toNat)
    (hmiss : vs.tarjan_mark[ov.toNat]?.getD 0#32 = 0#32)
    (hqi_lt : qi_l.toNat < nv.toNat) :
    let vs' : ArrVals :=
      { vs with
        work_stk1 := vs.work_stk1.set nv.toNat ov
        tarjan_mark := vs.tarjan_mark.set ov.toNat (nv + 1#32) }
    nv.toNat < h.cur_vars.toNat ∧ (nv + 1#32).toNat = nv.toNat + 1 ∧
    ConeSavedBase F_cur mvC h vs0 vs' cv qi_l savedNv ws0 scr0 (nv + 1#32).toNat nc ∧
    (vs'.work_stk1[nv.toNat]?.getD 0#32).toNat = ov.toNat := by
  intro vs'
  have hmv_ub := (kittenMaxVars_bounds (by
    have := hsb.hcone.nv_ge1; have := hsb.hcone.nv_le_mvC; have := hsb.hcone.mvC_leMax
    exact (kittenMaxVars_pos_bounds (cap := h.scratch_cap.toNat) (by omega)).1)).2.1
  have hmvC := hsb.hcone.mvC_leMax
  have hcv_le := hb.dense.cur_vars_le
  have hwk_len := cone_len_ws1 hsb.hlen
  have htm_len := cone_len_tmk hsb.hlen
  have hnv1 : (nv + 1#32).toNat = nv.toNat + 1 := by bv_omega
  have hne_ov : ∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat ≠ ov.toNat :=
    fun i hi heq => by
      have hti := (hsb.hcone.fwd i hi).2; rw [heq, hmiss] at hti
      have htn := congrArg BitVec.toNat hti
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32)] at htn; omega
  have hnv_cv : nv.toNat < h.cur_vars.toNat :=
    cone_inj_lt_of_missing (fun i => (vs.work_stk1[i]?.getD 0#32).toNat)
      (fun i j hi hj heq => by
        have hti := (hsb.hcone.fwd i hi).2; have htj := (hsb.hcone.fwd j hj).2
        rw [heq] at hti
        have htn := congrArg BitVec.toNat (hti.symm.trans htj)
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 32)] at htn; omega)
      (fun i hi => (hsb.hcone.fwd i hi).1) hov hne_ov
  have hbv : nv + 1#32 = BitVec.ofNat 32 (nv.toNat + 1) := by bv_omega
  have hcv_ne_ov : cv.toNat ≠ ov.toNat := fun heq => by
    have ht := hsb.htmk; rw [heq, hmiss] at ht
    have htn := congrArg BitVec.toNat ht
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : qi_l.toNat + 1 < 2 ^ 32)] at htn
    omega
  have hlen' : ArrLensOk h sweepConeArrs vs' :=
    cone_arrLens_set_ws1_tmk hsb.hlen (by simp) (by simp)
  have hk_inv' : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
      (ConeModelSet F_cur vs'.work_stk1 (nv + 1#32).toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs'.scratch_buf) := by
    rw [hnv1]
    exact cone_kInv_mono_P hsb.hcone.k_inv fun _ hβ => coneModelSet_push_var hβ
  have hcone' : ConeInv F_cur mvC h vs' (nv + 1#32).toNat nc :=
    { nv_ge1 := by omega
      nv_le_mvC := by omega
      mvC_leMax := hmvC
      nv_le_cv := by omega
      nc_le := hsb.hcone.nc_le
      scr_len := hsb.hcone.scr_len
      k_inv := hk_inv'
      k_sync := hsb.hcone.k_sync
      k_nv := hsb.hcone.k_nv
      k_lvl := hsb.hcone.k_lvl
      k_na := hsb.hcone.k_na
      k_bdd := ⟨fun cid hc l hl => Nat.lt_trans (hsb.hcone.k_bdd.1 cid hc l hl) (by omega),
        fun w hw => Nat.lt_trans (hsb.hcone.k_bdd.2 w hw) (by omega)⟩
      k_trl_bdd := fun l hl => Nat.lt_trans (hsb.hcone.k_trl_bdd l hl) (by omega)
      fwd := fun i hi => by
        rw [hnv1] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · dsimp only [vs']
          rw [List.getElem?_set_ne (by omega : nv.toNat ≠ i),
            List.getElem?_set_ne (Ne.symm (hne_ov i hi'))]
          exact hsb.hcone.fwd i hi'
        · dsimp only [vs']
          rw [List.getElem?_set_self (by rw [hwk_len]; omega), Option.getD_some,
            List.getElem?_set_self (by rw [htm_len]; omega), Option.getD_some, hbv]
          exact ⟨hov, rfl⟩
      rev := fun v hv => by
        rw [hnv1]; dsimp only [vs']
        by_cases hvo : v = ov.toNat
        · subst hvo; right; refine ⟨nv.toNat, by omega, ?_, ?_⟩
          · rw [List.getElem?_set_self (by rw [hwk_len]; omega), Option.getD_some]
          · rw [List.getElem?_set_self (by rw [htm_len]; omega), Option.getD_some, hbv]
        · rw [List.getElem?_set_ne (Ne.symm hvo)]
          rcases hsb.hcone.rev v hv with hz | ⟨i, hi, hwi, hti⟩
          · exact Or.inl hz
          · exact Or.inr ⟨i, by omega,
              by rw [List.getElem?_set_ne (by omega)]; exact hwi, hti⟩ }
  refine ⟨hnv_cv, hnv1, ⟨hlen', coneRoEq_set_ws1_tmk hsb.hro _ _,
    coneGuOk_set_ws1_tmk hsb.hgu_sav _ _, hcone', ?_, ?_, by rw [hnv1]; have := hsb.hsav_le; omega,
    hsb.hscr, fun j hj => by
      dsimp only [vs']; rw [List.getElem?_set_ne (by have := hsb.hsav_le; omega)]
      exact hsb.hws j hj⟩,
    ?_⟩
  · dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hcv_ne_ov)]; exact hsb.htmk
  · dsimp only [vs']; rw [List.getElem?_set_ne (by omega)]; exact hsb.hwk
  · dsimp only [vs']
    rw [List.getElem?_set_self (by rw [hwk_len]; omega), Option.getD_some]

public theorem cone_pop_var_ok {F_cur : List (List Nat)} {h : FullHdr} {mvC : BitVec 32}
    {vs0 vs : ArrVals} {ws0 scr0 : List (BitVec 32)}
    {cv qi_l savedNv nv : BitVec 32} {nc : Nat}
    (hb : SweepHdrBounds h)
    (hsb : ConeSavedBase F_cur mvC h vs0 vs cv qi_l savedNv ws0 scr0 nv.toNat nc)
    (hsav_ge1 : 1 ≤ savedNv.toNat) (hsav_lt : savedNv.toNat < nv.toNat)
    (hqi_sav : qi_l.toNat < savedNv.toNat)
    (hbdd_s : KittenLitsBounded savedNv.toNat
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr0))
    (htrl_s : ∀ l ∈ kittenTrailLits
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr0), l < 2 * savedNv.toNat) :
    let nv' := nv - 1#32
    let vr := vs.work_stk1[nv'.toNat]?.getD 0#32
    let tmk' := vs.tarjan_mark.set vr.toNat 0#32
    let vs' : ArrVals := { vs with tarjan_mark := tmk' }
    nv'.toNat = nv.toNat - 1 ∧ vr.toNat < vs.tarjan_mark.length ∧
    ConeSavedBase F_cur mvC h vs0 vs' cv qi_l savedNv ws0 scr0 nv'.toNat nc := by
  intro nv' vr tmk' vs'
  have hmvC := hsb.hcone.mvC_leMax
  have hnv1 : nv'.toNat = nv.toNat - 1 := by dsimp only [nv']; bv_omega
  have hcv_le := hb.dense.cur_vars_le
  have htm_len := cone_len_tmk hsb.hlen
  have hfwd_last := hsb.hcone.fwd nv'.toNat (by omega)
  have hvr_bd : vr.toNat < vs.tarjan_mark.length := by
    rw [htm_len]; exact Nat.lt_of_lt_of_le hfwd_last.1 (by omega)
  have hmv_ub := (kittenMaxVars_pos_bounds (cap := h.scratch_cap.toNat)
    (by have := hsb.hcone.nv_ge1; have := hsb.hcone.nv_le_mvC; omega)).2.1
  have hne_vr : ∀ i < nv'.toNat, (vs.work_stk1[i]?.getD 0#32).toNat ≠ vr.toNat := fun i hi heq => by
    have hti := (hsb.hcone.fwd i (by omega)).2
    rw [heq, hfwd_last.2] at hti
    have htn := congrArg BitVec.toNat hti
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : nv'.toNat + 1 < 2 ^ 32)] at htn; omega
  have hvr_ne_cv : vr.toNat ≠ cv.toNat := by
    intro heq
    have hqi_lt : qi_l.toNat < nv'.toNat := by omega
    exact hne_vr qi_l.toNat hqi_lt (hsb.hwk.trans heq.symm)
  have hlen' : ArrLensOk h sweepConeArrs vs' :=
    cone_arrLens_set_ws1_tmk hsb.hlen rfl (by simp [tmk'])
  have hcone' : ConeInv F_cur mvC h vs' nv'.toNat nc :=
    { nv_ge1 := by rw [hnv1]; omega
      nv_le_mvC := by rw [hnv1]; have := hsb.hcone.nv_le_mvC; omega
      mvC_leMax := hmvC
      nv_le_cv := by rw [hnv1]; have := hsb.hcone.nv_le_cv; omega
      nc_le := hsb.hcone.nc_le
      scr_len := hsb.hcone.scr_len
      k_inv := by
        dsimp only [vs']
        exact cone_kInv_restrict_nv hsb.hcone.k_inv
          (by rw [hsb.hscr]; exact
            ⟨fun cid hc l hl => Nat.lt_of_lt_of_le (hbdd_s.1 cid hc l hl) (by omega),
            fun w hw => Nat.lt_of_lt_of_le (hbdd_s.2 w hw) (by omega)⟩)
          (fun l hl => by rw [hsb.hscr] at hl; exact Nat.lt_of_lt_of_le (htrl_s l hl) (by omega))
      k_sync := hsb.hcone.k_sync
      k_nv := hsb.hcone.k_nv
      k_lvl := hsb.hcone.k_lvl
      k_na := hsb.hcone.k_na
      k_bdd := by
        rw [hsb.hscr]; exact
          ⟨fun cid hc l hl => Nat.lt_of_lt_of_le (hbdd_s.1 cid hc l hl) (by omega),
          fun w hw => Nat.lt_of_lt_of_le (hbdd_s.2 w hw) (by omega)⟩
      k_trl_bdd := fun l hl => by
        rw [hsb.hscr] at hl; exact Nat.lt_of_lt_of_le (htrl_s l hl) (by omega)
      fwd := fun i hi => by
        dsimp only [vs']
        have hti := hsb.hcone.fwd i (by omega)
        rw [List.getElem?_set_ne (Ne.symm (hne_vr i hi))]; exact hti
      rev := fun v hv => by
        dsimp only [vs']
        by_cases hvv : v = vr.toNat
        · subst hvv; left; rw [List.getElem?_set_self hvr_bd, Option.getD_some]
        · rw [List.getElem?_set_ne (Ne.symm hvv)]
          rcases hsb.hcone.rev v hv with hz | ⟨i, hi, hwi, hti⟩
          · exact Or.inl hz
          · right
            have hne_i : i ≠ nv'.toNat := fun heq => by subst heq; exact hvv hwi.symm
            exact ⟨i, by omega, hwi, hti⟩ }
  refine ⟨hnv1, hvr_bd, hlen', coneRoEq_set_ws1_tmk hsb.hro _ _,
    coneGuOk_set_ws1_tmk hsb.hgu_sav _ _, hcone', ?_, hsb.hwk, by omega, hsb.hscr, hsb.hws⟩
  dsimp only [vs']; rw [List.getElem?_set_ne hvr_ne_cv]; exact hsb.htmk

public theorem cone_addCl_gu_ok {h : FullHdr} {vs0 vs : ArrVals}
    {savedNv nv sz : BitVec 32} {gu' scr' : List (BitVec 32)}
    (hsav_le : savedNv.toNat ≤ nv.toNat)
    (hgu_sav : ConeGuOk h vs0 savedNv.toNat vs)
    (hnew_in_tmp : savedNv.toNat < nv.toNat →
      ∃ i < sz.toNat, (vs.tmp_lits[i]?.getD 0#32).toNat / 2 + 1 = nv.toNat)
    (hgu_len' : gu'.length = 64)
    (hgu_other : ∀ i < 64, i ≠ swpGuHwm → gu'[i]? = vs.glue_used[i]?)
    (hclean' : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu'[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'))
    (hhw_mon :
      (vs.glue_used[swpGuHwm]? = some 0xFFFFFFFF#32 ∧ gu'[swpGuHwm]? = some 0xFFFFFFFF#32) ∨
      (vs.glue_used[swpGuHwm]? ≠ some 0xFFFFFFFF#32 ∧ gu'[swpGuHwm]? ≠ some 0xFFFFFFFF#32 ∧
       (vs.glue_used[swpGuHwm]?.getD 0#32).toNat ≤ (gu'[swpGuHwm]?.getD 0#32).toNat ∧
       (gu'[swpGuHwm]?.getD 0#32).toNat ≤
         (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v.toNat ∧
       ∀ i < sz.toNat,
         (vs.tmp_lits[i]?.getD 0#32).toNat / 2 + 1 ≤ (gu'[swpGuHwm]?.getD 0#32).toNat)) :
    let vs' : ArrVals := { vs with glue_used := gu', scratch_buf := scr' }
    ConeGuOk h vs0 savedNv.toNat vs' ∧ ConeGuOk h vs0 nv.toNat vs' := by
  intro vs'
  have hoth : ∀ i < 64, i ≠ swpGuHwm → vs'.glue_used[i]? = vs0.glue_used[i]? := fun i hi h33 =>
    (hgu_other i hi h33).trans (hgu_sav.gu_other i hi h33)
  have hge_sav : 2 ≤ savedNv.toNat →
      vs'.glue_used[swpGuHwm]? = some 0xFFFFFFFF#32 ∨
      savedNv.toNat ≤ (vs'.glue_used[swpGuHwm]?.getD 0#32).toNat := by
    intro h2
    rcases hgu_sav.hwm_ge h2 with hff | hle
    · rcases hhw_mon with ⟨_, hff'⟩ | ⟨hne, _⟩
      · exact Or.inl hff'
      · exact absurd hff hne
    · rcases hhw_mon with ⟨_, hff'⟩ | ⟨_, _, hmon, _⟩
      · exact Or.inl hff'
      · exact Or.inr (Nat.le_trans hle hmon)
  refine ⟨⟨hgu_len', hoth, hclean', hge_sav⟩, ⟨hgu_len', hoth, hclean', fun h2 => ?_⟩⟩
  rcases Nat.lt_or_eq_of_le hsav_le with hlt | heq
  · obtain ⟨i, hi, hid⟩ := hnew_in_tmp hlt
    rcases hhw_mon with ⟨_, hff'⟩ | ⟨_, _, _, _, hxs⟩
    · exact Or.inl hff'
    · exact Or.inr (by rw [← hid]; exact hxs i hi)
  · rw [← heq]; exact hge_sav (by omega)

public theorem cone_addCl_post_step {F_cur : List (List Nat)} {h : FullHdr}
    {mvC savedNv nv nc sz : BitVec 32} {vs0 vs : ArrVals}
    {cv qi_l : BitVec 32} {ok : Bool} {gu' scr' : List (BitVec 32)}
    (_hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hlen : ArrLensOk h sweepConeArrs vs) (hro : ConeRoEq vs0 vs)
    (hsav_le : savedNv.toNat ≤ nv.toNat) (hgu_sav : ConeGuOk h vs0 savedNv.toNat vs)
    (hnew_in_tmp : savedNv.toNat < nv.toNat →
      ∃ i < sz.toNat, (vs.tmp_lits[i]?.getD 0#32).toNat / 2 + 1 = nv.toNat)
    (hcone : ConeInv F_cur mvC h vs nv.toNat nc.toNat)
    (_htmk : vs.tarjan_mark[cv.toNat]?.getD 0#32 = BitVec.ofNat 32 (qi_l.toNat + 1))
    (_hwk : (vs.work_stk1[qi_l.toNat]?.getD 0#32).toNat = cv.toNat)
    (hnc : nc.toNat < 3 * kittenMaxVars h.scratch_cap.toNat)
    (hlts : ∀ j < sz.toNat, (vs.tmp_lits[j]?.getD 0#32).toNat < 2 * nv.toNat)
    (hpost : KittenAddClauseFullPost (ConeModelSet F_cur vs.work_stk1 nv.toNat) h.scratch_cap
      vs.glue_used vs.scratch_buf vs.tmp_lits gu' scr' sz ok) :
    let vs' : ArrVals := { vs with glue_used := gu', scratch_buf := scr' }
    ArrLensOk h sweepConeArrs vs' ∧ ConeRoEq vs0 vs' ∧
    ConeGuOk h vs0 savedNv.toNat vs' ∧ (ok = true → ConeGuOk h vs0 nv.toNat vs') ∧
    ConeInv F_cur mvC h vs' nv.toNat (if ok then nc + 1#32 else nc).toNat ∧
    vs'.tarjan_mark = vs.tarjan_mark ∧ vs'.work_stk1 = vs.work_stk1 := by
  intro vs'
  have hmv_ub := (kittenMaxVars_bounds hmin).2.1
  have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := by bv_omega
  have hgu0_len := cone_len_gu hlen
  have hsc0_len := cone_len_scr hlen
  have hlen' : ArrLensOk h sweepConeArrs vs' :=
    cone_arrLens_set_gu_scr hlen (hpost.gu_len.trans hgu0_len.symm)
      (hpost.scr_len.trans hsc0_len.symm)
  obtain ⟨hgu_sav', hgu_nv'⟩ := cone_addCl_gu_ok hsav_le hgu_sav hnew_in_tmp hpost.gu_len
    hpost.gu_other hpost.hwmClean hpost.hwm_mono
  have ⟨hbdd_nv, htrl_nv⟩ := hpost.lits_bounded nv.toNat hlts hcone.k_bdd hcone.k_trl_bdd
  refine ⟨hlen', coneRoEq_set_gu_scr hro _ _, hgu_sav', ?_, ?_, rfl, rfl⟩
  · intro hok; exact hgu_nv'
  · cases ok
    · exact
        { nv_ge1 := hcone.nv_ge1, nv_le_mvC := hcone.nv_le_mvC, mvC_leMax := hcone.mvC_leMax
          nv_le_cv := hcone.nv_le_cv, nc_le := hcone.nc_le, scr_len := hpost.scr_len
          k_inv := hpost.inv, k_sync := hpost.sync, k_nv := hpost.nv_eq.trans hcone.k_nv
          k_lvl := hpost.lvl_zero, k_na := hpost.nassump_eq.trans hcone.k_na
          k_bdd := hbdd_nv, k_trl_bdd := htrl_nv, fwd := hcone.fwd, rev := hcone.rev }
    · exact
        { nv_ge1 := hcone.nv_ge1, nv_le_mvC := hcone.nv_le_mvC, mvC_leMax := hcone.mvC_leMax
          nv_le_cv := hcone.nv_le_cv, nc_le := by simp only [↓reduceIte, hnc1]; omega
          scr_len := hpost.scr_len, k_inv := hpost.inv, k_sync := hpost.sync
          k_nv := hpost.nv_eq.trans hcone.k_nv, k_lvl := hpost.lvl_zero
          k_na := hpost.nassump_eq.trans hcone.k_na, k_bdd := hbdd_nv, k_trl_bdd := htrl_nv
          fwd := hcone.fwd, rev := hcone.rev }

/-! ## 2. Shared Cone Sub-Block C0 Expressions & FrameCalc WP Lemmas -/

public theorem cone_call_add_clause_wp {Γ : Env}
    (hAddCl : Γ.Has "kitten_add_clause" sweepKittenAddClauseSpec)
    {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64}
    {mvC savedNv nv nc sz : BitVec 32} {aSz : Arg Val i32}
    {vs0 vs : ArrVals} {cv qi_l : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (haSz : aSz.val = sz) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hb : SweepHdrBounds h) (hlen : ArrLensOk h sweepConeArrs vs) (hro : ConeRoEq vs0 vs)
    (hsav_le : savedNv.toNat ≤ nv.toNat) (hgu_sav : ConeGuOk h vs0 savedNv.toNat vs)
    (hnew_in_tmp : savedNv.toNat < nv.toNat →
      ∃ i < sz.toNat, (vs.tmp_lits[i]?.getD 0#32).toNat / 2 + 1 = nv.toNat)
    (hcone : ConeInv F_cur mvC h vs nv.toNat nc.toNat)
    (htmk : vs.tarjan_mark[cv.toNat]?.getD 0#32 = BitVec.ofNat 32 (qi_l.toNat + 1))
    (hwk : (vs.work_stk1[qi_l.toNat]?.getD 0#32).toNat = cv.toNat)
    (hnc : nc.toNat < 3 * kittenMaxVars h.scratch_cap.toNat)
    (hsz28 : sz.toNat < 2 ^ 28) (hsz_tmp : sz.toNat ≤ vs.tmp_lits.length)
    (hlts : ∀ j < sz.toNat, (vs.tmp_lits[j]?.getD 0#32).toNat < 2 * nv.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((vs.tmp_lits.take sz.toNat).map (fun x => coneLift vs.work_stk1 x.toNat))))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hCont : ∀ (ok : Bool) (vs' : ArrVals) (m' : Mem 64),
      ArrLensOk h sweepConeArrs vs' → ConeRoEq vs0 vs' →
      ConeGuOk h vs0 savedNv.toNat vs' →
      (ok = true → ConeGuOk h vs0 nv.toNat vs') →
      ConeInv F_cur mvC h vs' nv.toNat (if ok then nc + 1#32 else nc).toNat →
      (ok = false →
        kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs'.scratch_buf =
          kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf) →
      vs'.tarjan_mark = vs.tarjan_mark → vs'.work_stk1 = vs.work_stk1 →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) (bs := [.bool]) "kitten_add_clause"
      (Arg.var hp, Arg.var h.tmp_lits, aSz, ()) k) m := by
  have hgu_len := cone_len_gu hlen
  have hL : (kittenLayoutOfCap h.scratch_cap.toNat).Valid :=
    kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr : (kittenLayoutOfCap h.scratch_cap.toNat).scrLen = h.scratch_cap.toNat :=
    kittenLayoutOfCap_scrLen hmin
  have _hknv : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv =
      mvC := hcone.k_nv
  have _hnv_le_mv : nv.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat := by
    rw [_hknv]; exact hcone.nv_le_mvC
  have hlt_ks : ∀ i < sz.toNat, (vs.tmp_lits[i]?.getD 0#32).toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat :=
    fun i hi => Nat.lt_of_lt_of_le (hlts i hi) (by omega)
  have hent_ks : kittenSemEntails (ConeModelSet F_cur vs.work_stk1 nv.toNat)
      ((vs.tmp_lits.take sz.toNat).map BitVec.toNat) :=
    cone_semEntails_coneLift (xs := vs.tmp_lits.take sz.toNat) (ws := vs.work_stk1)
      (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have hj_lt : j < sz.toNat := by simp only [List.length_take] at hj; omega
        rw [List.getElem_take]
        have h1 := hlts j hj_lt
        rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1)
      (by
        simpa only [List.map_map] using hent)
  rw [cone_arrSet_carve_addCl h vs] at hm
  c0_hcall hAddCl
  refine ⟨h, ConeModelSet F_cur vs.work_stk1 nv.toNat, vs.glue_used, vs.scratch_buf,
    vs.tmp_lits,
    ArrSet h [.values, .flags, .watch_vec, .arena, .watch_stk, .work_stk1, .tarjan_mark] vs ⋆ R,
    hmin, hb.scratch_cap_lt, hgu_len, hcone.scr_len, hcone.k_inv, hcone.k_sync, hcone.k_lvl,
    (haSz ▸ hsz_tmp), (haSz ▸ hsz28), (haSz ▸ hlt_ks), (haSz ▸ hent_ks), hgu_sav.hwm_clean, ?_, ?_⟩
  · exact sep_cast hm (by ac_rfl)
  · intro ok gu' scr' m' hpost hm'
    let vs' : ArrVals := { vs with glue_used := gu', scratch_buf := scr' }
    have hro_rest :
        ArrSet h [.values, .flags, .watch_vec, .arena, .watch_stk, .work_stk1, .tarjan_mark]
          vs' =
        ArrSet h [.values, .flags, .watch_vec, .arena, .watch_stk, .work_stk1, .tarjan_mark]
          vs :=
      ArrSet.congr_vals fun a ha => by
        cases a <;> first | exact absurd ha (by decide) | rfl
    have hm'' : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' := by
      rw [cone_arrSet_carve_addCl h vs', hro_rest]
      exact sep_cast hm' (by ac_rfl)
    obtain ⟨hlen', hro', hgu_sav', hgu_nv', hcone', htmk', hws'⟩ :=
      cone_addCl_post_step hb hmin hlen hro hsav_le hgu_sav hnew_in_tmp hcone htmk hwk hnc
        hlts (by simpa only [haSz] using hpost)
    exact hCont ok vs' m' hlen' hro' hgu_sav' hgu_nv' hcone'
      (fun hok => by dsimp only [vs']; exact hpost.false_eq hok) htmk' hws' hm''

@[expose] public def coneRollbackLoopExpr (pWs pTmk : Val i64) (aSavedNv aNv : Arg Val i32)
    (k_done : Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js => Blocks.cons
      (fun p : Tup Val [i32] =>
        Expr.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (Arg.var p.fst, aSavedNv, ())) fun pc =>
        Expr.jnz (Arg.var pc.fst)
          (Expr.let_ (Op.mk (.sub i32) (Arg.var p.fst, Arg.imm 1, ())) fun pnv1 =>
           Expr.let_ (Op.mk (.zext 32 64) (Arg.var pnv1.fst, ())) fun pz1 =>
           Expr.let_ (Op.mk (.mul i64) (Arg.var pz1.fst, Arg.imm 4, ())) fun pm1 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var pWs, Arg.var pm1.fst, ())) fun pws =>
           Expr.load i32 (Arg.var pws.fst) fun ld =>
           Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun pz2 =>
           Expr.let_ (Op.mk (.mul i64) (Arg.var pz2.fst, Arg.imm 4, ())) fun pm2 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var pTmk, Arg.var pm2.fst, ())) fun pt =>
           Expr.store (t := i32) (Arg.imm 0) (Arg.var pt.fst)
             (Expr.jump Js.fst (Arg.var pnv1.fst, ())))
          (k_done p.fst))
      Blocks.nil)
    fun Js => Expr.jump Js.fst (aNv, ())

public theorem cone_rollback_loop_wp {Γ : Env}
    {F_cur : List (List Nat)} {h : FullHdr} {mvC : BitVec 32} {hp64 : BitVec 64}
    {vs0 vs_i : ArrVals} {ws0 scr0 : List (BitVec 32)}
    {cv qi_l savedNv nv0 : BitVec 32} {aSavedNv aNv : Arg Val i32} {nc_w : Nat}
    {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_done : Val i32 → Expr Val Cont [i64]}
    (hsav_eq : aSavedNv.val = savedNv) (hanv : aNv.val = nv0)
    (hb : SweepHdrBounds h) (hqi_sav : qi_l.toNat < savedNv.toNat)
    (hsav_ge1 : 1 ≤ savedNv.toNat)
    (hsb0 : ConeSavedBase F_cur mvC h vs0 vs_i cv qi_l savedNv ws0 scr0 nv0.toNat nc_w)
    (hbdd_s : KittenLitsBounded savedNv.toNat
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr0))
    (htrl_s : ∀ l ∈ kittenTrailLits
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr0), l < 2 * savedNv.toNat)
    (hm0 : (Eq (h.At hp64) ⋆ ArrSet h sweepConeArrs vs_i ⋆ R) m0)
    (hDone : ∀ (vs' : ArrVals) (m' : Mem 64),
      ConeSavedBase F_cur mvC h vs0 vs' cv qi_l savedNv ws0 scr0 savedNv.toNat nc_w →
      (Eq (h.At hp64) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_done savedNv) m') :
    wp Γ Q X (coneRollbackLoopExpr h.work_stk1 h.tarjan_mark aSavedNv aNv k_done) m0 := by
  unfold coneRollbackLoopExpr
  refine wp_loop_inv (ts := [i32])
    (fun (nv_r, ()) mr => savedNv.toNat ≤ nv_r.toNat ∧ nv_r.toNat ≤ nv0.toNat ∧
      ∃ vs_r : ArrVals,
        ConeSavedBase F_cur mvC h vs0 vs_r cv qi_l savedNv ws0 scr0 nv_r.toNat nc_w ∧
        (Eq (h.At hp64) ⋆ ArrSet h sweepConeArrs vs_r ⋆ R) mr)
    (fun (nv_r, ()) _ => nv_r.toNat - savedNv.toNat) ?_ ?_
  · intro Jl hJl
    sym =>
      fsteps_nogrp
      ftactic =>
        rw [hanv]
        exact ⟨hsb0.hsav_le, le_refl _, vs_i, hsb0, hm0⟩
  · rintro Jl ⟨nv_r, ⟨⟩⟩ mr ⟨hsav_le_r, hle_nv0, vs_r, hsb_r, hmr⟩ ih
    clear hm0
    have hcarve := ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs_r)
      [.work_stk1, .tarjan_mark] (by decide) sweepConeArrs_nodup (by decide)
    rw [hcarve] at hmr
    simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hmr
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsav_lt : savedNv.toNat < nv_r.toNat := by
            have hlt : aSavedNv.val.toNat < nv_r.toNat := ‹_›
            rwa [hsav_eq] at hlt
          obtain ⟨hnv1, hvr_bd, hsb'⟩ := cone_pop_var_ok hb hsb_r hsav_ge1 hsav_lt hqi_sav
            hbdd_s htrl_s
          have hws_len := cone_len_ws1 hsb_r.hlen
          have htm_len := cone_len_tmk hsb_r.hlen
          have hmv_ub := (kittenMaxVars_pos_bounds (cap := h.scratch_cap.toNat)
            (by have := hsb_r.hcone.nv_ge1; have := hsb_r.hcone.nv_le_mvC
                have := hsb_r.hcone.mvC_leMax; omega)).2.1
          have hnv1_lt : (nv_r - 1#32).toNat < vs_r.work_stk1.length := by
            rw [hws_len, hnv1]; have := hsb_r.hcone.nv_ge1; have := hsb_r.hcone.nv_le_cv
            have := hb.dense.cur_vars_le; omega
          have hidx_ws : (BitVec.setWidth 64 (nv_r - 1#32)).toNat < vs_r.work_stk1.length := by
            simpa only [bv_c0_zext32_64] using hnv1_lt
          have hvr_c0 :
              (BitVec.setWidth 64 (vs_r.work_stk1[(nv_r - 1#32).toNat]'hnv1_lt)).toNat <
                vs_r.tarjan_mark.length := by
            rw [bv_c0_zext32_64, ← Option.getD_some (b := 0#32)
                (a := vs_r.work_stk1[(nv_r - 1#32).toNat]'hnv1_lt),
              ← List.getElem?_eq_getElem hnv1_lt]
            exact hvr_bd
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hnv1' : (nv_r - 1 : BitVec 32).toNat = nv_r.toNat - 1 := hnv1
                rw [hnv1']; omega
            · ftactic =>
                rename_i m_st pk hpk hpk_len hm_st
                let vs' : ArrVals :=
                  { vs_r with
                    tarjan_mark := vs_r.tarjan_mark.set
                      (vs_r.work_stk1[(nv_r - 1#32).toNat]?.getD 0#32).toNat 0#32 }
                have hm' : (Eq (h.At hp64) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m_st := by
                  have hrest :
                      ArrSet h (sweepConeArrs.filter (· ∉ [.work_stk1, .tarjan_mark])) vs' =
                      ArrSet h (sweepConeArrs.filter (· ∉ [.work_stk1, .tarjan_mark])) vs_r :=
                    ArrSet.congr_vals fun a ha => by
                      cases a <;> first | exact absurd ha (by decide) | rfl
                  have hpk_eq : pk = vs'.tarjan_mark := by
                    rw [hpk]; dsimp only [vs']
                    rw [List.getElem?_eq_getElem hnv1_lt, Option.getD_some,
                      cone_getElem_congr hnv1.symm (by rw [← hnv1]; exact hnv1_lt) hnv1_lt]
                  rw [ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs')
                      [.work_stk1, .tarjan_mark] (by decide) sweepConeArrs_nodup (by decide),
                    hrest]
                  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
                  rw [← hpk_eq]
                  exact sep_cast hm_st (by ac_rfl)
                have hnv1' : (nv_r - 1 : BitVec 32).toNat = nv_r.toNat - 1 := hnv1
                exact ⟨by rw [hnv1']; omega, by rw [hnv1']; omega, vs',
                  (by simpa only [show (nv_r - 1 : BitVec 32) = nv_r - 1#32 from rfl] using hsb'),
                  hm'⟩
      · ftactic =>
          have hge : ¬ savedNv.toNat < nv_r.toNat := by
            have hnh : ¬ aSavedNv.val.toNat < nv_r.toNat := ‹_›
            rwa [hsav_eq] at hnh
          have hnv_eq : nv_r = savedNv := BitVec.eq_of_toNat_eq (by omega)
          have hnv_to : nv_r.toNat = savedNv.toNat := congrArg BitVec.toNat hnv_eq
          have hmr' : (Eq (h.At hp64) ⋆ ArrSet h sweepConeArrs vs_r ⋆ R) mr := by
            rw [hcarve]
            simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
            exact hmr
          change wp Γ Q X (k_done nv_r) mr
          rw [hnv_eq]
          exact hDone vs_r mr (hnv_to ▸ hsb_r) hmr'

private theorem cone_kPtr_add24 {L : KittenLayout} (hL : L.Valid) (pScr : BitVec 64) :
    L.kPtr pScr + 24#64 = pScr + BitVec.ofNat 64 (4 * (L.k6Base + 6)) := by
  have := kittenLayout_scr_lt hL
  unfold KittenLayout.kPtr dimacsBound KittenLayout.scrLen KittenLayout.k6Base
    KittenLayout.k6Fixed at *
  bv_omega

@[expose] public def coneBinUnitCallExpr (pHdr pTmp pK : Val i64)
    (aMapC aPol aNc : Arg Val i32) (aLim : Arg Val .bool)
    (k_done : Val i32 → Val .bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun p0 =>
  Expr.let_ (Op.mk (.mul i64) (Arg.var p0.fst, Arg.imm 4, ())) fun p1 =>
  Expr.let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var p1.fst, ())) fun pAddr =>
  Expr.let_ (Op.mk (.shl i32) (aMapC, Arg.imm 1, ())) fun pSh =>
  Expr.let_ (Op.mk (.or i32) (Arg.var pSh.fst, aPol, ())) fun pLit =>
  Expr.store (Arg.var pLit.fst) (Arg.var pAddr.fst)
    (Expr.group (fun _ => Blocks.cons
        (fun p : Tup Val [i32, .bool] => k_done p.fst p.snd.fst) Blocks.nil) fun Js =>
      Expr.call (as := [i64, i64, i32]) (bs := [.bool]) "kitten_add_clause"
        (Arg.var pHdr, Arg.var pTmp, Arg.imm 1, ()) fun pOk =>
      Expr.jnz (Arg.var pOk.fst)
        (Expr.let_ (Op.mk (.add i32) (aNc, Arg.imm 1, ())) fun pNc1 =>
          Expr.group (fun _ => Blocks.cons (fun pL : Tup Val [.bool] =>
            Expr.jump Js.fst (Arg.var pNc1.fst, Arg.var pL.fst, ())) Blocks.nil) fun Js2 =>
          Expr.let_ (Op.mk (.zext 32 64) (Arg.imm 6, ())) fun p6 =>
          Expr.let_ (Op.mk (.mul i64) (Arg.var p6.fst, Arg.imm 4, ())) fun p24 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pK, Arg.var p24.fst, ())) fun pK6 =>
          Expr.load i32 (Arg.var pK6.fst) fun ld =>
          Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun pNe =>
          Expr.jnz (Arg.var pNe.fst)
            (Expr.jump Js2.fst (Arg.imm true, ()))
            (Expr.jump Js2.fst (aLim, ())))
        (Expr.jump Js.fst (aNc, Arg.imm true, ())))

public theorem cone_bin_unit_call_wp {Γ : Env}
    (hAddCl : Γ.Has "kitten_add_clause" sweepKittenAddClauseSpec)
    {F_cur : List (List Nat)} {h : FullHdr} {hp pK : BitVec 64}
    {vs0 vs : ArrVals} {mvC cv qi_l nv nc mapC pol : BitVec 32}
    {aMapC aPol aNc : Arg Val i32} {lim : Bool} {aLim : Arg Val .bool}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_done : Val i32 → Val .bool → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hpK : pK = (kittenLayoutOfCap h.scratch_cap.toNat).kPtr h.scratch_buf)
    (ham : aMapC.val = mapC) (hap : aPol.val = pol) (hanc : aNc.val = nc) (halim : aLim.val = lim)
    (hsb : ConeBase F_cur mvC h vs0 vs cv qi_l nv.toNat nc.toNat)
    (hlim0 : lim = false) (hnc_lt : nc.toNat < 3 * kittenMaxVars h.scratch_cap.toNat)
    (hpol : pol = 0#32 ∨ pol = 1#32) (hmap_lt : mapC.toNat < nv.toNat)
    (hmap_cv : (vs.work_stk1[mapC.toNat]?.getD 0#32).toNat = cv.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * cv.toNat + pol.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hCont : ∀ (nc' : BitVec 32) (lim' : Bool) (vs' : ArrVals) (m' : Mem 64),
      nc'.toNat ≤ 3 * kittenMaxVars h.scratch_cap.toNat → nc.toNat ≤ nc'.toNat →
      (lim' = false → nc'.toNat = nc.toNat + 1 ∧
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
          vs'.scratch_buf).incons = 0#32) →
      ConeBase F_cur mvC h vs0 vs' cv qi_l nv.toNat nc'.toNat →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_done nc' lim') m') :
    wp Γ Q X (coneBinUnitCallExpr hp h.tmp_lits pK aMapC aPol aNc aLim k_done) m := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin
  have hmv_ub := (kittenMaxVars_bounds hmin).2.1
  have hmvC := hsb.hcone.mvC_leMax
  have hnv_mvC := hsb.hcone.nv_le_mvC
  have hnv_cv := hsb.hcone.nv_le_cv
  have hcv_le := hb.dense.cur_vars_le
  have htmp_len := cone_len_tmp hsb.hlen
  have h0_lt : 0 < vs.tmp_lits.length := by rw [htmp_len]; have := hsb.hcone.nv_ge1; omega
  have hpol_lt : pol.toNat < 2 := by rcases hpol with rfl | rfl <;> decide
  let lit32 : BitVec 32 := (mapC <<< 1) ||| pol
  have hlit32_to : lit32.toNat = 2 * mapC.toNat + pol.toNat := by
    dsimp only [lit32]
    exact cone_bv32_shl1_or_pol mapC pol (by omega) hpol_lt
  let vs0_t : ArrVals := { vs with tmp_lits := vs.tmp_lits.set 0 lit32 }
  obtain ⟨hlen_t, hlts_t, hent_t⟩ := cone_bin_unit_tmp_prep hsb.hlen (by omega) hmap_lt
    (by omega) hpol_lt hlit32_to (by rw [hmap_cv]) hent
  have h1_le_t : 1 ≤ vs0_t.tmp_lits.length := by
    rw [cone_len_tmp hlen_t]; have := hsb.hcone.nv_ge1; omega
  have hro_t : ConeRoEq vs0 vs0_t := coneRoEq_set_tmp hsb.hro _
  have hgu_t : ConeGuOk h vs0 nv.toNat vs0_t := coneGuOk_set_tmp hsb.hgu _
  have hcone_t : ConeInv F_cur mvC h vs0_t nv.toNat nc.toNat := coneInv_set_tmp hsb.hcone _
  rw [ArrSet.extract (a := .tmp_lits) (by decide : .tmp_lits ∈ sweepConeArrs)] at hm
  dsimp only [arrAtom] at hm
  unfold coneBinUnitCallExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_t pk_t hpk_t hpk_len hm_raw
      have hm_t : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs0_t ⋆ R) m_t := by
        have hrest :
            ArrSet h (sweepConeArrs.erase .tmp_lits) vs0_t =
            ArrSet h (sweepConeArrs.erase .tmp_lits) vs :=
          ArrSet.congr_vals fun a ha => by
            cases a <;> first | exact absurd ha (by decide) | rfl
        have hpk_eq : pk_t = vs0_t.tmp_lits := by
          rw [hpk_t, ham, hap]
        rw [ArrSet.extract (h := h) (a := .tmp_lits) (by decide : .tmp_lits ∈ sweepConeArrs),
          hrest]
        simp only [arrAtom, ← hpk_eq]
        exact sep_cast hm_raw (by ac_rfl)
      refine wp_join_group (ts := [i32, .bool])
        (fun (nc', lim', ()) m' => nc'.toNat ≤ 3 * kittenMaxVars h.scratch_cap.toNat ∧
          nc.toNat ≤ nc'.toNat ∧
          (lim' = false → nc'.toNat = nc.toNat + 1 ∧
            ∃ vs' : ArrVals,
              (kittenStateOfScratch L vs'.scratch_buf).incons = 0#32 ∧
              ConeBase F_cur mvC h vs0 vs' cv qi_l nv.toNat nc'.toNat ∧
              (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m') ∧
          (lim' = true → ∃ vs' : ArrVals,
            ConeBase F_cur mvC h vs0 vs' cv qi_l nv.toNat nc'.toNat ∧
            (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m'))
        ?_ ?_
      · rintro _ ⟨nc', lim', ⟨⟩⟩ m' ⟨hle_mo, hle_nc, hlf, hlt⟩
        cases lim'
        · obtain ⟨hnc1, vs', hinc0, hsb', hm'⟩ := hlf rfl
          exact hCont nc' false vs' m' hle_mo hle_nc (fun _ => ⟨hnc1, hinc0⟩) hsb' hm'
        · obtain ⟨vs', hsb', hm'⟩ := hlt rfl
          exact hCont nc' true vs' m' hle_mo hle_nc (fun h => absurd h (by decide)) hsb' hm'
      · intro Js hJs
        refine cone_call_add_clause_wp hAddCl (aSz := Arg.imm 1) (sz := 1#32) rfl hmin hb
          hlen_t hro_t (Nat.le_refl _) hgu_t (fun h => absurd h (Nat.lt_irrefl _)) hcone_t
          hsb.htmk hsb.hwk hnc_lt (by decide) h1_le_t hlts_t hent_t hm_t ?_
        intro ok vs1 m1 hlen1 hro1 hgu1 hgu_nv1 hcone1 _ htmk1 hws1 hm1
        have hsb1 : ConeBase F_cur mvC h vs0 vs1 cv qi_l nv.toNat
            (if ok then nc + 1#32 else nc).toNat :=
          ⟨hlen1, hro1, (by cases ok; exact hgu1; exact hgu_nv1 rfl), hcone1,
            by rw [htmk1]; exact hsb.htmk, by rw [hws1]; exact hsb.hwk⟩
        cases ok
        · have hsb1' : ConeBase F_cur mvC h vs0 vs1 cv qi_l nv.toNat nc.toNat := by
            simpa only [Bool.false_eq_true, ↓reduceIte] using hsb1
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [hanc]
              exact ⟨by omega, le_refl _, fun h => absurd h (by decide),
                fun _ => ⟨vs1, hsb1', hm1⟩⟩
        · have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := by bv_omega
          have hnc1_le : (nc + 1#32).toNat ≤ 3 * kittenMaxVars h.scratch_cap.toNat := by omega
          have hnc_mono : nc.toNat ≤ (nc + 1#32).toNat := by omega
          have hsb1' : ConeBase F_cur mvC h vs0 vs1 cv qi_l nv.toNat (nc + 1#32).toNat := by
            simpa only [↓reduceIte] using hsb1
          have hscr1_L : vs1.scratch_buf.length = L.scrLen := hcone1.scr_len.trans hL_scr.symm
          obtain ⟨hb6, h6_eq⟩ := cone_scr_get_hdr hL hscr1_L (idx := 6) (by decide)
          have hk6_addr : pK + 24#64 = h.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + 6)) :=
            hpK ▸ cone_kPtr_add24 hL h.scratch_buf
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [.bool])
                (fun (lim', ()) mJ => mJ = m1 ∧
                  (lim' = false → (kittenStateOfScratch L vs1.scratch_buf).incons = 0#32))
                ?_ ?_
              · rintro _ ⟨lim', ⟨⟩⟩ mJ ⟨hmJ, hinc0⟩
                subst hmJ
                cases lim'
                · sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [hanc]
                      exact ⟨hnc1_le, hnc_mono, fun _ => ⟨hnc1, vs1, hinc0 rfl, hsb1', hm1⟩,
                        fun h => absurd h (by decide)⟩
                · sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [hanc]
                      exact ⟨hnc1_le, hnc_mono, fun h => absurd h (by decide),
                        fun _ => ⟨vs1, hsb1', hm1⟩⟩
              · intro Js2 hJs2
                have hm1_ex := hm1
                rw [ArrSet.extract (a := .scratch_buf)
                  (by decide : .scratch_buf ∈ sweepConeArrs)] at hm1_ex
                dsimp only [arrAtom] at hm1_ex
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    dsimp only
                    rw [show (BitVec.ofNat 64 6 * 4 : BitVec 64) = 24#64 from rfl, hk6_addr]
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨rfl, fun h => absurd h (by decide)⟩
                      · ftactic =>
                          have hz : vs1.scratch_buf[L.k6Base + 6]'hb6 = 0#32 := by assumption
                          have hinc_bv :
                              (kittenStateOfScratch L vs1.scratch_buf).incons = 0#32 := by
                            have h6' : (vs1.scratch_buf.drop L.k6Base)[6]?.getD 0#32 = 0#32 := by
                              rw [← h6_eq, hz]
                            unfold kittenStateOfScratch KittenState.ofSlab KittenState.ofSlabAt
                            simp only [h6']
                          rw [halim, hlim0]
                          exact ⟨rfl, fun _ => hinc_bv⟩

@[expose] public def coneAddClauseBlockExpr (pHdr pTmp pK pWs pTmk : Val i64)
    (aSz aSavedNv aNv aNc aMvC : Arg Val i32) (aLim : Arg Val .bool)
    (k_done : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group
    (fun _ => Blocks.cons
      (fun p : Tup Val [i32, i32, .bool] => k_done p.fst p.snd.fst p.snd.snd.fst)
      Blocks.nil)
    fun Js =>
      Expr.call (as := [i64, i64, i32]) (bs := [.bool]) "kitten_add_clause"
        (Arg.var pHdr, Arg.var pTmp, aSz, ()) fun pok =>
      Expr.jnz (Arg.var pok.fst)
        (Expr.let_ (Op.mk (.add i32) (aNc, Arg.imm 1, ())) fun pnc1 =>
          Expr.group
            (fun _ => Blocks.cons
              (fun pl : Tup Val [.bool] =>
                Expr.jump Js.fst (aNv, Arg.var pnc1.fst, Arg.var pl.fst, ()))
              Blocks.nil)
            fun Js2 =>
              Expr.let_ (Op.mk (.zext 32 64) (Arg.imm 6, ())) fun p6 =>
              Expr.let_ (Op.mk (.mul i64) (Arg.var p6.fst, Arg.imm 4, ())) fun p24 =>
              Expr.let_ (Op.mk (.add i64) (Arg.var pK, Arg.var p24.fst, ())) fun pk6 =>
              Expr.load i32 (Arg.var pk6.fst) fun ld =>
              Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun pne =>
              Expr.jnz (Arg.var pne.fst)
                (Expr.jump Js2.fst (Arg.imm true, ()))
                (Expr.let_ (Op.mk (.cmp .uge i32 .bool rfl) (aNv, aMvC, ())) fun puge =>
                  Expr.jnz (Arg.var puge.fst)
                    (Expr.jump Js2.fst (Arg.imm true, ()))
                    (Expr.jump Js2.fst (aLim, ()))))
        (coneRollbackLoopExpr pWs pTmk aSavedNv aNv fun nvr =>
          Expr.jump Js.fst (Arg.var nvr, aNc, Arg.imm true, ()))

public theorem cone_add_clause_block_wp {Γ : Env}
    (hAddCl : Γ.Has "kitten_add_clause" sweepKittenAddClauseSpec)
    {F_cur : List (List Nat)} {h : FullHdr} {hp pK : BitVec 64}
    {mvC cv qi_l savedNv nv nc sz : BitVec 32}
    {aSz aSavedNv aNv aNc aMvC : Arg Val i32} {lim : Bool} {aLim : Arg Val .bool}
    {vs0 vs : ArrVals} {ws0 scr0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_done : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hpK : pK = (kittenLayoutOfCap h.scratch_cap.toNat).kPtr h.scratch_buf)
    (haSz : aSz.val = sz) (hasav : aSavedNv.val = savedNv) (hanv : aNv.val = nv)
    (hanc : aNc.val = nc) (hamvc_le : aMvC.val.toNat ≤ mvC.toNat) (halim : aLim.val = lim)
    (hsb : ConeSavedBase F_cur mvC h vs0 vs cv qi_l savedNv ws0 scr0 nv.toNat nc.toNat)
    (hqi_sav : qi_l.toNat < savedNv.toNat) (hsav_ge1 : 1 ≤ savedNv.toNat)
    (hbdd_s : KittenLitsBounded savedNv.toNat
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr0))
    (htrl_s : ∀ l ∈ kittenTrailLits
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr0), l < 2 * savedNv.toNat)
    (hnew_in_tmp : savedNv.toNat < nv.toNat →
      ∃ i < sz.toNat, (vs.tmp_lits[i]?.getD 0#32).toNat / 2 + 1 = nv.toNat)
    (hnc_lt : nc.toNat < 3 * kittenMaxVars h.scratch_cap.toNat)
    (hsz28 : sz.toNat < 2 ^ 28) (hsz_tmp : sz.toNat ≤ vs.tmp_lits.length)
    (hlts : ∀ j < sz.toNat, (vs.tmp_lits[j]?.getD 0#32).toNat < 2 * nv.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((vs.tmp_lits.take sz.toNat).map (fun x => coneLift vs.work_stk1 x.toNat))))
    (hlim0 : lim = false) (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hCont : ∀ (nv' nc' : BitVec 32) (lim' : Bool) (vs' : ArrVals) (m' : Mem 64),
      nc'.toNat ≤ 3 * kittenMaxVars h.scratch_cap.toNat → nc.toNat ≤ nc'.toNat →
      savedNv.toNat ≤ nv'.toNat → nv'.toNat ≤ mvC.toNat →
      (lim' = false → nc'.toNat = nc.toNat + 1 ∧ nv' = nv ∧ nv'.toNat < mvC.toNat ∧
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
          vs'.scratch_buf).incons = 0#32) →
      ConeBase F_cur mvC h vs0 vs' cv qi_l nv'.toNat nc'.toNat →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_done nv' nc' lim') m') :
    wp Γ Q X (coneAddClauseBlockExpr hp h.tmp_lits pK h.work_stk1 h.tarjan_mark
      aSz aSavedNv aNv aNc aMvC aLim k_done) m := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin
  have hmv_ub := (kittenMaxVars_bounds hmin).2.1
  have hmvC := hsb.hcone.mvC_leMax
  have hnv_mvC := hsb.hcone.nv_le_mvC
  unfold coneAddClauseBlockExpr
  refine wp_join_group (ts := [i32, i32, .bool])
    (fun (nv', nc', lim', ()) m' => nc'.toNat ≤ 3 * kittenMaxVars h.scratch_cap.toNat ∧
      nc.toNat ≤ nc'.toNat ∧ savedNv.toNat ≤ nv'.toNat ∧ nv'.toNat ≤ mvC.toNat ∧
      (lim' = false → nc'.toNat = nc.toNat + 1 ∧ nv' = nv ∧ nv'.toNat < mvC.toNat ∧
        ∃ vs' : ArrVals,
          (kittenStateOfScratch L vs'.scratch_buf).incons = 0#32 ∧
          ConeBase F_cur mvC h vs0 vs' cv qi_l nv'.toNat nc'.toNat ∧
          (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m') ∧
      (lim' = true → ∃ vs' : ArrVals,
        ConeBase F_cur mvC h vs0 vs' cv qi_l nv'.toNat nc'.toNat ∧
        (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m'))
    ?_ ?_
  · rintro _ ⟨nv', nc', lim', ⟨⟩⟩ m' ⟨h1, h2, h3s, h3, hlf, hlt⟩
    cases lim'
    · obtain ⟨h4, h5, h6, vs', h8, hsb', hm'⟩ := hlf rfl
      exact hCont nv' nc' false vs' m' h1 h2 h3s h3 (fun _ => ⟨h4, h5, h6, h8⟩) hsb' hm'
    · obtain ⟨vs', hsb', hm'⟩ := hlt rfl
      exact hCont nv' nc' true vs' m' h1 h2 h3s h3 (fun h => absurd h (by decide)) hsb' hm'
  · intro Js hJs
    refine cone_call_add_clause_wp hAddCl haSz hmin hb hsb.hlen hsb.hro hsb.hsav_le hsb.hgu_sav
      hnew_in_tmp hsb.hcone hsb.htmk hsb.hwk hnc_lt hsz28 hsz_tmp hlts hent hm ?_
    intro ok vs1 m1 hlen1 hro1 hgu_sav1 hgu_nv1 hcone1 hscr_f htmk1 hws1 hm1
    cases ok
    · have hcone1' : ConeInv F_cur mvC h vs1 nv.toNat nc.toNat := by
        simpa only [Bool.false_eq_true, ↓reduceIte] using hcone1
      have hscr1_eq :
          kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs1.scratch_buf =
            kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr0 :=
        (hscr_f rfl).trans hsb.hscr
      have hws1_sav : ∀ j < savedNv.toNat, vs1.work_stk1[j]? = ws0[j]? := fun j hj => by
        rw [hws1]; exact hsb.hws j hj
      have hsb1 : ConeSavedBase F_cur mvC h vs0 vs1 cv qi_l savedNv ws0 scr0 nv.toNat nc.toNat :=
        ⟨hlen1, hro1, hgu_sav1, hcone1', by rw [htmk1]; exact hsb.htmk,
         by rw [hws1]; exact hsb.hwk, hsb.hsav_le, hscr1_eq, hws1_sav⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          refine cone_rollback_loop_wp hasav hanv hb hqi_sav hsav_ge1 hsb1 hbdd_s htrl_s hm1 ?_
          intro vsR mR hsbR hmR
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [hanc]
              exact ⟨by omega, le_refl _, le_refl _, Nat.le_trans hsb.hsav_le hnv_mvC,
                fun h => absurd h (by decide), fun _ => ⟨vsR, hsbR.toConeBase, hmR⟩⟩
    · have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := by bv_omega
      have hnc1_le : (nc + 1#32).toNat ≤ 3 * kittenMaxVars h.scratch_cap.toNat := by omega
      have hnc_mono : nc.toNat ≤ (nc + 1#32).toNat := by omega
      have hcone1' : ConeInv F_cur mvC h vs1 nv.toNat (nc + 1#32).toNat := by
        simpa only [↓reduceIte] using hcone1
      have hsb1 : ConeBase F_cur mvC h vs0 vs1 cv qi_l nv.toNat (nc + 1#32).toNat :=
        ⟨hlen1, hro1, hgu_nv1 rfl, hcone1', by rw [htmk1]; exact hsb.htmk,
         by rw [hws1]; exact hsb.hwk⟩
      have hscr1_L : vs1.scratch_buf.length = L.scrLen := hcone1'.scr_len.trans hL_scr.symm
      obtain ⟨hb6, h6_eq⟩ := cone_scr_get_hdr hL hscr1_L (idx := 6) (by decide)
      have hk6_addr : pK + 24#64 = h.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + 6)) :=
        hpK ▸ cone_kPtr_add24 hL h.scratch_buf
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (ts := [.bool])
            (fun (lim', ()) mJ => mJ = m1 ∧
              (lim' = false → nv.toNat < mvC.toNat ∧
                (kittenStateOfScratch L vs1.scratch_buf).incons = 0#32))
            ?_ ?_
          · rintro _ ⟨lim', ⟨⟩⟩ mJ ⟨hmJ, hfalse⟩
            subst hmJ
            cases lim'
            · obtain ⟨hnv_lt, hinc0⟩ := hfalse rfl
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [hanv, hanc]
                  exact ⟨hnc1_le, hnc_mono, hsb.hsav_le, hnv_mvC,
                    fun _ => ⟨hnc1, rfl, hnv_lt, vs1, hinc0, hsb1, hm1⟩,
                    fun h => absurd h (by decide)⟩
            · sym =>
                fsteps_nogrp
                ftactic =>
                  rw [hanv, hanc]
                  exact ⟨hnc1_le, hnc_mono, hsb.hsav_le, hnv_mvC,
                    fun h => absurd h (by decide), fun _ => ⟨vs1, hsb1, hm1⟩⟩
          · intro Js2 hJs2
            have hm1_ex := hm1
            rw [ArrSet.extract (a := .scratch_buf)
              (by decide : .scratch_buf ∈ sweepConeArrs)] at hm1_ex
            dsimp only [arrAtom] at hm1_ex
            sym =>
              fsteps_nogrp
              ftactic =>
                dsimp only; rw [show (BitVec.ofNat 64 6 * 4 : BitVec 64) = 24#64 from rfl, hk6_addr]
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, fun h => absurd h (by decide)⟩
                  · ftactic => exact ⟨rfl, fun h => absurd h (by decide)⟩
                  · ftactic =>
                      have hz : vs1.scratch_buf[L.k6Base + 6]'hb6 = 0#32 := by assumption
                      have hinc_bv : (kittenStateOfScratch L vs1.scratch_buf).incons = 0#32 := by
                        have h6' : (vs1.scratch_buf.drop L.k6Base)[6]?.getD 0#32 = 0#32 := by
                          rw [← h6_eq, hz]
                        unfold kittenStateOfScratch KittenState.ofSlab KittenState.ofSlabAt
                        simp only [h6']
                      have hnv_lt : nv.toNat < mvC.toNat := by
                        have hc' : ¬ aMvC.val.toNat ≤ aNv.val.toNat := by assumption
                        rw [hanv] at hc'; omega
                      rw [halim, hlim0]
                      exact ⟨rfl, fun _ => ⟨hnv_lt, hinc_bv⟩⟩

public theorem cone_entails_fst_of_snd_false {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {l1 l2 : Nat}
    (hl0 : Level0WitnessInv F0 F_cur h vs) (hl2 : l2 < 2 * h.cur_vars.toNat)
    (h255 : vs.values[l2]?.getD 0#8 = 0xFF#8)
    (hbin : (cnfOfClauses F_cur).EntailsClause (cnfClause [l1, l2])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l1]) := by
  have hf := dense_vals_false_entails hl0 hl2 h255
  have hr := dense_resolve_bin_unit hbin (Or.inr rfl) hf
  by_cases h12 : l1 = l2
  · subst h12; simpa only [↓reduceIte] using hr
  · simpa only [h12, ↓reduceIte] using hr

@[expose] public def coneBinWatchBodyExpr (pH pVals pFl pTmk pTmp pWs pK : Val i64)
    (w0 : Val i32) (_p1 : Val i64)
    (aPol aLit aCv aCurTmk aLimV aLayerStart : Arg Val i32)
    (nvW ncW : Val i32) (limW : Val .bool)
    (k_cont k_add2 : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64])
    (k_brk : Val i32 → Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.and i32) (Arg.var w0, Arg.imm 2147483647, ())) fun ot =>
  Expr.let_ (Op.mk (.lshr i32) (Arg.var ot.fst, Arg.imm 1, ())) fun ov =>
  Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov.fst, ())) fun ovz =>
  Expr.let_ (Op.mk (.add i64) (Arg.var pH, Arg.imm 776, ())) fun pcva =>
  Expr.load i64 (Arg.var pcva.fst) fun cv64 =>
  Expr.let_ (Op.mk (.cmp .uge i64 .bool rfl) (Arg.var ovz.fst, Arg.var cv64, ())) fun hov =>
  Expr.jnz (Arg.var hov.fst)
    (k_cont nvW ncW limW)
    (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov.fst, ())) fun ovz2 =>
      Expr.let_ (Op.mk (.mul i64) (Arg.var ovz2.fst, Arg.imm 4, ())) fun ov4 =>
      Expr.let_ (Op.mk (.add i64) (Arg.var pFl, Arg.var ov4.fst, ())) fun pfa =>
      Expr.load i32 (Arg.var pfa.fst) fun fl =>
      Expr.let_ (Op.mk (.and i32) (Arg.var fl, Arg.imm 1, ())) fun fl1 =>
      Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var fl1.fst, Arg.imm 0, ())) fun hfl0 =>
      Expr.jnz (Arg.var hfl0.fst)
        (k_cont nvW ncW limW)
        (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot.fst, ())) fun otz =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pVals, Arg.var otz.fst, ())) fun pva =>
          Expr.load i8 (Arg.var pva.fst) fun ovv =>
          Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun z8 =>
          Expr.let_ (Op.mk (.sext 8 32) (Arg.var ovv, ())) fun ovs =>
          Expr.let_ (Op.mk (.sext 8 32) (Arg.var z8.fst, ())) fun zs =>
          Expr.let_ (Op.mk (.cmp .sgt i32 .bool rfl) (Arg.var ovs.fst, Arg.var zs.fst, ()))
            fun hsgt =>
          Expr.jnz (Arg.var hsgt.fst)
            (k_cont nvW ncW limW)
            (Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var ov.fst, aCv, ())) fun heqcv =>
              Expr.jnz (Arg.var heqcv.fst)
                (Expr.group (fun _ =>
                  Blocks.cons (fun (pb : Tup Val [i32, .bool]) =>
                    k_cont nvW pb.fst pb.snd.fst) Blocks.nil)
                  fun Jb =>
                  Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var ot.fst, aLit, ()))
                    fun heqlit =>
                  Expr.jnz (Arg.var heqlit.fst)
                    (coneBinUnitCallExpr pH pTmp pK aCurTmk aPol
                      (Arg.var ncW) (Arg.var limW)
                      (fun nc' lim' => Expr.jump Jb.fst (Arg.var nc', Arg.var lim', ())))
                    (Expr.jump Jb.fst (Arg.var ncW, Arg.var limW, ())))
                (Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun z8b =>
                  Expr.let_ (Op.mk (.sext 8 32) (Arg.var ovv, ())) fun ovsb =>
                  Expr.let_ (Op.mk (.sext 8 32) (Arg.var z8b.fst, ())) fun zsb =>
                  Expr.let_ (Op.mk (.cmp .slt i32 .bool rfl)
                    (Arg.var ovsb.fst, Arg.var zsb.fst, ())) fun hslt =>
                  Expr.jnz (Arg.var hslt.fst)
                    (coneBinUnitCallExpr pH pTmp pK aCurTmk aPol
                      (Arg.var ncW) (Arg.var limW)
                      (fun nc' lim' => k_cont nvW nc' lim'))
                    (Expr.group (fun _ =>
                      Blocks.cons (fun (_ : Tup Val []) =>
                        Expr.group (fun _ =>
                          Blocks.cons (fun (pb : Tup Val [i32, .bool]) =>
                            Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun i0 =>
                            Expr.let_ (Op.mk (.mul i64)
                              (Arg.var i0.fst, Arg.imm 4, ())) fun i04 =>
                            Expr.let_ (Op.mk (.add i64)
                              (Arg.var pTmp, Arg.var i04.fst, ())) fun pa0 =>
                            Expr.let_ (Op.mk (.shl i32)
                              (aCurTmk, Arg.imm 1, ())) fun c1 =>
                            Expr.let_ (Op.mk (.or i32)
                              (Arg.var c1.fst, aPol, ())) fun l0 =>
                            Expr.store (Arg.var l0.fst) (Arg.var pa0.fst)
                              (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun i1 =>
                              Expr.let_ (Op.mk (.mul i64)
                                (Arg.var i1.fst, Arg.imm 4, ())) fun i14 =>
                              Expr.let_ (Op.mk (.add i64)
                                (Arg.var pTmp, Arg.var i14.fst, ())) fun pa1 =>
                              Expr.let_ (Op.mk (.zext 32 64)
                                (Arg.var ov.fst, ())) fun ovz4 =>
                              Expr.let_ (Op.mk (.mul i64)
                                (Arg.var ovz4.fst, Arg.imm 4, ())) fun ov4_4 =>
                              Expr.let_ (Op.mk (.add i64)
                                (Arg.var pTmk, Arg.var ov4_4.fst, ())) fun pta4 =>
                              Expr.load i32 (Arg.var pta4.fst) fun ld2 =>
                              Expr.let_ (Op.mk (.sub i32)
                                (Arg.var ld2, Arg.imm 1, ())) fun lm1 =>
                              Expr.let_ (Op.mk (.shl i32)
                                (Arg.var lm1.fst, Arg.imm 1, ())) fun lm1s =>
                              Expr.let_ (Op.mk (.and i32)
                                (Arg.var ot.fst, Arg.imm 1, ())) fun ot1 =>
                              Expr.let_ (Op.mk (.or i32)
                                (Arg.var lm1s.fst, Arg.var ot1.fst, ())) fun l1 =>
                              Expr.store (Arg.var l1.fst) (Arg.var pa1.fst)
                                (coneAddClauseBlockExpr pH pTmp pK pWs pTmk
                                  (Arg.imm 2) (Arg.var nvW) (Arg.var pb.fst)
                                  (Arg.var ncW) aLimV (Arg.var pb.snd.fst)
                                  k_add2)))
                          Blocks.nil)
                          fun Jb =>
                          Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov.fst, ())) fun ovz3 =>
                          Expr.let_ (Op.mk (.mul i64)
                            (Arg.var ovz3.fst, Arg.imm 4, ())) fun ov4_3 =>
                          Expr.let_ (Op.mk (.add i64)
                            (Arg.var pTmk, Arg.var ov4_3.fst, ())) fun pta3 =>
                          Expr.load i32 (Arg.var pta3.fst) fun t0 =>
                          Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var t0, Arg.imm 0, ()))
                            fun ht0 =>
                          Expr.jnz (Arg.var ht0.fst)
                            (Expr.let_ (Op.mk (.cmp .uge i32 .bool rfl) (Arg.var nvW, aLimV, ()))
                              fun hmv =>
                              Expr.jnz (Arg.var hmv.fst)
                                (k_brk nvW ncW)
                                (Expr.let_ (Op.mk (.zext 32 64)
                                    (Arg.var nvW, ())) fun nvz =>
                                  Expr.let_ (Op.mk (.mul i64)
                                    (Arg.var nvz.fst, Arg.imm 4, ())) fun nv4 =>
                                  Expr.let_ (Op.mk (.add i64)
                                    (Arg.var pWs, Arg.var nv4.fst, ())) fun pwsa =>
                                  Expr.store (Arg.var ov.fst) (Arg.var pwsa.fst)
                                    (Expr.let_ (Op.mk (.add i32)
                                      (Arg.var nvW, Arg.imm 1, ())) fun nv1 =>
                                    Expr.let_ (Op.mk (.zext 32 64)
                                      (Arg.var ov.fst, ())) fun ovz3b =>
                                    Expr.let_ (Op.mk (.mul i64)
                                      (Arg.var ovz3b.fst, Arg.imm 4, ())) fun ov4_3b =>
                                    Expr.let_ (Op.mk (.add i64)
                                      (Arg.var pTmk, Arg.var ov4_3b.fst, ())) fun pta3b =>
                                    Expr.store (Arg.var nv1.fst) (Arg.var pta3b.fst)
                                      (Expr.jump Jb.fst (Arg.var nv1.fst, Arg.var limW, ())))))
                            (Expr.jump Jb.fst (Arg.var nvW, Arg.var limW, ())))
                        Blocks.nil)
                      fun Ja =>
                      Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov.fst, ())) fun ovz2 =>
                      Expr.let_ (Op.mk (.mul i64)
                        (Arg.var ovz2.fst, Arg.imm 4, ())) fun ov4_2 =>
                      Expr.let_ (Op.mk (.add i64)
                        (Arg.var pTmk, Arg.var ov4_2.fst, ())) fun pta2 =>
                      Expr.load i32 (Arg.var pta2.fst) fun old =>
                      Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var old, Arg.imm 0, ()))
                        fun hnz =>
                      Expr.jnz (Arg.var hnz.fst)
                        (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov.fst, ())) fun ovz2b =>
                          Expr.let_ (Op.mk (.mul i64)
                            (Arg.var ovz2b.fst, Arg.imm 4, ())) fun ov4_2b =>
                          Expr.let_ (Op.mk (.add i64)
                            (Arg.var pTmk, Arg.var ov4_2b.fst, ())) fun pta2b =>
                          Expr.load i32 (Arg.var pta2b.fst) fun old2 =>
                          Expr.let_ (Op.mk (.sub i32) (Arg.var old2, Arg.imm 1, ()))
                            fun old1 =>
                          Expr.let_ (Op.mk (.cmp .ult i32 .bool rfl)
                            (Arg.var old1.fst, aLayerStart, ())) fun hls =>
                          Expr.jnz (Arg.var hls.fst)
                            (k_cont nvW ncW limW)
                            (Expr.jump Ja.fst ()))
                        (Expr.jump Ja.fst ()))))))

public theorem cone_bin_watch_body_wp {Γ : Env}
    (hAddCl : Γ.Has "kitten_add_clause" sweepKittenAddClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64}
    {pH pVals pFl pTmk pTmp pWs pK : Val i64}
    {mvC pol cv curTmk nv_w nc_w layerEnd lit w0 : BitVec 32}
    {aPol aLit aCv aCurTmk aLimV aLayerStart : Arg Val i32} {lim_w : Bool}
    {pw p1 pWEnd : BitVec 64} {qi_l : BitVec 32} {vs0 vs_w : ArrVals}
    {R : Mem 64 → Prop} {mw : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_cont k_add2 : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]}
    {k_brk : Val i32 → Val i32 → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hpH : pH = hp) (hpVals : pVals = h.values) (hpFl : pFl = h.flags)
    (hpTmk : pTmk = h.tarjan_mark) (hpTmp : pTmp = h.tmp_lits)
    (hpWs : pWs = h.work_stk1)
    (hpK : pK = (kittenLayoutOfCap h.scratch_cap.toNat).kPtr h.scratch_buf)
    (hap : aPol.val = pol) (hlit : aLit.val = lit) (hacv : aCv.val = cv)
    (hact : aCurTmk.val = curTmk) (halimv : aLimV.val.toNat ≤ mvC.toNat)
    (hlim_f : lim_w = false) (hp1_eq : p1 = pw + 1#64) (hp_lt : pw.toNat < pWEnd.toNat)
    (_hp1_nat : p1.toNat = pw.toNat + 1) (_hwEnd_ws : pWEnd.toNat ≤ vs0.watch_stk.length)
    (_hlen0 : ArrLensOk h sweepConeArrs vs0)
    (hdense : SweepDenseInvW F0 F_cur h vs0)
    (hslice : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs0.arena vs0.watch_stk
      lit.toNat pw.toNat (pWEnd.toNat - pw.toNat))
    (hw0_s : vs0.watch_stk[pw.toNat]? = some w0)
    (hw0_bin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hlit_def : lit = (cv <<< (1 : Nat)) ||| pol) (hpol : pol = 0#32 ∨ pol = 1#32)
    (hnc_lt : nc_w.toNat < 3 * kittenMaxVars h.scratch_cap.toNat)
    (hqi_le : qi_l.toNat < layerEnd.toNat) (hle_nv : layerEnd.toNat ≤ nv_w.toNat)
    (hcurTmk_w : curTmk = vs_w.tarjan_mark[cv.toNat]?.getD 0#32 - 1#32)
    (hb_w : ConeBase F_cur mvC h vs0 vs_w cv qi_l nv_w.toNat nc_w.toNat)
    (hmw : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw)
    (hCont : ∀ {vs1 : ArrVals} {nv1 nc1 : BitVec 32} {lim1 : Bool} {m1 : Mem 64},
      layerEnd.toNat ≤ nv1.toNat → nc_w.toNat ≤ nc1.toNat →
      nc1.toNat ≤ 3 * kittenMaxVars h.scratch_cap.toNat →
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs0.arena vs0.watch_stk
        lit.toNat (pw.toNat + 1) (pWEnd.toNat - (pw.toNat + 1)) →
      pw.toNat + 1 ≤ pWEnd.toNat →
      ConeBase F_cur mvC h vs0 vs1 cv qi_l nv1.toNat nc1.toNat →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs1 ⋆ R) m1 →
      wp Γ Q X (k_cont nv1 nc1 lim1) m1)
    (hAdd2 : ∀ {vs1 : ArrVals} {nv1 nc1 : BitVec 32} {lim1 : Bool} {m1 : Mem 64},
      layerEnd.toNat ≤ nv1.toNat → nc_w.toNat ≤ nc1.toNat →
      nc1.toNat ≤ 3 * kittenMaxVars h.scratch_cap.toNat →
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs0.arena vs0.watch_stk
        lit.toNat (pw.toNat + 1) (pWEnd.toNat - (pw.toNat + 1)) →
      pw.toNat + 1 ≤ pWEnd.toNat →
      ConeBase F_cur mvC h vs0 vs1 cv qi_l nv1.toNat nc1.toNat →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs1 ⋆ R) m1 →
      wp Γ Q X (k_add2 nv1 nc1 lim1) m1)
    (hBrk : wp Γ Q X (k_brk nv_w nc_w) mw) :
    wp Γ Q X (coneBinWatchBodyExpr pH pVals pFl pTmk pTmp pWs pK w0 p1
      aPol aLit aCv aCurTmk aLimV aLayerStart nv_w nc_w lim_w k_cont k_add2 k_brk) mw := by
  rw [hpH, hpVals, hpFl, hpTmk, hpTmp, hpWs, hp1_eq]; unfold coneBinWatchBodyExpr
  have hlen_w := hb_w.hlen; have hro_w := hb_w.hro; have hcone_w := hb_w.hcone
  have hvl_eq : vs_w.values = vs0.values := hro_w.1
  obtain ⟨_, hot_lt, hbin_ent, hbin_slice⟩ :=
    denseSlice_step_bin hslice (Nat.sub_pos_of_lt hp_lt) hw0_s hw0_bin
  let ot := w0 &&& 2147483647#32; let ov := ot >>> (1 : Nat)
  have hot_eq : w0.toNat % 2 ^ 31 = ot.toNat := by
    dsimp only [ot]; rw [BitVec.toNat_and, show (2147483647#32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hov_eq : w0.toNat % 2 ^ 31 / 2 = ov.toNat := by
    dsimp only [ov]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hot_eq]
  have hslice1 : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs0.arena
      vs0.watch_stk lit.toNat (pw.toNat + 1) (pWEnd.toNat - (pw.toNat + 1)) := by
    simpa only [show pWEnd.toNat - pw.toNat - 1 = pWEnd.toNat - (pw.toNat + 1) by omega]
      using hbin_slice
  have hcv_lt : cv.toNat < h.cur_vars.toNat := by
    have h1 := (hcone_w.fwd qi_l.toNat (Nat.lt_of_lt_of_le hqi_le hle_nv)).1
    rwa [hb_w.hwk] at h1
  have hpol_lt : pol.toNat < 2 := by rcases hpol with rfl | rfl <;> decide
  have hlit_to : lit.toNat = 2 * cv.toNat + pol.toNat := by
    have hcv31 : cv.toNat < 2 ^ 31 := by
      have := hb.dense.cur_vars_le; have := hb.dense.max_vars_lt; unfold dimacsBound at *; omega
    rw [hlit_def]; simpa only [show (1#32 : BitVec 32) = 1 from rfl] using
      cone_bv32_shl1_or_pol cv pol hcv31 hpol_lt
  have hent_bin : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [2 * cv.toNat + pol.toNat, ot.toNat]) := by rwa [hlit_to] at hbin_ent
  have hov_lt_cv : ov.toNat < h.cur_vars.toNat := by
    dsimp only [ov, ot]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul hot_lt
  have hfl_len : vs_w.flags.length = h.max_vars.toNat := hlen_w .flags (by decide)
  have hvl_len : vs_w.values.length = 2 * h.max_vars.toNat := hlen_w .values (by decide)
  have htm_len := cone_len_tmk hlen_w
  have hcv_le := hb.dense.cur_vars_le; have hmv_lt := hb.dense.max_vars_lt
  unfold dimacsBound at hmv_lt
  have hot_lt' : ot.toNat < 2 * h.cur_vars.toNat := hot_lt
  have hov_fl : ov.toNat < vs_w.flags.length := by rw [hfl_len]; omega
  have hot_vl : ot.toNat < vs_w.values.length := by rw [hvl_len]; omega
  have hov_tm : ov.toNat < vs_w.tarjan_mark.length := by rw [htm_len]; omega
  have hfl_fl64 : (BitVec.setWidth 64 ov).toNat < vs_w.flags.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ov.isLt (by decide))]; exact hov_fl
  have hot_vl64 : (BitVec.setWidth 64 ot).toNat < vs_w.values.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ot.isLt (by decide))]; exact hot_vl
  have hct : curTmk = qi_l := by rw [hcurTmk_w, hb_w.htmk]; bv_omega
  have hmap_cv : (vs_w.work_stk1[curTmk.toNat]?.getD 0#32).toNat = cv.toNat := by
    rw [hct]; exact hb_w.hwk
  have hmap_lt : curTmk.toNat < nv_w.toNat := by rw [hct]; exact Nat.lt_of_lt_of_le hqi_le hle_nv
  rw [cone_arrSet_unfold] at hmw
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hge : h.cur_vars.toNat ≤ ov.toNat % 2 ^ 64 := ‹_›
        rw [Nat.mod_eq_of_lt (Nat.lt_trans ov.isLt (by decide))] at hge; omega
    · ftactic =>
        exact hCont hle_nv (le_refl _) (by omega) hslice1 (by omega) hb_w
          (by rw [cone_arrSet_unfold]; exact hmw)
    · ftactic =>
        exact hCont hle_nv (le_refl _) (by omega) hslice1 (by omega) hb_w
          (by rw [cone_arrSet_unfold]; exact hmw)
    · ftactic =>
        have hov_eq_cv : ov = cv := by rw [← hacv]; exact ‹_›
        have hmw0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw := by
          rw [cone_arrSet_unfold]; exact hmw
        clear hmw
        refine wp_join_group (ts := [i32, .bool])
          (fun (nc', lim', ()) mJ => ∃ vsJ : ArrVals,
            nc_w.toNat ≤ nc'.toNat ∧ nc'.toNat ≤ 3 * kittenMaxVars h.scratch_cap.toNat ∧
            ConeBase F_cur mvC h vs0 vsJ cv qi_l nv_w.toNat nc'.toNat ∧
            (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsJ ⋆ R) mJ) ?_ ?_
        · rintro _ ⟨nc', lim', ⟨⟩⟩ mJ ⟨vsJ, hncg, hncl, hbJ, hmJ⟩
          exact hCont hle_nv hncg hncl hslice1 (by omega) hbJ hmJ
        · intro Jb hJb
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hent_u : (cnfOfClauses F_cur).EntailsClause
                    (cnfClause [2 * cv.toNat + pol.toNat]) := by
                  have heql : ot = lit := by rw [← hlit]; exact ‹_›
                  rw [heql, hlit_to] at hent_bin; exact cone_entails_singleton_of_dup hent_bin
                refine cone_bin_unit_call_wp hAddCl hb hmin hpK hact hap rfl rfl
                  hb_w hlim_f hnc_lt hpol hmap_lt hmap_cv hent_u hmw0 ?_
                intro nc' lim' vs' m' hnc'l hnc'g _ hb' hm'
                exact hJb (nc', lim', ()) m' ⟨vs', hnc'g, hnc'l, hb', hm'⟩
            · ftactic => exact ⟨vs_w, le_refl _, le_of_lt hnc_lt, hb_w, hmw0⟩
    · ftactic =>
        have hmw0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw := by
          rw [cone_arrSet_unfold]; exact hmw
        clear hmw
        have hs_slt : (BitVec.signExtend 32 (vs0.values[ot.toNat]?.getD 0#8)).slt 0#32 = true := by
          rw [← hvl_eq, List.getElem?_eq_getElem hot_vl, Option.getD_some]
          have hot_vl31 : w0.toNat % 2 ^ 31 < vs_w.values.length := by rw [hot_eq]; exact hot_vl
          have hc' : (BitVec.signExtend 32 (vs_w.values[w0.toNat % 2 ^ 31]'hot_vl31)).slt
              0#32 = true := ‹_›
          rwa [cone_getElem_congr hot_eq hot_vl31 hot_vl] at hc'
        have h255 : vs0.values[ot.toNat]?.getD 0#8 = 255#8 :=
          cone_vals_slt_neg (hdense.witness.vals_domain ot.toNat hot_lt) hs_slt
        have hent_u : (cnfOfClauses F_cur).EntailsClause
            (cnfClause [2 * cv.toNat + pol.toNat]) :=
          cone_entails_fst_of_snd_false (hdense.witness.toLevel0 hdense.cur_level_zero)
            hot_lt h255 hent_bin
        refine cone_bin_unit_call_wp hAddCl hb hmin hpK hact hap rfl rfl
          hb_w hlim_f hnc_lt hpol hmap_lt hmap_cv hent_u hmw0 ?_
        intro nc' lim' vs' m' hnc'l hnc'g _ hb' hm'
        exact hCont hle_nv hnc'g hnc'l hslice1 (by omega) hb' hm'
    · ftactic =>
        have hov_ne_cv : ov ≠ cv := by
          have hne : ¬ (w0 &&& 2147483647#32) >>> 1 = aCv.val := ‹_›
          rw [hacv] at hne; exact hne
        have hmw0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw := by
          rw [cone_arrSet_unfold]; exact hmw
        clear hmw
        let ws0 := vs_w.work_stk1; let scr0 := vs_w.scratch_buf
        have hsb0 : ConeSavedBase F_cur mvC h vs0 vs_w cv qi_l nv_w ws0 scr0 nv_w.toNat
            nc_w.toNat :=
          ⟨hlen_w, hro_w, hb_w.hgu, hcone_w, hb_w.htmk, hb_w.hwk, le_refl _, rfl, fun _ _ => rfl⟩
        refine wp_join_group (ts := []) (fun () ma => ma = mw) ?_ ?_
        · rintro _ ⟨⟩ ma hma; subst ma
          refine wp_join_group (ts := [i32, .bool])
            (fun (nv_b, lim_b, ()) mB => ∃ vs_b : ArrVals,
              lim_b = false ∧ layerEnd.toNat ≤ nv_b.toNat ∧ nv_w.toNat ≤ nv_b.toNat ∧
              nv_b.toNat ≤ mvC.toNat ∧ vs_b.tarjan_mark[ov.toNat]?.getD 0#32 ≠ 0#32 ∧
              (vs_b.tarjan_mark[ov.toNat]?.getD 0#32 - 1#32).toNat < nv_b.toNat ∧
              (vs_b.work_stk1[(vs_b.tarjan_mark[ov.toNat]?.getD 0#32 -
                1#32).toNat]?.getD 0#32).toNat = ov.toNat ∧
              (nv_w.toNat < nv_b.toNat →
                (vs_b.tarjan_mark[ov.toNat]?.getD 0#32 - 1#32).toNat + 1 = nv_b.toNat) ∧
              ConeSavedBase F_cur mvC h vs0 vs_b cv qi_l nv_w ws0 scr0 nv_b.toNat nc_w.toNat ∧
              (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_b ⋆ R) mB) ?_ ?_
          · rintro _ ⟨nv_b, lim_b, ⟨⟩⟩ mB
              ⟨vs_b, hlim_b, hle_b, _hnv_wb, _hnv_bmv, hov_nz, hov_lt_nb, hov_wk, hpush_idx,
               hsb_b, hmB⟩
            subst hlim_b
            have htm_b_len := cone_len_tmk hsb_b.hlen
            have htmp_b_len := cone_len_tmp hsb_b.hlen
            have hhm_tmp : 2 ≤ vs_b.tmp_lits.length := by
              rw [htmp_b_len]
              have hne_nat : ov.toNat ≠ cv.toNat := fun h => hov_ne_cv (BitVec.eq_of_toNat_eq h)
              omega
            have hov_tmk_b : ov.toNat < vs_b.tarjan_mark.length := by rw [htm_b_len]; omega
            have hcurTmk_b : curTmk = vs_b.tarjan_mark[cv.toNat]?.getD 0#32 - 1#32 := by
              rw [hsb_b.htmk, ← hb_w.htmk]; exact hcurTmk_w
            obtain ⟨hsb_t, hprep_new, hprep_lt, hprep_ent⟩ :=
              cone_bin_push_tmp2_ok hb hsb_b (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _)
                (Nat.lt_of_lt_of_le hqi_le hle_nv)))
                (Nat.lt_of_lt_of_le hqi_le hle_b) hcurTmk_b hsb_b.htmk hpol hov_lt_cv
                ⟨hov_nz, hov_lt_nb, hov_wk⟩ hpush_idx hent_bin hhm_tmp
            rw [cone_arrSet_unfold] at hmB
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i _ pk0 hpk0 _ _ m_t pk1 hpk1 _ hm_t
                let l0 := (curTmk <<< (1 : Nat)) ||| pol
                let l1 := ((vs_b.tarjan_mark[ov.toNat]?.getD 0#32 - 1#32) <<< (1 : Nat)) |||
                  (ot &&& 1#32)
                let vs_t : ArrVals := { vs_b with tmp_lits := (vs_b.tmp_lits.set 0 l0).set 1 l1 }
                have hm_t' : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_t ⋆ R) m_t := by
                  have hcongr : vs_b.tarjan_mark[ov.toNat]'hov_tmk_b =
                      vs_b.tarjan_mark[ov.toNat]?.getD 0#32 := by
                    rw [List.getElem?_eq_getElem hov_tmk_b, Option.getD_some]
                  have hpk_eq : pk1 = vs_t.tmp_lits := by
                    dsimp only [vs_t, l0, l1]
                    rw [hpk1, hpk0, hact, hap,
                      cone_getElem_congr hov_eq (by rw [hov_eq]; exact hov_tmk_b) hov_tmk_b,
                      hcongr]
                  rw [cone_arrSet_unfold, ← hpk_eq]; dsimp only [FullHdr.At, vs_t]
                  exact sep_cast hm_t (by simp only [sep_assoc])
                have hqi_w : qi_l.toNat < nv_w.toNat := Nat.lt_of_lt_of_le hqi_le hle_nv
                refine cone_add_clause_block_wp hAddCl hb hmin hpK rfl rfl rfl rfl halimv rfl
                  hsb_t hqi_w (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hqi_w))
                  hcone_w.k_bdd hcone_w.k_trl_bdd hprep_new hnc_lt (by decide)
                  (by simpa [vs_t] using hhm_tmp) hprep_lt hprep_ent rfl hm_t' ?_
                intro nv'' nc'' lim'' vs'' m'' hnc''l hnc''g hnw_le _ _ hb'' hm''
                exact hAdd2 (le_trans hle_nv hnw_le) hnc''g hnc''l hslice1 (by omega) hb'' hm''
          · intro Jb hJb
            have hmw_u := hmw0; rw [cone_arrSet_unfold] at hmw_u
            have hov_tmk_w64 : (BitVec.setWidth 64 ov).toNat < vs_w.tarjan_mark.length := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ov.isLt (by decide))]
              exact hov_tm
            clear hmw0
            sym =>
              fsteps_nogrp
              · ftactic => exact hBrk
              · ftactic =>
                  have htmk_0 : vs_w.tarjan_mark[ov.toNat]?.getD 0#32 = 0#32 := by
                    have hov_tm31 : w0.toNat % 2 ^ 31 / 2 < vs_w.tarjan_mark.length :=
                      hov_eq ▸ hov_tm
                    have h0 : vs_w.tarjan_mark[w0.toNat % 2 ^ 31 / 2]'hov_tm31 = 0#32 := ‹_›
                    rw [List.getElem?_eq_getElem hov_tm, Option.getD_some]
                    simpa only [cone_getElem_congr hov_eq hov_tm31 hov_tm] using h0
                  have hnv_lt : nv_w.toNat < mvC.toNat := by
                    have hng : ¬ aLimV.val.toNat ≤ nv_w.toNat := ‹_›; omega
                  obtain ⟨hnv_cv, hnv1_to, hsb_p, hpush_wk⟩ :=
                    cone_push_var_ok hb hsb0 hnv_lt hov_lt_cv htmk_0
                      (Nat.lt_of_lt_of_le hqi_le hle_nv)
                  have hws_len := cone_len_ws1 hlen_w
                  have hnv_ws : (BitVec.setWidth 64 nv_w).toNat < vs_w.work_stk1.length := by
                    rw [hws_len, BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (Nat.lt_trans nv_w.isLt (by decide))]
                    omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i _ pk0 hpk0 _ _ m_p pk1 hpk1 _ hm_p
                      let vs_p : ArrVals :=
                        { vs_w with
                          work_stk1 := vs_w.work_stk1.set nv_w.toNat ov
                          tarjan_mark := vs_w.tarjan_mark.set ov.toNat (nv_w + 1#32) }
                      have hm_p' : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_p ⋆ R) m_p := by
                        rw [cone_arrSet_unfold]; dsimp only [FullHdr.At, vs_p, ov]
                        rw [← hov_eq, ← hpk0, ← hpk1]
                        exact sep_cast hm_p (by simp only [sep_assoc])
                      have htmk'_ov : vs_p.tarjan_mark[ov.toNat]?.getD 0#32 = nv_w + 1#32 := by
                        have h1 : ov.toNat < vs_p.tarjan_mark.length := by simp [vs_p, hov_tm]
                        rw [List.getElem?_eq_getElem h1, Option.getD_some]; simp [vs_p]
                      have hidx_eq : (vs_p.tarjan_mark[ov.toNat]?.getD 0#32 - 1#32).toNat =
                          nv_w.toNat := by rw [htmk'_ov]; bv_omega
                      have hnv1' : (nv_w + 1 : BitVec 32).toNat = nv_w.toNat + 1 := hnv1_to
                      refine ⟨vs_p, hlim_f, by omega, by omega, by omega, ?_,
                        by rw [hidx_eq, hnv1']; omega, by rw [hidx_eq]; exact hpush_wk,
                        fun _ => by rw [hidx_eq, hnv1'], hsb_p, hm_p'⟩
                      rw [htmk'_ov]; intro h0
                      have h1 : (nv_w + 1#32).toNat = 0 := by rw [h0]; rfl
                      rw [hnv1_to] at h1; omega
              · ftactic =>
                  have htmk_nz : vs_w.tarjan_mark[ov.toNat]?.getD 0#32 ≠ 0#32 := by
                    have hov_tm31 : w0.toNat % 2 ^ 31 / 2 < vs_w.tarjan_mark.length :=
                      hov_eq ▸ hov_tm
                    have hne : ¬ vs_w.tarjan_mark[w0.toNat % 2 ^ 31 / 2]'hov_tm31 = 0#32 := ‹_›
                    rw [List.getElem?_eq_getElem hov_tm, Option.getD_some]
                    simpa only [cone_getElem_congr hov_eq hov_tm31 hov_tm] using hne
                  obtain ⟨i_ov, hi_lt, hi_wk, hi_tmk⟩ : ∃ i < nv_w.toNat,
                      (vs_w.work_stk1[i]?.getD 0#32).toNat = ov.toNat ∧
                      vs_w.tarjan_mark[ov.toNat]?.getD 0#32 = BitVec.ofNat 32 (i + 1) :=
                    (hcone_w.rev ov.toNat hov_lt_cv).elim (fun h0 => absurd h0 htmk_nz) id
                  have hi_eq : (vs_w.tarjan_mark[ov.toNat]?.getD 0#32 - 1#32).toNat = i_ov := by
                    rw [hi_tmk]; have := hcone_w.nv_le_cv; bv_omega
                  have hmw0' : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw := by
                    rw [cone_arrSet_unfold]; exact hmw_u
                  exact ⟨vs_w, hlim_f, hle_nv, le_refl _, hcone_w.nv_le_mvC, htmk_nz,
                    by rw [hi_eq]; exact hi_lt, by rw [hi_eq]; exact hi_wk,
                    fun h => absurd h (Nat.lt_irrefl _), hsb0, hmw0'⟩
        · intro Ja hJa
          have hmw_u := hmw0; rw [cone_arrSet_unfold] at hmw_u
          have hov_tmk_w64 : (BitVec.setWidth 64 ov).toNat < vs_w.tarjan_mark.length := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ov.isLt (by decide))]
            exact hov_tm
          clear hmw0
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hmw0' : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw := by
                  rw [cone_arrSet_unfold]; exact hmw_u
                exact hCont hle_nv (le_refl _) (by omega) hslice1 (by omega) hb_w hmw0'
            · ftactic => rfl
            · ftactic => rfl

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
