/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
import LeanQbe.T.Examples.Kissat.Proof.Kitten.SpecRefine
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbCallees
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_certify_unit
import LeanQbe.T.Logic.MemLemmas

/-!
# Definition DFb Legacy Compatibility Shim (`Proof.Definition.ShimFb`)

Adapts the canonical FrameCalc WP proof `Proofs.Definition.kissat_def_certify_unit_wp_framed`
(row `9`, `kissat_def_certify_unit`) to the legacy `Proof.Definition.Spec.fidBveCertifyUnitSpec`
contract required by `Proof.Definition.Cert`, using `Proof.Kitten.SpecRefine` and
`Proof.Definition.ShimCommon.defUnitExt_preserves_fullDenseInvW` (zero witness construction).
-/

set_option autoImplicit false
set_option linter.unusedVariables true

namespace LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFb

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Kitten
open LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
open LeanQbe.T.Examples.Kissat.Proof.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
open LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon
open LeanQbe.T.Examples.Kissat.Proofs.Definition

/-! ## 1. `FullMem` Carving & `fbExtraFrame` Open / Close -/

private theorem ofNat64_toNat_of_lt {n : Nat} (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem hdr_max_vars_toNat (c : FullCfg) (s : FullState) :
    (toFullHdr c s).max_vars.toNat = c.max_vars := by
  have hd : dimacsBound = 2 ^ 28 := rfl
  have := c.hmaxv
  exact ofNat64_toNat_of_lt (by omega)

private theorem hdr_arena_cap_toNat (c : FullCfg) (s : FullState) :
    (toFullHdr c s).arena_cap.toNat = c.arena_cap := by
  have hd : dimacsBound = 2 ^ 28 := rfl
  have := c.harena
  exact ofNat64_toNat_of_lt (by omega)

private theorem hdr_scratch_cap_toNat (c : FullCfg) (s : FullState) :
    (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := by
  have hd : dimacsBound = 2 ^ 28 := rfl
  have := c.hscr
  exact ofNat64_toNat_of_lt (by omega)

private theorem hdr_cur_vars_toNat {c : FullCfg} {s : FullState} (hl : s.LengthsOk c) :
    (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := by
  have hd : dimacsBound = 2 ^ 28 := rfl
  have := hl.core_ok.cur_vars_le; have := c.hmaxv
  exact ofNat64_toNat_of_lt (by omega)

private theorem hdr_trail_end_toNat {c : FullCfg} {s : FullState} (hl : s.LengthsOk c) :
    (toFullHdr c s).trail_end.toNat = s.core.trail_end := by
  have hd : dimacsBound = 2 ^ 28 := rfl
  have := hl.core_ok.trail_end_le; have := hl.core_ok.cur_vars_le; have := c.hmaxv
  exact ofNat64_toNat_of_lt (by omega)

private def arrRest (c : FullCfg) (s : FullState) (as : List ArrayFieldTag) : Mem 64 → Prop :=
  ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆ c.pad

private theorem fullMem_eq_arrs (c : FullCfg) (s : FullState) (as : List ArrayFieldTag)
    (hnd : as.Nodup) :
    FullMem c s =
      (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) as (toArrVals s) ⋆
        arrRest c s as) := by
  rw [fullMem_carve_arrSet c s as hnd]
  unfold arrRest
  simp only [sep_assoc]

private theorem arrRest_congr_out {c : FullCfg} {s s' : FullState} {as : List ArrayFieldTag}
    (hcfg : (toFullHdr c s').CfgEq (toFullHdr c s))
    (hout : ∀ a ∉ as, toArrVals s' a = toArrVals s a) :
    arrRest c s' as = arrRest c s as := by
  unfold arrRest
  have h1 : ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') :=
    ArrSet.congr_hdr hcfg
  rw [h1]
  have h2 : ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) :=
    ArrSet.congr_vals fun a ha => hout a (by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  rw [h2]

private def fbPatchUnit (s : FullState) (vs : ArrVals) : FullState :=
  { s with
    core :=
      { s.core with
        vals := vs.values, flags := vs.flags, lvl := vs.level, rsns := vs.reason
        trl := vs.trail, trail_pos := vs.trail_pos, tmp := vs.tmp_lits, arena := vs.arena }
    scratch :=
      { s.scratch with
        phases := vs.phases, wsort := vs.wsort, tarjan_mark := vs.tarjan_mark
        glue_used := vs.glue_used, scratch_buf := vs.scratch_buf } }

private theorem toFullHdr_fbPatchUnit (c : FullCfg) (s : FullState) (vs : ArrVals) :
    toFullHdr c (fbPatchUnit s vs) = toFullHdr c s :=
  rfl

private theorem toArrVals_fbPatchUnit_in (s : FullState) (vs : ArrVals) :
    ∀ a ∈ defUnitArrs, toArrVals (fbPatchUnit s vs) a = vs a := by
  intro a ha
  cases a <;> first | rfl | exact absurd ha (by decide)

private theorem toArrVals_fbPatchUnit_out (s : FullState) (vs : ArrVals) :
    ∀ a ∉ defUnitArrs, toArrVals (fbPatchUnit s vs) a = toArrVals s a := by
  intro a ha
  cases a <;> first | exact absurd (by decide) ha | rfl

private theorem lengthsOk_fbPatchUnit {c : FullCfg} {s : FullState} {vs : ArrVals}
    (hl : s.LengthsOk c) (hvs : DefArrLensOk (toFullHdr c s) defUnitArrs vs) :
    (fbPatchUnit s vs).LengthsOk c := by
  have hmv := hdr_max_vars_toNat c s
  have har := hdr_arena_cap_toNat c s
  have hsc := hdr_scratch_cap_toNat c s
  refine ⟨{ hl.core_ok with
    vals_len := by
      have h1 := hvs .values (by decide); dsimp only [defArrLen, ArrVals.get] at h1
      rwa [hmv] at h1
    flags_len := by
      have h1 := hvs .flags (by decide); dsimp only [defArrLen, ArrVals.get] at h1
      rwa [hmv] at h1
    lvl_len := by
      have h1 := hvs .level (by decide); dsimp only [defArrLen, ArrVals.get] at h1
      rwa [hmv] at h1
    rsns_len := by
      have h1 := hvs .reason (by decide); dsimp only [defArrLen, ArrVals.get] at h1
      rwa [hmv] at h1
    trl_len := by
      have h1 := hvs .trail (by decide); dsimp only [defArrLen, ArrVals.get] at h1
      rwa [hmv] at h1
    trail_pos_len := by
      have h1 := hvs .trail_pos (by decide); dsimp only [defArrLen, ArrVals.get] at h1
      rwa [hmv] at h1
    tmp_len_arr := by
      have h1 := hvs .tmp_lits (by decide); dsimp only [defArrLen, ArrVals.get] at h1
      rwa [hmv] at h1
    arena_len_arr := by
      have h1 := hvs .arena (by decide); dsimp only [defArrLen, ArrVals.get] at h1
      rwa [har] at h1 },
    { hl.scratch_ok with
    phases_len := by
      have h1 := hvs .phases (by decide); dsimp only [defArrLen, ArrVals.get] at h1
      rwa [hmv] at h1
    wsort_len := by
      have h1 := hvs .wsort (by decide); dsimp only [defArrLen, ArrVals.get] at h1
      rwa [hmv] at h1
    tarjan_mark_len := by
      have h1 := hvs .tarjan_mark (by decide); dsimp only [defArrLen, ArrVals.get] at h1
      rwa [hmv] at h1
    glue_used_len := hvs .glue_used (by decide)
    scratch_buf_len := by
      have h1 := hvs .scratch_buf (by decide); dsimp only [defArrLen, ArrVals.get] at h1
      rwa [hsc] at h1 }⟩

/-- Witness-free extra frame carried through `kissat_def_certify_unit_wp_framed`. -/
private def fbExtraFrame (c : FullCfg) (s0 : FullState) :
    BitVec 64 → FullHdr → Mem 64 → Prop :=
  fun hp h m =>
    (hp = c.hdr ∧
     ∃ s_hdr : FullState,
       s_hdr.LengthsOk c ∧
       (∀ a ∉ defUnitArrs, toArrVals s_hdr a = toArrVals s0 a) ∧
       h = toFullHdr c s_hdr) ∧
    arrRest c s0 defUnitArrs m

private theorem fbExtraFrame_ops (c : FullCfg) (s0 : FullState) :
    FbFrameOps (fbExtraFrame c s0) := by
  refine ⟨fun {hp h m} ⟨⟨hhp, s_hdr, hl, hout, hh⟩, hrest⟩ => ?_⟩
  subst hhp; subst hh
  let s_inc : FullState :=
    { s_hdr with core := { s_hdr.core with inconsistent := 1#64 } }
  have hl_inc : s_inc.LengthsOk c :=
    ⟨{ hl.core_ok with vals_len := hl.core_ok.vals_len }, hl.scratch_ok⟩
  have hhdr_inc : (toFullHdr c s_hdr).set_inconsistent 1#64 = toFullHdr c s_inc := by
    cases s_hdr; rfl
  exact ⟨⟨rfl, s_inc, hl_inc, hout, hhdr_inc⟩, hrest⟩

private theorem sep_mid_prop_elim {P : Prop} {A F R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (fun m1 => P ∧ F m1) ⋆ R) m) :
    P ∧ (A ⋆ F ⋆ R) m := by
  rw [sep_iff] at hm
  rcases hm with ⟨m1, m2, hu1, hi1, h1, hR⟩
  rw [sep_iff] at h1
  rcases h1 with ⟨m3, m4, hu2, hi2, hA, hP, hF⟩
  exact ⟨hP, sep_iff.mpr ⟨m1, m2, hu1, hi1, sep_iff.mpr ⟨m3, m4, hu2, hi2, hA, hF⟩, hR⟩⟩

private theorem sep_mid_prop_intro {P : Prop} {A F R : Mem 64 → Prop} {m : Mem 64}
    (hP : P) (hm : (A ⋆ F ⋆ R) m) :
    (A ⋆ (fun m1 => P ∧ F m1) ⋆ R) m := by
  rw [sep_iff] at hm
  rcases hm with ⟨m1, m2, hu1, hi1, h1, hR⟩
  rw [sep_iff] at h1
  rcases h1 with ⟨m3, m4, hu2, hi2, hA, hF⟩
  exact sep_iff.mpr ⟨m1, m2, hu1, hi1, sep_iff.mpr ⟨m3, m4, hu2, hi2, hA, hP, hF⟩, hR⟩

private theorem fbExtraFrame_open {c : FullCfg} {s0 : FullState}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hvs : DefArrLensOk h defUnitArrs vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ fbExtraFrame c s0 hp h ⋆ R) m) :
    ∃ s : FullState,
      hp = c.hdr ∧ h = toFullHdr c s ∧ s.LengthsOk c ∧
      (∀ a ∈ defUnitArrs, toArrVals s a = vs a) ∧
      (∀ a ∉ defUnitArrs, toArrVals s a = toArrVals s0 a) ∧
      (FullMem c s ⋆ R) m := by
  rcases sep_mid_prop_elim hm with ⟨⟨rfl, s_hdr, hl_hdr, hout_hdr, rfl⟩, hm1⟩
  let s := fbPatchUnit s_hdr vs
  have hhdr : toFullHdr c s = toFullHdr c s_hdr := toFullHdr_fbPatchUnit c s_hdr vs
  have hin : ∀ a ∈ defUnitArrs, toArrVals s a = vs a := toArrVals_fbPatchUnit_in s_hdr vs
  have hout : ∀ a ∉ defUnitArrs, toArrVals s a = toArrVals s0 a := fun a ha =>
    (toArrVals_fbPatchUnit_out s_hdr vs a ha).trans (hout_hdr a ha)
  have hl : s.LengthsOk c := lengthsOk_fbPatchUnit hl_hdr hvs
  refine ⟨s, rfl, hhdr.symm, hl, hin, hout, ?_⟩
  rw [fullMem_eq_arrs c s defUnitArrs defUnitArrs_nodup, hhdr,
    ArrSet.congr_vals hin, arrRest_congr_out (s := s0) (s' := s) rfl hout]
  exact hm1

private theorem fbExtraFrame_close {c : FullCfg} {s0 s : FullState}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hl : s.LengthsOk c)
    (hin : ∀ a ∈ defUnitArrs, toArrVals s a = vs a)
    (hout : ∀ a ∉ defUnitArrs, toArrVals s a = toArrVals s0 a)
    (hm : (FullMem c s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) defUnitArrs vs ⋆
      fbExtraFrame c s0 c.hdr (toFullHdr c s) ⋆ R) m := by
  rw [fullMem_eq_arrs c s defUnitArrs defUnitArrs_nodup,
    ArrSet.congr_vals hin, arrRest_congr_out (s := s0) (s' := s) rfl hout] at hm
  exact sep_mid_prop_intro ⟨rfl, s, hl, hout, rfl⟩ hm

/-! ## 2. `step13K6AddClauseSpec` `FullMem` Split / Join -/

private def fbAddClauseOuter (c : FullCfg) (s : FullState) : Mem 64 → Prop :=
  dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.core.d_cur s.core.d_val ⋆
  FullCoreByteArrs c s.core ⋆
  (array (t := i32) c.pFlags s.core.flags ⋆ array (t := i32) c.pLevel s.core.lvl ⋆
   array (t := i32) c.pReason s.core.rsns ⋆ array (t := i32) c.pTrail s.core.trl ⋆
   array (t := i32) c.pTrailPos s.core.trail_pos ⋆
   array (t := i32) c.pMinClr s.core.min_clr) ⋆
  FullCoreU32B c s.core ⋆ FullCoreDynArrs c s.core ⋆
  (FullScrByteArrs c s.scratch ⋆ FullScrU32A c s.scratch ⋆ FullScrWksArrs c s.scratch ⋆
   (array64 c.pScore s.scratch.score ⋆ array64 c.pSimSig s.scratch.sim_sig ⋆
    array (t := i32) c.pLastLearned s.scratch.last_learned) ⋆
   (array (t := i32) c.pDelayed s.scratch.delayed ⋆
    array (t := i32) c.pRedRefs s.scratch.red_refs ⋆
    array (t := i32) c.pExtendStk s.scratch.extend_stk)) ⋆ c.pad

private theorem fb_addClause_split {c : FullCfg} {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ R) m) :
    (array64 (c.hdr + 32) (hdrTailWords c s) ⋆
      array (t := i32) c.pScratchBuf s.scratch.scratch_buf ⋆
      array (t := i32) c.pGlueUsed s.scratch.glue_used ⋆
      array (t := i32) c.pTmp s.core.tmp ⋆ (fbAddClauseOuter c s ⋆ R)) m := by
  have heq :
      (FullMem c s ⋆ R) =
        (array64 (c.hdr + 32) (hdrTailWords c s) ⋆
          array (t := i32) c.pScratchBuf s.scratch.scratch_buf ⋆
          array (t := i32) c.pGlueUsed s.scratch.glue_used ⋆
          array (t := i32) c.pTmp s.core.tmp ⋆ (fbAddClauseOuter c s ⋆ R)) := by
    unfold FullMem FullCoreArrays FullCoreU32A FullScratchArrays FullScrMetaArrs
      FullScrDynArrs fbAddClauseOuter
    ac_rfl
  exact heq ▸ hm

private theorem fb_addClause_join {c : FullCfg} {s : FullState}
    {scr' gu' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 (c.hdr + 32)
        (hdrTailWords c
          { s with scratch := { s.scratch with scratch_buf := scr', glue_used := gu' } }) ⋆
      array (t := i32) c.pScratchBuf scr' ⋆
      array (t := i32) c.pGlueUsed gu' ⋆
      array (t := i32) c.pTmp s.core.tmp ⋆ (fbAddClauseOuter c s ⋆ R)) m) :
    (FullMem c
      { s with scratch := { s.scratch with scratch_buf := scr', glue_used := gu' } } ⋆ R) m := by
  let s' : FullState :=
    { s with scratch := { s.scratch with scratch_buf := scr', glue_used := gu' } }
  have hout : fbAddClauseOuter c s' = fbAddClauseOuter c s := by
    unfold fbAddClauseOuter FullCoreByteArrs FullCoreU32B FullCoreDynArrs
      FullScrByteArrs FullScrU32A FullScrWksArrs
    rfl
  have heq :
      (FullMem c s' ⋆ R) =
        (array64 (c.hdr + 32) (hdrTailWords c s') ⋆
          array (t := i32) c.pScratchBuf scr' ⋆
          array (t := i32) c.pGlueUsed gu' ⋆
          array (t := i32) c.pTmp s.core.tmp ⋆ (fbAddClauseOuter c s' ⋆ R)) := by
    unfold FullMem FullCoreArrays FullCoreU32A FullScratchArrays FullScrMetaArrs
      FullScrDynArrs fbAddClauseOuter
    dsimp only [s']
    ac_rfl
  rw [heq, hout]
  exact hm

/-! ## 3. Callee Spec Adapters (`Proof.Kitten.SpecRefine` + `fullAssignLvlSpec`) -/

private theorem k6MaxV_eq_kittenMaxVars (n : Nat) : k6MaxV n = kittenMaxVars n := rfl

private theorem adapt_kittenInit {Γ : Env} {c : FullCfg} {s0 : FullState}
    (hInit : Γ.Has "kitten_init" step13K6InitSpec) :
    Γ.Has "kitten_init" (kittenInitUnitSpecWith (fbExtraFrame c s0)) := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hmin, hnv_mv, hhwm, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hl, hin, hout, hm_f⟩ := fbExtraFrame_open hlen hm
  have hsc : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hgu_eq : s.scratch.glue_used = vs.glue_used := hin .glue_used (by decide)
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hin .scratch_buf (by decide)
  rw [hsc] at hmin hnv_mv hhwm
  refine hInit (c.hdr, nv, ()) m Q X ⟨c, s, R, rfl, hl, hm_f, ?_, ?_⟩
  · intro hbad; exfalso
    rcases hbad with h1 | h2
    · exact absurd h1 (Nat.not_lt.mpr hmin)
    · rw [k6MaxV_eq_kittenMaxVars] at h2
      exact absurd h2 (Nat.not_lt.mpr hnv_mv)
  · intro hge _
    let L := k6LayoutOfCap c.scratch_cap hge c.hscr
    have hL : toKittenLayout L = kittenLayoutOfCap c.scratch_cap :=
      toKittenLayout_k6LayoutOfCap hge c.hscr
    have hhwm_k6 : K6HwmClean L (s.scratch.glue_used[33]?.getD 0#32)
        (k6StateOfScratch L s.scratch.scratch_buf) := by
      rw [k6HwmClean_iff, toKittenState_ofScratch, hL, hgu_eq, hscr_eq]
      exact hhwm
    refine ⟨L, k6LayoutOfCap_scrLen hge c.hscr, rfl, hhwm_k6, ?_⟩
    intro scr' gu' m'
    dsimp only
    intro hl' hpre _ _ _ hhwm' hkinv' hts' hnv' _ hlvl' _ _ _ _ hnas' _ _ _ hm'
    let s' : FullState :=
      { s with scratch := { s.scratch with scratch_buf := scr', glue_used := gu' } }
    have hhdr' : toFullHdr c s' = toFullHdr c s := rfl
    have hin' : ∀ a ∈ defUnitArrs,
        toArrVals s' a = { vs with glue_used := gu', scratch_buf := scr' } a := by
      intro a ha; cases a with
      | glue_used | scratch_buf => rfl
      | _ => exact hin _ ha
    have hout' : ∀ a ∉ defUnitArrs, toArrVals s' a = toArrVals s0 a := by
      intro a ha
      have : toArrVals s' a = toArrVals s a := by
        cases a <;> first | exact absurd (by decide) ha | rfl
      exact this.trans (hout a ha)
    have hpre' : ∀ i < (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat).k6Base,
        scr'[i]? = vs.scratch_buf[i]? := fun i hi => by
      rw [hsc, ← hL] at hi
      rw [← hscr_eq]; exact hpre i hi
    have hst : toKittenState (k6StateOfScratch L scr') =
        kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat) scr' := by
      rw [toKittenState_ofScratch, hL, hsc]
    refine hQ gu' scr' m' hl'.scratch_ok.glue_used_len
      (by rw [hsc]; exact hl'.scratch_ok.scratch_buf_len) hpre'
      (by rw [← hst, hsc, ← hL]; exact k6HwmClean_iff.mp hhwm')
      (fun P => by rw [← hst, hsc, ← hL]; exact k6Inv_iff.mp (hkinv' P))
      (by rw [← hst]; exact k6TrailSynced_iff.mp hts')
      (by rw [← hst]; exact hlvl')
      (by rw [← hst]; exact hnv')
      (by rw [← hst]; exact hnas') ?_
    have hc := fbExtraFrame_close (s0 := s0) (s := s') hl' hin' hout' hm'
    rwa [hhdr'] at hc

private theorem adapt_kittenAddClause {Γ : Env} {c : FullCfg} {s0 : FullState}
    (hAdd : Γ.Has "kitten_add_clause" step13K6AddClauseSpec) :
    Γ.Has "kitten_add_clause" (kittenAddClauseUnitSpecWith (fbExtraFrame c s0)) := by
  rintro ⟨hp, lits_ptr, sz, ⟨⟩⟩ m Q X
    ⟨h, P, vs, R, hb, hlen, hmin, hlptr, hkinv, hts, hlvl, hnas, hhwm, hsz_le, hsz_bd,
      hlits_bd, hsem, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hl, hin, hout, hm_f⟩ := fbExtraFrame_open hlen hm
  have hsc : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hgu_eq : s.scratch.glue_used = vs.glue_used := hin .glue_used (by decide)
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hin .scratch_buf (by decide)
  have htp_eq : s.core.tmp = vs.tmp_lits := hin .tmp_lits (by decide)
  rw [hsc] at hmin hkinv hts hlvl hnas hhwm hlits_bd
  let L := k6LayoutOfCap c.scratch_cap hmin c.hscr
  have hL : toKittenLayout L = kittenLayoutOfCap c.scratch_cap :=
    toKittenLayout_k6LayoutOfCap hmin c.hscr
  have hst0 : toKittenState (k6StateOfScratch L s.scratch.scratch_buf) =
      kittenStateOfScratch (kittenLayoutOfCap c.scratch_cap) vs.scratch_buf := by
    rw [toKittenState_ofScratch, hL, hscr_eq]
  have hsplit := fb_addClause_split hm_f
  refine hAdd (c.hdr, lits_ptr, sz, ()) m Q X
    ⟨c, s, P, L, s.scratch.scratch_buf, s.scratch.glue_used, s.core.tmp,
      fbAddClauseOuter c s ⋆ R, rfl, hl, rfl, rfl,
      k6LayoutOfCap_scrLen hmin c.hscr, rfl,
      k6Inv_iff.mpr (by rw [hL, hst0]; exact hkinv),
      k6TrailSynced_iff.mpr (by rw [hst0]; exact hts),
      by change (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).lvl = 0#32
         rw [hst0]; exact hlvl,
      by rw [htp_eq]; exact hsz_le, hsz_bd,
      fun i hi => by
        rw [htp_eq]
        change _ < 2 * (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).nv.toNat
        rw [hst0]; exact hlits_bd i hi,
      by rw [htp_eq]; exact hsem,
      k6HwmClean_iff.mpr (by rw [hL, hgu_eq, hst0]; exact hhwm),
      by rw [hlptr]; exact hsplit, ?_⟩
  intro ok scr' gu' m'
  dsimp only
  intro hl' hpre _ hhwm' hkinv' hts' hlvl' hnv' hnas' _ _ _ _ hm'
  rw [hlptr] at hm'
  have hm_j := fb_addClause_join hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with scratch_buf := scr', glue_used := gu' } }
  have hhdr' : toFullHdr c s' = toFullHdr c s := rfl
  have hin' : ∀ a ∈ defUnitArrs,
      toArrVals s' a = { vs with glue_used := gu', scratch_buf := scr' } a := by
    intro a ha; cases a with
    | glue_used | scratch_buf => rfl
    | _ => exact hin _ ha
  have hout' : ∀ a ∉ defUnitArrs, toArrVals s' a = toArrVals s0 a := by
    intro a ha
    have : toArrVals s' a = toArrVals s a := by
      cases a <;> first | exact absurd (by decide) ha | rfl
    exact this.trans (hout a ha)
  have hst' : toKittenState (k6StateOfScratch L scr') =
      kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat) scr' := by
    rw [toKittenState_ofScratch, hL, hsc]
  refine hQ ok gu' scr' m' hl'.scratch_ok.glue_used_len
    (by rw [hsc]; exact hl'.scratch_ok.scratch_buf_len)
    (fun i hi => by rw [hsc, ← hL] at hi; rw [← hscr_eq]; exact hpre i hi)
    (by rw [← hst', hsc, ← hL]; exact k6HwmClean_iff.mp hhwm')
    (by rw [← hst', hsc, ← hL]; exact k6Inv_iff.mp hkinv')
    (by rw [← hst']; exact k6TrailSynced_iff.mp hts')
    (by rw [← hst']; exact hlvl')
    (by rw [← hst', hsc, ← hst0]; exact hnv')
    (by rw [← hst']; change (k6StateOfScratch L scr').nassump = 0#32
        rw [hnas']
        change (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).nassump = 0#32
        rw [hst0]; exact hnas) ?_
  have hc := fbExtraFrame_close (s0 := s0) (s := s') hl' hin' hout' hm_j
  rwa [hhdr'] at hc

private theorem adapt_kittenSolve {Γ : Env} {c : FullCfg} {s0 : FullState}
    (hSolve : Γ.Has "kitten_solve" step13K6SolveSpec) :
    Γ.Has "kitten_solve" (kittenSolveUnitSpecWith (fbExtraFrame c s0)) := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X ⟨h, P, vs, R, hb, hlen, hmin, hkinv, hnas, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hl, hin, hout, hm_f⟩ := fbExtraFrame_open hlen hm
  have hsc : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hin .scratch_buf (by decide)
  rw [hsc] at hmin hkinv hnas
  let L := k6LayoutOfCap c.scratch_cap hmin c.hscr
  have hL : toKittenLayout L = kittenLayoutOfCap c.scratch_cap :=
    toKittenLayout_k6LayoutOfCap hmin c.hscr
  have hst0 : toKittenState (k6StateOfScratch L s.scratch.scratch_buf) =
      kittenStateOfScratch (kittenLayoutOfCap c.scratch_cap) vs.scratch_buf := by
    rw [toKittenState_ofScratch, hL, hscr_eq]
  refine hSolve (c.hdr, tick_lim, ()) m Q X
    ⟨c, s, P, L, R, rfl, hl, k6LayoutOfCap_scrLen hmin c.hscr, rfl,
      k6Inv_iff.mpr (by rw [hL, hst0]; exact hkinv), hm_f, ?_⟩
  intro r fuel' scr' m'
  dsimp only
  intro hl' hfuel hpre _ _ _ _ _ hassump _ _ _ hunsat hm'
  let s' : FullState :=
    { s with core := { s.core with fuel := fuel' }
             scratch := { s.scratch with scratch_buf := scr' } }
  have hhdr' : toFullHdr c s' = (toFullHdr c s).set_fuel fuel' := by cases s; rfl
  have hin' : ∀ a ∈ defUnitArrs,
      toArrVals s' a = { vs with scratch_buf := scr' } a := by
    intro a ha; cases a with
    | scratch_buf => rfl
    | _ => exact hin _ ha
  have hout' : ∀ a ∉ defUnitArrs, toArrVals s' a = toArrVals s0 a := by
    intro a ha
    have : toArrVals s' a = toArrVals s a := by
      cases a <;> first | exact absurd (by decide) ha | rfl
    exact this.trans (hout a ha)
  have hass_nil : k6AssumpLitsS L scr' = [] := by
    rw [hassump]
    unfold k6AssumpLitsS k6AssumpLits
    have hna0 : (k6StateOfScratch L s.scratch.scratch_buf).nassump = 0#32 := by
      change (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).nassump = 0#32
      rw [hst0]; exact hnas
    rw [hna0]; rfl
  have hunsat' : r = 20#64 → ∀ β, ¬ P β := fun hr20 β hP => by
    have hbad := hunsat hr20 β hP
    rw [hass_nil] at hbad
    exact hbad (by unfold unitsCnf; simp [CNF.Sat])
  refine hQ r fuel' scr' m' (by rw [hsc]; exact hl'.scratch_ok.scratch_buf_len) hfuel
    (fun i hi => by rw [hsc, ← hL] at hi; rw [← hscr_eq]; exact hpre i hi) hunsat' ?_
  have hc := fbExtraFrame_close (s0 := s0) (s := s') hl' hin' hout' hm'
  rwa [hhdr'] at hc

private theorem adapt_assignAtLevel0 {Γ : Env} {c : FullCfg} {s0 : FullState}
    (hAssign : Γ.Has "kissat_assign_at_level" fullAssignLvlSpec) :
    Γ.Has "kissat_assign_at_level" (fbAssignUnitSpecWith (fbExtraFrame c s0)) := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlit, hte, hval0, halvl, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hl, hin, hout, hm_f⟩ := fbExtraFrame_open hlen hm
  have hmv := hdr_max_vars_toNat c s
  have hcv := hdr_cur_vars_toNat hl
  have hte_s := hdr_trail_end_toNat hl
  have hvals_eq : s.core.vals = vs.values := hin .values (by decide)
  rw [hcv] at hlit
  rw [hte_s, hcv] at hte
  have hcv_le : s.core.cur_vars ≤ c.max_vars := hl.core_ok.cur_vars_le
  have hnot_guard : ¬ (s.core.cur_vars ≤ lit.toNat / 2 ∨ c.max_vars ≤ s.core.trail_end ∨
      s.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8) := by
    intro hbad
    rcases hbad with h1 | h2 | h3
    · omega
    · omega
    · rw [hvals_eq] at h3; exact h3 hval0
  refine hAssign (c.hdr, lit, rsn, alvl, ()) m Q X ⟨c, s, R, rfl, hl, hm_f, ?_⟩
  rw [ite_eq_right hnot_guard]
  subst halvl
  dsimp only
  intro flags' unass' phases' m' hfl hph hm'
  let s' : FullState :=
    { s with
      core :=
        { s.core with
          vals := (s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
          flags := flags', lvl := s.core.lvl.set (lit.toNat / 2) 0#32
          rsns := s.core.rsns.set (lit.toNat / 2) 0xFFFFFFFF#32
          trl := s.core.trl.set s.core.trail_end lit
          trail_pos := s.core.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.trail_end)
          trail_end := s.core.trail_end + 1
          unassigned := unass', unflushed := s.core.unflushed + 1#64 }
      scratch := { s.scratch with phases := phases' } }
  have hl' : s'.LengthsOk c :=
    ⟨{ hl.core_ok with
      vals_len := by simp [s', hl.core_ok.vals_len]
      flags_len := hfl
      lvl_len := by simp [s', hl.core_ok.lvl_len]
      rsns_len := by simp [s', hl.core_ok.rsns_len]
      trl_len := by simp [s', hl.core_ok.trl_len]
      trail_pos_len := by simp [s', hl.core_ok.trail_pos_len]
      propagated_le := by have := hl.core_ok.propagated_le; dsimp only [s']; omega
      trail_end_le := by dsimp only [s']; omega },
     { hl.scratch_ok with phases_len := hph }⟩
  have hte_inc : BitVec.ofNat 64 (s.core.trail_end + 1) = (toFullHdr c s).trail_end + 1#64 :=
    BitVec.ofNat_add s.core.trail_end 1
  have hhdr' : toFullHdr c s' =
      (((toFullHdr c s).set_trail_end ((toFullHdr c s).trail_end + 1#64)).set_unassigned
        unass').set_unflushed (s.core.unflushed + 1#64) := by
    rw [← hte_inc]; cases s; rfl
  let vs' : ArrVals :=
    { vs with
      values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
      flags := flags', level := vs.level.set (lit.toNat / 2) 0#32
      reason := vs.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
      trail := vs.trail.set (toFullHdr c s).trail_end.toNat lit
      trail_pos := vs.trail_pos.set (lit.toNat / 2)
        (BitVec.ofNat 32 (toFullHdr c s).trail_end.toNat)
      phases := phases' }
  have hin' : ∀ a ∈ defUnitArrs, toArrVals s' a = vs' a := by
    intro a ha; cases a with
    | values =>
      change (s.core.vals.set _ _).set _ _ = (vs.values.set _ _).set _ _
      rw [hvals_eq]
    | flags => rfl
    | level =>
      have h1 : s.core.lvl = vs.level := hin .level (by decide)
      change s.core.lvl.set _ _ = vs.level.set _ _; rw [h1]
    | reason =>
      have h1 : s.core.rsns = vs.reason := hin .reason (by decide)
      change s.core.rsns.set _ _ = vs.reason.set _ _; rw [h1]
    | trail =>
      have h1 : s.core.trl = vs.trail := hin .trail (by decide)
      change s.core.trl.set _ _ = vs.trail.set _ _; rw [h1, hte_s]
    | trail_pos =>
      have h1 : s.core.trail_pos = vs.trail_pos := hin .trail_pos (by decide)
      change s.core.trail_pos.set _ _ = vs.trail_pos.set _ _; rw [h1, hte_s]
    | phases => rfl
    | _ => exact hin _ ha
  have hout' : ∀ a ∉ defUnitArrs, toArrVals s' a = toArrVals s0 a := by
    intro a ha
    have : toArrVals s' a = toArrVals s a := by
      cases a <;> first | exact absurd (by decide) ha | rfl
    exact this.trans (hout a ha)
  refine hQ flags' phases' unass' (s.core.unflushed + 1#64) m' (by rw [hmv]; exact hfl)
    (by rw [hmv]; exact hph) ?_
  have hc := fbExtraFrame_close (s0 := s0) (s := s') hl' hin' hout' hm'
  simpa only [hhdr'] using hc

/-! ## 4. Row 9 Public Compatibility Theorem (`kissat_def_certify_unit_impl`) -/

public theorem kissat_def_certify_unit_impl (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" m6MaxVSpec)
    (hInit : Γ.Has "kitten_init" step13K6InitSpec)
    (hAdd : Γ.Has "kitten_add_clause" step13K6AddClauseSpec)
    (hSolve : Γ.Has "kitten_solve" step13K6SolveSpec)
    (hAssign : Γ.Has "kissat_assign_at_level" fullAssignLvlSpec) :
    ∀ a m Q X, fidBveCertifyUnitSpec a m Q X →
      Func.wp Γ kissat_def_certify_unit_body a m Q X := by
  rintro ⟨hp, v, unit, side_off, side_cnt, side_mask, ⟨⟩⟩ m0 Q X
    ⟨c, F0, F_cur, s0, R, rfl, hdw0, htmk0, h8k, hunit, hcnt, hoff, hmask, hcnt_m7,
      hent, hm0, hQ⟩
  have hcv0 : (toFullHdr c s0).cur_vars.toNat = s0.core.cur_vars := hdr_cur_vars_toNat hdw0.1
  have hte0 : (toFullHdr c s0).trail_end.toNat = s0.core.trail_end := hdr_trail_end_toNat hdw0.1
  have hsc0 : (toFullHdr c s0).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s0
  have hMaxV' : Γ.Has "kitten_max_vars" kittenMaxVarsSpec :=
    fun a m Q X h => hMaxV a m Q X (kittenMaxVarsSpec_le_m6 a m Q X h)
  refine kissat_def_certify_unit_wp_framed Γ (fbExtraFrame c s0) (fbExtraFrame_ops c s0)
    hMaxV' (adapt_kittenInit hInit) (adapt_kittenAddClause hAdd)
    (adapt_kittenSolve hSolve) (adapt_assignAtLevel0 hAssign)
    (c.hdr, v, unit, side_off, side_cnt, side_mask, ()) m0 Q X
    ⟨toFullHdr c s0, F_cur, toArrVals s0, R,
      fullDenseInvW_to_defHdrBounds hdw0,
      lengthsOk_to_defArrLensOk hdw0.1 (by decide),
      by rw [hcv0, hte0]; exact fullDenseInvW_to_defValsOk hdw0,
      by rw [hcv0]; exact (tmkZeroArr_iff s0).mpr htmk0,
      by rw [hsc0]; exact h8k, by rw [hcv0]; exact hunit,
      hcnt, hoff, hmask, hcnt_m7,
      fun i hi => by rw [hcv0]; exact fullBveEntryOkW_to_defEntryOk hdw0 (hent i hi),
      fbExtraFrame_close hdw0.1 (fun _ _ => rfl) (fun _ _ => rfl) hm0, ?_⟩
  intro ok h' vs' m' hext htmk' hpre' hm'
  obtain ⟨s', hh', hin', hout', hdw', hcv', har', hal', hfl'⟩ :=
    defUnitExt_preserves_fullDenseInvW (allowLm := false) (as := defUnitArrs)
      (fun _ => rfl) (fun h => Bool.noConfusion h) hdw0 hext
  subst hh'
  rcases sep_mid_prop_elim hm' with ⟨_, hm1⟩
  have hm_f : (FullMem c s' ⋆ R) m' := by
    rw [fullMem_eq_arrs c s' defUnitArrs defUnitArrs_nodup,
      ArrSet.congr_vals hin', arrRest_congr_out (s := s0) (s' := s') rfl hout']
    exact hm1
  have htmk_eq : s'.scratch.tarjan_mark = vs'.tarjan_mark := hin' .tarjan_mark (by decide)
  have hscr_eq : s'.scratch.scratch_buf = vs'.scratch_buf := hin' .scratch_buf (by decide)
  exact hQ ok s' m' hdw'
    ((tmkZeroArr_iff s').mp (by rw [htmk_eq, hcv', ← hcv0]; exact htmk'))
    hcv' har' hal' hfl'
    (fun i hi => by rw [hscr_eq]; exact hpre' i hi)
    hm_f

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFb
