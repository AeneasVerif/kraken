/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Gates.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Definition.Inv
import LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7bHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_find_definition_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_find_gates_fallback
import LeanQbe.T.Logic.MemLemmas

/-!
# Definition DM7b Legacy Compatibility Shim (`Proof.Definition.ShimM7b`)

Adapts the canonical FrameCalc WP proofs for rows `10–11` (`kissat_find_definition_fallback`,
`kissat_find_gates_fallback`) to `Proof.Definition.Spec.fullBveGatesM7Spec` against
`Proof.Gates.Spec` rows `0, 1, 5, 7` and `fidBveCertifyUnitSpec`.
Produces `FullDenseInvW` strictly via named `Inv` / `ShimCommon` lemmas (`0` witness constructors).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Definition.ShimM7b

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Gates
open LeanQbe.T.Examples.Kissat.Proof.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
open LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon
open LeanQbe.T.Examples.Kissat.Proofs.Definition

/-! ## 1. Header Arithmetic, `FullMem` Carving & Shared `denseArrFrame` -/

private theorem ofNat64_toNat_of_lt {n : Nat} (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem hdr_max_vars_toNat (c : FullCfg) (s : FullState) :
    (toFullHdr c s).max_vars.toNat = c.max_vars := by
  have hd : Ref.dimacsBound = 2 ^ 28 := rfl
  have := c.hmaxv
  exact ofNat64_toNat_of_lt (by omega)

private theorem hdr_scratch_cap_toNat (c : FullCfg) (s : FullState) :
    (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := by
  have hd : Ref.dimacsBound = 2 ^ 28 := rfl
  have := c.hscr
  exact ofNat64_toNat_of_lt (by omega)

private theorem hdr_cur_vars_toNat {c : FullCfg} {s : FullState} (hl : s.LengthsOk c) :
    (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := by
  have hd : Ref.dimacsBound = 2 ^ 28 := rfl
  have := hl.core_ok.cur_vars_le; have := c.hmaxv
  exact ofNat64_toNat_of_lt (by omega)

private theorem hdr_trail_end_toNat {c : FullCfg} {s : FullState} (hl : s.LengthsOk c) :
    (toFullHdr c s).trail_end.toNat = s.core.trail_end := by
  have hd : Ref.dimacsBound = 2 ^ 28 := rfl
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

private theorem sep_mid_elim {α : Type _} {A R : Mem 64 → Prop} {P : α → Prop}
    {F : α → Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (fun m1 => ∃ x, P x ∧ F x m1) ⋆ R) m) :
    ∃ x, P x ∧ (A ⋆ F x ⋆ R) m := by
  rw [sep_iff] at hm
  rcases hm with ⟨m1, m2, hu1, hi1, h1, hR⟩
  rw [sep_iff] at h1
  rcases h1 with ⟨m3, m4, hu2, hi2, hA, ⟨x, hP, hF⟩⟩
  exact ⟨x, hP, sep_iff.mpr ⟨m1, m2, hu1, hi1, sep_iff.mpr ⟨m3, m4, hu2, hi2, hA, hF⟩, hR⟩⟩

private theorem sep_mid_intro {α : Type _} {A R : Mem 64 → Prop} {P : α → Prop}
    {F : α → Mem 64 → Prop} {m : Mem 64} (x : α) (hP : P x) (hm : (A ⋆ F x ⋆ R) m) :
    (A ⋆ (fun m1 => ∃ y, P y ∧ F y m1) ⋆ R) m := by
  rw [sep_iff] at hm
  rcases hm with ⟨m1, m2, hu1, hi1, h1, hR⟩
  rw [sep_iff] at h1
  rcases h1 with ⟨m3, m4, hu2, hi2, hA, hF⟩
  exact sep_iff.mpr ⟨m1, m2, hu1, hi1, sep_iff.mpr ⟨m3, m4, hu2, hi2, hA, ⟨x, hP, hF⟩⟩, hR⟩

private def legacyEntry {c : FullCfg} {F0 : CNF Nat} (F_cur : List (List Nat)) (s0 : FullState)
    (_ : FullDenseInvW c F0 F_cur s0) :
    List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop :=
  fun F' h vs lit w =>
    F' = F_cur ∧ h.cur_vars.toNat = s0.core.cur_vars ∧ vs.arena = s0.core.arena ∧
    FullBveEntryOkW F_cur s0 lit w

private theorem legacyEntry_ops {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 : FullState} (hdw0 : FullDenseInvW c F0 F_cur s0) :
    DefEntryOps (legacyEntry F_cur s0 hdw0) where
  to_def he := by
    rw [he.1, he.2.1, he.2.2.1]
    exact fullBveEntryOkW_to_defEntryOk hdw0 he.2.2.2
  pres_core hcv _ har he :=
    ⟨he.1, by rw [hcv]; exact he.2.1, by rw [har]; exact he.2.2.1, he.2.2.2⟩

private def coreRel : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop :=
  fun _ st1 st2 =>
    st1.1.CfgEq st2.1 ∧ st2.1.cur_vars = st1.1.cur_vars ∧
    st2.1.arena_len = st1.1.arena_len ∧ st2.2.arena = st1.2.arena ∧
    st2.1.fuel.toNat ≤ st1.1.fuel.toNat

private theorem coreRel_unitOps : DefUnitPostOps coreRel where
  refl _ _ := ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  trans h12 h23 :=
    ⟨h12.1.trans h23.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
      h23.2.2.2.1.trans h12.2.2.2.1, Nat.le_trans h23.2.2.2.2 h12.2.2.2.2⟩
  of_workScr hfl _ _ _ _ _ := ⟨rfl, rfl, rfl, rfl, hfl⟩
  fuel_le h := h.2.2.2.2

private theorem coreRel_gatesOps : DefGatesPostOps coreRel where
  to_unit := coreRel_unitOps
  of_litMarkScr _ _ _ := ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  of_scr _ _ := ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

private theorem coreRel_of_states {F' : List (List Nat)} {c : FullCfg} {s s' : FullState}
    {vs : ArrVals} (har_vs : vs.arena = s.core.arena)
    (hcv : s'.core.cur_vars = s.core.cur_vars) (har : s'.core.arena = s.core.arena)
    (hal : s'.core.arena_len = s.core.arena_len)
    (hfl : s'.core.fuel.toNat ≤ s.core.fuel.toNat) :
    coreRel F' (toFullHdr c s, vs) (toFullHdr c s', toArrVals s') :=
  ⟨rfl, congrArg (BitVec.ofNat 64) hcv, congrArg (BitVec.ofNat 64) hal,
    har.trans har_vs.symm, hfl⟩

private def denseArrFrame (as : List ArrayFieldTag) (c : FullCfg) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (s0 : FullState) :
    BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop :=
  fun hp h vs m =>
    ∃ s : FullState,
      (hp = c.hdr ∧ h = toFullHdr c s ∧ (∀ a ∈ as, toArrVals s a = vs a) ∧
        FullDenseInvW c F0 F_cur s ∧
        s.core.cur_vars = s0.core.cur_vars ∧ s.core.arena = s0.core.arena ∧
        s.core.arena_len = s0.core.arena_len ∧ s.core.fuel.toNat ≤ s0.core.fuel.toNat) ∧
      arrRest c s as m

private theorem denseArrFrame_open {as : List ArrayFieldTag} (hnd : as.Nodup)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s0 : FullState}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ denseArrFrame as c F0 F_cur s0 hp h vs ⋆ R) m) :
    ∃ s : FullState,
      hp = c.hdr ∧ h = toFullHdr c s ∧ (∀ a ∈ as, toArrVals s a = vs a) ∧
      FullDenseInvW c F0 F_cur s ∧
      s.core.cur_vars = s0.core.cur_vars ∧ s.core.arena = s0.core.arena ∧
      s.core.arena_len = s0.core.arena_len ∧ s.core.fuel.toNat ≤ s0.core.fuel.toNat ∧
      (FullMem c s ⋆ R) m := by
  obtain ⟨s, ⟨rfl, rfl, hag, hdw, hcv, har, hal, hfl⟩, hm'⟩ := sep_mid_elim hm
  refine ⟨s, rfl, rfl, hag, hdw, hcv, har, hal, hfl, ?_⟩
  rw [fullMem_eq_arrs c s as hnd, ArrSet.congr_vals hag]
  exact hm'

private theorem denseArrFrame_close {as : List ArrayFieldTag} (hnd : as.Nodup)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s0 s : FullState}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hag : ∀ a ∈ as, toArrVals s a = vs a) (hdw : FullDenseInvW c F0 F_cur s)
    (hcv : s.core.cur_vars = s0.core.cur_vars) (har : s.core.arena = s0.core.arena)
    (hal : s.core.arena_len = s0.core.arena_len) (hfl : s.core.fuel.toNat ≤ s0.core.fuel.toNat)
    (hm : (FullMem c s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) as vs ⋆
      denseArrFrame as c F0 F_cur s0 c.hdr (toFullHdr c s) vs ⋆ R) m := by
  rw [fullMem_eq_arrs c s as hnd, ArrSet.congr_vals hag] at hm
  exact sep_mid_intro s ⟨rfl, rfl, hag, hdw, hcv, har, hal, hfl⟩ hm

private theorem denseArrFrame_unitOps (allowLm : Bool) {as : List ArrayFieldTag}
    (hallow_as : allowLm = false → as = defUnitArrs)
    (hallow_g : allowLm = true → as = defGatesArrs)
    (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s0 : FullState) :
    DefUnitFrameOps (denseArrFrame as c F0 F_cur s0) where
  pres_workScr {hp h vs fuel' tmp' wsort' tmk' gu' scr' m}
      hf ht hw htm hgu hs hm := by
    rcases hm with ⟨s, ⟨rfl, rfl, hag, hdw, hcv, har, hal, hfl⟩, hm_rest⟩
    have hstep : DefUnitStep F_cur allowLm (toFullHdr c s, vs)
        ((toFullHdr c s).set_fuel fuel',
          { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk',
                    glue_used := gu', scratch_buf := scr' }) :=
      DefUnitStep.workScr fuel' tmp' wsort' tmk' gu' scr' hf ht hw htm hgu hs
    obtain ⟨s', hh', hag', hout', hdw', hcv', har', hal', hfl'⟩ :=
      defUnitStep_preserves_fullDenseInvW hallow_as hallow_g hdw hag hstep
    have hrest : arrRest c s' as = arrRest c s as := by
      unfold arrRest
      have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s') := by rw [← hh']; rfl
      rw [ArrSet.congr_hdr (h := toFullHdr c s) (h' := toFullHdr c s') hcfg]
      congr 1
      exact ArrSet.congr_vals fun a ha => by
        simp only [List.mem_filter, decide_eq_true_eq] at ha
        exact hout' a ha.2
    exact ⟨s', ⟨rfl, hh', hag', hdw', hcv'.trans hcv, har'.trans har, hal'.trans hal,
      Nat.le_trans hfl' hfl⟩, by rw [hrest]; exact hm_rest⟩

/-! ## 2. Row 10: `kissat_find_definition_fallback_impl` -/

private theorem adapt_certify_unit {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState} (hdw0 : FullDenseInvW c F0 F_cur s0)
    (h_cert : Γ.Has "kissat_def_certify_unit" fidBveCertifyUnitSpec) :
    Γ.Has "kissat_def_certify_unit"
      (defCertifyUnitSpecWith (legacyEntry F_cur s0 hdw0) coreRel
        (denseArrFrame defUnitArrs c F0 F_cur s0)) := by
  rintro ⟨hp, v, unit, soff, scnt, smask, ⟨⟩⟩ m Q X
    ⟨h, _F_cur', vs, R, _, _, _, htmk, h8k, hunit, hscnt, hsoff, hsm, hsm7, hent, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hag, hdw, hcv, har, hal, hfl, hm_f⟩ :=
    denseArrFrame_open defUnitArrs_nodup hm
  have hcv_s : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := hdr_cur_vars_toNat hdw.1
  have hsc_s : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  have htmk_eq : s.scratch.tarjan_mark = vs.tarjan_mark := hag .tarjan_mark (by decide)
  refine h_cert (c.hdr, v, unit, soff, scnt, smask, ()) m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw,
      (tmkZeroArr_iff s).mp (by rw [htmk_eq, ← hcv_s]; exact htmk),
      by rw [← hsc_s]; exact h8k, by rw [← hcv_s]; exact hunit, hscnt, hsoff, hsm, hsm7,
      fun i hi => by
        rw [hscr_eq]; exact m8_bveEntry_congr_core (hent i hi).2.2.2 hcv har hal,
      hm_f, ?_⟩
  intro ok s' m' hdw' htmk' hcv' har' hal' hfl' hpres' hm'
  refine hQ ok (toFullHdr c s') (toArrVals s') m'
    (coreRel_of_states (hag .arena (by decide)).symm hcv' har' hal' hfl')
    (by rw [hcv_s, ← hcv']; exact (tmkZeroArr_iff s').mpr htmk')
    (fun i hi => by rw [← hscr_eq]; exact hpres' i hi)
    rfl (lengthsOk_to_defArrLensOk hdw'.1 defUnitArrs_sub_gates)
    (denseArrFrame_close defUnitArrs_nodup (fun _ _ => rfl) hdw'
      (hcv'.trans hcv) (har'.trans har) (hal'.trans hal) (Nat.le_trans hfl' hfl) hm')

public theorem kissat_find_definition_fallback_impl (Γ : Env)
    (h_watch : Γ.Has "kissat_def_kitten_watch_fallback" fullK6WatchM7Spec)
    (h_solve : Γ.Has "kissat_def_kitten_solve_fallback" fullK6SolveM7Spec)
    (h_core : Γ.Has "kissat_def_kitten_core_fallback" fullK6CoreM7Spec)
    (h_cert : Γ.Has "kissat_def_certify_unit" fidBveCertifyUnitSpec) :
    ∀ a m Q X, fullBveGatesM7Spec a m Q X →
      Func.wp Γ kissat_find_definition_fallback_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m0 Q X
    ⟨c, F0, F_cur, s0, R, rfl, hdw0, htmk0, h1088, hv, hnp, hnn, hpos, hneg, hm0, hQ⟩
  have hcv0 : (toFullHdr c s0).cur_vars.toNat = s0.core.cur_vars := hdr_cur_vars_toNat hdw0.1
  have hte0 : (toFullHdr c s0).trail_end.toNat = s0.core.trail_end := hdr_trail_end_toNat hdw0.1
  have hsc0 : (toFullHdr c s0).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s0
  have h_w' : Γ.Has "kissat_def_kitten_watch_fallback" defKittenWatchFallbackSpec :=
    fun a m Q X h => h_watch a m Q X (watch_fallback_legacy_le a m Q X h)
  have h_s' : Γ.Has "kissat_def_kitten_solve_fallback" defKittenSolveFallbackSpec :=
    fun a m Q X h => h_solve a m Q X (solve_fallback_legacy_le a m Q X h)
  have h_c' : Γ.Has "kissat_def_kitten_core_fallback" defKittenCoreFallbackSpec :=
    fun a m Q X h => h_core a m Q X (core_fallback_legacy_le a m Q X h)
  refine kissat_find_definition_fallback_wp_framed Γ
    (legacyEntry F_cur s0 hdw0) (legacyEntry_ops hdw0) coreRel coreRel_unitOps
    (denseArrFrame defUnitArrs c F0 F_cur s0)
    (denseArrFrame_unitOps false (fun _ => rfl) (fun h => absurd h (by decide))
      c F0 F_cur s0)
    h_w' h_s' h_c' (adapt_certify_unit hdw0 h_cert)
    (c.hdr, v, np, nn, ()) m0 Q X
    ⟨toFullHdr c s0, F_cur, toArrVals s0, R, fullDenseInvW_to_defHdrBounds hdw0,
      lengthsOk_to_defArrLensOk hdw0.1 defUnitArrs_sub_gates,
      by rw [hcv0, hte0]; exact fullDenseInvW_to_defValsOk hdw0,
      by rw [hcv0]; exact (tmkZeroArr_iff s0).mpr htmk0,
      by rw [hsc0]; exact h1088, by rw [hcv0]; exact hv, hnp, hnn,
      fun i hi => ⟨rfl, hcv0, rfl, hpos i hi⟩, fun j hj => ⟨rfl, hcv0, rfl, hneg j hj⟩,
      denseArrFrame_close defUnitArrs_nodup (fun _ _ => rfl) hdw0
        rfl rfl rfl (Nat.le_refl _) hm0, ?_⟩
  intro h' vs' m' _ htmk' hsp hsn hm'
  obtain ⟨s', _, _, hag', hdw', hcv', har', hal', hfl', hm_f⟩ :=
    denseArrFrame_open defUnitArrs_nodup hm'
  have hscr_eq : s'.scratch.scratch_buf = vs'.scratch_buf := hag' .scratch_buf (by decide)
  have htmk_eq : s'.scratch.tarjan_mark = vs'.tarjan_mark := hag' .tarjan_mark (by decide)
  refine hQ s' m' hdw' ?_ hcv' har' hal' hfl'
    (fun i hi => by rw [hscr_eq]; exact hsp i hi)
    (fun j hj => by rw [hscr_eq]; exact hsn j hj) hm_f
  exact (tmkZeroArr_iff s').mp (by rw [htmk_eq, hcv', ← hcv0]; exact htmk')

/-! ## 3. Row 11: `kissat_find_gates_fallback_impl` -/

private theorem gatesCallFrame_open {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 : FullState} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs ⋆
      m7bGatesCallFrame (denseArrFrame defGatesArrs c F0 F_cur s0) hp h vs ⋆ R) m) :
    ∃ s : FullState,
      hp = c.hdr ∧ h = toFullHdr c s ∧ (∀ a ∈ defGatesArrs, toArrVals s a = vs a) ∧
      FullDenseInvW c F0 F_cur s ∧
      s.core.cur_vars = s0.core.cur_vars ∧ s.core.arena = s0.core.arena ∧
      s.core.arena_len = s0.core.arena_len ∧ s.core.fuel.toNat ≤ s0.core.fuel.toNat ∧
      (FullMem c s ⋆ R) m := by
  have hm_g : (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs ⋆
      denseArrFrame defGatesArrs c F0 F_cur s0 hp h vs ⋆ R) m := by
    rw [defGatesArrs_carve_gateCall]
    unfold m7bGatesCallFrame at hm
    simpa only [sep_assoc] using hm
  exact denseArrFrame_open defGatesArrs_nodup hm_g

private theorem gatesCallFrame_close {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 s : FullState} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hag : ∀ a ∈ defGatesArrs, toArrVals s a = vs a) (hdw : FullDenseInvW c F0 F_cur s)
    (hcv : s.core.cur_vars = s0.core.cur_vars) (har : s.core.arena = s0.core.arena)
    (hal : s.core.arena_len = s0.core.arena_len) (hfl : s.core.fuel.toNat ≤ s0.core.fuel.toNat)
    (hm : (FullMem c s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) defGateCallArrs vs ⋆
      m7bGatesCallFrame (denseArrFrame defGatesArrs c F0 F_cur s0) c.hdr
        (toFullHdr c s) vs ⋆ R) m := by
  have hm_g := denseArrFrame_close defGatesArrs_nodup hag hdw hcv har hal hfl hm
  rw [defGatesArrs_carve_gateCall] at hm_g
  unfold m7bGatesCallFrame
  simpa only [sep_assoc] using hm_g

private theorem adapt_equiv_gates {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState}
    (h_eq : Γ.Has "kissat_find_equivalence_gate_fallback" fullBveFindEquivM7Spec) :
    Γ.Has "kissat_find_equivalence_gate_fallback"
      (findEquivGateM7SpecWith (m7bGatesCallFrame (denseArrFrame defGatesArrs c F0 F_cur s0))) := by
  rintro ⟨hp, np, nn, ⟨⟩⟩ m Q X ⟨h, vs, R, _, _, _, h1088, hnp, hnn, hpos, hneg, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hag, hdw, hcv, har, hal, hfl, hm_f⟩ := gatesCallFrame_open hm
  have hcv_s : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := hdr_cur_vars_toNat hdw.1
  have hsc_s : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hmv_s : (toFullHdr c s).max_vars.toNat = c.max_vars := hdr_max_vars_toNat c s
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  refine h_eq (c.hdr, np, nn, ()) m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw, by rw [← hsc_s]; exact h1088, hnp, hnn,
      fun i hi => by rw [hscr_eq, ← hcv_s]; exact hpos i hi,
      fun j hj => by rw [hscr_eq, ← hcv_s]; exact hneg j hj, hm_f, ?_⟩
  intro ok lm' scr' m'
  dsimp only
  intro hdw' hscr_len hpres hm'
  let s' : FullState :=
    { s with core := { s.core with lit_mark := lm' }
             scratch := { s.scratch with scratch_buf := scr' } }
  have hag' : ∀ a ∈ defGatesArrs,
      toArrVals s' a = { vs with lit_mark := lm', scratch_buf := scr' } a := by
    intro a ha; cases a with
    | lit_mark | scratch_buf => rfl
    | _ => exact hag _ ha
  refine hQ ok lm' scr' m'
    (by rw [hmv_s]; exact hdw'.1.core_ok.lit_mark_len)
    (fullDenseInvW_to_litMarkClear hdw')
    ⟨by rw [← hscr_eq, hdw.1.scratch_ok.scratch_buf_len]; exact hscr_len,
     fun i hi hwin => by
       rw [← hscr_eq] at hi ⊢
       exact hpres i (by rw [← hdw.1.scratch_ok.scratch_buf_len]; exact hi) hwin⟩
    (gatesCallFrame_close (s := s') hag' hdw' hcv har hal hfl hm')

private theorem m7_and_off_eq (lit : BitVec 32) :
    ((lit &&& 1#32) <<< 9).toNat = (if (lit &&& 1#32) ≠ 0#32 then gatesM7.half else 0) ∧
    (512#32 - ((lit &&& 1#32) <<< 9)).toNat =
      (if (lit &&& 1#32) ≠ 0#32 then 0 else gatesM7.half) := by
  have h1 : lit &&& 1#32 = 0#32 ∨ lit &&& 1#32 = 1#32 := by
    have hlt : (lit &&& 1#32).toNat < 2 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq (by rw [show (0#32 : BitVec 32).toNat = 0 from rfl]; omega)
    · right; exact BitVec.eq_of_toNat_eq h1
  rcases h1 with h0 | h1
  · rw [h0]; constructor <;> decide
  · rw [h1]; constructor <;> decide

private theorem adapt_and_gates {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState} (hdw0 : FullDenseInvW c F0 F_cur s0)
    (h_and : Γ.Has "kissat_find_and_gate_fallback" fullBveFindAndM7Spec) :
    Γ.Has "kissat_find_and_gate_fallback"
      (findAndGateM7CallSpecWith (legacyEntry F_cur s0 hdw0)
        (m7bGatesCallFrame (denseArrFrame defGatesArrs c F0 F_cur s0))) := by
  rintro ⟨hp, lit, lit_n, opp_n, ⟨⟩⟩ m Q X
    ⟨h, _F_cur', vs, R, _, _, _, h1088, hlit, hln, hon, hpos, hneg, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hag, hdw, hcv, har, hal, hfl, hm_f⟩ := gatesCallFrame_open hm
  have hcv_s : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := hdr_cur_vars_toNat hdw.1
  have hsc_s : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hmv_s : (toFullHdr c s).max_vars.toNat = c.max_vars := hdr_max_vars_toNat c s
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  obtain ⟨hoff0, hoff1⟩ := m7_and_off_eq lit
  refine h_and (c.hdr, lit, lit_n, opp_n, ()) m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw, by rw [← hsc_s]; exact h1088,
      by rw [← hcv_s]; exact hlit, hln, hon,
      fun i hi => by
        rw [hscr_eq, hoff0]; exact m8_bveEntry_congr_core (hpos i hi).2.2.2 hcv har hal,
      fun j hj => by
        rw [hscr_eq, hoff1]; exact m8_bveEntry_congr_core (hneg j hj).2.2.2 hcv har hal,
      hm_f, ?_⟩
  intro ok lm' scr' m'
  dsimp only
  intro hdw' hscr_len hpres hm'
  let s' : FullState :=
    { s with core := { s.core with lit_mark := lm' }
             scratch := { s.scratch with scratch_buf := scr' } }
  have hag' : ∀ a ∈ defGatesArrs,
      toArrVals s' a = { vs with lit_mark := lm', scratch_buf := scr' } a := by
    intro a ha; cases a with
    | lit_mark | scratch_buf => rfl
    | _ => exact hag _ ha
  refine hQ ok lm' scr' m'
    (by rw [hmv_s]; exact hdw'.1.core_ok.lit_mark_len)
    (fullDenseInvW_to_litMarkClear hdw')
    ⟨by rw [← hscr_eq, hdw.1.scratch_ok.scratch_buf_len]; exact hscr_len,
     fun i hi hwin => by
       rw [← hscr_eq] at hi ⊢
       exact hpres i (by rw [← hdw.1.scratch_ok.scratch_buf_len]; exact hi) hwin⟩
    (gatesCallFrame_close (s := s') hag' hdw' hcv har hal hfl hm')

private theorem adapt_ite_gates {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState} (hdw0 : FullDenseInvW c F0 F_cur s0)
    (h_ite : Γ.Has "kissat_find_if_then_else_gate_fallback" fullBveFindIteM7Spec) :
    Γ.Has "kissat_find_if_then_else_gate_fallback"
      (findIteGateM7CallSpecWith (legacyEntry F_cur s0 hdw0)
        (m7bGatesCallFrame (denseArrFrame defGatesArrs c F0 F_cur s0))) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, _F_cur', vs, R, _, _, _, h1066, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hag, hdw, hcv, har, hal, hfl, hm_f⟩ := gatesCallFrame_open hm
  have hcv_s : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := hdr_cur_vars_toNat hdw.1
  have hsc_s : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  refine h_ite (c.hdr, v, np, nn, ()) m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw, by rw [← hsc_s]; exact h1066,
      by rw [← hcv_s]; exact hv, hnp, hnn,
      fun i hi => by rw [hscr_eq]; exact m8_bveEntry_congr_core (hpos i hi).2.2.2 hcv har hal,
      fun j hj => by rw [hscr_eq]; exact m8_bveEntry_congr_core (hneg j hj).2.2.2 hcv har hal,
      hm_f, ?_⟩
  intro ok scr' m'
  dsimp only
  intro hscr_len hpres hm'
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  have hdw' : FullDenseInvW c F0 F_cur s' := m8_fullDenseInvW_scr hdw hscr_len
  have hag' : ∀ a ∈ defGatesArrs, toArrVals s' a = { vs with scratch_buf := scr' } a := by
    intro a ha; cases a with
    | scratch_buf => rfl
    | _ => exact hag _ ha
  refine hQ ok scr' m'
    ⟨by rw [← hscr_eq, hdw.1.scratch_ok.scratch_buf_len]; exact hscr_len,
     fun i hi hwin => by
       rw [← hscr_eq] at hi ⊢
       exact hpres i (by rw [← hdw.1.scratch_ok.scratch_buf_len]; exact hi) hwin⟩
    (gatesCallFrame_close (s := s') hag' hdw' hcv har hal hfl hm')

private theorem adapt_xor_gates {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState} (hdw0 : FullDenseInvW c F0 F_cur s0)
    (h_xor : Γ.Has "kissat_find_xor_gate" fullBveFindXorM7Spec) :
    Γ.Has "kissat_find_xor_gate"
      (findXorGateM7CallSpecWith (legacyEntry F_cur s0 hdw0)
        (m7bGatesCallFrame (denseArrFrame defGatesArrs c F0 F_cur s0))) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, _F_cur', vs, R, _, _, _, h1088, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hag, hdw, hcv, har, hal, hfl, hm_f⟩ := gatesCallFrame_open hm
  have hcv_s : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := hdr_cur_vars_toNat hdw.1
  have hsc_s : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hmv_s : (toFullHdr c s).max_vars.toNat = c.max_vars := hdr_max_vars_toNat c s
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  refine h_xor (c.hdr, v, np, nn, ()) m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw, by rw [← hsc_s]; exact h1088,
      by rw [← hcv_s]; exact hv, hnp, hnn,
      fun i hi => by rw [hscr_eq]; exact m8_bveEntry_congr_core (hpos i hi).2.2.2 hcv har hal,
      fun j hj => by rw [hscr_eq]; exact m8_bveEntry_congr_core (hneg j hj).2.2.2 hcv har hal,
      hm_f, ?_⟩
  intro ok lm' scr' m'
  dsimp only
  intro hdw' hscr_len hpres hm'
  let s' : FullState :=
    { s with core := { s.core with lit_mark := lm' }
             scratch := { s.scratch with scratch_buf := scr' } }
  have hag' : ∀ a ∈ defGatesArrs,
      toArrVals s' a = { vs with lit_mark := lm', scratch_buf := scr' } a := by
    intro a ha; cases a with
    | lit_mark | scratch_buf => rfl
    | _ => exact hag _ ha
  refine hQ ok lm' scr' m'
    (by rw [hmv_s]; exact hdw'.1.core_ok.lit_mark_len)
    (fullDenseInvW_to_litMarkClear hdw')
    ⟨by rw [← hscr_eq, hdw.1.scratch_ok.scratch_buf_len]; exact hscr_len,
     fun i hi hwin => by
       rw [← hscr_eq] at hi ⊢
       exact hpres i (by rw [← hdw.1.scratch_ok.scratch_buf_len]; exact hi) hwin⟩
    (gatesCallFrame_close (s := s') hag' hdw' hcv har hal hfl hm')

private theorem adapt_k6_gates {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState} (hdw0 : FullDenseInvW c F0 F_cur s0)
    (h_k6 : Γ.Has "kissat_find_definition_fallback" fullBveGatesM7Spec) :
    Γ.Has "kissat_find_definition_fallback"
      (findDefinitionFallbackSpecWith (legacyEntry F_cur s0 hdw0) coreRel
        (defFromGatesFrame (denseArrFrame defGatesArrs c F0 F_cur s0))) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, _F_cur', vs, R, _, _, _, htmk, h1088, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  have hm_g : (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs ⋆
      denseArrFrame defGatesArrs c F0 F_cur s0 hp h vs ⋆ R) m :=
    defFromGates_to_gates hm
  obtain ⟨s, rfl, rfl, hag, hdw, hcv, har, hal, hfl, hm_f⟩ :=
    denseArrFrame_open defGatesArrs_nodup hm_g
  have hcv_s : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := hdr_cur_vars_toNat hdw.1
  have hsc_s : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  have htmk_eq : s.scratch.tarjan_mark = vs.tarjan_mark := hag .tarjan_mark (by decide)
  refine h_k6 (c.hdr, v, np, nn, ()) m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw,
      (tmkZeroArr_iff s).mp (by rw [htmk_eq, ← hcv_s]; exact htmk),
      by rw [← hsc_s]; exact h1088, by rw [← hcv_s]; exact hv, hnp, hnn,
      fun i hi => by rw [hscr_eq]; exact m8_bveEntry_congr_core (hpos i hi).2.2.2 hcv har hal,
      fun j hj => by rw [hscr_eq]; exact m8_bveEntry_congr_core (hneg j hj).2.2.2 hcv har hal,
      hm_f, ?_⟩
  intro s' m' hdw' htmk' hcv' har' hal' hfl' hsp hsn hm'
  refine hQ (toFullHdr c s') (toArrVals s') m'
    (coreRel_of_states (hag .arena (by decide)).symm hcv' har' hal' hfl')
    (by rw [hcv_s, ← hcv']; exact (tmkZeroArr_iff s').mpr htmk')
    (fun i hi => by rw [← hscr_eq]; exact hsp i hi)
    (fun j hj => by rw [← hscr_eq]; exact hsn j hj)
    (gates_to_defFromGates (denseArrFrame_close defGatesArrs_nodup (fun _ _ => rfl) hdw'
      (hcv'.trans hcv) (har'.trans har) (hal'.trans hal) (Nat.le_trans hfl' hfl) hm'))

public theorem kissat_find_gates_fallback_impl (Γ : Env)
    (h_eq : Γ.Has "kissat_find_equivalence_gate_fallback" fullBveFindEquivM7Spec)
    (h_and : Γ.Has "kissat_find_and_gate_fallback" fullBveFindAndM7Spec)
    (h_ite : Γ.Has "kissat_find_if_then_else_gate_fallback" fullBveFindIteM7Spec)
    (h_xor : Γ.Has "kissat_find_xor_gate" fullBveFindXorM7Spec)
    (h_k6 : Γ.Has "kissat_find_definition_fallback" fullBveGatesM7Spec) :
    ∀ a m Q X, fullBveGatesM7Spec a m Q X →
      Func.wp Γ kissat_find_gates_fallback_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m0 Q X
    ⟨c, F0, F_cur, s0, R, rfl, hdw0, htmk0, h1088, hv, hnp, hnn, hpos, hneg, hm0, hQ⟩
  have hcv0 : (toFullHdr c s0).cur_vars.toNat = s0.core.cur_vars := hdr_cur_vars_toNat hdw0.1
  have hte0 : (toFullHdr c s0).trail_end.toNat = s0.core.trail_end := hdr_trail_end_toNat hdw0.1
  have hsc0 : (toFullHdr c s0).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s0
  refine kissat_find_gates_fallback_wp_framed Γ
    (legacyEntry F_cur s0 hdw0) (legacyEntry_ops hdw0) coreRel coreRel_gatesOps
    (denseArrFrame defGatesArrs c F0 F_cur s0)
    (denseArrFrame_unitOps true (fun h => absurd h (by decide)) (fun _ => rfl)
      c F0 F_cur s0)
    (adapt_equiv_gates h_eq) (adapt_and_gates hdw0 h_and)
    (adapt_ite_gates hdw0 h_ite) (adapt_xor_gates hdw0 h_xor)
    (adapt_k6_gates hdw0 h_k6)
    (c.hdr, v, np, nn, ()) m0 Q X
    ⟨toFullHdr c s0, F_cur, toArrVals s0, R, fullDenseInvW_to_defHdrBounds hdw0,
      lengthsOk_to_defArrLensOk hdw0.1 (List.Subset.refl _),
      by rw [hcv0, hte0]; exact fullDenseInvW_to_defValsOk hdw0,
      fullDenseInvW_to_litMarkClear hdw0,
      by rw [hcv0]; exact (tmkZeroArr_iff s0).mpr htmk0,
      by rw [hsc0]; exact h1088, by rw [hcv0]; exact hv, hnp, hnn,
      fun i hi => ⟨rfl, hcv0, rfl, hpos i hi⟩, fun j hj => ⟨rfl, hcv0, rfl, hneg j hj⟩,
      denseArrFrame_close defGatesArrs_nodup (fun _ _ => rfl) hdw0
        rfl rfl rfl (Nat.le_refl _) hm0, ?_⟩
  intro h' vs' m' _ htmk' hsp hsn hm'
  obtain ⟨s', _, _, hag', hdw', hcv', har', hal', hfl', hm_f⟩ :=
    denseArrFrame_open defGatesArrs_nodup hm'
  have hscr_eq : s'.scratch.scratch_buf = vs'.scratch_buf := hag' .scratch_buf (by decide)
  have htmk_eq : s'.scratch.tarjan_mark = vs'.tarjan_mark := hag' .tarjan_mark (by decide)
  refine hQ s' m' hdw' ?_ hcv' har' hal' hfl'
    (fun i hi => by rw [hscr_eq]; exact hsp i hi)
    (fun j hj => by rw [hscr_eq]; exact hsn j hj) hm_f
  exact (tmkZeroArr_iff s').mp (by rw [htmk_eq, hcv', ← hcv0]; exact htmk')

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimM7b
