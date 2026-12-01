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
import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcCallees
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_extract_and_solve
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_find_definition
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_find_gates
import LeanQbe.T.Logic.MemLemmas

/-!
# Definition DFc Legacy Compatibility Shim (`Proof.Definition.ShimFc`)

Adapts the canonical FrameCalc WP proofs for rows `23–25`
(`kissat_def_kitten_extract_and_solve`, `kissat_find_definition`, `kissat_find_gates`) to the
legacy `Proof.Definition.Spec` / `Proof.Gates.Spec` contracts required by `Proof.Definition.Cert`.
Produces `FullDenseInvW` strictly via named `Inv` / `ShimCommon` lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFc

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

/-! ## 1. Generic `FullMem` Carving & Header Arithmetic Helpers -/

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

/-! ## 2. Row 23: `kissat_def_kitten_extract_and_solve_impl` -/

private def extractWorkSt (s0 : FullState) (fuel' : BitVec 64)
    (tmp' wsort' tmk' scr' : List (BitVec 32)) : FullState :=
  { s0 with
    core := { s0.core with fuel := fuel', tmp := tmp' }
    scratch := { s0.scratch with wsort := wsort', tarjan_mark := tmk', scratch_buf := scr' } }

private theorem arrRest_extractWorkSt (c : FullCfg) (s0 : FullState) (fuel' : BitVec 64)
    (tmp' wsort' tmk' scr' : List (BitVec 32)) :
    arrRest c (extractWorkSt s0 fuel' tmp' wsort' tmk' scr') defExtractArrs =
      arrRest c s0 defExtractArrs :=
  arrRest_congr_out rfl fun a ha => by
    cases a <;> first | exact absurd (by decide) ha | rfl

private def extractFrame (c : FullCfg) (s0 : FullState) :
    BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop :=
  fun hp h vs m =>
    ∃ (p : BitVec 64 × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) ×
        List (BitVec 32)),
      let s := extractWorkSt s0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      (hp = c.hdr ∧ h = toFullHdr c s ∧
        (∀ a ∈ defExtractArrs, toArrVals s a = vs a) ∧ s.LengthsOk c) ∧
      arrRest c s0 defExtractArrs m

private theorem extractFrame_ops (c : FullCfg) (s0 : FullState) :
    DefExtractFrameOps (extractFrame c s0) := by
  refine ⟨fun {hp h vs tmp' wsort' tmk' scr' m} htl hwl html hsl hm => ?_⟩
  rcases hm with ⟨⟨fl, t1, w1, tm1, sc1⟩, ⟨rfl, rfl, hag, hlen1⟩, hrest⟩
  have ht1 : t1 = vs.tmp_lits := hag .tmp_lits (by decide)
  have hw1 : w1 = vs.wsort := hag .wsort (by decide)
  have htm1 : tm1 = vs.tarjan_mark := hag .tarjan_mark (by decide)
  have hsc1 : sc1 = vs.scratch_buf := hag .scratch_buf (by decide)
  refine ⟨(fl, tmp', wsort', tmk', scr'), ⟨rfl, rfl, ?_, ?_⟩, hrest⟩
  · intro a ha
    cases a with
    | tmp_lits | wsort | tarjan_mark | scratch_buf => rfl
    | _ => exact hag _ ha
  · exact
      ⟨{ hlen1.core_ok with
         tmp_len_arr := by
           dsimp only [extractWorkSt]; rw [htl, ← ht1]; exact hlen1.core_ok.tmp_len_arr },
       { hlen1.scratch_ok with
         wsort_len := by
           dsimp only [extractWorkSt]; rw [hwl, ← hw1]; exact hlen1.scratch_ok.wsort_len
         tarjan_mark_len := by
           dsimp only [extractWorkSt]; rw [html, ← htm1]; exact hlen1.scratch_ok.tarjan_mark_len
         scratch_buf_len := by
           dsimp only [extractWorkSt]; rw [hsl, ← hsc1]; exact hlen1.scratch_ok.scratch_buf_len }⟩

private theorem extractFrame_open {c : FullCfg} {s0 : FullState}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs ⋆ extractFrame c s0 hp h vs ⋆ R) m) :
    ∃ (fl : BitVec 64) (t1 w1 tm1 sc1 : List (BitVec 32)),
      let s := extractWorkSt s0 fl t1 w1 tm1 sc1
      hp = c.hdr ∧ h = toFullHdr c s ∧
      (∀ a ∈ defExtractArrs, toArrVals s a = vs a) ∧ s.LengthsOk c ∧
      (FullMem c s ⋆ R) m := by
  obtain ⟨⟨fl, t1, w1, tm1, sc1⟩, ⟨rfl, rfl, hag, hlen1⟩, hm'⟩ := sep_mid_elim hm
  refine ⟨fl, t1, w1, tm1, sc1, rfl, rfl, hag, hlen1, ?_⟩
  let s := extractWorkSt s0 fl t1 w1 tm1 sc1
  rw [fullMem_eq_arrs c s defExtractArrs defExtractArrs_nodup,
    ArrSet.congr_vals hag, arrRest_extractWorkSt]
  exact hm'

private theorem extractFrame_close {c : FullCfg} {s0 : FullState}
    {fl : BitVec 64} {t1 w1 tm1 sc1 : List (BitVec 32)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : (extractWorkSt s0 fl t1 w1 tm1 sc1).LengthsOk c)
    (hag : ∀ a ∈ defExtractArrs, toArrVals (extractWorkSt s0 fl t1 w1 tm1 sc1) a = vs a)
    (hm : (FullMem c (extractWorkSt s0 fl t1 w1 tm1 sc1) ⋆ R) m) :
    let h := toFullHdr c (extractWorkSt s0 fl t1 w1 tm1 sc1)
    (Eq (h.At c.hdr) ⋆ ArrSet h defExtractArrs vs ⋆ extractFrame c s0 c.hdr h vs ⋆ R) m := by
  let s := extractWorkSt s0 fl t1 w1 tm1 sc1
  rw [fullMem_eq_arrs c s defExtractArrs defExtractArrs_nodup,
    ArrSet.congr_vals hag, arrRest_extractWorkSt] at hm
  exact sep_mid_intro (fl, t1, w1, tm1, sc1) ⟨rfl, rfl, hag, hlen⟩ hm

private theorem adapt_watch_extract {Γ : Env} {c : FullCfg} {s0 : FullState}
    (hWatch : Γ.Has "kissat_def_kitten_watch" fidK6WatchSpec) :
    Γ.Has "kissat_def_kitten_watch" (defKittenWatchCallSpecWith (extractFrame c s0)) := by
  rintro ⟨hp, cid, l0, l1, sz, ⟨⟩⟩ m Q X ⟨h, vs, R, _, hok, hm, hQ⟩
  obtain ⟨fl, t1, w1, tm1, sc1, rfl, rfl, hag, hlen1, hm_f⟩ := extractFrame_open hm
  let s := extractWorkSt s0 fl t1 w1 tm1 sc1
  have hsc1 : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  have hsc_len : s.scratch.scratch_buf.length = c.scratch_cap := hlen1.scratch_ok.scratch_buf_len
  refine hWatch (c.hdr, cid, l0, l1, sz, ()) m Q X ⟨c, s, R, rfl, hlen1, ?_, hm_f, ?_⟩
  · rw [hsc1]; exact (fidK6BufOk_iff _).mp hok
  · intro scr' m' hlen' hpres hm'
    let s' := extractWorkSt s0 fl t1 w1 tm1 scr'
    have hlen_s' : s'.LengthsOk c :=
      ⟨hlen1.core_ok, { hlen1.scratch_ok with scratch_buf_len := hlen' }⟩
    have hag' : ∀ a ∈ defExtractArrs, toArrVals s' a = { vs with scratch_buf := scr' } a := by
      intro a ha; cases a with
      | scratch_buf => rfl
      | _ => exact hag _ ha
    refine hQ scr' m' (by rw [← hsc1]; exact hlen'.trans hsc_len.symm)
      (fun idx hidx hwin => by
        have h1 : idx < c.scratch_cap := by rw [← hsc1, hsc_len] at hidx; exact hidx
        rw [← hsc1] at hwin ⊢
        exact hpres idx h1 hwin)
      (extractFrame_close (fl := fl) (t1 := t1) (w1 := w1) (tm1 := tm1) (sc1 := scr')
        hlen_s' hag' hm')

private theorem adapt_solve_extract {Γ : Env} {c : FullCfg} {s0 : FullState}
    (hSolve : Γ.Has "kissat_def_kitten_solve" fidK6SolveSpec) :
    Γ.Has "kissat_def_kitten_solve" (defKittenSolveCallSpecWith (extractFrame c s0)) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, vs, R, _, hok, hnc, hm, hQ⟩
  obtain ⟨fl, t1, w1, tm1, sc1, rfl, rfl, hag, hlen1, hm_f⟩ := extractFrame_open hm
  let s := extractWorkSt s0 fl t1 w1 tm1 sc1
  have hsc1 : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  have hsc_len : s.scratch.scratch_buf.length = c.scratch_cap := hlen1.scratch_ok.scratch_buf_len
  refine hSolve (c.hdr, tl, ()) m Q X ⟨c, s, R, rfl, hlen1, ?_, ?_, hm_f, ?_⟩
  · rw [hsc1]; exact (fidK6BufOk_iff _).mp hok
  · rw [hsc1]; exact hnc
  · intro r scr' fuel' m'
    dsimp only
    intro hok' hlen' h1 h2 h3 h4 h5 hfuel hm'
    let s' := extractWorkSt s0 fuel' t1 w1 tm1 scr'
    have hlen_s' : s'.LengthsOk c :=
      ⟨{ hlen1.core_ok with arena_len_le := hlen1.core_ok.arena_len_le },
       { hlen1.scratch_ok with scratch_buf_len := hlen' }⟩
    have hag' : ∀ a ∈ defExtractArrs, toArrVals s' a = { vs with scratch_buf := scr' } a := by
      intro a ha; cases a with
      | scratch_buf => rfl
      | _ => exact hag _ ha
    have hhdr' : toFullHdr c s' = (toFullHdr c s).set_fuel fuel' := rfl
    refine hQ r scr' fuel' m' ((fidK6BufOk_iff _).mpr hok')
      (by rw [← hsc1]; exact hlen'.trans hsc_len.symm)
      (by rw [← hsc1]; exact h1) (by rw [← hsc1]; exact h2) (by rw [← hsc1]; exact h3)
      (by rw [← hsc1]; exact h4) (by rw [← hsc1]; exact h5) hfuel ?_
    rw [← hhdr']
    exact extractFrame_close (fl := fuel') (t1 := t1) (w1 := w1) (tm1 := tm1) (sc1 := scr')
      hlen_s' hag' hm'

private theorem adapt_core_extract {Γ : Env} {c : FullCfg} {s0 : FullState}
    (hCore : Γ.Has "kissat_def_kitten_core" fidK6CoreSpec) :
    Γ.Has "kissat_def_kitten_core" (defKittenCoreCallSpecWith (extractFrame c s0)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, _, hok, hm, hQ⟩
  obtain ⟨fl, t1, w1, tm1, sc1, rfl, rfl, hag, hlen1, hm_f⟩ := extractFrame_open hm
  let s := extractWorkSt s0 fl t1 w1 tm1 sc1
  have hsc1 : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  have hsc_len : s.scratch.scratch_buf.length = c.scratch_cap := hlen1.scratch_ok.scratch_buf_len
  refine hCore (c.hdr, ()) m Q X ⟨c, s, R, rfl, hlen1, ?_, hm_f, ?_⟩
  · rw [hsc1]; exact (fidK6BufOk_iff _).mp hok
  · intro scr' m' hlen' hpres hok' hm'
    let s' := extractWorkSt s0 fl t1 w1 tm1 scr'
    have hlen_s' : s'.LengthsOk c :=
      ⟨hlen1.core_ok, { hlen1.scratch_ok with scratch_buf_len := hlen' }⟩
    have hag' : ∀ a ∈ defExtractArrs, toArrVals s' a = { vs with scratch_buf := scr' } a := by
      intro a ha; cases a with
      | scratch_buf => rfl
      | _ => exact hag _ ha
    refine hQ scr' m' (by rw [← hsc1]; exact hlen'.trans hsc_len.symm)
      (fun idx hidx hwin => by
        have h1 : idx < c.scratch_cap := by rw [← hsc1, hsc_len] at hidx; exact hidx
        rw [← hsc1] at hwin ⊢
        exact hpres idx h1 hwin)
      ((fidK6BufOk_iff _).mpr hok')
      (extractFrame_close (fl := fl) (t1 := t1) (w1 := w1) (tm1 := tm1) (sc1 := scr')
        hlen_s' hag' hm')

public theorem kissat_def_kitten_extract_and_solve_impl (Γ : Env)
    (hMv : Γ.Has "kissat_def_kitten_max_vars" fidBveK6MvSpec)
    (hWatch : Γ.Has "kissat_def_kitten_watch" fidK6WatchSpec)
    (hSolve : Γ.Has "kissat_def_kitten_solve" fidK6SolveSpec)
    (hCore : Γ.Has "kissat_def_kitten_core" fidK6CoreSpec) :
    ∀ a m Q X, fidK6ExtractSolveSpec a m Q X →
      Func.wp Γ kissat_def_kitten_extract_and_solve_body a m Q X := by
  rintro ⟨hp, v, np, nn, second_pass, tick_lim, ⟨⟩⟩ m0 Q X
    ⟨c, F0, F_cur, s0, R, rfl, hdw0, htmk0, h16k, hv, hnp, hnn, hpos, hneg, hm0, hQ⟩
  have hcv0 : (toFullHdr c s0).cur_vars.toNat = s0.core.cur_vars := hdr_cur_vars_toNat hdw0.1
  have hsc0 : (toFullHdr c s0).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s0
  have hmv0 : (toFullHdr c s0).max_vars.toNat = c.max_vars := hdr_max_vars_toNat c s0
  have hMv' : Γ.Has "kissat_def_kitten_max_vars" defKittenMaxVarsSpec :=
    fun a m Q X h => hMv a m Q X (max_vars_legacy_le a m Q X h)
  have hm0_e : (Eq ((toFullHdr c s0).At c.hdr) ⋆
      ArrSet (toFullHdr c s0) defExtractArrs (toArrVals s0) ⋆
      extractFrame c s0 c.hdr (toFullHdr c s0) (toArrVals s0) ⋆ R) m0 :=
    extractFrame_close hdw0.1 (fun _ _ => rfl) hm0
  refine kissat_def_kitten_extract_and_solve_wp_framed Γ (extractFrame_ops c s0) hMv'
    (adapt_watch_extract hWatch) (adapt_solve_extract hSolve) (adapt_core_extract hCore)
    (c.hdr, v, np, nn, second_pass, tick_lim, ()) m0 Q X
    ⟨toFullHdr c s0, toArrVals s0, R, fullDenseInvW_to_defHdrBounds hdw0,
      lengthsOk_to_defArrLensOk hdw0.1
        (fun a ha => defUnitArrs_sub_gates (defExtractArrs_sub_unit ha)),
      by rw [hcv0]; exact (tmkZeroArr_iff s0).mpr htmk0,
      by rw [hsc0]; exact h16k, by rw [hcv0]; exact hv, hnp, hnn,
      fun i hi => by rw [hcv0]; exact (fullBveEntryOkW_to_defEntryOk hdw0 (hpos i hi)).1,
      fun j hj => by rw [hcv0]; exact (fullBveEntryOkW_to_defEntryOk hdw0 (hneg j hj)).1,
      hm0_e, ?_⟩
  intro ok fuel' tmp' wsort' tmk' scr' m'
  dsimp only
  intro hlen' htmk' hfuel' hp0' hp1' hm'
  obtain ⟨fl1, t1, w1, tm1, sc1, _, hh1, hag1, _, hm_f⟩ := extractFrame_open hm'
  let s' := extractWorkSt s0 fuel' tmp' wsort' tmk' scr'
  have htmp_l : tmp'.length = c.max_vars := by rw [← hmv0]; exact hlen' .tmp_lits (by decide)
  have hws_l : wsort'.length = 2 * c.max_vars := by rw [← hmv0]; exact hlen' .wsort (by decide)
  have htmk_l : tmk'.length = 2 * c.max_vars := by
    rw [← hmv0]; exact hlen' .tarjan_mark (by decide)
  have hscr_l : scr'.length = c.scratch_cap := by rw [← hsc0]; exact hlen' .scratch_buf (by decide)
  have hdw_def : FullDenseInvW c F0 F_cur
      { s0 with
        core := { s0.core with tmp := tmp' }
        scratch :=
          { s0.scratch with wsort := wsort', tarjan_mark := tmk', scratch_buf := scr' } } :=
    m8_fullDenseInvW_def hdw0 htmp_l hws_l htmk_l hscr_l
  have hdw' : FullDenseInvW c F0 F_cur s' := m8_fullDenseInvW_fuel hdw_def fuel'
  have hfl_eq : fl1 = fuel' := by
    have := congrArg FullHdr.fuel hh1; exact this.symm
  have ht_eq : t1 = tmp' := hag1 .tmp_lits (by decide)
  have hw_eq : w1 = wsort' := hag1 .wsort (by decide)
  have htm_eq : tm1 = tmk' := hag1 .tarjan_mark (by decide)
  have hsc_eq : sc1 = scr' := hag1 .scratch_buf (by decide)
  have hs_eq : extractWorkSt s0 fl1 t1 w1 tm1 sc1 = s' := by
    subst hfl_eq ht_eq hw_eq htm_eq hsc_eq; rfl
  rw [hs_eq] at hm_f
  refine hQ ok s' m' hdw' ?_ rfl rfl rfl hfuel' hp0' hp1' hm_f
  rw [hcv0] at htmk'
  exact (tmkZeroArr_iff s').mp htmk'

/-! ## 3. Shared Legacy Frame & Core Relation for Rows 24–25 -/

private def coreRel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop :=
  fun st1 st2 =>
    st1.1.CfgEq st2.1 ∧ st2.1.cur_vars = st1.1.cur_vars ∧
    st2.1.arena_len = st1.1.arena_len ∧ st2.2.arena = st1.2.arena ∧
    st2.1.fuel.toNat ≤ st1.1.fuel.toNat

private theorem coreRel_refl (st : FullHdr × ArrVals) : coreRel st st :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

private theorem coreRel_trans {s1 s2 s3 : FullHdr × ArrVals}
    (h12 : coreRel s1 s2) (h23 : coreRel s2 s3) : coreRel s1 s3 :=
  ⟨h12.1.trans h23.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
    h23.2.2.2.1.trans h12.2.2.2.1, Nat.le_trans h23.2.2.2.2 h12.2.2.2.2⟩

private theorem coreRel_of_states {c : FullCfg} {s s' : FullState}
    (hcv : s'.core.cur_vars = s.core.cur_vars) (har : s'.core.arena = s.core.arena)
    (hal : s'.core.arena_len = s.core.arena_len)
    (hfl : s'.core.fuel.toNat ≤ s.core.fuel.toNat) :
    coreRel (toFullHdr c s, toArrVals s) (toFullHdr c s', toArrVals s') :=
  ⟨rfl, congrArg (BitVec.ofNat 64) hcv, congrArg (BitVec.ofNat 64) hal, har, hfl⟩

private def legacyEntry (F_cur : List (List Nat)) (s0 : FullState) :
    FullHdr → ArrVals → Nat → BitVec 32 → Prop :=
  fun h _ lit w => h.cur_vars.toNat = s0.core.cur_vars ∧ FullBveEntryOkW F_cur s0 lit w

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

private theorem denseArrFrame_step_scr {as : List ArrayFieldTag} (hmem : .scratch_buf ∈ as)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s0 : FullState}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {scr' : List (BitVec 32)} {m : Mem 64}
    (hscr_len : scr'.length = h.scratch_cap.toNat)
    (hm : denseArrFrame as c F0 F_cur s0 hp h vs m) :
    denseArrFrame as c F0 F_cur s0 hp h { vs with scratch_buf := scr' } m := by
  rcases hm with ⟨s, ⟨rfl, rfl, hag, hdw, hcv, har, hal, hfl⟩, hrest⟩
  have hsc_eq : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  have hrest' : arrRest c s' as = arrRest c s as :=
    arrRest_congr_out rfl fun a ha => by
      cases a with
      | scratch_buf => exact absurd hmem ha
      | _ => rfl
  refine ⟨s', ⟨rfl, rfl, ?_, m8_fullDenseInvW_scr hdw (by rw [← hsc_eq]; exact hscr_len),
    hcv, har, hal, hfl⟩, by rw [hrest']; exact hrest⟩
  intro a ha
  cases a with
  | scratch_buf => rfl
  | _ => exact hag _ ha

/-! ## 4. Row 24: `kissat_find_definition_impl` -/

private theorem unitCallOps_legacy (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s0 : FullState) :
    DefUnitCallOps (legacyEntry F_cur s0) coreRel (denseArrFrame defUnitArrs c F0 F_cur s0) where
  refl := coreRel_refl
  trans := coreRel_trans
  pres_core := id
  pres_entry := fun hrel he => ⟨by rw [hrel.2.1]; exact he.1, he.2⟩
  step_scr := fun _ hscr_len _ =>
    ⟨coreRel_refl _, denseArrFrame_step_scr (by decide) hscr_len⟩

private theorem adapt_extract_unit {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState}
    (hExtract : Γ.Has "kissat_def_kitten_extract_and_solve" fidK6ExtractSolveSpec) :
    Γ.Has "kissat_def_kitten_extract_and_solve"
      (defKittenExtractAndSolveUnitSpecWith F_cur (legacyEntry F_cur s0) coreRel
        (denseArrFrame defUnitArrs c F0 F_cur s0)) := by
  rintro ⟨hp, v, np, nn, sp, tl, ⟨⟩⟩ m Q X
    ⟨h, vs, R, _, _, _, htmk, h16k, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hag, hdw, hcv, har, hal, hfl, hm_f⟩ :=
    denseArrFrame_open defUnitArrs_nodup hm
  have hcv_s : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := hdr_cur_vars_toNat hdw.1
  have hsc_s : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  have htmk_eq : s.scratch.tarjan_mark = vs.tarjan_mark := hag .tarjan_mark (by decide)
  refine hExtract (c.hdr, v, np, nn, sp, tl, ()) m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw,
      (tmkZeroArr_iff s).mp (by rw [htmk_eq, ← hcv_s]; exact htmk),
      by rw [← hsc_s]; exact h16k, by rw [← hcv_s]; exact hv, hnp, hnn,
      fun i hi => by
        rw [hscr_eq]; exact m8_bveEntry_congr_core (hpos i hi).2 hcv har hal,
      fun j hj => by
        rw [hscr_eq]; exact m8_bveEntry_congr_core (hneg j hj).2 hcv har hal,
      hm_f, ?_⟩
  intro ok s' m' hdw' htmk' hcv' har' hal' hfl' hp0' hp1' hm'
  have hcv_s' : (toFullHdr c s').cur_vars.toNat = s'.core.cur_vars := hdr_cur_vars_toNat hdw'.1
  have hte_s' : (toFullHdr c s').trail_end.toNat = s'.core.trail_end := hdr_trail_end_toNat hdw'.1
  refine hQ ok (toFullHdr c s') (toArrVals s') m'
    ⟨rfl, congrArg (BitVec.ofNat 64) hcv', congrArg (BitVec.ofNat 64) hal',
      by
        have ha : s.core.arena = vs.arena := hag .arena (by decide)
        change s'.core.arena = vs.arena; rw [har', ha], hfl'⟩
    (fullDenseInvW_to_defHdrBounds hdw')
    (lengthsOk_to_defArrLensOk hdw'.1 defUnitArrs_sub_gates)
    (by rw [hcv_s', hte_s']; exact fullDenseInvW_to_defValsOk hdw')
    (by rw [hcv_s, ← hcv']; exact (tmkZeroArr_iff s').mpr htmk')
    (fun i hi => by rw [← hscr_eq]; exact hp0' i hi)
    (fun i h1 h2 => by rw [← hscr_eq]; exact hp1' i h1 h2)
    (denseArrFrame_close defUnitArrs_nodup (fun _ _ => rfl) hdw'
      (hcv'.trans hcv) (har'.trans har) (hal'.trans hal) (Nat.le_trans hfl' hfl) hm')

private theorem adapt_certify_unit {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState}
    (hCertify : Γ.Has "kissat_def_certify_unit" fidBveCertifyUnitSpec) :
    Γ.Has "kissat_def_certify_unit"
      (defCertifyUnitCallSpecWith F_cur (legacyEntry F_cur s0) coreRel
        (denseArrFrame defUnitArrs c F0 F_cur s0)) := by
  rintro ⟨hp, v, unit, soff, scnt, smask, ⟨⟩⟩ m Q X
    ⟨h, vs, R, _, _, _, htmk, h8k, hunit, hscnt, hsoff, hsm, hsm7, hent, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hag, hdw, hcv, har, hal, hfl, hm_f⟩ :=
    denseArrFrame_open defUnitArrs_nodup hm
  have hcv_s : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := hdr_cur_vars_toNat hdw.1
  have hsc_s : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  have htmk_eq : s.scratch.tarjan_mark = vs.tarjan_mark := hag .tarjan_mark (by decide)
  refine hCertify (c.hdr, v, unit, soff, scnt, smask, ()) m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw,
      (tmkZeroArr_iff s).mp (by rw [htmk_eq, ← hcv_s]; exact htmk),
      by rw [← hsc_s]; exact h8k, by rw [← hcv_s]; exact hunit, hscnt, hsoff, hsm, hsm7,
      fun i hi => by
        rw [hscr_eq]; exact m8_bveEntry_congr_core (hent i hi).2 hcv har hal,
      hm_f, ?_⟩
  intro ok s' m' hdw' htmk' hcv' har' hal' hfl' hpres' hm'
  refine hQ ok (toFullHdr c s') (toArrVals s') m'
    ⟨rfl, congrArg (BitVec.ofNat 64) hcv', congrArg (BitVec.ofNat 64) hal',
      by
        have ha : s.core.arena = vs.arena := hag .arena (by decide)
        change s'.core.arena = vs.arena; rw [har', ha], hfl'⟩
    (lengthsOk_to_defArrLensOk hdw'.1 defUnitArrs_sub_gates)
    (by rw [hcv_s, ← hcv']; exact (tmkZeroArr_iff s').mpr htmk')
    (fun i hi => by rw [← hscr_eq]; exact hpres' i hi)
    (denseArrFrame_close defUnitArrs_nodup (fun _ _ => rfl) hdw'
      (hcv'.trans hcv) (har'.trans har) (hal'.trans hal) (Nat.le_trans hfl' hfl) hm')

public theorem kissat_find_definition_impl (Γ : Env)
    (hMv : Γ.Has "kissat_def_kitten_max_vars" fidBveK6MvSpec)
    (hExtract : Γ.Has "kissat_def_kitten_extract_and_solve" fidK6ExtractSolveSpec)
    (hCertify : Γ.Has "kissat_def_certify_unit" fidBveCertifyUnitSpec) :
    ∀ a m Q X, m8BveGatesSpec a m Q X →
      Func.wp Γ kissat_find_definition_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m0 Q X
    ⟨c, F0, F_cur, s0, R, rfl, hdw0, htmk0, h16k, hv, hnp, hnn, hpos, hneg, hm0, hQ⟩
  have hcv0 : (toFullHdr c s0).cur_vars.toNat = s0.core.cur_vars := hdr_cur_vars_toNat hdw0.1
  have hte0 : (toFullHdr c s0).trail_end.toNat = s0.core.trail_end := hdr_trail_end_toNat hdw0.1
  have hsc0 : (toFullHdr c s0).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s0
  have hMv' : Γ.Has "kissat_def_kitten_max_vars" defKittenMaxVarsSpec :=
    fun a m Q X h => hMv a m Q X (max_vars_legacy_le a m Q X h)
  refine kissat_find_definition_wp_framed Γ F_cur (legacyEntry F_cur s0) coreRel
    (denseArrFrame defUnitArrs c F0 F_cur s0) (unitCallOps_legacy c F0 F_cur s0)
    hMv' (adapt_extract_unit hExtract) (adapt_certify_unit hCertify)
    (c.hdr, v, np, nn, ()) m0 Q X
    ⟨toFullHdr c s0, toArrVals s0, R, fullDenseInvW_to_defHdrBounds hdw0,
      lengthsOk_to_defArrLensOk hdw0.1 defUnitArrs_sub_gates,
      by rw [hcv0, hte0]; exact fullDenseInvW_to_defValsOk hdw0,
      by rw [hcv0]; exact (tmkZeroArr_iff s0).mpr htmk0,
      by rw [hsc0]; exact h16k, by rw [hcv0]; exact hv, hnp, hnn,
      fun i hi => ⟨hcv0, hpos i hi⟩, fun j hj => ⟨hcv0, hneg j hj⟩,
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

/-! ## 5. Row 25: `kissat_find_gates_impl` -/

private theorem gatesCallOps_legacy (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s0 : FullState) :
    DefGatesCallOps (legacyEntry F_cur s0) coreRel (denseArrFrame defGatesArrs c F0 F_cur s0) where
  refl := coreRel_refl
  trans := coreRel_trans
  entry_bin := fun he hbin => by
    rw [he.1]; exact m7_p6_entry_bin_bounds he.2 hbin
  entry_pres_lm_scr := id
  step_scr := fun _ hscr_len _ =>
    ⟨coreRel_refl _, denseArrFrame_step_scr (by decide) hscr_len⟩
  step_lm_scr := fun _ _ _ => coreRel_refl _

private theorem gatesCallFrame_open {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 : FullState} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs ⋆
      gatesCallFrame (denseArrFrame defGatesArrs c F0 F_cur s0) hp h vs ⋆ R) m) :
    ∃ s : FullState,
      hp = c.hdr ∧ h = toFullHdr c s ∧ (∀ a ∈ defGatesArrs, toArrVals s a = vs a) ∧
      FullDenseInvW c F0 F_cur s ∧
      s.core.cur_vars = s0.core.cur_vars ∧ s.core.arena = s0.core.arena ∧
      s.core.arena_len = s0.core.arena_len ∧ s.core.fuel.toNat ≤ s0.core.fuel.toNat ∧
      (FullMem c s ⋆ R) m := by
  have hm_g : (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs ⋆
      denseArrFrame defGatesArrs c F0 F_cur s0 hp h vs ⋆ R) m := by
    rw [arrSet_carve_gates_call]
    unfold gatesCallFrame at hm
    simpa only [sep_assoc] using hm
  exact denseArrFrame_open defGatesArrs_nodup hm_g

private theorem gatesCallFrame_close {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 s : FullState} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hag : ∀ a ∈ defGatesArrs, toArrVals s a = vs a) (hdw : FullDenseInvW c F0 F_cur s)
    (hcv : s.core.cur_vars = s0.core.cur_vars) (har : s.core.arena = s0.core.arena)
    (hal : s.core.arena_len = s0.core.arena_len) (hfl : s.core.fuel.toNat ≤ s0.core.fuel.toNat)
    (hm : (FullMem c s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) defGateCallArrs vs ⋆
      gatesCallFrame (denseArrFrame defGatesArrs c F0 F_cur s0) c.hdr
        (toFullHdr c s) vs ⋆ R) m := by
  have hm_g := denseArrFrame_close defGatesArrs_nodup hag hdw hcv har hal hfl hm
  rw [arrSet_carve_gates_call] at hm_g
  unfold gatesCallFrame
  simpa only [sep_assoc] using hm_g

private theorem adapt_equiv_gates {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState}
    (hEquiv : Γ.Has "kissat_find_equivalence_gate" m8BveFindEquivSpec) :
    Γ.Has "kissat_find_equivalence_gate"
      (findEquivGateM8SpecWith (gatesCallFrame (denseArrFrame defGatesArrs c F0 F_cur s0))) := by
  rintro ⟨hp, np, nn, ⟨⟩⟩ m Q X ⟨h, vs, R, _, _, _, h16k, hnp, hnn, hpos, hneg, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hag, hdw, hcv, har, hal, hfl, hm_f⟩ := gatesCallFrame_open hm
  have hcv_s : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := hdr_cur_vars_toNat hdw.1
  have hsc_s : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hmv_s : (toFullHdr c s).max_vars.toNat = c.max_vars := hdr_max_vars_toNat c s
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  refine hEquiv (c.hdr, np, nn, ()) m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw, by rw [← hsc_s]; exact h16k, hnp, hnn,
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

private theorem adapt_and_gates {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState}
    (hAnd : Γ.Has "kissat_find_and_gate" m8BveFindAndSpec) :
    Γ.Has "kissat_find_and_gate"
      (findAndGateM8CallSpecWith (legacyEntry F_cur s0)
        (gatesCallFrame (denseArrFrame defGatesArrs c F0 F_cur s0))) := by
  rintro ⟨hp, lit, lit_n, opp_n, ⟨⟩⟩ m Q X
    ⟨h, vs, R, _, _, _, h16k, _, hln, hon, hpos, hneg, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hag, hdw, hcv, har, hal, hfl, hm_f⟩ := gatesCallFrame_open hm
  have hsc_s : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hmv_s : (toFullHdr c s).max_vars.toNat = c.max_vars := hdr_max_vars_toNat c s
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  refine hAnd (c.hdr, lit, lit_n, opp_n, ()) m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw, by rw [← hsc_s]; exact h16k, hln, hon,
      fun i hi => by rw [hscr_eq]; exact m8_bveEntry_congr_core (hpos i hi).2 hcv har hal,
      fun j hj => by rw [hscr_eq]; exact m8_bveEntry_congr_core (hneg j hj).2 hcv har hal,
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
    {F_cur : List (List Nat)} {s0 : FullState}
    (hIte : Γ.Has "kissat_find_if_then_else_gate" m8BveFindIteSpec) :
    Γ.Has "kissat_find_if_then_else_gate"
      (findIteGateM8CallSpecWith (legacyEntry F_cur s0)
        (gatesCallFrame (denseArrFrame defGatesArrs c F0 F_cur s0))) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X ⟨h, vs, R, _, _, _, h16k, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  obtain ⟨s, rfl, rfl, hag, hdw, hcv, har, hal, hfl, hm_f⟩ := gatesCallFrame_open hm
  have hcv_s : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := hdr_cur_vars_toNat hdw.1
  have hsc_s : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  refine hIte (c.hdr, v, np, nn, ()) m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw, by rw [← hsc_s]; exact h16k,
      by rw [← hcv_s]; exact hv, hnp, hnn,
      fun i hi => by rw [hscr_eq]; exact m8_bveEntry_congr_core (hpos i hi).2 hcv har hal,
      fun j hj => by rw [hscr_eq]; exact m8_bveEntry_congr_core (hneg j hj).2 hcv har hal,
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

private theorem adapt_def_gates {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState}
    (hDefK6 : Γ.Has "kissat_find_definition" m8BveGatesSpec) :
    Γ.Has "kissat_find_definition"
      (findDefinitionSpecWith F_cur (legacyEntry F_cur s0) coreRel
        (gatesDefFrame (denseArrFrame defGatesArrs c F0 F_cur s0))) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X ⟨h, vs, R, _, _, _, htmk, h16k, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  have hm_g : (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs ⋆
      denseArrFrame defGatesArrs c F0 F_cur s0 hp h vs ⋆ R) m := by
    rw [arrSet_carve_gates_unit]
    unfold gatesDefFrame at hm
    have h1 : (Eq (h.At hp) ⋆ array (t := i8) h.lit_mark vs.lit_mark ⋆
        ArrSet h defUnitArrs vs ⋆ denseArrFrame defGatesArrs c F0 F_cur s0 hp h vs ⋆ R) m := by
      have hcomm : (ArrSet h defUnitArrs vs ⋆ array (t := i8) h.lit_mark vs.lit_mark) =
          (array (t := i8) h.lit_mark vs.lit_mark ⋆ ArrSet h defUnitArrs vs) := sep_comm _ _
      simp only [sep_assoc] at hm ⊢
      have hm1 : (Eq (h.At hp) ⋆
          (ArrSet h defUnitArrs vs ⋆ array (t := i8) h.lit_mark vs.lit_mark) ⋆
          (denseArrFrame defGatesArrs c F0 F_cur s0 hp h vs ⋆ R)) m := by
        simpa only [sep_assoc] using hm
      rw [hcomm] at hm1
      simpa only [sep_assoc] using hm1
    simpa only [sep_assoc] using h1
  obtain ⟨s, rfl, rfl, hag, hdw, hcv, har, hal, hfl, hm_f⟩ :=
    denseArrFrame_open defGatesArrs_nodup hm_g
  have hcv_s : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := hdr_cur_vars_toNat hdw.1
  have hsc_s : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s
  have hscr_eq : s.scratch.scratch_buf = vs.scratch_buf := hag .scratch_buf (by decide)
  have htmk_eq : s.scratch.tarjan_mark = vs.tarjan_mark := hag .tarjan_mark (by decide)
  refine hDefK6 (c.hdr, v, np, nn, ()) m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw,
      (tmkZeroArr_iff s).mp (by rw [htmk_eq, ← hcv_s]; exact htmk),
      by rw [← hsc_s]; exact h16k, by rw [← hcv_s]; exact hv, hnp, hnn,
      fun i hi => by rw [hscr_eq]; exact m8_bveEntry_congr_core (hpos i hi).2 hcv har hal,
      fun j hj => by rw [hscr_eq]; exact m8_bveEntry_congr_core (hneg j hj).2 hcv har hal,
      hm_f, ?_⟩
  intro s' m' hdw' htmk' hcv' har' hal' hfl' hsp hsn hm'
  refine hQ (toFullHdr c s') (toArrVals s') m'
    ⟨rfl, congrArg (BitVec.ofNat 64) hcv', congrArg (BitVec.ofNat 64) hal',
      by
        have ha : s.core.arena = vs.arena := hag .arena (by decide)
        change s'.core.arena = vs.arena; rw [har', ha], hfl'⟩
    (by rw [hcv_s, ← hcv']; exact (tmkZeroArr_iff s').mpr htmk')
    (fun i hi => by rw [← hscr_eq]; exact hsp i hi)
    (fun j hj => by rw [← hscr_eq]; exact hsn j hj) ?_
  have hm_g' := denseArrFrame_close defGatesArrs_nodup (fun _ _ => rfl) hdw'
    (hcv'.trans hcv) (har'.trans har) (hal'.trans hal) (Nat.le_trans hfl' hfl) hm'
  rw [arrSet_carve_gates_unit] at hm_g'
  unfold gatesDefFrame
  have hcomm : (array (t := i8) (toFullHdr c s').lit_mark (toArrVals s').lit_mark ⋆
      ArrSet (toFullHdr c s') defUnitArrs (toArrVals s')) =
      (ArrSet (toFullHdr c s') defUnitArrs (toArrVals s') ⋆
        array (t := i8) (toFullHdr c s').lit_mark (toArrVals s').lit_mark) := sep_comm _ _
  have hm1 : (Eq ((toFullHdr c s').At c.hdr) ⋆
      (array (t := i8) (toFullHdr c s').lit_mark (toArrVals s').lit_mark ⋆
        ArrSet (toFullHdr c s') defUnitArrs (toArrVals s')) ⋆
      (denseArrFrame defGatesArrs c F0 F_cur s0 c.hdr (toFullHdr c s') (toArrVals s') ⋆ R)) m' := by
    simpa only [sep_assoc] using hm_g'
  rw [hcomm] at hm1
  simpa only [sep_assoc] using hm1

public theorem kissat_find_gates_impl (Γ : Env)
    (hEquiv : Γ.Has "kissat_find_equivalence_gate" m8BveFindEquivSpec)
    (hAnd : Γ.Has "kissat_find_and_gate" m8BveFindAndSpec)
    (hIte : Γ.Has "kissat_find_if_then_else_gate" m8BveFindIteSpec)
    (hDefK6 : Γ.Has "kissat_find_definition" m8BveGatesSpec) :
    ∀ a m Q X, m8BveGatesSpec a m Q X →
      Func.wp Γ kissat_find_gates_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m0 Q X
    ⟨c, F0, F_cur, s0, R, rfl, hdw0, htmk0, h16k, hv, hnp, hnn, hpos, hneg, hm0, hQ⟩
  have hcv0 : (toFullHdr c s0).cur_vars.toNat = s0.core.cur_vars := hdr_cur_vars_toNat hdw0.1
  have hte0 : (toFullHdr c s0).trail_end.toNat = s0.core.trail_end := hdr_trail_end_toNat hdw0.1
  have hsc0 : (toFullHdr c s0).scratch_cap.toNat = c.scratch_cap := hdr_scratch_cap_toNat c s0
  refine kissat_find_gates_wp_framed Γ F_cur (legacyEntry F_cur s0) coreRel
    (denseArrFrame defGatesArrs c F0 F_cur s0) (gatesCallOps_legacy c F0 F_cur s0)
    (adapt_equiv_gates hEquiv) (adapt_and_gates hAnd)
    (adapt_ite_gates hIte) (adapt_def_gates hDefK6)
    (c.hdr, v, np, nn, ()) m0 Q X
    ⟨toFullHdr c s0, toArrVals s0, R, fullDenseInvW_to_defHdrBounds hdw0,
      lengthsOk_to_defArrLensOk hdw0.1 (List.Subset.refl _),
      by rw [hcv0, hte0]; exact fullDenseInvW_to_defValsOk hdw0,
      fullDenseInvW_to_litMarkClear hdw0,
      by rw [hcv0]; exact (tmkZeroArr_iff s0).mpr htmk0,
      by rw [hsc0]; exact h16k, by rw [hcv0]; exact hv, hnp, hnn,
      fun i hi => ⟨hcv0, hpos i hi⟩, fun j hj => ⟨hcv0, hneg j hj⟩,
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

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFc
