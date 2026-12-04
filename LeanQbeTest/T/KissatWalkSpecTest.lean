/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Walk
import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Examples.Kissat.Proofs.Walk
import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Walk.CollectHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Walk.ConnectHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Walk.ConnectLoop3Helpers
import LeanQbe.T.Examples.Kissat.Proofs.Walk.PickHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Walk.PickTailHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Walk.FlipHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Walk.WalkRunHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Walk.WarmupHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Walk.RephaseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_fit_cbval
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_effort
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_init_values
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_collect_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_connect_occurrences
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_break_value
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_pick_literal
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_flip_literal
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_save_minimum
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_run
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_warmup
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_rephase
import LeanQbe.T.Examples.Kissat.Proof.Walk.Spec
import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parity, Legacy Entailment & Std3 Verification for `Walk` (`KissatWalkSpecTest`)

Verifies:
1. `Spec.Walk.specs` (`13` fns) table length and signature parity with `Src.Walk.fns`.
2. `LegacyBridge` / `LegacyBridgeArrSet` / `LegacyBridgeM6` entailment (`oldSpec.Le newSpec`)
   across all `13` Walk functions and row-wise `walk_specRowsLe : SpecRowsLe`.
3. `Proofs.Walk.cert` and `#assert_std3` + single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatWalkSpecTest

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Walk.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Dense.Shim

/-! ## 1. Table Length & Signature Parity (`13` Functions) -/

theorem walk_specs_length :
    Spec.Walk.specs.length = Src.Walk.fns.length := rfl

theorem walk_specs_sigs :
    Spec.Walk.specs.map SpecEntry.sig = Src.Walk.fns.map Fn.sig := rfl

/-! ## 2. Shared Walk Legacy Bridges -/

private theorem walkHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : WalkHdrBounds (toFullHdr c s) :=
  { dense := denseHdrBounds_of_legacy hlen
    scratch_cap_lt := (hdr_cap_toNat_eqs c s).2.2.2.2.1.symm ▸ c.hscr }

private theorem close_fullMem_arrSet {c : FullCfg} {s s' : FullState}
    {as : List ArrayFieldTag} {vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hnd : as.Nodup) (hhdr : toFullHdr c s' = toFullHdr c s)
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a)
    (hm' : (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) as vs' ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆
        c.pad ⋆ R)) m') :
    (FullMem c s' ⋆ R) m' := by
  rw [fullMem_carve_arrSet c s' as hnd, hhdr]
  have h1 : ArrSet (toFullHdr c s) as (toArrVals s') = ArrSet (toFullHdr c s) as vs' :=
    ArrSet.congr_vals hin
  have h2 : ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) :=
    ArrSet.congr_vals fun a ha => hout a (by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  rw [h1, h2]
  simpa only [sep_assoc] using hm'

private theorem fullSparseInv_to_walk {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState}
    (hlen' : s'.LengthsOk c)
    (hcl_hdr : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd : FrameDecOk (toFullHdr c s') s'.core.frame_dec)
    (hcw' : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s'))
    (hwat' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s'))
    (hmrk' : FullMrkZero c s')
    (hlm' : LitMarksClear (toFullHdr c s').max_vars.toNat (toArrVals s').lit_mark)
    (hnd' : ArenaVarsNodup (toFullHdr c s').arena_len.toNat (toArrVals s').arena)
    (hll' : FullLastLearnedWf s') (hext_le' : s'.scratch.extend_len ≤ c.extend_cap)
    (hdm' : s'.core.dense_mode = 0#64) :
    FullSparseInv c F0 s' := by
  have hmv := (hdr_cap_toNat_eqs c s').1
  have hal := (hdr_cur_toNat_eqs c s' hlen').2.1
  have hflm : FullLitMarksClear c s' := ⟨hmrk', fun l hl => by
    change (toArrVals s').lit_mark[l]?.getD 0#8 = 0#8
    exact hlm' l (hmv.symm ▸ hl)⟩
  exact ⟨⟨hlen', F_cur, coreWitnessInv_to_legacy hlen' hcl_hdr hfd hcw' hwat'⟩,
    hflm, arenaVarsNodup_to_legacy (hal ▸ hnd'), ⟨hll', hext_le'⟩, hdm'⟩

private theorem lastLearnedWf_walk {c : FullCfg} {s s' : FullState} {vs' : ArrVals}
    (hll0 : FullLastLearnedWf s)
    (hal0 : (toFullHdr c s).arena_len.toNat = s.core.arena_len)
    (hal_s' : s'.core.arena_len = s.core.arena_len)
    (hll_ar : s'.scratch.last_learned = s.scratch.last_learned)
    (har_eq : s'.core.arena = vs'.arena)
    (hperm' : ArenaPermEq (toFullHdr c s).arena_len.toNat (toArrVals s).arena vs'.arena) :
    FullLastLearnedWf s' := by
  refine lastLearnedWf_to_legacy ?_
  rw [hal_s', hll_ar, har_eq]
  have hrefs : arenaClauseRefs vs'.arena s.core.arena_len =
      arenaClauseRefs s.core.arena s.core.arena_len := by
    rw [← hal0]; exact hperm'.1
  intro i hi
  have h0 := lastLearnedWf_of_legacy hll0 i hi
  dsimp only [LastLearnedWf] at h0 ⊢
  rwa [hrefs]

/-! ## 3. All `13/13` `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `0`: `kissat_walk_fit_cbval`. -/
theorem walkFitCbval_legacy_le :
    Proof.Walk.Spec.cbInvSpec.Le Spec.Walk.walkFitCbvalSpec := by
  rintro ⟨hp, ncl, tot, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩
  rw [fullMem_carve_arrSet c s walkFitCbvalArrs walkFitCbvalArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ walkFitCbvalArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    (hdr_cap_toNat_eqs c s).2.2.2.2.1.symm ▸ c.hscr,
    arrLensOk_of_legacy hlen (by decide), by simpa only [sep_assoc] using hm, ?_⟩
  intro scr' r m' hscr_len hexps hm'
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, { hlen.scratch_ok with
      scratch_buf_len := hscr_len.trans hlen.scratch_ok.scratch_buf_len }⟩
  have hm_cl : (FullMem c s' ⋆ R) m' :=
    close_fullMem_arrSet walkFitCbvalArrs_nodup rfl
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm'
  exact hQ (r, ()) s' m' hlen' ⟨rfl, ⟨rfl, rfl⟩, hexps⟩ hm_cl

/-- `1`: `kissat_walk_effort`. -/
theorem walkEffort_legacy_le :
    Proof.Walk.Spec.effortSpec.Le Spec.Walk.walkEffortSpec := by
  rintro ⟨hp, max_flips, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩
  rw [fullMem_eq_hdr c s, sep_assoc] at hm
  refine ⟨toFullHdr c s, FullArrs c s ⋆ R, hm, fun r m' hm' => ?_⟩
  rw [← sep_assoc, ← fullMem_eq_hdr c s] at hm'
  exact hQ (r, ()) s m' hlen rfl hm'

/-- `2`: `kissat_walk_init_values`. -/
theorem walkInitValues_legacy_le :
    Proof.Walk.Spec.initValsSpec.Le Spec.Walk.walkInitValuesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩
  rw [fullMem_carve_arrSet c s walkInitValsArrs walkInitValsArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ walkInitValsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    (hdr_cap_toNat_eqs c s).1.symm ▸ c.hmaxv,
    arrLensOk_of_legacy hlen (by decide), by simpa only [sep_assoc] using hm, ?_⟩
  intro wvals' wbest' trc' m' h1 h2 h3 vs' hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with
      walk_vals := wvals', walk_best := wbest', tarjan_reach := trc' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, { hlen.scratch_ok with
      walk_vals_len := h1.trans hlen.scratch_ok.walk_vals_len
      walk_best_len := h2.trans hlen.scratch_ok.walk_best_len
      tarjan_reach_len := h3.trans hlen.scratch_ok.tarjan_reach_len }⟩
  have hm_cl : (FullMem c s' ⋆ R) m' :=
    close_fullMem_arrSet walkInitValsArrs_nodup rfl
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm'
  exact hQ () s' m' hlen' ⟨rfl, ⟨rfl, rfl⟩⟩ hm_cl

/-- `3`: `kissat_walk_collect_clauses`. -/
theorem walkCollectClauses_legacy_le :
    Proof.Walk.Spec.collectSpec.Le Spec.Walk.walkCollectClausesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩
  rw [fullMem_carve_arrSet c s walkCollectArrs walkCollectArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ walkCollectArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    walkHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide),
    by simpa only [sep_assoc] using hm, ?_⟩
  intro scr' r m' hscr_len hm'
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, { hlen.scratch_ok with
      scratch_buf_len := hscr_len.trans hlen.scratch_ok.scratch_buf_len }⟩
  have hm_cl : (FullMem c s' ⋆ R) m' :=
    close_fullMem_arrSet walkCollectArrs_nodup rfl
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm'
  exact hQ (r, ()) s' m' hlen' ⟨rfl, ⟨rfl, rfl⟩⟩ hm_cl

/-- `4`: `kissat_walk_connect_occurrences`. -/
theorem walkConnectOccurrences_legacy_le :
    Proof.Walk.Spec.buildOccSpec.Le Spec.Walk.walkConnectOccsSpec := by
  rintro ⟨hp, ncl, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩
  rw [fullMem_carve_arrSet c s walkConnectArrs walkConnectArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ walkConnectArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    walkHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide),
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ws' tmk' trc' scr' r m' h1 h2 h3 h4 hpre hr_le vs' hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with
      wsort := ws', tarjan_mark := tmk', tarjan_reach := trc', scratch_buf := scr' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, { hlen.scratch_ok with
      wsort_len := h1.trans hlen.scratch_ok.wsort_len
      tarjan_mark_len := h2.trans hlen.scratch_ok.tarjan_mark_len
      tarjan_reach_len := h3.trans hlen.scratch_ok.tarjan_reach_len
      scratch_buf_len := h4.trans hlen.scratch_ok.scratch_buf_len }⟩
  have hm_cl : (FullMem c s' ⋆ R) m' :=
    close_fullMem_arrSet walkConnectArrs_nodup rfl
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm'
  exact hQ (r, ()) s' m' hlen' ⟨rfl, ⟨rfl, rfl⟩, hpre, hr_le⟩ hm_cl

/-- `5`: `kissat_walk_break_value`. -/
theorem walkBreakValue_legacy_le :
    Proof.Walk.Spec.breakSpec.Le Spec.Walk.walkBreakValueSpec := by
  rintro ⟨hp, not_lit, ncl, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩
  rw [fullMem_carve_arrSet c s walkBreakArrs walkBreakArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ walkBreakArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    (hdr_cap_toNat_eqs c s).1.symm ▸ c.hmaxv,
    (hdr_cap_toNat_eqs c s).2.2.2.2.1.symm ▸ c.hscr,
    arrLensOk_of_legacy hlen (by decide), by simpa only [sep_assoc] using hm, ?_⟩
  intro r m' hm'
  have hm_cl : (FullMem c s ⋆ R) m' :=
    close_fullMem_arrSet walkBreakArrs_nodup rfl (fun _ _ => rfl) (fun _ _ => rfl) hm'
  exact hQ (r, ()) s m' hlen rfl hm_cl

/-- `6`: `kissat_walk_pick_literal`. -/
theorem walkPickLiteral_legacy_le :
    Proof.Walk.Spec.pickSpec.Le Spec.Walk.walkPickLiteralSpec := by
  rintro ⟨hp, cl_id, ncl, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, hexps, hm, hQ⟩
  rw [fullMem_carve_arrSet c s walkPickArrs walkPickArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ walkPickArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    walkHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide), hexps,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro wk1' wk2' scr' r m' h1 h2 h3 hexps' vs' hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with
      work_stk1 := wk1', work_stk2 := wk2', scratch_buf := scr' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, { hlen.scratch_ok with
      work_stk1_len := h1.trans hlen.scratch_ok.work_stk1_len
      work_stk2_len := h2.trans hlen.scratch_ok.work_stk2_len
      scratch_buf_len := h3.trans hlen.scratch_ok.scratch_buf_len }⟩
  have hm_cl : (FullMem c s' ⋆ R) m' :=
    close_fullMem_arrSet walkPickArrs_nodup rfl
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm'
  exact hQ (r, ()) s' m' hlen' ⟨rfl, ⟨rfl, rfl⟩, hexps'⟩ hm_cl

/-- `7`: `kissat_walk_flip_literal`. -/
theorem walkFlipLiteral_legacy_le :
    Proof.Walk.Spec.flipSpec.Le Spec.Walk.walkFlipLiteralSpec := by
  rintro ⟨hp, flip_lit, ncl, ulen, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩
  rw [fullMem_carve_arrSet c s walkFlipArrs walkFlipArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ walkFlipArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    walkHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide),
    by simpa only [sep_assoc] using hm, ?_⟩
  intro wvals' scr' r m' h1 h2 hpre hr_le vs' hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with walk_vals := wvals', scratch_buf := scr' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, { hlen.scratch_ok with
      walk_vals_len := h1.trans hlen.scratch_ok.walk_vals_len
      scratch_buf_len := h2.trans hlen.scratch_ok.scratch_buf_len }⟩
  have hm_cl : (FullMem c s' ⋆ R) m' :=
    close_fullMem_arrSet walkFlipArrs_nodup rfl
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm'
  exact hQ (r, ()) s' m' hlen' ⟨rfl, ⟨rfl, rfl⟩, hpre, hr_le⟩ hm_cl

/-- `8`: `kissat_walk_save_minimum`. -/
theorem walkSaveMin_legacy_le :
    Proof.Walk.Spec.saveMinSpec.Le Spec.Walk.walkSaveMinSpec := by
  rintro ⟨hp, best_pos, trail_ok, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩
  rw [fullMem_carve_arrSet c s walkSaveMinArrs walkSaveMinArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ walkSaveMinArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    (hdr_cap_toNat_eqs c s).1.symm ▸ c.hmaxv,
    arrLensOk_of_legacy hlen (by decide), by simpa only [sep_assoc] using hm, ?_⟩
  intro ph' wbest' m' h1 h2 vs' hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with phases := ph', walk_best := wbest' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, { hlen.scratch_ok with
      phases_len := h1.trans hlen.scratch_ok.phases_len
      walk_best_len := h2.trans hlen.scratch_ok.walk_best_len }⟩
  have hm_cl : (FullMem c s' ⋆ R) m' :=
    close_fullMem_arrSet walkSaveMinArrs_nodup rfl
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm'
  exact hQ () s' m' hlen' ⟨rfl, ⟨rfl, rfl⟩⟩ hm_cl

/-- `9`: `kissat_walk_run`. -/
theorem walkRun_legacy_le :
    Proof.Walk.Spec.walkCoreSpec.Le Spec.Walk.walkRunSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, F0, R, rfl, hlen, hsp, hm, hQ⟩
  obtain ⟨F_cur, hw⟩ := hsp.1.witness
  have hext_le0 := hsp.2.2.2.1.2
  have hll0 := hsp.2.2.2.1.1
  have hnd0 := hsp.2.2.1
  have hdm0 := hsp.2.2.2.2
  have hcw0 := coreWitnessInv_of_legacy hlen hw
  have hlm0 : LitMarksClear (toFullHdr c s).max_vars.toNat (toArrVals s).lit_mark := fun l hl => by
    exact hsp.2.1.2 l ((hdr_cap_toNat_eqs c s).1 ▸ hl)
  have hal0 := (hdr_cur_toNat_eqs c s hlen).2.1
  have hcv0 := (hdr_cur_toNat_eqs c s hlen).1
  have hcl0_nat := hdr_cur_level_toNat hlen hw.cur_level_le
  have hm0 := open_dense (P_ex := fun st _ => st = s) walkRunArrs_nodup hlen hext_le0 rfl hm
  refine ⟨toFullHdr c s, F_cur, toArrVals s,
    denseExtraFrame c walkRunArrs (fun st _ => st = s) c.hdr (toFullHdr c s) ⋆ R,
    walkHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide),
    (by dsimp only [toFullHdr]; exact hdm0), hcw0.arena,
    (by dsimp only [toFullHdr]; simpa only [toFullHdr] using hcw0.watches),
    hlm0, hal0.symm ▸ arenaVarsNodup_of_legacy hnd0, hcw0.srch_ok,
    denseWatchLargeOk_of_legacy hlen hw.bcp_ok, by simpa only [sep_assoc] using hm0, ?_⟩
  intro oom' wlen' wu' nb' fuel' wcnt' vs' m' h' hb' hlens' hun' hva' hfl' hlv' hpt'
    har' hmw' hlm' hnd' hperm' hfu' hsrch' hwat' hm'
  have hfr : DenseHdrFrame (toFullHdr c s) h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [denseExtraFrame_congr hfr (fun _ => Iff.rfl)] at hm'
  obtain ⟨s_ex, s', _, _, hex, hhdr, hlen', hel_le, hin, hout, hcv', hal', _, _, _, _, _,
    hcl', hel', hfl_eq, hdm', _, _, _, _, hprb', hm_out⟩ :=
    reconstruct_dense walkRunArrs_nodup (by decide) hb'.dense hlens'
      (by simpa only [sep_assoc] using hm')
  rw [show s_ex = s from hex] at hout
  have hcv_s' : s'.core.cur_vars = s.core.cur_vars := by
    rw [hcv', ← hcv0]; rfl
  have hal_s' : s'.core.arena_len = s.core.arena_len := by
    rw [hal', ← hal0]; rfl
  have hcl_s' : s'.core.cur_level = s.core.cur_level := by
    rw [hcl', ← hcl0_nat]; rfl
  have hel_s' : s'.scratch.extend_len = s.scratch.extend_len := by
    rw [hel', ← hdr_extend_len_toNat hext_le0]; rfl
  have har_eq : (toArrVals s').arena = vs'.arena := hin .arena (by decide)
  have hll_s' : FullLastLearnedWf s' :=
    lastLearnedWf_walk hll0 hal0 hal_s' (hout .last_learned (by decide)) har_eq hperm'
  have hfd_s' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := by
    have hfd_eq : s'.core.frame_dec = s.core.frame_dec := hout .frame_dec (by decide)
    rw [hhdr, hfd_eq]
    intro L h1 hle
    have hcl_eq' : h'.cur_level = (toFullHdr c s).cur_level := rfl
    have hcv_eq' : h'.cur_vars = (toFullHdr c s).cur_vars := rfl
    rw [hcl_eq', hcl0_nat] at hle
    rw [hcv_eq', hcv0]
    exact hw.frame_dec_lt L h1 hle
  have hcw_s' : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact coreWitnessInv_congr_vals
      (hin .values (by decide)) (hin .level (by decide))
      ((hout .reason (by decide)).trans (hun' .reason (by decide)).symm)
      ((hout .trail (by decide)).trans (hun' .trail (by decide)).symm)
      ((hout .trail_pos (by decide)).trans (hun' .trail_pos (by decide)).symm)
      ((hout .frame_trail (by decide)).trans (hun' .frame_trail (by decide)).symm)
      (hin .watch_vec (by decide)) (hin .arena (by decide)) (hin .watch_stk (by decide))
      (Proofs.Walk.walk_coreWitnessInv_of_arenaPermEq hcw0 rfl rfl rfl rfl rfl hva' hlv'
        (hun' .reason (by decide)) (hun' .trail (by decide)) (hun' .trail_pos (by decide))
        (hun' .frame_trail (by decide)) har' hmw' hperm' hsrch')
  have hwat_s' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact Proofs.Dense.denseWatchLargeOk_congr hwat' rfl rfl rfl rfl
      (hin .arena (by decide)) (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  have hdm_eq : h'.dense_mode = (toFullHdr c s).dense_mode := rfl
  have hprb_eq : h'.probing = (toFullHdr c s).probing := rfl
  have hlm_eq : (toArrVals s').lit_mark = vs'.lit_mark := hin .lit_mark (by decide)
  have hmrk_eq : s'.core.mrk = s.core.mrk := hout .mark (by decide)
  have har_s' : s'.core.arena = vs'.arena := har_eq
  exact hQ () s' m' hlen'
    ⟨fullSparseInv_to_walk hlen' (by rw [hhdr, hcl']) hfd_s' hcw_s' hwat_s'
        (fun v hv => hmrk_eq ▸ hsp.2.1.1 v hv)
        (hhdr ▸ hlm_eq ▸ hlm')
        (hhdr ▸ har_eq ▸ hnd')
        hll_s' (hel_s' ▸ hext_le0) (by rw [hdm', hdm_eq]; exact hdm0),
      arenaPermEq_to_legacy hal_s' (by
        change Spec.Dense.ArenaPermEq s.core.arena_len s.core.arena s'.core.arena
        rw [← hal0, har_s']; exact hperm'),
      hcv_s', hcl_s', (by rw [hfl_eq]; exact hfu'), (by rw [hprb', hprb_eq]; rfl),
      ⟨hout .last_learned (by decide), hel_s'⟩⟩ hm_out

/-- `10`: `kissat_warmup`. -/
theorem warmup_legacy_le :
    Proof.Walk.Spec.walkSpec.Le Spec.Walk.warmupSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, hlen, hsp, hm, hQ⟩
  obtain ⟨F_cur, hw⟩ := hsp.1.witness
  have hext_le0 := hsp.2.2.2.1.2
  have hll0 := hsp.2.2.2.1.1
  have hnd0 := hsp.2.2.1
  have hdm0 := hsp.2.2.2.2
  have hcw0 := coreWitnessInv_of_legacy hlen hw
  have hal0 := (hdr_cur_toNat_eqs c s hlen).2.1
  have hcv0 := (hdr_cur_toNat_eqs c s hlen).1
  have hcl0_nat := hdr_cur_level_toNat hlen hw.cur_level_le
  have hm0 := open_denseM6 (P_ex := fun st _ => st = s) walkWarmupArrs_nodup hlen hext_le0 rfl hm
  refine ⟨toFullHdr c s, F0, F_cur, ext, toArrVals s,
    denseExtraFrame c walkWarmupArrs (fun st _ => st = s) c.hdr (toFullHdr c s) ⋆ R,
    m6Geom_of_legacy hcfg hext, walkHdrBounds_of_legacy hlen,
    (hdr_cap_toNat_eqs c s).2.2.2.1.symm ▸ c.hdel,
    arrLensOk_of_legacy hlen (by decide), hcw0, denseWatchLargeOk_of_legacy hlen hw.bcp_ok,
    hal0.symm ▸ arenaVarsNodup_of_legacy hnd0, hdm0,
    by simpa only [sep_assoc] using hm0, ?_⟩
  intro unass' te' prop' unfl' wlen' wu' hl' qsi' qss' ta' ba' oom' fuel' ext' vs' m'
    h' hm6' hb' hlens' hun' hcw' hwat' hnd' hperm' hfu' hfd' hm'
  have hfr : DenseHdrFrame (toFullHdr c s) h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [denseExtraFrame_congr hfr (fun _ => Iff.rfl)] at hm'
  obtain ⟨s_ex, s', _, _, hex, hhdr, hlen', hel_le, hin, hout, hcv', hal', _, _, _, _, _,
    hcl', hel', hfl_eq, hdm', _, _, _, _, hprb', hm_out⟩ :=
    reconstruct_denseM6 walkWarmupArrs_nodup (by decide) hb'.dense hlens'
      (by simpa only [sep_assoc] using hm')
  rw [show s_ex = s from hex] at hout
  have hcv_s' : s'.core.cur_vars = s.core.cur_vars := by
    rw [hcv', ← hcv0]; rfl
  have hal_s' : s'.core.arena_len = s.core.arena_len := by
    rw [hal', ← hal0]; rfl
  have hcl_s' : s'.core.cur_level = s.core.cur_level := by
    rw [hcl', ← hcl0_nat]; rfl
  have hel_s' : s'.scratch.extend_len = s.scratch.extend_len := by
    rw [hel', ← hdr_extend_len_toNat hext_le0]; rfl
  have har_eq : (toArrVals s').arena = vs'.arena := hin .arena (by decide)
  have hll_s' : FullLastLearnedWf s' :=
    lastLearnedWf_walk hll0 hal0 hal_s' (hout .last_learned (by decide)) har_eq hperm'
  have hlm_s' : LitMarksClear (toFullHdr c s').max_vars.toNat (toArrVals s').lit_mark := by
    have hlm_eq : (toArrVals s').lit_mark = (toArrVals s).lit_mark := hout .lit_mark (by decide)
    rw [hhdr, hlm_eq]
    intro l hl
    have hmx_eq : h'.max_vars = (toFullHdr c s).max_vars := rfl
    rw [hmx_eq, (hdr_cap_toNat_eqs c s).1] at hl
    exact hsp.2.1.2 l hl
  have hfd_s' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := by
    rw [hhdr]
    by_cases h0 : h'.cur_level = 0#64
    · exact frameDecOk_of_level0 h0
    · have hfdeq : vs'.frame_dec = (toArrVals s).frame_dec := hfd' h0
      have hfd_s : s'.core.frame_dec = s.core.frame_dec :=
        (hin .frame_dec (by decide)).trans hfdeq
      rw [hfd_s]
      intro L h1 hle
      have hcl_eq' : h'.cur_level = (toFullHdr c s).cur_level := rfl
      have hcv_eq' : h'.cur_vars = (toFullHdr c s).cur_vars := rfl
      rw [hcl_eq', hcl0_nat] at hle
      rw [hcv_eq', hcv0]
      exact hw.frame_dec_lt L h1 hle
  have hcw_s' : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact coreWitnessInv_congr_vals
      (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide))
      (hin .watch_vec (by decide)) (hin .arena (by decide)) (hin .watch_stk (by decide))
      hcw'
  have hwat_s' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact Proofs.Dense.denseWatchLargeOk_congr hwat' rfl rfl rfl rfl
      (hin .arena (by decide)) (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  have hdm_eq : h'.dense_mode = (toFullHdr c s).dense_mode := rfl
  have hprb_eq : h'.probing = (toFullHdr c s).probing := rfl
  have hmrk_eq : s'.core.mrk = s.core.mrk := hout .mark (by decide)
  have har_s' : s'.core.arena = vs'.arena := har_eq
  exact hQ () ext' s' m' (m6HdrExtOk_of_m6Geom hm6') trivial hlen'
    ⟨fullSparseInv_to_walk hlen' (by rw [hhdr, hcl']) hfd_s' hcw_s' hwat_s'
        (fun v hv => hmrk_eq ▸ hsp.2.1.1 v hv)
        hlm_s'
        (hhdr ▸ har_eq ▸ hnd')
        hll_s' (hel_s' ▸ hext_le0) (by rw [hdm', hdm_eq]; exact hdm0),
      arenaPermEq_to_legacy hal_s' (by
        change Spec.Dense.ArenaPermEq s.core.arena_len s.core.arena s'.core.arena
        rw [← hal0, har_s']; exact hperm'),
      hcv_s', hcl_s', (by rw [hfl_eq]; exact hfu'),
      (fun hp0 => by rw [hprb', hprb_eq]; exact hp0),
      ⟨hout .last_learned (by decide), hel_s'⟩⟩ hm_out

/-- `11`: `kissat_walk`. -/
theorem walk_legacy_le :
    Proof.Walk.Spec.walkSpec.Le Spec.Walk.walkSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, hlen, hsp, hm, hQ⟩
  obtain ⟨F_cur, hw⟩ := hsp.1.witness
  have hext_le0 := hsp.2.2.2.1.2
  have hll0 := hsp.2.2.2.1.1
  have hnd0 := hsp.2.2.1
  have hdm0 := hsp.2.2.2.2
  have hcw0 := coreWitnessInv_of_legacy hlen hw
  have hal0 := (hdr_cur_toNat_eqs c s hlen).2.1
  have hcv0 := (hdr_cur_toNat_eqs c s hlen).1
  have hcl0_nat := hdr_cur_level_toNat hlen hw.cur_level_le
  have hlm0 : LitMarksClear (toFullHdr c s).max_vars.toNat (toArrVals s).lit_mark :=
    fun l hl => hsp.2.1.2 l ((hdr_cap_toNat_eqs c s).1 ▸ hl)
  have hm0 := open_denseM6 (P_ex := fun st _ => st = s) walkArrs_nodup hlen hext_le0 rfl hm
  refine ⟨toFullHdr c s, F0, F_cur, ext, toArrVals s,
    denseExtraFrame c walkArrs (fun st _ => st = s) c.hdr (toFullHdr c s) ⋆ R,
    m6Geom_of_legacy hcfg hext, walkHdrBounds_of_legacy hlen,
    (hdr_cap_toNat_eqs c s).2.2.2.1.symm ▸ c.hdel,
    arrLensOk_of_legacy hlen (by decide), hcw0, denseWatchLargeOk_of_legacy hlen hw.bcp_ok, hlm0,
    hal0.symm ▸ arenaVarsNodup_of_legacy hnd0, hdm0,
    by simpa only [sep_assoc] using hm0, ?_⟩
  intro unass' te' prop' unfl' wlen' wu' nb' hl' qsi' qss' ta' ba' oom' fuel' wcnt'
    ext' vs' m' h' hm6' hb' hlens' hun' hcw' hwat' hlm' hnd' hperm' hfu' hfd' hm'
  have hfr : DenseHdrFrame (toFullHdr c s) h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [denseExtraFrame_congr hfr (fun _ => Iff.rfl)] at hm'
  obtain ⟨s_ex, s', _, _, hex, hhdr, hlen', hel_le, hin, hout, hcv', hal', _, _, _, _, _,
    hcl', hel', hfl_eq, hdm', _, _, _, _, hprb', hm_out⟩ :=
    reconstruct_denseM6 walkArrs_nodup (by decide) hb'.dense hlens'
      (by simpa only [sep_assoc] using hm')
  rw [show s_ex = s from hex] at hout
  have hcv_s' : s'.core.cur_vars = s.core.cur_vars := by
    rw [hcv', ← hcv0]; rfl
  have hal_s' : s'.core.arena_len = s.core.arena_len := by
    rw [hal', ← hal0]; rfl
  have hcl_s' : s'.core.cur_level = s.core.cur_level := by
    rw [hcl', ← hcl0_nat]; rfl
  have hel_s' : s'.scratch.extend_len = s.scratch.extend_len := by
    rw [hel', ← hdr_extend_len_toNat hext_le0]; rfl
  have har_eq : (toArrVals s').arena = vs'.arena := hin .arena (by decide)
  have hll_s' : FullLastLearnedWf s' :=
    lastLearnedWf_walk hll0 hal0 hal_s' (hout .last_learned (by decide)) har_eq hperm'
  have hfd_s' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := by
    rw [hhdr]
    by_cases h0 : h'.cur_level = 0#64
    · exact frameDecOk_of_level0 h0
    · have hfdeq : vs'.frame_dec = (toArrVals s).frame_dec := hfd' h0
      have hfd_s : s'.core.frame_dec = s.core.frame_dec :=
        (hin .frame_dec (by decide)).trans hfdeq
      rw [hfd_s]
      intro L h1 hle
      have hcl_eq' : h'.cur_level = (toFullHdr c s).cur_level := rfl
      have hcv_eq' : h'.cur_vars = (toFullHdr c s).cur_vars := rfl
      rw [hcl_eq', hcl0_nat] at hle
      rw [hcv_eq', hcv0]
      exact hw.frame_dec_lt L h1 hle
  have hcw_s' : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact coreWitnessInv_congr_vals
      (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide))
      (hin .watch_vec (by decide)) (hin .arena (by decide)) (hin .watch_stk (by decide))
      hcw'
  have hwat_s' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact Proofs.Dense.denseWatchLargeOk_congr hwat' rfl rfl rfl rfl
      (hin .arena (by decide)) (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  have hdm_eq : h'.dense_mode = (toFullHdr c s).dense_mode := rfl
  have hprb_eq : h'.probing = (toFullHdr c s).probing := rfl
  have hlm_eq : (toArrVals s').lit_mark = vs'.lit_mark := hin .lit_mark (by decide)
  have hmrk_eq : s'.core.mrk = s.core.mrk := hout .mark (by decide)
  have har_s' : s'.core.arena = vs'.arena := har_eq
  exact hQ () ext' s' m' (m6HdrExtOk_of_m6Geom hm6') trivial hlen'
    ⟨fullSparseInv_to_walk hlen' (by rw [hhdr, hcl']) hfd_s' hcw_s' hwat_s'
        (fun v hv => hmrk_eq ▸ hsp.2.1.1 v hv)
        (hhdr ▸ hlm_eq ▸ hlm')
        (hhdr ▸ har_eq ▸ hnd')
        hll_s' (hel_s' ▸ hext_le0) (by rw [hdm', hdm_eq]; exact hdm0),
      arenaPermEq_to_legacy hal_s' (by
        change Spec.Dense.ArenaPermEq s.core.arena_len s.core.arena s'.core.arena
        rw [← hal0, har_s']; exact hperm'),
      hcv_s', hcl_s', (by rw [hfl_eq]; exact hfu'),
      (fun hp0 => by rw [hprb', hprb_eq]; exact hp0),
      ⟨hout .last_learned (by decide), hel_s'⟩⟩ hm_out

/-- `12`: `kissat_rephase`. -/
theorem rephase_legacy_le :
    Proof.Walk.Spec.rephaseSpec.Le Spec.Walk.rephaseSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, hlen, hsp, hm, hQ⟩
  obtain ⟨F_cur, hw⟩ := hsp.1.witness
  have hext_le0 := hsp.2.2.2.1.2
  have hll0 := hsp.2.2.2.1.1
  have hnd0 := hsp.2.2.1
  have hdm0 := hsp.2.2.2.2
  have hcw0 := coreWitnessInv_of_legacy hlen hw
  have hal0 := (hdr_cur_toNat_eqs c s hlen).2.1
  have hcv0 := (hdr_cur_toNat_eqs c s hlen).1
  have hcl0_nat := hdr_cur_level_toNat hlen hw.cur_level_le
  have hlm0 : LitMarksClear (toFullHdr c s).max_vars.toNat (toArrVals s).lit_mark :=
    fun l hl => hsp.2.1.2 l ((hdr_cap_toNat_eqs c s).1 ▸ hl)
  have hm0 := open_denseM6 (P_ex := fun st _ => st = s) walkArrs_nodup hlen hext_le0 rfl hm
  refine ⟨toFullHdr c s, F0, F_cur, ext, toArrVals s,
    denseExtraFrame c walkArrs (fun st _ => st = s) c.hdr (toFullHdr c s) ⋆ R,
    m6Geom_of_legacy hcfg hext, walkHdrBounds_of_legacy hlen,
    (hdr_cap_toNat_eqs c s).2.2.2.1.symm ▸ c.hdel,
    arrLensOk_of_legacy hlen (by decide), hcw0, denseWatchLargeOk_of_legacy hlen hw.bcp_ok, hlm0,
    hal0.symm ▸ arenaVarsNodup_of_legacy hnd0, hdm0,
    by simpa only [sep_assoc] using hm0, ?_⟩
  intro unass' te' prop' cl' unfl' wlen' wu' nb' hl' qsi' qss' ta' ba' oom' fuel' wcnt'
    rep' rlim' ext' vs' m' h' hm6' hb' hlens' hun' hcw' hwat' hlm' hnd' hperm' hst_cl' hcl_le'
    hfu' hfd' hm'
  have hfr : DenseHdrFrame (toFullHdr c s) h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [denseExtraFrame_congr hfr (fun _ => Iff.rfl)] at hm'
  obtain ⟨s_ex, s', _, _, hex, hhdr, hlen', hel_le, hin, hout, hcv', hal', _, _, _, _, _,
    hcl', hel', hfl_eq, hdm', _, _, _, _, hprb', hm_out⟩ :=
    reconstruct_denseM6 walkArrs_nodup (by decide) hb'.dense hlens'
      (by simpa only [sep_assoc] using hm')
  rw [show s_ex = s from hex] at hout
  have hcv_s' : s'.core.cur_vars = s.core.cur_vars := by
    rw [hcv', ← hcv0]; rfl
  have hal_s' : s'.core.arena_len = s.core.arena_len := by
    rw [hal', ← hal0]; rfl
  have hel_s' : s'.scratch.extend_len = s.scratch.extend_len := by
    rw [hel', ← hdr_extend_len_toNat hext_le0]; rfl
  have har_eq : (toArrVals s').arena = vs'.arena := hin .arena (by decide)
  have hll_s' : FullLastLearnedWf s' :=
    lastLearnedWf_walk hll0 hal0 hal_s' (hout .last_learned (by decide)) har_eq hperm'
  have hcl_bv : h'.cur_level = cl' := rfl
  have hfd_s' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := by
    rw [hhdr]
    by_cases h0 : h'.cur_level = 0#64
    · exact frameDecOk_of_level0 h0
    · have hfdeq : vs'.frame_dec = (toArrVals s).frame_dec := hfd' h0
      have hfd_s : s'.core.frame_dec = s.core.frame_dec :=
        (hin .frame_dec (by decide)).trans hfdeq
      rw [hfd_s]
      intro L h1 hle
      have hcv_eq' : h'.cur_vars = (toFullHdr c s).cur_vars := rfl
      have hcl_eq' : h'.cur_level.toNat ≤ (toFullHdr c s).cur_level.toNat := by
        rw [hcl_bv]; exact hcl_le'
      rw [hcv_eq', hcv0]
      exact hw.frame_dec_lt L h1 (Nat.le_trans hle (hcl0_nat ▸ hcl_eq'))
  have hcw_s' : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact coreWitnessInv_congr_vals
      (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide))
      (hin .watch_vec (by decide)) (hin .arena (by decide)) (hin .watch_stk (by decide))
      hcw'
  have hwat_s' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact Proofs.Dense.denseWatchLargeOk_congr hwat' rfl rfl rfl rfl
      (hin .arena (by decide)) (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  have hdm_eq : h'.dense_mode = (toFullHdr c s).dense_mode := rfl
  have hlm_eq : (toArrVals s').lit_mark = vs'.lit_mark := hin .lit_mark (by decide)
  have hmrk_eq : s'.core.mrk = s.core.mrk := hout .mark (by decide)
  have har_s' : s'.core.arena = vs'.arena := har_eq
  exact hQ () ext' s' m' (m6HdrExtOk_of_m6Geom hm6') trivial hlen'
    ⟨fullSparseInv_to_walk hlen' (by rw [hhdr, hcl']) hfd_s' hcw_s' hwat_s'
        (fun v hv => hmrk_eq ▸ hsp.2.1.1 v hv)
        (hhdr ▸ hlm_eq ▸ hlm')
        (hhdr ▸ har_eq ▸ hnd')
        hll_s' (hel_s' ▸ hext_le0) (by rw [hdm', hdm_eq]; exact hdm0),
      arenaPermEq_to_legacy hal_s' (by
        change Spec.Dense.ArenaPermEq s.core.arena_len s.core.arena s'.core.arena
        rw [← hal0, har_s']; exact hperm'),
      fun hst => by
        rw [hcl', hcl_bv, hst_cl' (by simpa [toFullHdr] using hst)]; rfl,
      by rw [hcl', hcl_bv, ← hcl0_nat]; exact hcl_le',
      (by rw [hfl_eq]; exact hfu'), ⟨hout .last_learned (by decide), hel_s'⟩⟩ hm_out

/-! ## 4. Row-Wise `SpecRowsLe` Refinement Table (`13` Rows) -/

/-- Row-wise refinement across all `13` rows of `Proof.Walk.Spec.specs` vs `Spec.Walk.specs`. -/
theorem walk_specRowsLe :
    SpecRowsLe Proof.Walk.Spec.specs Spec.Walk.specs :=
  .cons (SpecEntryLe.of_same walkFitCbval_legacy_le) <|
  .cons (SpecEntryLe.of_same walkEffort_legacy_le) <|
  .cons (SpecEntryLe.of_same walkInitValues_legacy_le) <|
  .cons (SpecEntryLe.of_same walkCollectClauses_legacy_le) <|
  .cons (SpecEntryLe.of_same walkConnectOccurrences_legacy_le) <|
  .cons (SpecEntryLe.of_same walkBreakValue_legacy_le) <|
  .cons (SpecEntryLe.of_same walkPickLiteral_legacy_le) <|
  .cons (SpecEntryLe.of_same walkFlipLiteral_legacy_le) <|
  .cons (SpecEntryLe.of_same walkSaveMin_legacy_le) <|
  .cons (SpecEntryLe.of_same walkRun_legacy_le) <|
  .cons (SpecEntryLe.of_same warmup_legacy_le) <|
  .cons (SpecEntryLe.of_same walk_legacy_le) <|
  .cons (SpecEntryLe.of_same rephase_legacy_le) .nil

/-! ## 5. FrameCalc `SegCert` Re-export & Single-Line `#print axioms` (`<= std3`) -/

theorem walk_cert :
    SegCert Proofs.Walk.deps Src.Walk.fns Spec.Walk.specs :=
  Proofs.Walk.cert

#print axioms walk_specs_length
#print axioms walk_specs_sigs
#print axioms walkFitCbval_legacy_le
#print axioms walkEffort_legacy_le
#print axioms walkInitValues_legacy_le
#print axioms walkCollectClauses_legacy_le
#print axioms walkConnectOccurrences_legacy_le
#print axioms walkBreakValue_legacy_le
#print axioms walkPickLiteral_legacy_le
#print axioms walkFlipLiteral_legacy_le
#print axioms walkSaveMin_legacy_le
#print axioms walkRun_legacy_le
#print axioms warmup_legacy_le
#print axioms walk_legacy_le
#print axioms rephase_legacy_le
#print axioms walk_specRowsLe
#print axioms walk_cert

#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_fit_cbval_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_effort_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_init_values_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_collect_clauses_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_connect_occurrences_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_break_value_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_pick_literal_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_flip_literal_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_save_minimum_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_run_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_warmup_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_rephase_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.specs_sigs
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Walk.cert
#assert_std3 LeanQbeTest.T.KissatWalkSpecTest.walk_specRowsLe

end LeanQbeTest.T.KissatWalkSpecTest