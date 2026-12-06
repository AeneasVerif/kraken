/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch
public import LeanQbe.T.Examples.Kissat.Spec.Transitive
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Probe
public import LeanQbe.T.Examples.Kissat.Proofs.Probe.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Calls
import LeanQbe.T.Examples.Kissat.Proofs.Probe.kissat_probe_delta_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Probe.kissat_probe
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Spec.Config.Base
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Canonical Upward-Only Certificate Hub for `Probe` (`Proofs.Probe`)

Assembles `SegCert deps Src.Probe.fns Spec.Probe.specs` from the `2` per-function FrameCalc
WP proofs (`kissat_probe_delta_ticks`, `kissat_probe`) (`set_option framecalc.check true`,
`0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Probe

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Src.Probe
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Probe
open LeanQbe.T.Examples.Kissat.Proofs.Tiers
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-- Small-footprint upstream specification table covering all external callees of `Src.Probe`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Tiers.specs ++ Spec.Dense.specs ++ Spec.PropSearch.specs ++ Spec.Transitive.specs ++
    Spec.Float64.specs ++ Spec.Limits.specs ++
    [ ⟨"kissat_classify", [i64], [], classifySpecWith probeEmpFrame, true⟩
    , ⟨"kissat_congruence", [i64, i64], [i64],
        probeDenseCallSpec [i64] true probeEmpFrame, true⟩
    , ⟨"kissat_substitute", [i64], [i64], probeSparseM6CallSpec [] probeEmpFrame false, true⟩
    , ⟨"kissat_binary_clauses_backbone", [i64, i64], [i64],
        probeSparseM6CallSpec [i64] probeEmpFrame, true⟩
    , ⟨"kissat_vivify", [i64], [i64], probeSparseM6CallSpec [] probeEmpFrame, true⟩
    , ⟨"kissat_sweep", [i64, i64, i64], [i64],
        probeDenseCallSpec [i64, i64] true probeEmpFrame, true⟩
    , ⟨"kissat_factor", [i64, i64], [i64], probeDenseCallSpec [i64] false probeEmpFrame, true⟩ ]

public theorem specs_sigs :
    Spec.Probe.specs.map SpecEntry.sig = Src.Probe.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Probe.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Probe.specs.all SpecEntry.noExit = true := rfl

private theorem probeDt_implies_hPres {Γ : Env}
    (hDt : Γ.Has "kissat_probe_delta_ticks" probeDeltaTicksSpec) :
    Γ.Has "kissat_probe_delta_ticks" (probeHPresSpec [.bool] [i64] probeEmpFrame) := by
  rintro ⟨hp, init, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hb, hl, hm, hQ⟩
  refine hDt (hp, init, ()) m Q X
    ⟨h, ext, ArrSet h probeArrs vs ⋆ swpSchedRegion h ⋆ probeEmpFrame hp h ⋆ R, hm6, ?_, ?_⟩
  · unfold ProbeMem at hm; dsimp only [probeEmpFrame] at hm ⊢; framecalc using hm
  · intro r ext' m' hm6' _ hm'
    refine hQ (r, ()) h ext' vs m' hm6' rfl (FullHdr.CfgEq.refl h) hb hl rfl rfl
      (ProbeCoreArrsEq.refl vs) ?_
    unfold ProbeMem; dsimp only [probeEmpFrame] at hm' ⊢; framecalc using hm'

private theorem delaying_implies_hPres {Γ : Env}
    (hDel : Γ.Has "kissat_delaying" delayingSpec) :
    Γ.Has "kissat_delaying" (probeHPresSpec [i64] [.bool] probeEmpFrame) := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hb, hl, hm, hQ⟩
  refine hDel (hp, id, ()) m Q X
    ⟨h, ext, ArrSet h probeArrs vs ⋆ swpSchedRegion h ⋆ probeEmpFrame hp h ⋆ R, hm6, ?_, ?_⟩
  · unfold ProbeMem at hm; dsimp only [probeEmpFrame] at hm ⊢; framecalc using hm
  · intro r ext' m' hm6' _ hm'
    refine hQ (r, ()) h ext' vs m' hm6' rfl (FullHdr.CfgEq.refl h) hb hl rfl rfl
      (ProbeCoreArrsEq.refl vs) ?_
    unfold ProbeMem; dsimp only [probeEmpFrame] at hm' ⊢; framecalc using hm'

private theorem reduceDelay_implies_hPres {Γ : Env}
    (hRed : Γ.Has "kissat_reduce_delay" reduceDelaySpec) :
    Γ.Has "kissat_reduce_delay" (probeHPresSpec [i64] [] probeEmpFrame) := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hb, hl, hm, hQ⟩
  refine hRed (hp, id, ()) m Q X
    ⟨h, ext, ArrSet h probeArrs vs ⋆ swpSchedRegion h ⋆ probeEmpFrame hp h ⋆ R, hm6, ?_, ?_⟩
  · unfold ProbeMem at hm; dsimp only [probeEmpFrame] at hm ⊢; framecalc using hm
  · intro ext' m' hm6' _ hm'
    refine hQ () h ext' vs m' hm6' rfl (FullHdr.CfgEq.refl h) hb hl rfl rfl
      (ProbeCoreArrsEq.refl vs) ?_
    unfold ProbeMem; dsimp only [probeEmpFrame] at hm' ⊢; framecalc using hm'

private theorem bumpDelay_implies_hPres {Γ : Env}
    (hBmp : Γ.Has "kissat_bump_delay" bumpDelaySpec) :
    Γ.Has "kissat_bump_delay" (probeHPresSpec [i64] [] probeEmpFrame) := by
  rintro ⟨hp, id, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hb, hl, hm, hQ⟩
  refine hBmp (hp, id, ()) m Q X
    ⟨h, ext, ArrSet h probeArrs vs ⋆ swpSchedRegion h ⋆ probeEmpFrame hp h ⋆ R, hm6, ?_, ?_⟩
  · unfold ProbeMem at hm; dsimp only [probeEmpFrame] at hm ⊢; framecalc using hm
  · intro ext' m' hm6' _ hm'
    refine hQ () h ext' vs m' hm6' rfl (FullHdr.CfgEq.refl h) hb hl rfl rfl
      (ProbeCoreArrsEq.refl vs) ?_
    unfold ProbeMem; dsimp only [probeEmpFrame] at hm' ⊢; framecalc using hm'

private theorem getWm_implies_probeWm {Γ : Env}
    (hWm : Γ.Has "kissat_get_watermark" getWatermarkSpec) :
    Γ.Has "kissat_get_watermark" (probeWmCallSpec [] [i64] probeEmpFrame) := by
  rintro ⟨hp, kind, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hk8, hm6, hb, hl, hm, hQ⟩
  refine hWm (hp, kind, ()) m Q X ?_
  dsimp only [getWatermarkSpec]
  simp only [hk8, ite_true]
  rw [sep_assoc, probeMem_to_wmMem] at hm
  refine ⟨false, ext, h.switched,
    (bytes hp ((FullHdr.toBytes h).take 560) ⋆
      bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568)) ⋆
      ArrSet h probeArrs vs ⋆ swpSchedRegion h ⋆ (probeEmpFrame hp h ⋆ R),
    hk8, hm6.len, (fun hc => by cases hc), hm, ?_⟩
  intro r ext' m' hinit' _ _ _ hm'
  rw [← probeMem_to_wmMem, ← sep_assoc] at hm'
  exact hQ (r, ()) h ext' vs m' ⟨hm6.cfg, hinit'.1⟩ rfl (FullHdr.CfgEq.refl h) hb hl rfl rfl
    (ProbeCoreArrsEq.refl vs) hm'

private theorem setWm_implies_probeWm {Γ : Env}
    (hWm : Γ.Has "kissat_set_watermark" setWatermarkSpec) :
    Γ.Has "kissat_set_watermark" (probeWmCallSpec [i64] [] probeEmpFrame) := by
  rintro ⟨hp, kind, val, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hk8, hm6, hb, hl, hm, hQ⟩
  refine hWm (hp, kind, val, ()) m Q X ?_
  dsimp only [setWatermarkSpec]
  simp only [hk8, ite_true]
  rw [sep_assoc, probeMem_to_wmMem] at hm
  refine ⟨false, ext, h.switched,
    (bytes hp ((FullHdr.toBytes h).take 560) ⋆
      bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568)) ⋆
      ArrSet h probeArrs vs ⋆ swpSchedRegion h ⋆ (probeEmpFrame hp h ⋆ R),
    hk8, hm6.len, (fun hc => by cases hc), hm, ?_⟩
  intro ext' m' hinit' _ _ hm'
  rw [← probeMem_to_wmMem, ← sep_assoc] at hm'
  exact hQ () h ext' vs m' ⟨hm6.cfg, hinit'.1⟩ rfl (FullHdr.CfgEq.refl h) hb hl rfl rfl
    (ProbeCoreArrsEq.refl vs) hm'

private theorem scaleDelta_implies_with {Γ : Env}
    (hSc : Γ.Has "kissat_scale_delta_probe" scaleDeltaProbeSpec) :
    Γ.Has "kissat_scale_delta_probe" (scaleDeltaProbeSpecWith probeEmpFrame) := by
  rintro ⟨hp, delta, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, _, _, _, hm, hQ⟩
  refine hSc (hp, delta, ()) m Q X ⟨h, array64 (hp - 2304#64) ext ⋆ ArrSet h probeArrs vs ⋆
    swpSchedRegion h ⋆ probeEmpFrame hp h ⋆ R, ?_, hQ⟩
  unfold ProbeMem at hm; framecalc using hm

private theorem extGet64_implies_hPres {Γ : Env}
    (hExt : Γ.Has "kissat_ext_get64" extGet64Spec) :
    Γ.Has "kissat_ext_get64" (probeHPresSpec [i64] [i64] probeEmpFrame) := by
  rintro ⟨hp, idx, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hb, hl, hm, hQ⟩
  have hm0 := hm
  unfold ProbeMem at hm
  rw [ArrSet.extract glueUsed_mem_probeArrs] at hm
  dsimp only [arrAtom] at hm
  refine hExt (hp, idx, ()) m Q X ⟨h, vs.glue_used,
    array64 (hp - 2304#64) ext ⋆ ArrSet h (probeArrs.erase .glue_used) vs ⋆
      swpSchedRegion h ⋆ probeEmpFrame hp h ⋆ R,
    hl .glue_used glueUsed_mem_probeArrs, (by framecalc using hm), ?_⟩
  exact hQ (_, ()) h ext vs m hm6 rfl (FullHdr.CfgEq.refl h) hb hl rfl rfl
    (ProbeCoreArrsEq.refl vs) hm0

private theorem enterDense_implies_call {Γ : Env}
    (hEn : Γ.Has "kissat_enter_dense_mode" enterDenseModeSpec) :
    Γ.Has "kissat_enter_dense_mode" (probeEnterDenseCallSpec [] probeEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  have ⟨F_cur, hspW⟩ := hsp
  have hcarve := probeMem_carve_sub enterDenseArrs enterDenseArrs_subset_probeArrs
    enterDenseArrs_nodup hp h ext vs (probeEmpFrame hp h ⋆ R) m
    (by simpa only [sep_assoc] using hm)
  refine hEn (hp, ()) m Q X ⟨h, F0, ext, vs,
    ArrSet h (probeArrs.filter (· ∉ enterDenseArrs)) vs ⋆ swpSchedRegion h ⋆
      probeEmpFrame hp h ⋆ R,
    hm6, hb.dense, hb.caps, arrLensOk_mono enterDenseArrs_subset_probeArrs hl,
    ⟨F_cur, hspW.witness⟩, hspW.watch_ok, hspW.arena_nodup, hspW.last_learned,
    (fun hc => absurd hspW.dense_zero hc),
    by simpa only [sep_assoc] using hcarve, ?_⟩
  intro ok h' ext' vs' m' hm6' _ hfr' hd' hl' hnd' hll' hfl' hcl0' hw' hnz h0' hwat'
    hgu23 hlm' hm'
  let vs'' := mergeArrVals enterDenseArrs vs' vs
  have hm_all : (ProbeMem hp h' ext' vs'' ⋆ probeEmpFrame hp h' ⋆ R) m' := by
    have hm1 := probeMem_merge_sub enterDenseArrs enterDenseArrs_subset_probeArrs
      enterDenseArrs_nodup hp hfr'.cfg (Rest := probeEmpFrame hp h ⋆ R)
      (by simpa only [sep_assoc] using hm')
    rw [← probeEmpFrame_ok hp h h' hfr']; simpa only [sep_assoc] using hm1
  exact hQ ok h' ext' vs'' m' hm6' hfr'.cfg (probeHdrBounds_of_denseFrame hfr' hd' hb)
    (arrLensOk_merge_sub hfr'.cfg hl' hl) hfr'.cur_vars hfl'
    (fun hok => probeDenseInv_of_enterDense hfr' hsp hw' hnd' hll' hcl0' (hnz hok) hgu23 hlm')
    (fun hok =>
      probeSparseInv_of_enterDense_fail hfr' hsp hw' (hwat' hok) hnd' hll' hcl0' (h0' hok)
        hgu23 hlm')
    hm_all

private theorem enterDenseCong_implies_call {Γ : Env}
    (hEn : Γ.Has "kissat_enter_dense_mode_cong" enterDenseModeCongSpec) :
    Γ.Has "kissat_enter_dense_mode_cong" (probeEnterDenseCallSpec [] probeEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  have ⟨F_cur, hspW⟩ := hsp
  have hcarve := probeMem_carve_sub enterDenseArrs enterDenseArrs_subset_probeArrs
    enterDenseArrs_nodup hp h ext vs (probeEmpFrame hp h ⋆ R) m
    (by simpa only [sep_assoc] using hm)
  refine hEn (hp, ()) m Q X ⟨h, F0, ext, vs,
    ArrSet h (probeArrs.filter (· ∉ enterDenseArrs)) vs ⋆ swpSchedRegion h ⋆
      probeEmpFrame hp h ⋆ R,
    hm6, hb.dense, hb.caps, arrLensOk_mono enterDenseArrs_subset_probeArrs hl,
    ⟨F_cur, hspW.witness⟩, hspW.watch_ok, hspW.arena_nodup, hspW.last_learned,
    (fun hc => absurd hspW.dense_zero hc),
    by simpa only [sep_assoc] using hcarve, ?_⟩
  intro ok h' ext' vs' m' hm6' _ hfr' hd' hl' hnd' hll' hfl' hcl0' hw' hnz h0' hwat'
    hgu23 hlm' hm'
  let vs'' := mergeArrVals enterDenseArrs vs' vs
  have hm_all : (ProbeMem hp h' ext' vs'' ⋆ probeEmpFrame hp h' ⋆ R) m' := by
    have hm1 := probeMem_merge_sub enterDenseArrs enterDenseArrs_subset_probeArrs
      enterDenseArrs_nodup hp hfr'.cfg (Rest := probeEmpFrame hp h ⋆ R)
      (by simpa only [sep_assoc] using hm')
    rw [← probeEmpFrame_ok hp h h' hfr']; simpa only [sep_assoc] using hm1
  exact hQ ok h' ext' vs'' m' hm6' hfr'.cfg (probeHdrBounds_of_denseFrame hfr' hd' hb)
    (arrLensOk_merge_sub hfr'.cfg hl' hl) hfr'.cur_vars hfl'
    (fun hok => probeDenseInv_of_enterDense hfr' hsp hw' hnd' hll' hcl0' (hnz hok) hgu23 hlm')
    (fun hok =>
      probeSparseInv_of_enterDense_fail hfr' hsp hw' (hwat' hok) hnd' hll' hcl0' (h0' hok)
        hgu23 hlm')
    hm_all

private theorem enterDenseEx_implies_call {Γ : Env}
    (hEn : Γ.Has "kissat_enter_dense_mode_extended" enterDenseModeExtendedSpec) :
    Γ.Has "kissat_enter_dense_mode_extended" (probeEnterDenseCallSpec [.bool] probeEmpFrame) := by
  rintro ⟨hp, conn, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  have ⟨F_cur, hspW⟩ := hsp
  have hcarve := probeMem_carve_sub enterDenseArrs enterDenseArrs_subset_probeArrs
    enterDenseArrs_nodup hp h ext vs (probeEmpFrame hp h ⋆ R) m
    (by simpa only [sep_assoc] using hm)
  refine hEn (hp, conn, ()) m Q X ⟨h, F0, ext, vs,
    ArrSet h (probeArrs.filter (· ∉ enterDenseArrs)) vs ⋆ swpSchedRegion h ⋆
      probeEmpFrame hp h ⋆ R,
    hm6, hb.dense, hb.caps, arrLensOk_mono enterDenseArrs_subset_probeArrs hl,
    ⟨F_cur, hspW.witness⟩, hspW.watch_ok, hspW.arena_nodup, hspW.last_learned,
    (fun hc => absurd hspW.dense_zero hc),
    by simpa only [sep_assoc] using hcarve, ?_⟩
  intro ok h' ext' vs' m' hm6' _ hfr' hd' hl' hnd' hll' hfl' hcl0' hw' hnz h0' hwat'
    hgu23 hlm' hm'
  let vs'' := mergeArrVals enterDenseArrs vs' vs
  have hm_all : (ProbeMem hp h' ext' vs'' ⋆ probeEmpFrame hp h' ⋆ R) m' := by
    have hm1 := probeMem_merge_sub enterDenseArrs enterDenseArrs_subset_probeArrs
      enterDenseArrs_nodup hp hfr'.cfg (Rest := probeEmpFrame hp h ⋆ R)
      (by simpa only [sep_assoc] using hm')
    rw [← probeEmpFrame_ok hp h h' hfr']; simpa only [sep_assoc] using hm1
  exact hQ ok h' ext' vs'' m' hm6' hfr'.cfg (probeHdrBounds_of_denseFrame hfr' hd' hb)
    (arrLensOk_merge_sub hfr'.cfg hl' hl) hfr'.cur_vars hfl'
    (fun hok => probeDenseInv_of_enterDense hfr' hsp hw' hnd' hll' hcl0' (hnz hok) hgu23 hlm')
    (fun hok =>
      probeSparseInv_of_enterDense_fail hfr' hsp hw' (hwat' hok) hnd' hll' hcl0' (h0' hok)
        hgu23 hlm')
    hm_all

private theorem flushTrail_implies_with {Γ : Env}
    (hFl : Γ.Has "kissat_flush_trail" flushTrailSpec) :
    Γ.Has "kissat_flush_trail" (probeFlushTrailSpecWith probeEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  obtain ⟨F_cur, hspW⟩ := hsp
  have hft_sub : flushTrailArrs ⊆ probeArrs := by decide
  have hcarve := probeMem_carve_sub flushTrailArrs hft_sub flushTrailArrs_nodup hp h ext vs
    (probeEmpFrame hp h ⋆ R) m (by simpa only [sep_assoc] using hm)
  refine hFl (hp, ()) m Q X ⟨F0, F_cur, h, ext, vs,
    ArrSet h (probeArrs.filter (· ∉ flushTrailArrs)) vs ⋆ swpSchedRegion h ⋆
      probeEmpFrame hp h ⋆ R,
    hm6, PropSearchHdrBounds.ofDenseCaps hb.dense hb.caps, arrLensOk_mono hft_sub hl,
    hspW.witness, hspW.watch_ok, hspW.arena_nodup, hspW.dense_zero,
    (by unfold FlushTrailM6Mem; simpa only [sep_assoc] using hcarve), ?_⟩
  intro r h' ext' vs' m' hm6' _ hfp' hb_ps' hl_ft' _ hgu23 _ hcr_ne20 _ hwat' hnd' hperm'
    hr _ hfl_le _ _ _ hr20 hr0 hr1 hm'
  let vs'' := mergeArrVals flushTrailArrs vs' vs
  have hm_all : (ProbeMem hp h' ext' vs'' ⋆ probeEmpFrame hp h' ⋆ R) m' := by
    have hm'_w : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
        ArrSet h' flushTrailArrs vs' ⋆
        (ArrSet h (probeArrs.filter (· ∉ flushTrailArrs)) vs ⋆ swpSchedRegion h ⋆
          (probeEmpFrame hp h ⋆ R))) m' := by
      unfold FlushTrailM6Mem at hm'; framecalc using hm'
    have hm1 := probeMem_merge_sub flushTrailArrs hft_sub flushTrailArrs_nodup hp hfp'.cfg
      (Rest := probeEmpFrame hp h ⋆ R) hm'_w
    have hmc : probeEmpFrame hp h = probeEmpFrame hp h' := by rfl
    rw [← hmc]; simpa only [sep_assoc] using hm1
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfp'.cfg
  have htmp : h'.tmp_len = h.tmp_len := by rw [hfp'.exact_eq]; rfl
  have hmc : h'.min_clr_len = h.min_clr_len := by rw [hfp'.exact_eq]; rfl
  have hel : h'.extend_len = h.extend_len := by rw [hfp'.exact_eq]; rfl
  have hdl : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hfp'.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfp'.cfg
  have hex : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfp'.cfg
  have hrd : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hfp'.cfg
  have hb' : ProbeHdrBounds h' :=
    { dense := hb_ps'.dense
      caps := ⟨hdl ▸ hb.caps.delayed_cap_lt, hsc ▸ hb.caps.scratch_cap_lt⟩
      tmp_len_le := htmp ▸ hmax ▸ hb.tmp_len_le
      min_clr_len_le := hmc ▸ hmax ▸ hb.min_clr_len_le
      extend_cap_lt := hex ▸ hb.extend_cap_lt
      red_cap_lt := hrd ▸ hb.red_cap_lt
      extend_len_le := hel ▸ hex ▸ hb.extend_len_le }
  refine hQ r h' ext' vs'' m' hm6' hfp'.cfg hb' (arrLensOk_merge_sub hfp'.cfg hl_ft' hl)
    hfl_le hr (fun h20 => (hr20 h20).1) (fun hne => ?_) hfp'.probing hm_all
  have hcl0' : h'.cur_level = 0#64 := by
    rcases hr with rfl | rfl | rfl
    · exact (hr0 rfl).1
    · exact (hr1 rfl).1
    · exact absurd rfl hne
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr_vals (vs₁ := vs') (vs₂ := vs'')
      (mergeArrVals_mem (a := .values) (by decide))
      (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide))
      (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide))
      (mergeArrVals_mem (a := .watch_vec) (by decide))
      (mergeArrVals_mem (a := .arena) (by decide))
      (mergeArrVals_mem (a := .watch_stk) (by decide)) (hcr_ne20 hne)
  have hmk : vs''.mark = vs.mark := mergeArrVals_not_mem (a := .mark) (by decide)
  have hlm : vs''.lit_mark = vs.lit_mark := mergeArrVals_not_mem (a := .lit_mark) (by decide)
  have har : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have hwv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have hws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hll : vs''.last_learned = vs.last_learned :=
    mergeArrVals_not_mem (a := .last_learned) (by decide)
  have hgu : vs''.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
  exact ⟨F_cur,
    { witness := hw''
      watch_ok := fun hoom' => denseWatchLargeOk_congr (hwat'.2 hoom') rfl rfl rfl rfl har hwv hws
      cur_level_zero := hcl0'
      marks_clear := ⟨fun v hv => by rw [hmk]; exact hspW.marks_clear.1 v (hmax ▸ hv),
        fun l hl => by rw [hlm]; exact hspW.marks_clear.2 l (hmax ▸ hl)⟩
      arena_nodup := har ▸ hnd'
      last_learned := by
        rw [hfp'.arena_len, har, hll]
        exact arenaPermEq_pres_lastLearned hperm' hspW.last_learned
      dense_zero := hfp'.dense_mode.trans hspW.dense_zero
      swp_sched_len_le := by rw [hgu, hgu23, hmax]; exact hspW.swp_sched_len_le }⟩

private theorem resumeSparse_implies_with {Γ : Env}
    (hRes : Γ.Has "kissat_resume_sparse_nosort" resumeSparseNosortSpec) :
    Γ.Has "kissat_resume_sparse_nosort" (probeResumeSparseSpecWith probeEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hdn, hm, hQ⟩
  have ⟨F_cur, hdW⟩ := hdn
  have hcarve := probeMem_carve_sub resumeSparseArrs resumeSparseArrs_subset_probeArrs
    resumeSparseArrs_nodup hp h ext vs (probeEmpFrame hp h ⋆ R) m
    (by simpa only [sep_assoc] using hm)
  refine hRes (hp, ()) m Q X ⟨h, F0, ext, vs,
    ArrSet h (probeArrs.filter (· ∉ resumeSparseArrs)) vs ⋆ swpSchedRegion h ⋆
      probeEmpFrame hp h ⋆ R,
    hm6, hb.dense, hb.caps, arrLensOk_mono resumeSparseArrs_subset_probeArrs hl,
    ⟨F_cur, hdW.witness.toLevel0 hdW.cur_level_zero⟩,
    hdW.arena_nodup, hdW.last_learned, hdW.dense_nz,
    by simpa only [sep_assoc] using hcarve, ?_⟩
  intro r h' ext' vs' m' hm6' _ hfr' hd' hl' hw' hnd' hll' hdm0 hwat' hfl' hr h20
    hgu23 hm'
  let vs'' := mergeArrVals resumeSparseArrs vs' vs
  have hm_all : (ProbeMem hp h' ext' vs'' ⋆ probeEmpFrame hp h' ⋆ R) m' := by
    have hm1 := probeMem_merge_sub resumeSparseArrs resumeSparseArrs_subset_probeArrs
      resumeSparseArrs_nodup hp hfr'.cfg (Rest := probeEmpFrame hp h ⋆ R)
      (by simpa only [sep_assoc] using hm')
    rw [← probeEmpFrame_ok hp h h' hfr']; simpa only [sep_assoc] using hm1
  exact hQ r h' ext' vs'' m' hm6' hfr'.cfg (probeHdrBounds_of_denseFrame hfr' hd' hb)
    (arrLensOk_merge_sub hfr'.cfg hl' hl)
    (fun hne => probeSparseInv_of_resume hfr' hdn hw' (hwat' hne) hnd' hll' hdm0 hgu23)
    hfl' hr h20 hm_all

private theorem transRed_implies_with {Γ : Env}
    (hTr : Γ.Has "kissat_transitive_reduction" transitiveReductionSpec) :
    Γ.Has "kissat_transitive_reduction" (probeTransRedSpecWith probeEmpFrame) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  have ⟨F_cur, hspW⟩ := hsp
  have hcarve := probeMem_carve_sub transReductionArrs transReductionArrs_subset_probeArrs
    transReductionArrs_nodup hp h ext vs (probeEmpFrame hp h ⋆ R) m
    (by simpa only [sep_assoc] using hm)
  refine hTr (hp, tl, ()) m Q X ⟨h, F0, F_cur, ext, vs,
    ArrSet h (probeArrs.filter (· ∉ transReductionArrs)) vs ⋆ swpSchedRegion h ⋆
      probeEmpFrame hp h ⋆ R,
    hm6, hb.dense, hb.caps, arrLensOk_mono transReductionArrs_subset_probeArrs hl,
    hspW.witness, hspW.watch_ok, hspW.arena_nodup, hspW.dense_zero,
    by simpa only [sep_assoc] using hcarve, ?_⟩
  intro r h' ext' vs' m' hm6' _ hfr' hd' hl' hw' hwat' hperm hr h20 hgu23 hm'
  let vs'' := mergeArrVals transReductionArrs vs' vs
  have hm_all : (ProbeMem hp h' ext' vs'' ⋆ probeEmpFrame hp h' ⋆ R) m' := by
    have hm1 := probeMem_merge_sub transReductionArrs transReductionArrs_subset_probeArrs
      transReductionArrs_nodup hp hfr'.hdr.cfg (Rest := probeEmpFrame hp h ⋆ R)
      (by simpa only [sep_assoc] using hm')
    rw [← probeEmpFrame_ok hp h h' hfr'.hdr]; simpa only [sep_assoc] using hm1
  exact hQ r h' ext' vs'' m' hm6' hfr'.hdr.cfg
    (probeHdrBounds_of_denseFrame hfr'.hdr hd' hb)
    (arrLensOk_merge_sub hfr'.hdr.cfg hl' hl)
    (probeSparseInv_of_transReduction hfr' hsp hw' hwat' hperm hgu23)
    hfr'.fuel_le hfr'.probing hr h20 hm_all

private theorem mkProbeDeps {Γ : Env} (hDeps : Γ.Sat deps) (hOwn : Γ.Sat Spec.Probe.specs) :
    ProbeFramedDeps Γ probeEmpFrame :=
  have hTiers : Γ.Sat Spec.Tiers.specs := fun e he => hDeps e (by simp [deps, he])
  have hDense : Γ.Sat Spec.Dense.specs := fun e he => hDeps e (by simp [deps, he])
  have hPS : Γ.Sat Spec.PropSearch.specs := fun e he => hDeps e (by simp [deps, he])
  have hTrans : Γ.Sat Spec.Transitive.specs := fun e he => hDeps e (by simp [deps, he])
  have hF64 : Γ.Sat Spec.Float64.specs := fun e he => hDeps e (by simp [deps, he])
  have hLim : Γ.Sat Spec.Limits.specs := fun e he => hDeps e (by simp [deps, he])
  { probeDt := probeDt_implies_hPres <| hOwn.has
      (e := ⟨"kissat_probe_delta_ticks", [i64, .bool], [i64], probeDeltaTicksSpec, true⟩)
      (by simp [Spec.Probe.specs]) (by xfree)
  , delaying := delaying_implies_hPres (Spec.Tiers.has_kissat_delaying hTiers)
  , reduceDelay := reduceDelay_implies_hPres (Spec.Tiers.has_kissat_reduce_delay hTiers)
  , bumpDelay := bumpDelay_implies_hPres (Spec.Tiers.has_kissat_bump_delay hTiers)
  , extGet64 := extGet64_implies_hPres <| hLim.has
      (e := ⟨"kissat_ext_get64", [i64, i64], [i64], extGet64Spec, true⟩)
      (by simp [Spec.Limits.specs]) (by xfree)
  , getWm := getWm_implies_probeWm (Spec.Tiers.has_kissat_get_watermark hTiers)
  , setWm := setWm_implies_probeWm (Spec.Tiers.has_kissat_set_watermark hTiers)
  , flushTrail := flushTrail_implies_with (Spec.PropSearch.has_kissat_flush_trail hPS)
  , enterDense := enterDense_implies_call (Spec.Dense.has_kissat_enter_dense_mode hDense)
  , enterDenseCong := enterDenseCong_implies_call
      (Spec.Dense.has_kissat_enter_dense_mode_cong hDense)
  , enterDenseEx := enterDenseEx_implies_call
      (Spec.Dense.has_kissat_enter_dense_mode_extended hDense)
  , resumeSparse := resumeSparse_implies_with (Spec.Dense.has_kissat_resume_sparse_nosort hDense)
  , transRed := transRed_implies_with (Spec.Transitive.has_kissat_transitive_reduction hTrans)
  , nlogpown := Spec.Float64.has_kissat_nlogpown hF64
  , f64Mul := Spec.Float64.has_f64u_mul hF64
  , f64ToU64 := Spec.Float64.has_f64u_to_u64 hF64
  , scaleDeltaProbe := scaleDelta_implies_with <| hDeps.has
      (e := ⟨"kissat_scale_delta_probe", [i64, i64], [i64], scaleDeltaProbeSpec, true⟩)
      (by simp [deps, Spec.Limits.specs]) (by xfree)
  , classify := hDeps.has
      (e := ⟨"kissat_classify", [i64], [], classifySpecWith probeEmpFrame, true⟩)
      (by simp [deps]) (classifySpecWith_xfree probeEmpFrame)
  , congruence := hDeps.has
      (e := ⟨"kissat_congruence", [i64, i64], [i64],
        probeDenseCallSpec [i64] true probeEmpFrame, true⟩)
      (by simp [deps]) (probeDenseCallSpec_xfree [i64] true probeEmpFrame)
  , substitute := hDeps.has
      (e := ⟨"kissat_substitute", [i64], [i64], probeSparseM6CallSpec [] probeEmpFrame false, true⟩)
      (by simp [deps]) (probeSparseM6CallSpec_xfree [] probeEmpFrame false)
  , backbone := hDeps.has
      (e := ⟨"kissat_binary_clauses_backbone", [i64, i64], [i64],
        probeSparseM6CallSpec [i64] probeEmpFrame, true⟩)
      (by simp [deps]) (probeSparseM6CallSpec_xfree [i64] probeEmpFrame)
  , vivify := hDeps.has
      (e := ⟨"kissat_vivify", [i64], [i64], probeSparseM6CallSpec [] probeEmpFrame, true⟩)
      (by simp [deps]) (probeSparseM6CallSpec_xfree [] probeEmpFrame)
  , sweep := hDeps.has
      (e := ⟨"kissat_sweep", [i64, i64, i64], [i64],
        probeDenseCallSpec [i64, i64] true probeEmpFrame, true⟩)
      (by simp [deps]) (probeDenseCallSpec_xfree [i64, i64] true probeEmpFrame)
  , factor := hDeps.has
      (e := ⟨"kissat_factor", [i64, i64], [i64],
        probeDenseCallSpec [i64] false probeEmpFrame, true⟩)
      (by simp [deps]) (probeDenseCallSpec_xfree [i64] false probeEmpFrame) }

public theorem cert : SegCert deps Src.Probe.fns Spec.Probe.specs := by
  intro Γ hDeps hOwn
  have pdeps := mkProbeDeps hDeps hOwn
  have hTiers : Γ.Sat Spec.Tiers.specs := fun e he => hDeps e (by simp [deps, he])
  simp only [Src.Probe.fns, Spec.Probe.specs]
  refine ⟨?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_probe_delta_ticks_wp Γ (Spec.Tiers.has_kissat_get_watermark hTiers)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_probe_wp Γ pdeps⟩

end LeanQbe.T.Examples.Kissat.Proofs.Probe
