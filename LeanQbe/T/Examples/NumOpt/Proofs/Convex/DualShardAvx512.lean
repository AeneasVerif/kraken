/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShardAvx512.Specs
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShardAvx512.Dot4V8
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.MetaAndScalar
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.ConjAndScreen
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.ScreenCached
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SliceAndElitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.ElitistGroup
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SglPure
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SglGenAndGroup
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.PrimalFit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.EntryWorkerReduce
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.EntryReduce
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.EntrySingle
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.Convex.DualShardAvx512`: Closed `ModuleOk` for `bwenDualShardAvx512Mod` (`<= std3`)

Assembles all `48` C0 function WP proofs (`18` `iv64.h` + `iv_dot4_and_norm_f64_v8` + `iv_dot4`
wrapper + `25` shared `bwen_ds_*` / `bwen_dual_shard_*` fns reused by definitional equality from
`Proofs.Convex.DualShard` + `3` `bwen_dual_shard_v8_*` entrypoints) into the closed module soundness
theorem `bwenDualShardAvx512Module_ok : ModuleOk bwenDualShardAvx512Env bwenDualShardAvx512Mod`
with `0` `sorry`, `0` `maxHeartbeats` overrides, and `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShardAvx512

open LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Src.DualShardAvx512
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.MetaAndScalar
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ConjAndScreen
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ScreenCached
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SliceAndElitist
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ElitistGroup
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglPure
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglGenAndGroup
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.PrimalFit
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryWorkerReduce
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryReduce
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntrySingle
open LeanQbe.T.Examples.NumOpt.Proofs.DualShardAvx512.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShardAvx512.Dot4V8

/-- Segment certificate for all `30` functions of `bwen_dual_shard_avx512.h`. -/
public theorem dualShardAvx512Cert :
    SegCert iv64Specs dualShardAvx512Fns dualShardAvx512Specs := by
  intro Γ hIv hSat
  has_spec hAddLo : "f64_add_lo", f64AddLoSpec from hIv in iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in iv64Specs
  has_spec hSubHi : "f64_sub_hi", f64SubHiSpec from hIv in iv64Specs
  has_spec hMulLo : "f64_mul_lo", f64MulLoSpec from hIv in iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hIv in iv64Specs
  has_spec hDivLo : "f64_div_lo", f64DivLoSpec from hIv in iv64Specs
  has_spec hDivHi : "f64_div_hi", f64DivHiSpec from hIv in iv64Specs
  has_spec hNextDn : "f64_next_dn", f64NextDnSpec from hIv in iv64Specs
  has_spec hSqrtHi : "f64_sqrt_hi", f64SqrtHiSpec from hIv in iv64Specs
  has_spec hDot : "iv_dot_f64", ivDotF64Spec from hIv in iv64Specs
  has_spec hNorm : "iv_norm2_sq_f64", ivNorm2SqF64Spec from hIv in iv64Specs
  has_spec hDotNorm : "iv_dot_and_norm_f64", ivDotAndNormF64Spec from hIv in iv64Specs
  has_spec hDot4V8 : "iv_dot4_and_norm_f64_v8", ivDot4AndNormF64Spec
    from hSat in dualShardAvx512Specs
  have hMid : Γ.Sat dualShardSpecs := by
    change Γ.Sat (([_] ++ dualShardSpecs) ++ _) at hSat
    exact hSat.left.right
  has_spec hDot4 : "iv_dot4_and_norm_f64", ivDot4AndNormF64Spec from hMid in dualShardSpecs
  has_spec hSz : "bwen_ds_prob_bytes_size", bwenProbBytesSizeSpec from hMid in dualShardSpecs
  has_spec hParse : "bwen_ds_parse_prob_bytes", bwenParseProbBytesSpec from hMid in dualShardSpecs
  has_spec hValMeta : "bwen_ds_validate_meta", bwenDsValidateMetaSpec from hMid in dualShardSpecs
  has_spec hValCol : "bwen_ds_validate_col_meta", bwenDsValidateColMetaSpec
    from hMid in dualShardSpecs
  has_spec hCoordReg : "bwen_ds_coord_reg_hi", bwenDsCoordRegHiSpec from hMid in dualShardSpecs
  has_spec hSetup : "bwen_ds_setup_dual_ctx", bwenDsSetupDualCtxSpec from hMid in dualShardSpecs
  has_spec hDualFit : "bwen_ds_dual_fit_lo", bwenDsDualFitLoSpec from hMid in dualShardSpecs
  has_spec hEncCol : "bwen_ds_enclose_col", bwenDsEncloseColSpec from hMid in dualShardSpecs
  has_spec hEncCache : "bwen_ds_enclose_cache", bwenDsEncloseCacheSpec from hMid in dualShardSpecs
  has_spec hHalf : "bwen_ds_half_conj_hi", bwenHalfConjHiSpec from hMid in dualShardSpecs
  has_spec hCoordConj : "bwen_ds_coord_conj_hi", bwenDsCoordConjHiSpec from hMid in dualShardSpecs
  has_spec hPure : "bwen_ds_group_is_pure", bwenDsGroupIsPureSpec from hMid in dualShardSpecs
  has_spec hScrCoord : "bwen_ds_screen_coord_bwen", bwenDsScreenCoordBwenSpec
    from hMid in dualShardSpecs
  has_spec hColFin : "bwen_ds_bwen_col_finish", bwenDsBwenColFinishSpec from hMid in dualShardSpecs
  has_spec hBwenSlice : "bwen_ds_bwen_slice_eval", bwenDsBwenSliceEvalSpec
    from hMid in dualShardSpecs
  has_spec hElitist : "bwen_ds_elitist_group_eval", bwenDsElitistGroupEvalSpec
    from hMid in dualShardSpecs
  has_spec hSglPure : "bwen_ds_sgl_pure_eval", bwenDsSglPureEvalSpec from hMid in dualShardSpecs
  has_spec hSglGen : "bwen_ds_sgl_gen_eval", bwenDsSglGenEvalSpec from hMid in dualShardSpecs
  has_spec hGrpEval : "bwen_ds_group_eval", bwenDsGroupEvalSpec from hMid in dualShardSpecs
  has_spec hPrimalFit : "bwen_ds_primal_fit_hi", bwenDsPrimalFitHiSpec from hMid in dualShardSpecs
  has_spec hScrCached : "bwen_ds_screen_cached", bwenDsScreenCachedSpec from hMid in dualShardSpecs
  has_spec hFinalize : "bwen_ds_finalize_gap", bwenDsFinalizeGapSpec from hMid in dualShardSpecs
  has_spec hWorker : "bwen_dual_shard_worker_bytes", bwenDualShardWorkerBytesSpec
    from hMid in dualShardSpecs
  has_spec hReduce : "bwen_dual_shard_reduce_bytes", bwenDualShardReduceBytesSpec
    from hMid in dualShardSpecs
  has_spec hSingle : "bwen_dual_shard_check_single_bytes", bwenDualShardCheckSingleBytesSpec
    from hMid in dualShardSpecs
  exact
    ⟨SpecEntry.Impl.of (iv_dot4_and_norm_f64_v8_wp Γ),
     SpecEntry.Impl.of (iv_dot4_and_norm_f64_wrap_wp Γ hDot4V8),
     SpecEntry.Impl.of (bwen_ds_prob_bytes_size_wp Γ),
     SpecEntry.Impl.of (bwen_ds_parse_prob_bytes_wp Γ hSz),
     SpecEntry.Impl.of (bwen_ds_validate_meta_wp Γ),
     SpecEntry.Impl.of (bwen_ds_validate_col_meta_wp Γ),
     SpecEntry.Impl.of (bwen_ds_coord_reg_hi_wp Γ hAddHi hMulHi),
     SpecEntry.Impl.of (bwen_ds_setup_dual_ctx_wp Γ hSubLo hMulHi hDivHi hSqrtHi hNorm),
     SpecEntry.Impl.of (bwen_ds_dual_fit_lo_wp Γ hSubLo hMulHi hDot hNorm),
     SpecEntry.Impl.of (bwen_ds_enclose_col_wp Γ hAddHi hSubLo hMulHi hSqrtHi),
     SpecEntry.Impl.of (bwen_ds_enclose_cache_wp Γ hEncCol),
     SpecEntry.Impl.of (bwen_ds_half_conj_hi_wp Γ hSubHi hMulLo hMulHi hDivHi),
     SpecEntry.Impl.of (bwen_ds_coord_conj_hi_wp Γ hSubHi hHalf),
     SpecEntry.Impl.of (bwen_ds_group_is_pure_wp Γ),
     SpecEntry.Impl.of (bwen_ds_screen_coord_bwen_wp Γ hAddLo hAddHi hSubLo hMulLo hMulHi),
     SpecEntry.Impl.of (bwen_ds_bwen_col_finish_wp Γ hDot hEncCol hCoordConj hScrCoord),
     SpecEntry.Impl.of (bwen_ds_bwen_slice_eval_wp Γ hAddHi hDotNorm hDot4
       hValCol hCoordReg hColFin),
     SpecEntry.Impl.of (bwen_ds_elitist_group_eval_wp Γ hAddHi hSubLo hSubHi hMulLo hMulHi hDivHi
       hDotNorm hDot4 hValCol hCoordReg hEncCache hCoordConj hPure),
     SpecEntry.Impl.of (bwen_ds_sgl_pure_eval_wp Γ hAddHi hSubHi hMulHi hSqrtHi
       hDot hDotNorm hDot4 hEncCache),
     SpecEntry.Impl.of (bwen_ds_sgl_gen_eval_wp Γ hAddHi hSubLo hSubHi hMulLo hMulHi
       hDivLo hNextDn hSqrtHi hDotNorm hDot4 hEncCache hCoordConj),
     SpecEntry.Impl.of (bwen_ds_group_eval_wp Γ hAddHi hMulHi hSqrtHi hValCol hCoordReg hPure
       hBwenSlice hElitist hSglPure hSglGen),
     SpecEntry.Impl.of (bwen_ds_primal_fit_hi_wp Γ hAddHi hSubLo hMulHi hDivHi
       hSqrtHi hDotNorm hValCol),
     SpecEntry.Impl.of (bwen_ds_screen_cached_wp Γ hAddHi hSubLo hSubHi hMulHi
       hSqrtHi hPure hScrCoord),
     SpecEntry.Impl.of (bwen_ds_finalize_gap_wp Γ hSubHi hMulHi hSqrtHi),
     SpecEntry.Impl.of (bwen_dual_shard_worker_bytes_wp Γ hAddHi hParse hValMeta
       hSetup hBwenSlice hGrpEval),
     SpecEntry.Impl.of (bwen_dual_shard_reduce_bytes_wp Γ hAddHi hSubLo hParse hValMeta
       hDualFit hPrimalFit hFinalize),
     SpecEntry.Impl.of (bwen_dual_shard_check_single_bytes_wp Γ hAddHi hSubLo hParse hValMeta
       hSetup hBwenSlice hGrpEval hDualFit hPrimalFit hFinalize hScrCached),
     SpecEntry.Impl.of (bwen_dual_shard_v8_worker_bytes_wp Γ hWorker),
     SpecEntry.Impl.of (bwen_dual_shard_v8_reduce_bytes_wp Γ hReduce),
     SpecEntry.Impl.of (bwen_dual_shard_v8_check_single_bytes_wp Γ hSingle),
     trivial⟩

/-- Complete `48`-function `TableImpl` for `Src.DualShardAvx512.bwenDualShardAvx512Mod`. -/
public theorem bwenDualShardAvx512TableImpl (Γ : Env) (hSat : Γ.Sat bwenDualShardAvx512Specs) :
    TableImpl Γ bwenDualShardAvx512Mod.fns bwenDualShardAvx512Specs := by
  have h1 := iv64Cert Γ (Env.Sat.nil Γ) hSat.left
  have h2 := dualShardAvx512Cert Γ hSat.left hSat.right
  rw [bwenDualShardAvx512Fns_eq]
  exact TableImpl.append_sigs h1 iv64Specs_sigs h2

/-- Closed module soundness for `bwenDualShardAvx512Mod` (`48` fns, `<= std3`, `0` sorry). -/
public theorem bwenDualShardAvx512Module_ok :
    ModuleOk bwenDualShardAvx512Env bwenDualShardAvx512Mod :=
  ModuleOk.ofCanonicalTrie bwenDualShardAvx512Mod_checkAcyclicTrie bwenDualShardAvx512Mod_allWf
    bwenDualShardAvx512Specs_names bwenDualShardAvx512TableImpl

#assert_std3 bwenDualShardAvx512TableImpl
#assert_std3 bwenDualShardAvx512Module_ok

end LeanQbe.T.Examples.NumOpt.Proofs.DualShardAvx512
