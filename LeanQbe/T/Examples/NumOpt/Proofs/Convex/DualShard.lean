/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Dot4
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
# `NumOpt.Proofs.Convex.DualShard`: Closed `ModuleOk` for `bwenDualShardMod` (`<= std3`)

Assembles all `44` C0 function WP proofs (`18` `iv64.h` + `26` `bwen_dual_shard.h`) into the
closed module soundness theorem
`bwenDualShardModule_ok : ModuleOk bwenDualShardEnv bwenDualShardMod`
with `0` `sorry`, `0` `maxHeartbeats` overrides, and `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard

open LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Dot4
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

/-- Segment certificate for all `26` functions of `bwen_dual_shard.h`. -/
public theorem dualShardCert : SegCert iv64Specs dualShardFns dualShardSpecs := by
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
  has_spec hDot4 : "iv_dot4_and_norm_f64", ivDot4AndNormF64Spec from hSat in dualShardSpecs
  has_spec hSz : "bwen_ds_prob_bytes_size", bwenProbBytesSizeSpec from hSat in dualShardSpecs
  has_spec hParse : "bwen_ds_parse_prob_bytes", bwenParseProbBytesSpec from hSat in dualShardSpecs
  has_spec hValMeta : "bwen_ds_validate_meta", bwenDsValidateMetaSpec from hSat in dualShardSpecs
  has_spec hValCol : "bwen_ds_validate_col_meta", bwenDsValidateColMetaSpec
    from hSat in dualShardSpecs
  has_spec hCoordReg : "bwen_ds_coord_reg_hi", bwenDsCoordRegHiSpec from hSat in dualShardSpecs
  has_spec hSetup : "bwen_ds_setup_dual_ctx", bwenDsSetupDualCtxSpec from hSat in dualShardSpecs
  has_spec hDualFit : "bwen_ds_dual_fit_lo", bwenDsDualFitLoSpec from hSat in dualShardSpecs
  has_spec hEncCol : "bwen_ds_enclose_col", bwenDsEncloseColSpec from hSat in dualShardSpecs
  has_spec hEncCache : "bwen_ds_enclose_cache", bwenDsEncloseCacheSpec from hSat in dualShardSpecs
  has_spec hHalf : "bwen_ds_half_conj_hi", bwenHalfConjHiSpec from hSat in dualShardSpecs
  has_spec hCoordConj : "bwen_ds_coord_conj_hi", bwenDsCoordConjHiSpec from hSat in dualShardSpecs
  has_spec hPure : "bwen_ds_group_is_pure", bwenDsGroupIsPureSpec from hSat in dualShardSpecs
  has_spec hScrCoord : "bwen_ds_screen_coord_bwen", bwenDsScreenCoordBwenSpec
    from hSat in dualShardSpecs
  has_spec hColFin : "bwen_ds_bwen_col_finish", bwenDsBwenColFinishSpec from hSat in dualShardSpecs
  has_spec hBwenSlice : "bwen_ds_bwen_slice_eval", bwenDsBwenSliceEvalSpec
    from hSat in dualShardSpecs
  has_spec hElitist : "bwen_ds_elitist_group_eval", bwenDsElitistGroupEvalSpec
    from hSat in dualShardSpecs
  has_spec hSglPure : "bwen_ds_sgl_pure_eval", bwenDsSglPureEvalSpec from hSat in dualShardSpecs
  has_spec hSglGen : "bwen_ds_sgl_gen_eval", bwenDsSglGenEvalSpec from hSat in dualShardSpecs
  has_spec hGrpEval : "bwen_ds_group_eval", bwenDsGroupEvalSpec from hSat in dualShardSpecs
  has_spec hPrimalFit : "bwen_ds_primal_fit_hi", bwenDsPrimalFitHiSpec from hSat in dualShardSpecs
  has_spec hScrCached : "bwen_ds_screen_cached", bwenDsScreenCachedSpec from hSat in dualShardSpecs
  has_spec hFinalize : "bwen_ds_finalize_gap", bwenDsFinalizeGapSpec from hSat in dualShardSpecs
  exact
    ⟨SpecEntry.Impl.of (iv_dot4_and_norm_f64_wp Γ),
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
     SpecEntry.Impl.of (bwen_dual_shard_check_single_bytes_wp Γ hAddHi hSubLo hParse hValMeta hSetup
       hBwenSlice hGrpEval hDualFit hPrimalFit hFinalize hScrCached),
     trivial⟩

/-- Complete `44`-function `TableImpl` for `Src.DualShard.bwenDualShardMod`. -/
public theorem bwenDualShardTableImpl (Γ : Env) (hSat : Γ.Sat bwenDualShardSpecs) :
    TableImpl Γ bwenDualShardMod.fns bwenDualShardSpecs := by
  have h1 := iv64Cert Γ (Env.Sat.nil Γ) hSat.left
  have h2 := dualShardCert Γ hSat.left hSat.right
  rw [bwenDualShardFns_eq]
  exact TableImpl.append_sigs h1 iv64Specs_sigs h2

/-- Closed module soundness for `bwenDualShardMod` (`44` functions, `<= std3`, `0` sorry). -/
public theorem bwenDualShardModule_ok : ModuleOk bwenDualShardEnv bwenDualShardMod :=
  ModuleOk.ofCanonicalTrie bwenDualShardMod_checkAcyclicTrie bwenDualShardMod_allWf
    bwenDualShardSpecs_names bwenDualShardTableImpl

#assert_std3 bwenDualShardTableImpl
#assert_std3 bwenDualShardModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard
