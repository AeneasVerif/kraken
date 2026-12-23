/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndFin3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndLast2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Ctors
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Lctx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvMut
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvClean
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgNameBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgName
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgExpr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — `85 / 86` (`98.8%`) `SimpleInductV2` Extern Discharge & Refutation Audit
(`SingleFile/UnivV2CapstoneWireInd2`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`85 / 86` (`98.8%`) `v2SimpleIndL12ExternsOk` Discharge (`v2SimpleIndL12ExternsOk_wired85` &
   `lk_sf_v2_ad_add_inductive_wired85_total_safe`, plus `83 / 86` `wired83`):**
   composes MR 178's `v2SimpleIndL12ExternsOk_wired_fin3` (`60 / 86`, including the `3` fixed
   in-place finishers `lk_induct_val_finish`, `lk_ctor_val_set_unsafe`, `lk_rec_val_finish`),
   ALL `23` MR 177 zero-overlap obligations, AND MR 182's `2` fixed & compiled discharges
   (`v2_lctxMkCdeclFresh_of_compiled` & `v2_envAddConst_of_compiled`) directly from compiled C0
   WPs in `sfCanonΓL1 lkSfRtLiveMod ro` and `sfMpzBoundLeCompiledEnv Ψ`:
   - `4` exact-RC upgrades of legacy `LkBaseWorld` helpers:
     `lk_name_append_after`, `lk_name_append_index_after`, `lk_name_replace_prefix`,
     `lk_expr_infer_implicit`;
   - `13` `v2HeapInv` builder/ctor discharges (with MR 178 unique `rc = 1#32` on
     `lk_{induct,ctor,rec}_val_mk`):
     `lk_mk_rec_name`, `lk_level_mk_param`, `lk_level_lparams_to_levels`, `lk_cval_mk`,
     `lk_ax_val_mk`, `lk_induct_val_mk`, `lk_ctor_val_mk`, `lk_rec_rule_mk`, `lk_rec_val_mk`,
     `lk_cinfo_mk_{ax,induct,ctor,rec}`;
   - `5` `v2HeapInv` expr/lctx/ngen discharges:
     `lk_expr_check_structural`, `lk_lctx_mk_cdecl_fresh` (MR 182 fixed `ngIdx < 0xFFFFFFFF`),
     `lk_lctx_mk_pi`, `lk_lctx_mk_lambda`, `lk_ngen_init_kernel_fresh`;
   - `3` `v2HeapInv` env mutators:
     `lk_env_add_const` (MR 182 fixed `v2EnvExtSplit`), `lk_env_erase`,
     `lk_env_update_clean_induct_block`.
   Leaves ONLY the single `1` `P4-CacheWf` parameter (`lk_tc_state_clear_caches`, `0` refutable
   specs remaining across all `86 / 86` obligations, `0` cache-exit bridge hypotheses!).
   Historical inline-term refutations (`v2LctxMkCdeclFreshSpec_max_idx_false` and
   `v2EnvAddConstSpec_rehash_extFramed_false`) remain preserved proving why MR 159's unfixed
   specs required MR 182's tightening.
2. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`) Witness
   (`lk_sf_v2_capstone_wire_ind2_zero_hyp`):**
   certifies all `28` newly wired obligations on top of MR 164's `57 / 86` (`23` IndWire25 + `3`
   MR 178 finishers + `2` MR 182 compiled discharges = `85 / 86`!) AND both (`2`) historical
   inline-term refutations with `0` hypotheses!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Level Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv
open Kernel Wp FullWpCanon FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLeExtraSpecs sfMpzBoundLe_lift_extra)
open UnivV2DriverWpWitness (v2WitRo)
open UnivLeafUpdQuotSafeUpdWitness (wit_lkSfRtLiveMod_nodup)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeAddIndBase
open UnivV2SimpleIndSafeTop
open UnivV2CapstoneWireIndBase UnivV2CapstoneWireInd UnivV2CapstoneWireIndFin3
open UnivV2CapstoneWireIndLast2Lctx UnivV2CapstoneWireIndLast2
open UnivV2CapstoneWireInd2Ctors UnivV2CapstoneWireInd2Builders UnivV2CapstoneWireInd2Lctx
open UnivV2CapstoneWireInd2EnvMut UnivV2CapstoneWireInd2EnvClean
open UnivV2CapstoneWireInd2AlgNameBase UnivV2CapstoneWireInd2AlgName UnivV2CapstoneWireInd2AlgExpr
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireInd2 leaked arch imports: {arch.toList}"

public section

/-! ## 1. `83 / 86` (`96.5%`) `v2SimpleIndL12ExternsOk` Discharge & Wired Total Safety -/

/-- **Unified `83 / 86` (`96.5%`) Discharge of `v2SimpleIndL12ExternsOk`:**
composes MR 178's `v2SimpleIndL12ExternsOk_wired_fin3` (`60 / 86`) with all `23` additional
zero-overlap obligations discharged directly from compiled C0 WPs in `sfCanonΓL1 lkSfRtLiveMod ro`
and `sfMpzBoundLeCompiledEnv Ψ`, leaving ONLY the `1` `P4-CacheWf` obligation (`hTcClrC`) and the
`2` provably refutable MR 159 specs (`hMkCd`, `hEnvAdd`) as explicit plain theorem parameters! -/
theorem v2SimpleIndL12ExternsOk_wired83
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hMkCd : Γ₀.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hEnvAdd : Γ₀.Has "lk_env_add_const" v2EnvAddConstSpec)
    (hTcClrC : (semL2 Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) :
    v2SimpleIndL12ExternsOk (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀) := by
  have lift0 : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfMpzBoundLeCompiledEnv Ψ).Has nm S → Γ₀.Has nm S :=
    fun h xs m Q X hs => hΓ₀ _ _ _ xs m Q X (h xs m Q X hs)
  have liftL1 : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S → Γ₀.Has nm S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  have hMkPi0 : Γ₀.Has "lk_lctx_mk_pi" UnivMpzBoundLeAbstract.sfMsMkPiLeSpec :=
    lift0 (sfMpzBoundLe_lift_extra (by simp [sfMpzBoundLeExtraSpecs]))
  have hMkLam0 : Γ₀.Has "lk_lctx_mk_lambda" UnivMpzBoundLeAbstract.sfMsMkLambdaLeSpec :=
    lift0 (sfMpzBoundLe_lift_extra (by simp [sfMpzBoundLeExtraSpecs]))
  exact v2SimpleIndL12ExternsOk_wired_fin3 api ro Ψ hΓ₀ hL1 hnd hB
    (liftL1 (sfCanonΓL1_has_v2_name_append_after ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_name_append_index_after ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_name_replace_prefix ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_mk_rec_name ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_level_mk_param ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_lparams_to_levels ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_expr_check_structural ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_expr_infer_implicit ro hnd))
    hMkCd
    (fun xs m Q X hs => hMkPi0 xs m Q X (v2_lctxMkPi_of_le hs))
    (fun xs m Q X hs => hMkLam0 xs m Q X (v2_lctxMkLambda_of_le hs))
    (liftL1 (sfCanonΓL1_has_v2_ngen_init ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_cval_mk ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_ax_val_mk ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_induct_val_mk ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_ctor_val_mk ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_rec_rule_mk ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_rec_val_mk ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_cinfo_mk_ax ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_cinfo_mk_induct ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_cinfo_mk_ctor ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_cinfo_mk_rec ro hnd))
    hEnvAdd
    (liftL1 (sfCanonΓL1_has_v2_env_erase ro hnd))
    (liftL1 (sfCanonΓL1_has_v2_env_clean_induct_block ro hnd))
    hTcClrC

/-- **Wired `83 / 86` `SimpleInductV2` Total Memory Safety
(`lk_sf_v2_ad_add_inductive_wired83_total_safe`):**
composes `v2SimpleIndL12ExternsOk_wired83` (`83 / 86` = `96.5%` discharged from real compiled
L1/L2 C0 WPs!) straight into MR 159's `lk_sf_v2_ad_add_inductive_total_safe` over
`sfV2SimpleIndEnv` (`M = 0`, `fuel = 128`, `XPost := False`, `0` leaks, `0` new open structures!).
-/
theorem lk_sf_v2_ad_add_inductive_wired83_total_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env} (rt pool : BitVec 64)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hMkCd : Γ₀.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hEnvAdd : Γ₀.Has "lk_env_add_const" v2EnvAddConstSpec)
    (hTcClrC : (semL2 Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) :
    (sfV2SimpleIndEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)).Has
      "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool) :=
  lk_sf_v2_ad_add_inductive_total_safe api ro Ψ rt pool hΓ₀ hB
    (v2SimpleIndL12ExternsOk_wired83 api ro Ψ hΓ₀ hL1 hnd hB hMkCd hEnvAdd hTcClrC)

/-- **Unified `85 / 86` (`98.8%`) Discharge of `v2SimpleIndL12ExternsOk`:**
composes `v2SimpleIndL12ExternsOk_wired83` (`83 / 86`) with MR 182's compiled C0 discharges for
both fixed specs (`v2_lctxMkCdeclFresh_of_compiled` & `v2_envAddConst_of_compiled`), leaving ONLY
the single `P4-CacheWf` obligation (`hTcClrC`) and ZERO refutable specs across all `86 / 86`! -/
theorem v2SimpleIndL12ExternsOk_wired85
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hTcClrC : (semL2 Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) :
    v2SimpleIndL12ExternsOk (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀) :=
  v2SimpleIndL12ExternsOk_wired83 api ro Ψ hΓ₀ hL1 hnd hB
    (fun xs m Q X hs => hL1 _ _ _ xs m Q X (v2_lctxMkCdeclFresh_of_compiled ro hnd xs m Q X hs))
    (fun xs m Q X hs => hL1 _ _ _ xs m Q X (v2_envAddConst_of_compiled ro hnd xs m Q X hs))
    hTcClrC

/-- **Wired `85 / 86` (`98.8%`) `SimpleInductV2` Total Memory Safety
(`lk_sf_v2_ad_add_inductive_wired85_total_safe`):**
composes `v2SimpleIndL12ExternsOk_wired85` (`85 / 86` discharged from real compiled L1/L2 C0 WPs,
`0` refutable specs, `0` cache-exit bridge hypotheses!) directly into
`lk_sf_v2_ad_add_inductive_total_safe` over `sfV2SimpleIndEnv` (`M = 0`, `fuel = 128`,
`XPost := False`, `0` leaks!). -/
theorem lk_sf_v2_ad_add_inductive_wired85_total_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env} (rt pool : BitVec 64)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hTcClrC : (semL2 Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) :
    (sfV2SimpleIndEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)).Has
      "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool) :=
  lk_sf_v2_ad_add_inductive_total_safe api ro Ψ rt pool hΓ₀ hB
    (v2SimpleIndL12ExternsOk_wired85 api ro Ψ hΓ₀ hL1 hnd hB hTcClrC)

/-! ## 2. Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) Master Witness -/

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`)
`IndWire25 + Fin3 + Last2` Witness (`0` ISA imports, `<= std3`, `0` new open structures):**
jointly certifies ALL `28` wired obligations on top of MR 164's `57 / 86` (`21` IndWire25 + `3`
MR 178 finishers + `2` MR 182 compiled discharges `lk_lctx_mk_cdecl_fresh` & `lk_env_add_const`
directly inside `sfCanonΓL1 lkSfRtLiveMod v2WitRo`, plus `2` `sfMpzBoundLeCompiledEnv` adapters
`lk_lctx_mk_pi` / `lk_lctx_mk_lambda` = `85 / 86`!) AND both (`2`) historical inline-term
refutations (`v2LctxMkCdeclFreshSpec_max_idx_false` + `v2EnvAddConstSpec_rehash_extFramed_false`)
with `0` hypotheses! -/
theorem lk_sf_v2_capstone_wire_ind2_zero_hyp :
    ((sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_name_append_after" v2NameAppendAfterSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_name_replace_prefix" v2NameReplacePfxSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec) ∧
    ((sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_mk_rec_name" v2MkRecNameSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_level_mk_param" v2LevelMkParamSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_cval_mk" v2CvalMkSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_ax_val_mk" v2AxValMkSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_induct_val_mk" v2InductValMkSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_induct_val_finish" v2InductValFinishSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_ctor_val_mk" v2CtorValMkSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_ctor_val_set_unsafe" v2CtorValSetUnsafeSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_rec_rule_mk" v2RecRuleMkSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_rec_val_mk" v2RecValMkSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_rec_val_finish" v2RecValFinishSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_cinfo_mk_ax"
       (v2CinfoMkSpec (fun H v p => LkAxiomVal.Realizes H LkPersistMap.empty v p)
         LkConstInfo.axInfo) ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_cinfo_mk_induct"
       (v2CinfoMkSpec (fun H iv p => LkInductiveVal.Realizes H LkPersistMap.empty iv p)
         LkConstInfo.inductInfo) ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_cinfo_mk_ctor"
       (v2CinfoMkSpec (fun H cv p => LkConstructorVal.Realizes H LkPersistMap.empty cv p)
         LkConstInfo.ctorInfo) ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_cinfo_mk_rec"
       (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
         LkConstInfo.recInfo)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_expr_check_structural" v2ExprCheckStructSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec ∧
     (∀ {xs m Q X}, v2LctxMkBindSpec xs m Q X →
       UnivMpzBoundLeAbstract.sfMsMkPiLeSpec xs m Q X) ∧
     (∀ {xs m Q X}, v2LctxMkBindSpec xs m Q X →
       UnivMpzBoundLeAbstract.sfMsMkLambdaLeSpec xs m Q X)) ∧
    ((sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_env_add_const" v2EnvAddConstSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_env_erase" v2EnvEraseSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod v2WitRo).Has "lk_env_update_clean_induct_block"
       v2EnvCleanInductBlkSpec) ∧
    (∀ {ng ngPfx np ngIdx' : BitVec 64} {R1 R2 : Mem 64 → Prop} {m' : Mem 64},
      (ngIdx' = 0xFFFFFFFF#64 ∨ ngIdx' = 0xFFFFFFFF#64 + 1#64) →
      (FullWpL1Env2.sfNameGenMem ng np 1#64 ⋆ R1) m' →
      (FullWpL1Env2.sfNameGenMem ng ngPfx ngIdx' ⋆ R2) m' → False) ∧
    (∀ {H : LkHeapMap} {ext' : AllocMap} {envRaw esOld q : BitVec 64} {c : Nat}
      {d' : LkDecodeEnvData} {mE' : Mem 64},
      ext' q = some c → q ≠ esOld → q ∉ mE' → esOld ∉ mE' →
      d'.mem (H, ext') envRaw mE' →
      LkExtFramed ext' (d'.mem (H, ext') envRaw ⋆ fun mF => esOld ∈ mF ∨ q ∈ mF) → False) := by
  have hnd := wit_lkSfRtLiveMod_nodup
  exact ⟨⟨sfCanonΓL1_has_v2_name_append_after v2WitRo hnd,
          sfCanonΓL1_has_v2_name_append_index_after v2WitRo hnd,
          sfCanonΓL1_has_v2_name_replace_prefix v2WitRo hnd,
          sfCanonΓL1_has_v2_expr_infer_implicit v2WitRo hnd⟩,
         ⟨sfCanonΓL1_has_v2_mk_rec_name v2WitRo hnd,
          sfCanonΓL1_has_v2_level_mk_param v2WitRo hnd,
          sfCanonΓL1_has_v2_lparams_to_levels v2WitRo hnd,
          sfCanonΓL1_has_v2_cval_mk v2WitRo hnd,
          sfCanonΓL1_has_v2_ax_val_mk v2WitRo hnd,
          sfCanonΓL1_has_v2_induct_val_mk v2WitRo hnd,
          v2_inductValFinish_of_compiled v2WitRo hnd,
          sfCanonΓL1_has_v2_ctor_val_mk v2WitRo hnd,
          v2_ctorValSetUnsafe_of_compiled v2WitRo hnd,
          sfCanonΓL1_has_v2_rec_rule_mk v2WitRo hnd,
          sfCanonΓL1_has_v2_rec_val_mk v2WitRo hnd,
          v2_recValFinish_of_compiled v2WitRo hnd,
          sfCanonΓL1_has_v2_cinfo_mk_ax v2WitRo hnd,
          sfCanonΓL1_has_v2_cinfo_mk_induct v2WitRo hnd,
          sfCanonΓL1_has_v2_cinfo_mk_ctor v2WitRo hnd,
          sfCanonΓL1_has_v2_cinfo_mk_rec v2WitRo hnd⟩,
         ⟨sfCanonΓL1_has_v2_expr_check_structural v2WitRo hnd,
          v2_lctxMkCdeclFresh_of_compiled v2WitRo hnd,
          sfCanonΓL1_has_v2_ngen_init v2WitRo hnd,
          fun h => v2_lctxMkPi_of_le h,
          fun h => v2_lctxMkLambda_of_le h⟩,
         ⟨v2_envAddConst_of_compiled v2WitRo hnd,
          sfCanonΓL1_has_v2_env_erase v2WitRo hnd,
          sfCanonΓL1_has_v2_env_clean_induct_block v2WitRo hnd⟩,
         fun h1 h2 h3 => v2LctxMkCdeclFreshSpec_max_idx_false h1 h2 h3,
         fun h1 h2 h3 h4 h5 h6 => v2EnvAddConstSpec_rehash_extFramed_false h1 h2 h3 h4 h5 h6⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lk_sf_v2_capstone_wire_ind2_zero_hyp
  let some info := env.find? nm | throwError "missing headline theorem {nm}"
  if info.type.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (raw isForall = false)"
  let wh ← Lean.Meta.whnf info.type
  if wh.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (whnf isForall = false)"
  Lean.logInfo "UnivV2CapstoneWireInd2 OK: 0-hyp (raw & whnf isForall = false) verified!"

#assert_std3 v2SimpleIndL12ExternsOk_wired83
#assert_std3 lk_sf_v2_ad_add_inductive_wired83_total_safe
#assert_std3 v2SimpleIndL12ExternsOk_wired85
#assert_std3 lk_sf_v2_ad_add_inductive_wired85_total_safe
#assert_std3 lk_sf_v2_capstone_wire_ind2_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2
