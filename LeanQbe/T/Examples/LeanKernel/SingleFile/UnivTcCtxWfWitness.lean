/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `0`-Hypothesis (`isForall = false`) `CtxWfCastB` + `725`-Fn Closed Witness
(`SingleFile/UnivTcCtxWfWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`, `0` hypotheses!) concrete
finite-`Mem 64` non-vacuity certification for Wave-E6 `SF-E6-TcBridgeCtxWf`:

1. **`sfCtxWf_master_zero_hyp_witness` (`0` hypotheses, `isForall = false`, compile-time `#eval`
   verified!):**
   - **(0) Closed `725`-Fn `sfMasterTcCbClosedEnv` Soundness & Zero-Shadowing:**
     Proves `sfMasterTcCbEnv_sound` (`725` unique real C0 fns, `0` mocks, `0` `Γrem`, `0`
     shadowing), `sfCbWrapperFns_disjoint_fullTc`, `sfMasterAll34Targets_mem_lkSfFullMod`, and
     unshadowed `EnvSub (sfFullCompiledTcEnv ...) (sfMasterTcCbClosedEnv ...)`.
   - **(1) Real Compiled `lk_sf_ad_{check,ensure_sort,is_def_eq}` (+ `is_prop`, `ind_is_def_eq`)
     inside Closed `725`-Fn `sfMasterTcCbClosedEnv`:**
     Executes real compiled `lk_sf_ad_check`, `lk_sf_ad_ensure_sort`, `lk_sf_ad_is_def_eq`,
     `lk_sf_ad_is_prop`, and `lk_sf_ind_is_def_eq` directly inside `sfMasterTcCbClosedEnv
     sfCbWitRo sfMissCodeSpecEnv` on concrete `mCb : Mem 64`!
   - **(2) Concrete `LiveVLCtxChainWfCastB → CtxWfCastB` + `SfStrictAll47Discharged` +
     `SfStrictCtxWfAll47Discharged` + Live `lk_lctx_mk_cdecl_fresh` & `lk_tc_is_nat_succ`:**
     Inhabits `SfStrictCtxWfLctxInvH` / `SfStrictCtxWfInvH` / `SfStrictCtxWfInvHLe` on concrete
     `m0`, certifies BOTH `SfStrictAll47Discharged` AND `SfStrictCtxWfAll47Discharged` (from
     `SfUnifiedCicMetaWf`), executes real compiled `lk_lctx_mk_cdecl_fresh`
     (`sfCtxWf_mkCdeclFresh_ok`) producing a **non-empty** pushed context
     `(VLCtx.empty.pushLam (some fid) (.sort .zero))` whose `LiveVLCtxChainWfCastB` directly
     yields **`CtxWfCastB ... [.sort .zero]`**, AND executes real compiled `lk_tc_is_nat_succ`
     (`sfCtxWf_isNatSucc_sound`) inside closed `725`-fn `sfMasterTcCbClosedEnv`!
   - **(3) `SfMetaIndState7` + `SfMetaIndWfMetaBundle` → `SfCtxWfTcMetaBundle` + `47/47`
     `SfStrictCtxWfAll47Discharged` + Literal `TcSoundOpsBCast` (`sfCtxWf_tcSoundOpsBCast_of_state7`
     & `sfStrictCtxWf_all47_of_state7`) + `5`-Decl `Eq → Quot → Nat → Bool → myId`
     (Regime A `InBound8` + Regime B Unbounded `fun _ => True`) + Negative `CtxWfCastB` Rejection!**
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfWitness

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec (LkHeapMap LkPersistMap)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (lkTypeCheckerMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec (lkTcFullRecMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned (sfOpsLkHeapDenFramedWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (SfFVarStore)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (sfMissCodeSpecEnv_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp (lkEnvEmpty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP sfuWitHooks sfuWitCfgModeV)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LiveFootprint BorrowStepH FreshOwnedH LkLiveObjAtH LkHeapNoDanglingH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase (LkLctxPushBagSafeH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv (TcSoundOpsBCast)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope (LkAllStuck)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness (sfaWitFvars sfaWit_base_inv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase
  (sfCbWitRo sfCbWitAddrs sfCbWitCtx sfCbWitErr sfCbWitOps)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitness
  (sfCbWit_real_compiled_wrappers_exec sfCbWit_bridges_and_tcSoundOpsBCast_inhabited)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq (CastBTypeTo13)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth (dDefault)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase (PiDomTransferCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
  (budW5 envW5 lkenvW5)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
  (nv_indPreserve_chain_eq_quot_nat_bool_myId_zero_hyp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictLctx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCtxWfWitness leaked arch imports: {arch.toList}"

private theorem liveFootprint_liveObj_w {H : LkHeapMap} (hnd : LkHeapNoDanglingH H) :
    LiveFootprint H (LkLiveObjAtH H) :=
  ⟨(fun _ _ _ he => by
    rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
        ⟨_, ⟨_, _, ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hmem⟩
    · exact hnd _ o ho _ (by rw [hpay]; exact hmem)
    · cases hp
    · exact hnd _ o ho _ (by rw [hpay]; exact hmem)
    · cases hp),
   fun _ h => h⟩

private theorem sfUnifiedCicMeta_to_wf {InBound bud env oc lkenv}
    (h : SfUnifiedCicMeta InBound bud env oc lkenv) :
    SfUnifiedCicMetaWf InBound bud env oc lkenv where
  castMeta := h.castMeta
  trEnv := h.trEnv
  defEqs_const_inv := h.defEqs_const_inv
  safe_defns := h.safe_defns
  nat_const_of_lit := h.nat_const_of_lit
  nat_const_of_succ := h.nat_const_of_succ
  nat_lit_ty := h.nat_lit_ty
  str_lit_ty := h.str_lit_ty
  nat_type := h.nat_type
  str_type := h.str_type
  nat_succ_ty := h.nat_succ_ty
  nat_succ_arg_ty_wf := fun _ ht => h.nat_succ_arg_ty ht
  bool_true_no_us := h.bool_true_no_us
  delta_defn_castB := h.delta_defn_castB

public section

/-- **Wave-E6 Master `0`-Hypothesis (`isForall = false`) `CtxWfCastB` + `725`-Fn Closed Witness:**
Jointly certifies on concrete finite `Mem 64` inside closed zero-mock **`725`-fn
`sfMasterTcCbClosedEnv`** (`0` mocks, `0` `Γrem`, `0` shadowing, `0` hypotheses!):
- **(0)** Closed `725`-fn `sfMasterTcCbEnv_sound`, zero-shadowing `sfCbWrapperFns_disjoint_fullTc`,
  `34/34` targets in `lkSfFullMod.fns`, and unshadowed `EnvSub (sfFullCompiledTcEnv ...) ...`;
- **(1)** Real compiled **`lk_sf_ad_check`**, **`lk_sf_ad_ensure_sort`**, **`lk_sf_ad_is_def_eq`**,
  `lk_sf_ad_is_prop`, and `lk_sf_ind_is_def_eq` executed directly inside closed `725`-fn
  `sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv`;
- **(2)** Concrete **`LiveVLCtxChainWfCastB → CtxWfCastB`** (both `.empty` AND non-empty pushed
  `VLCtx.empty.pushLam (some fid) (.sort .zero)` via real compiled `lk_lctx_mk_cdecl_fresh`!),
  `SfStrictCtxWfInvH*`, BOTH `SfStrictAll47Discharged` AND `SfStrictCtxWfAll47Discharged`, plus
  real compiled `lk_tc_is_nat_succ` (`sfCtxWf_isNatSucc_sound`) directly in `sfMasterTcCbClosedEnv`;
- **(3)** Concrete `SfMetaIndState7` + `SfCtxWfCbBridgeH` firing
  **`sfCtxWf_tcSoundOpsBCast_of_state7`** and **`sfStrictCtxWf_all47_of_state7`** (literal
  `TcSoundOpsBCast` on `SF-3a`'s real `sfOpsLkHeapDenFramedWf`!), PLUS the `5`-decl inductive
  chain `Eq → Quot → Nat → Bool → myId` firing `SfMetaIndWfMetaBundle.to_ctxWfTcMeta` &
  `sfStrictCtxWf_all47_of_metaIndWf` in BOTH Regime A (`InBound8`, `boundedHierarchy8`) AND
  Regime B (unbounded `fun _ => True`) together with negative `CtxWfCastB` rejection! -/
theorem sfCtxWf_master_zero_hyp_witness :
    let Γ := sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    -- (0) Closed 725-fn soundness, zero-shadowing disjointness, 34/34 targets, unshadowed EnvSub:
    (∀ nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd sfCbWitRo Γ sfMissCodeSpecEnv f.body
          (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    ((∀ f ∈ sfCbWrapperFns, f.name ∉ sfFullCompiledTcMod.fns.map Fn.name) ∧
     (∀ f ∈ sfCbWrapperFns, f.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (∀ fn ∈ sfFullCompiledTcMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (sfCbWrapperFns.map Fn.name).Nodup) ∧
    (∀ f ∈ sfMasterAll34TargetFns, f ∈ lkSfFullMod.fns) ∧
    EnvSub (sfFullCompiledTcEnv sfMissCodeSpecEnv) Γ ∧
    -- (1) Real compiled `lk_sf_ad_{check,ensure_sort,is_def_eq,is_prop}` + `lk_sf_ind_is_def_eq`
    -- directly inside closed 725-fn `sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv`:
    (∃ (pSort pPi : BitVec 64) (mCb : Mem 64),
      Γ "lk_sf_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, 1#64, sfCbWitErr, ()) mCb
        (fun (r, ()) m1 =>
          r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ H' R, LiveExprIn H' r (.sort (.succ .zero)) ∧
            (cell (t := i32) sfCbWitErr 0#32 ⋆ R) m1))
        (fun _ _ _ _ => False) ∧
      Γ "lk_sf_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pPi, sfCbWitErr, ()) mCb
        (fun (r, ()) m1 =>
          r = 0#64 ∨ (r = pSort ∧ ∃ R, (cell (t := i32) sfCbWitErr 0#32 ⋆ R) m1))
        (fun _ _ _ _ => False) ∧
      Γ "lk_sf_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pSort, sfCbWitErr, ()) mCb
        (fun (r, ()) m1 =>
          r = 0#32 ∨ (r = 1#32 ∧ ∃ R, (cell (t := i32) sfCbWitErr 0#32 ⋆ R) m1))
        (fun _ _ _ _ => False) ∧
      Γ "lk_sf_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, sfCbWitErr, ()) mCb
        (fun (r, ()) _ => r = 0#32) (fun _ _ _ _ => False) ∧
      Γ "lk_sf_ind_is_def_eq" [i64, i64, i64, i32, i64, i64] [i32]
        (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, pSort, ()) mCb
        (fun (r, ()) _ => r = 1#32 ∨ r = 2#32) (fun _ _ _ _ => False)) ∧
    -- (2) Concrete `LiveVLCtxChainWfCastB → CtxWfCastB` + `SfStrictAll47Discharged` +
    -- `SfStrictCtxWfAll47Discharged` + live `lk_lctx_mk_cdecl_fresh` (non-empty `CtxWfCastB`!)
    -- + `lk_tc_is_nat_succ` directly inside closed 725-fn `sfMasterTcCbClosedEnv`:
    (∃ (budC : VBudget) (oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pSort0 pSort1 : BitVec 64) (H0 : LkHeapMap) (m0 : Mem 64),
      let cfg := sfuWitCfgModeV budC oc0
      let R0 := rcAdd1 (rcUnit pSort0) pSort1
      let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, none⟩
      let S0 := LkLiveObjAtH H0
      SfStrictCtxWfLctxInvH cfg sfMissCodeSpecEnv SfFVarStore.empty ⟨.anonymous, 0⟩ H0 R0 Fr0
        .empty [] 100 m0 ∧
      SfStrictCtxWfInvH cfg sfMissCodeSpecEnv H0 Fr0 .empty [] 100 m0 ∧
      SfStrictCtxWfInvHLe cfg sfMissCodeSpecEnv H0 Fr0 .empty [] 100 m0 ∧
      (LiveVLCtxChainWfCastB InBound8 budC Spec.VEnv.empty oc0 ({} : LkEnv) [] (fun _ => 0)
        H0 1#64 VLCtx.empty.entries ∧
       CtxWfCastB InBound8 budC Spec.VEnv.empty oc0 0 (fun _ => 0) VLCtx.empty.toVCtx) ∧
      SfStrictAll47Discharged cfg sfMissCodeSpecEnv ∧
      SfStrictCtxWfAll47Discharged cfg sfMissCodeSpecEnv ∧
      Γ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
        (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort0, 0#32, ()) m0
        (fun (fv, ()) m1 => ∃ H1, BorrowStepH S0 H0 H1 ∧
          ((fv = 0#64 ∧ SfStrictCtxWfInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1) ∨
           (fv ≠ 0#64 ∧ FreshOwnedH H0 H1 S0 fv ∧
             ∃ cur' R' fid, (cell64 (sfuWitTc + 8#64) cur' ⋆ R') m1 ∧
               LkLctxPushBagSafeH H1 S0 1#64 cur' fv ∧ vLCtxFreshFVar .empty fid ∧
               LiveExprIn H1 fv (.fvar fid) ∧
               LiveVLCtxChainWfCastB InBound8 budC Spec.VEnv.empty oc0 ({} : LkEnv) []
                 (fun _ => 0) H1 cur' (VLCtx.empty.pushLam (some fid) (.sort .zero)).entries ∧
               CtxWfCastB InBound8 budC Spec.VEnv.empty oc0 0 (fun _ => 0)
                 (VLCtx.empty.pushLam (some fid) (.sort .zero)).toVCtx ∧
               SfStrictCtxWfLctxInvH cfg sfMissCodeSpecEnv
                 (fun id => if id = fid then some (.cdecl (.sort .zero)) else none)
                 (lkNgenNextPure ⟨.anonymous, 0⟩).2 H1 (rcAdd1 R0 fv)
                 Fr0 (VLCtx.empty.pushLam (some fid) (.sort .zero)) [] 100 m1)))
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_is_nat_succ" [i64, i64] [i64] (sfuWitTc, pSort0, ()) m0
        (fun (r, ()) m1 => ∃ H1, SfStrictCtxWfInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
          (if r = 0#64 then R0 else rcAdd1 R0 r) Fr0 .empty [] 100 m1)
        (fun _ _ _ _ => False)) ∧
    -- (3a) Concrete `SfMetaIndState7` + `SfCtxWfCbBridgeH` firing
    -- `sfCtxWf_tcSoundOpsBCast_of_state7` & `sfStrictCtxWf_all47_of_state7`:
    (∃ (pLp pSort pPi : BitVec 64) (H : LkHeapMap) (mB : Mem 64)
      (budCB : VBudget) (ΨB : CodeSpecEnv) (ΓcbB : Env),
      let cfgOf : (v : Nat → Nat) →
          SfUnifiedTcCfg InBound8 budCB Spec.VEnv.empty oc lkEnvEmpty v
            (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (fun _ => True) us ∧
              v = fun i => us.getD i 0) := fun _ =>
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      let ExtF := sfCbStaticExtFrame sfuWitRt 0#64 sfuWitSt sfuWitTc sfuWitEnvP 0#64 sfCbWitCtx
        sfuWitHooks 100#64 100#64 0#32 1024#64
        (SfUnifiedHooksMem (cfgOf (fun _ => 0)) ΨB) emp
      let den := sfOpsLkHeapDenFramedWf sfuWitRt sfCbWitAddrs sfCbWitOps H (fun _ => True)
        ExtF sfCbKeepMeta Spec.VEnv.empty lkEnvEmpty [] false
      SfMetaIndState7 budCB budCB Spec.VEnv.empty oc lkEnvEmpty
        (fun _ _ => dDefault boundedHierarchy8) ∧
      SfCtxWfCbBridgeH InBound8 budCB Spec.VEnv.empty oc (fun _ => True) sfCbWitRo ΨB ΓcbB
        sfuWitRt 0#64 sfuWitSt sfuWitEnvP sfCbWitOps sfCbWitAddrs H (fun _ => True) ExtF
        sfCbKeepMeta lkEnvEmpty [] false ∧
      TcSoundOpsBCast InBound8 budCB Spec.VEnv.empty oc (fun _ => True) den sfCbWitAddrs
        ΨB lkEnvEmpty sfuWitEnvP ∧
      ((∀ v0, CrMetaBaseWf InBound8 budCB Spec.VEnv.empty v0) →
        ∀ v, SfStrictCtxWfAll47Discharged (cfgOf v) ΨB) ∧
      (¬ ΨB 0xDEAD#64 [] [] () mB (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      (ΨB sfCbWitAddrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, 1#64, sfCbWitErr, ()) mB
        (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      (ΨB sfCbWitAddrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pPi, sfCbWitErr, ()) mB
        (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      (ΨB sfCbWitAddrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, pSort, sfCbWitErr, ()) mB
        (fun _ _ => True) (fun _ _ _ _ => False))) ∧
    -- (3b) Real 5-decl chain `Eq → Quot → Nat → Bool → myId`: `SfMetaIndWfMetaBundle` →
    -- `SfCtxWfTcMetaBundle` + `47/47` `SfStrictCtxWfAll47Discharged` (Regime A + Unbounded B)
    -- + negative `CtxWfCastB` rejection!
    ((∃ M5 : VName → List Nat → boundedHierarchy8.Val,
        SfMetaIndState InBound8 boundedHierarchy8 budW5 budW5 envW5 oc lkenvW5 M5 ∧
        ∀ v, (∀ v0, CrMetaBaseWf InBound8 budW5 envW5 v0) →
          SfMetaIndWfMetaBundle InBound8 budW5 budW5 envW5 lkenvW5 v boundedHierarchy8 M5 ∧
          SfCtxWfTcMetaBundle InBound8 budW5 envW5 oc lkenvW5 v ∧
          ∀ okV (cfg : SfUnifiedTcCfg InBound8 budW5 envW5 oc lkenvW5 v okV) (Ψ : CodeSpecEnv),
            SfStrictCtxWfAll47Discharged cfg Ψ) ∧
     (∀ Hsem : SemHierarchy (fun _ => True),
        ∃ M5B : VName → List Nat → Hsem.Val,
          SfMetaIndState (fun _ => True) Hsem VBudget.top VBudget.top envW5 oc lkenvW5 M5B ∧
          ∀ v, (∀ v0, CrMetaBaseWf (fun _ => True) VBudget.top envW5 v0) →
            SfMetaIndWfMetaBundle (fun _ => True) VBudget.top VBudget.top envW5 lkenvW5 v Hsem M5B ∧
            SfCtxWfTcMetaBundle (fun _ => True) VBudget.top envW5 oc lkenvW5 v ∧
            ∀ okV (cfg : SfUnifiedTcCfg (fun _ => True) VBudget.top envW5 oc lkenvW5 v okV)
              (Ψ : CodeSpecEnv), SfStrictCtxWfAll47Discharged cfg Ψ) ∧
     (¬ CastBTypeTo13 InBound8 budW5 envW5 oc (fun _ => 0) ∧
      ¬ PiDomTransferCastB InBound8 budW5 envW5 oc (fun _ => 0) ∧
      ¬ CtxWfCastB InBound8 budW5 envW5 oc 0 (fun _ => 0)
        [.forallE (.forallE (.sort (.max .zero .zero)) (.bvar 3)) (.sort .zero),
         .forallE (.sort .zero) (.bvar 2)])) := by
  let Γ := sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv
  have hLiftCb := sfCbFullEnv_sub_master sfCbWitRo sfMissCodeSpecEnv sfMasterBotRemEnv
  have hLiftTc := sfStrict_lift_masterCbClosed sfCbWitRo sfMissCodeSpecEnv sfMissCodeSpecEnv_mono
  -- (1) Real compiled `lk_sf_ad_{check,ensure_sort,is_def_eq,is_prop}` + `lk_sf_ind_is_def_eq`:
  obtain ⟨pSortCb, pPiCb, mCb, hWraps⟩ := sfCbWit_real_compiled_wrappers_exec
  obtain ⟨_, _, _, _, _, hChkCb, hEnsCb, hIsPropCb, hDefEqCb, hIndDefEqCb⟩ :=
    hWraps sfMissCodeSpecEnv
  -- (2) Concrete `LiveVLCtxChainWfCastB → CtxWfCastB` + `47/47` + `mkCdeclFresh` & `isNatSucc`:
  obtain ⟨budC, oc0, pSort0, pSort1, H0, m0, hMeta, hInv0, hStuck0, hS0, _, _⟩ := sfaWit_base_inv
  let cfg0 := sfuWitCfgModeV budC oc0
  let R0 := rcAdd1 (rcUnit pSort0) pSort1
  let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, none⟩
  let S0 := LkLiveObjAtH H0
  have hLctx0 : SfStrictTcLctxInvH cfg0 sfMissCodeSpecEnv SfFVarStore.empty ⟨.anonymous, 0⟩ H0 R0
      Fr0 .empty [] 100 m0 := ⟨hInv0, fun _ h => by cases h⟩
  have hCtxLctx0 : SfStrictCtxWfLctxInvH cfg0 sfMissCodeSpecEnv SfFVarStore.empty ⟨.anonymous, 0⟩
      H0 R0 Fr0 .empty [] 100 m0 := .of_strict hLctx0
  have hCtxAt0 := hCtxLctx0.to_ctxWfAt
  have hCtxInv0 := hCtxLctx0.to_ctxWfInvH
  have hCtxLe0 : SfStrictCtxWfInvHLe cfg0 sfMissCodeSpecEnv H0 Fr0 .empty [] 100 m0 :=
    .of_strict hLctx0.to_strictAt.to_invH.to_le
  have hnd0 := hCtxInv0.1.to_noDangling
  have hfp0 : LiveFootprint H0 S0 := liveFootprint_liveObj_w hnd0
  have hMetaWf := sfUnifiedCicMeta_to_wf hMeta
  have hAll47 := sfStrict_all47_discharged_of_fullCompiled cfg0 sfMissCodeSpecEnv hMeta
  have hCtxAll47 := sfStrictCtxWf_all47_of_cicMetaWf cfg0 sfMissCodeSpecEnv hMetaWf
  have hS0Ty : HasTypeCastB InBound8 budC Spec.VEnv.empty oc0 0 (fun _ => 0) []
      (.sort .zero) (.sort (.succ .zero)) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by unfold InBound8; decide)
  have hHead1 : ∃ Rcur, (cell64 (sfuWitTc + 8#64) 1#64 ⋆ Rcur) m0 := by
    obtain ⟨_, _, ⟨_, dyn, _, _, _, _, _, _, _, _, _, _, _, hch, _, _, _, hmem⟩, _⟩ := hCtxInv0.1
    have hdyn1 : dyn.head = 1#64 := hch
    rw [hdyn1] at hmem; unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  have hMkCdecl : Γ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort0, 0#32, ()) m0
      (fun (fv, ()) m1 => ∃ H1, BorrowStepH S0 H0 H1 ∧
        ((fv = 0#64 ∧ SfStrictCtxWfInvH cfg0 sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1) ∨
         (fv ≠ 0#64 ∧ FreshOwnedH H0 H1 S0 fv ∧
           ∃ cur' R' fid, (cell64 (sfuWitTc + 8#64) cur' ⋆ R') m1 ∧
             LkLctxPushBagSafeH H1 S0 1#64 cur' fv ∧ vLCtxFreshFVar .empty fid ∧
             LiveExprIn H1 fv (.fvar fid) ∧
             LiveVLCtxChainWfCastB InBound8 budC Spec.VEnv.empty oc0 ({} : LkEnv) []
               (fun _ => 0) H1 cur' (VLCtx.empty.pushLam (some fid) (.sort .zero)).entries ∧
             CtxWfCastB InBound8 budC Spec.VEnv.empty oc0 0 (fun _ => 0)
               (VLCtx.empty.pushLam (some fid) (.sort .zero)).toVCtx ∧
             SfStrictCtxWfLctxInvH cfg0 sfMissCodeSpecEnv
               (fun id => if id = fid then some (.cdecl (.sort .zero)) else none)
               (lkNgenNextPure ⟨.anonymous, 0⟩).2 H1 (rcAdd1 R0 fv)
               Fr0 (VLCtx.empty.pushLam (some fid) (.sort .zero)) [] 100 m1)))
      (fun _ _ _ _ => False) := by
    refine hLiftTc _ _ _ _ _ _ _ (sfCtxWf_mkCdeclFresh_ok (biE := .default) hMeta.castMeta
      (show sfuWitSt + 24#64 ≠ 0#64 from by decide) hCtxLctx0
      hHead1 hStuck0 hfp0 (Or.inr (Or.inl (by decide))) (nmN := .anonymous) rfl hS0 rfl rfl
      (fun _ _ => trExprCohSub_of_noProj trivial) (.sort rfl) (by decide) hS0Ty
      fun fv H1 m1 hbor hres => ⟨H1, hbor, ?_⟩)
    rcases hres with ⟨rfl, _, _, hm1⟩ |
        ⟨hfv0, hfr, cur', R', fid, hc', _, _, _, hbag, hfresh, hfvL, hm1⟩
    · exact Or.inl ⟨rfl, hm1.to_ctxWfInvH⟩
    · have hch1 : LiveVLCtxChainWfCastB InBound8 budC Spec.VEnv.empty oc0 ({} : LkEnv) []
          (fun _ => 0) H1 cur' (VLCtx.empty.pushLam (some fid) (.sort .zero)).entries := by
        obtain ⟨_, _, ⟨_, dyn1, _, _, _, _, _, _, _, _, _, _, _, hch, _, _, _, hmem1⟩, _⟩ :=
          hm1.to_ctxWfInvH.1
        have hEq : dyn1.head = cur' :=
          Option.some.inj ((loadVal_cell64
            (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem1; fperm hmem1)).symm.trans
            (loadVal_cell64 hc'))
        exact hEq ▸ hch
      exact Or.inr ⟨hfv0, hfr, cur', R', fid, hc', hbag, hfresh, hfvL, hch1,
        liveVLCtxChainWfCastB_to_ctxWfCastB hch1, hm1⟩
  have hNatSucc : Γ "lk_tc_is_nat_succ" [i64, i64] [i64] (sfuWitTc, pSort0, ()) m0
      (fun (r, ()) m1 => ∃ H1, SfStrictCtxWfInvHAt cfg0 sfMissCodeSpecEnv SfFVarStore.empty H1
        (if r = 0#64 then R0 else rcAdd1 R0 r) Fr0 .empty [] 100 m1)
      (fun _ _ _ _ => False) :=
    hLiftTc _ _ _ _ _ _ _ (sfCtxWf_isNatSucc_sound hMetaWf hCtxAt0 hS0
      fun _ H1 m1 _ hm1 _ => ⟨H1, hm1⟩)
  -- (3a) Concrete `SfMetaIndState7` + `SfCtxWfCbBridgeH` → `TcSoundOpsBCast` + `47/47`:
  obtain ⟨pLpB, pSortB, pPiB, HB, mB, budCB, ΨB, ΓcbB, _, _, _, _,
    hNotDeadB, _, hPsiChkB, hPsiEnsB, _, hPsiDefEqB, hBridgeB, _, _⟩ :=
    sfCbWit_bridges_and_tcSoundOpsBCast_inhabited
  have hS7Empty : SfMetaIndState7 budCB budCB Spec.VEnv.empty (fun _ _ _ _ _ _ => False) lkEnvEmpty
      (fun _ _ => dDefault boundedHierarchy8) :=
    ⟨sfMetaIndCore_empty boundedHierarchy8 inBoundWf_le8 rfl (fun _ _ h => h),
     .empty rfl (fun _ _ h => h)⟩
  have hCbBridge := SfCtxWfCbBridgeH.of_compiled hBridgeB
  have hTcOps7 := sfCtxWf_tcSoundOpsBCast_of_state7 hS7Empty hCbBridge
  -- (3b) Real 5-decl chain `Eq → Quot → Nat → Bool → myId` (Regime A + Unbounded Regime B):
  obtain ⟨⟨M5, hS5, hBnd5, _, _, _, _⟩, hRegB, ⟨_, hNo13, hNoPiDom, _, hNoCtx1, _⟩⟩ :=
    nv_indPreserve_chain_eq_quot_nat_bool_myId_zero_hyp
  exact
    ⟨sfMasterTcCbEnv_sound sfCbWitRo sfMissCodeSpecEnv sfMissCodeSpecEnv_mono,
     sfCbWrapperFns_disjoint_fullTc,
     sfMasterAll34Targets_mem_lkSfFullMod,
     hLiftTc,
     ⟨pSortCb, pPiCb, mCb,
      hLiftCb _ _ _ _ _ _ _ hChkCb,
      hLiftCb _ _ _ _ _ _ _ hEnsCb,
      hLiftCb _ _ _ _ _ _ _ hDefEqCb,
      hLiftCb _ _ _ _ _ _ _ hIsPropCb,
      hLiftCb _ _ _ _ _ _ _ hIndDefEqCb⟩,
     ⟨budC, oc0, pSort0, pSort1, H0, m0,
      hCtxLctx0, hCtxInv0, hCtxLe0,
      ⟨rfl, liveVLCtxChainWfCastB_to_ctxWfCastB (InBound := InBound8) (bud := budC)
        (env := Spec.VEnv.empty) (oc := oc0) (lkenv := ({} : LkEnv)) (lps := []) (v := fun _ => 0)
        (H := H0) (p := 1#64) (Δ := .empty) rfl⟩,
      hAll47, hCtxAll47, hMkCdecl, hNatSucc⟩,
     ⟨pLpB, pSortB, pPiB, HB, mB, budCB, ΨB, ΓcbB,
      hS7Empty, hCbBridge, hTcOps7,
      fun hCr v => sfStrictCtxWf_all47_of_state7
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64,
              M := 16, rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLpB
          envPNe := by decide }
        ΨB hS7Empty hCr,
      hNotDeadB, hPsiChkB, hPsiEnsB, hPsiDefEqB⟩,
     ⟨⟨M5, hS5, fun v hCr =>
        let B := hBnd5 v hCr
        ⟨B, SfMetaIndWfMetaBundle.to_ctxWfTcMeta B,
         fun _ cfg Ψ => sfStrictCtxWf_all47_of_metaIndWf cfg Ψ B⟩⟩,
      fun Hsem =>
        let ⟨M5B, hS5B, hBnd5B⟩ := hRegB Hsem
        ⟨M5B, hS5B, fun v hCr =>
          let B := hBnd5B v hCr
          ⟨B, SfMetaIndWfMetaBundle.to_ctxWfTcMeta B,
           fun _ cfg Ψ => sfStrictCtxWf_all47_of_metaIndWf cfg Ψ B⟩⟩,
      ⟨hNo13, hNoPiDom, hNoCtx1⟩⟩⟩

end

-- Compile-time `isForall = false` (0-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``sfCtxWf_master_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## `#assert_std3` Axiom Hygiene Guard (100% Direct Public Coverage) -/

#assert_std3 sfCtxWf_master_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfWitness
