/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2b
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt3b
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Total Memory-Safety Closed Compiled Environment & Core Combinators
(`SingleFile/UnivTcTotalTermEnv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) zero-mock compiled execution
environment + `SfTcMemSafeInvAt` unpack/repack/RC/MultiHeap combinators:

1. **`sfTcTotalTermAlgExtSpecs` (13 real C0 functions, ALL already in `sfFullCompiledTcMod.fns`)**:
   joins `AlgExt1` (`lk_nat_size_in_bytes` Le, `lk_expr_lower_loose_bvars`,
   `lk_expr_has_loose_bvar`, `lk_expr_abstract`), `AlgExt2` (`lk_level_lookup_param`,
   `lk_level_instantiate`), `AlgExt2b` (`lk_level_list_instantiate`), `AlgExt3b`
   (`lk_expr_instantiate_lparams`), exact-RC `lk_lctx_mk_{binding,pi,lambda}`, and exact-RC
   `lk_tc_unfold_definition{_core}` strictly via **`envOr`** with `sfFullCompiledTcEnv Ψ`!
2. **Closed Zero-Mock `725`-Fn `Func.wpRoInd` Soundness**:
   - `sfTcTotalTermCompiledEnv_sound` onto `sfFullCompiledTcMod.fns` (`614` unique fns),
   - `sfTcTotalTermFullEnv_sound` onto `lkTcFullRecMod.fns ++ sfFullCompiledTcMod.fns`,
   - `sfTcTotalTermClosedEnv_sound` onto `sfMasterTcCbMod.fns` (`725` unique real C0 fns, `0` mocks,
     `0` externs, `0` exits, `0` shadowing!).
3. **Reusable `SfTcMemSafeInvAt` Combinators**:
   `ms_extFramed`, `ms_to_liveHeapInv`, `ms_to_algRc`, `ms_repack_algRc`, `ms_repack_ext`,
   `ms_split_multiHeap`, `ms_lk_inc_spec`, `ms_lk_dec_spec`, `ms_setErr_spec`, `ms_syncEnv_spec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel4
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset (lkPsetInsertStrongSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase (upCell64_det)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs (func_wp_to_wpRoInd)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc (lkHeapExt_of_incAtN)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2b
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt3b
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermEnv leaked arch imports: {arch.toList}"

private theorem wpRoInd_env_lift_ms {ro : RoState} {Γ1 Γ2 : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hle : ∀ nm a b x m0 P E, Γ1 nm a b x m0 P E → Γ2 nm a b x m0 P E)
    (h : Func.wpRoInd ro Γ1 Ψ f xs m Q X) : Func.wpRoInd ro Γ2 Ψ f xs m Q X :=
  wpRoInd_conseq ⟨⟨fun _ _ h0 => h0, fun _ _ h0 => h0⟩, fun _ _ h0 => h0⟩
    hle (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m h

private theorem envOfTable_impl_sound_ms {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {fs : List Fn} {tbl : List SpecEntry} (hok : TableImplRoInd ro Γ Ψ fs tbl) :
    ∀ nm as bs xs m Q X, Env.ofTable tbl nm as bs xs m Q X →
      ∃ f ∈ fs, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  induction tbl generalizing fs with
  | nil => intro _ _ _ _ _ _ _ h; exact False.elim h
  | cons e es ih =>
    cases fs with
    | nil => exact False.elim hok
    | cons f fs' =>
      obtain ⟨⟨hnm, has0, hrs0, hwp⟩, hrest⟩ := hok
      intro nm as bs xs m Q X h
      rcases h with ⟨⟨rfl, rfl, rfl⟩, hs⟩ | ⟨_, htl⟩
      · exact ⟨f, List.mem_cons_self, hnm, has0, hrs0, hwp xs m Q X hs⟩
      · obtain ⟨g, hg, hgnm, has, hrs, hgwp⟩ := ih hrest nm as bs xs m Q X htl
        exact ⟨g, List.mem_cons_of_mem f hg, hgnm, has, hrs, hgwp⟩

private theorem sat_append_split_ms {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem_ms {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_spec_ms" d:ident : tactic =>
  `(tactic| (dsimp only [$d:ident]
             repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-! ## 1. Closed Zero-Mock Total-Termination Compiled Environment (`725` Unique Real C0 Fns) -/

/-- Exact-RC memory-safety spec of `lk_tc_unfold_definition_core` backed by
`lkExprInstantiateLParamsMsSpec` (`AlgExt3b`), `lkExprMapFindRcLiveSpec`,
`lkExprMapInsertRcLiveSpec`, and `lkDecExtCoreSpec`. -/
abbrev sfMsUnfoldCoreSpec : Spec [i64, i64] [i64] :=
  lkTcUnfoldCoreLiveSpec (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) lkExprMapFindRcLiveSpec
    lkExprInstantiateLParamsMsSpec (lkExprMapInsertRcLiveSpec lkDecExtCoreSpec) lkDecExtCoreSpec

/-- Exact-RC memory-safety spec of `lk_tc_unfold_definition` backed by `sfMsUnfoldCoreSpec`,
`lkDecExtCoreSpec`, and `lkApplyRevArgsLiveSpec lkExprMkAppExtSpec`. -/
abbrev sfMsUnfoldDefSpec : Spec [i64, i64] [i64] :=
  lkTcUnfoldDefinitionLiveSpec sfMsUnfoldCoreSpec lkDecExtCoreSpec
    (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec)

/-- Exact-RC memory-safety spec of `lk_lctx_mk_binding` backed by `AlgExt1` (`0` `LkExprBindFastOk`
restriction!). -/
abbrev sfMsMkBindingSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  lkLctxMkBindingExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsRcSpec

/-- Exact-RC memory-safety spec of `lk_lctx_mk_pi` backed by `AlgExt1` (`0` `LkExprBindFastOk`!). -/
abbrev sfMsMkPiSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  lkLctxMkPiExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsRcSpec

/-- Exact-RC memory-safety spec of `lk_lctx_mk_lambda` backed by `AlgExt1` (`0` fast guard!). -/
abbrev sfMsMkLambdaSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  lkLctxMkLambdaExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsRcSpec

/-- All `13` real compiled C0 functions receiving exact-RC memory-safety upgrades in Wave-E5
(`0` new C0 functions — every function is ALREADY in `sfFullCompiledTcMod.fns`!). -/
@[expose] def sfTcTotalTermAlgExtFns : List Fn :=
  [ lk_nat_size_in_bytes, lk_expr_lower_loose_bvars, lk_expr_has_loose_bvar, lk_expr_abstract
  , lk_level_lookup_param, lk_level_instantiate, lk_level_list_instantiate
  , lk_expr_instantiate_lparams, lk_lctx_mk_binding, lk_lctx_mk_pi, lk_lctx_mk_lambda
  , lk_tc_unfold_definition_core, lk_tc_unfold_definition ]

/-- Exact-RC memory-safety specification table for `sfTcTotalTermAlgExtFns` (`13` entries). -/
@[expose] def sfTcTotalTermAlgExtSpecs : List SpecEntry :=
  [ ⟨"lk_nat_size_in_bytes", [i64], [i64], lkNatSizeInBytesLeSpec, false⟩
  , ⟨"lk_expr_lower_loose_bvars", [i64, i64, i64, i64], [i64], lkExprLowerLooseBVarsRcSpec, false⟩
  , ⟨"lk_expr_has_loose_bvar", [i64, i64, i64], [i32], lkExprHasLooseBVarHeapSpec, false⟩
  , ⟨"lk_expr_abstract", [i64, i64, i64, i64, i64], [i64], lkExprAbstractRcSpec, false⟩
  , ⟨"lk_level_lookup_param", [i64, i64, i64, i64], [i64], lkLevelLookupParamMsSpec, false⟩
  , ⟨"lk_level_instantiate", [i64, i64, i64, i64, i64], [i64], lkLevelInstantiateMsSpec, false⟩
  , ⟨"lk_level_list_instantiate", [i64, i64, i64, i64, i64], [i64],
      lkLevelListInstantiateMsSpec, false⟩
  , ⟨"lk_expr_instantiate_lparams", [i64, i64, i64, i64, i64], [i64],
      lkExprInstantiateLParamsMsSpec, false⟩
  , ⟨"lk_lctx_mk_binding", [i64, i64, i64, i64, i64, i32], [i64], sfMsMkBindingSpec, false⟩
  , ⟨"lk_lctx_mk_pi", [i64, i64, i64, i64, i64, i32], [i64], sfMsMkPiSpec, false⟩
  , ⟨"lk_lctx_mk_lambda", [i64, i64, i64, i64, i64, i32], [i64], sfMsMkLambdaSpec, false⟩
  , ⟨"lk_tc_unfold_definition_core", [i64, i64], [i64], sfMsUnfoldCoreSpec, false⟩
  , ⟨"lk_tc_unfold_definition", [i64, i64], [i64], sfMsUnfoldDefSpec, false⟩ ]

/-- **Closed Zero-Mock Compiled Lower Environment (`sfTcTotalTermCompiledEnv Ψ`)**:
joins `sfFullCompiledTcEnv Ψ` (`614` unique real C0 fns) with `sfTcTotalTermAlgExtSpecs` (`13`
exact-RC upgrades on existing fns of `sfFullCompiledTcMod.fns`) strictly via **`envOr`**! -/
abbrev sfTcTotalTermCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfFullCompiledTcEnv Ψ) (Env.ofTable sfTcTotalTermAlgExtSpecs)

/-- **Closed Zero-Mock `102 + 614`-Unique-Fn TypeChecker Execution Environment
(`sfTcTotalTermFullEnv Ψ`)**: executes ALL `102` cyclic `lkTcFullRecMod` functions over unshadowed
`sfTcTotalTermCompiledEnv Ψ` (`0` mocks, `0` externs, `0` exits!). -/
abbrev sfTcTotalTermFullEnv (Ψ : CodeSpecEnv) : Env :=
  Env.override (lkTcFullRecMod.fns.map Fn.name)
    (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (sfTcTotalTermCompiledEnv Ψ))
      (sfTcTotalTermCompiledEnv Ψ))
    (sfTcTotalTermCompiledEnv Ψ)

/-- **Closed Zero-Mock Unified `725`-Fn Execution Environment (`sfTcTotalTermClosedEnv ro Ψ`)**:
joins `sfTcTotalTermFullEnv Ψ` (`102 + 614` fns) AND `sfMasterTcCbClosedEnv ro Ψ` (`9` callback
wrappers + `102 + 614` fns) strictly via **`envOr`** inside `sfMasterTcCbMod.fns` (`725` unique
real C0 fns, `0` mocks, `0` externs, `0` exits, `0` shadowing!). -/
abbrev sfTcTotalTermClosedEnv (ro : RoState) (Ψ : CodeSpecEnv) : Env :=
  envOr (sfTcTotalTermFullEnv Ψ) (sfMasterTcCbClosedEnv ro Ψ)

theorem sfTcTotalTermAlgExtFns_sub_mod :
    ∀ f ∈ sfTcTotalTermAlgExtFns, f ∈ sfFullCompiledTcMod.fns := by
  have hLAsm : ∀ f, f ∈ sfLowerCompiledMod.fns → f ∈ sfFullCompiledTcMod.fns := fun f hf =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hf)))))
  have hLLctx : ∀ f, f ∈ sfAlgLctxExtraFns → f ∈ sfFullCompiledTcMod.fns := fun f hf =>
    List.mem_append_left _ (List.mem_append_right _ hf)
  have hLCoreFull : ∀ f, f ∈ lkCoreFullCertMod.fns → f ∈ sfFullCompiledTcMod.fns := fun f hf =>
    hLAsm f (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hf))))
  have hLCore : ∀ f, f ∈ lkCoreCertMod.fns → f ∈ sfFullCompiledTcMod.fns := fun f hf =>
    hLCoreFull f (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hf))))
  have hLEx : ∀ f, f ∈ sfLowerExtraFns → f ∈ sfFullCompiledTcMod.fns := fun f hf =>
    hLAsm f (List.mem_append_right _ hf)
  intro f hf
  simp only [sfTcTotalTermAlgExtFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hLAsm _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (by simp)))))
  · exact hLLctx _ (by simp [sfAlgLctxExtraFns])
  · exact hLLctx _ (by simp [sfAlgLctxExtraFns])
  · exact hLLctx _ (by simp [sfAlgLctxExtraFns])
  · exact hLCore _ (List.mem_append_right _ (by simp [lkCoreStrUpdaters_fns]))
  · exact hLCoreFull _ (List.mem_append_left _ (List.mem_append_right _
      (by simp [lkCoreAlgLevelInst_fns])))
  · exact hLCoreFull _ (List.mem_append_left _ (List.mem_append_right _
      (by simp [lkCoreAlgLevelInst_fns])))
  · exact hLEx _ (by simp [sfLowerExtraFns])
  · exact hLLctx _ (by simp [sfAlgLctxExtraFns])
  · exact hLLctx _ (by simp [sfAlgLctxExtraFns])
  · exact hLLctx _ (by simp [sfAlgLctxExtraFns])
  · exact hLEx _ (by simp [sfLowerExtraFns])
  · exact hLEx _ (by simp [sfLowerExtraFns])

theorem sfTcTotalTermAlgExtSpecs_nodup :
    (sfTcTotalTermAlgExtSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfTcTotalTermAlgExtSpecs.map SpecEntry.name =
      [ "lk_nat_size_in_bytes", "lk_expr_lower_loose_bvars", "lk_expr_has_loose_bvar"
      , "lk_expr_abstract", "lk_level_lookup_param", "lk_level_instantiate"
      , "lk_level_list_instantiate", "lk_expr_instantiate_lparams", "lk_lctx_mk_binding"
      , "lk_lctx_mk_pi", "lk_lctx_mk_lambda", "lk_tc_unfold_definition_core"
      , "lk_tc_unfold_definition" ] := rfl
  rw [hEq]; decide

end

private theorem lkUnivRtCoreSpecs_nodup_ms :
    (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
  have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by decide
  have hdisj : ∀ nm ∈ lkUnivRtCoreExtraSpecs.map SpecEntry.name,
      nm ∉ lkCoreFullCertSpecs.map SpecEntry.name := by
    have hEq : lkCoreFullCertSpecs.map SpecEntry.name = lkCoreFullCertMod.fns.map Fn.name := by
      have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
    rw [hEq]; intro nm hnm hmem
    have hchk : (lkCoreFullCertMod.fns.any fun f =>
        f.name == "lk_nat_size_in_bytes" || f.name == "lk_nat_to_u64_sat") = false := by
      t_kernel_rfl
    have hnot := List.any_eq_false.mp hchk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
    simp only [lkUnivRtCoreExtraSpecs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hnm
    have hf0 := hnot f hf
    rcases hnm with hEq | hEq <;> simp [hEq] at hf0
  rw [lkUnivRtCoreSpecsTable, List.map_append]
  exact List.nodup_append.mpr
    ⟨lkCoreFullCertSpecs_nodup, h2, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩

private theorem lkTcStateFullCertSpecs_nodup_ms :
    (lkTcStateFullCertSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem sfLowerExtraSpecs_nodup_ms (Ψ : CodeSpecEnv) :
    ((sfLowerExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have hEq : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec"
      , "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str", "lk_expr_mk_const", "lk_expr_mk_app"
      , "lk_list_cons", "lk_mk_const_str1", "lk_mk_const_str2", "lk_level_mk_succ"
      , "lk_expr_mk_sort", "lk_nat_sub", "lk_expr_instantiate_lparams", "lk_expr_eq_core"
      , "lk_expr_eqv", "lk_hmap_insert", "lk_level_check_with_vis", "lk_level_check_structural"
      , "lk_str_lit_to_ctor", "lk_expr_map_find", "lk_expr_map_insert"
      , "lk_expr_pset_contains_ordered", "lk_expr_pset_contains", "lk_expr_pset_insert"
      , "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar"
      , "lk_lctx_is_let_fvar", "lk_lctx_get_let_value", "lk_lctx_whnf_fvar"
      , "lk_sf_env_is_quot_init", "lk_sf_env_find_local", "lk_env_find_rt"
      , "lk_tc_check_level", "lk_tc_is_nat_succ", "lk_tc_is_delta", "lk_apply_rev_args"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition"
      , "lk_sf_tc_unfold_app_spine"
      , "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
  rw [hEq]; decide

private theorem sfAlgExprExtraSpecs_nodup_ms :
    (sfAlgExprExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgExprExtraSpecs.map SpecEntry.name =
      [ "lk_expr_mk_bvar", "lk_expr_mk_lam", "lk_expr_mk_forall", "lk_expr_mk_let"
      , "lk_expr_mk_mdata", "lk_expr_mk_proj", "lk_level_mk_max_raw", "lk_level_mk_imax_raw"
      , "lk_level_get_level_offset", "lk_level_mk_max", "lk_level_mk_imax"
      , "lk_tc_mk_dont_care", "lk_tc_obj_vec_free", "lk_tc_mk_app_slice"
      , "lk_expr_update_app", "lk_expr_update_lam", "lk_expr_update_forall"
      , "lk_expr_update_let", "lk_expr_update_mdata", "lk_expr_update_proj"
      , "lk_rep_cache_destroy", "lk_rep_cache_grow", "lk_rep_cache_insert"
      , "lk_expr_shift_loose_bvars_core", "lk_expr_lift_loose_bvars"
      , "lk_expr_instantiate_from", "lk_expr_instantiate_core"
      , "lk_expr_instantiate", "lk_expr_instantiate_rev", "lk_expr_instantiate1"
      , "lk_expr_cheap_beta_reduce" ] := rfl
  rw [hEq]; decide

private theorem lkExprMapInsertAfterRcLiveSpec_mono_ms {SDec : Spec [i64, i64] [i32]}
    (hDecM : SpecMono SDec) {rt pool p key val m Q1 Q2}
    (h : lkExprMapInsertAfterRcLiveSpec SDec rt pool p key val m Q1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMapInsertAfterRcLiveSpec SDec rt pool p key val m Q2 := by
  rcases h with ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R,
    mR, hwf, hcap, hent, hes, hlt, hm1, hmR, hk, hSlots, hOom, hEmp, hUpd⟩
  exact ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
    hwf, hcap, hent, hes, hlt, hm1, hmR, hk, hSlots,
    fun regs' m' hg hm' => himp _ _ (hOom regs' m' hg hm'),
    fun dst hdst regs' m2 hs hg hm2 =>
      lkCps_mono lkIncSpec_mono (hEmp dst hdst regs' m2 hs hg hm2) fun () m3 ⟨R3, hm3, hI2⟩ =>
        ⟨R3, hm3, lkCps_mono lkIncSpec_mono hI2 fun () m4 ⟨R4, hm4, hFin⟩ =>
          ⟨R4, hm4, fun m5 hm5 => himp _ _ (hFin m5 hm5)⟩⟩,
    fun dst hdst regs' m2 hs hkh heq hg hm2 =>
      lkCps_mono lkIncSpec_mono (hUpd dst hdst regs' m2 hs hkh heq hg hm2)
        fun () m3 ⟨R3, hm3, hD⟩ =>
          ⟨R3, hm3, fun m4 hm4 => lkCps_mono hDecM (hD m4 hm4) fun _ m5 hq => himp _ _ hq⟩⟩

private theorem lkExprMapInsertRcLiveSpec_mono_ms {SDec : Spec [i64, i64] [i32]}
    (hDecM : SpecMono SDec) : SpecMono (lkExprMapInsertRcLiveSpec SDec) := by
  rintro ⟨rt, pool, p, key, val, ⟨⟩⟩ m Q1 Q2 _ _ ⟨entries, cap, len, R0, hm0, hbr⟩ himp
  refine ⟨entries, cap, len, R0, hm0, ?_⟩
  by_cases hc0 : cap = 0#64
  · rw [ite_eq_left hc0] at hbr ⊢
    refine lkCps_mono lkExprMapRehashRcSpec_mono hbr fun (ok, ()) m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases hok : ok = 0#64
    · rw [ite_eq_left hok] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right hok] at h1 ⊢; exact lkExprMapInsertAfterRcLiveSpec_mono_ms hDecM h1 himp
  · rw [ite_eq_right hc0] at hbr ⊢
    by_cases hgr : cap.ult ((len + 1#64) * 2#64) = true
    · rw [ite_eq_left hgr] at hbr ⊢
      refine lkCps_mono lkExprMapRehashRcSpec_mono hbr fun (ok, ()) m1 h1 => ?_; dsimp only at h1 ⊢
      by_cases hok : ok = 0#64
      · rw [ite_eq_left hok] at h1 ⊢; exact himp _ _ h1
      · rw [ite_eq_right hok] at h1 ⊢; exact lkExprMapInsertAfterRcLiveSpec_mono_ms hDecM h1 himp
    · rw [ite_eq_right hgr] at hbr ⊢; exact lkExprMapInsertAfterRcLiveSpec_mono_ms hDecM hbr himp

private theorem lkSfEnvFindRtLocalSpec_mono_ms : SpecMono lkSfEnvFindRtLocalSpec := by
  rintro ⟨rt, pool, envP, nm, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfEnvFindRtLocalSpec, lkSfEnvFindLocalSpec] at h ⊢
  by_cases h0 : envP = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨es, cap, R1, hm1, hbr⟩; refine ⟨es, cap, R1, hm1, ?_⟩
    by_cases hne : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hne] at hbr ⊢
      rcases hbr with ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, hQ⟩
      refine ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, ?_⟩
      cases hfl : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat <;> (rw [hfl] at hQ; exact himp _ _ hQ)
    · rw [ite_eq_right hne] at hbr ⊢; exact himp _ _ hbr

private theorem lkTcIsDeltaSpec_mono_ms {SF : Spec [i64, i64, i64, i64] [i64]} (hSF : SpecMono SF) :
    SpecMono (lkTcIsDeltaSpec SF) := by
  rintro ⟨tc, e, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkTcIsDeltaSpec] at h ⊢
  refine lkCps_mono lkExprGetAppFnSpec_mono h fun (f, ()) _ h1 => ?_
  refine lkCps_mono lkObjTagSpec_mono h1 fun (t, ()) _ h2 => ?_; dsimp only at h2 ⊢
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right ht] at h2 ⊢
    rcases h2 with ⟨st, envP, R1, hm1, h3⟩; refine ⟨st, envP, R1, hm1, ?_⟩
    by_cases he : envP = 0#64
    · rw [ite_eq_left he] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right he] at h3 ⊢
      rcases h3 with ⟨rt, pool, R2, hm2, h4⟩; refine ⟨rt, pool, R2, hm2, ?_⟩
      refine lkCps_mono lkCtorGetSpec_mono h4 fun (nm, ()) _ h5 => ?_
      refine lkCps_mono hSF h5 fun (ci, ()) _ h6 => ?_; dsimp only at h6 ⊢
      by_cases hci : ci = 0#64
      · rw [ite_eq_left hci] at h6 ⊢; exact himp _ _ h6
      · rw [ite_eq_right hci] at h6 ⊢
        refine lkCps_mono lkCinfoHasValueSpec_mono h6 fun (hv, ()) _ h7 => ?_; dsimp only at h7 ⊢
        by_cases hhv : hv = 0#32
        · rw [ite_eq_left hhv] at h7 ⊢; exact himp _ _ h7
        · rw [ite_eq_right hhv] at h7 ⊢
          refine lkCps_mono lkCtorGetSpec_mono h7 fun (us, ()) _ h8 => ?_
          refine lkCps_mono lkListLengthSpec_mono h8 fun (ul, ()) _ h9 => ?_
          refine lkCps_mono lkCinfoNumLParamsSpec_mono h9 fun (nl, ()) _ h10 => ?_
          dsimp only at h10 ⊢
          by_cases hne : ul ≠ nl
          · rw [ite_eq_left hne] at h10 ⊢; exact himp _ _ h10
          · rw [ite_eq_right hne] at h10 ⊢; exact himp _ _ h10

private theorem lkExprMapFindRcLiveSpec_mono_ms : SpecMono lkExprMapFindRcLiveSpec := by
  rintro ⟨rt, pool, p, key, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
      hwf, hm0, hmR, hk, hSlots, hQ⟩ himp
  exact ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, ac, R, mR,
    hwf, hm0, hmR, hk, hSlots, fun r regs' m' hg hm' hr => himp _ _ (hQ r regs' m' hg hm' hr)⟩

private theorem lkTcUnfoldCoreLiveSpec_mono_ms {SDelta : Spec [i64, i64] [i64]}
    {SMapFind : Spec [i64, i64, i64, i64] [i64]}
    {SInstLp : Spec [i64, i64, i64, i64, i64] [i64]}
    {SMapIns : Spec [i64, i64, i64, i64, i64] [i32]} {SDec : Spec [i64, i64] [i32]}
    (hDeltaM : SpecMono SDelta) (hMapFindM : SpecMono SMapFind) (hInstLpM : SpecMono SInstLp)
    (hMapInsM : SpecMono SMapIns) (hDecM : SpecMono SDec) :
    SpecMono (lkTcUnfoldCoreLiveSpec SDelta SMapFind SInstLp SMapIns SDec) := by
  rintro ⟨tc, e, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkTcUnfoldCoreLiveSpec] at h ⊢
  refine lkCps_mono lkObjTagSpec_mono h fun (t, ()) _ h1 => ?_; dsimp only at h1 ⊢
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h1 ⊢; exact himp _ _ h1
  · rw [ite_eq_right ht] at h1 ⊢
    refine lkCps_mono hDeltaM h1 fun (ci, ()) _ h2 => ?_; dsimp only at h2 ⊢
    by_cases hci : ci = 0#64
    · rw [ite_eq_left hci] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right hci] at h2 ⊢
      rcases h2 with ⟨st, rt, pool, R, hm, h3⟩; refine ⟨st, rt, pool, R, hm, ?_⟩
      refine lkCps_mono lkCtorGetSpec_mono h3 fun (us, ()) _ h4 => ?_; dsimp only at h4 ⊢
      by_cases hsc : (us &&& 1#64) = 0#64
      · rw [ite_eq_left hsc] at h4 ⊢
        refine lkCps_mono lkTcSyncEnvSpec_mono h4 fun () _ h5 => ?_
        refine lkCps_mono hMapFindM h5 fun (hit, ()) _ h6 => ?_; dsimp only at h6 ⊢
        by_cases h2h : hit = 2#64
        · rw [ite_eq_left h2h] at h6 ⊢
          exact lkCps_mono lkTcSetErrSpec_mono h6 fun () _ hq => himp _ _ hq
        · rw [ite_eq_right h2h] at h6 ⊢
          by_cases hne0 : hit ≠ 0#64
          · rw [ite_eq_left hne0] at h6 ⊢
            exact lkCps_mono lkIncSpec_mono h6 fun () _ hq => himp _ _ hq
          · rw [ite_eq_right hne0] at h6 ⊢
            refine lkCps_mono lkCinfoValueOrNullSpec_mono h6 fun (val, ()) _ h7 => ?_
            refine lkCps_mono (lkCinfoCValFieldSpec_mono 1) h7 fun (lps, ()) _ h8 => ?_
            refine lkCps_mono hInstLpM h8 fun (res, ()) _ h9 => ?_; dsimp only at h9 ⊢
            by_cases hr0 : res = 0#64
            · rw [ite_eq_left hr0] at h9 ⊢
              exact lkCps_mono lkTcSetErrSpec_mono h9 fun () _ hq => himp _ _ hq
            · rw [ite_eq_right hr0] at h9 ⊢
              refine lkCps_mono hMapInsM h9 fun (ins, ()) _ h10 => ?_; dsimp only at h10 ⊢
              by_cases hi2 : ins = 2#32
              · rw [ite_eq_left hi2] at h10 ⊢
                exact lkCps_mono hDecM h10 fun _ _ h11 =>
                  lkCps_mono lkTcSetErrSpec_mono h11 fun () _ hq => himp _ _ hq
              · rw [ite_eq_right hi2] at h10 ⊢; exact himp _ _ h10
      · rw [ite_eq_right hsc] at h4 ⊢
        exact lkCps_mono lkCinfoValueOrNullSpec_mono h4 fun (val, ()) _ h5 =>
          lkCps_mono lkIncSpec_mono h5 fun () _ hq => himp _ _ hq

private theorem lkApplyRevArgsLiveSpec_mono_ms {SMkApp : Spec [i64, i64, i64] [i64]}
    (hMkAppM : SpecMono SMkApp) : SpecMono (lkApplyRevArgsLiveSpec SMkApp) := by
  have hLoop : ∀ rem rt raw cur m Q1 Q2,
      lkApplyRevArgsLiveLoop SMkApp rt raw rem cur Q1 m → (∀ r m', Q1 r m' → Q2 r m') →
      lkApplyRevArgsLiveLoop SMkApp rt raw rem cur Q2 m := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _ h himp; exact himp _ _ h
    | succ r ih =>
      intro rt raw cur m Q1 Q2 ⟨arg, R0, hm0, hInc⟩ himp
      exact ⟨arg, R0, hm0, lkCps_mono lkIncSpec_mono hInc fun () _ hApp =>
        lkCps_mono hMkAppM hApp fun (nxt, ()) _ hbr => by
          dsimp only at hbr ⊢; by_cases h0 : nxt = 0#64
          · rw [ite_eq_left h0] at hbr ⊢; exact himp _ _ hbr
          · rw [ite_eq_right h0] at hbr ⊢; exact ih _ _ _ _ _ _ hbr himp⟩
  rintro ⟨rt, f, data, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hlt, hL⟩ himp
  exact ⟨hlt, hLoop sz.toNat rt data f m Q1 Q2 hL himp⟩

private theorem sfTcTotalTermAlgExtSpecs_tableImplRoInd (ro : RoState) (Ψ : CodeSpecEnv) :
    TableImplRoInd ro (sfTcTotalTermCompiledEnv Ψ) Ψ
      sfTcTotalTermAlgExtFns sfTcTotalTermAlgExtSpecs := by
  let Γ := sfTcTotalTermCompiledEnv Ψ
  have hLFull : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfFullCompiledTcEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLAsm : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfAssemblyCoreCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLFull (sfAssemblyCore_lift_full h)
  have hLLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfLowerCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLAsm (fun xs m Q X hs => Or.inl (Or.inl (h xs m Q X hs)))
  have hLCore : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inl (h xs m Q X hs))))
  have hLTc : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkTcStateFullCertEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs)))
  have hLExLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLAlgE : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgExprExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h => hLFull (sfAlgExpr_lift_full (fun xs m Q X hs => Or.inr (h xs m Q X hs)))
  have hLAlgX : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfTcTotalTermAlgExtSpecs).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  -- Core/TC/Lower/AlgExpr/Self table satisfaction
  have hsatUniv : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup_ms
  obtain ⟨hsatCore, _⟩ := sat_append_split_ms hsatUniv
  obtain ⟨hc3, _⟩ := sat_append_split_ms hsatCore
  obtain ⟨hc2, _⟩ := sat_append_split_ms hc3
  obtain ⟨hc1, _⟩ := sat_append_split_ms hc2
  obtain ⟨hsatBase, hsatHm⟩ := sat_append_split_ms hc1
  obtain ⟨hb3, _⟩ := sat_append_split_ms hsatBase
  obtain ⟨hb2, hsatExpr⟩ := sat_append_split_ms hb3
  obtain ⟨hb1, hsatNmLv⟩ := sat_append_split_ms hb2
  obtain ⟨hsatMh, hsatLo⟩ := sat_append_split_ms hb1
  have hsatTc : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self lkTcStateFullCertSpecs_nodup_ms
  obtain ⟨ht0, _⟩ := sat_append_split_ms hsatTc
  obtain ⟨ht1, _⟩ := sat_append_split_ms ht0
  obtain ⟨ht2, _⟩ := sat_append_split_ms ht1
  obtain ⟨hsatEnv, hsatLctx⟩ := sat_append_split_ms ht2
  obtain ⟨he0, _⟩ := sat_append_split_ms hsatEnv
  obtain ⟨he1, _⟩ := sat_append_split_ms he0
  obtain ⟨he2, _⟩ := sat_append_split_ms he1
  obtain ⟨he3, hsatDecl⟩ := sat_append_split_ms he2
  obtain ⟨_, hsatEnvRt⟩ := sat_append_split_ms he3
  have hsatExLow : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_ms Ψ)
  have hsatAlgE : (Env.ofTable sfAlgExprExtraSpecs).Sat sfAlgExprExtraSpecs :=
    Env.Sat.ofTable_self sfAlgExprExtraSpecs_nodup_ms
  have hsatSelf : (Env.ofTable sfTcTotalTermAlgExtSpecs).Sat sfTcTotalTermAlgExtSpecs :=
    Env.Sat.ofTable_self sfTcTotalTermAlgExtSpecs_nodup
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hEx := sfAssemblyCore_extraCompiledSpecs Ψ
  have hW := sfAssemblyCore_whnfRecCompiledSpecs Ψ
  -- Callees from Core / MultiHeap / LeanObj / Expr / HashMap
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hLCore (has_of_sat_mem_ms hsatMh (by mem_spec_ms multiHeapSpecs))
  have hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec :=
    hLCore (has_of_sat_mem_ms hsatMh (by mem_spec_ms multiHeapSpecs))
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec :=
    hLCore (has_of_sat_mem_ms hsatMh (by mem_spec_ms multiHeapSpecs))
  have hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec :=
    hLCore (has_of_sat_mem_ms hsatLo (by mem_spec_ms lkCoreLeanObjSpecs))
  have hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec :=
    hLCore (has_of_sat_mem_ms hsatLo (by mem_spec_ms lkCoreLeanObjSpecs))
  have hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec :=
    hLCore (has_of_sat_mem_ms hsatExpr (by mem_spec_ms lkCoreExprReplaceSpecs))
  have hHasP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec :=
    hLCore (has_of_sat_mem_ms hsatNmLv (by mem_spec_ms lkCoreNameLevelSpecs))
  have hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec :=
    hLCore (has_of_sat_mem_ms hsatExpr (by mem_spec_ms lkCoreExprReplaceSpecs))
  have hHasLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec :=
    hLCore (has_of_sat_mem_ms hsatExpr (by mem_spec_ms lkCoreExprReplaceSpecs))
  have hHasEM : Γ.Has "lk_expr_has_expr_mvar" lkExprHasExprMVarSpec :=
    hLCore (has_of_sat_mem_ms hsatExpr (by mem_spec_ms lkCoreExprReplaceSpecs))
  have hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec :=
    hLCore (has_of_sat_mem_ms hsatExpr (by mem_spec_ms lkCoreExprReplaceSpecs))
  have hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec :=
    hLCore (has_of_sat_mem_ms hsatExpr (by mem_spec_ms lkCoreExprReplaceSpecs))
  have hPsetInit : Γ.Has "lk_pset_init" Runtime.ProofsContainers.lkPsetInitSpec :=
    hLCore (has_of_sat_mem_ms hsatHm (by mem_spec_ms lkCoreHashMapSpecs))
  have hPsetIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec :=
    hLCore (has_of_sat_mem_ms hsatHm (by mem_spec_ms lkCoreHashMapSpecs))
  have hPsetDest : Γ.Has "lk_pset_destroy" Runtime.ProofsContainers.lkPsetDestroySpec :=
    hLCore (has_of_sat_mem_ms hsatHm (by mem_spec_ms lkCoreHashMapSpecs))
  -- Callees from TC / Lower / AlgExpr
  have hFind : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec :=
    hLExLow (has_of_sat_mem_ms hsatExLow (by mem_spec_ms sfLowerExtraSpecs))
  have hCinfoVal : Γ.Has "lk_cinfo_value_or_null" lkCinfoValueOrNullSpec :=
    hLTc (has_of_sat_mem_ms hsatDecl (by mem_spec_ms lkEnvDeclFullSpecs))
  have hCinfoLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1) :=
    hLTc (has_of_sat_mem_ms hsatDecl (by mem_spec_ms lkEnvDeclFullSpecs))
  have hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec :=
    hLTc (has_of_sat_mem_ms hsatEnvRt (by mem_spec_ms lkEnvRuntimeSpecs))
  have hCons : Γ.Has "lk_list_cons" lkListConsExtSpec :=
    hLExLow (has_of_sat_mem_ms hsatExLow (by mem_spec_ms sfLowerExtraSpecs))
  have hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec :=
    hLExLow (has_of_sat_mem_ms hsatExLow (by mem_spec_ms sfLowerExtraSpecs))
  have hRevApp : Γ.Has "lk_apply_rev_args" (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) :=
    hLExLow (has_of_sat_mem_ms hsatExLow (by mem_spec_ms sfLowerExtraSpecs))
  have hShift : Γ.Has "lk_expr_shift_loose_bvars_core" lkExprShiftLooseBVarsCoreRcSpec :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarExtSpec :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hMkLam : Γ.Has "lk_expr_mk_lam" (lkExprMkBinderExtSpec 6 29#32) :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hMkFor : Γ.Has "lk_expr_mk_forall" (lkExprMkBinderExtSpec 7 31#32) :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hMkLet : Γ.Has "lk_expr_mk_let" lkExprMkLetExtSpec :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxRcSpec :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxRcSpec :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32) :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32) :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  have hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec :=
    hLAlgE (has_of_sat_mem_ms hsatAlgE (by mem_spec_ms sfAlgExprExtraSpecs))
  -- Self-table callees
  have hLow : Γ.Has "lk_expr_lower_loose_bvars" lkExprLowerLooseBVarsRcSpec :=
    hLAlgX (has_of_sat_mem_ms hsatSelf (by mem_spec_ms sfTcTotalTermAlgExtSpecs))
  have hHasBVar : Γ.Has "lk_expr_has_loose_bvar" lkExprHasLooseBVarHeapSpec :=
    hLAlgX (has_of_sat_mem_ms hsatSelf (by mem_spec_ms sfTcTotalTermAlgExtSpecs))
  have hAbs : Γ.Has "lk_expr_abstract" lkExprAbstractRcSpec :=
    hLAlgX (has_of_sat_mem_ms hsatSelf (by mem_spec_ms sfTcTotalTermAlgExtSpecs))
  have hLkP : Γ.Has "lk_level_lookup_param" lkLevelLookupParamMsSpec :=
    hLAlgX (has_of_sat_mem_ms hsatSelf (by mem_spec_ms sfTcTotalTermAlgExtSpecs))
  have hLvInst : Γ.Has "lk_level_instantiate" lkLevelInstantiateMsSpec :=
    hLAlgX (has_of_sat_mem_ms hsatSelf (by mem_spec_ms sfTcTotalTermAlgExtSpecs))
  have hLLInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiateMsSpec :=
    hLAlgX (has_of_sat_mem_ms hsatSelf (by mem_spec_ms sfTcTotalTermAlgExtSpecs))
  have hInstLp : Γ.Has "lk_expr_instantiate_lparams" lkExprInstantiateLParamsMsSpec :=
    hLAlgX (has_of_sat_mem_ms hsatSelf (by mem_spec_ms sfTcTotalTermAlgExtSpecs))
  have hBind : Γ.Has "lk_lctx_mk_binding" sfMsMkBindingSpec :=
    hLAlgX (has_of_sat_mem_ms hsatSelf (by mem_spec_ms sfTcTotalTermAlgExtSpecs))
  have hUCore : Γ.Has "lk_tc_unfold_definition_core" sfMsUnfoldCoreSpec :=
    hLAlgX (has_of_sat_mem_ms hsatSelf (by mem_spec_ms sfTcTotalTermAlgExtSpecs))
  have hDecM : SpecMono lkDecExtCoreSpec := fun _ _ _ _ _ _ h hi => lkDecExtCoreSpec_mono h hi
  have hMkAppM : SpecMono lkExprMkAppExtSpec := fun _ _ _ _ _ _ h hi => lkExprMkAppExtSpec_mono h hi
  have hDeltaM : SpecMono (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) :=
    lkTcIsDeltaSpec_mono_ms lkSfEnvFindRtLocalSpec_mono_ms
  have hUCoreM : SpecMono sfMsUnfoldCoreSpec :=
    lkTcUnfoldCoreLiveSpec_mono_ms hDeltaM lkExprMapFindRcLiveSpec_mono_ms
      lkExprInstantiateLParamsMsSpec_mono (lkExprMapInsertRcLiveSpec_mono_ms hDecM) hDecM
  have wpRow : ∀ {f : Fn} {S : Spec f.as f.rs},
      (∀ xs m Q X, S xs m Q X → Func.wp Γ f.body xs m Q X) →
      (f.name = f.name ∧ ∃ (has : f.as = f.as) (hrs : f.rs = f.rs),
        ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) :=
    fun h => ⟨rfl, rfl, rfl, fun xs m Q X hs => func_wp_to_wpRoInd (h xs m Q X hs)⟩
  dsimp only [TableImplRoInd, sfTcTotalTermAlgExtFns, sfTcTotalTermAlgExtSpecs, SpecEntry.eff]
  refine ⟨wpRow (lk_nat_size_in_bytes_le_wp Γ),
    wpRow (lk_expr_lower_loose_bvars_rc_wp Γ hShift),
    wpRow (lk_expr_has_loose_bvar_heap_wp Γ hMalloc hRealloc hFree (hLAsm hC.hRtCore.tag_has)
      (hLAsm hC.hRtCore.ctorGet_has) hBvr hUnsh hPsetInit hPsetIns hPsetDest),
    wpRow (lk_expr_abstract_rc_wp Γ hMalloc hRealloc hFree (hLAsm hC.hRtCore.box_has)
      (hLAsm hC.hRtCore.tag_has) (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hDecExt)
      (hLAsm hC.hRtCore.ctorGet_has) hNEq (hLAsm hC.hRtCore.hasFvar_has) hHasEM hBvr hMkBVar hUnsh
      hRepInit hRepLk hRepIns hRepDes hUpdApp hUpdLam hUpdFor hUpdLet hUpdMd hUpdProj),
    wpRow (lk_level_lookup_param_ms_wp Γ (hLAsm hC.hRtCore.ctorGet_has) hNEq),
    wpRow (lk_level_instantiate_ms_wp Γ hMalloc hRealloc hFree (hLAsm hC.hRtCore.tag_has)
      (hLAsm hC.hRtCore.ctorGet_has) (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hDecExt) hHasP hLkP
      (hLAsm hC.hLvlMkSuccExt) hMkMax hMkIMax),
    wpRow (lk_level_list_instantiate_ms_wp Γ hMalloc hFree (hLAsm hC.hRtCore.ctorGet_has)
      (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hDecExt) hCons hLvInst),
    wpRow (lk_expr_instantiate_lparams_ms_wp Γ hMalloc hRealloc hFree (hLAsm hC.hRtCore.tag_has)
      (hLAsm hC.hRtCore.ctorGet_has) (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hDecExt) hHasLP hUnsh
      hRepInit hRepLk hRepIns hRepDes hLvInst hLLInst (hLAsm hC.hMkSortExt) hMkConst hUpdApp
      hUpdLam hUpdFor hUpdLet hUpdMd hUpdProj),
    wpRow (lk_lctx_mk_binding_ext_wp Γ lkExprAbstractRcSpec_mono lkExprHasLooseBVarHeapSpec_mono
      lkExprLowerLooseBVarsRcSpec_mono (hLAsm hEx.has_validateFvars) hAbs hIsSc
      (hLAsm hC.hRtCore.tag_has) (hLAsm hC.hRtCore.ctorGet_has) hGetU8 hFind hHasBVar hLow
      (hLAsm hC.hRtCore.inc_has) (hLAsm hC.hDecExt) hMkLet hMkLam hMkFor),
    wpRow (lk_lctx_mk_pi_ext_wp Γ lkExprAbstractRcSpec_mono lkExprHasLooseBVarHeapSpec_mono
      lkExprLowerLooseBVarsRcSpec_mono hBind),
    wpRow (lk_lctx_mk_lambda_ext_wp Γ lkExprAbstractRcSpec_mono lkExprHasLooseBVarHeapSpec_mono
      lkExprLowerLooseBVarsRcSpec_mono hBind),
    wpRow (lk_tc_unfold_definition_core_live_wp Γ _ hDeltaM _ lkExprMapFindRcLiveSpec_mono_ms _
      lkExprInstantiateLParamsMsSpec_mono _ (lkExprMapInsertRcLiveSpec_mono_ms hDecM) _ hDecM
      (hLAsm hC.hRtCore.tag_has) (hLAsm hEx.has_isDelta) (hLAsm hC.hRtCore.ctorGet_has)
      (hLAsm hC.hLower.hSyncEnv) (hLAsm hC.hMapFindRc) (hLAsm hC.hLower.hSetErr)
      (hLAsm hC.hRtCore.inc_has) hCinfoVal hCinfoLps hInstLp (hLAsm hC.hMapInsRc)
      (hLAsm hC.hDecExt)),
    wpRow (lk_tc_unfold_definition_live_wp Γ _ hUCoreM _ hDecM _
      (lkApplyRevArgsLiveSpec_mono_ms hMkAppM) (hLAsm hC.hRtCore.tag_has)
      (hLAsm hC.hRtCore.getAppFn_has) hUCore (hLAsm hC.hRtCore.exprGetAppNumArgs_has)
      (hLAsm hW.has_u64VecAlloc) (hLAsm hW.has_u64VecFillRev) (hLAsm hC.hLower.hSetErr)
      (hLAsm hW.has_u64VecFree) (hLAsm hC.hDecExt) hRevApp), trivial⟩

public section

/-- **Closed Zero-Mock Compiled Soundness (`sfTcTotalTermCompiledEnv_sound`)**:
EVERY call accepted by `sfTcTotalTermCompiledEnv Ψ` is implemented by a real compiled C0 function
`f ∈ sfFullCompiledTcMod.fns` (`614` unique fns, `0` mocks, `0` externs, `0` exits!). -/
theorem sfTcTotalTermCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfTcTotalTermCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfFullCompiledTcMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfTcTotalTermCompiledEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hFull | hExt
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfFullCompiledTcEnv_sound ro Ψ hΨM nm as bs xs m Q X hFull
    exact ⟨f, hf, hfn, has, hrs, wpRoInd_env_lift_ms (fun _ _ _ _ _ _ _ hg => Or.inl hg) hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      envOfTable_impl_sound_ms (sfTcTotalTermAlgExtSpecs_tableImplRoInd ro Ψ) nm as bs xs m Q X hExt
    exact ⟨f, sfTcTotalTermAlgExtFns_sub_mod f hf, hfn, has, hrs, hwp⟩

/-- Zero-shadowing `EnvSub`: `sfTcTotalTermCompiledEnv Ψ` embeds UNSHADOWED into
`sfTcTotalTermFullEnv Ψ`! -/
theorem sfTcTotalTermCompiled_envSub_full (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    EnvSub (sfTcTotalTermCompiledEnv Ψ) (sfTcTotalTermFullEnv Ψ) := by
  intro f as bs xs m Q X h
  obtain ⟨fn, hfn, hfnEq, _⟩ := sfTcTotalTermCompiledEnv_sound ro Ψ hΨM f as bs xs m Q X h
  have hnot : f ∉ lkTcFullRecMod.fns.map Fn.name :=
    hfnEq ▸ sfFullCompiledTcEnv_disjoint_fullRec fn hfn
  exact (Env.override_neg hnot).mpr h

/-- Zero-shadowing `EnvSub`: cyclic `lkTcFullRecMod` embeds directly into
`sfTcTotalTermFullEnv Ψ`! -/
theorem sfTcTotalTermRec_envSub_full (Ψ : CodeSpecEnv) :
    EnvSub
      (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (sfTcTotalTermCompiledEnv Ψ))
        (sfTcTotalTermCompiledEnv Ψ))
      (sfTcTotalTermFullEnv Ψ) := by
  intro nm as bs xs m Q X h
  by_cases hmem : nm ∈ lkTcFullRecMod.fns.map Fn.name
  · exact (Env.override_pos hmem).mpr h
  · rcases h with ⟨hsig, _⟩ | ⟨hsig, hExt⟩
    · obtain ⟨f, hf, hsigEq⟩ := List.mem_map.mp hsig
      have hfn : f.name = nm := congrArg Prod.fst hsigEq
      exact absurd (hfn ▸ List.mem_map_of_mem hf) hmem
    · exact (Env.override_neg hmem).mpr hExt

/-- **Closed Zero-Mock `102 + 614`-Unique-Fn Soundness (`sfTcTotalTermFullEnv_sound`)**:
EVERY call accepted by `sfTcTotalTermFullEnv Ψ` is implemented by a real compiled function
`f ∈ lkTcFullRecMod.fns ++ sfFullCompiledTcMod.fns` (`0` mocks, `0` externs, `0` exits!). -/
theorem sfTcTotalTermFullEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfTcTotalTermFullEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ lkTcFullRecMod.fns ++ sfFullCompiledTcMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfTcTotalTermFullEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  by_cases hmem : nm ∈ lkTcFullRecMod.fns.map Fn.name
  · have hRec := (Env.override_pos hmem).mp h
    rcases hRec with ⟨hsig, k, hk⟩ | ⟨hsig, _⟩
    · obtain ⟨f, hf, hsigEq⟩ := List.mem_map.mp hsig
      have hfn : f.name = nm := congrArg Prod.fst hsigEq
      have has : f.as = as := congrArg (fun t => t.2.1) hsigEq
      have hrs : f.rs = bs := congrArg (fun t => t.2.2) hsigEq
      subst hfn; subst has; subst hrs
      have hwp := lkTcFullRecMod_sound_rec (sfTcTotalTermCompiledEnv Ψ) f hf xs m Q X
        (Or.inl ⟨hsig, k, hk⟩)
      exact ⟨f, List.mem_append_left _ hf, rfl, rfl, rfl,
        func_wp_to_wpRoInd (wp_env_mono (sfTcTotalTermRec_envSub_full Ψ) _ m hwp)⟩
    · obtain ⟨ex, hex, hsigEq⟩ := List.mem_map.mp hsig
      have hExNm : ex.name = nm := congrArg Prod.fst hsigEq
      exact absurd (hExNm.symm ▸ hmem) (lkTcFullRecExterns_no_internal ex hex)
  · have hComp := (Env.override_neg hmem).mp h
    obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfTcTotalTermCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hComp
    exact ⟨f, List.mem_append_right _ hf, hfn, has, hrs,
      wpRoInd_env_lift_ms (sfTcTotalTermCompiled_envSub_full ro Ψ hΨM) hwp⟩

/-- **Master Closed Zero-Mock `725`-Fn Soundness (`sfTcTotalTermClosedEnv_sound`)**:
EVERY call accepted by `sfTcTotalTermClosedEnv ro Ψ` is implemented by a real compiled C0 function
`f ∈ sfMasterTcCbMod.fns` (`725` unique real C0 fns: `9` callback wrappers + `102` cyclic
`lkTcFullRecMod` + `614` unique `sfFullCompiledTcMod`, `0` mocks, `0` externs, `0` exits!). -/
theorem sfTcTotalTermClosedEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfTcTotalTermClosedEnv ro Ψ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfTcTotalTermClosedEnv ro Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hFull | hMaster
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfTcTotalTermFullEnv_sound ro Ψ hΨM nm as bs xs m Q X hFull
    have hfM : f ∈ sfMasterTcCbMod.fns := by
      dsimp only [sfMasterTcCbMod]
      rcases List.mem_append.mp hf with hRec | hComp
      · exact List.mem_append_left _ (List.mem_append_right _ hRec)
      · exact List.mem_append_right _ hComp
    exact ⟨f, hfM, hfn, has, hrs, wpRoInd_env_lift_ms (fun _ _ _ _ _ _ _ hg => Or.inl hg) hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfMasterTcCbEnv_sound ro Ψ hΨM nm as bs xs m Q X hMaster
    exact ⟨f, hf, hfn, has, hrs, wpRoInd_env_lift_ms (fun _ _ _ _ _ _ _ hg => Or.inr hg) hwp⟩

/-- Lift any compiled `sfFullCompiledTcEnv Ψ` spec into `sfTcTotalTermCompiledEnv Ψ`. -/
theorem sfMs_lift_full {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (sfFullCompiledTcEnv Ψ).Has nm S) : (sfTcTotalTermCompiledEnv Ψ).Has nm S :=
  fun xs m Q X hs => Or.inl (h xs m Q X hs)

/-- Lift any `sfAssemblyCoreCompiledEnv Ψ` spec into `sfTcTotalTermCompiledEnv Ψ`. -/
theorem sfMs_lift_asm {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (sfAssemblyCoreCompiledEnv Ψ).Has nm S) : (sfTcTotalTermCompiledEnv Ψ).Has nm S :=
  sfMs_lift_full (sfAssemblyCore_lift_full h)

/-- Direct `.Has` extraction for the upgraded exact-RC `AlgExt` targets on
`sfTcTotalTermCompiledEnv Ψ`! -/
theorem sfMs_has_algExt (Ψ : CodeSpecEnv) :
    (sfTcTotalTermCompiledEnv Ψ).Has "lk_nat_size_in_bytes" lkNatSizeInBytesLeSpec ∧
    (sfTcTotalTermCompiledEnv Ψ).Has "lk_expr_instantiate_lparams" lkExprInstantiateLParamsMsSpec ∧
    (sfTcTotalTermCompiledEnv Ψ).Has "lk_lctx_mk_pi" sfMsMkPiSpec ∧
    (sfTcTotalTermCompiledEnv Ψ).Has "lk_lctx_mk_lambda" sfMsMkLambdaSpec ∧
    (sfTcTotalTermCompiledEnv Ψ).Has "lk_tc_unfold_definition" sfMsUnfoldDefSpec := by
  have hSat : (Env.ofTable sfTcTotalTermAlgExtSpecs).Sat sfTcTotalTermAlgExtSpecs :=
    Env.Sat.ofTable_self sfTcTotalTermAlgExtSpecs_nodup
  have lift : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfTcTotalTermAlgExtSpecs).Has nm S → (sfTcTotalTermCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  exact
    ⟨lift (has_of_sat_mem_ms hSat (by mem_spec_ms sfTcTotalTermAlgExtSpecs)),
     lift (has_of_sat_mem_ms hSat (by mem_spec_ms sfTcTotalTermAlgExtSpecs)),
     lift (has_of_sat_mem_ms hSat (by mem_spec_ms sfTcTotalTermAlgExtSpecs)),
     lift (has_of_sat_mem_ms hSat (by mem_spec_ms sfTcTotalTermAlgExtSpecs)),
     lift (has_of_sat_mem_ms hSat (by mem_spec_ms sfTcTotalTermAlgExtSpecs))⟩

/-! ## 2. Reusable `SfTcMemSafeInvAt` Unpack / Repack / RC / MultiHeap Combinators -/

/-- Exact combined RC multiset tracked inside `SfTcMemSafeBodyAt`. -/
@[expose] def msLocRc (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
    (ngPfx : BitVec 64) : BitVec 64 → Nat :=
  fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p + diagRc dyn p

/-- Non-heap memory footprint framed alongside `LkTwoZoneExtInv` in `SfTcMemSafeBodyAt`. -/
@[expose] def msRestMem (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) (H : LkHeapMap)
    (dyn : SfTcDyn) (cs : SfTcCaches) (ngPfx ngIdx : BitVec 64) (F : Mem 64 → Prop) :
    Mem 64 → Prop :=
  lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool
    cfg.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
    dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
  cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
  cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
  cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
  lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
  SfMemSafeHooksMem cfg Ψ ⋆ F

theorem ms_extFramed {cfg Ψ H A F dyn cs R_pin ngPfx ngIdx}
    (hFr : LkExtFramed A F) (hcs : SfMemSafeCachesWf H R_pin cs) :
    LkExtFramed (allocMapUnion cs.bufLive A) (msRestMem cfg Ψ H dyn cs ngPfx ngIdx F) := by
  intro q c hq m hm
  unfold allocMapUnion at hq
  cases hcb : cs.bufLive q with
  | some c1 =>
    rw [hcb] at hq; cases hq
    exact sep_mem_of_left (by unfold msRestMem at hm; fperm hm : (cs.mem cfg.st ⋆ _) m)
      (sfMemSafeCachesWf_extFramed hcs q c hcb)
  | none =>
    rw [hcb] at hq
    exact sep_mem_of_left (by unfold msRestMem at hm; fperm hm : (F ⋆ _) m) (hFr q c hq)

theorem ms_to_liveHeapInv {cfg Ψ H R A F d k m}
    (hm : SfTcMemSafeInvAt cfg Ψ H R A F d k m) : LkLiveHeapInv cfg.rt H m := by
  rcases hm with ⟨_, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, _, _, _, _, _, _, hcsSz, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hmem⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hmem) hcsSz

theorem ms_to_algRc {cfg : SfTcMemSafeCfg} {H : LkHeapMap} {R R_loc : BitVec 64 → Nat}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hmd : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ cfg.M ∧ LkExprEmptyMData e)
    (hmpz : LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hrc : LkRcInv H (fun p => R_loc p + rcFull cfg.R_env R p))
    (hLive : ∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env R q) p → LkLiveObjAtH H p) :
    LkAlgRcState cfg.M H (fun p => R_loc p + rcFull cfg.R_env R p) :=
  ⟨hwf, hnd, ⟨hmpzB, hnd, hmd⟩, hmpz, hmpzB, hcs, hrc, hLive⟩

theorem ms_reach_of_rcReachMs {cfg : SfTcMemSafeCfg} {H : LkHeapMap} {R_loc R : BitVec 64 → Nat}
    {p : BitVec 64} (hp : RcReachMs cfg.R_env R H p) :
    HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) p :=
  heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega) p hp

theorem ms_msStep_of_totLeOn {cfg : SfTcMemSafeCfg} {H H' : LkHeapMap} {R_loc R : BitVec 64 → Nat}
    (hle : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))) H H') :
    MsStep cfg.R_env R H H' :=
  hle.anti (heapReach_mono_root fun q hq => by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)

/-- Core repack combinator: lifts ANY `LkAlgRcState` + `LkHeapLeOn` step on
`R_tot := msLocRc dyn cs R_pin ngPfx + rcFull cfg.R_env R` back into `SfTcMemSafeInvAt`! -/
theorem ms_repack_algRc {cfg : SfTcMemSafeCfg} {Ψ H H' R R' A F d k m'}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName} {lctxNodes : List (BitVec 64)}
    (hFr : LkExtFramed A F) (hdisj : ∀ p, cs.bufLive p = none ∨ A p = none)
    (hnd0 : LkHeapNoDanglingH H)
    (hLive0 : ∀ p, rcSupp (fun q => msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q) p →
      LkLiveObjAtH H p)
    (hcs0 : SfMemSafeCachesWf H R_pin cs) (hfl : dyn.fl.toNat ≤ k)
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hlen : lctxNodes.length = d) (hch0 : LiveLctxChainMemSafe H lctxNodes dyn.head)
    (hlp0 : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H (rcSupp cfg.R_env) dyn.lpP)))
    (hng0 : LiveNameIn H ngPfx pfxNm) (hngIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hle : LkHeapLeOn
      (HeapReach H (rcSupp (fun q => msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q))) H H')
    (hSt' : LkAlgRcState cfg.M H' (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R' p))
    (hm' : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H dyn cs ngPfx ngIdx F) m') :
    SfTcMemSafeInvAt cfg Ψ H' R' A F d k m' := by
  let R_loc := msLocRc dyn cs R_pin ngPfx
  let S := HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))
  have hcl : HeapClosed H S := heapClosed_reach H _
  have hleCS : LkHeapLeOn (HeapReach H (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p))) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_loc, msLocRc] at hq ⊢; omega)
  have hLiveCS : ∀ q, rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p) q → LkLiveObjAtH H q :=
    fun q hq => hLive0 q (by unfold rcSupp at hq ⊢; dsimp only [msLocRc] at hq ⊢; omega)
  have hcs' : SfMemSafeCachesWf H' R_pin cs := sfMemSafeCachesWf_mono_on hnd0 hLiveCS hleCS hcs0
  have hch' : LiveLctxChainMemSafe H' lctxNodes dyn.head :=
    liveLctxChainMemSafe_mono_on hle hcl
      (TwoZoneReach.root (by
        unfold rcSupp; simp only [msLocRc, rcUnit, ↓reduceIte]; omega)) hch0
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [rcFull] at hq ⊢; omega)
  have hLiveEnv : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H q := fun q hq =>
    hLive0 q (by unfold rcSupp at hq ⊢; dsimp only [rcFull] at hq ⊢; omega)
  have hfpEnv : LiveFootprint H (HeapReach H (rcSupp cfg.R_env)) :=
    liveFootprint_reach hnd0 hLiveEnv
  have hlp' : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H' dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp cfg.R_env) dyn.lpP)) := by
    rcases hlp0 with h0 | ⟨lps, hlps, h1 | hR⟩
    · exact Or.inl h0
    · refine Or.inr ⟨lps, ?_, Or.inl h1⟩
      cases lps with
      | nil => exact hlps
      | cons _ _ =>
        rcases hlps with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact Or.inr ⟨lps, liveLpsIn_mono_on hleEnv hfpEnv.1 hR hlps,
        Or.inr (heapReach_of_heapLeOn ⟨hfpEnv.2, hfpEnv.1⟩ hleEnv
          (fun _ h => TwoZoneReach.root h) _ hR)⟩
  have hng' : LiveNameIn H' ngPfx pfxNm := liveNameIn_mono_on hle hcl
    (TwoZoneReach.root (by
      unfold rcSupp; simp only [msLocRc, rcUnit, ↓reduceIte]; omega)) hng0
  have hdLive : ∀ x, (∀ q, rcUnitOpt x q ≤ diagRc dyn q) → LkLiveObjAtH H' x := fun x hleX => by
    by_cases hx0 : x = 0#64
    · exact Or.inl hx0
    · exact hSt'.2.2.2.2.2.2.2 x (by
        unfold rcSupp; dsimp only [msLocRc]; have hx1 := hleX x
        unfold rcUnitOpt rcUnit at hx1; rw [ite_eq_right hx0, ite_eq_left rfl] at hx1; omega)
  have hmem' : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H' dyn cs ngPfx ngIdx F) m' := by
    unfold msRestMem at hm' ⊢
    have hEnv' := sep_mono (P := lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv)
      (fun _ he => lkEnvLiveMemVerCov_mono_on hnd0 hLiveEnv hleEnv he) (by fperm hm')
    fperm hEnv'
  exact ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, lctxNodes, hdisj,
    hSt'.1, hSt'.2.1, hSt'.2.2.1.2.2, hSt'.2.2.2.1, hSt'.2.2.2.2.1, hSt'.2.2.2.2.2.1,
    hSt'.2.2.2.2.2.2.1, hSt'.2.2.2.2.2.2.2, hcs', hfl, herr0,
    hdLive dyn.d1 (fun q => by unfold diagRc; omega),
    hdLive dyn.d2 (fun q => by unfold diagRc; omega),
    hdLive dyn.dn (fun q => by unfold diagRc; omega),
    hlen, hch', hlp', hng', hngIdx, by unfold msRestMem at hmem'; fperm hmem'⟩

theorem ms_lk_inc_spec {cfg Ψ H R A F d k o m} {Q : Post []} {X : XPost}
    (hm : SfTcMemSafeInvAt cfg Ψ H R A F d k m) (ho : LkLiveObjAtH H o)
    (hQ : ∀ m', LkHeapExt H (H.incAtN o 1) →
      SfTcMemSafeInvAt cfg Ψ (H.incAtN o 1) (rcAdd1 R o) A F d k m' → Q () m') :
    lkIncSpec (o, ()) m Q X := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, lctxNodes, hdisj, hwf, hnd, hmd,
    hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
    hmem⟩
  have hSt := ms_to_algRc (cfg := cfg) hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hmUnp : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H dyn cs ngPfx ngIdx F) m := by unfold msRestMem; fperm hmem
  refine lkAlgRc_inc hSt ho hmUnp fun m' hle hSt' hm' => ?_
  have hEqR : rcAdd1 (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R p) o =
      fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env (rcAdd1 R o) p := by
    funext p; by_cases hpo : p = o <;> simp only [rcAdd1, rcFull, hpo, ↓reduceIte] <;> omega
  exact hQ m' (lkHeapExt_of_incAtN H o)
    (ms_repack_algRc hFr hdisj hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
      hle.to_on (hEqR ▸ hSt') hm')

theorem ms_lk_dec_spec {cfg Ψ H R A F d k o m} {Q : Post [i32]} {X : XPost}
    (hm : SfTcMemSafeInvAt cfg Ψ H (rcAdd1 R o) A F d k m)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAt cfg Ψ H' R A F d k m' → Q (r, ()) m') :
    lkDecExtCoreSpec (cfg.rt, o, ()) m Q X := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, lctxNodes, hdisj, hwf, hnd, hmd,
    hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
    hmem⟩
  have hSt0 := ms_to_algRc (cfg := cfg) hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hEqR : (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env (rcAdd1 R o) p) =
      rcAdd1 (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R p) o := by
    funext p; by_cases hpo : p = o <;> simp only [rcAdd1, rcFull, hpo, ↓reduceIte] <;> omega
  have hLiveSub : ∀ p, rcSupp (fun q => msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q) p →
      LkLiveObjAtH H p := fun p hp =>
    hLive p (by
      simp only [rcSupp, msLocRc, rcFull] at hp ⊢
      have := rc_le_add1 R o p; omega)
  have hmUnp : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H dyn cs ngPfx ngIdx F) m := by unfold msRestMem; fperm hmem
  refine lkAlgRc_dec (ms_extFramed hFr hcsWf) (hEqR ▸ hSt0) hmUnp
    fun r H' m' hle hSt' hm' =>
    hQ r H' m' (ms_msStep_of_totLeOn hle)
      (ms_repack_algRc hFr hdisj hnd hLiveSub hcsWf hfl herr0 hlen hch hlp hng hngIdx hle hSt' hm')

theorem ms_split_multiHeap {cfg : SfTcMemSafeCfg} {Ψ H R A F d k m}
    (hm : SfTcMemSafeInvAt cfg Ψ H R A F d k m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (addrs : List (BitVec 64))
      (mR : Mem 64) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
      (∀ p o, H p = some o → o.pay.Wf o.hdr o.cap) ∧ LkHeapTcWf cfg.M H ∧
      (MultiHeapInv cfg.rt regs live ⋆ Eq mR) m ∧
      (lkHeapObjsMem H addrs ⋆ F0) mR ∧
      (∀ regs' m', (MultiHeapInv cfg.rt regs' live ⋆ Eq mR) m' →
        SfTcMemSafeInvAt cfg Ψ H R A F d k m') := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, lctxNodes, hdisj, hwf, hnd, hmd,
    hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
    hmem⟩
  have h1 : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H dyn cs ngPfx ngIdx F) m := by unfold msRestMem; fperm hmem
  rcases sep_pure_l.mp h1 with ⟨_, h1'⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm h1' :
    (LkZoneCoreInv cfg.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ msRestMem cfg Ψ H dyn cs ngPfx ngIdx F)) m)
  let F0 : Mem 64 → Prop :=
    lkRtMetaMem cfg.rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
    msRestMem cfg Ψ H dyn cs ngPfx ngIdx F
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW; dsimp only [F0]; fperm hmW :
    (MultiHeapInv cfg.rt w.regs w.live ⋆ (lkHeapObjsMem H w.addrs ⋆ F0)) m)
  have htc : LkHeapTcWf cfg.M H := ⟨hmpzB, hnd, hmd⟩
  refine ⟨w.regs, w.live, w.addrs, mR, F0, w.nd, w.domH,
    fun p o hp => (w.objWf p o (Or.inl hp)).2.2.2.2.2.1, htc,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR, fun regs' m' hm' => ?_⟩
  have h2 := sep_mono_r (fun _ hx => hx ▸ hmR) hm'
  let w' : LkZoneCoreData cfg.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive A) 0 :=
    { w with regs := regs' }
  have hcore := lkZoneCore_pack w'
    (F := LkPersistMem LkPersistMap.empty ⋆ msRestMem cfg Ψ H dyn cs ngPfx ngIdx F)
    (by dsimp only [LkZoneCoreData.mem, w', F0] at h2 ⊢; fperm h2)
  have htz : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H dyn cs ngPfx ngIdx F) m' :=
    sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
  exact ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, lctxNodes, hdisj, hwf, hnd, hmd, hmpz, hmpzB,
    hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
    by unfold msRestMem at htz; fperm htz⟩

theorem ms_setErr_spec {cfg Ψ H R A F d k c e1 e2 nm m} {Q : Post []} {X : XPost}
    (hm : SfTcMemSafeInvAt cfg Ψ H R A F d k m) (hc : c ≠ 0#32)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hQ : ∀ H' m', LkHeapExt H H' → SfTcMemSafeInvAt cfg Ψ H' R A F d k m' → Q () m') :
    lkTcSetErrSpec (cfg.tc, c, e1, e2, nm, ()) m Q X := by
  have hmF := hm
  rcases hm with ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, lctxNodes, hdisj, hwf, hnd, hmd,
    hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
    hmem⟩
  have hTcUnf : (lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
       cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
       cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
       cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
       cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
       cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
       SfMemSafeHooksMem cfg Ψ ⋆ F)) m := by
    unfold lkTypeCheckerMem at hmem; fperm hmem
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _, hTcUnf, ?_⟩
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]; exact hQ H m (LkHeapExt.refl H) hmF
  · rw [ite_eq_right herr]; intro m1 hm1
    have herrEq : dyn.err = 0#32 := Decidable.of_not_not herr
    obtain ⟨hd10, hd20, hd30⟩ := herr0 herrEq
    have hliveUp : ∀ {Ha Hb : LkHeapMap} {x : BitVec 64},
        LkHeapExt Ha Hb → LkLiveObjAtH Ha x → LkLiveObjAtH Hb x := fun {_ _ x} hle hx =>
      hx.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨ox, hox⟩ =>
        let ⟨ox', hox', _⟩ := hle.1 x ox trivial hox; Or.inr (Or.inr ⟨ox', hox'⟩)
    have h76 : cfg.tc + 72#64 + 4#64 = cfg.tc + 76#64 := by rw [BitVec.add_assoc]; rfl
    have h80 : cfg.tc + 72#64 + 8#64 = cfg.tc + 80#64 := by rw [BitVec.add_assoc]; rfl
    have h88 : cfg.tc + 72#64 + 16#64 = cfg.tc + 88#64 := by rw [BitVec.add_assoc]; rfl
    have h96 : cfg.tc + 72#64 + 24#64 = cfg.tc + 96#64 := by rw [BitVec.add_assoc]; rfl
    -- Helper: `LkHeapExt H (H.incAtN o 1)` for any live `o`.
    have hExtInc : ∀ (Hx : LkHeapMap) (o : BitVec 64), LkHeapExt Hx (Hx.incAtN o 1) :=
      lkHeapExt_of_incAtN
    let mkSt (d1A d2A dnA : BitVec 64) (Ha : LkHeapMap) (ma : Mem 64) : Prop :=
      let dynA : SfTcDyn := { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
      LkHeapExt H Ha ∧
      LkAlgRcState cfg.M Ha (fun p => msLocRc dynA cs R_pin ngPfx p + rcFull cfg.R_env R p) ∧
      (LkTwoZoneExtInv cfg.rt Ha LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       msRestMem cfg Ψ Ha dynA cs ngPfx ngIdx F) ma
    have hFinish : ∀ {d1A d2A dnA Ha ma}, mkSt d1A d2A dnA Ha ma → Q () ma := by
      intro d1A d2A dnA Ha ma ⟨hExtA, hStA, hmA⟩
      let dynA : SfTcDyn := { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
      have hleA : LkHeapLeOn
          (HeapReach H (rcSupp (fun q => msLocRc dynA cs R_pin ngPfx q + rcFull cfg.R_env R q)))
          H Ha := hExtA.1.to_on
      have hEnvLe : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H Ha := hExtA.1.to_on
      have hleCS : LkHeapLeOn
          (HeapReach H (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p))) H Ha := hExtA.1.to_on
      have hLiveCS : ∀ q, rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p) q → LkLiveObjAtH H q :=
        fun q hq => hLive q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
      have hcsA : SfMemSafeCachesWf Ha R_pin cs := sfMemSafeCachesWf_mono_on hnd hLiveCS hleCS hcsWf
      have hchA : LiveLctxChainMemSafe Ha lctxNodes dyn.head :=
        liveLctxChainMemSafe_mono_on hExtA.1.to_on (fun _ _ _ _ => trivial) trivial hch
      have hlpA : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn Ha dyn.lpP lps ∧
          (dyn.lpP = 1#64 ∨ HeapReach Ha (rcSupp cfg.R_env) dyn.lpP)) := by
        have hfpE : LiveFootprint H (HeapReach H (rcSupp cfg.R_env)) :=
          liveFootprint_reach hnd fun q hq =>
            hLive q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
        rcases hlp with h0 | ⟨lps, hlps, h1 | hR⟩
        · exact Or.inl h0
        · exact Or.inr ⟨lps, liveLpsIn_mono hExtA.1 hlps, Or.inl h1⟩
        · exact Or.inr ⟨lps, liveLpsIn_mono hExtA.1 hlps, Or.inr (heapReach_of_heapLeOn
            ⟨hfpE.2, hfpE.1⟩ hEnvLe (fun _ h => TwoZoneReach.root h) _ hR)⟩
      have hdLive : ∀ x, (∀ q, rcUnitOpt x q ≤ diagRc dynA q) → LkLiveObjAtH Ha x :=
        fun x hleX => by
        by_cases hx0 : x = 0#64
        · exact Or.inl hx0
        · exact hStA.2.2.2.2.2.2.2 x (by
            have hx1 := hleX x
            simp only [dynA, rcSupp, msLocRc, rcUnitOpt, rcUnit, ite_eq_right hx0,
              ↓reduceIte] at hx1 ⊢
            omega)
      exact hQ Ha ma hExtA ⟨hFr, dynA, cs, R_pin, ngPfx, ngIdx, pfxNm, lctxNodes, hdisj,
        hStA.1, hStA.2.1, hStA.2.2.1.2.2, hStA.2.2.2.1, hStA.2.2.2.2.1, hStA.2.2.2.2.2.1,
        hStA.2.2.2.2.2.2.1, hStA.2.2.2.2.2.2.2, hcsA, hfl, fun hc0 => absurd hc0 hc,
        hdLive dynA.d1 (fun q => by unfold diagRc; omega),
        hdLive dynA.d2 (fun q => by unfold diagRc; omega),
        hdLive dynA.dn (fun q => by unfold diagRc; omega),
        hlen, hchA, hlpA, liveNameIn_mono hExtA.1 hng, hngIdx,
        by unfold msRestMem at hmA; fperm hmA⟩
    have doNm : ∀ {d1A d2A Ha ma}, mkSt d1A d2A 0#64 Ha ma →
        (if nm ≠ 0#64 then
          lkIncSpec (nm, ()) ma
            (fun () m6 => ∃ oldN R6, (cell64 (cfg.tc + 96#64) oldN ⋆ R6) m6 ∧
              ∀ m7, (cell64 (cfg.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
            (fun _ _ _ _ => False)
         else Q () ma) := by
      intro d1A d2A Ha ma hstA
      by_cases hnm0 : nm ≠ 0#64
      · rw [ite_eq_left hnm0]; rcases hstA with ⟨hExtA, hStA, hmA⟩
        refine lkAlgRc_inc hStA (hliveUp hExtA hnm) hmA fun m6 hle6 hSt6 hm6 => ?_
        have hEq6 : rcAdd1 (fun p =>
              msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := 0#64 } cs R_pin ngPfx p +
              rcFull cfg.R_env R p) nm =
            fun p => msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := nm }
              cs R_pin ngPfx p + rcFull cfg.R_env R p := by
          funext p; by_cases hp : p = nm <;>
            simp only [msLocRc, diagRc, rcUnitOpt, rcAdd1, rcUnit, ite_eq_right hnm0, hp,
              ↓reduceIte] <;> omega
        have hm6' : (cell64 (cfg.tc + 96#64) 0#64 ⋆
            (LkTwoZoneExtInv cfg.rt (Ha.incAtN nm 1) LkPersistMap.empty
               (allocMapUnion cs.bufLive A) ⋆
             cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
             cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
             cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
             cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
             cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
             cell (t := i32) (cfg.tc + 72#64) c ⋆ cell (t := i32) (cfg.tc + 76#64) dyn.pad ⋆
             cell64 (cfg.tc + 80#64) d1A ⋆ cell64 (cfg.tc + 88#64) d2A ⋆
             cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
             cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
             cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
             cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
             lkEnvLiveMemVerCov Ha cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
             SfMemSafeHooksMem cfg Ψ ⋆ F)) m6 := by
          unfold msRestMem lkTypeCheckerMem lkKernelDiagMem at hm6
          rw [h76, h80, h88, h96] at hm6; fperm hm6
        have hLiveEnvA : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH Ha q := fun q hq =>
          hStA.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only [rcFull] at hq ⊢; omega)
        refine ⟨0#64, _, hm6', fun m7 hm7 => hFinish (d1A := d1A) (d2A := d2A) (dnA := nm)
          ⟨hExtA.trans (hExtInc Ha nm), hEq6 ▸ hSt6, ?_⟩⟩
        unfold msRestMem lkTypeCheckerMem lkKernelDiagMem; rw [h76, h80, h88, h96]
        have hEnv' := sep_mono (P := lkEnvLiveMemVerCov Ha cfg.R_env cfg.envP cfg.envVer cfg.lkenv)
          (fun _ he => lkEnvLiveMemVerCov_mono_on hStA.2.1 hLiveEnvA hle6.to_on he)
          (by fperm hm7)
        fperm hEnv'
      · rw [ite_eq_right hnm0]; exact hFinish hstA
    have doE2 : ∀ {d1A Ha ma}, mkSt d1A 0#64 0#64 Ha ma →
        (if e2 ≠ 0#64 then
          lkIncSpec (e2, ()) ma
            (fun () m4 => ∃ old2 R4, (cell64 (cfg.tc + 88#64) old2 ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.tc + 88#64) e2 ⋆ R4) m5 →
                if nm ≠ 0#64 then
                  lkIncSpec (nm, ()) m5
                    (fun () m6 => ∃ oldN R6, (cell64 (cfg.tc + 96#64) oldN ⋆ R6) m6 ∧
                      ∀ m7, (cell64 (cfg.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
                    (fun _ _ _ _ => False)
                else Q () m5)
            (fun _ _ _ _ => False)
         else if nm ≠ 0#64 then
          lkIncSpec (nm, ()) ma
            (fun () m4 => ∃ oldN R4, (cell64 (cfg.tc + 96#64) oldN ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.tc + 96#64) nm ⋆ R4) m5 → Q () m5)
            (fun _ _ _ _ => False)
         else Q () ma) := by
      intro d1A Ha ma hstA
      by_cases he20 : e2 ≠ 0#64
      · rw [ite_eq_left he20]; rcases hstA with ⟨hExtA, hStA, hmA⟩
        refine lkAlgRc_inc hStA (hliveUp hExtA he2) hmA fun m4 hle4 hSt4 hm4 => ?_
        have hEq4 : rcAdd1 (fun p =>
              msLocRc { dyn with err := c, d1 := d1A, d2 := 0#64, dn := 0#64 } cs R_pin ngPfx p +
              rcFull cfg.R_env R p) e2 =
            fun p => msLocRc { dyn with err := c, d1 := d1A, d2 := e2, dn := 0#64 }
              cs R_pin ngPfx p + rcFull cfg.R_env R p := by
          funext p; by_cases hp : p = e2 <;>
            simp only [msLocRc, diagRc, rcUnitOpt, rcAdd1, rcUnit, ite_eq_right he20, hp,
              ↓reduceIte] <;> omega
        have hm4' : (cell64 (cfg.tc + 88#64) 0#64 ⋆
            (LkTwoZoneExtInv cfg.rt (Ha.incAtN e2 1) LkPersistMap.empty
               (allocMapUnion cs.bufLive A) ⋆
             cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
             cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
             cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
             cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
             cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
             cell (t := i32) (cfg.tc + 72#64) c ⋆ cell (t := i32) (cfg.tc + 76#64) dyn.pad ⋆
             cell64 (cfg.tc + 80#64) d1A ⋆ cell64 (cfg.tc + 96#64) 0#64 ⋆
             cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
             cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
             cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
             cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
             lkEnvLiveMemVerCov Ha cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
             SfMemSafeHooksMem cfg Ψ ⋆ F)) m4 := by
          unfold msRestMem lkTypeCheckerMem lkKernelDiagMem at hm4
          rw [h76, h80, h88, h96] at hm4; fperm hm4
        have hLiveEnvA : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH Ha q := fun q hq =>
          hStA.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only [rcFull] at hq ⊢; omega)
        refine ⟨0#64, _, hm4', fun m5 hm5 => doNm (d1A := d1A) (d2A := e2)
          ⟨hExtA.trans (hExtInc Ha e2), hEq4 ▸ hSt4, ?_⟩⟩
        unfold msRestMem lkTypeCheckerMem lkKernelDiagMem; rw [h76, h80, h88, h96]
        have hEnv' := sep_mono (P := lkEnvLiveMemVerCov Ha cfg.R_env cfg.envP cfg.envVer cfg.lkenv)
          (fun _ he => lkEnvLiveMemVerCov_mono_on hStA.2.1 hLiveEnvA hle4.to_on he)
          (by fperm hm5)
        fperm hEnv'
      · rw [ite_eq_right he20]; exact doNm hstA
    have hst1 : mkSt 0#64 0#64 0#64 H m1 := by
      have hSt0 := ms_to_algRc (cfg := cfg) hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
      have hEq1 : (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R p) =
          fun p => msLocRc { dyn with err := c, d1 := 0#64, d2 := 0#64, dn := 0#64 }
            cs R_pin ngPfx p + rcFull cfg.R_env R p := by
        funext p; simp only [msLocRc, diagRc, hd10, hd20, hd30]
      refine ⟨LkHeapExt.refl H, hEq1 ▸ hSt0, ?_⟩
      unfold msRestMem lkTypeCheckerMem
      rw [hd10, hd20, hd30] at hm1; fperm hm1
    by_cases he10 : e1 ≠ 0#64
    · rw [ite_eq_left he10]; rcases hst1 with ⟨hExt1, hSt1, hm1'⟩
      refine lkAlgRc_inc hSt1 he1 hm1' fun m2 hle2 hSt2 hm2 => ?_
      have hEq2 : rcAdd1 (fun p =>
            msLocRc { dyn with err := c, d1 := 0#64, d2 := 0#64, dn := 0#64 } cs R_pin ngPfx p +
            rcFull cfg.R_env R p) e1 =
          fun p => msLocRc { dyn with err := c, d1 := e1, d2 := 0#64, dn := 0#64 }
            cs R_pin ngPfx p + rcFull cfg.R_env R p := by
        funext p; by_cases hp : p = e1 <;>
          simp only [msLocRc, diagRc, rcUnitOpt, rcAdd1, rcUnit, ite_eq_right he10, hp,
            ↓reduceIte] <;> omega
      have hm2' : (cell64 (cfg.tc + 80#64) 0#64 ⋆
          (LkTwoZoneExtInv cfg.rt (H.incAtN e1 1) LkPersistMap.empty
             (allocMapUnion cs.bufLive A) ⋆
           cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
           cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
           cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
           cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
           cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
           cell (t := i32) (cfg.tc + 72#64) c ⋆ cell (t := i32) (cfg.tc + 76#64) dyn.pad ⋆
           cell64 (cfg.tc + 88#64) 0#64 ⋆ cell64 (cfg.tc + 96#64) 0#64 ⋆
           cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
           cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
           SfMemSafeHooksMem cfg Ψ ⋆ F)) m2 := by
        unfold msRestMem lkTypeCheckerMem lkKernelDiagMem at hm2
        rw [h76, h80, h88, h96] at hm2; fperm hm2
      have hLiveEnv0 : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H q := fun q hq =>
        hLive q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
      refine ⟨0#64, _, hm2', fun m3 hm3 => doE2 (d1A := e1) ⟨hExtInc H e1, hEq2 ▸ hSt2, ?_⟩⟩
      unfold msRestMem lkTypeCheckerMem lkKernelDiagMem; rw [h76, h80, h88, h96]
      have hEnv' := sep_mono (P := lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv)
        (fun _ he => lkEnvLiveMemVerCov_mono_on hnd hLiveEnv0 hle2.to_on he)
        (by fperm hm3)
      fperm hEnv'
    · rw [ite_eq_right he10]; exact doE2 hst1

theorem ms_syncEnv_spec {cfg Ψ H R A F d k m} {Q : Post []} {X : XPost}
    (hm : SfTcMemSafeInvAt cfg Ψ H R A F d k m) (hQ : Q () m) :
    lkTcSyncEnvSpec (cfg.tc, ()) m Q X := by
  rcases hm with ⟨_, dyn, cs, _, ngPfx, ngIdx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hmem⟩
  have h1 : (lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
      (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool
         cfg.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
       cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       SfMemSafeHooksMem cfg Ψ ⋆ F)) m := by fperm hmem
  obtain ⟨mE, mR, hu, hd, hEnv, hmR⟩ := sep_iff.mp h1
  obtain ⟨⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    _, _, _, _, _, _, hmE⟩, hUpVer, _⟩ := lkEnvLiveMemVerCov_to_ver hEnv
  have hveq : ver = cfg.envVer := upCell64_det ⟨_, by fperm hmE⟩ hUpVer; subst hveq
  have hE' : (cell64 (cfg.envP + 40#64) cfg.envVer ⋆
      (lkEnvStructMem cfg.envP entries cap len tomb qi tl ⋆
       cell64 (cfg.envP + 48#64) 0#64 ⋆ cell64 (cfg.envP + 56#64) upGen ⋆
       (if cap = 0#64 then emp else lkEnvEntriesMem entries slots))) mE := by fperm hmE
  have hComb := sep_iff.mpr ⟨mE, mR, hu, hd, hE', hmR⟩
  unfold lkTypeCheckerMem at hComb
  let Rsync : Mem 64 → Prop :=
    (lkEnvStructMem cfg.envP entries cap len tomb qi tl ⋆
     cell64 (cfg.envP + 48#64) 0#64 ⋆ cell64 (cfg.envP + 56#64) upGen ⋆
     (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆
    LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
    lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
    cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
    cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
    cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
    cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
    lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
    cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
    lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
    SfMemSafeHooksMem cfg Ψ ⋆ F
  refine ⟨cfg.st, cfg.envP, cfg.envVer, lkTcEnvVerTag cfg.envP cfg.envVer, Rsync, ?_, ?_⟩
  · rw [ite_eq_right hne]; dsimp only [Rsync]; fperm hComb
  · dsimp only; rw [ite_eq_left rfl]; exact hQ

/-! ## 3. Exact Memory-Backed Framing (`AllocFramedIn`) & `SfTcMemSafeInvAtMem` -/

/-- Exact pairwise-disjoint byte-interval framing of an `AllocMap` inside a concrete framed
sub-memory `mF : Mem 64`: supports BOTH growing (`insert`), shrinking (`erase`), in-place writes
(domain-invariant!), and exact recovery of `LkExtFramed A (Eq mF)`! -/
@[expose] def AllocFramedIn (A : AllocMap) (mF : Mem 64) : Prop :=
  ∀ q c, A q = some c → 0 < c ∧ c < 2 ^ 64 ∧
    (∀ i : Nat, i < c → q + BitVec.ofNat 64 i ∈ mF) ∧
    (∀ q' c', q' ≠ q → A q' = some c' →
      ∀ i j : Nat, i < c → j < c' → q + BitVec.ofNat 64 i ≠ q' + BitVec.ofNat 64 j)

theorem allocFramedIn_empty (mF : Mem 64) : AllocFramedIn AllocMap.empty mF :=
  fun _ _ h => nomatch h

theorem allocFramedIn_to_extFramed {A : AllocMap} {mF : Mem 64}
    (h : AllocFramedIn A mF) : LkExtFramed A (Eq mF) := fun q c hq _ hm => by
  subst hm; have ⟨hpos, _, hmem, _⟩ := h q c hq
  simpa using hmem 0 hpos

theorem allocFramedIn_dom_eq {A : AllocMap} {m1 m2 : Mem 64}
    (hdom : ∀ q, q ∈ m1 ↔ q ∈ m2) (h : AllocFramedIn A m1) : AllocFramedIn A m2 :=
  fun q c hq =>
    let ⟨h1, h2, h3, h4⟩ := h q c hq
    ⟨h1, h2, fun i hi => (hdom _).mp (h3 i hi), h4⟩

private theorem mem_of_region_ms {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hr : region a n m) (i : Nat) (hi : i < n) : a + BitVec.ofNat 64 i ∈ m := by
  rcases hr with ⟨bs, hlen, rfl⟩
  rw [mem_At_iff, hlen]; exact ⟨i, hi, rfl⟩

private theorem region_mem_iff_ms {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hr : region a n m) (q : BitVec 64) :
    q ∈ m ↔ ∃ i : Nat, i < n ∧ q = a + BitVec.ofNat 64 i := by
  rcases hr with ⟨bs, hlen, rfl⟩
  rw [mem_At_iff, hlen]

theorem allocFramedIn_insert {A : AllocMap} {mV mF : Mem 64} {raw : BitVec 64} {capB : Nat}
    (hpos : 0 < capB) (hlt : capB < 2 ^ 64)
    (hreg : region raw capB mV) (hd : ∀ q, ¬(q ∈ mV ∧ q ∈ mF)) (hF : AllocFramedIn A mF) :
    AllocFramedIn (A.insert raw capB) (mV ∪ mF) := by
  intro q c hq
  by_cases hqr : q = raw
  · subst hqr; simp only [AllocMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
    refine ⟨hpos, hlt, fun i hi => Std.ExtHashMap.mem_union_iff.mpr
        (Or.inl (mem_of_region_ms hreg i hi)),
      fun q' c' hne hq' i j hi hj heq => ?_⟩
    rw [AllocMap.insert_ne _ hne] at hq'
    have hm1 : q + BitVec.ofNat 64 i ∈ mV := mem_of_region_ms hreg i hi
    have hm2 : q' + BitVec.ofNat 64 j ∈ mF := (hF q' c' hq').2.2.1 j hj
    exact hd _ ⟨hm1, heq ▸ hm2⟩
  · rw [AllocMap.insert_ne _ hqr] at hq
    have ⟨h1, h2, h3, h4⟩ := hF q c hq
    refine ⟨h1, h2, fun i hi => Std.ExtHashMap.mem_union_iff.mpr (Or.inr (h3 i hi)),
      fun q' c' hne hq' i j hi hj heq => ?_⟩
    by_cases hq'r : q' = raw
    · subst hq'r; simp only [AllocMap.insert, ↓reduceIte, Option.some.injEq] at hq'; subst hq'
      have hm1 : q + BitVec.ofNat 64 i ∈ mF := h3 i hi
      have hm2 : q' + BitVec.ofNat 64 j ∈ mV := mem_of_region_ms hreg j hj
      exact hd _ ⟨heq ▸ hm2, hm1⟩
    · rw [AllocMap.insert_ne _ hq'r] at hq'
      exact h4 q' c' hne hq' i j hi hj heq

theorem allocFramedIn_erase {A : AllocMap} {mV mF : Mem 64} {data : BitVec 64} {capB : Nat}
    (hA : A data = none) (hreg : region data capB mV)
    (hVF : AllocFramedIn (A.insert data capB) (mV ∪ mF)) :
    AllocFramedIn A mF := by
  intro q c hq
  have hqd : q ≠ data := fun h => by rw [h, hA] at hq; cases hq
  have hqI : (A.insert data capB) q = some c := by rw [AllocMap.insert_ne _ hqd]; exact hq
  have ⟨h1, h2, h3, h4⟩ := hVF q c hqI
  refine ⟨h1, h2, fun i hi => ?_, fun q' c' hne hq' i j hi hj => ?_⟩
  · rcases Std.ExtHashMap.mem_union_iff.mp (h3 i hi) with hmV | hmF
    · obtain ⟨j, hj, heq⟩ := (region_mem_iff_ms hreg _).mp hmV
      exact False.elim (h4 data capB hqd.symm (AllocMap.insert_self A data capB) i j hi hj heq)
    · exact hmF
  · have hq'd : q' ≠ data := fun h => by rw [h, hA] at hq'; cases hq'
    exact h4 q' c' hne (by rw [AllocMap.insert_ne _ hq'd]; exact hq') i j hi hj

/-- Memory-backed pure memory-safety TypeChecker invariant (`SfTcMemSafeInvAtMem`): wraps
`SfTcMemSafeInvAt` over concrete framed sub-memory `Eq mF` with `AllocFramedIn A mF` so `u64Vec`
alloc/free/write/swap and `ObjVec` alloc/free/write/swap ALL preserve framing cleanly! -/
@[expose] def SfTcMemSafeInvAtMem (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (d k : Nat) (m : Mem 64) : Prop :=
  ∃ mF : Mem 64, F mF ∧ AllocFramedIn A mF ∧
    SfTcMemSafeInvAt cfg Ψ H R A (Eq mF) d k m

theorem sfTcMemSafeInvAt_to_mem_empty {cfg : SfTcMemSafeCfg} {Ψ H R F d k m}
    (hm : SfTcMemSafeInvAt cfg Ψ H R AllocMap.empty F d k m) :
    SfTcMemSafeInvAtMem cfg Ψ H R AllocMap.empty F d k m := by
  rcases hm with ⟨_, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd, hmd, hmpz,
    hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
    hmem⟩
  obtain ⟨m1, mF, hu, hd, hm1, hmF⟩ := sep_iff.mp (by fperm hmem :
    ((LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive AllocMap.empty) ⋆
      lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.hooks cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
      cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
      SfMemSafeHooksMem cfg Ψ) ⋆ F) m)
  refine ⟨mF, hmF, allocFramedIn_empty mF, lkExtFramed_empty (Eq mF), dyn, cs, R_pin, ngPfx,
    ngIdx, pfxNm, nodes, hdisj, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl,
    herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, ?_⟩
  have hm' := sep_iff.mpr ⟨m1, mF, hu, hd, hm1, rfl⟩; fperm hm'

theorem sfTcMemSafeInvAtMem_to_invAt_empty {cfg : SfTcMemSafeCfg} {Ψ H R F d k m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R AllocMap.empty F d k m) :
    SfTcMemSafeInvAt cfg Ψ H R AllocMap.empty F d k m := by
  rcases hm with ⟨mF, hmF, _, _, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  refine ⟨lkExtFramed_empty F, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd, hmd,
    hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
    ?_⟩
  have h1 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF) (by fperm hmem); fperm h1

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 AllocFramedIn
#assert_std3 allocFramedIn_empty
#assert_std3 allocFramedIn_to_extFramed
#assert_std3 allocFramedIn_dom_eq
#assert_std3 allocFramedIn_insert
#assert_std3 allocFramedIn_erase
#assert_std3 SfTcMemSafeInvAtMem
#assert_std3 sfTcMemSafeInvAt_to_mem_empty
#assert_std3 sfTcMemSafeInvAtMem_to_invAt_empty
#assert_std3 sfMsUnfoldCoreSpec
#assert_std3 sfMsUnfoldDefSpec
#assert_std3 sfMsMkBindingSpec
#assert_std3 sfMsMkPiSpec
#assert_std3 sfMsMkLambdaSpec
#assert_std3 sfTcTotalTermAlgExtFns
#assert_std3 sfTcTotalTermAlgExtSpecs
#assert_std3 sfTcTotalTermAlgExtFns_sub_mod
#assert_std3 sfTcTotalTermAlgExtSpecs_nodup
#assert_std3 sfTcTotalTermCompiledEnv
#assert_std3 sfTcTotalTermCompiledEnv_sound
#assert_std3 sfTcTotalTermFullEnv
#assert_std3 sfTcTotalTermClosedEnv
#assert_std3 sfTcTotalTermCompiled_envSub_full
#assert_std3 sfTcTotalTermRec_envSub_full
#assert_std3 sfTcTotalTermFullEnv_sound
#assert_std3 sfTcTotalTermClosedEnv_sound
#assert_std3 sfMs_lift_full
#assert_std3 sfMs_lift_asm
#assert_std3 sfMs_has_algExt
#assert_std3 msLocRc
#assert_std3 msRestMem
#assert_std3 ms_extFramed
#assert_std3 ms_to_liveHeapInv
#assert_std3 ms_to_algRc
#assert_std3 ms_reach_of_rcReachMs
#assert_std3 ms_msStep_of_totLeOn
#assert_std3 ms_repack_algRc
#assert_std3 ms_lk_inc_spec
#assert_std3 ms_lk_dec_spec
#assert_std3 ms_split_multiHeap
#assert_std3 ms_setErr_spec
#assert_std3 ms_syncEnv_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
