/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicDefEq
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
import LeanQbe.T.RodataLemmas
import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# ZERO-`hToCic` REAL LIVE KISSAT HIT End-to-End X64 Verification on `lkSfV2KissatX64Img`
(`Lk4fSfV2LiveKissatToCicX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` explicit
`public import`s), `<= std3`, `100%` direct `#assert_std3` + `checkAllowedAxioms`, `0` `sorry`,
`0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**, and compile-time `MetaM` guard verifying BOTH raw `ci.type.isForall = false`
AND `(← Lean.Meta.whnf ci.type).isForall = false` on `lkSfV2LiveKissatToCicX64_zero_hyp_witness`!

Instantiates MR 218 (`UnivV2LiveKissatToCicBase` → `UnivV2LiveKissatToCicWitEnv` →
`UnivV2LiveKissatToCicWhnf` → `UnivV2LiveKissatToCicDefEq`) directly on the **REAL compiled
`1,345`-function, `670 KB`, `8 MiB`-stack Kissat-enabled x86-64 binary `lkSfV2KissatX64Img`**
with **ZERO `hToCic`, ZERO `hHitToDyn`, ZERO `hPrfTy`, ZERO `hCb`, ZERO `hCbBind`, ZERO `hJitExec`,
ZERO `hTc4`, ZERO `hΓ₀`, ZERO `TcLowerCicInvH`, and ZERO global pin assumptions** (dynamically
gated `lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) → V2KissatPinnedEnvRecsOk bud env`):

1. **`lkSfV2KissatX64_bvSolve_noCicHyp_byteSemRoRel8M`**: direct `Amd64.Native.byteSemRoRel8M` on
   `"bv_solve_bytes_buf"` inside `lkSfV2KissatX64Img` (`2048 B` stack bound, `bvSolveBufPost`).
2. **`lkSfV2KissatX64_tcWhnf_mvKissatCic_noCicHyp_canonΓ_sound`**: ZERO-`hToCic` real compiled
   `lkSfV2X64CanonΓ ro "lk_tc_whnf"` live Kissat HIT (`ar = .lit (.natVal 20) ≠ 0`, `IsDefEqCastB`
   + `LkDefEqRel`).
3. **`lkSfV2KissatX64_tcIsDefEq_mvKissatCic_noCicHyp_canonΓ_sound`**: ZERO-`hToCic` real compiled
   `lkSfV2X64CanonΓ ro "lk_tc_is_def_eq"` live `Nat`-literal Kissat HIT (`leanTcDefEqCoreAfterBool`
   → `lk_tc_unfold_definition` → `lk_tc_accel_dispatch` → `lk_sf_v2_accel_cb` → `bv_solve_bytes_buf`
   → `.lit (.natVal 20)` → `lk_lit_eq` → **`1#32` (`LK_TC_TRUE`)** = Full-CIC `IsDefEqCastB`).
4. **`lkSfV2KissatX64_adIsDefEq_noCicHyp_x64_sound`**: real compiled `8 MiB` x86-64
   `x64Target.FnSpecGen` for `"lk_sf_v2_check_file_mode_v_with_jit"` on `lkSfV2KissatX64Img`,
   united with `v2KissatToCic_adIsDefEq_compiled_sound` in
   `lkSfV2X64CanonΓ ro "lk_sf_v2_ad_is_def_eq"`.
5. **`lkSfV2LiveKissatToCicX64_zero_hyp_witness`**: compile-time `MetaM`-verified `0`-hyp
   constructive X64 master witness inhabiting `v2KissatToCic_of_trEnvCastB_pins_ctorProof` on
   concrete 12-pin `(envKissatStrLit, lkenvKissatStrLit)` + `eUnsat` + `eXor` + SAT negative
   control + candid obstruction + live `hits = 0 → 1` + direct `Amd64.Native.byteSemRoRel8M` on
   `lkSfV2KissatX64Img`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2LiveKissatToCicX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.Examples
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.DefEq
open TypeChecker.EngineWpState (SpecMono)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Accel.Qbe3WpKernelSound
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.KissatWitness SingleFile.NativeBinCb SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp SingleFile.NativeBinMulti
open SingleFile.FullWpCanon SingleFile.FullWpL2Api
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeSpec SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp7
open SingleFile.UnivDecodeHelpersWp8
open SingleFile.UnivKissat10ModeVStepsAccel
  (kissatUnsatBA kissatFuelBA kissatFuelBA_size bvSolve_kissatUnsat_8K_qbe3WpSingleton)
open SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open SingleFile.UnivTcCicEnvWpCacheBase (sfGetMap)
open SingleFile.UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull LkRcInv LkHeapMpzWf)
open SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open SingleFile.UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH lkExprTag)
open SingleFile.UnivTcTotalTermBase
  (SfTcMemSafeCfg MsStep RcReachMs lkExprGetAppFn SfMemSafeCachesWf LiveLctxChainMemSafe)
open SingleFile.UnivTcTotalTermEnv (msLocRc AllocFramedIn)
open SingleFile.UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open SingleFile.UnivTcFullCicBase (WFStd3CastB denVOfHC TcCastMeta)
open SingleFile.UnivTcFullCicCastEnv (TrEnvCastB)
open SingleFile.UnivMetaIndPreserveWitness (vNameUInt64W)
open SingleFile.UnivKissatGEnvEnv (vNameEvalNativeBinRc vNameNativeBinWpCtor vBAExpr ocKissat10)
open SingleFile.UnivMpzBoundLeBase SingleFile.UnivMpzBoundLeReach
open SingleFile.UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce)
open SingleFile.UnivArenaSnapWpBase
  (EnvPostMono linkedCertSccTables_sem_postMono foldFnEnv_postMono extendSemEnv_postMono)
open SingleFile.UnivV2AccelSoundBase (lkV2BaMkApp lkV2Nb5TriggerExpr)
open SingleFile.UnivV2PinDynSem SingleFile.UnivV2PinDynCb
open SingleFile.UnivV2PinDynKissat SingleFile.UnivV2PinFullLink
open SingleFile.UnivV2KissatSoundCbExec SingleFile.UnivV2KissatSoundCb
open SingleFile.UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec)
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv lkSfV2CbAll_fns)
open SingleFile.UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open SingleFile.UnivV2LiveKissatHitDefEqBase
open SingleFile.UnivV2LiveKissatToCicBase
open SingleFile.UnivV2LiveKissatToCicWitEnv
open SingleFile.UnivV2LiveKissatToCicWhnf
open SingleFile.UnivV2LiveKissatToCicDefEq
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2LiveKissatToCicX64Test"

/-! ## 0. Private Export, Infix, Monotonicity, & `sfV2AccelCbEnv` → `lkSfV2X64CanonΓPlain` -/

private theorem ktcx_bvSolve_mem_roExports : "bv_solve_bytes_buf" ∈ lkSfV2RoExports := by decide

private theorem ktcx_lk_tc_whnf_mem_tcEngine :
    "lk_tc_whnf" ∈ lkSfTcEngine_fns.map Fn.name := by
  have hCore : TypeChecker.Whnf.lk_tc_whnf ∈ TypeChecker.EngineWpCore2.lkTcCoreRecFns := by
    unfold TypeChecker.EngineWpCore2.lkTcCoreRecFns
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  exact List.mem_map_of_mem (UnivTcBudgetStepSoundBase.lkTcFullRecMod_fns_sub_l2 _
    (TypeChecker.EngineWpFullRec.lkTcFullRecMod_mem_core hCore))

private theorem ktcx_lk_tc_is_def_eq_mem_tcEngine :
    "lk_tc_is_def_eq" ∈ lkSfTcEngine_fns.map Fn.name := by
  have hCore : TypeChecker.DefEq.lk_tc_is_def_eq ∈ TypeChecker.EngineWpCore2.lkTcCoreRecFns := by
    unfold TypeChecker.EngineWpCore2.lkTcCoreRecFns
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  exact List.mem_map_of_mem (UnivTcBudgetStepSoundBase.lkTcFullRecMod_fns_sub_l2 _
    (TypeChecker.EngineWpFullRec.lkTcFullRecMod_mem_core hCore))

private theorem ktcx_bvSolveBufAbi_scratchWellFormed (workCap : Nat) :
    (bvSolveBufAbi workCap).scratchWellFormed = true := by
  simp [bvSolveBufAbi, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]

private theorem ktcx_bvSolveBuf_fnSpecRo_of_built (baseAddr : Int64)
    (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
      lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
    let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
    x64Target.FnSpecRo h ro "bv_solve_bytes_buf"
      (fun args m Q X => bvSolveBufUnit.bodyEnv "bv_solve_bytes_buf" qbe3Sig [i64] args m Q
        (fun g cs xs m' => X g (x64LegalTarget.legalSig cs) (encodeTup x64LegalTarget cs xs) m'))
      2048 0 := by
  intro h ro
  have hbuildOk := x64_roHostBuildOk {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
    lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 lkSfV2KissatAllX64Code_noBareRel
  obtain ⟨⟨tail, hprog⟩, hlblUniq, _, _⟩ := hbuildOk.host_loaded baseAddr halign hfit
  let c1 : List x64Target.Directive := lkSfRtX64Cert.code
  let c1b : List x64Target.Directive := lkSfV2AccX64Cert.code
  let c2 : List x64Target.Directive := lkSfV2TcX64SccCert.code
  let c2nb : List x64Target.Directive := lkSfV2NbHelperX64Cert.code
  let c3b : List x64Target.Directive := lkSfV2AdX64Cert.code
  let cbv : List x64Target.Directive := NativeBvSolve.bvSolveNativeCert.code
  have hprog6 : x64Target.mach.prog h =
      (((((c1 ++ c1b) ++ c2) ++ c2nb) ++ c3b) ++ cbv) ++ tail := by
    rw [hprog, lkSfV2KissatAllX64Code_eq_certs]; rfl
  have hinfBv : cbv.IsInfixAt (x64Target.mach.prog h)
      (((((c1 ++ c1b) ++ c2) ++ c2nb) ++ c3b)).length :=
    ⟨tail, by rw [hprog6, List.append_assoc ((((c1 ++ c1b) ++ c2) ++ c2nb) ++ c3b) cbv tail,
      List.drop_left]⟩
  have hfn := (NativeBvSolve.bvSolveNativeCert.fnSpec h bvSolveBufUnit.bodyEnv _ hinfBv hlblUniq
    (moduleOk_parts bvSolveBufUnit.modOk).1 (fun f hf => bvSolveBufUnit.fn_wf hf)
    (fun f hf => bvSolveBufUnit.bodyEnv_wp hf)
    (fun _ hx => nomatch hx)
    ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) bvSolveBufFn_mem_unit).2
  have hsig : ("bv_solve_bytes_buf", qbe3Sig, [i64]) ∈ bvSolveBufUnit.mod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem (f := Fn.sig) bvSolveBufFn_mem_unit)
  have hsrc := fnSpec_of_legalEnv_legalSig_eq rfl rfl hsig hfn
  exact (Target.FnSpecRo.of_fnSpec x64Target hsrc).mono_bound
    (NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf")
    (by change 2048 + 8 ≤ 2 ^ 64; omega)

private theorem ktcx_bvSolve_dom_check {b0 b1 : List UInt8}
    (hsum : b0.length + b1.length + 8192 ≤ maxNativeArenaBytes) :
    bvSolveBufDom 8192 #[b0, b1] = true := by
  unfold bvSolveBufDom nativeArenaDom NativeAbi.guardDom
  simp only [bvSolveBufAbi, NativeAbi.ofArgs, NativeAbi.wellFormed, NativeAbi.outsWellFormed,
    List.toList_toArray, List.size_toArray, List.all_cons, List.all_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨⟨by decide, by simp⟩, hsum⟩

private theorem ktcx_tcNames_iff (s : Sym) :
    s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem ktcx_tcPlainNames_eq :
    lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name =
      lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  rw [lkSfV2TcX64PlainBudgetMod_fns_scc_eq, lkSfV2TcX64BudgetMod_fns_scc_eq]

private theorem ktcx_nativeBins_mono (ro : RoState) :
    ∀ p a b, SpecMono (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b) := by
  intro p a b xs m Q1 Q2 X1 X2 h hPQ
  dsimp only [lkSfNativeBinsCodeSpec] at h ⊢
  rcases h with ⟨bin, hbin, rfl, rfl, hca, hsp⟩
  refine ⟨bin, hbin, rfl, rfl, hca, ?_⟩
  rcases hsp with ⟨b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hcont⟩
  exact ⟨b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm,
    fun m' hm' => hPQ _ _ (hcont m' hm')⟩

private theorem ktcx_sfCanonΓL1_postMono (M : Module) (ro : RoState) :
    EnvPostMono (sfCanonΓL1 M ro) := by
  unfold sfCanonΓL1
  exact foldFnEnv_postMono ro sfBotCodeSpec M.fns (fun _ _ _ _ _ _ _ _ _ h => False.elim h)

attribute [local irreducible] sfCanonΓL1

private theorem ktcx_canon1bPlain_postMono (ro : RoState) :
    EnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
  foldFnEnv_postMono ro sfBotCodeSpec lkSfAccHookMod.fns (ktcx_sfCanonΓL1_postMono lkSfRtLiveMod ro)

attribute [local irreducible] sfCanonΓ1bPlain

private theorem ktcx_canonPlain_postMono (ro : RoState) :
    EnvPostMono (lkSfV2X64CanonΓPlain ro) := by
  have h1b := ktcx_canon1bPlain_postMono ro
  have h2 : EnvPostMono (sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro) :=
    extendSemEnv_postMono _ h1b
      (linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1b)
  unfold lkSfV2X64CanonΓPlain
  exact foldFnEnv_postMono ro _ _ (foldFnEnv_postMono ro _ _ (foldFnEnv_postMono ro _ _
    (foldFnEnv_postMono ro _ _ h2)))

private theorem ktcx_accelCodeSpec_mono (ro : RoState) :
    ∀ p a b, SpecMono (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro p a b) := by
  intro p a b xs m Q1 Q2 X1 X2 h hPQ
  dsimp only [lkSfV2AccelCodeSpec] at h ⊢
  rcases h with ⟨hca, rfl, rfl, hcall⟩
  have hXf : EnvXFree (lkSfV2X64CanonΓPlain ro) := by
    unfold lkSfV2X64CanonΓPlain; exact foldFnEnv_xFree _ _ _ _
  exact ⟨hca, rfl, rfl,
    hXf _ _ _ xs m Q2 X1 X2 (ktcx_canonPlain_postMono ro _ _ _ xs m Q1 Q2 X1 hPQ hcall)⟩

private theorem ktcx_wpRoInd_lift {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} {e : Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hΓ : Env.le Γ₁ Γ₂) (hΨ : ∀ p a b x m0 Q0 X0, Ψ₁ p a b x m0 Q0 X0 → Ψ₂ p a b x m0 Q0 X0)
    (h : wpRoInd ro Γ₁ Ψ₁ Q X e m) : wpRoInd ro Γ₂ Ψ₂ Q X e m :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro)
    (fun g a b x m0 Q0 _ hg => hΓ g a b x m0 Q0 _ hg) hΨ
    (fun _ _ hp => hp) (fun _ _ _ _ hx => hx) _ m h

private theorem ktcx_foldFnEnv_le_code {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) (hΨ : ∀ p a b x m Q X, Ψ₁ p a b x m Q X → Ψ₂ p a b x m Q X) :
    ∀ (fs : List Fn), Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs)
  | [] => fun g a b xs m Q _ h => hle g a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs => by
    have hstep : Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
      intro g a b xs m Q _ h; dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢; rcases h with ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, ktcx_wpRoInd_lift hle hΨ hwp⟩
      · rw [ite_eq_right hnm] at h ⊢; exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact ktcx_foldFnEnv_le_code hstep hΨ fs

mutual
private theorem ktcx_wpRoInd_noCallInd_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} (hΓ : Env.le Γ₁ Γ₂) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {e₁ : Expr Val Cont rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs},
      Wf G D e₁ e₂ → exprNoCallInd e₂ = true →
      ∀ {Q : Post rs} {X : XPost} m,
        wpRoInd ro Γ₁ Ψ₁ Q X e₁ m → wpRoInd ro Γ₂ Ψ₂ Q X e₁ m := by
  intro G D e₁ e₂ hwf hno
  cases hwf with
  | let_ _ hk =>
    intro Q X m h
    exact Op.wp_mono (fun r => ktcx_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m) h
  | roAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp, ktcx_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | fnAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp, ktcx_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | load _ _ hk =>
    intro Q X m ⟨v, hv, h⟩; exact ⟨v, hv, ktcx_wpRoInd_noCallInd_aux hΓ (hk v ()) hno m h⟩
  | store _ _ hk => intro Q X m ⟨hok, h⟩; exact ⟨hok, ktcx_wpRoInd_noCallInd_aux hΓ hk hno _ h⟩
  | call _ _ hk => intro Q X m ⟨P, E, hc, hP, hE⟩; exact ⟨P, E, hΓ _ _ _ _ _ _ _ hc,
      fun r m' hr => ktcx_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callTable _ _ _ hk => intro Q X m ⟨f, hf, P, E, hc, hP, hE⟩; exact ⟨f, hf, P, E,
      hΓ _ _ _ _ _ _ _ hc,
      fun r m' hr => ktcx_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callInd _ _ _ => simp [exprNoCallInd] at hno
  | @stackalloc _ _ _ _ _ _ _ _ _ hbody hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hd mall hm done hdone =>
      ktcx_wpRoInd_noCallInd_aux hΓ (hbody p () done ()) hno.1 mall
        (h p bs hal hlen hd mall hm done fun res mout ⟨m', hm', hk'⟩ => hdone res mout
          ⟨m', hm', ktcx_wpRoInd_noCallInd_aux hΓ (hk res (Tup.units _)) hno.2 m' hk'⟩)⟩
  | jnz _ ht he =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m ⟨h1, h2⟩
    exact ⟨fun c => ktcx_wpRoInd_noCallInd_aux hΓ ht hno.1 m (h1 c),
      fun c => ktcx_wpRoInd_noCallInd_aux hΓ he hno.2 m (h2 c)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ h; exact h
  | @group _ _ _ _ _ _ _ hbs hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m h Js hcl
    refine ktcx_wpRoInd_noCallInd_aux hΓ (hk Js (Tup.units _)) hno.2 m (h Js ?_)
    rw [closedRoInd_iff] at hcl ⊢; intro _ i xs m' hb
    exact hcl i xs m' (ktcx_wpRoInd_noCallInd_blocks hΓ (hbs Js (Tup.units _)) hno.1 i xs m' hb)

private theorem ktcx_wpRoInd_noCallInd_blocks {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} (hΓ : Env.le Γ₁ Γ₂) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)} {sig : List (List Ty)}
      {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      WfB G D bs₁ bs₂ → blocksNoCallInd bs₂ = true →
      ∀ {Q : Post rs} {X : XPost} {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) m,
        wpRoInd ro Γ₁ Ψ₁ Q X (bs₁.get i xs) m → wpRoInd ro Γ₂ Ψ₂ Q X (bs₁.get i xs) m := by
  intro G D sig bs₁ bs₂ hwfb hno
  cases hwfb with
  | nil => intro _ _ _ i; cases i
  | cons hb hbs =>
    simp only [blocksNoCallInd, Bool.and_eq_true] at hno
    intro Q X ts i xs m h
    cases i with
    | here => exact ktcx_wpRoInd_noCallInd_aux hΓ (hb xs (Tup.units _)) hno.1 m h
    | there i' => exact ktcx_wpRoInd_noCallInd_blocks hΓ hbs hno.2 i' xs m h
end

private theorem ktcx_foldFnEnv_noCallInd_le {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) :
    ∀ (fs : List Fn), (∀ f ∈ fs, f.Wf ∧ fnNoCallInd f = true) →
      Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs)
  | [], _ => fun g a b xs m Q _ h => hle g a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs, hwf => by
    obtain ⟨hfWf, hfNo⟩ := hwf f List.mem_cons_self
    have hstep : Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
      intro g a b xs m Q _ h; dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢; rcases h with ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, ktcx_wpRoInd_noCallInd_aux hle
          (hfWf Val (fun _ => Unit) Cont (fun _ => Unit) (ha ▸ xs) (Tup.units f.as)) hfNo m hwp⟩
      · rw [ite_eq_right hnm] at h ⊢; exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact ktcx_foldFnEnv_noCallInd_le hstep fs (fun g hg => hwf g (List.mem_cons_of_mem _ hg))

private theorem ktcx_accelCbEnv_le_canonPlain (ro : RoState) :
    Env.le (sfV2AccelCbEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro)) (lkSfV2X64CanonΓPlain ro) := by
  have hSplit : lkSfV2CbAll_fns = lkSfV2NbHelperMod.fns ++
      (lkSfV2SyncMod.fns ++ (lkSfV2CbCoreMod.fns ++ lkSfV2AccelCbMod.fns)) := by
    dsimp only [lkSfV2CbAll_fns, UnivV2AccelTcSafeCbLifts.lkSfV2CbPreAccel_fns,
      lkSfV2NbHelperMod, lkSfV2SyncMod, lkSfV2CbCoreMod, lkSfV2AccelCbMod,
      lkSfV2NbHelper_fns, lkSfV2SyncSrc_fns, lkSfV2NbCbSrc_fns, lkSfV2ModeVSrc_fns]; rfl
  have hBaseEq : Env.le
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro)
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro) := by
    intro g a b xs m P E h; dsimp only [sfCanonΓ2Plain, extendSemEnv] at h ⊢
    by_cases hm : g ∈ lkSfTcEngineSccMod.fns.map Fn.name
    · rw [ite_eq_left hm] at h
      rw [ite_eq_left (ktcx_tcPlainNames_eq ▸ (ktcx_tcNames_iff g).mpr hm)]; exact h
    · rw [ite_eq_right hm] at h
      rw [ite_eq_right (fun h' => hm ((ktcx_tcNames_iff g).mp (ktcx_tcPlainNames_eq ▸ h')))]
      exact h
  have hSyncNo : ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧ fnNoCallInd f = true := by
    have hc : lkSfV2SyncMod.fns.all fnNoCallInd = true := by t_kernel_rfl
    exact fun f hf => ⟨lkSfV2Sync_fns_wf f hf, List.all_eq_true.mp hc f hf⟩
  have hAccNo : ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧ fnNoCallInd f = true := by
    have hc : lkSfV2AccelCbMod.fns.all fnNoCallInd = true := by t_kernel_rfl
    exact fun f hf => ⟨lkSfV2AccelCb_fns_wf f hf, List.all_eq_true.mp hc f hf⟩
  have hx0 : EnvXFree (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
      (fun G => lkSfV2TcX64PlainSccCert.sem G) ro) := extendSemEnv_xFree _ _ _
  dsimp only [sfV2AccelCbEnv, lkSfV2X64CanonΓPlain]
  rw [hSplit, foldFnEnv_append _ _ hx0, foldFnEnv_append _ _ (foldFnEnv_xFree _ _ _ _),
    foldFnEnv_append _ _ (foldFnEnv_xFree _ _ _ _)]
  have h1 := ktcx_foldFnEnv_le_code (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (Ψ₂ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) hBaseEq (fun _ _ _ _ _ _ _ h => h)
    lkSfV2NbHelperMod.fns
  have h2 := ktcx_foldFnEnv_noCallInd_le (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (Ψ₂ := lkSfBotCodeSpec)
    h1 lkSfV2SyncMod.fns hSyncNo
  have h3 := ktcx_foldFnEnv_le_code (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (Ψ₂ := lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro) h2
    (fun _ _ _ _ _ _ _ h => Or.inl h) lkSfV2CbCoreMod.fns
  exact ktcx_foldFnEnv_noCallInd_le (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (Ψ₂ := lkSfBotCodeSpec)
    h3 lkSfV2AccelCbMod.fns hAccNo

/-! ## 1. Direct `Amd64.Native.byteSemRoRel8M` on `"bv_solve_bytes_buf"` inside `lkSfV2KissatX64Img`
-/

/-- **Direct Real x86-64 `Amd64.Native.byteSemRoRel8M` for `"bv_solve_bytes_buf"` inside
`lkSfV2KissatX64Img` (`lkSfV2KissatX64_bvSolve_noCicHyp_byteSemRoRel8M`):**
certifies the exact native x86-64 Kissat SAT solver inside `lkSfV2KissatX64Img` (`2048 B` stack
bound, `0` semantic hypotheses): `obs.rc = 20#64 → prog.Unsat`, plus `Returns → bvSolveBufPost`! -/
theorem lkSfV2KissatX64_bvSolve_noCicHyp_byteSemRoRel8M (workCap : Nat := 8192) :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M (bvSolveBufDom workCap)
      "bv_solve_bytes_buf" (bvSolveBufAbi workCap) bvSolveBufPost ∧
    (∀ ins obs, bvSolveBufDom workCap ins = true →
      lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "bv_solve_bytes_buf" (bvSolveBufAbi workCap) ins obs → bvSolveBufPost ins obs) := by
  have hok := RoImageOk.of_nxValid lkSfV2KissatX64Img_built.2.2.1
  have hspec : lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M (bvSolveBufDom workCap)
      "bv_solve_bytes_buf" (bvSolveBufAbi workCap) bvSolveBufPost := by
    refine x64_spec_byteSemRoRel8M_of_roBuild (nX := 0) lkSfV2KissatX64Img_built.1
      (by unfold maxNativeStack8M; omega : 2048 ≤ maxNativeStack8M)
      lkSfV2KissatAllX64Code_noBareRel (Nat.le_refl maxNativeArenaBytes)
      (hok.entry_ok "bv_solve_bytes_buf" ktcx_bvSolve_mem_roExports)
      (ktcx_bvSolveBufAbi_scratchWellFormed workCap) fun baseAddr halign hfit => ?_
    refine ⟨fun args m Q X => bvSolveBufUnit.bodyEnv "bv_solve_bytes_buf" qbe3Sig [i64] args m Q
        (fun g cs xs m' => X g (x64LegalTarget.legalSig cs) (encodeTup x64LegalTarget cs xs) m'),
      ktcx_bvSolveBuf_fnSpecRo_of_built baseAddr halign hfit, ?_⟩
    obtain ⟨body, hmem, _, _, hwpAll⟩ := bvSolveBuf_callSpec workCap
    intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm _
    have hwp := hwpAll ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
    have hns : bvSolveBufUnit.nativeSpec "bv_solve_bytes_buf"
        (bvSolveBufAbi workCap).args.toList
        (nativeArgs inBufs scrBufs (bvSolveBufAbi workCap).args.toList) m
        (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs (bvSolveBufAbi workCap).outs outs ∧
          bvSolveBufPost ins ⟨rets.1, outs⟩)
        (fun _ _ _ _ => False) :=
      ⟨body, hmem, hwp⟩
    obtain ⟨_, _, hB⟩ := QbeUnit.bodyEnv_of_nativeSpec hns (fun _ _ _ _ => False)
    exact hB
  exact ⟨hspec, fun _ _ hdom hret => RoCodeImage.post_of_returns hspec hdom hret⟩

/-! ## 2. ZERO-`hToCic` Real Compiled `lkSfV2KissatX64Img` (`lkSfV2X64CanonΓ ro`) Live Kissat HIT -/

attribute [local irreducible] lkSfV2X64CanonΓ

/-- **ZERO-`hToCic` Real Compiled `1,345`-Fn `lkSfV2KissatX64Img` (`lkSfV2X64CanonΓ ro`) Live
Kissat HIT Soundness for `lk_tc_whnf`
(`lkSfV2KissatX64_tcWhnf_mvKissatCic_noCicHyp_canonΓ_sound`):**
instantiates `v2KissatToCic_whnf_noCicHyp_compiled_sound` onto the real compiled `8 MiB` x86-64
`lkSfV2TcX64BudgetApi` + `lkSfV2TcX64PlainBudgetApi` and lifts directly into
**`lkSfV2X64CanonΓ ro "lk_tc_whnf"`** with **ZERO `hToCic`, ZERO `hHitToDyn`, ZERO `hPrfTy`,
ZERO `hCb`, ZERO `hCbBind`, ZERO `hJitExec`, ZERO `hTc4`, ZERO `hΓ₀`, ZERO `TcLowerCicInvH`**! -/
theorem lkSfV2KissatX64_tcWhnf_mvKissatCic_noCicHyp_canonΓ_sound
    (ro : RoState)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv (fun _ => 0) okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec e : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d : Nat}
    {e' Aty : VExpr} {m : Mem 64} {Q : Post [i64]}
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pAccelCb)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hRecs : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
      V2KissatPinnedEnvRecsOk bud env)
    (hAty : Aty = .const vNameUInt64W [] ∨ Aty = .const vNameNat [])
    (hProofShape : ∀ eE symBs b0 b1 workCap proofExpr,
      LiveExprIn H e eE →
      eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
        symBs b0 b1 workCap proofExpr →
      (symBs = "bv_solve_bytes_buf".toUTF8.data.toList ∧
       proofExpr = .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []) ∨
      (∃ (prfNm : LkName) (ci : LkConstInfo),
        proofExpr = .const prfNm [] ∧
        lkenv.find? prfNm = some ci ∧
        ci.toConstantVal.levelParams = [] ∧
        ci.toConstantVal.type.eqv
          (lkMkAppSpine (.const (lkStrName1 "NativeBinWp") [])
            [.lit (.strVal symBs),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b0.data.toList))),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b1.data.toList))),
             .lit (.natVal workCap)]) = true ∧
        bud.okConst (lkNameToVName prfNm) []))
    (hEmpAt : ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
        (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
        (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
      let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfgMs.R_env R p
      let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
      (sfGetMap cs .whnfCore).cap = 0#64 ∧ (sfGetMap cs .whnfCore).es = [] ∧
      F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
      SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32 H_real R_ext A_ext mExt ∧
      SfEnvCovPinned cfgMs H_real mEnv ∧
      RawBaseFramedIn cfgMs rawBase mEnv ∧ LkHeapStrictSub H H_real (rcSupp R_tot) ∧
      (∀ p, rawBase p = none ∨ A_ext p = none) ∧
      (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_base p = none ∨ A p = none) ∧
      LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
      (∀ p ex, LiveExprIn H_real p ex → lkMDataDepth ex ≤ cfgMs.M ∧ LkExprEmptyMData ex) ∧
      LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
      (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
      LkRcInv H_real R_tot ∧ (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
      SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ 0 ∧
      (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
      LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
      lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
      (dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H_real dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfgMs.R_env) dyn.lpP))) ∧
      LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
      (LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H .empty e e')
    (hRE : RcReachMs cfgMs.R_env R H e)
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] e' Aty)
    (hAppOrEasy : ∃ eE, LiveExprIn H e eE ∧
      (lkExprTag eE = 5 ∨ lkExprTag eE = 0 ∨ lkExprTag eE = 3 ∨
       lkExprTag eE = 2 ∨ lkExprTag eE = 7 ∨ lkExprTag eE = 9))
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' (if r = 0#64 then R else rcAdd1 R r) A F d 0 m' →
      (r ≠ 0#64 →
        ((r = e ∧ IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] e' e' Aty) ∨
         (∃ eE H_r, LiveExprIn H e eE ∧
           lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) ∧
           V2KissatLiveNb5Hit lkenv mvM H_r eE r ∧
           LkDefEqRel lkenv eE (.lit (.natVal 20)))) ∧
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H' .empty r r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] e' r' Aty) →
      Q (r, ()) m') :
    lkSfV2X64CanonΓ ro "lk_tc_whnf" [i64, i64] [i64] (cfgMs.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have h1bM := ktcx_canon1bPlain_postMono ro
  have hPlainSemM := linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1bM
  have hSem := (v2KissatToCic_whnf_noCicHyp_compiled_sound
    lkSfV2TcX64BudgetApi lkSfV2TcX64PlainBudgetApi ro
    (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (ktcx_nativeBins_mono ro) (ktcx_accelCodeSpec_mono ro)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (by decide) cfg cfgMs hCfgEq hTr hmE
    (lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128))
    hHooksNe hCb0
    (fun xs m0 Q0 _ hcb =>
      ⟨hCbAddr, rfl, rfl, ktcx_accelCbEnv_le_canonPlain ro _ _ _ xs m0 Q0 _ hcb⟩)
    hEnvPin hEnvPinOut hHeapPinOut hPinsEq hEvEq hRecs hAty hProofShape
    hEmpAt hd hRE heT hAppOrEasy hQ).2.1
  have hG1b : foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
      (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns = lkSfV2X64CanonΓ1b ro := rfl
  rw [hG1b] at hSem
  exact lkSfV2X64_tcSccCert_le_kissatCanonΓ ro (nm := "lk_tc_whnf")
    ktcx_lk_tc_whnf_mem_tcEngine (as := [i64, i64]) (bs := [i64])
    (xs := (cfgMs.tc, e, ())) (m := m) (Q := Q) (X := fun _ _ _ _ => False) hSem

/-- **ZERO-`hToCic` Real Compiled `1,345`-Fn `lkSfV2KissatX64Img` (`lkSfV2X64CanonΓ ro`) Live
Kissat HIT Soundness for `lk_tc_is_def_eq`
(`lkSfV2KissatX64_tcIsDefEq_mvKissatCic_noCicHyp_canonΓ_sound`):**
instantiates `v2KissatToCic_tcIsDefEq_noCicHyp_compiled_sound` onto the real compiled `8 MiB`
x86-64 `lkSfV2TcX64BudgetApi` + `lkSfV2TcX64PlainBudgetApi` and lifts directly into
**`lkSfV2X64CanonΓ ro "lk_tc_is_def_eq"`** with **ZERO `hToCic`, ZERO `hHitToDyn`, ZERO `hPrfTy`,
ZERO `hCb`, ZERO `hCbBind`, ZERO `hJitExec`, ZERO `hTc4`, ZERO `hΓ₀`, ZERO `TcLowerCicInvH`**! -/
theorem lkSfV2KissatX64_tcIsDefEq_mvKissatCic_noCicHyp_canonΓ_sound
    (ro : RoState)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv (fun _ => 0) okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec t s : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d : Nat}
    {t' s' Aty : VExpr} {m : Mem 64} {Q : Post [i32]}
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pAccelCb)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hRecs : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
      V2KissatPinnedEnvRecsOk bud env)
    (hAty : Aty = .const vNameUInt64W [] ∨ Aty = .const vNameNat [])
    (hProofShape : ∀ tE symBs b0 b1 workCap proofExpr,
      LiveExprIn H t tE →
      tE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
        symBs b0 b1 workCap proofExpr →
      (symBs = "bv_solve_bytes_buf".toUTF8.data.toList ∧
       proofExpr = .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []) ∨
      (∃ (prfNm : LkName) (ci : LkConstInfo),
        proofExpr = .const prfNm [] ∧
        lkenv.find? prfNm = some ci ∧
        ci.toConstantVal.levelParams = [] ∧
        ci.toConstantVal.type.eqv
          (lkMkAppSpine (.const (lkStrName1 "NativeBinWp") [])
            [.lit (.strVal symBs),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b0.data.toList))),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b1.data.toList))),
             .lit (.natVal workCap)]) = true ∧
        bud.okConst (lkNameToVName prfNm) []))
    (hEmpAt : ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
        (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
        (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
      let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfgMs.R_env R p
      let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
      khdCsEmptyWhnfDefEq cs ∧
      (sfGetMap cs .inferOnly).cap = 0#64 ∧ (sfGetMap cs .inferOnly).es = [] ∧
      F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
      SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32 H_real R_ext A_ext mExt ∧
      SfEnvCovPinned cfgMs H_real mEnv ∧
      RawBaseFramedIn cfgMs rawBase mEnv ∧ LkHeapStrictSub H H_real (rcSupp R_tot) ∧
      (∀ p, rawBase p = none ∨ A_ext p = none) ∧
      (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_base p = none ∨ A p = none) ∧
      LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
      (∀ p ex, LiveExprIn H_real p ex → lkMDataDepth ex ≤ cfgMs.M ∧ LkExprEmptyMData ex) ∧
      LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
      (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
      LkRcInv H_real R_tot ∧ (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
      SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ 9 ∧
      (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
      LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
      lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
      (dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H_real dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfgMs.R_env) dyn.lpP))) ∧
      LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
      (LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m)
    (hdt : denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H .empty t t')
    (hds : denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H .empty s s')
    (hRT : RcReachMs cfgMs.R_env R H t) (hRS : RcReachMs cfgMs.R_env R H s)
    (htT : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t' Aty)
    (hGoal : ∃ tE lS fnNm tyNm,
      LiveExprIn H t tE ∧ LiveExprIn H s (.lit lS) ∧
      3 ≤ lkExprAppNumArgs tE ∧ lkExprGetAppFn tE = .const fnNm [] ∧ fnNm ≠ tyNm ∧
      fnNm ≠ .str (.str .anonymous "Quot".toUTF8.toList) "lift".toUTF8.toList ∧
      fnNm ≠ .str (.str .anonymous "Quot".toUTF8.toList) "ind".toUTF8.toList ∧
      (∀ cinfo, lkenv.find? fnNm = some cinfo →
        ∃ dv, cinfo = .defnInfo dv ∧ dv.toConstantVal.levelParams = [] ∧
          khdHasPiSpineToConst (lkExprAppNumArgs tE) tyNm dv.toConstantVal.type) ∧
      (∀ cinfo, lkenv.find? tyNm = some cinfo →
        cinfo.toConstantVal.levelParams = [] ∧
        ∃ u, cinfo.toConstantVal.type = .sort u ∧ u.isAlwaysZero = false))
    (hQ : ∀ res H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' R A F d 9 m' →
      (res = 1#32 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t' s' Aty) →
      Q (res, ()) m') :
    lkSfV2X64CanonΓ ro "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False) := by
  have h1bM := ktcx_canon1bPlain_postMono ro
  have hPlainSemM := linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1bM
  have hSem := (v2KissatToCic_tcIsDefEq_noCicHyp_compiled_sound
    lkSfV2TcX64BudgetApi lkSfV2TcX64PlainBudgetApi ro
    (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (ktcx_nativeBins_mono ro) (ktcx_accelCodeSpec_mono ro)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (by decide) cfg cfgMs hCfgEq hTr hmE
    (lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128))
    hHooksNe hCb0
    (fun xs m0 Q0 _ hcb =>
      ⟨hCbAddr, rfl, rfl, ktcx_accelCbEnv_le_canonPlain ro _ _ _ xs m0 Q0 _ hcb⟩)
    hEnvPin hEnvPinOut hHeapPinOut hPinsEq hEvEq hRecs hAty hProofShape
    hEmpAt hdt hds hRT hRS htT hGoal hQ).1
  have hG1b : foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
      (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns = lkSfV2X64CanonΓ1b ro := rfl
  rw [hG1b] at hSem
  exact lkSfV2X64_tcSccCert_le_kissatCanonΓ ro (nm := "lk_tc_is_def_eq")
    ktcx_lk_tc_is_def_eq_mem_tcEngine (as := [i64, i64, i64]) (bs := [i32])
    (xs := (cfgMs.tc, t, s, ())) (m := m) (Q := Q) (X := fun _ _ _ _ => False) hSem

/-- **Real Compiled `8 MiB` x86-64 `lkSfV2KissatX64Img` Theorem for `lk_sf_v2_ad_is_def_eq` &
`lk_sf_v2_check_file_mode_v_with_jit` (`lkSfV2KissatX64_adIsDefEq_noCicHyp_x64_sound`):**
combines on the SAME real compiled `1,345`-fn `670 KB` `lkSfV2KissatX64Img` binary:
1. Direct `8 MiB` `x64Target.FnSpecGen` for `"lk_sf_v2_check_file_mode_v_with_jit"`
   (`lkSfV2KissatX64_modeVWithJit_fnSpecGen_8M`, `0` stage-WP hyps!),
2. Exact lifting of `v2KissatToCic_adIsDefEq_compiled_sound` directly into
   **`lkSfV2X64CanonΓ ro "lk_sf_v2_ad_is_def_eq"`**! -/
theorem lkSfV2KissatX64_adIsDefEq_noCicHyp_x64_sound
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
      lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
    let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
    x64Target.FnSpecGen h (some ro)
      (x64Target.mach.labelAddr h "lk_sf_v2_check_file_mode_v_with_jit")
      (lkSfV2X64CanonΓ ro "lk_sf_v2_check_file_mode_v_with_jit"
        [i64, i64, i64, i64, i64, i64] [i32])
      (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0 ∧
    ∀ {S_clr : Spec [i64] []} {S_mal : Spec [i64, i64] [i64]}
      {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
      {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
      {S_de : Spec [i64, i64, i64] [i32]},
      let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
        (fun G => lkSfV2TcX64SccCert.sem G) (lkSfV2X64CanonΓ1b ro)
      SpecMono S_clr → SpecMono S_mal → SpecMono S_init →
      SpecMono S_dest → SpecMono S_free → SpecMono S_de →
      Γ2.Has "lk_tc_state_clear_caches" S_clr →
      Γ2.Has "c0_mheap_malloc" S_mal →
      Γ2.Has "lk_tc_init" S_init →
      Γ2.Has "lk_inc" lkIncSpec →
      Γ2.Has "lk_tc_destroy" S_dest →
      Γ2.Has "c0_mheap_free" S_free →
      Γ2.Has "lk_tc_is_def_eq" S_de →
      (lkSfV2X64CanonΓ ro).Has "lk_sf_v2_ad_is_def_eq"
        (lkSfAdIsDefEqSpec (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init)
          S_de (lkSfFreeTcSpec S_dest S_free)) := by
  intro h ro
  refine ⟨lkSfV2KissatX64_modeVWithJit_fnSpecGen_8M baseAddr halign hfit,
    fun hClrM hMalM hInM hDM hFM hDeM hClr hMal hInit hInc hDest hFree hDe xs m Q X hSpec => ?_⟩
  exact (lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode ro lkSfBotCodeSpec).2.1 _ _ _ xs m Q X
    (v2KissatToCic_adIsDefEq_compiled_sound ro lkSfBotCodeSpec
      (fun G => lkSfV2TcX64SccCert.sem G) (lkSfV2X64CanonΓ1b ro)
      hClrM hMalM hInM hDM hFM hDeM hClr hMal hInit hInc hDest hFree hDe xs m Q X hSpec)

/-! ## 3. Compile-Time `MetaM`-Verified 0-Hyp Constructive X64 Master Witness -/

/-- **Compile-Time `MetaM`-Verified ZERO-Hypothesis (`raw & whnf isForall = false`) Constructive
X64 Master Witness (`lkSfV2LiveKissatToCicX64_zero_hyp_witness`):**
unconditionally certifies (ZERO binders!) on the real compiled `1,345`-fn `lkSfV2KissatX64Img`:
1. Direct `Amd64.Native.byteSemRoRel8M` for `"bv_solve_bytes_buf"` inside `lkSfV2KissatX64Img`
   (`2048 B` stack, `bvSolveBufPost`), plus `lkSfV2AdX64Cert.bound "lk_sf_v2_ad_is_def_eq" ≤ 8 MiB`
   and `bvSolveBufDom 8192 = true` on `eXor`, `eUnsat`, and SAT control,
2. Full `v2KissatToCic_archFree_zero_hyp_witness`: concrete 12-pin `(envKissatStrLit,
   lkenvKissatStrLit)` + `v2KissatToCic_of_trEnvCastB_pins_ctorProof` inhabitation on `eUnsat`
   + candid obstruction + `eXor` (`∀ x : BitVec 8, (x ^^^ x) = 0#8`) + SAT negative control +
   live `hits = 0 → 1`! -/
theorem lkSfV2LiveKissatToCicX64_zero_hyp_witness :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M (bvSolveBufDom 8192)
      "bv_solve_bytes_buf" (bvSolveBufAbi 8192) bvSolveBufPost ∧
    lkSfV2AdX64Cert.bound "lk_sf_v2_ad_is_def_eq" ≤ maxNativeStack8M ∧
    NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf" ≤ 2048 ∧
    bvSolveBufDom 8192 #[kissatXorSelfProgBytes, kissatFuelBytes] = true ∧
    bvSolveBufDom 8192 #[kissatUnsatProgBytes, kissatFuelBytes] = true ∧
    bvSolveBufDom 8192 #[kissatSatProgBytes, kissatFuelBytes] = true ∧
    (let eXor : LkExpr := lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
      [.lit (.strVal "bv_solve_bytes_buf".toUTF8.toList),
       lkV2BaMkApp (.lit (.natVal kissatXorSelfProgNat)),
       lkV2BaMkApp (.lit (.natVal kissatFuelNat)),
       .lit (.natVal kissatWorkCap8K),
       .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []]
     let eUnsat : LkExpr := lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
      [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
       lkV2BaMkApp (.lit (.natVal kissatUnsatProgNat)),
       lkV2BaMkApp (.lit (.natVal kissatFuelNat)),
       .lit (.natVal kissatWorkCap8K),
       .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []]
     let eUnsatV : VExpr := VExpr.apps (.const vNameEvalNativeBinRc [])
      [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
       vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit kissatWorkCap8K,
       .const vNameNativeBinWpCtor []]
     let mvM : UnivModeVBlob :=
      { rslWpName := none, evalWpName := some (lkStrName1 "evalNativeBinRc")
      , resOkHead := none, prodMkHead := none, csWithinHead := none
      , csHead := some (.const (lkStrName1 "NativeBinWp") [])
      , pins := (kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩ }
     let xorBA : ByteArray := ByteArray.mk kissatXorSelfProgBytes.toArray
     let satBA : ByteArray := ByteArray.mk kissatSatProgBytes.toArray
     (∃ budSub8 bud8,
       WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 envKissatStrLit ocKissat10 ∧
       TrEnvCastB (fun k => k ≤ 8) budSub8 bud8 envKissatStrLit ocKissat10 lkenvKissatStrLit ∧
       lkSfEnvPassesPins lkenvKissatStrLit (kwPinSpecs kissatWorkCap8K 20) ∧
       V2KissatPinnedEnvRecsOk bud8 envKissatStrLit ∧
       TrExprS envKissatStrLit lkenvKissatStrLit [] .empty eUnsat eUnsatV ∧
       HasTypeCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
         eUnsatV (.const vNameUInt64W []) ∧
       IsDefEqCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
         eUnsatV (trNatLit 20) (.const vNameNat []) ∧
       LkDefEqRel lkenvKissatStrLit eUnsat (.lit (.natVal 20)) ∧
       (∀ H' res, V2KissatLiveNb5Hit lkenvKissatStrLit mvM H' eUnsat res →
         V2MvKissatCicHitB8 v2KissatLitNbCodec bud8 envKissatStrLit ocKissat10
           lkenvKissatStrLit (fun _ => 0) [] .empty
           (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H' eUnsat res ∧
         V2DynHitSoundB8 (bud := bud8) (env := envKissatStrLit) (oc := ocKissat10)
           (lkenv := lkenvKissatStrLit) (v := fun _ => 0) (lps := []) (Δ := .empty)
           (lkSfEnvPassesPins lkenvKissatStrLit (kwPinSpecs kissatWorkCap8K 20)) H' eUnsat res) ∧
       (∀ H' res,
         ¬ V2MvKissatCicHitB8 v2KissatLitNbCodec bud8 envKissatStrLit ocKissat10
             lkenvKissatStrLit (fun _ => 0) [] .empty
             (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H'
             (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
               [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
                lkV2BaMkApp (.lit (.natVal (encodeBytesU8 satBA.data.toList))),
                lkV2BaMkApp (.lit (.natVal (encodeBytesU8 kissatFuelBA.data.toList))),
                .lit (.natVal kissatWorkCap8K), .lit (.natVal 0)]) res)) ∧
     (BVProg.parse kissatXorSelfProgBytes = some kissatXorSelfExpr ∧
      kissatXorSelfExpr.Unsat ∧
      tcNoLitProjMData eXor = false ∧ lkExprIsGround eXor = true ∧
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin xorBA kissatFuelBA 8192 rc ∧
        (rc = (20 : UInt64) → kissatXorSelfExpr.Unsat)) ∧
     (tcNoLitProjMData eUnsat = false ∧ lkExprIsGround eUnsat = true ∧
      (3 ≤ lkExprAppNumArgs eUnsat ∧
       lkExprGetAppFn eUnsat = .const (lkStrName1 "evalNativeBinRc") [] ∧
       lkStrName1 "evalNativeBinRc" ≠ lkStrName1 "UInt64" ∧
       lkStrName1 "evalNativeBinRc" ≠
         .str (.str .anonymous "Quot".toUTF8.toList) "lift".toUTF8.toList ∧
       lkStrName1 "evalNativeBinRc" ≠
         .str (.str .anonymous "Quot".toUTF8.toList) "ind".toUTF8.toList ∧
       (∀ cinfo, lkenvKissatStrLit.find? (lkStrName1 "evalNativeBinRc") = some cinfo →
         ∃ dv, cinfo = .defnInfo dv ∧ dv.toConstantVal.levelParams = [] ∧
           khdHasPiSpineToConst (lkExprAppNumArgs eUnsat) (lkStrName1 "UInt64")
             dv.toConstantVal.type) ∧
       (∀ cinfo, lkenvKissatStrLit.find? (lkStrName1 "UInt64") = some cinfo →
         cinfo.toConstantVal.levelParams = [] ∧
         ∃ u, cinfo.toConstantVal.type = .sort u ∧ u.isAlwaysZero = false)) ∧
      evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" kissatUnsatBA kissatFuelBA 8192
        bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20 ∧
      NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA 8192 (20 : UInt64)) ∧
     (BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧
      ¬ kissatSatExpr.Unsat ∧
      ∃ rcs : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin satBA kissatFuelBA 8192 rcs ∧
        rcs ≠ (20 : UInt64)) ∧
     (let hooks : BitVec 64 := 0x10000#64
      let cb : BitVec 64 := 0x20000#64
      let cbCtx : BitVec 64 := 0x30000#64
      let ePtr : BitVec 64 := 0x10030#64
      let argPtr : BitVec 64 := 0x10050#64
      let outPtr : BitVec 64 := 0x10060#64
      let eHdr : LeanObjHdr := { rc := 1#32, csSz := 0#16, other := 2#8, tag := 5#8 }
      let aHdr : LeanObjHdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := 9#8 }
      let rHdr : LeanObjHdr := { rc := 1#32, csSz := 0#16, other := 1#8, tag := 9#8 }
      let Ψ : CodeSpecEnv := fun p as bs _ m Q _ =>
        p = cb ∧ [i64, i64, i64, i64] = as ∧ ∃ (hb : [i64] = bs), (hb ▸ Q) (outPtr, ()) m
      let Γ : Env := fun g as bs xs m Q X =>
        (g = "lk_is_scalar" ∧ ∃ (ha : [i64] = as) (hb : [i32] = bs),
          lkIsScalarSpec (ha ▸ xs) m (hb ▸ Q) X) ∨
        (g = "lk_obj_tag" ∧ ∃ (ha : [i64] = as) (hb : [i32] = bs),
          lkObjTagSpec (ha ▸ xs) m (hb ▸ Q) X) ∨
        (g = "lk_expr_is_ground" ∧ ∃ (ha : [i64] = as) (hb : [i32] = bs),
          lkExprIsGroundSpec (ha ▸ xs) m (hb ▸ Q) X) ∨
        (g = "lk_ctor_get" ∧ ∃ (ha : [i64, i32] = as) (hb : [i64] = bs),
          lkCtorGetSpec (ha ▸ xs) m (hb ▸ Q) X) ∨
        (g = "lk_dec" ∧ ∃ (ha : [i64, i64] = as) (hb : [i32] = bs),
          lkDecCoreSpec (ha ▸ xs) m (hb ▸ Q) X)
      ∃ (m0 : Mem 64),
        (lkAccelHooksMem hooks cb cbCtx 0#32 1#32 0#64 0#64 0#64 ⋆
         LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ cell64 (ePtr + 8#64) 0#64 ⋆
         cell64 (ePtr + 16#64) argPtr ⋆ cell64 (ePtr + 24#64) 0#64 ⋆
         LeanObjHdr.bytesRep.atPtr argPtr aHdr ⋆ cell64 (argPtr + 8#64) 0#64 ⋆
         LeanObjHdr.bytesRep.atPtr outPtr rHdr ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
         cell64 (outPtr + 16#64) 0#64) m0 ∧
        Func.wpRoInd RoState.empty Γ Ψ TypeChecker.AccelHook.lk_cpp0_try_reduce_accel.body
          (0x5000#64, 0x6000#64, hooks, ePtr, ()) m0
          (fun (r, ()) m3 =>
            r = outPtr ∧
            (∃ R3, (lkAccelHooksMem hooks cb cbCtx 0#32 1#32 1#64 0#64 0#64 ⋆ R3) m3) ∧
            evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
              kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20)
          (fun _ _ _ _ => False))) := by
  have hFuelL : kissatFuelBytes.length = 8 := by
    have h := kissatFuelBA_size
    change kissatFuelBytes.toArray.size = 8 at h
    rwa [List.size_toArray] at h
  exact ⟨(lkSfV2KissatX64_bvSolve_noCicHyp_byteSemRoRel8M 8192).1,
    lkSfV2AdX64Cert.bound_le_max "lk_sf_v2_ad_is_def_eq",
    NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
    ktcx_bvSolve_dom_check
      (by rw [kissatXorSelfProgBytes_length, hFuelL]; unfold maxNativeArenaBytes; decide),
    ktcx_bvSolve_dom_check
      (by rw [kissatUnsatProgBytes_length, hFuelL]; unfold maxNativeArenaBytes; decide),
    ktcx_bvSolve_dom_check
      (by rw [kissatSatProgBytes_length, hFuelL]; unfold maxNativeArenaBytes; decide),
    v2KissatToCic_archFree_zero_hyp_witness⟩

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``lkSfV2LiveKissatToCicX64_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "lkSfV2LiveKissatToCicX64_zero_hyp_witness must have 0 binders!"
  Lean.logInfo "Lk4fSfV2LiveKissatToCicX64Test OK: 0-hyp (raw & whnf isForall = false) verified!"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfV2KissatX64_bvSolve_noCicHyp_byteSemRoRel8M
  , ``lkSfV2KissatX64_tcWhnf_mvKissatCic_noCicHyp_canonΓ_sound
  , ``lkSfV2KissatX64_tcIsDefEq_mvKissatCic_noCicHyp_canonΓ_sound
  , ``lkSfV2KissatX64_adIsDefEq_noCicHyp_x64_sound
  , ``lkSfV2LiveKissatToCicX64_zero_hyp_witness ]

#assert_std3 lkSfV2KissatX64_bvSolve_noCicHyp_byteSemRoRel8M
#assert_std3 lkSfV2KissatX64_tcWhnf_mvKissatCic_noCicHyp_canonΓ_sound
#assert_std3 lkSfV2KissatX64_tcIsDefEq_mvKissatCic_noCicHyp_canonΓ_sound
#assert_std3 lkSfV2KissatX64_adIsDefEq_noCicHyp_x64_sound
#assert_std3 lkSfV2LiveKissatToCicX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2LiveKissatToCicX64Test
