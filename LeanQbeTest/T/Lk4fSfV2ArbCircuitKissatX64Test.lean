/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatDefEq
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatWitEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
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
# Arbitrary-Circuit ZERO-`hToCic` Live Kissat X64 Verification on `lkSfV2KissatX64Img`
(`Lk4fSfV2ArbCircuitKissatX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` explicit
`public import`s), `<= std3`, `100%` direct `#assert_std3` + `checkAllowedAxioms`, `0` `sorry`,
`0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**, and compile-time `MetaM` guard verifying BOTH raw `ci.type.isForall = false`
AND `(← Lean.Meta.whnf ci.type).isForall = false` on `lkSfV2ArbCircuitKissatX64_zero_hyp_witness`!

Couples arbitrary-circuit `UnivV2ArbCircuitKissat{Pin,Base,Whnf,DefEq,WitEnv}` directly to the
**REAL compiled `1,345`-function, `8 MiB`-stack Kissat-enabled x86-64 binary `lkSfV2KissatX64Img`**
with **ZERO `hToCic`, ZERO `hHitToDyn`, ZERO `hPrfTy`, ZERO `hCb`**:

1. **`lkSfV2ArbCircuitKissatX64_bvSolve_byteSemRoRel8M`**: arbitrary-circuit
   `Amd64.Native.byteSemRoRel8M` on `"bv_solve_bytes_buf"` inside `lkSfV2KissatX64Img`
   (`obs.rc = 20#64 → e.Unsat` AND `¬ e.Unsat → obs.rc ≠ 20#64`).
2. **`lkSfV2ArbCircuitKissatX64_tcWhnf_zeroToCic_canonΓ_sound`**: universal arbitrary-circuit
   `(progBytes, fuelBytes, pinWorkCap, stubRet)` ZERO-`hToCic` real compiled
   `lkSfV2X64CanonΓ ro "lk_tc_whnf"` live Kissat HIT soundness.
3. **`lkSfV2ArbCircuitKissatX64_tcIsDefEq_zeroToCic_canonΓ_sound`**: universal arbitrary-circuit
   `(progBytes, fuelBytes, pinWorkCap, stubRet)` ZERO-`hToCic` real compiled
   `lkSfV2X64CanonΓ ro "lk_tc_is_def_eq"` live Kissat HIT soundness.
4. **`lkSfV2ArbCircuitKissatX64_tcIsDefEq_claim20_canonΓ_sound`**: arbitrary-circuit
   `claimRet = 20` compiled `lkSfV2X64CanonΓ ro "lk_tc_is_def_eq"` UNSAT soundness
   (`res = 1#32 → e.Unsat`) AND SAT non-forgeability (`¬ e.Unsat → res ≠ 1#32`).
5. **`lkSfV2ArbCircuitKissatX64_adIsDefEq_zeroToCic_x64_sound`**: real compiled `8 MiB` x86-64
   `x64Target.FnSpecGen` for `"lk_sf_v2_check_file_mode_v_with_jit"` on `lkSfV2KissatX64Img`,
   united with `v2ArbKissat_adIsDefEq_zeroToCic_sound` in
   `lkSfV2X64CanonΓ ro "lk_sf_v2_ad_is_def_eq"`.
6. **`lkSfV2ArbCircuitKissatX64_zero_hyp_witness`**: compile-time `MetaM`-verified `0`-hyp X64
   multi-circuit witness simultaneously instantiating ALL THREE real circuits on
   `lkSfV2KissatX64Img` (`kissatXorSelfProgBytes` [`144` B], `kissatUnsatProgBytes` [`168` B],
   AND SAT negative control `kissatSatProgBytes` [`104` B])!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2ArbCircuitKissatX64Test

open _root_.Std _root_.Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.Examples
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Env.Spec Env.ProofsWhnf Env.DeclCicBridge
open Spec Spec.Model Spec.Consistency Spec.TcEnvMetaCastCore
open TypeChecker.EngineWpState (SpecMono)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.ConcreteWitnesses SingleFile.KissatWitness
open SingleFile.NativeBinWp SingleFile.NativeBinMulti
open SingleFile.FullWpCanon SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp7 SingleFile.UnivDecodeHelpersWp8
open SingleFile.UnivKissat10ModeVStepsAccel (kissatUnsatBA kissatFuelBA kissatFuelBA_size)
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
open SingleFile.UnivV2PinDynSem
open SingleFile.UnivV2KissatSoundCbExec (lkEnvCovPinsCacheSound)
open SingleFile.UnivV2KissatSoundCb (SfV2KissatSoundExtInv V2KissatLiveNb5Hit)
open SingleFile.UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec)
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv lkSfV2CbAll_fns)
open SingleFile.UnivV2LiveKissatHitDefEqBase (khdCsEmptyWhnfDefEq khdHasPiSpineToConst)
open SingleFile.UnivV2LiveKissatToCicBase (v2KissatLitNbCodec)
open SingleFile.UnivV2PostIndLpiDom (v2PiLpiStream)
open SingleFile.UnivV2ArbCircuitKissatPin
open SingleFile.UnivV2ArbCircuitKissatBase
open SingleFile.UnivV2ArbCircuitKissatWhnf
open SingleFile.UnivV2ArbCircuitKissatDefEq
open SingleFile.UnivV2ArbCircuitKissatWitEnv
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

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2ArbCircuitKissatX64Test"

/-! ## 0. Private Export, Infix, Monotonicity, & `sfV2AccelCbEnv` → `lkSfV2X64CanonΓPlain` -/

private theorem akx_bvSolve_mem_roExports : "bv_solve_bytes_buf" ∈ lkSfV2RoExports := by decide

private theorem akx_lk_tc_whnf_mem_tcEngine :
    "lk_tc_whnf" ∈ lkSfTcEngine_fns.map Fn.name := by
  have hCore : TypeChecker.Whnf.lk_tc_whnf ∈ TypeChecker.EngineWpCore2.lkTcCoreRecFns := by
    unfold TypeChecker.EngineWpCore2.lkTcCoreRecFns
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  exact List.mem_map_of_mem (UnivTcBudgetStepSoundBase.lkTcFullRecMod_fns_sub_l2 _
    (TypeChecker.EngineWpFullRec.lkTcFullRecMod_mem_core hCore))

private theorem akx_lk_tc_is_def_eq_mem_tcEngine :
    "lk_tc_is_def_eq" ∈ lkSfTcEngine_fns.map Fn.name := by
  have hCore : TypeChecker.DefEq.lk_tc_is_def_eq ∈ TypeChecker.EngineWpCore2.lkTcCoreRecFns := by
    unfold TypeChecker.EngineWpCore2.lkTcCoreRecFns
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  exact List.mem_map_of_mem (UnivTcBudgetStepSoundBase.lkTcFullRecMod_fns_sub_l2 _
    (TypeChecker.EngineWpFullRec.lkTcFullRecMod_mem_core hCore))

private theorem akx_bvSolveBufAbi_scratchWellFormed (workCap : Nat) :
    (bvSolveBufAbi workCap).scratchWellFormed = true := by
  simp [bvSolveBufAbi, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]

private theorem akx_bvSolveBuf_fnSpecRo_of_built (baseAddr : Int64)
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

private theorem akx_bvSolve_dom_check {b0 b1 : List UInt8} {workCap : Nat}
    (hsum : b0.length + b1.length + workCap ≤ maxNativeArenaBytes) :
    bvSolveBufDom workCap #[b0, b1] = true := by
  unfold bvSolveBufDom nativeArenaDom NativeAbi.guardDom
  simp only [bvSolveBufAbi, NativeAbi.ofArgs, NativeAbi.wellFormed, NativeAbi.outsWellFormed,
    List.toList_toArray, List.size_toArray, List.all_cons, List.all_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨⟨by decide, by simp⟩, hsum⟩

private theorem akx_tcNames_iff (s : Sym) :
    s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem akx_tcPlainNames_eq :
    lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name =
      lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  rw [lkSfV2TcX64PlainBudgetMod_fns_scc_eq, lkSfV2TcX64BudgetMod_fns_scc_eq]

private theorem akx_nativeBins_mono (ro : RoState) :
    ∀ p a b, SpecMono (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b) := by
  intro p a b xs m Q1 Q2 X1 X2 h hPQ
  dsimp only [lkSfNativeBinsCodeSpec] at h ⊢
  rcases h with ⟨bin, hbin, rfl, rfl, hca, hsp⟩
  refine ⟨bin, hbin, rfl, rfl, hca, ?_⟩
  rcases hsp with ⟨b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hcont⟩
  exact ⟨b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm,
    fun m' hm' => hPQ _ _ (hcont m' hm')⟩

private theorem akx_sfCanonΓL1_postMono (M : Module) (ro : RoState) :
    EnvPostMono (sfCanonΓL1 M ro) := by
  unfold sfCanonΓL1
  exact foldFnEnv_postMono ro sfBotCodeSpec M.fns (fun _ _ _ _ _ _ _ _ _ h => False.elim h)

attribute [local irreducible] sfCanonΓL1

private theorem akx_canon1bPlain_postMono (ro : RoState) :
    EnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
  foldFnEnv_postMono ro sfBotCodeSpec lkSfAccHookMod.fns (akx_sfCanonΓL1_postMono lkSfRtLiveMod ro)

attribute [local irreducible] sfCanonΓ1bPlain

private theorem akx_canonPlain_postMono (ro : RoState) :
    EnvPostMono (lkSfV2X64CanonΓPlain ro) := by
  have h1b := akx_canon1bPlain_postMono ro
  have h2 : EnvPostMono (sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro) :=
    extendSemEnv_postMono _ h1b
      (linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1b)
  unfold lkSfV2X64CanonΓPlain
  exact foldFnEnv_postMono ro _ _ (foldFnEnv_postMono ro _ _ (foldFnEnv_postMono ro _ _
    (foldFnEnv_postMono ro _ _ h2)))

private theorem akx_accelCodeSpec_mono (ro : RoState) :
    ∀ p a b, SpecMono (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro p a b) := by
  intro p a b xs m Q1 Q2 X1 X2 h hPQ
  dsimp only [lkSfV2AccelCodeSpec] at h ⊢
  rcases h with ⟨hca, rfl, rfl, hcall⟩
  have hXf : EnvXFree (lkSfV2X64CanonΓPlain ro) := by
    unfold lkSfV2X64CanonΓPlain; exact foldFnEnv_xFree _ _ _ _
  exact ⟨hca, rfl, rfl,
    hXf _ _ _ xs m Q2 X1 X2 (akx_canonPlain_postMono ro _ _ _ xs m Q1 Q2 X1 hPQ hcall)⟩

private theorem akx_wpRoInd_lift {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} {e : Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hΓ : Env.le Γ₁ Γ₂) (hΨ : ∀ p a b x m0 Q0 X0, Ψ₁ p a b x m0 Q0 X0 → Ψ₂ p a b x m0 Q0 X0)
    (h : wpRoInd ro Γ₁ Ψ₁ Q X e m) : wpRoInd ro Γ₂ Ψ₂ Q X e m :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro)
    (fun g a b x m0 Q0 _ hg => hΓ g a b x m0 Q0 _ hg) hΨ
    (fun _ _ hp => hp) (fun _ _ _ _ hx => hx) _ m h

private theorem akx_foldFnEnv_le_code {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) (hΨ : ∀ p a b x m Q X, Ψ₁ p a b x m Q X → Ψ₂ p a b x m Q X) :
    ∀ (fs : List Fn), Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs)
  | [] => fun g a b xs m Q _ h => hle g a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs => by
    have hstep : Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
      intro g a b xs m Q _ h; dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢; rcases h with ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, akx_wpRoInd_lift hle hΨ hwp⟩
      · rw [ite_eq_right hnm] at h ⊢; exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact akx_foldFnEnv_le_code hstep hΨ fs

mutual
private theorem akx_wpRoInd_noCallInd_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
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
    exact Op.wp_mono (fun r => akx_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m) h
  | roAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp, akx_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | fnAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp, akx_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | load _ _ hk =>
    intro Q X m ⟨v, hv, h⟩; exact ⟨v, hv, akx_wpRoInd_noCallInd_aux hΓ (hk v ()) hno m h⟩
  | store _ _ hk => intro Q X m ⟨hok, h⟩; exact ⟨hok, akx_wpRoInd_noCallInd_aux hΓ hk hno _ h⟩
  | call _ _ hk => intro Q X m ⟨P, E, hc, hP, hE⟩; exact ⟨P, E, hΓ _ _ _ _ _ _ _ hc,
      fun r m' hr => akx_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callTable _ _ _ hk => intro Q X m ⟨f, hf, P, E, hc, hP, hE⟩; exact ⟨f, hf, P, E,
      hΓ _ _ _ _ _ _ _ hc,
      fun r m' hr => akx_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callInd _ _ _ => simp [exprNoCallInd] at hno
  | @stackalloc _ _ _ _ _ _ _ _ _ hbody hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hd mall hm done hdone =>
      akx_wpRoInd_noCallInd_aux hΓ (hbody p () done ()) hno.1 mall
        (h p bs hal hlen hd mall hm done fun res mout ⟨m', hm', hk'⟩ => hdone res mout
          ⟨m', hm', akx_wpRoInd_noCallInd_aux hΓ (hk res (Tup.units _)) hno.2 m' hk'⟩)⟩
  | jnz _ ht he =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m ⟨h1, h2⟩
    exact ⟨fun c => akx_wpRoInd_noCallInd_aux hΓ ht hno.1 m (h1 c),
      fun c => akx_wpRoInd_noCallInd_aux hΓ he hno.2 m (h2 c)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ h; exact h
  | @group _ _ _ _ _ _ _ hbs hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m h Js hcl
    refine akx_wpRoInd_noCallInd_aux hΓ (hk Js (Tup.units _)) hno.2 m (h Js ?_)
    rw [closedRoInd_iff] at hcl ⊢; intro _ i xs m' hb
    exact hcl i xs m' (akx_wpRoInd_noCallInd_blocks hΓ (hbs Js (Tup.units _)) hno.1 i xs m' hb)

private theorem akx_wpRoInd_noCallInd_blocks {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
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
    | here => exact akx_wpRoInd_noCallInd_aux hΓ (hb xs (Tup.units _)) hno.1 m h
    | there i' => exact akx_wpRoInd_noCallInd_blocks hΓ hbs hno.2 i' xs m h
end

private theorem akx_foldFnEnv_noCallInd_le {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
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
        exact ⟨ha, hr, akx_wpRoInd_noCallInd_aux hle
          (hfWf Val (fun _ => Unit) Cont (fun _ => Unit) (ha ▸ xs) (Tup.units f.as)) hfNo m hwp⟩
      · rw [ite_eq_right hnm] at h ⊢; exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact akx_foldFnEnv_noCallInd_le hstep fs (fun g hg => hwf g (List.mem_cons_of_mem _ hg))

private theorem akx_accelCbEnv_le_canonPlain (ro : RoState) :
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
      rw [ite_eq_left (akx_tcPlainNames_eq ▸ (akx_tcNames_iff g).mpr hm)]; exact h
    · rw [ite_eq_right hm] at h
      rw [ite_eq_right (fun h' => hm ((akx_tcNames_iff g).mp (akx_tcPlainNames_eq ▸ h')))]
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
  have h1 := akx_foldFnEnv_le_code (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (Ψ₂ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) hBaseEq (fun _ _ _ _ _ _ _ h => h)
    lkSfV2NbHelperMod.fns
  have h2 := akx_foldFnEnv_noCallInd_le (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (Ψ₂ := lkSfBotCodeSpec)
    h1 lkSfV2SyncMod.fns hSyncNo
  have h3 := akx_foldFnEnv_le_code (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (Ψ₂ := lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro) h2
    (fun _ _ _ _ _ _ _ h => Or.inl h) lkSfV2CbCoreMod.fns
  exact akx_foldFnEnv_noCallInd_le (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (Ψ₂ := lkSfBotCodeSpec)
    h3 lkSfV2AccelCbMod.fns hAccNo

/-! ## 1. Arbitrary-Circuit `Amd64.Native.byteSemRoRel8M` on `lkSfV2KissatX64Img` -/

/-- **Arbitrary-Circuit Real x86-64 `Amd64.Native.byteSemRoRel8M` for `"bv_solve_bytes_buf"`
inside `lkSfV2KissatX64Img` (`lkSfV2ArbCircuitKissatX64_bvSolve_byteSemRoRel8M`):**
for ANY `(progBytes fuelBytes : List UInt8)` and `workCap : Nat` fitting within
`maxNativeArenaBytes` with `BVProg.parse progBytes = some e`:
1. `lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M (bvSolveBufDom workCap)
   "bv_solve_bytes_buf" (bvSolveBufAbi workCap) bvSolveBufPost`,
2. **UNSAT soundness:** `Returns ... obs → obs.rc = 20#64 → e.Unsat`,
3. **SAT non-forgeability:** `Returns ... obs → ¬ e.Unsat → obs.rc ≠ 20#64`! -/
theorem lkSfV2ArbCircuitKissatX64_bvSolve_byteSemRoRel8M (workCap : Nat) :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M (bvSolveBufDom workCap)
      "bv_solve_bytes_buf" (bvSolveBufAbi workCap) bvSolveBufPost ∧
    (∀ (progBytes fuelBytes : List UInt8) (e : BVLogicalExpr) (obs : NativeObs),
      progBytes.length + fuelBytes.length + workCap ≤ maxNativeArenaBytes →
      BVProg.parse progBytes = some e →
      lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "bv_solve_bytes_buf" (bvSolveBufAbi workCap) #[progBytes, fuelBytes] obs →
      (obs.rc = 20#64 → e.Unsat) ∧ (¬ e.Unsat → obs.rc ≠ 20#64)) := by
  have hok := RoImageOk.of_nxValid lkSfV2KissatX64Img_built.2.2.1
  have hspec : lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M (bvSolveBufDom workCap)
      "bv_solve_bytes_buf" (bvSolveBufAbi workCap) bvSolveBufPost := by
    refine x64_spec_byteSemRoRel8M_of_roBuild (nX := 0) lkSfV2KissatX64Img_built.1
      (by unfold maxNativeStack8M; omega : 2048 ≤ maxNativeStack8M)
      lkSfV2KissatAllX64Code_noBareRel (Nat.le_refl maxNativeArenaBytes)
      (hok.entry_ok "bv_solve_bytes_buf" akx_bvSolve_mem_roExports)
      (akx_bvSolveBufAbi_scratchWellFormed workCap) fun baseAddr halign hfit => ?_
    refine ⟨fun args m Q X => bvSolveBufUnit.bodyEnv "bv_solve_bytes_buf" qbe3Sig [i64] args m Q
        (fun g cs xs m' => X g (x64LegalTarget.legalSig cs) (encodeTup x64LegalTarget cs xs) m'),
      akx_bvSolveBuf_fnSpecRo_of_built baseAddr halign hfit, ?_⟩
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
  refine ⟨hspec, fun progBytes fuelBytes e obs hsum hparse hret => ?_⟩
  have hpost := RoCodeImage.post_of_returns hspec (akx_bvSolve_dom_check hsum) hret
  have hU : obs.rc = 20#64 → e.Unsat := fun h20 => hpost h20 (Nat.zero_lt_succ 1) e hparse
  exact ⟨hU, fun hnu h20 => hnu (hU h20)⟩

/-! ## 2. Universal Arbitrary-Circuit ZERO-`hToCic` Compiled X64 Theorems on `lkSfV2KissatX64Img` -/

attribute [local irreducible] lkSfV2X64CanonΓ

/-- **Universal Arbitrary-Circuit ZERO-`hToCic` Real Compiled `lkSfV2X64CanonΓ ro "lk_tc_whnf"`
Live Kissat HIT Soundness (`lkSfV2ArbCircuitKissatX64_tcWhnf_zeroToCic_canonΓ_sound`):**
for ANY `(progBytes fuelBytes : List UInt8) (pinWorkCap stubRet : Nat)` fitting within
`qbe3MaxBytes` with faithful `hStub`, lifts `v2ArbKissat_whnf_zeroToCic_sound` directly into
`lkSfV2X64CanonΓ ro "lk_tc_whnf"` on the real `1,345`-fn `lkSfV2KissatX64Img`! -/
theorem lkSfV2ArbCircuitKissatX64_tcWhnf_zeroToCic_canonΓ_sound
    (ro : RoState)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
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
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map
        fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hRecs : lkSfEnvPassesPins lkenv
        (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) →
      V2ArbKissatPinnedEnvRecsOk
        (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet bud env)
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
         (∃ (eE : LkExpr) (H_r : LkHeapMap) (rc : UInt64), LiveExprIn H e eE ∧
           lkSfEnvPassesPins lkenv
             (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) ∧
           V2KissatLiveNb5Hit lkenv mvM H_r eE r ∧
           rc.toNat = stubRet ∧
           NativeBinAlignedSlabIndep bvSolveVerifiedBin
             (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc ∧
           (rc = (20 : UInt64) → ∀ eB, BVProg.parse progBytes = some eB → eB.Unsat) ∧
           ((∃ eB, BVProg.parse progBytes = some eB ∧ ¬ eB.Unsat) → rc ≠ (20 : UInt64)) ∧
           LkDefEqRel lkenv eE (.lit (.natVal rc.toNat)))) ∧
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H' .empty r r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] e' r' Aty) →
      Q (r, ()) m') :
    lkSfV2X64CanonΓ ro "lk_tc_whnf" [i64, i64] [i64] (cfgMs.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have h1bM := akx_canon1bPlain_postMono ro
  have hPlainSemM := linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1bM
  have hSem := (v2ArbKissat_whnf_zeroToCic_sound
    lkSfV2TcX64BudgetApi lkSfV2TcX64PlainBudgetApi ro
    (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (akx_nativeBins_mono ro) (akx_accelCodeSpec_mono ro)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (by decide) hFit hStub cfg cfgMs hCfgEq hTr hmE
    (lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128))
    hHooksNe hCb0
    (fun xs m0 Q0 _ hcb =>
      ⟨hCbAddr, rfl, rfl, akx_accelCbEnv_le_canonPlain ro _ _ _ xs m0 Q0 _ hcb⟩)
    hEnvPin hEnvPinOut hHeapPinOut hPinsEq hEvEq hRecs hAty hProofShape
    hEmpAt hd hRE heT hAppOrEasy hQ).2.1
  have hG1b : foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
      (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns = lkSfV2X64CanonΓ1b ro := rfl
  rw [hG1b] at hSem
  exact lkSfV2X64_tcSccCert_le_kissatCanonΓ ro (nm := "lk_tc_whnf")
    akx_lk_tc_whnf_mem_tcEngine (as := [i64, i64]) (bs := [i64])
    (xs := (cfgMs.tc, e, ())) (m := m) (Q := Q) (X := fun _ _ _ _ => False) hSem

/-- **Universal Arbitrary-Circuit ZERO-`hToCic` Real Compiled `lkSfV2X64CanonΓ ro "lk_tc_is_def_eq"`
Live Kissat HIT Soundness (`lkSfV2ArbCircuitKissatX64_tcIsDefEq_zeroToCic_canonΓ_sound`).** -/
theorem lkSfV2ArbCircuitKissatX64_tcIsDefEq_zeroToCic_canonΓ_sound
    (ro : RoState)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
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
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map
        fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hRecs : lkSfEnvPassesPins lkenv
        (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) →
      V2ArbKissatPinnedEnvRecsOk
        (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet bud env)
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
  have h1bM := akx_canon1bPlain_postMono ro
  have hPlainSemM := linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1bM
  have hSem := (v2ArbKissat_isDefEq_zeroToCic_sound
    lkSfV2TcX64BudgetApi lkSfV2TcX64PlainBudgetApi ro
    (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (akx_nativeBins_mono ro) (akx_accelCodeSpec_mono ro)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (by decide) hFit hStub cfg cfgMs hCfgEq hTr hmE
    (lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128))
    hHooksNe hCb0
    (fun xs m0 Q0 _ hcb =>
      ⟨hCbAddr, rfl, rfl, akx_accelCbEnv_le_canonPlain ro _ _ _ xs m0 Q0 _ hcb⟩)
    hEnvPin hEnvPinOut hHeapPinOut hPinsEq hEvEq hRecs hAty hProofShape
    hEmpAt hdt hds hRT hRS htT hGoal hQ).1
  have hG1b : foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
      (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns = lkSfV2X64CanonΓ1b ro := rfl
  rw [hG1b] at hSem
  exact lkSfV2X64_tcSccCert_le_kissatCanonΓ ro (nm := "lk_tc_is_def_eq")
    akx_lk_tc_is_def_eq_mem_tcEngine (as := [i64, i64, i64]) (bs := [i32])
    (xs := (cfgMs.tc, t, s, ())) (m := m) (Q := Q) (X := fun _ _ _ _ => False) hSem

/-- **Arbitrary-Circuit `claimRet = 20` Real Compiled `lkSfV2X64CanonΓ ro "lk_tc_is_def_eq"`
UNSAT Soundness & SAT Non-Forgeability
(`lkSfV2ArbCircuitKissatX64_tcIsDefEq_claim20_canonΓ_sound`):**
when `t` encodes the 5-arg `evalNativeBinRc` trigger on ANY `(progBytes, fuelBytes, pinWorkCap)`
and `s` encodes `.lit (.natVal 20)`, compiled x86-64 `lk_tc_is_def_eq` returning `res = 1#32`
unconditionally proves `∀ e, BVProg.parse progBytes = some e → e.Unsat`, AND for ANY satisfiable
circuit (`¬ e.Unsat`), `res ≠ 1#32`! -/
theorem lkSfV2ArbCircuitKissatX64_tcIsDefEq_claim20_canonΓ_sound
    (ro : RoState)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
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
    {Aty : VExpr} {m : Mem 64} {Q : Post [i32]}
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pAccelCb)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map
        fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPass : lkSfEnvPassesPins lkenv
      (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk
      (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet bud env)
    (hAty : Aty = .const vNameUInt64W [] ∨ Aty = .const vNameNat [])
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
    (hLiveT : LiveExprIn H t
      (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
        [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
         lkV2BaMkApp (.lit (.natVal (encodeBytes progBytes))),
         lkV2BaMkApp (.lit (.natVal (encodeBytes fuelBytes))),
         .lit (.natVal pinWorkCap),
         .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []]))
    (hLiveS : LiveExprIn H s (.lit (.natVal 20)))
    (hdt : denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H .empty t
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr (encodeBytes progBytes), vBAExpr (encodeBytes fuelBytes),
         trNatLit pinWorkCap, .const vNameNativeBinWpCtor []]))
    (hds : denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H .empty s (trNatLit 20))
    (hRT : RcReachMs cfgMs.R_env R H t) (hRS : RcReachMs cfgMs.R_env R H s)
    (htT : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr (encodeBytes progBytes), vBAExpr (encodeBytes fuelBytes),
         trNatLit pinWorkCap, .const vNameNativeBinWpCtor []]) Aty)
    (hQ : ∀ res H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' R A F d 9 m' →
      (res = 1#32 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (VExpr.apps (.const vNameEvalNativeBinRc [])
            [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
             vBAExpr (encodeBytes progBytes), vBAExpr (encodeBytes fuelBytes),
             trNatLit pinWorkCap, .const vNameNativeBinWpCtor []])
          (trNatLit 20) Aty ∧
        stubRet = 20 ∧
        (∀ e, BVProg.parse progBytes = some e → e.Unsat)) →
      ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → res ≠ 1#32) →
      Q (res, ()) m') :
    lkSfV2X64CanonΓ ro "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False) := by
  have h1bM := akx_canon1bPlain_postMono ro
  have hPlainSemM := linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1bM
  have hSem := (v2ArbKissat_isDefEq_claim20_sound
    lkSfV2TcX64BudgetApi lkSfV2TcX64PlainBudgetApi ro
    (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (akx_nativeBins_mono ro) (akx_accelCodeSpec_mono ro)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (by decide) hFit hStub cfg cfgMs hCfgEq hTr hmE
    (lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128))
    hHooksNe hCb0
    (fun xs m0 Q0 _ hcb =>
      ⟨hCbAddr, rfl, rfl, akx_accelCbEnv_le_canonPlain ro _ _ _ xs m0 Q0 _ hcb⟩)
    hEnvPin hEnvPinOut hHeapPinOut hPinsEq hEvEq hPass hRecs hAty
    hEmpAt hLiveT hLiveS hdt hds hRT hRS htT hQ).1
  have hG1b : foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
      (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns = lkSfV2X64CanonΓ1b ro := rfl
  rw [hG1b] at hSem
  exact lkSfV2X64_tcSccCert_le_kissatCanonΓ ro (nm := "lk_tc_is_def_eq")
    akx_lk_tc_is_def_eq_mem_tcEngine (as := [i64, i64, i64]) (bs := [i32])
    (xs := (cfgMs.tc, t, s, ())) (m := m) (Q := Q) (X := fun _ _ _ _ => False) hSem

/-- **Real Compiled `8 MiB` x86-64 `lkSfV2KissatX64Img` Theorem for `lk_sf_v2_ad_is_def_eq` &
`lk_sf_v2_check_file_mode_v_with_jit` (`lkSfV2ArbCircuitKissatX64_adIsDefEq_zeroToCic_x64_sound`).**
-/
theorem lkSfV2ArbCircuitKissatX64_adIsDefEq_zeroToCic_x64_sound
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
    (v2ArbKissat_adIsDefEq_zeroToCic_sound ro lkSfBotCodeSpec
      (fun G => lkSfV2TcX64SccCert.sem G) (lkSfV2X64CanonΓ1b ro)
      hClrM hMalM hInM hDM hFM hDeM hClr hMal hInit hInc hDest hFree hDe xs m Q X hSpec)

/-! ## 3. Compile-Time `MetaM`-Verified 0-Hyp Multi-Circuit X64 Master Witness -/

/-- **Compile-Time `MetaM`-Verified ZERO-Hypothesis (`raw & whnf isForall = false`) 3-Circuit X64
Master Witness (`lkSfV2ArbCircuitKissatX64_zero_hyp_witness`):**
unconditionally certifies (ZERO binders!) on the real compiled `1,345`-fn `lkSfV2KissatX64Img`:
1. Direct `Amd64.Native.byteSemRoRel8M` `Spec` for `"bv_solve_bytes_buf"` (`2048 B` stack) +
   `lkSfV2AdX64Cert.bound "lk_sf_v2_ad_is_def_eq" ≤ 8 MiB` + `bvSolveBufDom 8192 = true` on all
   three circuits (`kissatXorSelfProgBytes`, `kissatUnsatProgBytes`, `kissatSatProgBytes`) +
   direct `Returns` SAT non-forgeability (`kissatSatProgBytes → obs.rc ≠ 20#64`; arbitrary-circuit
   `Returns` UNSAT soundness is proved in `lkSfV2ArbCircuitKissatX64_bvSolve_byteSemRoRel8M`),
2. **Circuit #1 (`kissatXorSelfProgBytes`, `144` B, `¬((x : BitVec 8) ^ x = 0#8)`):**
   `v2ArbKissat_xorSelf_0hyp`,
3. **Circuit #2 (`kissatUnsatProgBytes`, `168` B, `¬(((x : BitVec 1) &&& y) ||| x = x)`):**
   `v2ArbKissat_unsat_0hyp`,
4. **Circuit #3 (`kissatSatProgBytes`, `104` B, `(x : BitVec 8) = 0#8` — SAT negative control):**
   `v2ArbKissat_sat_negControl_0hyp`! -/
theorem lkSfV2ArbCircuitKissatX64_zero_hyp_witness :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M (bvSolveBufDom 8192)
      "bv_solve_bytes_buf" (bvSolveBufAbi 8192) bvSolveBufPost ∧
    lkSfV2AdX64Cert.bound "lk_sf_v2_ad_is_def_eq" ≤ maxNativeStack8M ∧
    NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf" ≤ 2048 ∧
    bvSolveBufDom 8192 #[kissatXorSelfProgBytes, kissatFuelBytes] = true ∧
    bvSolveBufDom 8192 #[kissatUnsatProgBytes, kissatFuelBytes] = true ∧
    bvSolveBufDom 8192 #[kissatSatProgBytes, kissatFuelBytes] = true ∧
    (∀ obs : NativeObs,
      lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "bv_solve_bytes_buf" (bvSolveBufAbi 8192) #[kissatSatProgBytes, kissatFuelBytes] obs →
      obs.rc ≠ 20#64) ∧
    (BVProg.parse kissatXorSelfProgBytes = some kissatXorSelfExpr ∧
     kissatXorSelfExpr.Unsat ∧
     ∃ (rc : UInt64) (budSub8 bud8 : VBudget),
       let env := envArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       let lkenv := lkenvArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       NativeBinAlignedSlabIndep bvSolveVerifiedBin
         (ByteArray.mk kissatXorSelfProgBytes.toArray) kissatFuelBA kissatWorkCap8K rc ∧
       (rc = (20 : UInt64) → kissatXorSelfExpr.Unsat) ∧
       decodeLkmvBlob (mvKissatCicArb kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat) =
         some (kwPinBlobArb kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat) ∧
       decodeLksfStream
         (v2ArbKissatPreludeLksfBytes kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K
           rc.toNat) =
         some (v2ArbKissatPreludeDecls kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K
           rc.toNat) ∧
       v2PiLpiStream
         (v2ArbKissatPreludeDecls kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat) =
         true ∧
       WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 ∧
       TrEnvCastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 lkenv ∧
       EnvFreshAligned lkenv env ∧
       (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud8 env ocKissat10 0 (fun _ => 0) []
         t (.const stdFalseName [])) ∧
       lkSfEnvPassesPins lkenv
         (kwPinSpecsArb kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat)) ∧
    (BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧
     kissatUnsatExpr.Unsat ∧
     NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA kissatWorkCap8K 20 ∧
     decodeLkmvBlob (mvKissatCicArb kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) =
       some (kwPinBlobArb kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) ∧
     decodeLksfStream
       (v2ArbKissatPreludeLksfBytes kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) =
       some (v2ArbKissatPreludeDecls kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) ∧
     v2PiLpiStream
       (v2ArbKissatPreludeDecls kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) = true ∧
     ∃ budSub8 bud8,
       let env := envArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
       let lkenv := lkenvArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
       WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 ∧
       TrEnvCastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 lkenv ∧
       EnvFreshAligned lkenv env ∧
       (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud8 env ocKissat10 0 (fun _ => 0) []
         t (.const stdFalseName [])) ∧
       lkSfEnvPassesPins lkenv
         (kwPinSpecsArb kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20)) ∧
    (BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧
     ¬ kissatSatExpr.Unsat ∧
     ∃ (rc : UInt64) (budSub8 bud8 : VBudget),
       let env := envArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       let lkenv := lkenvArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       let eSatV : VExpr := VExpr.apps (.const vNameEvalNativeBinRc [])
         [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
          vBAExpr kissatSatProgNat, vBAExpr kissatFuelNat, trNatLit kissatWorkCap8K,
          .const vNameNativeBinWpCtor []]
       NativeBinAlignedSlabIndep bvSolveVerifiedBin
         (ByteArray.mk kissatSatProgBytes.toArray) kissatFuelBA kissatWorkCap8K rc ∧
       rc ≠ (20 : UInt64) ∧
       decodeLkmvBlob (mvKissatCicArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) =
         some (kwPinBlobArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) ∧
       decodeLksfStream
         (v2ArbKissatPreludeLksfBytes kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) =
         some (v2ArbKissatPreludeDecls kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) ∧
       v2PiLpiStream
         (v2ArbKissatPreludeDecls kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) = true ∧
       WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 ∧
       TrEnvCastB (fun k => k ≤ 8) budSub8 bud8 env ocKissat10 lkenv ∧
       EnvFreshAligned lkenv env ∧
       (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud8 env ocKissat10 0 (fun _ => 0) []
         t (.const stdFalseName [])) ∧
       lkSfEnvPassesPins lkenv
         (kwPinSpecsArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) ∧
       (¬ IsDefEqCastB (fun k => k ≤ 8) bud8 env ocKissat10 0 (fun _ => 0) []
         eSatV (trNatLit 20) (.const vNameNat []))) := by
  have hFuelL : kissatFuelBytes.length = 8 := by
    have h := kissatFuelBA_size
    change kissatFuelBytes.toArray.size = 8 at h
    rwa [List.size_toArray] at h
  have hSatLen : kissatSatProgBytes.length + kissatFuelBytes.length + 8192 ≤ maxNativeArenaBytes :=
    by rw [kissatSatProgBytes_length, hFuelL]; unfold maxNativeArenaBytes; decide
  have hBv := lkSfV2ArbCircuitKissatX64_bvSolve_byteSemRoRel8M 8192
  exact ⟨hBv.1,
    lkSfV2AdX64Cert.bound_le_max "lk_sf_v2_ad_is_def_eq",
    NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
    akx_bvSolve_dom_check
      (by rw [kissatXorSelfProgBytes_length, hFuelL]; unfold maxNativeArenaBytes; decide),
    akx_bvSolve_dom_check
      (by rw [kissatUnsatProgBytes_length, hFuelL]; unfold maxNativeArenaBytes; decide),
    akx_bvSolve_dom_check hSatLen,
    fun obs hret =>
      (hBv.2 kissatSatProgBytes kissatFuelBytes kissatSatExpr obs hSatLen
        kissatSatProgBytes_parse hret).2 kissatSatExpr_not_unsat,
    v2ArbKissat_xorSelf_0hyp,
    v2ArbKissat_unsat_0hyp,
    v2ArbKissat_sat_negControl_0hyp⟩

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``lkSfV2ArbCircuitKissatX64_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "lkSfV2ArbCircuitKissatX64_zero_hyp_witness must have 0 binders!"
  Lean.logInfo "Lk4fSfV2ArbCircuitKissatX64Test OK: 0-hyp (raw & whnf isForall = false) verified!"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfV2ArbCircuitKissatX64_bvSolve_byteSemRoRel8M
  , ``lkSfV2ArbCircuitKissatX64_tcWhnf_zeroToCic_canonΓ_sound
  , ``lkSfV2ArbCircuitKissatX64_tcIsDefEq_zeroToCic_canonΓ_sound
  , ``lkSfV2ArbCircuitKissatX64_tcIsDefEq_claim20_canonΓ_sound
  , ``lkSfV2ArbCircuitKissatX64_adIsDefEq_zeroToCic_x64_sound
  , ``lkSfV2ArbCircuitKissatX64_zero_hyp_witness ]

#assert_std3 lkSfV2ArbCircuitKissatX64_bvSolve_byteSemRoRel8M
#assert_std3 lkSfV2ArbCircuitKissatX64_tcWhnf_zeroToCic_canonΓ_sound
#assert_std3 lkSfV2ArbCircuitKissatX64_tcIsDefEq_zeroToCic_canonΓ_sound
#assert_std3 lkSfV2ArbCircuitKissatX64_tcIsDefEq_claim20_canonΓ_sound
#assert_std3 lkSfV2ArbCircuitKissatX64_adIsDefEq_zeroToCic_x64_sound
#assert_std3 lkSfV2ArbCircuitKissatX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2ArbCircuitKissatX64Test
