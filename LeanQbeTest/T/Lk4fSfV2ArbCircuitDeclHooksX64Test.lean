/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooks
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseChain
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverTopBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesGuard
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
import LeanQbe.T.RodataLemmas
import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
import LeanQbeTest.T.Lk4fSfV2KissatImgLit
import LeanQbeTest.T.Lk4fSfV2KissatImgMeta
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# MR 228 (`P4-ArbCircuitLiveKissatDeclHooksX64`): Arbitrary-Circuit ZERO-`hStore`, ZERO-`hToCic`,
  ZERO-`hHook` Live Kissat `lk_sf_v2_check_decl_hooks` End-to-End X64 Verification on Real
  Compiled `1,345`-fn `lkSfV2KissatX64Img` (`Lk4fSfV2ArbCircuitDeclHooksX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64/AArch64/RiscV imports), leaf test (`0` explicit
`public import`s), `<= std3`, `100%` direct `#assert_std3` + `checkAllowedAxioms`, `0` `sorry`,
`0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**, and compile-time `MetaM` guard verifying BOTH raw `ci.type.isForall = false`
AND `(← Lean.Meta.whnf ci.type).isForall = false` (with every whnf conjunct non-trivial!) on
`lkSfV2ArbCircuitDeclHooksX64_zero_hyp_witness`!

Directly instantiates **`UnivV2ArbCircuitDeclHooks.akf_checkDeclHooks_thm_liveKissat_sound`** on
the **REAL compiled `1,345`-function, `670 KB`, `8 MiB`-stack Kissat-enabled x86-64 binary
`lkSfV2KissatX64Img`** with **ZERO `hStore`, ZERO `hToCic`, ZERO `hHitToDyn`, ZERO `hPrfTy`,
ZERO `hCb`, ZERO `hCbBind`, ZERO `hJitExec`, ZERO `hTcOps`, ZERO `hTc4`, ZERO `hmE`,
ZERO `hHook`, ZERO `hM0`, ZERO `hA0`, ZERO `hΨAdM`, ZERO `hΨAdA`**:

1. **`lkSfV2ArbCircuitDeclHooksX64_bvSolve_byteSemRoRel8M`**: direct
   `Amd64.Native.byteSemRoRel8M` on `"bv_solve_bytes_buf"` inside `lkSfV2KissatX64Img` (`2048 B`
   stack, `bvSolveBufPost`).
2. **`lkSfV2ArbCircuitDeclHooksX64_checkDeclHooks_fnSpecGen_8M`**: direct `8 MiB`
   `x64Target.FnSpecGen` for BOTH `"lk_sf_v2_check_decl_hooks"` AND
   `"lk_sf_v2_check_file_mode_v_with_jit"` on real compiled `1,345`-fn `lkSfV2KissatX64Img`!
3. **`lkSfV2ArbCircuitDeclHooksX64_checkDeclHooks_thm_canonΓ_sound`**: universal arbitrary-circuit
   `(progBytes fuelBytes : List UInt8) (pinWorkCap stubRet : Nat)` + arbitrary `thmNm`, `claimRet`
   coupling of real compiled `x64Target.FnSpecGen ≤ 8 MiB` on `"lk_sf_v2_check_decl_hooks"` AND
   `"lk_sf_v2_check_file_mode_v_with_jit"` with `lkSfV2X64CanonΓ ro "lk_sf_v2_check_decl_hooks"`
   under REAL LIVE Kissat Mode-V hooks (`hooks = blk + 400#64 ≠ 0#64`), proving:
   `rc = 0#32 → claimRet = stubRet ∧ (claimRet = 20 → ∀ e, BVProg.parse progBytes = some e →
   e.Unsat) ∧ ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → claimRet = 20 → False) ∧
   WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE env' ∧ LkEnvContainsDecl ∧
   VEnvContainsDecl ∧ (SfEnvLiveCore rt H_j envRaw lkenv' ⋆ F_j) m_j`!
4. **`lkSfV2ArbCircuitDeclHooksX64_sat_reject_canonΓ_sound`** &
   **`lkSfV2ArbCircuitDeclHooksX64_satConcrete_reject_canonΓ_sound`**: arbitrary-circuit AND
   concrete `kissatSatProgBytes` (`104` B) SAT non-forgeability proving compiled
   `lkSfV2X64CanonΓ ro "lk_sf_v2_check_decl_hooks"` **PROVABLY REJECTS (`rc ≠ 0#32`)**
   `akfThmDecl ... thmNm 20` on ANY satisfiable `BVP1` circuit!
5. **`lkSfV2ArbCircuitDeclHooksX64_zero_hyp_witness`**: compile-time `MetaM`-verified `0`-hyp
   constructive X64 3-circuit master witness certifying `Amd64.Native.byteSemRoRel8M`, concrete
   `baseAddr = 2^63` `x64Target.FnSpecGen ≤ 8 MiB`, `bvSolveBufDom 8192 = true` on ALL THREE real
   circuits (`kissatXorSelfProgBytes` [`144` B], `kissatUnsatProgBytes` [`168` B],
   `kissatSatProgBytes` [`104` B]), AND full `akf_arbCircuitDeclHooks_archFree_zero_hyp_witness`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2ArbCircuitDeclHooksX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.Examples
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.DeclCicBridge
open Spec Spec.Model Spec.Consistency Spec.TcEnvMetaCastCore
open TypeChecker.Spec
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.ConcreteWitnesses SingleFile.KissatWitness SingleFile.NativeBinCb
  SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp SingleFile.NativeBinMulti
open SingleFile.FullWpCanon SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeHelpersWp (UnivModeVBlob Bag bagAdd)
open SingleFile.UnivDecodeHelpersWp7 (PinEntryTuple)
open SingleFile.UnivArenaTotalSafetyWpBase (LkDecodeEnvData LkDecodeTcStateData)
open SingleFile.UnivKissat10ModeVStepsAccel (kissatFuelBA kissatFuelBA_size)
open SingleFile.UnivAddDeclOwned (SfEnvLiveCore)
open SingleFile.UnivTcCicEnvWpInv (SfTcCaches)
open SingleFile.UnivTcWhnfDeepWpBase (rcSupp)
open SingleFile.UnivTcFullCicBase (WFStd3CastB)
open SingleFile.UnivTcFullCicCastEnv (TrEnvCastB)
open SingleFile.UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches)
open SingleFile.UnivKissatGEnvEnv (ocKissat10)
open SingleFile.UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce)
open SingleFile.UnivArenaSnapWpBase
  (EnvPostMono linkedCertSccTables_sem_postMono foldFnEnv_postMono)
open SingleFile.UnivV2PinRoDecode (LkEnvPinsMatch)
open SingleFile.UnivV2PinDynSem SingleFile.UnivV2PinDynKissat
open SingleFile.UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv lkSfV2CbAll_fns)
open SingleFile.UnivV2SimpleIndSafeState (v2HeapInv)
open SingleFile.UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit)
open SingleFile.UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open SingleFile.UnivV2LoopAlignPostLeavesGuard (v2DeclDepthNoMDataSpec
  sfV2GuardEnv_has_v2_decl_depth_no_mdata)
open SingleFile.UnivV2LoopAlignDriverTopBase (dt_func_wpRoInd_le_of_callsOk)
open SingleFile.UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvXMono v2ObsEnvAll
  v2ObsCodeSpecMono v2ObsCodeSpecAll v2Obs_foldFnEnv_postMono v2Obs_foldFnEnv_all
  v2Obs_envXFree_to_xMono)
open SingleFile.UnivV2GrandFusionAll (gf_linkedCertSccTables_sem_all
  gf_nativeBinsCodeSpec_mono gf_nativeBinsCodeSpec_all)
open SingleFile.UnivV2DriverBodyCloseChain (sfCanonΓL1_empty_le_ro)
open SingleFile.UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open SingleFile.UnivV2LiveKissatFileBase (KfEqEnvOk)
open SingleFile.UnivV2LiveKissatDeclHooksSafe
open SingleFile.UnivV2ArbCircuitKissatPin
open SingleFile.UnivV2ArbCircuitKissatBase
open SingleFile.UnivV2ArbCircuitKissatWitEnv
open SingleFile.UnivV2ArbCircuitDeclHooksBase
open SingleFile.UnivV2ArbCircuitDeclHooksCache
open SingleFile.UnivV2ArbCircuitDeclHooks
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgLit LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2ArbCircuitDeclHooksX64Test"

/-! ## 0. Private Helpers: `check_decl_hooks ∈ adLayer`, `v2ObsEnvAll`, & Pre-Env Lifters -/

private theorem kdhx_checkDeclHooks_mem_adLayer :
    lk_sf_v2_check_decl_hooks ∈ lkSfV2AdLayerMod.fns := by
  dsimp only [lkSfV2AdLayerMod, lkSfV2AdLayer_fns]; refine List.mem_append_right _ ?_
  dsimp only [lkSfV2EntrySrc_fns]
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

private theorem kdhx_bvSolve_mem_roExports : "bv_solve_bytes_buf" ∈ lkSfV2RoExports := by decide

private theorem kdhx_bvSolveBufAbi_scratchWellFormed (workCap : Nat) :
    (bvSolveBufAbi workCap).scratchWellFormed = true := by
  simp [bvSolveBufAbi, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]

private theorem kdhx_bvSolve_dom_check {b0 b1 : List UInt8}
    (hsum : b0.length + b1.length + 8192 ≤ maxNativeArenaBytes) :
    bvSolveBufDom 8192 #[b0, b1] = true := by
  unfold bvSolveBufDom nativeArenaDom NativeAbi.guardDom
  simp only [bvSolveBufAbi, NativeAbi.ofArgs, NativeAbi.wellFormed, NativeAbi.outsWellFormed,
    List.toList_toArray, List.size_toArray, List.all_cons, List.all_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨⟨by decide, by simp⟩, hsum⟩

private theorem kdhx_bvSolveBuf_fnSpecRo_of_built (baseAddr : Int64)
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

private theorem kdhx_tcNames_iff (s : Sym) :
    s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem kdhx_tcPlainNames_eq :
    lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name =
      lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  rw [lkSfV2TcX64PlainBudgetMod_fns_scc_eq, lkSfV2TcX64BudgetMod_fns_scc_eq]

private theorem kdhx_tcBudget_nodup :
    (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).Nodup := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  exact listNodup_nodup hS.1.2

private theorem kdhx_tcEngine_disj_extSigs :
    ∀ f ∈ lkSfTcEngine_fns, f.sig ∉ lkSfV2TcX64ExtSigs := by
  have hc : lkSfTcEngine_fns.all (fun f => !lkSfV2TcX64ExtSigs.contains f.sig) = true := by
    t_kernel_rfl
  intro f hf hm
  have h1 := List.all_eq_true.mp hc f hf
  rw [Bool.not_eq_true', List.contains_iff_mem.mpr hm] at h1; cases h1

private theorem kdhx_sfCanonΓL1_all_gen (M : Module) (ro : RoState)
    (hwf : ∀ f ∈ M.fns, f.Wf) :
    v2ObsEnvPostMono (sfCanonΓL1 M ro) ∧
    v2ObsEnvXMono (sfCanonΓL1 M ro) ∧
    v2ObsEnvAll (sfCanonΓL1 M ro) := by
  have hBotM : v2ObsEnvPostMono (fun _ _ _ _ _ _ _ => False) :=
    fun _ _ _ _ _ _ _ _ _ h => False.elim h
  have hBotX : v2ObsEnvXMono (fun _ _ _ _ _ _ _ => False) :=
    fun _ _ _ _ _ _ _ _ _ h => False.elim h
  have hBotCM : v2ObsCodeSpecMono sfBotCodeSpec := fun _ _ _ _ _ _ _ _ _ h _ _ => False.elim h
  unfold sfCanonΓL1
  have hM : v2ObsEnvPostMono (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) M.fns) :=
    v2Obs_foldFnEnv_postMono hBotM M.fns
  have hA : v2ObsEnvAll (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) M.fns) :=
    v2Obs_foldFnEnv_all hBotCM
      (fun {_} hne _ _ _ _ _ _ _ h => by obtain ⟨i0⟩ := hne; exact False.elim (h i0))
      hBotM hBotX (fun {_} hne _ _ _ _ _ _ _ h => by obtain ⟨i0⟩ := hne; exact False.elim (h i0))
      M.fns hwf
  exact ⟨hM, v2Obs_envXFree_to_xMono (foldFnEnv_xFree ro sfBotCodeSpec _ M.fns), hA⟩

private theorem kdhx_sfCanonΓL1_all (ro : RoState) :
    v2ObsEnvPostMono (sfCanonΓL1 lkSfRtLiveMod ro) ∧
    v2ObsEnvXMono (sfCanonΓL1 lkSfRtLiveMod ro) ∧
    v2ObsEnvAll (sfCanonΓL1 lkSfRtLiveMod ro) :=
  kdhx_sfCanonΓL1_all_gen lkSfRtLiveMod ro lkSfRtLive_fns_wf

attribute [local irreducible] sfCanonΓL1

private theorem kdhx_extendSemEnv_all {names : List Sym} {sem : Env → Env} {Γ₀ : Env}
    (hM0 : v2ObsEnvPostMono Γ₀) (hA0 : v2ObsEnvAll Γ₀)
    (hMs : v2ObsEnvPostMono (sem Γ₀)) (hAs : v2ObsEnvAll (sem Γ₀)) :
    v2ObsEnvPostMono (extendSemEnv names sem Γ₀) ∧ v2ObsEnvAll (extendSemEnv names sem Γ₀) := by
  refine ⟨fun g a b xs m P Q X hImp h => ?_, fun {_} _ g a b xs m Qs X hAll => ?_⟩
  · dsimp only [extendSemEnv] at h ⊢
    by_cases hm : g ∈ names
    · rw [ite_eq_left hm] at h ⊢; exact hMs g a b xs m P Q (fun _ _ _ _ => False) hImp h
    · rw [ite_eq_right hm] at h ⊢; exact hM0 g a b xs m P Q (fun _ _ _ _ => False) hImp h
  · dsimp only [extendSemEnv] at hAll ⊢
    by_cases hm : g ∈ names
    · rw [ite_eq_left hm]; exact hAs fun i => by
        have hi := hAll i; rw [ite_eq_left hm] at hi; exact hi
    · rw [ite_eq_right hm]; exact hA0 fun i => by
        have hi := hAll i; rw [ite_eq_right hm] at hi; exact hi

private theorem kdhx_canonPlain_all (ro : RoState)
    (hDisjCb : ro.codeAddr "bv_solve_bytes_buf" ≠ ro.codeAddr "lk_sf_corevm_exec_cb") :
    v2ObsEnvPostMono (lkSfV2X64CanonΓPlain ro) ∧ v2ObsEnvAll (lkSfV2X64CanonΓPlain ro) := by
  have ⟨hM1, hX1, hA1⟩ := kdhx_sfCanonΓL1_all ro
  have hBotM : v2ObsCodeSpecMono sfBotCodeSpec := fun _ _ _ _ _ _ _ _ _ h _ _ => False.elim h
  have hM1b := v2Obs_foldFnEnv_postMono (ro := ro) (Ψ := sfBotCodeSpec) hM1 lkSfAccHookMod.fns
  have hA1b : v2ObsEnvAll (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
    v2Obs_foldFnEnv_all hBotM
      (fun {_} hne _ _ _ _ _ _ _ h => by obtain ⟨i0⟩ := hne; exact False.elim (h i0))
      hM1 hX1 (fun h => hA1 h) lkSfAccHookMod.fns lkSfAccHook_fns_wf
  have hX1b : v2ObsEnvXMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
    v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)
  have ⟨hM2s, _, hA2s⟩ := gf_linkedCertSccTables_sem_all lkSfV2TcX64PlainSccCert
    (fun f hf => lkSfTcEngine_fns_wf f (mem_of_mem_flatten_sccOrder_sf
      (lkSfV2TcX64PlainBudgetMod_fns_scc_eq ▸ hf)))
    (kdhx_tcPlainNames_eq ▸ kdhx_tcBudget_nodup)
    (fun f hf => kdhx_tcEngine_disj_extSigs f (mem_of_mem_flatten_sccOrder_sf
      (lkSfV2TcX64PlainBudgetMod_fns_scc_eq ▸ hf))) hM1b hX1b (fun h => hA1b h)
  let Γ2P := sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro
  have ⟨hM2, hA2⟩ : v2ObsEnvPostMono Γ2P ∧ v2ObsEnvAll Γ2P :=
    kdhx_extendSemEnv_all hM1b (fun h => hA1b h) hM2s (fun h => hA2s h)
  have hX2 : v2ObsEnvXMono Γ2P := v2Obs_envXFree_to_xMono (extendSemEnv_xFree _ _ _)
  have hNbM := gf_nativeBinsCodeSpec_mono ro [bvSolveVerifiedBin]
  have hNbA : v2ObsCodeSpecAll (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) :=
    gf_nativeBinsCodeSpec_all ro bvSolveVerifiedBin
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2P lkSfV2NbHelperMod.fns
  have hMNb : v2ObsEnvPostMono Γnb := v2Obs_foldFnEnv_postMono hM2 lkSfV2NbHelperMod.fns
  have hANb : v2ObsEnvAll Γnb :=
    v2Obs_foldFnEnv_all hNbM (fun h => hNbA h) hM2 hX2 (fun h => hA2 h)
      lkSfV2NbHelperMod.fns lkSfV2NbHelper_fns_wf
  have hXNb : v2ObsEnvXMono Γnb := v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)
  let Γsync := foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2SyncMod.fns
  have hMSync : v2ObsEnvPostMono Γsync := v2Obs_foldFnEnv_postMono hMNb lkSfV2SyncMod.fns
  have hASync : v2ObsEnvAll Γsync :=
    v2Obs_foldFnEnv_all hBotM
      (fun {_} hne _ _ _ _ _ _ _ h => by obtain ⟨i0⟩ := hne; exact False.elim (h i0))
      hMNb hXNb (fun h => hANb h) lkSfV2SyncMod.fns lkSfV2Sync_fns_wf
  have hXSync : v2ObsEnvXMono Γsync := v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)
  have hCbCodeM : v2ObsCodeSpecMono
      (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro) := by
    intro p a b xs m Q1 Q2 X1 X2 h hQ hX
    rcases h with hNb0 | ⟨ha, hb, hca, hvm⟩
    · exact Or.inl (hNbM p a b xs m Q1 Q2 X1 X2 hNb0 hQ hX)
    · subst ha; subst hb
      exact Or.inr ⟨rfl, rfl, hca, hX1 _ _ _ _ _ _ _ _ hX (hM1 _ _ _ _ _ _ _ _ hQ hvm)⟩
  have hCbCodeA : v2ObsCodeSpecAll
      (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro) := by
    intro ι hne p a b xs m Qs X hAll
    haveI : Nonempty ι := hne; obtain ⟨i0⟩ := hne
    rcases hAll i0 with hNb0 | ⟨ha, hb, hca, _⟩
    · refine Or.inl (hNbA fun i => ?_)
      rcases hAll i with h1 | ⟨_, _, hca2, _⟩
      · exact h1
      · obtain ⟨bin, hmem, _, _, hca1, _⟩ := hNb0
        simp only [List.mem_singleton] at hmem; subst hmem
        exact absurd (hca1.trans hca2.symm) hDisjCb
    · subst ha; subst hb
      refine Or.inr ⟨rfl, rfl, hca, hA1 fun i => ?_⟩
      rcases hAll i with ⟨bin, hmem, _, _, hca1, _⟩ | ⟨_, _, _, hvm⟩
      · simp only [List.mem_singleton] at hmem; subst hmem
        exact absurd (hca1.trans hca.symm) hDisjCb
      · exact hvm
  let Γcb := foldFnEnv ro (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    Γsync lkSfV2CbCoreMod.fns
  have hMCb : v2ObsEnvPostMono Γcb := v2Obs_foldFnEnv_postMono hMSync lkSfV2CbCoreMod.fns
  have hACb : v2ObsEnvAll Γcb :=
    v2Obs_foldFnEnv_all hCbCodeM (fun h => hCbCodeA h) hMSync hXSync (fun h => hASync h)
      lkSfV2CbCoreMod.fns lkSfV2CbCore_fns_wf
  have hXCb : v2ObsEnvXMono Γcb := v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)
  exact ⟨v2Obs_foldFnEnv_postMono (ro := ro) (Ψ := lkSfBotCodeSpec) hMCb lkSfV2AccelCbMod.fns,
    fun {_} hne f a b xs m Qs X h =>
      v2Obs_foldFnEnv_all (ro := ro) (Ψ := lkSfBotCodeSpec)
        (fun _ _ _ _ _ _ _ _ _ h _ _ => False.elim h)
        (fun {_} hne _ _ _ _ _ _ _ h => by obtain ⟨i0⟩ := hne; exact False.elim (h i0))
        hMCb hXCb (fun h => hACb h) lkSfV2AccelCbMod.fns lkSfV2AccelCb_fns_wf (X := X) h⟩

private theorem kdhx_canonPre_all (ro : RoState)
    (hDisjCb : ro.codeAddr "bv_solve_bytes_buf" ≠ ro.codeAddr "lk_sf_corevm_exec_cb") :
    v2ObsEnvPostMono (lkSfV2X64CanonΓPre ro) ∧ v2ObsEnvAll (lkSfV2X64CanonΓPre ro) := by
  have ⟨hM1, hX1, hA1⟩ := kdhx_sfCanonΓL1_all ro
  have ⟨hMPl, hAPl⟩ := kdhx_canonPlain_all ro hDisjCb
  have hXPl : v2ObsEnvXMono (lkSfV2X64CanonΓPlain ro) :=
    v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)
  have hΨ1bM : v2ObsCodeSpecMono (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) := by
    intro p a b xs m Q1 Q2 X1 X2 h hQ hX
    obtain ⟨hca, ha, hb, hpl⟩ := h; subst ha; subst hb
    exact ⟨hca, rfl, rfl, hXPl _ _ _ _ _ _ _ _ hX (hMPl _ _ _ _ _ _ _ _ hQ hpl)⟩
  have hΨ1bA : v2ObsCodeSpecAll (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) := by
    intro ι hne p a b xs m Qs X hAll
    haveI : Nonempty ι := hne; obtain ⟨i0⟩ := hne
    obtain ⟨hca, ha, hb, _⟩ := hAll i0; subst ha; subst hb
    exact ⟨hca, rfl, rfl, hAPl fun i => (hAll i).2.2.2⟩
  have hM1b : v2ObsEnvPostMono (lkSfV2X64CanonΓ1b ro) :=
    v2Obs_foldFnEnv_postMono hM1 lkSfAccHookMod.fns
  have hA1b : v2ObsEnvAll (lkSfV2X64CanonΓ1b ro) :=
    v2Obs_foldFnEnv_all hΨ1bM (fun h => hΨ1bA h) hM1 hX1 (fun h => hA1 h)
      lkSfAccHookMod.fns lkSfAccHook_fns_wf
  have hX1b : v2ObsEnvXMono (lkSfV2X64CanonΓ1b ro) :=
    v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)
  have ⟨hM2s, _, hA2s⟩ := gf_linkedCertSccTables_sem_all lkSfV2TcX64SccCert
    (fun f hf => lkSfTcEngine_fns_wf f (mem_of_mem_flatten_sccOrder_sf
      (lkSfV2TcX64BudgetMod_fns_scc_eq ▸ hf)))
    kdhx_tcBudget_nodup
    (fun f hf => kdhx_tcEngine_disj_extSigs f (mem_of_mem_flatten_sccOrder_sf
      (lkSfV2TcX64BudgetMod_fns_scc_eq ▸ hf))) hM1b hX1b (fun h => hA1b h)
  let Γ2 := extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) (lkSfV2X64CanonΓ1b ro)
  have ⟨hM2, hA2⟩ : v2ObsEnvPostMono Γ2 ∧ v2ObsEnvAll Γ2 :=
    kdhx_extendSemEnv_all hM1b (fun h => hA1b h) hM2s (fun h => hA2s h)
  have hX2 : v2ObsEnvXMono Γ2 := v2Obs_envXFree_to_xMono (extendSemEnv_xFree _ _ _)
  have hNbM := gf_nativeBinsCodeSpec_mono ro [bvSolveVerifiedBin]
  have hNbA : v2ObsCodeSpecAll (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) :=
    gf_nativeBinsCodeSpec_all ro bvSolveVerifiedBin
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2 lkSfV2NbHelperMod.fns
  have hMNb : v2ObsEnvPostMono Γnb := v2Obs_foldFnEnv_postMono hM2 lkSfV2NbHelperMod.fns
  have hANb : v2ObsEnvAll Γnb :=
    v2Obs_foldFnEnv_all hNbM (fun h => hNbA h) hM2 hX2 (fun h => hA2 h)
      lkSfV2NbHelperMod.fns lkSfV2NbHelper_fns_wf
  have hXNb : v2ObsEnvXMono Γnb := v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)
  have hBotM : v2ObsCodeSpecMono lkSfBotCodeSpec := fun _ _ _ _ _ _ _ _ _ h _ _ => False.elim h
  have hSp3b : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  have hPreWf : ∀ f ∈ lkSfV2AdPre_fns, f.Wf := fun f hf =>
    lkSfV2AdLayer_fns_wf f (hSp3b ▸ List.mem_append_left _ hf)
  exact ⟨v2Obs_foldFnEnv_postMono (ro := ro) (Ψ := lkSfBotCodeSpec) hMNb lkSfV2AdPre_fns,
    fun {_} hne f a b xs m Qs X h =>
      v2Obs_foldFnEnv_all (ro := ro) (Ψ := lkSfBotCodeSpec) hBotM
        (fun {_} hne _ _ _ _ _ _ _ h => by obtain ⟨i0⟩ := hne; exact False.elim (h i0))
        hMNb hXNb (fun h => hANb h) lkSfV2AdPre_fns hPreWf (X := X) h⟩

private def kdhxCodeSyms8 : List Sym :=
  [ "lk_sf_v2_ad_check", "lk_sf_v2_ad_ensure_sort", "lk_sf_v2_ad_is_prop"
  , "lk_sf_v2_ad_is_def_eq", "lk_sf_v2_ad_add_inductive", "lk_sf_v2_accel_cb"
  , "lk_sf_corevm_exec_cb", "bv_solve_bytes_buf" ]

private theorem kdhx_img_codeAddrs_inj (baseAddr : Int64) :
    let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
    ∀ s1 ∈ kdhxCodeSyms8, ∀ s2 ∈ kdhxCodeSyms8, ∀ p,
      ro.codeAddr s1 = some p → ro.codeAddr s2 = some p → s1 = s2 := by
  have hImgEq : lkSfV2KissatX64Img =
      Lk4fSingleFileRoImgExistBase.RoCodeImage.ofNat .x86_64 v2KissatLit.textNat
        v2KissatPack.codeSize v2KissatPack.roStart v2KissatImg.fnEntries
        v2KissatPack.roEntries v2KissatPack.roRelocs := by
    have h1 := lkSfV2KissatX64Img_built.1; have h2 := v2KissatImg.built6.1
    have hrc : ({} : LeanQbe.T.Asm.RelaxChoices) = .allRel32 := rfl; rw [hrc] at h1
    exact Except.ok.inj (h1.symm.trans h2)
  have hEntryEq : ∀ s, lkSfV2KissatX64Img.entry? s =
      (v2KissatImg.fnEntries.find? (·.1 == s)).map (·.2) := fun s => by rw [hImgEq]; rfl
  have hPair :
      (let tbl := kdhxCodeSyms8.map fun s => (s, (v2KissatImg.fnEntries.find? (·.1 == s)).map (·.2))
       tbl.all fun p1 => tbl.all fun p2 =>
         p1.1 == p2.1 || match p1.2, p2.2 with
           | some o1, some o2 => decide (o1 ≠ o2 ∧ o1 < 2 ^ 64 ∧ o2 < 2 ^ 64)
           | _, _ => false) = true := by t_kernel_rfl
  intro ro s1 hs1 s2 hs2 p h1 h2
  let tbl := kdhxCodeSyms8.map fun s => (s, (v2KissatImg.fnEntries.find? (·.1 == s)).map (·.2))
  have hp := List.all_eq_true.mp (List.all_eq_true.mp hPair _ (List.mem_map.mpr ⟨s1, hs1, rfl⟩))
    _ (List.mem_map.mpr ⟨s2, hs2, rfl⟩)
  simp only [Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with heq | hne
  · exact heq
  · dsimp only [ro, RoCodeImage.roStateAtWith, RoCodeImage.codeAddrAt] at h1 h2
    rw [hEntryEq s1] at h1; rw [hEntryEq s2] at h2
    cases hf1 : (v2KissatImg.fnEntries.find? (·.1 == s1)).map (·.2) with
    | none => rw [hf1] at hne; simp at hne
    | some o1 =>
      cases hf2 : (v2KissatImg.fnEntries.find? (·.1 == s2)).map (·.2) with
      | none => rw [hf1, hf2] at hne; simp at hne
      | some o2 =>
        rw [hf1, hf2] at hne; simp only [decide_eq_true_eq] at hne
        rw [hf1] at h1; rw [hf2] at h2; dsimp only at h1 h2
        have hEqBv := Option.some.inj (h1.trans h2.symm)
        have hOffBv : BitVec.ofNat 64 o1 = BitVec.ofNat 64 o2 := by
          have := congrArg (fun x => x - baseAddr.toBitVec) hEqBv; simpa using this
        have hOffEq := congrArg BitVec.toNat hOffBv
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hne.2.1, Nat.mod_eq_of_lt hne.2.2] at hOffEq
        exact absurd hOffEq hne.1

private theorem kdhx_corevm_not_tc :
    "lk_sf_corevm_exec_cb" ∉ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  intro hm; have h1 := (kdhx_tcNames_iff "lk_sf_corevm_exec_cb").mp hm
  have hc : (lkSfTcEngine_fns.map Fn.name).contains "lk_sf_corevm_exec_cb" = false := by
    t_kernel_rfl
  have ht := List.contains_iff_mem.mpr h1; rw [hc] at ht; cases ht

private theorem kdhx_corevm_in_pre_iff_L1 (ro : RoState) (as bs : List Ty) (xs : Tup Val as)
    (m : Mem 64) (Q : Post bs) (X : XPost) :
    lkSfV2X64CanonΓPre ro "lk_sf_corevm_exec_cb" as bs xs m Q X ↔
      sfCanonΓL1 lkSfRtLiveMod ro "lk_sf_corevm_exec_cb" as bs xs m Q
        (fun _ _ _ _ => False) := by
  dsimp only [lkSfV2X64CanonΓPre, lkSfV2X64CanonΓ1b]
  rw [foldFnEnv_eq_of_not_mem (by decide : "lk_sf_corevm_exec_cb" ∉ lkSfV2AdPre_fns.map Fn.name),
    foldFnEnv_eq_of_not_mem (by decide :
      "lk_sf_corevm_exec_cb" ∉ lkSfV2NbHelperMod.fns.map Fn.name)]
  have hExt : extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
      (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀)
      (foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
        (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
      "lk_sf_corevm_exec_cb" as bs xs m Q (fun _ _ _ _ => False) =
      foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
        (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
        "lk_sf_corevm_exec_cb" as bs xs m Q (fun _ _ _ _ => False) := by
    dsimp only [extendSemEnv]; exact ite_eq_right kdhx_corevm_not_tc
  rw [hExt, foldFnEnv_eq_of_not_mem (by decide :
    "lk_sf_corevm_exec_cb" ∉ lkSfAccHookMod.fns.map Fn.name)]

private theorem kdhx_corevm_in_plain_iff_L1 (ro : RoState) (as bs : List Ty) (xs : Tup Val as)
    (m : Mem 64) (Q : Post bs) (X : XPost) :
    lkSfV2X64CanonΓPlain ro "lk_sf_corevm_exec_cb" as bs xs m Q X ↔
      sfCanonΓL1 lkSfRtLiveMod ro "lk_sf_corevm_exec_cb" as bs xs m Q
        (fun _ _ _ _ => False) := by
  dsimp only [lkSfV2X64CanonΓPlain, sfCanonΓ2Plain, sfCanonΓ1bPlain]
  rw [foldFnEnv_eq_of_not_mem (by decide :
      "lk_sf_corevm_exec_cb" ∉ lkSfV2AccelCbMod.fns.map Fn.name),
    foldFnEnv_eq_of_not_mem (by decide : "lk_sf_corevm_exec_cb" ∉ lkSfV2CbCoreMod.fns.map Fn.name),
    foldFnEnv_eq_of_not_mem (by decide : "lk_sf_corevm_exec_cb" ∉ lkSfV2SyncMod.fns.map Fn.name),
    foldFnEnv_eq_of_not_mem (by decide :
      "lk_sf_corevm_exec_cb" ∉ lkSfV2NbHelperMod.fns.map Fn.name)]
  have hnin2 : "lk_sf_corevm_exec_cb" ∉ lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name := by
    rw [kdhx_tcPlainNames_eq]; exact kdhx_corevm_not_tc
  have hExt : extendSemEnv (lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name)
      (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀)
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
      "lk_sf_corevm_exec_cb" as bs xs m Q (fun _ _ _ _ => False) =
      foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
        "lk_sf_corevm_exec_cb" as bs xs m Q (fun _ _ _ _ => False) := by
    dsimp only [extendSemEnv]; exact ite_eq_right hnin2
  rw [hExt, foldFnEnv_eq_of_not_mem (by decide :
    "lk_sf_corevm_exec_cb" ∉ lkSfAccHookMod.fns.map Fn.name)]

private theorem kdhx_Ψad_all (ro : RoState)
    (hDisjCb : ro.codeAddr "bv_solve_bytes_buf" ≠ ro.codeAddr "lk_sf_corevm_exec_cb")
    (hInj : ∀ s1 ∈ kdhxCodeSyms8, ∀ s2 ∈ kdhxCodeSyms8, ∀ p,
      ro.codeAddr s1 = some p → ro.codeAddr s2 = some p → s1 = s2) :
    let Ψ_ad := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
    v2ObsCodeSpecMono Ψ_ad ∧ v2ObsCodeSpecAll Ψ_ad := by
  intro Ψ_ad
  have ⟨hMPl, hAPl⟩ := kdhx_canonPlain_all ro hDisjCb
  have ⟨hMPre, hAPre⟩ := kdhx_canonPre_all ro hDisjCb
  have hXPl : v2ObsEnvXMono (lkSfV2X64CanonΓPlain ro) :=
    v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)
  have hXPre : v2ObsEnvXMono (lkSfV2X64CanonΓPre ro) :=
    v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)
  have hNbM := gf_nativeBinsCodeSpec_mono ro [bvSolveVerifiedBin]
  have hNbA : v2ObsCodeSpecAll (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) :=
    gf_nativeBinsCodeSpec_all ro bvSolveVerifiedBin
  have ⟨_, _, hAL1⟩ := kdhx_sfCanonΓL1_all ro
  have hAdMem8 : ∀ g ∈ lkSfV2AdCbSrc_fns, g.name ∈ kdhxCodeSyms8 := by
    intro g hg; simp only [lkSfV2AdCbSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> decide
  have hAdUnique : ∀ {g1 g2 : Fn}, g1 ∈ lkSfV2AdCbSrc_fns → g2 ∈ lkSfV2AdCbSrc_fns →
      g1.name = g2.name → g1 = g2 := by
    intro g1 g2 h1 h2 hnm
    simp only [lkSfV2AdCbSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hnm; decide)
  refine ⟨fun p a b xs m Q1 Q2 X1 X2 h hQ hX => ?_, fun {ι} hne p a b xs m Qs X hAll => ?_⟩
  · rcases h with ⟨g, hg, hca, ha, hb, h1⟩ | ⟨hca, ha, hb, h2⟩ | ⟨hca, ha, hb, h3⟩ |
        ⟨hca, ha, hb, h4⟩ | h5
    · subst ha; subst hb
      exact Or.inl ⟨g, hg, hca, rfl, rfl, hXPre _ _ _ _ _ _ _ _ hX (hMPre _ _ _ _ _ _ _ _ hQ h1)⟩
    · subst ha; subst hb
      exact Or.inr (Or.inl ⟨hca, rfl, rfl, hXPre _ _ _ _ _ _ _ _ hX (hMPre _ _ _ _ _ _ _ _ hQ h2)⟩)
    · subst ha; subst hb
      exact Or.inr (Or.inr (Or.inl ⟨hca, rfl, rfl,
        hXPl _ _ _ _ _ _ _ _ hX (hMPl _ _ _ _ _ _ _ _ hQ h3)⟩))
    · subst ha; subst hb
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hca, rfl, rfl,
        hXPre _ _ _ _ _ _ _ _ hX (hMPre _ _ _ _ _ _ _ _ hQ h4)⟩)))
    · rcases h5 with hNb0 | ⟨ha, hb, hca, hvm⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hNbM p a b xs m Q1 Q2 X1 X2 hNb0 hQ hX)))))
      · subst ha; subst hb
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hca,
          hXPl _ _ _ _ _ _ _ _ hX (hMPl _ _ _ _ _ _ _ _ hQ hvm)⟩))))
  · haveI : Nonempty ι := hne; obtain ⟨i0⟩ := hne
    have hNeq : ∀ s1 ∈ kdhxCodeSyms8, ∀ s2 ∈ kdhxCodeSyms8, s1 ≠ s2 →
        ro.codeAddr s1 = some p → ro.codeAddr s2 = some p → False :=
      fun s1 hs1 s2 hs2 hneS h1 h2 => hneS (hInj s1 hs1 s2 hs2 p h1 h2)
    have hAdNe : ∀ g ∈ lkSfV2AdCbSrc_fns, ∀ s ∈ kdhxCodeSyms8,
        s ∉ lkSfV2AdCbSrc_fns.map Fn.name → ro.codeAddr g.name = some p →
        ro.codeAddr s = some p → False := fun g hg s hs hns h1 h2 =>
      hNeq g.name (hAdMem8 g hg) s hs (fun heq => hns (heq ▸ List.mem_map_of_mem hg)) h1 h2
    have hCoreAll : ro.codeAddr "lk_sf_corevm_exec_cb" = some p →
        ∀ (ha : [i64, i64, i64, i64, i64, i64] = a) (hb : [i32] = b),
        sfCanonΓL1 lkSfRtLiveMod ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]
          (ha ▸ xs) m (fun r m' => ∀ i, (hb ▸ Qs i) r m') (fun _ _ _ _ => False) := by
      intro hca0 ha hb; subst ha; subst hb
      refine hAL1 fun i => ?_
      rcases hAll i with ⟨gi, hgi, hcai, _⟩ | ⟨hcai, _⟩ | ⟨hcai, _⟩ | ⟨_, _, _, hi⟩ | hi5
      · exact False.elim (hAdNe gi hgi _ (by decide) (by decide) hcai hca0)
      · exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
      · exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
      · exact (kdhx_corevm_in_pre_iff_L1 ro _ _ _ _ _ _).mp hi
      · rcases hi5 with ⟨bin, hmb, _, _, hcai, _⟩ | ⟨_, _, _, hi⟩
        · simp only [List.mem_singleton] at hmb; subst hmb
          exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
        · exact (kdhx_corevm_in_plain_iff_L1 ro _ _ _ _ _ _).mp hi
    rcases hAll i0 with ⟨g0, hg0, hca0, ha, hb, _⟩ | ⟨hca0, ha, hb, _⟩ | ⟨hca0, ha, hb, _⟩ |
        ⟨hca0, ha, hb, _⟩ | h5
    · subst ha; subst hb
      refine Or.inl ⟨g0, hg0, hca0, rfl, rfl, hAPre fun i => ?_⟩
      rcases hAll i with ⟨gi, hgi, hcai, _, _, hi⟩ | ⟨hcai, _⟩ | ⟨hcai, _⟩ | ⟨hcai, _⟩ | hi5
      · have hEq := hAdUnique hgi hg0 (hInj gi.name (hAdMem8 gi hgi) g0.name (hAdMem8 g0 hg0) p
          hcai hca0)
        subst hEq; exact hi
      · exact False.elim (hAdNe g0 hg0 _ (by decide) (by decide) hca0 hcai)
      · exact False.elim (hAdNe g0 hg0 _ (by decide) (by decide) hca0 hcai)
      · exact False.elim (hAdNe g0 hg0 _ (by decide) (by decide) hca0 hcai)
      · rcases hi5 with ⟨bin, hmb, _, _, hcai, _⟩ | ⟨_, _, hcai, _⟩
        · simp only [List.mem_singleton] at hmb; subst hmb
          exact False.elim (hAdNe g0 hg0 _ (by decide) (by decide) hca0 hcai)
        · exact False.elim (hAdNe g0 hg0 _ (by decide) (by decide) hca0 hcai)
    · subst ha; subst hb
      refine Or.inr (Or.inl ⟨hca0, rfl, rfl, hAPre fun i => ?_⟩)
      rcases hAll i with ⟨gi, hgi, hcai, _⟩ | ⟨_, _, _, hi⟩ | ⟨hcai, _⟩ | ⟨hcai, _⟩ | hi5
      · exact False.elim (hAdNe gi hgi _ (by decide) (by decide) hcai hca0)
      · exact hi
      · exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
      · exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
      · rcases hi5 with ⟨bin, hmb, _, _, hcai, _⟩ | ⟨_, _, hcai, _⟩
        · simp only [List.mem_singleton] at hmb; subst hmb
          exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
        · exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
    · subst ha; subst hb
      refine Or.inr (Or.inr (Or.inl ⟨hca0, rfl, rfl, hAPl fun i => ?_⟩))
      rcases hAll i with ⟨gi, hgi, hcai, _⟩ | ⟨hcai, _⟩ | ⟨_, _, _, hi⟩ | ⟨hcai, _⟩ | hi5
      · exact False.elim (hAdNe gi hgi _ (by decide) (by decide) hcai hca0)
      · exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
      · exact hi
      · exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
      · rcases hi5 with ⟨bin, hmb, _, _, hcai, _⟩ | ⟨_, _, hcai, _⟩
        · simp only [List.mem_singleton] at hmb; subst hmb
          exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
        · exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
    · subst ha; subst hb
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hca0, rfl, rfl,
        (kdhx_corevm_in_pre_iff_L1 ro _ _ _ _ _ _).mpr (hCoreAll hca0 rfl rfl)⟩)))
    · rcases h5 with ⟨bin, hmb, ha, hb, hca0, _⟩ | ⟨ha, hb, hca0, _⟩
      · simp only [List.mem_singleton] at hmb; subst hmb; subst ha; subst hb
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hNbA fun i => ?_)))))
        rcases hAll i with ⟨gi, hgi, hcai, _⟩ | ⟨hcai, _⟩ | ⟨hcai, _⟩ | ⟨hcai, _⟩ | hi5
        · exact False.elim (hAdNe gi hgi _ (by decide) (by decide) hcai hca0)
        · exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
        · exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
        · exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
        · rcases hi5 with hnb | ⟨_, _, hcai, _⟩
          · exact hnb
          · exact False.elim (hNeq _ (by decide) _ (by decide) (by decide) hca0 hcai)
      · subst ha; subst hb
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hca0,
          (kdhx_corevm_in_plain_iff_L1 ro _ _ _ _ _ _).mpr (hCoreAll hca0 rfl rfl)⟩))))

private theorem kdhx_wpRoInd_lift {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} {e : Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hΓ : Env.le Γ₁ Γ₂) (hΨ : ∀ p a b x m0 Q0 X0, Ψ₁ p a b x m0 Q0 X0 → Ψ₂ p a b x m0 Q0 X0)
    (h : wpRoInd ro Γ₁ Ψ₁ Q X e m) : wpRoInd ro Γ₂ Ψ₂ Q X e m :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro)
    (fun g a b x m0 Q0 _ hg => hΓ g a b x m0 Q0 _ hg) hΨ
    (fun _ _ hp => hp) (fun _ _ _ _ hx => hx) _ m h

private theorem kdhx_foldFnEnv_le_code {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) (hΨ : ∀ p a b x m Q X, Ψ₁ p a b x m Q X → Ψ₂ p a b x m Q X) :
    ∀ (fs : List Fn), Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs)
  | [] => fun g a b xs m Q _ h => hle g a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs => by
    have hstep : Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
      intro g a b xs m Q _ h; dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢; rcases h with ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, kdhx_wpRoInd_lift hle hΨ hwp⟩
      · rw [ite_eq_right hnm] at h ⊢; exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact kdhx_foldFnEnv_le_code hstep hΨ fs

mutual
private theorem kdhx_wpRoInd_noCallInd_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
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
    exact Op.wp_mono (fun r => kdhx_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m) h
  | roAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp, kdhx_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | fnAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp, kdhx_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | load _ _ hk =>
    intro Q X m ⟨v, hv, h⟩; exact ⟨v, hv, kdhx_wpRoInd_noCallInd_aux hΓ (hk v ()) hno m h⟩
  | store _ _ hk => intro Q X m ⟨hok, h⟩; exact ⟨hok, kdhx_wpRoInd_noCallInd_aux hΓ hk hno _ h⟩
  | call _ _ hk => intro Q X m ⟨P, E, hc, hP, hE⟩; exact ⟨P, E, hΓ _ _ _ _ _ _ _ hc,
      fun r m' hr => kdhx_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callTable _ _ _ hk => intro Q X m ⟨f, hf, P, E, hc, hP, hE⟩; exact ⟨f, hf, P, E,
      hΓ _ _ _ _ _ _ _ hc,
      fun r m' hr => kdhx_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callInd _ _ _ => simp [exprNoCallInd] at hno
  | @stackalloc _ _ _ _ _ _ _ _ _ hbody hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hd mall hm done hdone =>
      kdhx_wpRoInd_noCallInd_aux hΓ (hbody p () done ()) hno.1 mall
        (h p bs hal hlen hd mall hm done fun res mout ⟨m', hm', hk'⟩ => hdone res mout
          ⟨m', hm', kdhx_wpRoInd_noCallInd_aux hΓ (hk res (Tup.units _)) hno.2 m' hk'⟩)⟩
  | jnz _ ht he =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m ⟨h1, h2⟩
    exact ⟨fun c => kdhx_wpRoInd_noCallInd_aux hΓ ht hno.1 m (h1 c),
      fun c => kdhx_wpRoInd_noCallInd_aux hΓ he hno.2 m (h2 c)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ h; exact h
  | @group _ _ _ _ _ _ _ hbs hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m h Js hcl
    refine kdhx_wpRoInd_noCallInd_aux hΓ (hk Js (Tup.units _)) hno.2 m (h Js ?_)
    rw [closedRoInd_iff] at hcl ⊢; intro _ i xs m' hb
    exact hcl i xs m' (kdhx_wpRoInd_noCallInd_blocks hΓ (hbs Js (Tup.units _)) hno.1 i xs m' hb)

private theorem kdhx_wpRoInd_noCallInd_blocks {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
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
    | here => exact kdhx_wpRoInd_noCallInd_aux hΓ (hb xs (Tup.units _)) hno.1 m h
    | there i' => exact kdhx_wpRoInd_noCallInd_blocks hΓ hbs hno.2 i' xs m h
end

private theorem kdhx_foldFnEnv_noCallInd_le {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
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
        exact ⟨ha, hr, kdhx_wpRoInd_noCallInd_aux hle
          (hfWf Val (fun _ => Unit) Cont (fun _ => Unit) (ha ▸ xs) (Tup.units f.as)) hfNo m hwp⟩
      · rw [ite_eq_right hnm] at h ⊢; exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact kdhx_foldFnEnv_noCallInd_le hstep fs (fun g hg => hwf g (List.mem_cons_of_mem _ hg))

private theorem kdhx_accelCbEnv_le_canonPlain (ro : RoState) :
    Env.le (sfV2AccelCbEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro)) (lkSfV2X64CanonΓPlain ro) := by
  have hSplit : lkSfV2CbAll_fns = lkSfV2NbHelperMod.fns ++
      (lkSfV2SyncMod.fns ++ (lkSfV2CbCoreMod.fns ++ lkSfV2AccelCbMod.fns)) := by
    dsimp only [lkSfV2CbAll_fns, SingleFile.UnivV2AccelTcSafeCbLifts.lkSfV2CbPreAccel_fns,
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
      rw [ite_eq_left (kdhx_tcPlainNames_eq ▸ (kdhx_tcNames_iff g).mpr hm)]; exact h
    · rw [ite_eq_right hm] at h
      rw [ite_eq_right (fun h' => hm ((kdhx_tcNames_iff g).mp (kdhx_tcPlainNames_eq ▸ h')))]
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
  have h1 := kdhx_foldFnEnv_le_code (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (Ψ₂ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) hBaseEq (fun _ _ _ _ _ _ _ h => h)
    lkSfV2NbHelperMod.fns
  have h2 := kdhx_foldFnEnv_noCallInd_le (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (Ψ₂ := lkSfBotCodeSpec)
    h1 lkSfV2SyncMod.fns hSyncNo
  have h3 := kdhx_foldFnEnv_le_code (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (Ψ₂ := lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    h2 (fun _ _ _ _ _ _ _ h => Or.inl h) lkSfV2CbCoreMod.fns
  exact kdhx_foldFnEnv_noCallInd_le h3 lkSfV2AccelCbMod.fns hAccNo

private theorem kdhx_pre_l1_short_guard (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) (lkSfV2X64CanonΓPre ro) ∧
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓPre ro) ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]) ∧
    (lkSfV2X64CanonΓPre ro).Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec := by
  have hnd := lkSfV2KissatAllX64_namesNodup; dsimp only [lkSfV2FullMod] at hnd
  have hSp3b : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  rw [hSp3b] at hnd; simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, _, _⟩, dNbAd⟩, dTcRest⟩, d1bRest⟩, d1Rest⟩ := hnd
  have hTcSub : ∀ nm ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name,
      nm ∈ lkSfTcEngine_fns.map Fn.name := fun nm hm => (kdhx_tcNames_iff nm).mp hm
  have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  have hdom1b := envDomSub_foldFn (ro := ro) (Ψ := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (fns := lkSfAccHookMod.fns) hdom1
  let Γ2 := extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (fun G => lkSfV2TcX64SccCert.sem G) (lkSfV2X64CanonΓ1b ro)
  have hdom2 := envDomSub_extendSem (names := lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (sem := fun G => lkSfV2TcX64SccCert.sem G) hdom1b
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2 lkSfV2NbHelperMod.fns
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have h1_1b : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓ1b ro) :=
    foldFnEnv_le (by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _) hdom1 h1b
      (fun n hn h => d1Rest n h n (List.mem_append_left _ hn) rfl)
  have h1b_2 : Env.le (lkSfV2X64CanonΓ1b ro) Γ2 :=
    extendSemEnv_le (foldFnEnv_xFree _ _ _ _) hdom1b fun n hn h => by
      have hn' := hTcSub n hn
      rcases List.mem_append.mp h with h | h
      · exact d1bRest n h n (List.mem_append_left _ hn') rfl
      · exact d1Rest n h n (List.mem_append_right _ (List.mem_append_left _ hn')) rfl
  have h2_nb : Env.le Γ2 Γnb :=
    foldFnEnv_le (extendSemEnv_xFree _ _ _) hdom2 hnb fun n hn h => by
      simp only [List.mem_append] at h
      rcases h with h | h | h
      · exact dTcRest n (hTcSub n h) n (List.mem_append_left _ hn) rfl
      · exact d1bRest n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl
      · exact d1Rest n h n
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hn))) rfl
  have h1_nb : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γnb := fun g a b x m P E h =>
    h2_nb g a b x m P E (h1b_2 g a b x m P E (h1_1b g a b x m P E h))
  have dPreRest : ∀ n ∈ lkSfV2AdPre_fns.map Fn.name,
      n ∉ lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) := fun n hn h => by
    simp only [List.mem_append] at h
    rcases h with h | h | h | h
    · exact dNbAd n h n (List.mem_append_left _ hn) rfl
    · exact dTcRest n (hTcSub n h) n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl
    · exact d1bRest n h n
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hn))) rfl
    · exact d1Rest n h n (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hn)))) rfl
  have hnb_pre : Env.le Γnb (lkSfV2X64CanonΓPre ro) :=
    foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hdomNb hpre dPreRest
  have h1_pre : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓPre ro) :=
    fun g a b x m P E h => hnb_pre g a b x m P E (h1_nb g a b x m P E h)
  have h1E_pre : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) (lkSfV2X64CanonΓPre ro) :=
    fun g a b x m P E h => h1_pre g a b x m P E (sfCanonΓL1_empty_le_ro ro g a b x m P E h)
  have hShort : (lkSfV2X64CanonΓPre ro).Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]) := by
    let hPre := lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns.take 1
    let hMid := lkSfV2IndHelperSrc_fns.drop 3 ++ lkSfV2IndCheckSrc_fns ++
      lkSfV2IndBuildSrc_fns ++ lkSfV2IndEntrySrc_fns
    have hH : lkSfV2IndHelperSrc_fns =
        lkSfV2IndHelperSrc_fns.take 1 ++
          lk_v2_ind_mk_short_str :: lk_v2_ind_mk_short_name :: lkSfV2IndHelperSrc_fns.drop 3 := rfl
    have hSplitPre : lkSfV2AdPre_fns =
        hPre ++ lk_v2_ind_mk_short_str :: lk_v2_ind_mk_short_name ::
          (hMid ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) := by
      dsimp only [lkSfV2AdPre_fns, lkSfV2SimpleInd_fns, hPre, hMid]; conv => lhs; rw [hH]
      simp only [List.append_assoc, List.cons_append]
    have hStrWf : lk_v2_ind_mk_short_str.Wf := lkSfV2SimpleInd_fns_wf _ (by
      dsimp only [lkSfV2SimpleInd_fns]; rw [hH]; simp)
    have hNmWf : lk_v2_ind_mk_short_name.Wf := lkSfV2SimpleInd_fns_wf _ (by
      dsimp only [lkSfV2SimpleInd_fns]; rw [hH]; simp)
    have hNmNotSuf : "lk_v2_ind_mk_short_name" ∉
        (hMid ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns).map Fn.name := by
      have hnd0 := hpre
      rw [hSplitPre, List.map_append, List.map_cons, List.map_cons,
        List.nodup_append, List.nodup_cons, List.nodup_cons] at hnd0
      exact hnd0.2.1.2.1
    let Γa := foldFnEnv ro lkSfBotCodeSpec Γnb hPre
    have hL1a : ∀ g a b, g ∈ ["lk_alloc_string", "lk_name_anon", "lk_name_mk_str"] →
        ∀ xs m P E, sfCanonΓL1 lkSfRtLiveMod ro g a b xs m P E → Γa g a b xs m P E := by
      intro g a b hgm xs m P E hg
      have hnin : g ∉ hPre.map Fn.name := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hgm
        rcases hgm with rfl | rfl | rfl <;> decide
      dsimp only [Γa]; rw [foldFnEnv_eq_of_not_mem hnin]; exact h1_nb g a b xs m P E hg
    have hStrLe : ∀ xs m P E,
        extendFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lk_v2_ind_mk_short_str
          "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m P E →
        extendFnEnv ro lkSfBotCodeSpec Γa lk_v2_ind_mk_short_str
          "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m P E := by
      intro xs m P E h; dsimp only [extendFnEnv] at h ⊢
      have hEqStr : "lk_v2_ind_mk_short_str" = lk_v2_ind_mk_short_str.name := rfl
      rw [ite_eq_left hEqStr] at h ⊢; obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hStrWf
        (allowed := [("lk_alloc_string", [i64, i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' Q' X' hg => ?_)
        xs m P (fun _ _ _ _ => False) hw⟩
      simp only [List.mem_singleton] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      exact hL1a _ _ _ (by simp) x m' Q' X' hg
    have hxNb : EnvXFree Γnb := foldFnEnv_xFree _ _ _ _
    intro xs m Q X hs
    change foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2AdPre_fns
      "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X
    rw [hSplitPre, foldFnEnv_append ro lkSfBotCodeSpec hxNb]
    dsimp only [foldFnEnv]; rw [foldFnEnv_eq_of_not_mem hNmNotSuf]
    dsimp only [foldFnEnv, extendFnEnv] at hs ⊢
    have hEqNm : "lk_v2_ind_mk_short_name" = lk_v2_ind_mk_short_name.name := rfl
    rw [ite_eq_left hEqNm] at hs ⊢; obtain ⟨_, _, hw⟩ := hs
    refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hNmWf
      (allowed := [lk_v2_ind_mk_short_str.sig, ("lk_name_anon", [], [i64]),
        ("lk_name_mk_str", [i64, i64, i64], [i64])])
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' Q' X' hg => ?_)
      xs m Q (fun _ _ _ _ => False) hw⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hStrLe x m' Q' X' hg
    · dsimp only [extendFnEnv] at hg ⊢
      rw [ite_eq_right (by decide : "lk_name_anon" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
      exact hL1a _ _ _ (by simp) x m' Q' (fun _ _ _ _ => False) hg
    · dsimp only [extendFnEnv] at hg ⊢
      rw [ite_eq_right (by decide : "lk_name_mk_str" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
      exact hL1a _ _ _ (by simp) x m' Q' (fun _ _ _ _ => False) hg
  have hGd : (lkSfV2X64CanonΓPre ro).Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec := by
    have hSp : lkSfV2AdPre_fns = (lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns) ++ lkSfV2AdCbSrc_fns :=
      rfl
    have hpre' := hpre; rw [hSp, List.map_append, List.nodup_append] at hpre'
    have hpre2 := hpre'.1; rw [List.map_append, List.nodup_append] at hpre2
    have hL1Ind : Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
        (foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2SimpleInd_fns) := fun g a b x m P E h =>
      foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hdomNb hpre2.1
        (fun nm hnm hm => dPreRest nm (hSp ▸ List.map_append .. ▸ List.mem_append_left _
          (List.map_append .. ▸ List.mem_append_left _ hnm)) hm)
        g a b x m P E (h1_nb g a b x m P E h)
    have hGdLe := kdhx_foldFnEnv_le_code (ro := ro) (Ψ₁ := sfBotCodeSpec) (Ψ₂ := lkSfBotCodeSpec)
      hL1Ind (fun _ _ _ _ _ _ _ h => h) lkSfV2GuardSrc_fns
    have hxNb : EnvXFree Γnb := foldFnEnv_xFree _ _ _ _
    intro xs m Q X hs
    change foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2AdPre_fns
      "lk_sf_v2_decl_depth_no_mdata" [i64, i64, i64] [i32] xs m Q X
    rw [hSp, foldFnEnv_append ro lkSfBotCodeSpec hxNb,
      foldFnEnv_eq_of_not_mem (by decide :
        "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdCbSrc_fns.map Fn.name),
      foldFnEnv_append ro lkSfBotCodeSpec hxNb]
    exact hGdLe _ _ _ xs m Q X (sfV2GuardEnv_has_v2_decl_depth_no_mdata ro sfBotCodeSpec
      UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup xs m Q X hs)
  exact ⟨h1E_pre, h1_pre, hShort, hGd⟩

private theorem kdhx_foldFnEnv_sig_eq {ro Ψ Γ₀ f} :
    ∀ {fs : List Fn}, f ∈ fs → (fs.map Fn.name).Nodup →
      ∀ {as bs xs m Q X}, foldFnEnv ro Ψ Γ₀ fs f.name as bs xs m Q X →
        as = f.as ∧ bs = f.rs := by
  intro fs hmem hnd
  induction fs generalizing Γ₀ with
  | nil => cases hmem
  | cons g gs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · intro as bs xs m Q X h
      rw [foldFnEnv, foldFnEnv_eq_of_not_mem hnd.1] at h
      simp only [extendFnEnv, ↓reduceIte] at h; exact ⟨h.1, h.2.1⟩
    · exact fun h => ih hmem' hnd.2 h

/-! ## 1. Direct `byteSemRoRel8M` on `"bv_solve_bytes_buf"` Inside `lkSfV2KissatX64Img` -/

theorem lkSfV2ArbCircuitDeclHooksX64_bvSolve_byteSemRoRel8M (workCap : Nat) :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M (bvSolveBufDom workCap)
      "bv_solve_bytes_buf" (bvSolveBufAbi workCap) bvSolveBufPost ∧
    (∀ ins obs, bvSolveBufDom workCap ins = true →
      lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "bv_solve_bytes_buf" (bvSolveBufAbi workCap) ins obs → bvSolveBufPost ins obs) := by
  have hspec : lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M (bvSolveBufDom workCap)
      "bv_solve_bytes_buf" (bvSolveBufAbi workCap) bvSolveBufPost := by
    have hok := RoImageOk.of_nxValid lkSfV2KissatX64Img_built.2.2.1
    refine x64_spec_byteSemRoRel8M_of_roBuild (nX := 0) lkSfV2KissatX64Img_built.1
      (by unfold maxNativeStack8M; omega : 2048 ≤ maxNativeStack8M)
      lkSfV2KissatAllX64Code_noBareRel (Nat.le_refl maxNativeArenaBytes)
      (hok.entry_ok "bv_solve_bytes_buf" kdhx_bvSolve_mem_roExports)
      (kdhx_bvSolveBufAbi_scratchWellFormed workCap) fun baseAddr halign hfit => ?_
    refine ⟨fun args m Q X => bvSolveBufUnit.bodyEnv "bv_solve_bytes_buf" qbe3Sig [i64] args m Q
        (fun g cs xs m' => X g (x64LegalTarget.legalSig cs) (encodeTup x64LegalTarget cs xs) m'),
      kdhx_bvSolveBuf_fnSpecRo_of_built baseAddr halign hfit, ?_⟩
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

/-! ## 2. Direct `8 MiB` `FnSpecGen` on `"lk_sf_v2_check_decl_hooks"` & `mode_v_with_jit` -/

private theorem kdhx_sfCanonΓL1_dom (ro : RoState) :
    EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
  unfold sfCanonΓL1
  simpa only [List.append_nil] using
    envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot

private theorem kdhx_sfCanonΓL1_wp (ro : RoState) :
    ∀ f ∈ lkSfRtLiveMod.fns, ∀ xs m P E, sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (sfCanonΓL1 lkSfRtLiveMod ro) sfBotCodeSpec f.body xs m P E := by
  unfold sfCanonΓL1
  exact foldFnEnv_wp (fun _ _ _ _ _ _ _ _ h => False.elim h) envDomSub_bot
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup (fun _ _ hm => (List.not_mem_nil hm).elim)

private theorem kdhx_full6_disj :
    (lkSfAccHookMod.fns.map Fn.name).Nodup ∧
    (lkSfV2NbHelperMod.fns.map Fn.name).Nodup ∧
    (lkSfV2AdPre_fns.map Fn.name).Nodup ∧
    (lkSfV2AdPost_fns.map Fn.name).Nodup ∧
    (∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name) ∧
    (∀ nm ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name,
      nm ∉ lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) ∧
    (∀ nm ∈ lkSfV2NbHelperMod.fns.map Fn.name,
      nm ∉ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) ∧
    (∀ nm ∈ lkSfV2AdPre_fns.map Fn.name,
      nm ∉ lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
         (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) ∧
    (∀ nm ∈ lkSfV2AdPost_fns.map Fn.name,
      nm ∉ lkSfV2AdPre_fns.map Fn.name ++
        (lkSfV2NbHelperMod.fns.map Fn.name ++
         (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)))) := by
  have hnd := lkSfV2KissatAllX64_namesNodup; dsimp only [lkSfV2FullMod] at hnd
  have hSp3b : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  rw [hSp3b] at hnd; simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, hpost, dPP⟩, dNA⟩, dTR⟩, d1bR⟩, d1R⟩ := hnd
  have hTcSub : ∀ nm ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name,
      nm ∈ lkSfTcEngine_fns.map Fn.name := fun nm hm => (kdhx_tcNames_iff nm).mp hm
  refine ⟨h1b, hnb, hpre, hpost.1, fun n hn h => d1R n h n (List.mem_append_left _ hn) rfl,
    fun n hn h => (List.mem_append.mp h).elim
      (fun h => d1bR n h n (List.mem_append_left _ (hTcSub n hn)) rfl)
      (fun h => d1R n h n (List.mem_append_right _ (List.mem_append_left _ (hTcSub n hn))) rfl),
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h
      · exact dTR n (hTcSub n h) n (List.mem_append_left _ hn) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ hn))) rfl,
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h | h
      · exact dNA n h n (List.mem_append_left _ hn) rfl
      · exact dTR n (hTcSub n h) n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ hn))) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ hn)))) rfl,
    fun n hn h => by
      have hn' := List.mem_append_left (bvSolveBufUnit.mod.fns.map Fn.name) hn
      simp only [List.mem_append] at h; rcases h with h | h | h | h | h
      · exact dPP n h n hn' rfl
      · exact dNA n h n (List.mem_append_right _ hn') rfl
      · exact dTR n (hTcSub n h) n (List.mem_append_right _ (List.mem_append_right _ hn')) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ hn'))) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ hn')))) rfl⟩

private theorem kdhx_adLayer_split_sub :
    (∀ s ∈ lkSfV2SyncMod.fns.map Fn.name, s ∈ lkSfV2AdPre_fns.map Fn.name) ∧
    (∀ s ∈ lkSfV2CbCoreMod.fns.map Fn.name, s ∈ lkSfV2AdPost_fns.map Fn.name) ∧
    (∀ s ∈ lkSfV2AccelCbMod.fns.map Fn.name, s ∈ lkSfV2AdPost_fns.map Fn.name) ∧
    (lkSfV2SyncMod.fns.map Fn.name).Nodup ∧
    (lkSfV2CbCoreMod.fns.map Fn.name).Nodup ∧
    (lkSfV2AccelCbMod.fns.map Fn.name).Nodup ∧
    (∀ a ∈ lkSfV2CbCoreMod.fns.map Fn.name, ∀ b ∈ lkSfV2AccelCbMod.fns.map Fn.name, a ≠ b) := by
  have hPostNd := kdhx_full6_disj.2.2.2.1
  have hCbDisj : (lkSfV2CbCoreMod.fns.map Fn.name ++ lkSfV2AccelCbMod.fns.map Fn.name).Nodup := by
    dsimp only [lkSfV2AdPost_fns] at hPostNd
    simp only [List.map_append, List.append_assoc, List.nodup_append] at hPostNd
    obtain ⟨_, ⟨hMv, ⟨hNb, ⟨_, ⟨_, _, _⟩, _⟩, dNbRest⟩, dMvRest⟩, _⟩ := hPostNd
    have hCbNd : (lkSfV2CbCoreMod.fns.map Fn.name).Nodup := by
      dsimp only [lkSfV2CbCoreMod, lkSfV2CbCore_fns]; rw [List.map_append]
      exact List.nodup_append.mpr
        ⟨hMv, hNb, fun a ha b hb => dMvRest a ha b (List.mem_append_left _ hb)⟩
    have hAccInEnt : "lk_sf_v2_accel_cb" ∈ lkSfV2EntrySrc_fns.map Fn.name :=
      List.mem_map_of_mem (f := Fn.name) (a := lk_sf_v2_accel_cb)
        (by dsimp only [lkSfV2EntrySrc_fns]; exact List.mem_cons_self)
    refine List.nodup_append.mpr ⟨hCbNd, by decide, fun a ha b hb => ?_⟩
    simp only [lkSfV2AccelCbMod, List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb
    dsimp only [lkSfV2CbCoreMod, lkSfV2CbCore_fns] at ha
    rcases List.mem_append.mp (List.map_append .. ▸ ha) with ha1 | ha2
    · exact dMvRest a ha1 _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ hAccInEnt)))
    · exact dNbRest a ha2 _ (List.mem_append_right _ (List.mem_append_right _ hAccInEnt))
  refine ⟨?_, ?_, ?_, by decide, (List.nodup_append.mp hCbDisj).1, by decide,
    (List.nodup_append.mp hCbDisj).2.2⟩
  · intro s hs
    simp only [lkSfV2SyncMod, List.map_cons, List.map_nil, List.mem_singleton] at hs; subst hs
    dsimp only [lkSfV2AdPre_fns]; simp only [List.map_append, List.mem_append]
    exact Or.inl (Or.inl (List.mem_map_of_mem (f := Fn.name) (a := lk_sf_v2_sync_ctx_env) (by
      dsimp only [lkSfV2SimpleInd_fns]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ?_)))
      dsimp only [lkSfV2SyncSrc_fns]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
  · intro s hs
    dsimp only [lkSfV2CbCoreMod, lkSfV2CbCore_fns, lkSfV2AdPost_fns] at hs ⊢
    simp only [List.map_append, List.append_assoc, List.mem_append] at hs ⊢
    rcases hs with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
  · intro s hs
    simp only [lkSfV2AccelCbMod, List.map_cons, List.map_nil, List.mem_singleton] at hs; subst hs
    dsimp only [lkSfV2AdPost_fns]; simp only [List.map_append, List.append_assoc, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map_of_mem (f := Fn.name)
      (a := lk_sf_v2_accel_cb) (by dsimp only [lkSfV2EntrySrc_fns]; exact List.mem_cons_self))))))

private theorem kdhx_canonΓPlain_xFree (ro : RoState) : EnvXFree (lkSfV2X64CanonΓPlain ro) :=
  foldFnEnv_xFree ro lkSfBotCodeSpec _ lkSfV2AccelCbMod.fns

private theorem kdhx_canonΓ_xFree (ro : RoState) : EnvXFree (lkSfV2X64CanonΓ ro) :=
  foldFnEnv_xFree ro _ _ lkSfV2AdPost_fns

private theorem kdhx_plain_stage_ok (ro : RoState) :
    (∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns, ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      lkSfV2TcX64PlainSccCert.sem (lkSfV2X64CanonΓPlain ro) f.name f.as f.rs xs m P E) ∧
    (∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro)
        (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) f.body xs m P E) ∧
    (∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro)
        (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) f.body xs m P E) ∧
    (∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro) lkSfBotCodeSpec f.body xs m P E) := by
  obtain ⟨h1b, hnb, _, _, d1b, d2B, dNb, dPre', dPost'⟩ := kdhx_full6_disj
  obtain ⟨hSyncPre, hCbPost, hAccPost, hSyncNd, hCbNd, hAccNd, dCbAcc⟩ := kdhx_adLayer_split_sub
  let Γ2P := sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2P lkSfV2NbHelperMod.fns
  let Γsync := foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2SyncMod.fns
  let Γcb := foldFnEnv ro (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    Γsync lkSfV2CbCoreMod.fns
  have hdom1 := kdhx_sfCanonΓL1_dom ro
  have hdom1b := envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 : EnvDomSub Γ2P (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
    kdhx_tcPlainNames_eq ▸ envDomSub_extendSem hdom1b
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have hdomSync := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec)
    (fns := lkSfV2SyncMod.fns) hdomNb
  have hdomCb := envDomSub_foldFn (ro := ro)
    (Ψ := lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    (fns := lkSfV2CbCoreMod.fns) hdomSync
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hx1b : EnvXFree (sfCanonΓ1bPlain lkSfRtLiveMod ro) := foldFnEnv_xFree _ _ _ _
  have hx2 : EnvXFree Γ2P := extendSemEnv_xFree _ _ _
  have hxNb : EnvXFree Γnb := foldFnEnv_xFree _ _ _ _
  have hxSync : EnvXFree Γsync := foldFnEnv_xFree _ _ _ _
  have hxCb : EnvXFree Γcb := foldFnEnv_xFree _ _ _ _
  have d2 : ∀ n ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name,
      n ∉ lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name :=
    fun n hn => d2B n (kdhx_tcPlainNames_eq ▸ hn)
  have dSync : ∀ n ∈ lkSfV2SyncMod.fns.map Fn.name, n ∉ lkSfV2NbHelperMod.fns.map Fn.name ++
      (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
       (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
    fun n hn => dPre' n (hSyncPre n hn)
  have dCb : ∀ n ∈ lkSfV2CbCoreMod.fns.map Fn.name, n ∉ lkSfV2SyncMod.fns.map Fn.name ++
      (lkSfV2NbHelperMod.fns.map Fn.name ++ (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) :=
    fun n hn hm => dPost' n (hCbPost n hn) ((List.mem_append.mp hm).elim
      (fun h => List.mem_append_left _ (hSyncPre n h)) (List.mem_append_right _))
  have dAcc : ∀ n ∈ lkSfV2AccelCbMod.fns.map Fn.name, n ∉ lkSfV2CbCoreMod.fns.map Fn.name ++
      (lkSfV2SyncMod.fns.map Fn.name ++ (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)))) :=
    fun n hn hm => (List.mem_append.mp hm).elim (fun h => dCbAcc n h n hn rfl) fun h =>
      dPost' n (hAccPost n hn) ((List.mem_append.mp h).elim
        (fun hs => List.mem_append_left _ (hSyncPre n hs)) (List.mem_append_right _))
  have hle_cb_acc : Env.le Γcb (lkSfV2X64CanonΓPlain ro) :=
    foldFnEnv_le (ro := ro) (Ψ := lkSfBotCodeSpec) hxCb hdomCb hAccNd dAcc
  have hle_sync_fin : Env.le Γsync (lkSfV2X64CanonΓPlain ro) := fun g a b x m P E h =>
    hle_cb_acc g a b x m P E (foldFnEnv_le hxSync hdomSync hCbNd dCb g a b x m P E h)
  have hle_nb_fin : Env.le Γnb (lkSfV2X64CanonΓPlain ro) := fun g a b x m P E h =>
    hle_sync_fin g a b x m P E (foldFnEnv_le hxNb hdomNb hSyncNd dSync g a b x m P E h)
  have hle_2_fin : Env.le Γ2P (lkSfV2X64CanonΓPlain ro) := fun g a b x m P E h =>
    hle_nb_fin g a b x m P E (foldFnEnv_le hx2 hdom2 hnb dNb g a b x m P E h)
  have hle_1b_fin : Env.le (sfCanonΓ1bPlain lkSfRtLiveMod ro) (lkSfV2X64CanonΓPlain ro) :=
    fun g a b x m P E h => hle_2_fin g a b x m P E (extendSemEnv_le hx1b hdom1b d2 g a b x m P E h)
  have hle_1_fin : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓPlain ro) :=
    fun g a b x m P E h => hle_1b_fin g a b x m P E (foldFnEnv_le hx1 hdom1 h1b d1b g a b x m P E h)
  have hTo2 : ∀ {s}, s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) →
      ∀ {a b x m P E}, lkSfV2X64CanonΓPlain ro s a b x m P E →
        Γ2P s a b x m P (fun _ _ _ _ => False) := by
    intro s hm a b x m P E h; dsimp only [lkSfV2X64CanonΓPlain] at h
    have h1 := (foldFnEnv_eq_of_not_mem (fun h' => dAcc _ h' (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ hm))))).mp h
    have h2 := (foldFnEnv_eq_of_not_mem (fun h' => dCb _ h'
      (List.mem_append_right _ (List.mem_append_right _ hm)))).mp h1
    have h3 := (foldFnEnv_eq_of_not_mem (fun h' => dSync _ h' (List.mem_append_right _ hm))).mp h2
    exact (foldFnEnv_eq_of_not_mem (fun h' => dNb _ h' hm)).mp h3
  have hLift := fun {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv} (hΓ : Env.le Γ₁ Γ₂)
      (hΨ : ∀ p a b x m Q X, Ψ₁ p a b x m Q X → Ψ₂ p a b x m Q X)
      {as rs : List Ty} {body : Func as rs} {xs : Tup Val as} {m : Mem 64} {P : Post rs} {E : XPost}
      (h : Func.wpRoInd ro Γ₁ Ψ₁ body xs m P (fun _ _ _ _ => False)) =>
    wpRoInd_conseq (X' := E) (RoState.CodeExtends.refl ro) hΓ hΨ (fun _ _ hq => hq)
      (fun _ _ _ _ hf => False.elim hf) (body Val Cont xs) m h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfRtLive_fns_wf f hf, fun xs m P E h => ?_⟩
    have h4' := hTo2 (List.mem_append_right _ (List.mem_append_right _ hfm)) h
    dsimp only [Γ2P, sfCanonΓ2Plain, extendSemEnv] at h4'
    rw [ite_eq_right (fun hm => d2 f.name hm (List.mem_append_right _ hfm))] at h4'
    exact hLift hle_1_fin (fun _ _ _ _ _ _ _ hf0 => False.elim hf0)
      (kdhx_sfCanonΓL1_wp ro f hf xs m P _
        ((foldFnEnv_eq_of_not_mem (fun hm => d1b f.name hm hfm)).mp h4'))
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfAccHook_fns_wf f hf, fun xs m P E h => ?_⟩
    have h4' := hTo2 (List.mem_append_right _ (List.mem_append_left _ hfm)) h
    dsimp only [Γ2P, sfCanonΓ2Plain, extendSemEnv] at h4'
    rw [ite_eq_right (fun hm => d2 f.name hm (List.mem_append_left _ hfm))] at h4'
    exact hLift hle_1b_fin (fun _ _ _ _ _ _ _ hf0 => False.elim hf0)
      (foldFnEnv_wp hx1 hdom1 h1b d1b f hf xs m P _ h4')
  · intro f hf xs m P E h; have hfmP := List.mem_map_of_mem (f := Fn.name) hf
    have h4' := hTo2 (List.mem_append_left _ (kdhx_tcPlainNames_eq ▸ hfmP)) h
    dsimp only [Γ2P, sfCanonΓ2Plain, extendSemEnv] at h4'; rw [ite_eq_left hfmP] at h4'
    have hxm : EnvXMono (lkSfV2X64CanonΓPlain ro) :=
      fun _ _ _ _ _ _ _ _ _ h' => kdhx_canonΓPlain_xFree ro _ _ _ _ _ _ _ _ h'
    exact linkedCertSccTables_sem_xMono lkSfV2TcX64PlainSccCert hxm _ _ _ _ _ _ _ E
      (fun _ _ _ _ hf0 => False.elim hf0)
      (linkedCertSccTables_sem_mono lkSfV2TcX64PlainSccCert hle_1b_fin _ _ _ _ _ _ _ h4')
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2NbHelper_fns_wf f hf, fun xs m P E h => ?_⟩
    dsimp only [lkSfV2X64CanonΓPlain] at h
    have hm : f.name ∈ lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
         (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
      List.mem_append_left _ hfm
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dAcc _ h'
      (List.mem_append_right _ (List.mem_append_right _ hm)))).mp h
    have h2' := (foldFnEnv_eq_of_not_mem (fun h' => dCb _ h' (List.mem_append_right _ hm))).mp h1'
    have h3' := (foldFnEnv_eq_of_not_mem (fun h' => dSync _ h' hm)).mp h2'
    exact hLift hle_nb_fin (fun _ _ _ _ _ _ _ h' => h')
      (foldFnEnv_wp hx2 hdom2 hnb dNb f hf xs m P _ h3')
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2Sync_fns_wf f hf, fun xs m P E h => ?_⟩
    dsimp only [lkSfV2X64CanonΓPlain] at h
    have hm : f.name ∈ lkSfV2SyncMod.fns.map Fn.name ++ (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) :=
      List.mem_append_left _ hfm
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dAcc _ h' (List.mem_append_right _ hm))).mp h
    have h2' := (foldFnEnv_eq_of_not_mem (fun h' => dCb _ h' hm)).mp h1'
    exact hLift hle_sync_fin (fun _ _ _ _ _ _ _ hf0 => False.elim hf0)
      (foldFnEnv_wp hxNb hdomNb hSyncNd dSync f hf xs m P _ h2')
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2CbCore_fns_wf f hf, fun xs m P E h => ?_⟩
    dsimp only [lkSfV2X64CanonΓPlain] at h
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dAcc _ h' (List.mem_append_left _ hfm))).mp h
    exact hLift hle_cb_acc
      (fun _ _ _ _ _ _ _ c => c.elim Or.inl fun ⟨ha, h1, h2, hcv⟩ =>
        Or.inr ⟨ha, h1, h2, hle_1_fin _ _ _ _ _ _ _ hcv⟩)
      (foldFnEnv_wp hxSync hdomSync hCbNd dCb f hf xs m P _ h1')
  · intro f hf; exact ⟨lkSfV2AccelCb_fns_wf f hf, foldFnEnv_wp hxCb hdomCb hAccNd dAcc f hf⟩

private theorem kdhx_adCodeSpec_mono_env {Γplain Γ₁ Γ₂ : RoState → Env}
    {Ψjit : RoState → CodeSpecEnv} {ro : RoState} (hΓ : Env.le (Γ₁ ro) (Γ₂ ro)) :
    ∀ p as bs xs0 m0 Q0 X0,
      lkSfV2AdCodeSpec Γplain Γ₁ Ψjit ro p as bs xs0 m0 Q0 X0 →
      lkSfV2AdCodeSpec Γplain Γ₂ Ψjit ro p as bs xs0 m0 Q0 X0 := by
  intro p as bs xs0 m0 Q0 X0 c
  rcases c with ⟨g, hg, ha, has, hbs, hg0⟩ | ⟨ha, has, hbs, hind⟩ | hacc |
    ⟨ha, has, hbs, hcv⟩ | hcb
  · exact Or.inl ⟨g, hg, ha, has, hbs, hΓ g.name g.as g.rs (has ▸ xs0) m0 (hbs ▸ Q0) X0 hg0⟩
  · exact Or.inr (Or.inl ⟨ha, has, hbs, hΓ _ _ _ (has ▸ xs0) m0 (hbs ▸ Q0) X0 hind⟩)
  · exact Or.inr (Or.inr (Or.inl hacc))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨ha, has, hbs, hΓ _ _ _ (has ▸ xs0) m0 (hbs ▸ Q0) X0 hcv⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hcb)))

private theorem kdhx_pass2_stage_ok (ro : RoState) :
    (∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧ ∀ xs m P E, lkSfV2X64CanonΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓ ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧ ∀ xs m P E, lkSfV2X64CanonΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓ ro)
        (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) f.body xs m P E) ∧
    (∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns, ∀ xs m P E,
      lkSfV2X64CanonΓ ro f.name f.as f.rs xs m P E →
      lkSfV2TcX64SccCert.sem (lkSfV2X64CanonΓ ro) f.name f.as f.rs xs m P E) ∧
    (∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓ ro)
        (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) f.body xs m P E) ∧
    (∀ f ∈ lkSfV2AdPre_fns, f.Wf ∧ ∀ xs m P E, lkSfV2X64CanonΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓ ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfV2AdPost_fns, f.Wf ∧ ∀ xs m P E, lkSfV2X64CanonΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓ ro)
        (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓ
          (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) f.body xs m P E) := by
  obtain ⟨h1b, hnb, hpre, hpost, d1b, d2, dNb, dPre', dPost'⟩ := kdhx_full6_disj
  let Γ1b := foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ2 := extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) Γ1b
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2 lkSfV2NbHelperMod.fns
  have hdom1 := kdhx_sfCanonΓL1_dom ro
  have hdom1b := envDomSub_foldFn (ro := ro) (Ψ := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 := envDomSub_extendSem (names := lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (sem := fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) hdom1b
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have hdomPre := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec) (fns := lkSfV2AdPre_fns) hdomNb
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hx1b : EnvXFree Γ1b := foldFnEnv_xFree _ _ _ _
  have hx2 : EnvXFree Γ2 := extendSemEnv_xFree _ _ _
  have hxNb : EnvXFree Γnb := foldFnEnv_xFree _ _ _ _
  have hxPre : EnvXFree (lkSfV2X64CanonΓPre ro) := foldFnEnv_xFree _ _ _ _
  have hle_pre_fin : Env.le (lkSfV2X64CanonΓPre ro) (lkSfV2X64CanonΓ ro) := foldFnEnv_le (ro := ro)
    (Ψ := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) hxPre hdomPre hpost dPost'
  have hle_nb_fin : Env.le Γnb (lkSfV2X64CanonΓ ro) := fun g a b x m P E h =>
    hle_pre_fin g a b x m P E (foldFnEnv_le hxNb hdomNb hpre dPre' g a b x m P E h)
  have hle_2_fin : Env.le Γ2 (lkSfV2X64CanonΓ ro) := fun g a b x m P E h =>
    hle_nb_fin g a b x m P E (foldFnEnv_le hx2 hdom2 hnb dNb g a b x m P E h)
  have hle_1b_fin : Env.le Γ1b (lkSfV2X64CanonΓ ro) := fun g a b x m P E h =>
    hle_2_fin g a b x m P E (extendSemEnv_le hx1b hdom1b d2 g a b x m P E h)
  have hle_1_fin : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓ ro) :=
    fun g a b x m P E h => hle_1b_fin g a b x m P E (foldFnEnv_le hx1 hdom1 h1b d1b g a b x m P E h)
  have hTo2 : ∀ {s}, s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) →
      ∀ {a b x m P E}, lkSfV2X64CanonΓ ro s a b x m P E →
        Γ2 s a b x m P (fun _ _ _ _ => False) := by
    intro s hm a b x m P E h; dsimp only [lkSfV2X64CanonΓ, lkSfV2X64CanonΓPre] at h
    have h1 := (foldFnEnv_eq_of_not_mem (fun h' => dPost' _ h'
      (List.mem_append_right _ (List.mem_append_right _ hm)))).mp h
    have h2 := (foldFnEnv_eq_of_not_mem (fun h' => dPre' _ h' (List.mem_append_right _ hm))).mp h1
    exact (foldFnEnv_eq_of_not_mem (fun h' => dNb _ h' hm)).mp h2
  have hSplit3b : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  have hLift := fun {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv} (hΓ : Env.le Γ₁ Γ₂)
      (hΨ : ∀ p a b x m Q X, Ψ₁ p a b x m Q X → Ψ₂ p a b x m Q X)
      {as rs : List Ty} {body : Func as rs} {xs : Tup Val as} {m : Mem 64} {P : Post rs} {E : XPost}
      (h : Func.wpRoInd ro Γ₁ Ψ₁ body xs m P (fun _ _ _ _ => False)) =>
    wpRoInd_conseq (X' := E) (RoState.CodeExtends.refl ro) hΓ hΨ (fun _ _ hq => hq)
      (fun _ _ _ _ hf => False.elim hf) (body Val Cont xs) m h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfRtLive_fns_wf f hf, fun xs m P E h => ?_⟩
    have h3' := hTo2 (List.mem_append_right _ (List.mem_append_right _ hfm)) h
    dsimp only [Γ2, extendSemEnv] at h3'
    rw [ite_eq_right (fun hm => d2 f.name hm (List.mem_append_right _ hfm))] at h3'
    exact hLift hle_1_fin (fun _ _ _ _ _ _ _ hf0 => False.elim hf0)
      (kdhx_sfCanonΓL1_wp ro f hf xs m P _
        ((foldFnEnv_eq_of_not_mem (fun hm => d1b f.name hm hfm)).mp h3'))
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfAccHook_fns_wf f hf, fun xs m P E h => ?_⟩
    have h3' := hTo2 (List.mem_append_right _ (List.mem_append_left _ hfm)) h
    dsimp only [Γ2, extendSemEnv] at h3'
    rw [ite_eq_right (fun hm => d2 f.name hm (List.mem_append_left _ hfm))] at h3'
    exact hLift hle_1b_fin (fun _ _ _ _ _ _ _ h' => h')
      (foldFnEnv_wp hx1 hdom1 h1b d1b f hf xs m P _ h3')
  · intro f hf xs m P E h; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    have h3' := hTo2 (List.mem_append_left _ hfm) h
    dsimp only [Γ2, extendSemEnv] at h3'; rw [ite_eq_left hfm] at h3'
    have hxm : EnvXMono (lkSfV2X64CanonΓ ro) :=
      fun _ _ _ _ _ _ _ _ _ h' => kdhx_canonΓ_xFree ro _ _ _ _ _ _ _ _ h'
    exact linkedCertSccTables_sem_xMono lkSfV2TcX64SccCert hxm _ _ _ _ _ _ _ E
      (fun _ _ _ _ hf0 => False.elim hf0)
      (linkedCertSccTables_sem_mono lkSfV2TcX64SccCert hle_1b_fin _ _ _ _ _ _ _ h3')
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2NbHelper_fns_wf f hf, fun xs m P E h => ?_⟩
    dsimp only [lkSfV2X64CanonΓ, lkSfV2X64CanonΓPre] at h
    have hm : f.name ∈ lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
         (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
      List.mem_append_left _ hfm
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dPost' _ h' (List.mem_append_right _ hm))).mp h
    have h2' := (foldFnEnv_eq_of_not_mem (fun h' => dPre' _ h' hm)).mp h1'
    exact hLift hle_nb_fin (fun _ _ _ _ _ _ _ h' => h')
      (foldFnEnv_wp hx2 hdom2 hnb dNb f hf xs m P _ h2')
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2AdLayer_fns_wf f (hSplit3b ▸ List.mem_append_left _ hf), fun xs m P E h => ?_⟩
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dPost' _ h' (List.mem_append_left _ hfm))).mp h
    exact hLift hle_pre_fin (fun _ _ _ _ _ _ _ hf0 => False.elim hf0)
      (foldFnEnv_wp hxNb hdomNb hpre dPre' f hf xs m P _ h1')
  · intro f hf
    refine ⟨lkSfV2AdLayer_fns_wf f (hSplit3b ▸ List.mem_append_right _ hf), fun xs m P E h => ?_⟩
    have hwp := foldFnEnv_wp hxPre hdomPre hpost dPost' f hf xs m P E h
    exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h' => h')
      (kdhx_adCodeSpec_mono_env hle_pre_fin) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx)
      (f.body Val Cont xs) m hwp

attribute [local irreducible] lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ

theorem lkSfV2ArbCircuitDeclHooksX64_checkDeclHooks_fnSpecGen_8M
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
      lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
    let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
    x64Target.FnSpecGen h (some ro)
      (x64Target.mach.labelAddr h "lk_sf_v2_check_decl_hooks")
      (lkSfV2X64CanonΓ ro "lk_sf_v2_check_decl_hooks"
        [i64, i64, i64, i64, i32, i64] [i32])
      (lkSfV2AdX64Cert.bound "lk_sf_v2_check_decl_hooks") 0 ∧
    x64Target.FnSpecGen h (some ro)
      (x64Target.mach.labelAddr h "lk_sf_v2_check_file_mode_v_with_jit")
      (lkSfV2X64CanonΓ ro "lk_sf_v2_check_file_mode_v_with_jit"
        [i64, i64, i64, i64, i64, i64] [i32])
      (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0 := by
  let hP := kdhx_plain_stage_ok; let h2 := kdhx_pass2_stage_ok
  exact ⟨lkSfV2KissatX64_fnSpecGen_8M lkSfV2KissatX64Img lkSfV2KissatX64Img_built
      lkSfV2X64CanonΓPlain lkSfV2X64CanonΓ (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain)
      (fun r g a b x m P X h => kdhx_canonΓPlain_xFree r g a b x m P X _ h)
      (fun r g a b x m P X h => kdhx_canonΓ_xFree r g a b x m P X _ h)
      (fun r _ _ => (hP r).1) (fun r _ _ => (hP r).2.1) (fun r _ _ => (hP r).2.2.1)
      (fun r _ _ => (hP r).2.2.2.1) (fun r _ _ => (hP r).2.2.2.2.1)
      (fun r _ _ => (hP r).2.2.2.2.2.1) (fun r _ _ => (hP r).2.2.2.2.2.2)
      (fun r _ _ => (h2 r).1) (fun r _ _ => (h2 r).2.1) (fun r _ _ => (h2 r).2.2.1)
      (fun r _ _ => (h2 r).2.2.2.1) (fun r _ _ => (h2 r).2.2.2.2.1)
      (fun r _ _ => (h2 r).2.2.2.2.2)
      lkSfV2X64_bvSolve_alignedSlabIndep
      (fun _ _ _ hca hcv => lkSf_csMv_of_singleton hca
        (hcv.mono_bound (by omega : 1024 ≤ 4096) (by change 4096 + 8 ≤ 2 ^ 64; omega)))
      (f := lk_sf_v2_check_decl_hooks) kdhx_checkDeclHooks_mem_adLayer
      baseAddr halign hfit,
    lkSfV2KissatX64_modeVWithJit_fnSpecGen_8M baseAddr halign hfit⟩

/-! ## 3. Universal Arbitrary-Circuit Real Compiled `8 MiB` x86-64 `lk_sf_v2_check_decl_hooks`
  Capstone & SAT Non-Forgeability -/

/-- **Universal Arbitrary-Circuit ZERO-`hStore`, ZERO-`hToCic`, ZERO-`hHook`, ZERO-`hCb`,
ZERO-`hTc4` Real Compiled `8 MiB` x86-64 `lkSfV2KissatX64Img` Capstone for
`lk_sf_v2_check_decl_hooks` on `akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
pinWorkCap thmNm claimRet`:**
1. Direct `8 MiB` `x64Target.FnSpecGen` for BOTH `"lk_sf_v2_check_decl_hooks"` AND
   `"lk_sf_v2_check_file_mode_v_with_jit"` on real compiled `1,345`-fn `lkSfV2KissatX64Img`,
2. Real compiled **`lkSfV2X64CanonΓ ro "lk_sf_v2_check_decl_hooks"`** for ANY `(progBytes
   fuelBytes : List UInt8) (pinWorkCap stubRet : Nat)` fitting within `qbe3MaxBytes` with faithful
   `hStub`, arbitrary `thmNm : LkName`, and arbitrary `claimRet : Nat` under REAL LIVE Kissat
   Mode-V hooks (`hooks = blk + 400#64 ≠ 0#64`):
   - `rc = 0#32 → claimRet = stubRet`,
   - `rc = 0#32 → claimRet = 20 → ∀ e, BVProg.parse progBytes = some e → e.Unsat`,
   - `rc = 0#32 → (∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → claimRet = 20 → False`,
   - Full-CIC `WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE env' ∧ LkEnvContainsDecl ∧
     VEnvContainsDecl ∧ (SfEnvLiveCore rt H_j envRaw lkenv' ⋆ F_j) m_j`! -/
theorem lkSfV2ArbCircuitDeclHooksX64_checkDeclHooks_thm_canonΓ_sound
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
      lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
    let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
    x64Target.FnSpecGen h (some ro)
      (x64Target.mach.labelAddr h "lk_sf_v2_check_decl_hooks")
      (lkSfV2X64CanonΓ ro "lk_sf_v2_check_decl_hooks"
        [i64, i64, i64, i64, i32, i64] [i32])
      (lkSfV2AdX64Cert.bound "lk_sf_v2_check_decl_hooks") 0 ∧
    x64Target.FnSpecGen h (some ro)
      (x64Target.mach.labelAddr h "lk_sf_v2_check_file_mode_v_with_jit")
      (lkSfV2X64CanonΓ ro "lk_sf_v2_check_file_mode_v_with_jit"
        [i64, i64, i64, i64, i64, i64] [i32])
      (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0 ∧
    ∀ {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
      {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {lkenv : LkEnv} {env : Spec.VEnv}
      {rt blk envRaw stRaw dP pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
      {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
      {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
      {H_i H_s : LkHeapMap} {ext_i : AllocMap} {ex_i hBag_i rest_i : Bag}
      {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
      {thmNm : LkName} {claimRet : Nat} {F_s : Mem 64 → Prop} {mH_i m_i : Mem 64},
      progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes →
      (∀ rc : UInt64,
        NativeBinAlignedSlabIndep bvSolveVerifiedBin
          (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
        rc.toNat = stubRet) →
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb →
      TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
      EnvFreshAligned lkenv env →
      mvM.pins = ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap stubRet).map fun p => ⟨p.name, p.expected, p.pinKind⟩) →
      mvM.evalWpName = some (lkStrName1 "evalNativeBinRc") →
      lkSfEnvPassesPins lkenv
        (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) →
      ((ed_i.qi &&& 0x100#32) = 0#32 ∨ LkEnvPinsMatch lkenv mvM.pins) →
      V2ArbKissatPinnedEnvRecsOk
        (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet bud env →
      KfEqEnvOk bud lkenv →
      rt ≠ 0#64 → dP ≠ 0#64 →
      LiveDeclIn H_i dP
        (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap thmNm claimRet) →
      0 < rest_i dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i →
      v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) →
      LkMpzAllocClosedOn H_i (rcSupp (bagAdd ed_i.bag rest_i)) →
      kfMvBlkMem ro rt blk pCb pExec nbTbl pins np rsl ev csH pes mvM rawOuter F_outer
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      (∀ q, 0 < ed_i.bag q → 0 < ex_i q) →
      td_i.envVer = lkTcEnvVerTag envRaw ed_i.ver →
      AkfCacheInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
        bud env oc lkenv H_i (lkDecodeTcToSfCaches td_i) →
      (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      lkSfV2X64CanonΓ ro "lk_sf_v2_check_decl_hooks"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) m_j => rc = 0#32 →
          claimRet = stubRet ∧
          (claimRet = 20 → ∀ e, BVProg.parse progBytes = some e → e.Unsat) ∧
          ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → claimRet = 20 → False) ∧
          ∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv)
            (H_j : LkHeapMap) (F_j : Mem 64 → Prop),
            lkenv.addConst (.thmInfo (akfThm (encodeBytes progBytes) (encodeBytes fuelBytes)
              pinWorkCap thmNm claimRet)) = some lkenv' ∧
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
              pinWorkCap thmNm claimRet) ∧
            VEnvContainsDecl env' (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
              pinWorkCap thmNm claimRet) ∧
            (SfEnvLiveCore rt H_j envRaw lkenv' ⋆ F_j) m_j)
        (fun _ _ _ _ => False) := by
  intro h ro
  have ⟨hFnDH, hFnJit⟩ := lkSfV2ArbCircuitDeclHooksX64_checkDeclHooks_fnSpecGen_8M
    baseAddr halign hfit
  refine ⟨hFnDH, hFnJit, ?_⟩
  intro progBytes fuelBytes pinWorkCap stubRet budSub bud oc lkenv env rt blk envRaw stRaw dP
    pCb pExec nbTbl pins np rsl ev csH pes mvM rawOuter F_outer H_i H_s ext_i ex_i hBag_i rest_i
    ed_i td_i thmNm claimRet F_s mH_i m_i hFit hStub hCbAddr hTr hFresh hPinsEq hEvEq hPins
    hPinCache hRecs hEqEnv hrt hne hld hrtD hE hT hI hCl hBlk hSp hExEd hTdVer hCache hCore hm
  have ⟨hAddrs, _, hRoExt⟩ := ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built
    baseAddr halign hfit
  obtain ⟨pCb0, hCbA0, hCb0Ne⟩ := hAddrs.1 "lk_sf_v2_accel_cb" (by decide)
  have hCb0 : pCb ≠ 0#64 := by rw [hCbAddr] at hCbA0; cases hCbA0; exact hCb0Ne
  obtain ⟨pChk, hChkA, _⟩ := hAddrs.1 "lk_sf_v2_ad_check" (by decide)
  obtain ⟨pES, hESA, _⟩ := hAddrs.1 "lk_sf_v2_ad_ensure_sort" (by decide)
  obtain ⟨pIP, hIPA, _⟩ := hAddrs.1 "lk_sf_v2_ad_is_prop" (by decide)
  obtain ⟨pDE, hDEA, _⟩ := hAddrs.1 "lk_sf_v2_ad_is_def_eq" (by decide)
  obtain ⟨pAI, hAIA, _⟩ := hAddrs.1 "lk_sf_v2_ad_add_inductive" (by decide)
  have hInj := kdhx_img_codeAddrs_inj baseAddr
  have hDisjCb : ro.codeAddr "bv_solve_bytes_buf" ≠ ro.codeAddr "lk_sf_corevm_exec_cb" := by
    obtain ⟨_, _, pBv, _, _, _, _, _, hBv, _⟩ := hRoExt
    intro heq
    have := hInj "bv_solve_bytes_buf" (by decide) "lk_sf_corevm_exec_cb" (by decide) pBv hBv
      (heq ▸ hBv)
    cases this
  have ⟨hM0, hA0⟩ := kdhx_canonPre_all ro hDisjCb
  have ⟨hΨAdM, hΨAdA⟩ := kdhx_Ψad_all ro hDisjCb hInj
  have ⟨h1E, h1Ro, hShort, hGd⟩ := kdhx_pre_l1_short_guard ro
  have h1bM : EnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
    foldFnEnv_postMono ro sfBotCodeSpec lkSfAccHookMod.fns
      (fun g a b x m P Q E hi h0 => (kdhx_sfCanonΓL1_all ro).1 g a b x m P Q E hi h0)
  have hPlainSemM := linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1bM
  have hAdLift := lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode ro
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
  have hAdTcNd : (SingleFile.UnivV2AccelTcSafeTop.lkSfV2AdTc_fns.map Fn.name).Nodup := by decide
  let Ψ_ad := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
    (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
  have hPreXf : EnvXFree (lkSfV2X64CanonΓPre ro) := by
    unfold lkSfV2X64CanonΓPre; exact foldFnEnv_xFree _ _ _ _
  have hStep := akf_checkDeclHooks_thm_liveKissat_sound
    lkSfV2TcX64BudgetApi lkSfV2TcX64PlainBudgetApi ro
    (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    Ψ_ad (Γ0 := lkSfV2X64CanonΓPre ro)
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup hPreXf h1E h1Ro hShort hGd
    hΨAdM hΨAdA hM0 hA0
    (fun p a b x m0 Q1 Q2 _ _ h0 hi => by
      dsimp only [lkSfNativeBinsCodeSpec] at h0 ⊢
      rcases h0 with ⟨bin, hbin, rfl, rfl, hca, b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8,
        h9, h10, hm, hcont⟩
      exact ⟨bin, hbin, rfl, rfl, hca, b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        hm, fun m' hm' => hi _ _ (hcont m' hm')⟩)
    (fun p a b x m0 Q1 Q2 X1 X2 ⟨hca, ha, hb, hpl⟩ hi => by
      subst ha; subst hb
      exact ⟨hca, rfl, rfl,
        kdhx_canonΓPlain_xFree ro _ _ _ x m0 Q2 X1 X2
          ((kdhx_canonPlain_all ro hDisjCb).1 _ _ _ x m0 Q1 Q2 X1 hi hpl)⟩)
    (fun _ _ _ _ _ _ _ h0 => h0) (fun _ _ _ _ _ _ _ h0 => h0)
    (fun xs m0 Q1 Q2 _ _ h0 hi => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hi h0)
    (fun xs m0 Q1 Q2 _ _ h0 hi => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hi h0)
    (lkSfV2TcX64_budget_fl128_ok (Nat.le_refl 128))
    (lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128))
    hCb0
    (fun xs m0 Q0 _ hcb =>
      ⟨hCbAddr, rfl, rfl, kdhx_accelCbEnv_le_canonPlain ro _ _ _ xs m0 Q0 _ hcb⟩)
    (fun {p1 p2 p3 p4 p5} hmO {g as bs p xs m0 Q0 X0} hgp hcall => by
      have hG1b : foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
          (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns = lkSfV2X64CanonΓ1b ro := rfl
      rw [hG1b] at hcall
      have hMemCb : ∀ {f : Fn}, f ∈ lkSfV2AdCbSrc_fns →
          f ∈ SingleFile.UnivV2AccelTcSafeTop.lkSfV2AdTc_fns :=
        fun hf => List.mem_append_right _ hf
      rcases hgp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hm0 : lk_sf_v2_ad_check ∈ lkSfV2AdCbSrc_fns := by
          unfold lkSfV2AdCbSrc_fns
          repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
        obtain ⟨rfl, rfl⟩ := kdhx_foldFnEnv_sig_eq (hMemCb hm0) hAdTcNd hcall
        exact hAdLift.2.2 lk_sf_v2_ad_check hm0 hmO.1 xs m0 Q0 X0 hcall
      · have hm0 : lk_sf_v2_ad_ensure_sort ∈ lkSfV2AdCbSrc_fns := by
          unfold lkSfV2AdCbSrc_fns
          repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
        obtain ⟨rfl, rfl⟩ := kdhx_foldFnEnv_sig_eq (hMemCb hm0) hAdTcNd hcall
        exact hAdLift.2.2 lk_sf_v2_ad_ensure_sort hm0 hmO.2.1 xs m0 Q0 X0 hcall
      · have hm0 : lk_sf_v2_ad_is_prop ∈ lkSfV2AdCbSrc_fns := by
          unfold lkSfV2AdCbSrc_fns
          repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
        obtain ⟨rfl, rfl⟩ := kdhx_foldFnEnv_sig_eq (hMemCb hm0) hAdTcNd hcall
        exact hAdLift.2.2 lk_sf_v2_ad_is_prop hm0 hmO.2.2.1 xs m0 Q0 X0 hcall
      · have hm0 : lk_sf_v2_ad_is_def_eq ∈ lkSfV2AdCbSrc_fns := by
          unfold lkSfV2AdCbSrc_fns
          repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
        obtain ⟨rfl, rfl⟩ := kdhx_foldFnEnv_sig_eq (hMemCb hm0) hAdTcNd hcall
        exact hAdLift.2.2 lk_sf_v2_ad_is_def_eq hm0 hmO.2.2.2.1 xs m0 Q0 X0 hcall)
    ⟨pChk, pES, pIP, pDE, pAI, hChkA, hESA, hIPA, hDEA, hAIA⟩
    hFit hStub hTr hFresh hPinsEq hEvEq hPins hPinCache hRecs hEqEnv hrt hne hld hrtD hE hT hI
    hCl hBlk hSp hExEd hTdVer hCache hCore hm
  unfold lkSfV2X64CanonΓ
  have hPostSp : lkSfV2AdPost_fns =
      SingleFile.UnivV2DriverBodyCloseChain.lkSfV2AdPostPreDeclsHooks ++
        lkSfV2EntrySrc_fns.drop 3 := by
    dsimp only [lkSfV2AdPost_fns, SingleFile.UnivV2DriverBodyCloseChain.lkSfV2AdPostPreDeclsHooks,
      lkSfV2EntrySrc_fns, List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hPostSp, foldFnEnv_append ro Ψ_ad hPreXf,
    foldFnEnv_eq_of_not_mem (by decide :
      "lk_sf_v2_check_decl_hooks" ∉ (lkSfV2EntrySrc_fns.drop 3).map Fn.name)]
  exact hStep

/-- **Arbitrary-Circuit SAT Rejection (`lkSfV2ArbCircuitDeclHooksX64_sat_reject_canonΓ_sound`):**
for ANY satisfiable `BVP1` circuit (`∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat`) fitting
within `qbe3MaxBytes`, real compiled `lkSfV2X64CanonΓ ro "lk_sf_v2_check_decl_hooks"` on
`lkSfV2KissatX64Img` **PROVABLY REJECTS (`rc ≠ 0#32`)** `akfThmDecl ... thmNm 20`! -/
theorem lkSfV2ArbCircuitDeclHooksX64_sat_reject_canonΓ_sound
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64) :
    let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
    ∀ {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
      {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {lkenv : LkEnv} {env : Spec.VEnv}
      {rt blk envRaw stRaw dP pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
      {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
      {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
      {H_i H_s : LkHeapMap} {ext_i : AllocMap} {ex_i hBag_i rest_i : Bag}
      {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
      {thmNm : LkName} {F_s : Mem 64 → Prop} {mH_i m_i : Mem 64},
      progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes →
      (∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) →
      (∀ rc : UInt64,
        NativeBinAlignedSlabIndep bvSolveVerifiedBin
          (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
        rc.toNat = stubRet) →
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb →
      TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
      EnvFreshAligned lkenv env →
      mvM.pins = ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap stubRet).map fun p => ⟨p.name, p.expected, p.pinKind⟩) →
      mvM.evalWpName = some (lkStrName1 "evalNativeBinRc") →
      lkSfEnvPassesPins lkenv
        (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) →
      ((ed_i.qi &&& 0x100#32) = 0#32 ∨ LkEnvPinsMatch lkenv mvM.pins) →
      V2ArbKissatPinnedEnvRecsOk
        (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet bud env →
      KfEqEnvOk bud lkenv →
      rt ≠ 0#64 → dP ≠ 0#64 →
      LiveDeclIn H_i dP
        (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap thmNm 20) →
      0 < rest_i dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i →
      v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) →
      LkMpzAllocClosedOn H_i (rcSupp (bagAdd ed_i.bag rest_i)) →
      kfMvBlkMem ro rt blk pCb pExec nbTbl pins np rsl ev csH pes mvM rawOuter F_outer
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      (∀ q, 0 < ed_i.bag q → 0 < ex_i q) →
      td_i.envVer = lkTcEnvVerTag envRaw ed_i.ver →
      AkfCacheInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
        bud env oc lkenv H_i (lkDecodeTcToSfCaches td_i) →
      (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      lkSfV2X64CanonΓ ro "lk_sf_v2_check_decl_hooks"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) _ => rc ≠ 0#32)
        (fun _ _ _ _ => False) := by
  intro ro progBytes fuelBytes pinWorkCap stubRet budSub bud oc lkenv env rt blk envRaw stRaw dP
    pCb pExec nbTbl pins np rsl ev csH pes mvM rawOuter F_outer H_i H_s ext_i ex_i hBag_i rest_i
    ed_i td_i thmNm F_s mH_i m_i hFit hSat hStub hCbAddr hTr hFresh hPinsEq hEvEq hPins
    hPinCache hRecs hEqEnv hrt hne hld hrtD hE hT hI hCl hBlk hSp hExEd hTdVer hCache hCore hm
  have hMain := (lkSfV2ArbCircuitDeclHooksX64_checkDeclHooks_thm_canonΓ_sound baseAddr halign
    hfit).2.2 hFit hStub hCbAddr hTr hFresh hPinsEq hEvEq hPins hPinCache hRecs hEqEnv hrt hne hld
    hrtD hE hT hI hCl hBlk hSp hExEd hTdVer hCache hCore hm
  have ⟨_, _, hRoExt⟩ := ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built
    baseAddr halign hfit
  have hInj := kdhx_img_codeAddrs_inj baseAddr
  have hDisjCb : ro.codeAddr "bv_solve_bytes_buf" ≠ ro.codeAddr "lk_sf_corevm_exec_cb" := by
    obtain ⟨_, _, pBv, _, _, _, _, _, hBv, _⟩ := hRoExt
    intro heq
    have := hInj "bv_solve_bytes_buf" (by decide) "lk_sf_corevm_exec_cb" (by decide) pBv hBv
      (heq ▸ hBv)
    cases this
  have hM0 := (kdhx_canonPre_all ro hDisjCb).1
  have hΓM : EnvPostMono (lkSfV2X64CanonΓ ro) := by
    unfold lkSfV2X64CanonΓ
    exact foldFnEnv_postMono ro _ _ (fun g a b x m P Q E hi h0 => hM0 g a b x m P Q E hi h0)
  exact hΓM _ _ _ _ _ _ _ _ (fun ⟨rc, ⟨⟩⟩ _ h h0 => (h h0).2.2.1 hSat rfl) hMain

/-- **Concrete SAT Negative Control on `kissatSatProgBytes` (`104` B, `(x : BitVec 8) = 0#8`):**
real compiled `lkSfV2X64CanonΓ ro "lk_sf_v2_check_decl_hooks"` on `lkSfV2KissatX64Img`
**PROVABLY REJECTS (`rc ≠ 0#32`)** `akfThmDecl kissatSatProgNat kissatFuelNat 8192 thmNm 20`! -/
theorem lkSfV2ArbCircuitDeclHooksX64_satConcrete_reject_canonΓ_sound
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64) :
    let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
    ∀ {stubRet : Nat}
      {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {lkenv : LkEnv} {env : Spec.VEnv}
      {rt blk envRaw stRaw dP pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
      {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
      {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
      {H_i H_s : LkHeapMap} {ext_i : AllocMap} {ex_i hBag_i rest_i : Bag}
      {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
      {thmNm : LkName} {F_s : Mem 64 → Prop} {mH_i m_i : Mem 64},
      (∀ rc : UInt64,
        NativeBinAlignedSlabIndep bvSolveVerifiedBin
          (ByteArray.mk kissatSatProgBytes.toArray) kissatFuelBA kissatWorkCap8K rc →
        rc.toNat = stubRet) →
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb →
      TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
      EnvFreshAligned lkenv env →
      mvM.pins = ((kwPinSpecsArb kissatSatProgNat kissatFuelNat kissatWorkCap8K stubRet).map
        fun p => ⟨p.name, p.expected, p.pinKind⟩) →
      mvM.evalWpName = some (lkStrName1 "evalNativeBinRc") →
      lkSfEnvPassesPins lkenv
        (kwPinSpecsArb kissatSatProgNat kissatFuelNat kissatWorkCap8K stubRet) →
      ((ed_i.qi &&& 0x100#32) = 0#32 ∨ LkEnvPinsMatch lkenv mvM.pins) →
      V2ArbKissatPinnedEnvRecsOk kissatSatProgNat kissatFuelNat kissatWorkCap8K stubRet bud env →
      KfEqEnvOk bud lkenv →
      rt ≠ 0#64 → dP ≠ 0#64 →
      LiveDeclIn H_i dP (akfThmDecl kissatSatProgNat kissatFuelNat kissatWorkCap8K thmNm 20) →
      0 < rest_i dP →
      v2AlignEnvInv (H_i, ext_i) envRaw ed_i →
      v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i →
      v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) →
      LkMpzAllocClosedOn H_i (rcSupp (bagAdd ed_i.bag rest_i)) →
      kfMvBlkMem ro rt blk pCb pExec nbTbl pins np rsl ev csH pes mvM rawOuter F_outer
        (H_i, ext_i) hBag_i mH_i →
      v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i) →
      (∀ q, 0 < ed_i.bag q → 0 < ex_i q) →
      td_i.envVer = lkTcEnvVerTag envRaw ed_i.ver →
      AkfCacheInv kissatSatProgNat kissatFuelNat kissatWorkCap8K
        bud env oc lkenv H_i (lkDecodeTcToSfCaches td_i) →
      (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i →
      (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
        ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i →
      lkSfV2X64CanonΓ ro "lk_sf_v2_check_decl_hooks"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
        (fun (rc, ()) _ => rc ≠ 0#32)
        (fun _ _ _ _ => False) := by
  intro ro stubRet budSub bud oc lkenv env rt blk envRaw stRaw dP pCb pExec nbTbl pins np rsl ev
    csH pes mvM rawOuter F_outer H_i H_s ext_i ex_i hBag_i rest_i ed_i td_i thmNm F_s mH_i m_i
    hStub hCbAddr hTr hFresh hPinsEq hEvEq hPins hPinCache hRecs hEqEnv hrt hne hld hrtD hE hT hI
    hCl hBlk hSp hExEd hTdVer hCache hCore hm
  have hFitSat : kissatSatProgBytes.length + kissatFuelBytes.length + kissatWorkCap8K ≤
      qbe3MaxBytes := by
    rw [kissatSatProgBytes_length, kissatFuelBytes_length]
    unfold kissatWorkCap8K qbe3MaxBytes; decide
  exact lkSfV2ArbCircuitDeclHooksX64_sat_reject_canonΓ_sound baseAddr halign hfit hFitSat
    ⟨kissatSatExpr, kissatSatProgBytes_parse, kissatSatExpr_not_unsat⟩ hStub hCbAddr hTr hFresh
    hPinsEq hEvEq hPins hPinCache hRecs hEqEnv hrt hne hld hrtD hE hT hI hCl hBlk hSp hExEd hTdVer
    hCache hCore hm

/-! ## 4. Compile-Time `MetaM`-Verified `0`-Hyp Constructive 3-Circuit X64 Master Witness -/

/-- **Compile-Time `MetaM`-Verified ZERO-Hypothesis (`raw & whnf isForall = false`) Constructive
3-Circuit X64 Master Witness (`lkSfV2ArbCircuitDeclHooksX64_zero_hyp_witness`):**
unconditionally certifies (ZERO binders!) on real compiled `1,345`-fn `lkSfV2KissatX64Img`:
1. Direct `Amd64.Native.byteSemRoRel8M` on `"bv_solve_bytes_buf"` (`2048 B` stack),
2. Concrete `baseAddr = 2^63` `x64Target.FnSpecGen ≤ 8 MiB` for BOTH `"lk_sf_v2_check_decl_hooks"`
   AND `"lk_sf_v2_check_file_mode_v_with_jit"` on `lkSfV2KissatX64Img`,
3. `≤ 8 MiB` stack bounds AND `bvSolveBufDom 8192 = true` on ALL THREE real circuits
   (`kissatXorSelfProgBytes` [`144` B], `kissatUnsatProgBytes` [`168` B], `kissatSatProgBytes`
   [`104` B]),
4. Full `akf_arbCircuitDeclHooks_archFree_zero_hyp_witness` (concrete 3-circuit Full-CIC
   `.thmDecl` additions + SAT non-forgeability + constructive anti-vacuity inhabitation of all
   runtime preconditions on ALL THREE concrete `lkenvArbKissat` environments)! -/
theorem lkSfV2ArbCircuitDeclHooksX64_zero_hyp_witness :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M (bvSolveBufDom 8192)
      "bv_solve_bytes_buf" (bvSolveBufAbi 8192) bvSolveBufPost ∧
    (let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
     let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
       lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
     let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
     x64Target.FnSpecGen h (some ro)
       (x64Target.mach.labelAddr h "lk_sf_v2_check_decl_hooks")
       (lkSfV2X64CanonΓ ro "lk_sf_v2_check_decl_hooks"
         [i64, i64, i64, i64, i32, i64] [i32])
       (lkSfV2AdX64Cert.bound "lk_sf_v2_check_decl_hooks") 0 ∧
     x64Target.FnSpecGen h (some ro)
       (x64Target.mach.labelAddr h "lk_sf_v2_check_file_mode_v_with_jit")
       (lkSfV2X64CanonΓ ro "lk_sf_v2_check_file_mode_v_with_jit"
         [i64, i64, i64, i64, i64, i64] [i32])
       (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0) ∧
    lkSfV2AdX64Cert.bound "lk_sf_v2_check_decl_hooks" ≤ maxNativeStack8M ∧
    lkSfV2AdX64Cert.bound "lk_env_add_decl" ≤ maxNativeStack8M ∧
    lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit" ≤ maxNativeStack8M ∧
    NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf" ≤ 2048 ∧
    bvSolveBufDom 8192 #[kissatXorSelfProgBytes, kissatFuelBytes] = true ∧
    bvSolveBufDom 8192 #[kissatUnsatProgBytes, kissatFuelBytes] = true ∧
    bvSolveBufDom 8192 #[kissatSatProgBytes, kissatFuelBytes] = true ∧
    (BVProg.parse kissatXorSelfProgBytes = some kissatXorSelfExpr ∧
     kissatXorSelfExpr.Unsat ∧
     ∃ (rc : UInt64) (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv),
       let lkenv0 := lkenvArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       let env0 := envArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       let d := akfThmDecl kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K
         (lkStrName1 "kissat_xor_self_ok") rc.toNat
       NativeBinAlignedSlabIndep bvSolveVerifiedBin
         (ByteArray.mk kissatXorSelfProgBytes.toArray) kissatFuelBA kissatWorkCap8K rc ∧
       lkenv0.addConst (.thmInfo (akfThm kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K
         (lkStrName1 "kissat_xor_self_ok") rc.toNat)) = some lkenv' ∧
       WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 ∧
       TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 lkenv' ∧
       EnvFreshAligned lkenv' env' ∧ env0.LE env' ∧
       LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
       (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' ocKissat10 0 (fun _ => 0) []
         t (.const stdFalseName []))) ∧
    (BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧
     kissatUnsatExpr.Unsat ∧
     ∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv),
       let lkenv0 := lkenvArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
       let env0 := envArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
       let d := akfThmDecl kissatUnsatProgNat kissatFuelNat kissatWorkCap8K
         (lkStrName1 "kissat_unsat_ok") 20
       lkenv0.addConst (.thmInfo (akfThm kissatUnsatProgNat kissatFuelNat kissatWorkCap8K
         (lkStrName1 "kissat_unsat_ok") 20)) = some lkenv' ∧
       WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 ∧
       TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 lkenv' ∧
       EnvFreshAligned lkenv' env' ∧ env0.LE env' ∧
       LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
       (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' ocKissat10 0 (fun _ => 0) []
         t (.const stdFalseName []))) ∧
    (BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧
     ¬ kissatSatExpr.Unsat ∧
     ∃ (rc : UInt64) (budSub bud : VBudget),
       let env0 := envArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       let lkenv0 := lkenvArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       NativeBinAlignedSlabIndep bvSolveVerifiedBin
         (ByteArray.mk kissatSatProgBytes.toArray) kissatFuelBA kissatWorkCap8K rc ∧
       rc ≠ (20 : UInt64) ∧
       TrEnvCastB (fun k => k ≤ 8) budSub bud env0 ocKissat10 lkenv0 ∧
       EnvFreshAligned lkenv0 env0 ∧
       lkSfEnvPassesPins lkenv0
         (kwPinSpecsArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) ∧
       V2ArbKissatPinnedEnvRecsOk kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat
         bud env0 ∧
       KfEqEnvOk bud lkenv0 ∧
       ¬ IsDefEqCastB (fun k => k ≤ 8) bud env0 ocKissat10 0 (fun _ => 0) []
         (akfValTyV 20) (akfThmTypeV kissatSatProgNat kissatFuelNat kissatWorkCap8K 20)
         (.sort .zero)) ∧
    (∃ (rcX : UInt64) (bSX bX : VBudget) (csX : SfTcCaches),
      let lkeX := lkenvArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat
      let envX := envArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat
      TrEnvCastB (fun k => k ≤ 8) bSX bX envX ocKissat10 lkeX ∧
      EnvFreshAligned lkeX envX ∧
      lkSfEnvPassesPins lkeX
        (kwPinSpecsArb kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat) ∧
      V2ArbKissatPinnedEnvRecsOk kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat
        bX envX ∧
      KfEqEnvOk bX lkeX ∧
      AkfCacheInv kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K
        bX envX ocKissat10 lkeX LkHeapMap.empty csX ∧
      ((0#32 : BitVec 32) &&& 0x100#32) = 0#32 ∧
      RespectsStdHooks (.thm (lkNameToVName (lkStrName1 "kissat_xor_self_ok")) 0
        (akfThmTypeV kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat)
        (akfThmValV rcX.toNat)) ∧
      decodeLkmvBlob (mvKissatCicArb kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat) =
        some (kwPinBlobArb kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rcX.toNat)) ∧
    (∃ (bSU bU : VBudget) (csU : SfTcCaches),
      let lkeU := lkenvArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
      let envU := envArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
      TrEnvCastB (fun k => k ≤ 8) bSU bU envU ocKissat10 lkeU ∧
      EnvFreshAligned lkeU envU ∧
      lkSfEnvPassesPins lkeU (kwPinSpecsArb kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) ∧
      V2ArbKissatPinnedEnvRecsOk kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20 bU envU ∧
      KfEqEnvOk bU lkeU ∧
      AkfCacheInv kissatUnsatProgNat kissatFuelNat kissatWorkCap8K
        bU envU ocKissat10 lkeU LkHeapMap.empty csU ∧
      ((0#32 : BitVec 32) &&& 0x100#32) = 0#32 ∧
      RespectsStdHooks (.thm (lkNameToVName (lkStrName1 "kissat_unsat_ok")) 0
        (akfThmTypeV kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) (akfThmValV 20)) ∧
      decodeLkmvBlob (mvKissatCicArb kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20) =
        some (kwPinBlobArb kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20)) ∧
    (∃ (rcS : UInt64) (bSS bS : VBudget) (csS : SfTcCaches),
      let lkeS := lkenvArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat
      let envS := envArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat
      rcS ≠ (20 : UInt64) ∧
      TrEnvCastB (fun k => k ≤ 8) bSS bS envS ocKissat10 lkeS ∧
      EnvFreshAligned lkeS envS ∧
      lkSfEnvPassesPins lkeS
        (kwPinSpecsArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat) ∧
      V2ArbKissatPinnedEnvRecsOk kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat
        bS envS ∧
      KfEqEnvOk bS lkeS ∧
      AkfCacheInv kissatSatProgNat kissatFuelNat kissatWorkCap8K
        bS envS ocKissat10 lkeS LkHeapMap.empty csS ∧
      ((0#32 : BitVec 32) &&& 0x100#32) = 0#32 ∧
      RespectsStdHooks (.thm (lkNameToVName (lkStrName1 "kissat_sat_forged_ok")) 0
        (akfThmTypeV kissatSatProgNat kissatFuelNat kissatWorkCap8K 20) (akfThmValV 20)) ∧
      decodeLkmvBlob (mvKissatCicArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat) =
        some (kwPinBlobArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat)) := by
  have hFuelL : kissatFuelBytes.length = 8 := by
    have h := kissatFuelBA_size
    change kissatFuelBytes.toArray.size = 8 at h
    rwa [List.size_toArray] at h
  have hBaseFit :
      (Int64.ofNat (2 ^ 63)).toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64 := by
    rw [lkSfV2KissatX64Img_size_eq.1]; decide
  exact ⟨(lkSfV2ArbCircuitDeclHooksX64_bvSolve_byteSemRoRel8M 8192).1,
    lkSfV2ArbCircuitDeclHooksX64_checkDeclHooks_fnSpecGen_8M (Int64.ofNat (2 ^ 63))
      (by decide) hBaseFit,
    lkSfV2AdX64Cert.bound_le_max "lk_sf_v2_check_decl_hooks",
    lkSfV2AdX64Cert.bound_le_max "lk_env_add_decl",
    lkSfV2AdX64Cert.bound_le_max "lk_sf_v2_check_file_mode_v_with_jit",
    NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
    kdhx_bvSolve_dom_check
      (by rw [kissatXorSelfProgBytes_length, hFuelL]; unfold maxNativeArenaBytes; decide),
    kdhx_bvSolve_dom_check
      (by rw [kissatUnsatProgBytes_length, hFuelL]; unfold maxNativeArenaBytes; decide),
    kdhx_bvSolve_dom_check
      (by rw [kissatSatProgBytes_length, hFuelL]; unfold maxNativeArenaBytes; decide),
    akf_arbCircuitDeclHooks_archFree_zero_hyp_witness.1,
    akf_arbCircuitDeclHooks_archFree_zero_hyp_witness.2.1,
    akf_arbCircuitDeclHooks_archFree_zero_hyp_witness.2.2.1,
    akf_arbCircuitDeclHooks_archFree_zero_hyp_witness.2.2.2.1,
    akf_arbCircuitDeclHooks_archFree_zero_hyp_witness.2.2.2.2.1,
    akf_arbCircuitDeclHooks_archFree_zero_hyp_witness.2.2.2.2.2⟩

-- Compile-time `MetaM` zero-hyp (`isForall = false` raw & `Meta.whnf`) + non-triviality guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``lkSfV2ArbCircuitDeclHooksX64_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "lkSfV2ArbCircuitDeclHooksX64_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isConstOf ``True || w.isConstOf ``False then
      throwError "lkSfV2ArbCircuitDeclHooksX64_zero_hyp_witness has trivial conjunct: {w}"
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0)
      checkConj (w.getArg! 1)
  checkConj wh
  Lean.logInfo "Lk4fSfV2ArbCircuitDeclHooksX64Test OK: 0-hyp (raw & whnf, non-trivial) verified!"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfV2ArbCircuitDeclHooksX64_bvSolve_byteSemRoRel8M
  , ``lkSfV2ArbCircuitDeclHooksX64_checkDeclHooks_fnSpecGen_8M
  , ``lkSfV2ArbCircuitDeclHooksX64_checkDeclHooks_thm_canonΓ_sound
  , ``lkSfV2ArbCircuitDeclHooksX64_sat_reject_canonΓ_sound
  , ``lkSfV2ArbCircuitDeclHooksX64_satConcrete_reject_canonΓ_sound
  , ``lkSfV2ArbCircuitDeclHooksX64_zero_hyp_witness ]

#assert_std3 lkSfV2ArbCircuitDeclHooksX64_bvSolve_byteSemRoRel8M
#assert_std3 lkSfV2ArbCircuitDeclHooksX64_checkDeclHooks_fnSpecGen_8M
#assert_std3 lkSfV2ArbCircuitDeclHooksX64_checkDeclHooks_thm_canonΓ_sound
#assert_std3 lkSfV2ArbCircuitDeclHooksX64_sat_reject_canonΓ_sound
#assert_std3 lkSfV2ArbCircuitDeclHooksX64_satConcrete_reject_canonΓ_sound
#assert_std3 lkSfV2ArbCircuitDeclHooksX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2ArbCircuitDeclHooksX64Test
