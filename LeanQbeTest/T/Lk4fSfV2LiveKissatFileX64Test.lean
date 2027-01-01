/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseChain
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
# MR 220 (`P4-LiveKissatEndToEndFileX64`): ZERO-`hToCic` Live Kissat Single-File Theorem Checking
  End-to-End X64 Verification on Real Compiled `1,345`-fn `lkSfV2KissatX64Img`
  (`Lk4fSfV2LiveKissatFileX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64/AArch64/RiscV imports), leaf test (`0` explicit
`public import`s), `<= std3`, `100%` direct `#assert_std3` + `checkAllowedAxioms`, `0` `sorry`,
`0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**, and compile-time `MetaM` guard verifying BOTH raw `ci.type.isForall = false`
AND `(← Lean.Meta.whnf ci.type).isForall = false` (with every whnf conjunct non-trivial!) on
`lkSfV2LiveKissatFileX64_zero_hyp_witness`!

Instantiates MR 220 (`UnivV2LiveKissatFileBase` → `Cache` → `Ops` → `TcCore` → `TcCheck` →
`TcDefEq` → `TcApps` → `DefEqHitCore` → `AccelKf` → `DefEqHit` → `Call5` → `Ad` → `Decl`)
directly on the **REAL compiled `1,345`-function, `670 KB`, `8 MiB`-stack Kissat-enabled x86-64
binary `lkSfV2KissatX64Img`** with **ZERO `hToCic`, ZERO `hHitToDyn`, ZERO `hPrfTy`, ZERO `hCb`,
ZERO `hCbBind`, ZERO `hJitExec`, ZERO `hTcOps`, ZERO `TcLower*InvH`**:

1. **`lkSfV2LiveKissatFileX64_bvSolve_byteSemRoRel8M`**: direct `Amd64.Native.byteSemRoRel8M` on
   `"bv_solve_bytes_buf"` inside `lkSfV2KissatX64Img` (`2048 B` stack, `bvSolveBufPost`).
2. **`lkSfV2LiveKissatFileX64_tcIsDefEq_valTy_thmType_canonΓ_sound`**: Call 5 in real compiled
   `lkSfV2X64CanonΓ ro "lk_tc_is_def_eq"` on `(kfUnsatValTy claimRet, kfUnsatThmType claimRet)`
   at unrestricted `kf` (`128`), dispatching REAL LIVE Kissat Mode-V `bv_solve_bytes_buf` HIT!
3. **`lkSfV2LiveKissatFileX64_envAddDecl_thm_canonΓ_sound`**: real compiled `8 MiB` x86-64
   `x64Target.FnSpecGen` for `"lk_sf_v2_check_file_mode_v_with_jit"` on `lkSfV2KissatX64Img`,
   united with **`kf_envAddDecl_thm_liveKissat_sound`** in **`lkSfV2X64CanonΓ ro
   "lk_env_add_decl"`** on **`kfUnsatThmDecl thmNm claimRet`** (incl. `kfKissatUnsatOkDecl`) →
   `rc = 0#32 → claimRet = 20 ∧ WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE env' ∧
   LkEnvContainsDecl ∧ VEnvContainsDecl ∧ kissatUnsatExpr.Unsat`!
4. **`lkSfV2LiveKissatFileX64_zero_hyp_witness`**: compile-time `MetaM`-verified `0`-hyp
   constructive X64 master witness certifying `Amd64.Native.byteSemRoRel8M` on
   `"bv_solve_bytes_buf"` inside `lkSfV2KissatX64Img`, `≤ 8 MiB` stack bounds on
   `lk_sf_v2_check_decl_hooks` / `lk_env_add_decl` / `lk_sf_v2_check_file_mode_v_with_jit`,
   concrete 12-pin `kissat_unsat_ok` Full-CIC theorem addition (`WFStd3CastB ∧ TrEnvCastB ∧
   LkEnvContainsDecl ∧ VEnvContainsDecl ∧ ¬ ∃ t, HasTypeCastB ... False ∧ kissatUnsatExpr.Unsat`),
   AND forged `claimRet = 99` + SAT negative controls!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2LiveKissatFileX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.Examples
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsWhnf Env.AddDecl Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.DefEq
open TypeChecker.EngineWpState (SpecMono lkCps)
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.KissatWitness SingleFile.NativeBinCb SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp SingleFile.NativeBinMulti
open SingleFile.FullWpCanon SingleFile.FullWpL2Api
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeHelpersWp (UnivModeVBlob Bag)
open SingleFile.UnivDecodeHelpersWp7 (PinEntryTuple)
open SingleFile.UnivKissat10ModeVStepsAccel (kissatFuelBA_size)
open SingleFile.UnivAddDeclOwned (LkEnvProbeWf)
open SingleFile.UnivTcCicUnifiedWpBase (SfUnifiedTcCfg lkEnvLiveMemVerCov)
open SingleFile.UnivTcTotalTermBase (SfTcMemSafeCfg MsStep RcReachMs)
open SingleFile.UnivTcFullCicBase (WFStd3CastB TcCastMeta)
open SingleFile.UnivTcFullCicCastEnv (TrEnvCastB)
open SingleFile.UnivMetaIndPreserveWitness (vNameUInt64W)
open SingleFile.UnivKissatGEnvEnv (ocKissat10)
open SingleFile.UnivMpzBoundLeBase (SfTcMemSafeInvAtMemReachEx)
open SingleFile.UnivMpzBoundLeReach (lkHeapMaskTwoZone)
open SingleFile.UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce)
open SingleFile.UnivArenaSnapWpBase
  (EnvPostMono linkedCertSccTables_sem_postMono foldFnEnv_postMono extendSemEnv_postMono)
open SingleFile.UnivV2PinDynSem SingleFile.UnivV2PinDynKissat SingleFile.UnivV2KissatSoundCb
open SingleFile.UnivV2KissatSoundCbExec (lkEnvCovPinsCacheSound)
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv lkSfV2CbAll_fns)
open SingleFile.UnivV2SimpleIndSafeSpecs (v2EnvAddConstSpec)
open SingleFile.UnivV2LoopAlignPostLeavesBase (v2EnvUpdateCleanSingleSpec)
open SingleFile.UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open SingleFile.UnivV2LiveKissatToCicBase (V2KissatPinnedEnvRecsOk)
open SingleFile.UnivV2LiveKissatToCicWitEnv (envKissatStrLit lkenvKissatStrLit)
open SingleFile.UnivV2LiveKissatFileBase
open SingleFile.UnivV2LiveKissatFileCache
open SingleFile.UnivV2LiveKissatFileCall5
open SingleFile.UnivV2LiveKissatFileAd
open SingleFile.UnivV2LiveKissatFileDecl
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

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2LiveKissatFileX64Test"

/-! ## 0. Private Export, Monotonicity, & `sfV2AccelCbEnv` → `lkSfV2X64CanonΓPlain` Helpers -/

private theorem kfx_bvSolve_mem_roExports : "bv_solve_bytes_buf" ∈ lkSfV2RoExports := by decide

private theorem kfx_lk_tc_is_def_eq_mem_tcEngine :
    "lk_tc_is_def_eq" ∈ lkSfTcEngine_fns.map Fn.name := by
  have hCore : TypeChecker.DefEq.lk_tc_is_def_eq ∈ TypeChecker.EngineWpCore2.lkTcCoreRecFns := by
    unfold TypeChecker.EngineWpCore2.lkTcCoreRecFns
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  exact List.mem_map_of_mem (UnivTcBudgetStepSoundBase.lkTcFullRecMod_fns_sub_l2 _
    (TypeChecker.EngineWpFullRec.lkTcFullRecMod_mem_core hCore))

private theorem kfx_bvSolveBufAbi_scratchWellFormed (workCap : Nat) :
    (bvSolveBufAbi workCap).scratchWellFormed = true := by
  simp [bvSolveBufAbi, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]

private theorem kfx_foldFnEnv_sig_eq {ro Ψ Γ₀ f} :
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
      simp only [extendFnEnv, ↓reduceIte] at h
      exact ⟨h.1, h.2.1⟩
    · exact fun h => ih hmem' hnd.2 h

private theorem kfx_bvSolveBuf_fnSpecRo_of_built (baseAddr : Int64)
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

private theorem kfx_bvSolve_dom_check {b0 b1 : List UInt8}
    (hsum : b0.length + b1.length + 8192 ≤ maxNativeArenaBytes) :
    bvSolveBufDom 8192 #[b0, b1] = true := by
  unfold bvSolveBufDom nativeArenaDom NativeAbi.guardDom
  simp only [bvSolveBufAbi, NativeAbi.ofArgs, NativeAbi.wellFormed, NativeAbi.outsWellFormed,
    List.toList_toArray, List.size_toArray, List.all_cons, List.all_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨⟨by decide, by simp⟩, hsum⟩

private theorem kfx_tcNames_iff (s : Sym) :
    s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem kfx_tcPlainNames_eq :
    lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name =
      lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  rw [lkSfV2TcX64PlainBudgetMod_fns_scc_eq, lkSfV2TcX64BudgetMod_fns_scc_eq]

private theorem kfx_nativeBins_mono (ro : RoState) :
    ∀ p a b, SpecMono (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b) := by
  intro p a b xs m Q1 Q2 X1 X2 h hPQ
  dsimp only [lkSfNativeBinsCodeSpec] at h ⊢
  rcases h with ⟨bin, hbin, rfl, rfl, hca, hsp⟩
  refine ⟨bin, hbin, rfl, rfl, hca, ?_⟩
  rcases hsp with ⟨b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hcont⟩
  exact ⟨b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm,
    fun m' hm' => hPQ _ _ (hcont m' hm')⟩

private theorem kfx_sfCanonΓL1_postMono (M : Module) (ro : RoState) :
    EnvPostMono (sfCanonΓL1 M ro) := by
  unfold sfCanonΓL1
  exact foldFnEnv_postMono ro sfBotCodeSpec M.fns (fun _ _ _ _ _ _ _ _ _ h => False.elim h)

attribute [local irreducible] sfCanonΓL1

private theorem kfx_canon1bPlain_postMono (ro : RoState) :
    EnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
  foldFnEnv_postMono ro sfBotCodeSpec lkSfAccHookMod.fns (kfx_sfCanonΓL1_postMono lkSfRtLiveMod ro)

attribute [local irreducible] sfCanonΓ1bPlain

private theorem kfx_canonPlain_postMono (ro : RoState) :
    EnvPostMono (lkSfV2X64CanonΓPlain ro) := by
  have h1b := kfx_canon1bPlain_postMono ro
  have h2 : EnvPostMono (sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro) :=
    extendSemEnv_postMono _ h1b
      (linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1b)
  unfold lkSfV2X64CanonΓPlain
  exact foldFnEnv_postMono ro _ _ (foldFnEnv_postMono ro _ _ (foldFnEnv_postMono ro _ _
    (foldFnEnv_postMono ro _ _ h2)))

private theorem kfx_accelCodeSpec_mono (ro : RoState) :
    ∀ p a b, SpecMono (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro p a b) := by
  intro p a b xs m Q1 Q2 X1 X2 h hPQ
  dsimp only [lkSfV2AccelCodeSpec] at h ⊢
  rcases h with ⟨hca, rfl, rfl, hcall⟩
  have hXf : EnvXFree (lkSfV2X64CanonΓPlain ro) := by
    unfold lkSfV2X64CanonΓPlain; exact foldFnEnv_xFree _ _ _ _
  exact ⟨hca, rfl, rfl,
    hXf _ _ _ xs m Q2 X1 X2 (kfx_canonPlain_postMono ro _ _ _ xs m Q1 Q2 X1 hPQ hcall)⟩

private theorem kfx_wpRoInd_lift {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} {e : Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hΓ : Env.le Γ₁ Γ₂) (hΨ : ∀ p a b x m0 Q0 X0, Ψ₁ p a b x m0 Q0 X0 → Ψ₂ p a b x m0 Q0 X0)
    (h : wpRoInd ro Γ₁ Ψ₁ Q X e m) : wpRoInd ro Γ₂ Ψ₂ Q X e m :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro)
    (fun g a b x m0 Q0 _ hg => hΓ g a b x m0 Q0 _ hg) hΨ
    (fun _ _ hp => hp) (fun _ _ _ _ hx => hx) _ m h

private theorem kfx_foldFnEnv_le_code {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) (hΨ : ∀ p a b x m Q X, Ψ₁ p a b x m Q X → Ψ₂ p a b x m Q X) :
    ∀ (fs : List Fn), Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs)
  | [] => fun g a b xs m Q _ h => hle g a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs => by
    have hstep : Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
      intro g a b xs m Q _ h; dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢; rcases h with ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, kfx_wpRoInd_lift hle hΨ hwp⟩
      · rw [ite_eq_right hnm] at h ⊢; exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact kfx_foldFnEnv_le_code hstep hΨ fs

mutual
private theorem kfx_wpRoInd_noCallInd_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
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
    exact Op.wp_mono (fun r => kfx_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m) h
  | roAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp, kfx_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | fnAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp, kfx_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | load _ _ hk =>
    intro Q X m ⟨v, hv, h⟩; exact ⟨v, hv, kfx_wpRoInd_noCallInd_aux hΓ (hk v ()) hno m h⟩
  | store _ _ hk => intro Q X m ⟨hok, h⟩; exact ⟨hok, kfx_wpRoInd_noCallInd_aux hΓ hk hno _ h⟩
  | call _ _ hk => intro Q X m ⟨P, E, hc, hP, hE⟩; exact ⟨P, E, hΓ _ _ _ _ _ _ _ hc,
      fun r m' hr => kfx_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callTable _ _ _ hk => intro Q X m ⟨f, hf, P, E, hc, hP, hE⟩; exact ⟨f, hf, P, E,
      hΓ _ _ _ _ _ _ _ hc,
      fun r m' hr => kfx_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callInd _ _ _ => simp [exprNoCallInd] at hno
  | @stackalloc _ _ _ _ _ _ _ _ _ hbody hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hd mall hm done hdone =>
      kfx_wpRoInd_noCallInd_aux hΓ (hbody p () done ()) hno.1 mall
        (h p bs hal hlen hd mall hm done fun res mout ⟨m', hm', hk'⟩ => hdone res mout
          ⟨m', hm', kfx_wpRoInd_noCallInd_aux hΓ (hk res (Tup.units _)) hno.2 m' hk'⟩)⟩
  | jnz _ ht he =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m ⟨h1, h2⟩
    exact ⟨fun c => kfx_wpRoInd_noCallInd_aux hΓ ht hno.1 m (h1 c),
      fun c => kfx_wpRoInd_noCallInd_aux hΓ he hno.2 m (h2 c)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ h; exact h
  | @group _ _ _ _ _ _ _ hbs hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m h Js hcl
    refine kfx_wpRoInd_noCallInd_aux hΓ (hk Js (Tup.units _)) hno.2 m (h Js ?_)
    rw [closedRoInd_iff] at hcl ⊢; intro _ i xs m' hb
    exact hcl i xs m' (kfx_wpRoInd_noCallInd_blocks hΓ (hbs Js (Tup.units _)) hno.1 i xs m' hb)

private theorem kfx_wpRoInd_noCallInd_blocks {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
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
    | here => exact kfx_wpRoInd_noCallInd_aux hΓ (hb xs (Tup.units _)) hno.1 m h
    | there i' => exact kfx_wpRoInd_noCallInd_blocks hΓ hbs hno.2 i' xs m h
end

private theorem kfx_foldFnEnv_noCallInd_le {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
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
        exact ⟨ha, hr, kfx_wpRoInd_noCallInd_aux hle
          (hfWf Val (fun _ => Unit) Cont (fun _ => Unit) (ha ▸ xs) (Tup.units f.as)) hfNo m hwp⟩
      · rw [ite_eq_right hnm] at h ⊢; exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact kfx_foldFnEnv_noCallInd_le hstep fs (fun g hg => hwf g (List.mem_cons_of_mem _ hg))

private theorem kfx_accelCbEnv_le_canonPlain (ro : RoState) :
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
      rw [ite_eq_left (kfx_tcPlainNames_eq ▸ (kfx_tcNames_iff g).mpr hm)]; exact h
    · rw [ite_eq_right hm] at h
      rw [ite_eq_right (fun h' => hm ((kfx_tcNames_iff g).mp (kfx_tcPlainNames_eq ▸ h')))]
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
  have h1 := kfx_foldFnEnv_le_code (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (Ψ₂ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) hBaseEq (fun _ _ _ _ _ _ _ h => h)
    lkSfV2NbHelperMod.fns
  have h2 := kfx_foldFnEnv_noCallInd_le (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (Ψ₂ := lkSfBotCodeSpec)
    h1 lkSfV2SyncMod.fns hSyncNo
  have h3 := kfx_foldFnEnv_le_code (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (Ψ₂ := lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro) h2
    (fun _ _ _ _ _ _ _ h => Or.inl h) lkSfV2CbCoreMod.fns
  exact kfx_foldFnEnv_noCallInd_le (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (Ψ₂ := lkSfBotCodeSpec)
    h3 lkSfV2AccelCbMod.fns hAccNo

/-! ## 1. Direct `Amd64.Native.byteSemRoRel8M` on `"bv_solve_bytes_buf"` (`lkSfV2KissatX64Img`) -/

/-- Direct `Amd64.Native.byteSemRoRel8M` on `"bv_solve_bytes_buf"` inside the real compiled
`1,345`-fn `670 KB` `lkSfV2KissatX64Img` (`2048 B` stack, `bvSolveBufPost`). -/
theorem lkSfV2LiveKissatFileX64_bvSolve_byteSemRoRel8M (workCap : Nat) :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M (bvSolveBufDom workCap)
      "bv_solve_bytes_buf" (bvSolveBufAbi workCap) bvSolveBufPost ∧
    NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf" ≤ 2048 := by
  refine ⟨?_, NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf"⟩
  have hok := RoImageOk.of_nxValid lkSfV2KissatX64Img_built.2.2.1
  refine x64_spec_byteSemRoRel8M_of_roBuild (nX := 0) lkSfV2KissatX64Img_built.1
    (by unfold maxNativeStack8M; omega : 2048 ≤ maxNativeStack8M)
    lkSfV2KissatAllX64Code_noBareRel (Nat.le_refl maxNativeArenaBytes)
    (hok.entry_ok "bv_solve_bytes_buf" kfx_bvSolve_mem_roExports)
    (kfx_bvSolveBufAbi_scratchWellFormed workCap) fun baseAddr halign hfit => ?_
  refine ⟨fun args m Q X => bvSolveBufUnit.bodyEnv "bv_solve_bytes_buf" qbe3Sig [i64] args m Q
      (fun g cs xs m' => X g (x64LegalTarget.legalSig cs) (encodeTup x64LegalTarget cs xs) m'),
    kfx_bvSolveBuf_fnSpecRo_of_built baseAddr halign hfit, ?_⟩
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

/-! ## 2. Call 5 (`lk_tc_is_def_eq`) on Real Compiled `lkSfV2X64CanonΓ` (`lkSfV2KissatX64Img`) -/

attribute [local irreducible] lkSfV2X64CanonΓ

/-- **ZERO-`hToCic` Real Compiled `lkSfV2X64CanonΓ ro "lk_tc_is_def_eq"`** on
`(kfUnsatValTy claimRet, kfUnsatThmType claimRet)` at unrestricted `kf` (`128`), dispatching REAL
LIVE Kissat Mode-V `bv_solve_bytes_buf` HIT inside `lkSfV2KissatX64Img`! -/
theorem lkSfV2LiveKissatFileX64_tcIsDefEq_valTy_thmType_canonΓ_sound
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
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {kf claimRet : Nat} {m : Mem 64} {Q : Post [i32]}
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pAccelCb)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvProbe : ∀ mEnv, cfgMs.envMemPin mEnv →
      ∀ es cap slots R0, (cell64 cfgMs.envP es ⋆ cell64 (cfgMs.envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat →
        LkEnvProbeWf (slots.map SingleFile.UnivTcCicEnvWpBase.lkEnvEntryToSlot))
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : KfTcInv bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H R A F 0 kf m)
    (ht : LiveExprIn H t (kfUnsatValTy claimRet)) (hs : LiveExprIn H s (kfUnsatThmType claimRet))
    (hRt : RcReachMs cfgMs.R_env R H t) (hRs : RcReachMs cfgMs.R_env R H s)
    (hQ : ∀ res H' m',
      let cfgMsOut : SfTcMemSafeCfg :=
        { cfgMs with envMemPin := lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins }
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (res = 1#32 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (kfUnsatValTyV claimRet) (kfUnsatThmTypeV claimRet) (.sort .zero) ∧
        KfTcInv bud env oc lkenv cfgMsOut rawBase
          (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt
            hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM
            rest rawOuter F_outer 0#32) H' R A F 0 kf m') →
      (res ≠ 1#32 → SfTcMemSafeInvAtMemReachEx cfgMsOut rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' R A F 0 kf m') →
      Q (res, ()) m') :
    lkSfV2X64CanonΓ ro "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False) := by
  have h1bM := kfx_canon1bPlain_postMono ro
  have hPlainSemM := linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1bM
  have hSem := kf_tcIsDefEq_valTy_thmType_liveHit_ok
    lkSfV2TcX64BudgetApi lkSfV2TcX64PlainBudgetApi ro
    (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (kfx_nativeBins_mono ro) (kfx_accelCodeSpec_mono ro)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (by unfold SingleFile.UnivTcBudgetStepMemSafeBase.tcMemSafeDagConst; omega)) _)
      (lkSfV2TcX64_budget_fl128_ok (Nat.le_refl 128)))
    cfg cfgMs hCfgEq hTr hmE
    (lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128))
    hHooksNe hCb0
    (fun xs m0 Q0 _ hcb =>
      ⟨hCbAddr, rfl, rfl, kfx_accelCbEnv_le_canonPlain ro _ _ _ xs m0 Q0 _ hcb⟩)
    hEnvPin hEnvProbe hHeapPinOut hPinsEq hEvEq hPins hRecs hEqEnv hm ht hs hRt hRs hQ
  have hG1b : foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
      (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns = lkSfV2X64CanonΓ1b ro := rfl
  rw [hG1b] at hSem
  exact lkSfV2X64_tcSccCert_le_kissatCanonΓ ro (nm := "lk_tc_is_def_eq")
    kfx_lk_tc_is_def_eq_mem_tcEngine (as := [i64, i64, i64]) (bs := [i32])
    (xs := (cfgMs.tc, t, s, ())) (m := m) (Q := Q) (X := fun _ _ _ _ => False) hSem

/-! ## 3. Real Compiled `8 MiB` x86-64 `lk_env_add_decl` (`.thmDecl`) on `lkSfV2KissatX64Img` -/

/-- **ZERO-`hToCic` Real Compiled `8 MiB` x86-64 `lkSfV2KissatX64Img` Theorem for
`lk_env_add_decl` (`.thmDecl`) on `kfUnsatThmDecl thmNm claimRet` &
`lk_sf_v2_check_file_mode_v_with_jit`:**
1. Direct `8 MiB` `x64Target.FnSpecGen` for `"lk_sf_v2_check_file_mode_v_with_jit"` on real
   compiled `1,345`-fn `lkSfV2KissatX64Img`,
2. Real compiled **`lkSfV2X64CanonΓ ro "lk_env_add_decl"`** on `kfUnsatThmDecl thmNm claimRet`
   (for arbitrary `thmNm`, arbitrary `claimRet : Nat`, incl. concrete `kfKissatUnsatOkDecl`) under
   REAL LIVE Kissat Mode-V hooks (`hooks ≠ 0#64`), with **ZERO `hToCic`, ZERO `hHitToDyn`, ZERO
   `hPrfTy`, ZERO `hCb`, ZERO `hCbBind`, ZERO `hJitExec`, ZERO `hTcOps`, ZERO `TcLower*InvH`**:
   `rc = 0#32 → claimRet = 20 ∧ WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE env' ∧
   LkEnvContainsDecl ∧ VEnvContainsDecl ∧ kissatUnsatExpr.Unsat`! -/
theorem lkSfV2LiveKissatFileX64_envAddDecl_thm_canonΓ_sound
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
    ∀ {budSub bud : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
      {rt envP envVer stRaw ctxRaw opsRaw hooks mrd fuel declPtr : BitVec 64}
      {pChk pES pIP pDE pAI : BitVec 64}
      {le pad oldErr : BitVec 32} {R_env : BitVec 64 → Nat}
      {rawBase rawOuter : AllocMap} {envPin : Mem 64 → Prop}
      {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
      {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag} {F_outer F_rest : Mem 64 → Prop}
      {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {thmNm : LkName} {claimRet : Nat}
      {m : Mem 64} {Q : Post [i32]},
      TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
      EnvFreshAligned lkenv env →
      TcCastMeta (fun k => k ≤ 8) bud env oc lkenv →
      hooks ≠ 0#64 → pAccelCb ≠ 0#64 → fuel.toNat ≤ 128 →
      opsRaw ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 →
      ro.codeAddr "lk_sf_v2_accel_cb" = some pAccelCb →
      ro.codeAddr "lk_sf_v2_ad_check" = some pChk →
      ro.codeAddr "lk_sf_v2_ad_ensure_sort" = some pES →
      ro.codeAddr "lk_sf_v2_ad_is_prop" = some pIP →
      ro.codeAddr "lk_sf_v2_ad_is_def_eq" = some pDE →
      (∀ mEnv, envPin mEnv → lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv) →
      (∀ mEnv, envPin mEnv →
        ∀ es cap slots R0, (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
          Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
          slots.length = cap.toNat →
          LkEnvProbeWf (slots.map SingleFile.UnivTcCicEnvWpBase.lkEnvEntryToSlot)) →
      mvM.pins = ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩) →
      mvM.evalWpName = some (lkStrName1 "evalNativeBinRc") →
      lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
      V2KissatPinnedEnvRecsOk bud env →
      KfEqEnvOk bud lkenv →
      RespectsStdHooks
        (.thm (lkNameToVName thmNm) 0 (kfUnsatThmTypeV claimRet) (kfUnsatThmValV claimRet)) →
      (∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
        lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE) →
      (∀ (H' : LkHeapMap) (m' : Mem 64) (errS : BitVec 32),
        MsStep R_env R H H' →
        (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase (lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins)
          (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
          H' R A
          (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
           cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
           cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) ⋆
          cell (t := i32) (opsRaw + 48#64) errS) m' →
        ∀ (P_st : Post [i32]),
          (∀ rc m'', P_st (rc, ()) m'') →
          lkCps v2EnvAddConstSpec (rt, 0#64, envP, declPtr, ())
            (fun (rc, ()) m1 =>
              if rc ≠ 0#32 then P_st (Env.QuotProofs.lkQuotErrOfEnvRc rc, ()) m1
              else lkCps v2EnvUpdateCleanSingleSpec (rt, 0#64, envP, declPtr, ())
                (fun _ m2 => P_st (0#32, ()) m2) m1) m') →
      (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase envPin
        (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
        H R A
        (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) ⋆
        cell (t := i32) (opsRaw + 48#64) oldErr) m →
      LiveDeclIn H declPtr (kfUnsatThmDecl thmNm claimRet) →
      RcReachMs R_env R H declPtr →
      (∀ (rc : BitVec 32) (m' : Mem 64),
        (rc = 0#32 →
          claimRet = 20 ∧
          ∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv),
            lkenv.addConst (.thmInfo (kfUnsatThm thmNm claimRet)) = some lkenv' ∧
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
            EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
            LkEnvContainsDecl lkenv' (kfUnsatThmDecl thmNm claimRet) ∧
            VEnvContainsDecl env' (kfUnsatThmDecl thmNm claimRet) ∧
            kissatUnsatExpr.Unsat) →
        Q (rc, ()) m') →
      lkSfV2X64CanonΓ ro "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32]
        (rt, 0#64, envP, declPtr, 1#32, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  intro h ro
  refine ⟨lkSfV2KissatX64_modeVWithJit_fnSpecGen_8M baseAddr halign hfit, ?_⟩
  intro budSub bud env oc lkenv rt envP envVer stRaw ctxRaw opsRaw hooks mrd fuel declPtr
    pChk pES pIP pDE pAI le pad oldErr R_env rawBase rawOuter envPin
    pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec
    pes mvM rest F_outer F_rest H R A thmNm claimRet m Q
    hTr hAl hmE hHooksNe hCb0 hFuel hOpsNe hOps48Ne hCbAddr hChkAddr hESAddr hIPAddr hDEAddr
    hEnvPin hEnvProbe hPinsEq hEvEq hPins hRecs hEqEnv hHook hRawOrig hStore hPre
    hDecl hRdecl hQ
  have h1bM := kfx_canon1bPlain_postMono ro
  have hPlainSemM := linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1bM
  have hAdLift := lkSfV2X64_adTcEnv_le_kissatCanonΓ_and_adCode ro
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
  let Ψ_ad := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
    (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
  have hL1Pre : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) (lkSfV2X64CanonΓPre ro) := by
    have hL1Ro := SingleFile.UnivV2DriverBodyCloseChain.sfCanonΓL1_empty_le_ro ro
    have hnd := lkSfV2KissatAllX64_namesNodup
    dsimp only [lkSfV2FullMod] at hnd
    have hSplit : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
      dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]
      simp only [List.append_assoc]
    rw [hSplit] at hnd
    simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
    obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, _, _⟩, dNbAd⟩, dTcRest⟩, d1bRest⟩, d1Rest⟩ := hnd
    have hTcSub : ∀ nm ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name,
        nm ∈ lkSfTcEngine_fns.map Fn.name := fun nm hm => by
      rw [lkSfV2TcX64BudgetMod_fns_scc_eq] at hm
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
      exact List.mem_map_of_mem (mem_of_mem_flatten_sccOrder_sf hf)
    have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
      unfold sfCanonΓL1
      simpa only [List.append_nil] using
        envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
    have hdom1b : EnvDomSub (lkSfV2X64CanonΓ1b ro)
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) :=
      envDomSub_foldFn (ro := ro) (Ψ := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
        (fns := lkSfAccHookMod.fns) hdom1
    let Γ2 := extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
      (fun G => lkSfV2TcX64SccCert.sem G) (lkSfV2X64CanonΓ1b ro)
    have hdom2 : EnvDomSub Γ2
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
      envDomSub_extendSem hdom1b
    let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2
      lkSfV2NbHelperMod.fns
    have hdomNb : EnvDomSub Γnb
        (lkSfV2NbHelperMod.fns.map Fn.name ++
          (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
            (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) :=
      envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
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
    have hnb_pre : Env.le Γnb (lkSfV2X64CanonΓPre ro) :=
      foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hdomNb hpre fun n hn h => by
        simp only [List.mem_append] at h
        rcases h with h | h | h | h
        · exact dNbAd n h n (List.mem_append_left _ hn) rfl
        · exact dTcRest n (hTcSub n h) n
            (List.mem_append_right _ (List.mem_append_left _ hn)) rfl
        · exact d1bRest n h n
            (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hn))) rfl
        · exact d1Rest n h n (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hn)))) rfl
    intro g a b xs m0 Q0 X0 h0
    exact hnb_pre g a b xs m0 Q0 X0 (h2_nb g a b xs m0 Q0 X0
      (h1b_2 g a b xs m0 Q0 X0 (h1_1b g a b xs m0 Q0 X0 (hL1Ro g a b xs m0 Q0 X0 h0))))
  have hPreXf : EnvXFree (lkSfV2X64CanonΓPre ro) := by
    unfold lkSfV2X64CanonΓPre; exact foldFnEnv_xFree _ _ _ _
  have hAdTcNd : (SingleFile.UnivV2AccelTcSafeTop.lkSfV2AdTc_fns.map Fn.name).Nodup := by decide
  have hAddDecl := kf_envAddDecl_thm_liveKissat_sound
    lkSfV2TcX64BudgetApi lkSfV2TcX64PlainBudgetApi ro
    (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    Ψ_ad (Γ0 := lkSfV2X64CanonΓPre ro) hPreXf hL1Pre
    (kfx_nativeBins_mono ro) (kfx_accelCodeSpec_mono ro)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (fun xs m0 Q1 Q2 _ _ h hPQ => hPlainSemM _ _ _ xs m0 Q1 Q2 _ hPQ h)
    (Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (by unfold SingleFile.UnivTcBudgetStepMemSafeBase.tcMemSafeDagConst; omega)) _)
      (lkSfV2TcX64_budget_fl128_ok (Nat.le_refl 128)))
    (lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128))
    hTr hAl hmE hHooksNe hCb0 hFuel hOpsNe hOps48Ne
    (fun xs m0 Q0 _ hcb =>
      ⟨hCbAddr, rfl, rfl, kfx_accelCbEnv_le_canonPlain ro _ _ _ xs m0 Q0 _ hcb⟩)
    (fun {g as bs p xs m0 Q0 X0} hgp hcall => by
      have hG1b : foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
          (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns = lkSfV2X64CanonΓ1b ro := rfl
      rw [hG1b] at hcall
      have hMemCb : ∀ {f : Fn}, f ∈ lkSfV2AdCbSrc_fns →
          f ∈ SingleFile.UnivV2AccelTcSafeTop.lkSfV2AdTc_fns :=
        fun hf => List.mem_append_right _ hf
      rcases hgp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hm : lk_sf_v2_ad_check ∈ lkSfV2AdCbSrc_fns := by
          unfold lkSfV2AdCbSrc_fns
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
        obtain ⟨rfl, rfl⟩ := kfx_foldFnEnv_sig_eq (hMemCb hm) hAdTcNd hcall
        exact hAdLift.2.2 lk_sf_v2_ad_check hm hChkAddr xs m0 Q0 X0 hcall
      · have hm : lk_sf_v2_ad_ensure_sort ∈ lkSfV2AdCbSrc_fns := by
          unfold lkSfV2AdCbSrc_fns
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
        obtain ⟨rfl, rfl⟩ := kfx_foldFnEnv_sig_eq (hMemCb hm) hAdTcNd hcall
        exact hAdLift.2.2 lk_sf_v2_ad_ensure_sort hm hESAddr xs m0 Q0 X0 hcall
      · have hm : lk_sf_v2_ad_is_prop ∈ lkSfV2AdCbSrc_fns := by
          unfold lkSfV2AdCbSrc_fns
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
        obtain ⟨rfl, rfl⟩ := kfx_foldFnEnv_sig_eq (hMemCb hm) hAdTcNd hcall
        exact hAdLift.2.2 lk_sf_v2_ad_is_prop hm hIPAddr xs m0 Q0 X0 hcall
      · have hm : lk_sf_v2_ad_is_def_eq ∈ lkSfV2AdCbSrc_fns := by
          unfold lkSfV2AdCbSrc_fns
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
        obtain ⟨rfl, rfl⟩ := kfx_foldFnEnv_sig_eq (hMemCb hm) hAdTcNd hcall
        exact hAdLift.2.2 lk_sf_v2_ad_is_def_eq hm hDEAddr xs m0 Q0 X0 hcall)
    hEnvPin hEnvProbe hPinsEq hEvEq hPins hRecs hEqEnv hHook hRawOrig hStore hPre
    hDecl hRdecl hQ
  unfold lkSfV2X64CanonΓ
  have hPostSplit : lkSfV2AdPost_fns = lkAddDecl_fns ++
      (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
       lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns) := by
    dsimp only [lkSfV2AdPost_fns]; simp only [List.append_assoc]
  rw [hPostSplit, foldFnEnv_append ro Ψ_ad hPreXf]
  rw [foldFnEnv_eq_of_not_mem (by decide : "lk_env_add_decl" ∉
    (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
     lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns).map Fn.name)]
  exact hAddDecl

/-! ## 4. Compile-Time `MetaM`-Verified 0-Hyp Constructive X64 Master Witness -/

/-- **Compile-Time `MetaM`-Verified ZERO-Hypothesis (`raw & whnf isForall = false`) Constructive
X64 Master Witness (`lkSfV2LiveKissatFileX64_zero_hyp_witness`):**
unconditionally certifies (ZERO binders!) on the real compiled `1,345`-fn `lkSfV2KissatX64Img`:
1. Direct `Amd64.Native.byteSemRoRel8M` for `"bv_solve_bytes_buf"` inside `lkSfV2KissatX64Img`
   (`2048 B` stack, `bvSolveBufPost`),
2. `≤ 8 MiB` stack bounds on `"lk_sf_v2_check_decl_hooks"`, `"lk_env_add_decl"`, and
   `"lk_sf_v2_check_file_mode_v_with_jit"`, plus `bvSolveBufDom 8192 = true` on UNSAT & SAT,
3. Full `kf_liveKissatFile_archFree_zero_hyp_witness` (concrete 12-pin `(envKissatStrLit,
   lkenvKissatStrLit)` + `kissat_unsat_ok` Full-CIC `WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧
   env.LE env' ∧ LkEnvContainsDecl ∧ VEnvContainsDecl ∧ ¬ ∃ t, HasTypeCastB ... False ∧
   kissatUnsatExpr.Unsat` + forged `claimRet = 99` & SAT negative controls + constructive
   anti-vacuity `(envPin, mEnv)` inhabitation witness simultaneously satisfying `envPin mEnv`,
   `hEnvPin`, and `hEnvProbe` on `lkenvKissatStrLit`)! -/
theorem lkSfV2LiveKissatFileX64_zero_hyp_witness :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M (bvSolveBufDom 8192)
      "bv_solve_bytes_buf" (bvSolveBufAbi 8192) bvSolveBufPost ∧
    lkSfV2AdX64Cert.bound "lk_sf_v2_check_decl_hooks" ≤ maxNativeStack8M ∧
    lkSfV2AdX64Cert.bound "lk_env_add_decl" ≤ maxNativeStack8M ∧
    lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit" ≤ maxNativeStack8M ∧
    NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf" ≤ 2048 ∧
    bvSolveBufDom 8192 #[kissatUnsatProgBytes, kissatFuelBytes] = true ∧
    bvSolveBufDom 8192 #[kissatSatProgBytes, kissatFuelBytes] = true ∧
    (∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv),
      lkenvKissatStrLit.addConst (.thmInfo (kfUnsatThm (lkStrName1 "kissat_unsat_ok") 20)) =
        some lkenv' ∧
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 lkenv' ∧
      EnvFreshAligned lkenv' env' ∧
      envKissatStrLit.LE env' ∧
      LkEnvContainsDecl lkenv' kfKissatUnsatOkDecl ∧
      VEnvContainsDecl env' kfKissatUnsatOkDecl ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' ocKissat10 0 (fun _ => 0) []
        t (.const stdFalseName [])) ∧
      kissatUnsatExpr.Unsat ∧
      (∀ Aty, Aty = .const vNameUInt64W [] ∨ Aty = .const vNameNat [] →
        ¬ IsDefEqCastB (fun k => k ≤ 8) bud' env' ocKissat10 0 (fun _ => 0) []
            (trNatLit 99) kfUnsatCallVExpr Aty)) ∧
    (BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧ kissatUnsatExpr.Unsat ∧
     BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧ ¬ kissatSatExpr.Unsat) ∧
    (∃ (envP pins np envVer es cap : BitVec 64) (pes : List PinEntryTuple)
      (slots : List Env.Spec.LkEnvEntryVal) (envPin : Mem 64 → Prop) (mEnv : Mem 64),
      envP ≠ 0#64 ∧ es ≠ 0#64 ∧ cap ≠ 0#64 ∧ slots.length = cap.toNat ∧
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
      (∃ R0, (Env.Spec.lkEnvStructMem envP es cap 1#64 0#64 0#32 0#32 ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (envP + 48#64) 0#64 ⋆
        cell64 (envP + 56#64) 0#64 ⋆ Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv) ∧
      envPin mEnv ∧
      (∀ mE, envPin mE →
        lkEnvCovPinsCacheSound lkenvKissatStrLit envP pins np pes
          ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩) mE) ∧
      (∀ mE, envPin mE →
        ∀ es' cap' slots' R0, (cell64 envP es' ⋆ cell64 (envP + 8#64) cap' ⋆
          Env.Spec.lkEnvEntriesMem es' slots' ⋆ R0) mE →
          slots'.length = cap'.toNat →
          LkEnvProbeWf (slots'.map SingleFile.UnivTcCicEnvWpBase.lkEnvEntryToSlot))) := by
  have hFuelL : kissatFuelBytes.length = 8 := by
    have h := kissatFuelBA_size
    change kissatFuelBytes.toArray.size = 8 at h
    rwa [List.size_toArray] at h
  exact ⟨(lkSfV2LiveKissatFileX64_bvSolve_byteSemRoRel8M 8192).1,
    lkSfV2AdX64Cert.bound_le_max "lk_sf_v2_check_decl_hooks",
    lkSfV2AdX64Cert.bound_le_max "lk_env_add_decl",
    lkSfV2AdX64Cert.bound_le_max "lk_sf_v2_check_file_mode_v_with_jit",
    NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf",
    kfx_bvSolve_dom_check
      (by rw [kissatUnsatProgBytes_length, hFuelL]; unfold maxNativeArenaBytes; decide),
    kfx_bvSolve_dom_check
      (by rw [kissatSatProgBytes_length, hFuelL]; unfold maxNativeArenaBytes; decide),
    kf_liveKissatFile_archFree_zero_hyp_witness.1,
    kf_liveKissatFile_archFree_zero_hyp_witness.2.1,
    kf_liveKissatFile_archFree_zero_hyp_witness.2.2⟩

-- Compile-time `MetaM` zero-hyp (`isForall = false` raw & `Meta.whnf`) + non-triviality guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``lkSfV2LiveKissatFileX64_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "lkSfV2LiveKissatFileX64_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isConstOf ``True || w.isConstOf ``False then
      throwError "lkSfV2LiveKissatFileX64_zero_hyp_witness has trivial conjunct: {w}"
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0)
      checkConj (w.getArg! 1)
  checkConj wh
  Lean.logInfo "Lk4fSfV2LiveKissatFileX64Test OK: 0-hyp (raw & whnf, non-trivial) verified!"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfV2LiveKissatFileX64_bvSolve_byteSemRoRel8M
  , ``lkSfV2LiveKissatFileX64_tcIsDefEq_valTy_thmType_canonΓ_sound
  , ``lkSfV2LiveKissatFileX64_envAddDecl_thm_canonΓ_sound
  , ``lkSfV2LiveKissatFileX64_zero_hyp_witness ]

#assert_std3 lkSfV2LiveKissatFileX64_bvSolve_byteSemRoRel8M
#assert_std3 lkSfV2LiveKissatFileX64_tcIsDefEq_valTy_thmType_canonΓ_sound
#assert_std3 lkSfV2LiveKissatFileX64_envAddDecl_thm_canonΓ_sound
#assert_std3 lkSfV2LiveKissatFileX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2LiveKissatFileX64Test
