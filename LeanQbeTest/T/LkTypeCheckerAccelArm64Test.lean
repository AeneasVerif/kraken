/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.LkTypeCheckerAccelCommon
import LeanQbe.T.Examples.LeanKernel.TypeChecker.ProofsAccelExt
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.Cert
import LeanQbe.T.Arm64.Native.RealizeRo
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Spill
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.Native.ByteSemRo
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
meta import LeanQbeTest.T.LkTypeCheckerAccelCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End AArch64 `byteSemRoRel` Realization + Live `JitWpA64` Instantiation

Strictly arch-isolated leaf test (`0` Amd64 / `Kraken.X64` imports, `0` `public import`,
`<= std3`, `0` `@[extern]`):
1. Compile-time arch-isolation guard (`checkEnvNoX64OrVll`).
2. Multi-chunk `DirectCertGen armTarget` compilation of the closed 22-function real 8-byte fnptr
   C++0 module `lkTcNativeMod` (unchanged `Runtime`/`Env` primitives + `TypeChecker/AccelHook` +
   real 8-byte callback targets + 7-scenario driver `lk_tc_accel_native_drv`).
3. Closed AArch64 `Arm64.Native.byteSemRoRel` realization (`arm64_lk_tc_accel_spec`,
   `arm64_lk_tc_accel_end_to_end`, `arm64_lk_tc_accel_exists_run`, `arm64_lk_tc_accel_consistent`)
   certifying `obs.rc = 0x12117F#64` across all 7 scenarios.
4. **Live Mode-V Zero-SFI, Zero-Fuel AArch64 `JitWpA64` Instantiation**
   (`arm64_lk_cpp0_whnf_core_accel_with_jitWpA64`): wires the real `JitWpA64.jitWpA64Backend`
   directly into `TypeChecker.Proofs.lk_cpp0_whnf_core_accel_with_jitWpBackend` for arbitrary
   caller local contexts `lctx` (including contradictory `lctx = [(x, False)]`), verified
   `<= std3` via `#assert_std3`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkTypeCheckerAccelArm64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Examples.LeanKernel
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.ProofsAccelExt
open LeanQbeTest.T.LkTypeCheckerAccelCommon
open scoped LeanQbe.T.FC

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` X64 / Vll Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "LkTypeCheckerAccelArm64Test"
end

/-! ## 2. Chunked `DirectCertGen` Compilation & AArch64 `RoCodeImage` Assembly -/

private theorem linkList_fnCode_all {T : Target} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} (P : List T.Directive → Bool)
    (hnil : P [] = true) (happ : ∀ a b, P (a ++ b) = (P a && P b)) :
    ∀ {ext₀ : List (SigEntry × Nat)} {chunks : List (CompiledChunkGen T ctx exits nX)}
      (hc : checkLinkListGenAux ext₀ chunks = true),
      (∀ c ∈ chunks, P c.compiled.fnCode = true) →
      P (linkCompiledListGen ext₀ chunks hc).fnCode = true
  | _, [], _, _ => hnil
  | _, c :: rest, hc, hch => by
    dsimp only [linkCompiledListGen]
    rw [happ, hch c List.mem_cons_self,
      linkList_fnCode_all P hnil happ _ fun d hd => hch d (List.mem_cons_of_mem _ hd)]
    rfl

private theorem linkList_bounds_eq {T : Target} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} :
    ∀ {ext₀ : List (SigEntry × Nat)} {chunks : List (CompiledChunkGen T ctx exits nX)}
      (hc : checkLinkListGenAux ext₀ chunks = true),
      (linkCompiledListGen ext₀ chunks hc).bounds = chunks.flatMap (·.compiled.bounds)
  | _, [], _ => rfl
  | _, c :: rest, hc => by
    dsimp only [linkCompiledListGen, List.flatMap_cons]
    exact congrArg (c.compiled.bounds ++ ·) (linkList_bounds_eq _)

local macro "arm_tc_chunk" nm:ident extIn:ident extOut:ident fnsExpr:term : command =>
  let fnsId := Lean.mkIdent (nm.getId.appendAfter "_fns")
  let hintsId := Lean.mkIdent (nm.getId.appendAfter "_hints")
  let codeId := Lean.mkIdent (nm.getId.appendAfter "_code")
  let bndsId := Lean.mkIdent (nm.getId.appendAfter "_bnds")
  let dirId := Lean.mkIdent (nm.getId.appendAfter "_dir")
  let bleId := Lean.mkIdent (nm.getId.appendAfter "_ble")
  let abiId := Lean.mkIdent (nm.getId.appendAfter "_abi")
  let litId := Lean.mkIdent (nm.getId.appendAfter "_lit")
  `(
    private def $fnsId : List Fn := $fnsExpr
    private def $hintsId : List armIsa.Hints :=
      by_elab
        let hs := ($fnsId).map fun f => Spill.hints armIsa f []
        return Lean.toExpr hs
    private def $codeId : List Kraken.AArch64.Directive :=
      by_elab
        match compileModuleGenDirectAux lkTcNativeCtx armIsa armIsa.frame.raBytes
            $extIn [] 0 $fnsId $hintsId with
        | .ok p => return Lean.toExpr p.1
        | .error e => throwError s!"arm chunk code failed: {e}"
    private def $bndsId : List (Sym × Nat) :=
      by_elab
        match compileModuleGenDirectAux lkTcNativeCtx armIsa armIsa.frame.raBytes
            $extIn [] 0 $fnsId $hintsId with
        | .ok p => return Lean.toExpr p.2
        | .error e => throwError s!"arm chunk bounds failed: {e}"
    private theorem $dirId :
        compileModuleGenDirectAux lkTcNativeCtx armTarget.toIsa armTarget.frame.raBytes
          $extIn [] 0 $fnsId $hintsId = .ok ($codeId, $bndsId) := by
      show compileModuleGenDirectAux lkTcNativeCtx armIsa armIsa.frame.raBytes
          $extIn [] 0 $fnsId $hintsId = .ok ($codeId, $bndsId)
      t_kernel_rfl
    private theorem $bleId : ∀ p ∈ $bndsId, p.2 ≤ 4096 := by
      intro p hp
      have h : ($bndsId).all (fun q => Nat.ble q.2 4096) = true := by t_kernel_rfl
      exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h p hp)
    private noncomputable def $nm : CompiledChunkGen armTarget lkTcNativeCtx [] 0 :=
      { extCallees := $extIn, fns := $fnsId, hints := $hintsId, maxBound := 4096
        compiled := { fnCode := $codeId, bounds := $bndsId,
                      direct_eq := $dirId, bounds_le := $bleId } }
    private def $extOut : List (SigEntry × Nat) :=
      (($fnsId).zipWith (fun f p => (f.sig, p.2)) $bndsId).reverse ++ $extIn
    private theorem $abiId : abiClean $codeId = true := by t_kernel_rfl
    private theorem $litId : noLitAddrProgRo $codeId = true := by t_kernel_rfl
  )

private def ext0 : List (SigEntry × Nat) := []

arm_tc_chunk c0 ext0 ext1 [lk_is_scalar, lk_obj_tag, lk_ctor_get, lk_expr_data]
arm_tc_chunk c1 ext1 ext2 [lk_inc_n, lk_inc, lk_dec_ref_inline, LkTypeCheckerAccelCommon.lk_dec]
arm_tc_chunk c2 ext2 ext3 [lk_hash_u64, lk_expr_is_ground]
arm_tc_chunk c3 ext3 ext4 [lk_whnf_cache_lookup]
arm_tc_chunk c4 ext4 ext5 [lk_cpp0_accel_hooks_init, lk_cpp0_whnf_cache_put_ground]
arm_tc_chunk c5 ext5 ext6 [tc_test_accel_cb, tc_test_fallback_cb]
arm_tc_chunk c6 ext6 ext7 [lk_cpp0_try_reduce_accel]
arm_tc_chunk c7 ext7 ext8 [lk_cpp0_whnf_core_accel]
arm_tc_chunk c8 ext8 ext9 [tc_init_obj4, tc_init_arena]
arm_tc_chunk c9 ext9 ext10 [tc_run_s1_4]
arm_tc_chunk c10 ext10 ext11 [tc_run_s5_7, lk_tc_accel_native_drv]

private noncomputable def armTcChunks : List (CompiledChunkGen armTarget lkTcNativeCtx [] 0) :=
  [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]

private theorem armTc_linkOk : checkLinkListGenAux [] armTcChunks = true := by
  simp only [armTcChunks, checkLinkListGenAux, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
    ext0, ext1, ext2, ext3, ext4, ext5, ext6, ext7, ext8, ext9, ext10, decide_true, Bool.true_and]

private theorem armTc_fnsEq : lkTcNativeMod.fns = armTcChunks.flatMap (·.fns) := by
  rfl

private theorem armTc_maxBnd :
    armTcChunks.foldl (fun acc c => Nat.max acc c.maxBound) 0 ≤ 4096 := by
  simp only [armTcChunks, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
    List.foldl_cons, List.foldl_nil]
  decide

private noncomputable def armTcCert :
    DirectCertGen armTarget lkTcNativeCtx lkTcNativeMod [] [] 0 4096 :=
  DirectCertGen.mk armTcChunks armTc_linkOk armTc_fnsEq armTc_maxBnd

private def armTcCode : List Kraken.AArch64.Directive :=
  [ c0_code, c1_code, c2_code, c3_code, c4_code, c5_code,
    c6_code, c7_code, c8_code, c9_code, c10_code ].flatten

private theorem armTc_abiClean : abiClean armTcCert.code = true := by
  show abiClean armTcCert.compiled.fnCode = true
  refine linkList_fnCode_all abiClean rfl abiClean_append armTc_linkOk fun c hc => ?_
  dsimp only [armTcChunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0_abi
  · exact c1_abi
  · exact c2_abi
  · exact c3_abi
  · exact c4_abi
  · exact c5_abi
  · exact c6_abi
  · exact c7_abi
  · exact c8_abi
  · exact c9_abi
  · exact c10_abi

private theorem armTc_noLitAddr : noLitAddrProgRo armTcCert.code = true := by
  show noLitAddrProgRo armTcCert.compiled.fnCode = true
  refine linkList_fnCode_all noLitAddrProgRo rfl (fun _ _ => List.all_append)
    armTc_linkOk fun c hc => ?_
  dsimp only [armTcChunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0_lit
  · exact c1_lit
  · exact c2_lit
  · exact c3_lit
  · exact c4_lit
  · exact c5_lit
  · exact c6_lit
  · exact c7_lit
  · exact c8_lit
  · exact c9_lit
  · exact c10_lit

private theorem armTcBounds_len : armTcCert.bounds.length = 22 := by
  have h := congrArg List.length armTcCert.bounds_names
  simp only [List.length_map] at h
  exact h

private theorem armTcBounds_eq :
    armTcCert.bounds =
      [ c0_bnds, c1_bnds, c2_bnds, c3_bnds, c4_bnds, c5_bnds,
        c6_bnds, c7_bnds, c8_bnds, c9_bnds, c10_bnds ].flatten := by
  change (linkCompiledListGen [] armTcChunks armTc_linkOk).bounds = _
  rw [linkList_bounds_eq armTc_linkOk]
  rfl

private theorem armTcCb1_le : (armTcCert.bounds.getD 13 ("", 0)).2 ≤ tcIndBudgetVal := by
  rw [armTcBounds_eq]
  exact Nat.le_of_ble_eq_true (by t_kernel_rfl)

private theorem armTcCb2_le : (armTcCert.bounds.getD 14 ("", 0)).2 ≤ tcIndBudgetVal := by
  rw [armTcBounds_eq]
  exact Nat.le_of_ble_eq_true (by t_kernel_rfl)

private def armTcBuilt (img : RoCodeImage) : Prop :=
  (∃ ablob, assembleArm64RoCodeImage lkTcNativeExports armTcCert.code lkTcNativeMod.rodata =
    .ok (img, ablob)) ∧
  checkRoImgConformsAt img lkTcNativeMod.rodata = true ∧
  checkTcCbOffsetsPos img = true

private def armTcBuildOk : Bool :=
  match assembleArm64RoCodeImage lkTcNativeExports armTcCode lkTcNativeMod.rodata with
  | .ok (img, _) =>
    img.nxValid lkTcNativeExports &&
    checkRoImgConformsAt img lkTcNativeMod.rodata &&
    checkTcCbOffsetsPos img
  | .error _ => false

#guard armTcBuildOk

private def armTcLowerOk : Bool :=
  match Arm64.AsmV2.lowerDirectives lkTcNativeExports armTcCode false false with
  | .ok lm => !lm.blob.bytes.isEmpty
  | .error _ => false

#guard armTcLowerOk

/-! ## 3. Closed AArch64 `Arm64.Native.byteSemRoRel` Realization & End-to-End Theorems -/

theorem arm64_lk_tc_accel_spec {img : RoCodeImage} (hbuilt : armTcBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel lkTcNativeDom "lk_tc_accel_native_drv"
      lkTcNativeAbi lkTcNativePost :=
  lkTcNative_realize_spec arm64Machine rfl arm64LowInitOk armTcCert
    (by unfold maxNativeStack; decide) (by decide) img
    (arm64RoHostOfBuild lkTcNativeExports armTcCert.code lkTcNativeMod.rodata img
      hbuilt.1.choose hbuilt.1.choose_spec)
    (arm64_roHostBuildOk lkTcNativeExports armTcCert.code lkTcNativeMod.rodata img
      hbuilt.1.choose hbuilt.1.choose_spec armTc_noLitAddr)
    (RoImgConformsAt.of_check hbuilt.2.1)
    (fun b ha hf _ ht =>
      arm64_tablesOk_of_roBuild lkTcNativeExports armTcCert.code lkTcNativeMod.rodata img
        hbuilt.1.choose hbuilt.1.choose_spec b ha hf ht)
    armTcBounds_len armTcCb1_le armTcCb2_le hbuilt.2.2

theorem arm64_lk_tc_accel_end_to_end {img : RoCodeImage} (hbuilt : armTcBuilt img)
    {ins : NativeInputs} {obs : NativeObs}
    (hdom : lkTcNativeDom ins = true)
    (hret : img.Returns Arm64.Native.byteSemRoRel "lk_tc_accel_native_drv" lkTcNativeAbi ins obs) :
    obs.rc = expectedTcAccelRc ∧ obs.outs = #[] :=
  lkTcNative_end_to_end_of_spec (arm64_lk_tc_accel_spec hbuilt) hdom hret

theorem arm64_lk_tc_accel_exists_run {img : RoCodeImage} (hbuilt : armTcBuilt img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "lk_tc_accel_native_drv" lkTcNativeAbi #[] obs ∧
      obs.rc = expectedTcAccelRc ∧ obs.outs = #[] :=
  lkTcNative_exists_run_of_spec (arm64_lk_tc_accel_spec hbuilt)

theorem arm64_lk_tc_accel_consistent {img : RoCodeImage} (hbuilt : armTcBuilt img)
    {ins : NativeInputs} {obs₁ obs₂ : NativeObs}
    (hdom : lkTcNativeDom ins = true)
    (h1 : img.Returns Arm64.Native.byteSemRoRel "lk_tc_accel_native_drv" lkTcNativeAbi ins obs₁)
    (h2 : img.Returns Arm64.Native.byteSemRoRel "lk_tc_accel_native_drv" lkTcNativeAbi ins obs₂) :
    obs₁ = obs₂ :=
  lkTcNative_consistent_of_spec (arm64_lk_tc_accel_spec hbuilt) hdom h1 h2

/-! ## 4. Live Mode-V Zero-SFI AArch64 `JitWpA64` Instantiation into `lk_cpp0_whnf_core_accel` -/

/-- **Concrete Zero-SFI, Zero-Fuel AArch64 Mode-V JIT × C++0 TypeChecker Theorem (`<= std3`):**
Instantiates `TypeChecker.Proofs.lk_cpp0_whnf_core_accel_with_jitWpBackend` with the real
`JitWpA64.jitWpA64Backend` (zero SFI checks, zero per-op fuel checks, `Arm64.Native.byteSem`),
universally quantified over ANY caller local context `lctx` (including contradictory
`lctx = [(x, False)]`) and proving EVERY non-null return realizes an `e'` in EXACT
`Env.Spec.LkWhnfRel env e e'` and `Env.Spec.LkDefEqRel env e e'`! -/
theorem arm64_lk_cpp0_whnf_core_accel_with_jitWpA64 (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLookup : Γ.Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTry : Γ.Has "lk_cpp0_try_reduce_accel" (lkCpp0TryReduceAccelSpec Ψ))
    (hPut : Γ.Has "lk_cpp0_whnf_cache_put_ground" lkCpp0WhnfCachePutGroundSpec)
    {ns : LkAccelNames} {env : LkEnv} (lctx : LkLocalCtx)
    {gate : LkExpr → LkExpr → Prop}
    (hpin : LkEnvPinnedForLqb0 ns env)
    (hsound : LkKernelStd3Sound ns env gate)
    {H_in H_cache : LkHeapMap} {P : LkPersistMap}
    {CbMem FbMem : BitVec 64 → BitVec 64 → LkHeapMap → Mem 64 → Prop}
    {rt ctx hooks ePtr cb cbCtx fbCb fbCtx : BitVec 64}
    {es cap len : BitVec 64} {slots : List LkWhnfEntryVal}
    {inHook wpMode useCache : BitVec 32} {hits misses rej : BitVec 64}
    {e : LkExpr} {eHdr : LeanObjHdr}
    {Rc Rwc Rh Re : Mem 64 → Prop} {m m_in : Mem 64}
    (htz : LkTwoZoneInv rt H_in P m_in)
    (hinv : WhnfCacheInv env H_in H_cache P slots)
    (heNe : ePtr ≠ 0#64) (heNs : isTaggedScalar ePtr = false)
    (hreal : e.Realizes H_in P ePtr) (hbv : e.BVarRangeBounded)
    (hjitCb : cb ≠ 0#64 →
      ∀ (rt' ctx' hooks' ePtr' : BitVec 64) (H0 : LkHeapMap) (e0 : LkExpr)
        (wpM' : BitVec 32) (h0 m0 r0 : BitVec 64)
        (F : Mem 64 → Prop) (mS : Mem 64) (Q : Post [i64]),
        lkExprIsGround e0 = true →
        e0.Realizes H0 P ePtr' →
        (lkAccelHooksMem hooks' cb cbCtx 1#32 wpM' h0 m0 r0 ⋆ CbMem rt' ctx' H0 ⋆ F) mS →
        (∀ rawR m',
          ((rawR = 0#64 ∧
            (lkAccelHooksMem hooks' cb cbCtx 1#32 wpM' h0 m0 r0 ⋆ CbMem rt' ctx' H0 ⋆ F) m') ∨
           (rawR ≠ 0#64 ∧ isTaggedScalar rawR = false ∧
            ∃ (prog : Nat) (mod0 : FlatMod0) (inBs : List UInt8) (scrLen fuel : Nat)
              (h : LkExpr) (img : CodeImage) (obs : NativeObs)
              (H_out : LkHeapMap) (rHdr : LeanObjHdr),
              e0 = lkMkRunSafeLqb0WpApp ns prog (encodeBytesU8 inBs) scrLen fuel h ∧
              decodeMod0 prog = some mod0 ∧
              jitWpCompileMod mod0 = .ok img ∧
              gate h (lkMkCallSafeWithinType ns prog (encodeBytesU8 inBs) scrLen fuel) ∧
              img.Returns Arm64.Native.byteSem jitWpEntrySym
                (jitWpAbi inBs.length mod0.outLen scrLen mod0.maxDepth) #[inBs] obs ∧
              LkHeapMono H0 H_out ∧
              (lkAccelHooksMem hooks' cb cbCtx 1#32 wpM' h0 m0 r0 ⋆
                CbMem rt' ctx' H_out ⋆ F) m' ∧
              let res := decodeJitWpOk inBs.length mod0.outLen obs
              (lkMkResOkPairExpr ns res.1 res.2).Realizes H_out P rawR ∧
              lkExprObjDataAt rawR rHdr (lkMkResOkPairExpr ns res.1 res.2).data m')) →
          Q (rawR, ()) m') →
        Ψ cb [i64, i64, i64, i64] [i64] (rt', ctx', ePtr', cbCtx, ()) mS Q (fun _ _ _ _ => False))
    (hfbSound : fbCb ≠ 0#64 → LkFallbackWhnfSound env P Ψ fbCb fbCtx FbMem)
    (hfbMem0 : hooks = 0#64 → fbCb ≠ 0#64 → ∃ F0, (FbMem rt ctx H_in ⋆ F0) m)
    (hfbMemH : hooks ≠ 0#64 → fbCb ≠ 0#64 →
      ∀ mC, CbMem rt ctx H_in mC → ∃ F1, (FbMem rt ctx H_in ⋆ F1) mC)
    (hctx : ctx = 0#64 ∨
      ((cell (t := i32) (ctx + 68#64) useCache ⋆ Rc) m ∧
       (hooks = 0#64 → ∃ err0 Re0, (cell (t := i32) (ctx + 64#64) err0 ⋆ Re0) m) ∧
       (hooks ≠ 0#64 → ∀ mB, (CbMem rt ctx H_in ⋆ Rh) mB →
         ∃ errB ReB, (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB) ∧
       (useCache ≠ 0#32 →
         ∃ synced : Bool,
           lkWhnfCtxSyncAt ctx synced m ∧
           (synced = true →
             lkExprObjDataAt ePtr eHdr e.data m ∧
             cap.toNat = slots.length ∧ slots.length < 2 ^ 64 ∧
             (lkWhnfCacheMem (ctx + 8#64) es cap len ⋆ lkWhnfEntriesMem es slots ⋆ Rwc) m ∧
             (∀ hit, hit ≠ 0#64 → hit = lkWhnfProbeLookup slots (cap - 1#64).toNat ePtr
               (lkHashU64 ePtr &&& (cap - 1#64)).toNat slots.length →
               ∃ (hHdr : LeanObjHdr) (Rinc : Mem 64 → Prop),
                 (LeanObjHdr.bytesRep.atPtr hit hHdr ⋆ Rinc) m ∧
                 (hooks ≠ 0#64 → inHook = 0#32 →
                   ∃ Rinc',
                     (LeanObjHdr.bytesRep.atPtr hit hHdr ⋆
                      lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆ Rinc') m))))))
    (hhooks : hooks = 0#64 ∨
      ((lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆
        CbMem rt ctx H_in ⋆ Rh) m ∧
       (cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
         (LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ Re) m ∧
         (eHdr.tag = 5#8 → lkExprObjDataAt ePtr eHdr e.data m) ∧
         (eHdr.tag = 5#8 → lkDataIsGround e.data = true →
           ∃ (f a : LkExpr) (argPtr : BitVec 64) (aHdr : LeanObjHdr) (Ra : Mem 64 → Prop),
             e = .app f a ∧ argPtr ≠ 0#64 ∧ isTaggedScalar argPtr = false ∧
             (cell64 (ePtr + 16#64) argPtr ⋆ Ra) m ∧
             lkExprObjDataAt argPtr aHdr a.data m))))
    (hputSafe : ∀ (r : BitVec 64) (H_out : LkHeapMap) (e' : LkExpr) (mB : Mem 64),
      ctx ≠ 0#64 → r ≠ 0#64 → isTaggedScalar r = false →
      LkHeapMono H_in H_out → lkExprIsGround e' = true → e'.Realizes H_out P r →
      LkWhnfRel env e e' → LkDefEqRel env e e' →
      (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode (hits + 1#64) misses rej ⋆
        CbMem rt ctx H_out ⋆ Rh) mB →
      (∃ errB ReB, (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB ∧
        (errB ≠ 0#32 →
          lkDecCoreSpec (rt, r, ()) mB
            (fun _ mC =>
              (∃ Fh, (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode
                (hits + 1#64) misses rej ⋆ Fh) mC) ∧
              (∃ H_c slots', WhnfCacheInv env H_in H_c P slots'))
            (fun _ _ _ _ => False)) ∧
        (errB = 0#32 →
          ∃ ucB RcB, (cell (t := i32) (ctx + 68#64) ucB ⋆ RcB) mB ∧
          (ucB ≠ 0#32 →
            lkCpp0WhnfCachePutGroundSpec (ctx + 8#64, ePtr, r, ()) mB
              (fun _ mC =>
                (∃ Fh, (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode
                  (hits + 1#64) misses rej ⋆ Fh) mC) ∧
                (∃ H_c slots', WhnfCacheInv env H_in H_c P slots'))
              (fun _ _ _ _ => False))))) :
    Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_core_accel.body (rt, ctx, hooks, ePtr, fbCb, fbCtx, ()) m
      (fun (r, ()) m' =>
        (r = 0#64 ∨
         ∃ (H_out : LkHeapMap) (e' : LkExpr),
           e'.Realizes H_out P r ∧
           LkWhnfRel env e e' ∧
           LkDefEqRel env e e') ∧
        (hooks ≠ 0#64 → inHook = 0#32 →
          ∃ (h' mi' rj' : BitVec 64) (Fh : Mem 64 → Prop),
            (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode h' mi' rj' ⋆ Fh) m') ∧
        (∃ (H_c : LkHeapMap) (slots' : List LkWhnfEntryVal),
          WhnfCacheInv env H_in H_c P slots'))
      (fun _ _ _ _ => False) :=
  lk_cpp0_whnf_core_accel_with_jitWpBackend ro Γ Ψ hLookup hInc hDec hTry hPut lctx
    hpin hsound jitWpA64Backend htz hinv heNe heNs hreal hbv hjitCb
    hfbSound hfbMem0 hfbMemH hctx hhooks hputSafe

/-- **End-to-End AAPCS64 AArch64 `LK_WHNF_FLAG_DELTA`-Gated `lk_cpp0_whnf_accel` × `JitWpA64`
Instantiation (`<= std3`):**
Instantiates `TypeChecker.ProofsAccelExt.lk_cpp0_whnf_accel_sound_with_jitWpBackend` with the real
`JitWpA64.jitWpA64Backend` (zero SFI checks, zero per-op fuel checks, `Arm64.Native.byteSem`)! -/
theorem arm64_lk_cpp0_whnf_accel_with_jitWpA64 (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSynced : Γ.Has "lk_cpp0_whnf_ctx_is_synced" lkCpp0WhnfCtxIsSyncedSpec)
    (hLookup : Γ.Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTryGated : Γ.Has "lk_cpp0_try_reduce_accel_gated" (lkCpp0TryReduceAccelGatedSpec Ψ))
    (hPutAlloc : Γ.Has "lk_cpp0_whnf_cache_put_ground_alloc" lkCpp0WhnfCachePutGroundAllocSpec)
    {ns : LkAccelNames} {env : LkEnv} (lctx : LkLocalCtx)
    {gate : LkExpr → LkExpr → Prop}
    (hpin : LkEnvPinnedForLqb0 ns env)
    (hsound : LkKernelStd3Sound ns env gate)
    {H_in H_cache : LkHeapMap} {P : LkPersistMap}
    {CbMem FbMem : BitVec 64 → BitVec 64 → LkHeapMap → Mem 64 → Prop}
    {rt ctx hooks ePtr cb cbCtx fbCb fbCtx : BitVec 64}
    {es cap len : BitVec 64} {slots : List LkWhnfEntryVal}
    {inHook wpMode useCache : BitVec 32} {hits misses rej : BitVec 64}
    {e : LkExpr} {eHdr : LeanObjHdr}
    {Rc Rwc Rh Re : Mem 64 → Prop} {m m_in : Mem 64}
    (htz : LkTwoZoneInv rt H_in P m_in)
    (hinv : WhnfCacheInv env H_in H_cache P slots)
    (heNe : ePtr ≠ 0#64) (heNs : isTaggedScalar ePtr = false)
    (hreal : e.Realizes H_in P ePtr) (hbv : e.BVarRangeBounded)
    (hjitCb : cb ≠ 0#64 →
      ∀ (rt' ctx' hooks' ePtr' : BitVec 64) (H0 : LkHeapMap) (e0 : LkExpr)
        (wpM' : BitVec 32) (h0 m0 r0 : BitVec 64)
        (F : Mem 64 → Prop) (mS : Mem 64) (Q : Post [i64]),
        lkExprIsGround e0 = true →
        e0.Realizes H0 P ePtr' →
        (lkAccelHooksMem hooks' cb cbCtx 1#32 wpM' h0 m0 r0 ⋆ CbMem rt' ctx' H0 ⋆ F) mS →
        (∀ rawR m',
          ((rawR = 0#64 ∧
            (lkAccelHooksMem hooks' cb cbCtx 1#32 wpM' h0 m0 r0 ⋆ CbMem rt' ctx' H0 ⋆ F) m') ∨
           (rawR ≠ 0#64 ∧ isTaggedScalar rawR = false ∧
            ∃ (prog : Nat) (mod0 : FlatMod0) (inBs : List UInt8) (scrLen fuel : Nat)
              (h : LkExpr) (img : CodeImage) (obs : NativeObs)
              (H_out : LkHeapMap) (rHdr : LeanObjHdr),
              e0 = lkMkRunSafeLqb0WpApp ns prog (encodeBytesU8 inBs) scrLen fuel h ∧
              decodeMod0 prog = some mod0 ∧
              jitWpCompileMod mod0 = .ok img ∧
              gate h (lkMkCallSafeWithinType ns prog (encodeBytesU8 inBs) scrLen fuel) ∧
              img.Returns Arm64.Native.byteSem jitWpEntrySym
                (jitWpAbi inBs.length mod0.outLen scrLen mod0.maxDepth) #[inBs] obs ∧
              LkHeapMono H0 H_out ∧
              (lkAccelHooksMem hooks' cb cbCtx 1#32 wpM' h0 m0 r0 ⋆
                CbMem rt' ctx' H_out ⋆ F) m' ∧
              let res := decodeJitWpOk inBs.length mod0.outLen obs
              (lkMkResOkPairExpr ns res.1 res.2).Realizes H_out P rawR ∧
              lkExprObjDataAt rawR rHdr (lkMkResOkPairExpr ns res.1 res.2).data m')) →
          Q (rawR, ()) m') →
        Ψ cb [i64, i64, i64, i64] [i64] (rt', ctx', ePtr', cbCtx, ()) mS Q (fun _ _ _ _ => False))
    (hfbSound : fbCb ≠ 0#64 → LkFallbackWhnfSound env P Ψ fbCb fbCtx FbMem)
    (hfbMem0 : hooks = 0#64 → fbCb ≠ 0#64 → ∃ F0, (FbMem rt ctx H_in ⋆ F0) m)
    (hfbMemH : hooks ≠ 0#64 → fbCb ≠ 0#64 →
      ∀ mC, CbMem rt ctx H_in mC → ∃ F1, (FbMem rt ctx H_in ⋆ F1) mC)
    (hctx : ctx = 0#64 ∨
      ((cell (t := i32) (ctx + 68#64) useCache ⋆ Rc) m ∧
       (hooks = 0#64 → ∃ err0 Re0, (cell (t := i32) (ctx + 64#64) err0 ⋆ Re0) m) ∧
       (hooks ≠ 0#64 → ∀ mB, (CbMem rt ctx H_in ⋆ Rh) mB →
         ∃ errB ReB, (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB) ∧
       (useCache ≠ 0#32 →
         ∃ synced : Bool,
           lkWhnfCtxSyncAt ctx synced m ∧
           (synced = true →
             lkExprObjDataAt ePtr eHdr e.data m ∧
             cap.toNat = slots.length ∧ slots.length < 2 ^ 64 ∧
             (lkWhnfCacheMem (ctx + 8#64) es cap len ⋆ lkWhnfEntriesMem es slots ⋆ Rwc) m ∧
             (∀ hit, hit ≠ 0#64 → hit = lkWhnfProbeLookup slots (cap - 1#64).toNat ePtr
               (lkHashU64 ePtr &&& (cap - 1#64)).toNat slots.length →
               ∃ (hHdr : LeanObjHdr) (Rinc : Mem 64 → Prop),
                 (LeanObjHdr.bytesRep.atPtr hit hHdr ⋆ Rinc) m ∧
                 (hooks ≠ 0#64 → inHook = 0#32 →
                   ∃ Rinc',
                     (LeanObjHdr.bytesRep.atPtr hit hHdr ⋆
                      lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆ Rinc') m))))))
    (hhooks : hooks = 0#64 ∨
      ((lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆
        CbMem rt ctx H_in ⋆ Rh) m ∧
       (cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
         (LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ Re) m ∧
         (eHdr.tag = 5#8 → lkExprObjDataAt ePtr eHdr e.data m) ∧
         (eHdr.tag = 5#8 → lkDataIsGround e.data = true →
           ∃ (f a : LkExpr) (argPtr : BitVec 64) (aHdr : LeanObjHdr) (Ra : Mem 64 → Prop),
             e = .app f a ∧ argPtr ≠ 0#64 ∧ isTaggedScalar argPtr = false ∧
             (cell64 (ePtr + 16#64) argPtr ⋆ Ra) m ∧
             lkExprObjDataAt argPtr aHdr a.data m))))
    (hputSafe : ∀ (r : BitVec 64) (H_out : LkHeapMap) (e' : LkExpr) (mB : Mem 64),
      ctx ≠ 0#64 → r ≠ 0#64 → isTaggedScalar r = false →
      LkHeapMono H_in H_out → lkExprIsGround e' = true → e'.Realizes H_out P r →
      LkWhnfRel env e e' → LkDefEqRel env e e' →
      (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode (hits + 1#64) misses rej ⋆
        CbMem rt ctx H_out ⋆ Rh) mB →
      (∃ errB ReB, (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB ∧
        (errB ≠ 0#32 →
          lkDecCoreSpec (rt, r, ()) mB
            (fun _ mC =>
              (∃ Fh, (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode
                (hits + 1#64) misses rej ⋆ Fh) mC) ∧
              (∃ H_c slots', WhnfCacheInv env H_in H_c P slots'))
            (fun _ _ _ _ => False)) ∧
        (errB = 0#32 →
          ∃ ucB RcB, (cell (t := i32) (ctx + 68#64) ucB ⋆ RcB) mB ∧
          (ucB ≠ 0#32 →
            lkCpp0WhnfCachePutGroundAllocSpec (rt, ctx + 8#64, ePtr, r, ()) mB
              (fun _ mC =>
                (∃ Fh, (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode
                  (hits + 1#64) misses rej ⋆ Fh) mC) ∧
                (∃ H_c slots', WhnfCacheInv env H_in H_c P slots'))
              (fun _ _ _ _ => False))))) :
    Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_accel.body (rt, ctx, hooks, ePtr, fbCb, fbCtx, ()) m
      (fun (r, ()) m' =>
        (r = 0#64 ∨
         ∃ (H_out : LkHeapMap) (e' : LkExpr),
           e'.Realizes H_out P r ∧
           LkWhnfRel env e e' ∧
           LkDefEqRel env e e') ∧
        (hooks ≠ 0#64 → inHook = 0#32 →
          ∃ (h' mi' rj' : BitVec 64) (Fh : Mem 64 → Prop),
            (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode h' mi' rj' ⋆ Fh) m') ∧
        (∃ (H_c : LkHeapMap) (slots' : List LkWhnfEntryVal),
          WhnfCacheInv env H_in H_c P slots'))
      (fun _ _ _ _ => False) :=
  lk_cpp0_whnf_accel_sound_with_jitWpBackend ro Γ Ψ hSynced hLookup hInc hDec hTryGated hPutAlloc
    lctx hpin hsound jitWpA64Backend htz hinv heNe heNs hreal hbv hjitCb
    hfbSound hfbMem0 hfbMemH hctx hhooks hputSafe

/-! ## 5. `<= std3` Axiom Hygiene Verification -/

private theorem arm64_lk_tc_accel_std3_bundle : True := by
  let _ := @armTc_abiClean
  let _ := @arm64_lk_tc_accel_spec
  let _ := @arm64_lk_tc_accel_end_to_end
  let _ := @arm64_lk_tc_accel_exists_run
  let _ := @arm64_lk_tc_accel_consistent
  let _ := @arm64_lk_cpp0_whnf_core_accel_with_jitWpA64
  let _ := @arm64_lk_cpp0_whnf_accel_with_jitWpA64
  trivial

#assert_std3 arm64_lk_tc_accel_std3_bundle

end LeanQbeTest.T.LkTypeCheckerAccelArm64Test
