/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.LkTypeCheckerAccelCommon
import LeanQbe.T.Amd64.Native.RealizeRo
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Spill
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Native.ByteSemRo
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
meta import LeanQbeTest.T.LkTypeCheckerAccelCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End SysV x86-64 `byteSemRoRel` Realization for C++0 `TypeChecker/AccelHook`

Strictly arch-isolated leaf test (`0` Arm64 / `Kraken.AArch64` imports, `0` `public import`,
`<= std3`, `0` `@[extern]`):
1. Compile-time arch-isolation guard (`checkEnvNoArmOrVll`).
2. Multi-chunk `DirectCertGen x64Target` compilation of the closed 22-function real 8-byte fnptr
   C++0 module `lkTcNativeMod` (unchanged `Runtime`/`Env` primitives + `TypeChecker/AccelHook` +
   real 8-byte callback targets + 7-scenario driver `lk_tc_accel_native_drv`).
3. Closed x86-64 `Amd64.Native.byteSemRoRel` realization (`x64_lk_tc_accel_spec`,
   `x64_lk_tc_accel_end_to_end`, `x64_lk_tc_accel_exists_run`, `x64_lk_tc_accel_consistent`)
   certifying `obs.rc = 0x12117F#64` across all 7 scenarios with `#assert_std3` hygiene!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkTypeCheckerAccelX64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbeTest.T.LkTypeCheckerAccelCommon

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` Arm64 / Vll Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "LkTypeCheckerAccelX64Test"
end

/-! ## 2. Chunked `DirectCertGen` Compilation & x86-64 `RoCodeImage` Assembly -/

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

local macro "x64_tc_chunk" nm:ident extIn:ident extOut:ident fnsExpr:term : command =>
  let fnsId := Lean.mkIdent (nm.getId.appendAfter "_fns")
  let hintsId := Lean.mkIdent (nm.getId.appendAfter "_hints")
  let codeId := Lean.mkIdent (nm.getId.appendAfter "_code")
  let bndsId := Lean.mkIdent (nm.getId.appendAfter "_bnds")
  let dirId := Lean.mkIdent (nm.getId.appendAfter "_dir")
  let bleId := Lean.mkIdent (nm.getId.appendAfter "_ble")
  let abiId := Lean.mkIdent (nm.getId.appendAfter "_abi")
  let relId := Lean.mkIdent (nm.getId.appendAfter "_rel")
  `(
    private def $fnsId : List Fn := $fnsExpr
    private def $hintsId : List x64Isa.Hints :=
      by_elab
        let hs := ($fnsId).map fun f => Spill.hints x64Isa f []
        return Lean.toExpr hs
    private def $codeId : List _root_.Directive :=
      by_elab
        match compileModuleGenDirectAux lkTcNativeCtx x64Isa x64Isa.frame.raBytes
            $extIn [] 0 $fnsId $hintsId with
        | .ok p => return Lean.toExpr p.1
        | .error e => throwError s!"x64 chunk code failed: {e}"
    private def $bndsId : List (Sym × Nat) :=
      by_elab
        match compileModuleGenDirectAux lkTcNativeCtx x64Isa x64Isa.frame.raBytes
            $extIn [] 0 $fnsId $hintsId with
        | .ok p => return Lean.toExpr p.2
        | .error e => throwError s!"x64 chunk bounds failed: {e}"
    private theorem $dirId :
        compileModuleGenDirectAux lkTcNativeCtx x64Target.toIsa x64Target.frame.raBytes
          $extIn [] 0 $fnsId $hintsId = .ok ($codeId, $bndsId) := by
      show compileModuleGenDirectAux lkTcNativeCtx x64Isa x64Isa.frame.raBytes
          $extIn [] 0 $fnsId $hintsId = .ok ($codeId, $bndsId)
      t_kernel_rfl
    private theorem $bleId : ∀ p ∈ $bndsId, p.2 ≤ 4096 := by
      intro p hp
      have h : ($bndsId).all (fun q => Nat.ble q.2 4096) = true := by t_kernel_rfl
      exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h p hp)
    private noncomputable def $nm : CompiledChunkGen x64Target lkTcNativeCtx [] 0 :=
      { extCallees := $extIn, fns := $fnsId, hints := $hintsId, maxBound := 4096
        compiled := { fnCode := $codeId, bounds := $bndsId,
                      direct_eq := $dirId, bounds_le := $bleId } }
    private def $extOut : List (SigEntry × Nat) :=
      (($fnsId).zipWith (fun f p => (f.sig, p.2)) $bndsId).reverse ++ $extIn
    private theorem $abiId : abiClean $codeId = true := by t_kernel_rfl
    private theorem $relId : noBareRelLabelProg $codeId = true := by t_kernel_rfl
  )

private def ext0 : List (SigEntry × Nat) := []

x64_tc_chunk c0 ext0 ext1 [lk_is_scalar, lk_obj_tag, lk_ctor_get, lk_expr_data]
x64_tc_chunk c1 ext1 ext2 [lk_inc_n, lk_inc, lk_dec_ref_inline, LkTypeCheckerAccelCommon.lk_dec]
x64_tc_chunk c2 ext2 ext3 [lk_hash_u64, lk_expr_is_ground]
x64_tc_chunk c3 ext3 ext4 [lk_whnf_cache_lookup]
x64_tc_chunk c4 ext4 ext5 [lk_cpp0_accel_hooks_init, lk_cpp0_whnf_cache_put_ground]
x64_tc_chunk c5 ext5 ext6 [tc_test_accel_cb, tc_test_fallback_cb]
x64_tc_chunk c6 ext6 ext7 [lk_cpp0_try_reduce_accel]
x64_tc_chunk c7 ext7 ext8 [lk_cpp0_whnf_core_accel]
x64_tc_chunk c8 ext8 ext9 [tc_init_obj4, tc_init_arena]
x64_tc_chunk c9 ext9 ext10 [tc_run_s1_4]
x64_tc_chunk c10 ext10 ext11 [tc_run_s5_7, lk_tc_accel_native_drv]

private noncomputable def x64TcChunks : List (CompiledChunkGen x64Target lkTcNativeCtx [] 0) :=
  [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]

private theorem x64Tc_linkOk : checkLinkListGenAux [] x64TcChunks = true := by
  simp only [x64TcChunks, checkLinkListGenAux, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
    ext0, ext1, ext2, ext3, ext4, ext5, ext6, ext7, ext8, ext9, ext10, decide_true, Bool.true_and]

private theorem x64Tc_fnsEq : lkTcNativeMod.fns = x64TcChunks.flatMap (·.fns) := by
  rfl

private theorem x64Tc_maxBnd :
    x64TcChunks.foldl (fun acc c => Nat.max acc c.maxBound) 0 ≤ 4096 := by
  simp only [x64TcChunks, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
    List.foldl_cons, List.foldl_nil]
  decide

private noncomputable def x64TcCert :
    DirectCertGen x64Target lkTcNativeCtx lkTcNativeMod [] [] 0 4096 :=
  DirectCertGen.mk x64TcChunks x64Tc_linkOk x64Tc_fnsEq x64Tc_maxBnd

private def x64TcCode : List _root_.Directive :=
  [ c0_code, c1_code, c2_code, c3_code, c4_code, c5_code,
    c6_code, c7_code, c8_code, c9_code, c10_code ].flatten

private theorem x64Tc_abiClean : abiClean x64TcCert.code = true := by
  show abiClean x64TcCert.compiled.fnCode = true
  refine linkList_fnCode_all abiClean rfl abiClean_append x64Tc_linkOk fun c hc => ?_
  dsimp only [x64TcChunks] at hc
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

private theorem x64Tc_noBareRel : noBareRelLabelProg x64TcCert.code = true := by
  show noBareRelLabelProg x64TcCert.compiled.fnCode = true
  refine linkList_fnCode_all noBareRelLabelProg rfl noBareRelLabelProg_append
    x64Tc_linkOk fun c hc => ?_
  dsimp only [x64TcChunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0_rel
  · exact c1_rel
  · exact c2_rel
  · exact c3_rel
  · exact c4_rel
  · exact c5_rel
  · exact c6_rel
  · exact c7_rel
  · exact c8_rel
  · exact c9_rel
  · exact c10_rel

private theorem x64TcBounds_len : x64TcCert.bounds.length = 22 := by
  have h := congrArg List.length x64TcCert.bounds_names
  simp only [List.length_map] at h
  exact h

private theorem x64TcBounds_eq :
    x64TcCert.bounds =
      [ c0_bnds, c1_bnds, c2_bnds, c3_bnds, c4_bnds, c5_bnds,
        c6_bnds, c7_bnds, c8_bnds, c9_bnds, c10_bnds ].flatten := by
  change (linkCompiledListGen [] x64TcChunks x64Tc_linkOk).bounds = _
  rw [linkList_bounds_eq x64Tc_linkOk]
  rfl

private theorem x64TcCb1_le : (x64TcCert.bounds.getD 13 ("", 0)).2 ≤ tcIndBudgetVal := by
  rw [x64TcBounds_eq]
  exact Nat.le_of_ble_eq_true (by t_kernel_rfl)

private theorem x64TcCb2_le : (x64TcCert.bounds.getD 14 ("", 0)).2 ≤ tcIndBudgetVal := by
  rw [x64TcBounds_eq]
  exact Nat.le_of_ble_eq_true (by t_kernel_rfl)

private def x64TcBuilt (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} lkTcNativeExports x64TcCert.code lkTcNativeMod.rodata = .ok img ∧
  checkRoImgConformsAt img lkTcNativeMod.rodata = true ∧
  checkTcCbOffsetsPos img = true

private def x64TcBuildOk : Bool :=
  match assembleX64RoCodeImage {} lkTcNativeExports x64TcCode lkTcNativeMod.rodata with
  | .ok img =>
    img.nxValid lkTcNativeExports &&
    checkRoImgConformsAt img lkTcNativeMod.rodata &&
    checkTcCbOffsetsPos img
  | .error _ => false

#guard x64TcBuildOk

private def x64TcLowerOk : Bool :=
  match Amd64.AsmV2.lowerDirectives lkTcNativeExports x64TcCode false false with
  | .ok lm => !lm.bytes.isEmpty
  | .error _ => false

#guard x64TcLowerOk

/-! ## 3. Closed SysV x86-64 `Amd64.Native.byteSemRoRel` Realization & End-to-End Theorems -/

theorem x64_lk_tc_accel_spec {img : RoCodeImage} (hbuilt : x64TcBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel lkTcNativeDom "lk_tc_accel_native_drv"
      lkTcNativeAbi lkTcNativePost :=
  lkTcNative_realize_spec x64Machine rfl x64LowInitOk x64TcCert
    (by unfold maxNativeStack; decide) (by decide) img
    (x64RoHostOfBuild {} lkTcNativeExports x64TcCert.code lkTcNativeMod.rodata img hbuilt.1)
    (x64_roHostBuildOk {} lkTcNativeExports x64TcCert.code lkTcNativeMod.rodata img hbuilt.1
      x64Tc_noBareRel)
    (RoImgConformsAt.of_check hbuilt.2.1)
    (fun b _ hf _ ht =>
      x64_tablesOk_of_roBuild lkTcNativeExports x64TcCert.code lkTcNativeMod.rodata img hbuilt.1
        b hf ht (fun _ h => nomatch h))
    x64TcBounds_len x64TcCb1_le x64TcCb2_le hbuilt.2.2

theorem x64_lk_tc_accel_end_to_end {img : RoCodeImage} (hbuilt : x64TcBuilt img)
    {ins : NativeInputs} {obs : NativeObs}
    (hdom : lkTcNativeDom ins = true)
    (hret : img.Returns Amd64.Native.byteSemRoRel "lk_tc_accel_native_drv" lkTcNativeAbi ins obs) :
    obs.rc = expectedTcAccelRc ∧ obs.outs = #[] :=
  lkTcNative_end_to_end_of_spec (x64_lk_tc_accel_spec hbuilt) hdom hret

theorem x64_lk_tc_accel_exists_run {img : RoCodeImage} (hbuilt : x64TcBuilt img) :
    ∃ obs, img.Returns Amd64.Native.byteSemRoRel "lk_tc_accel_native_drv" lkTcNativeAbi #[] obs ∧
      obs.rc = expectedTcAccelRc ∧ obs.outs = #[] :=
  lkTcNative_exists_run_of_spec (x64_lk_tc_accel_spec hbuilt)

theorem x64_lk_tc_accel_consistent {img : RoCodeImage} (hbuilt : x64TcBuilt img)
    {ins : NativeInputs} {obs₁ obs₂ : NativeObs}
    (hdom : lkTcNativeDom ins = true)
    (h1 : img.Returns Amd64.Native.byteSemRoRel "lk_tc_accel_native_drv" lkTcNativeAbi ins obs₁)
    (h2 : img.Returns Amd64.Native.byteSemRoRel "lk_tc_accel_native_drv" lkTcNativeAbi ins obs₂) :
    obs₁ = obs₂ :=
  lkTcNative_consistent_of_spec (x64_lk_tc_accel_spec hbuilt) hdom h1 h2

/-! ## 4. `<= std3` Axiom Hygiene Verification -/

private theorem x64_lk_tc_accel_std3_bundle : True := by
  let _ := @x64_lk_tc_accel_spec
  let _ := @x64_lk_tc_accel_end_to_end
  let _ := @x64_lk_tc_accel_exists_run
  let _ := @x64_lk_tc_accel_consistent
  trivial

#assert_std3 x64_lk_tc_accel_std3_bundle

end LeanQbeTest.T.LkTypeCheckerAccelX64Test
