/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Fn3RealFnPtrDualCommon
import LeanQbe.T.Arm64.Native.RealizeRo
import LeanQbe.T.Arm64.Native.CtCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.Spill
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.Native.ByteSemRo
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbeTest.T.Fn3RealFnPtrDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Phase `FN-3` End-to-End AArch64 C++0 Real 8-Byte FnPtr + `.data.rel.ro` Realization Suite

Strictly arch-isolated leaf test (`0` Amd64/X64 imports, private imports only, `<= std3`) certifying
`fn3_module` and `fn3ct_module` from `Fn3RealFnPtrDualCommon` onto `Arm64.Native.byteSemRoRel`,
ELF64 `.data.rel.ro` (`R_AARCH64_ABS64`) object emission + `readelf` verification, and
`Arm64.Native.ctCheckProgInd` + `arm64_byteSem_constantTime_of_ctCheckInd_prefix`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Fn3RealFnPtrArm64Test

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbeTest.T.Fn3RealFnPtrDualCommon

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` X64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "Fn3RealFnPtrArm64Test"
end

/-! ## 2. Unified `DirectCertGen` Compilation & AArch64 `RoCodeImage` Realization -/

private def armFn3Hints : List armIsa.Hints :=
  by_elab
    let hs := fn3_module.fns.map fun f => Spill.hints armIsa f []
    return Lean.toExpr hs

private def armFn3Raw : List Kraken.AArch64.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleGenDirectAux fn3Ctx armIsa armIsa.frame.raBytes [] [] 0
        fn3_module.fns armFn3Hints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "armFn3Raw compile failed: {e}"

private def armFn3Code : List Kraken.AArch64.Directive := armFn3Raw.1
private def armFn3Bounds : List (Sym × Nat) := armFn3Raw.2

private def armFn3Cert : DirectCertGen armTarget fn3Ctx fn3_module [] [] 0 2048 :=
  mkFn3Cert armTarget armFn3Hints armFn3Code armFn3Bounds (by t_kernel_rfl) (by t_kernel_rfl)

private theorem armFn3Cert_code_eq : armFn3Cert.code = armFn3Code :=
  List.append_nil _

private theorem armFn3Cert_bounds_eq : armFn3Cert.bounds = armFn3Bounds :=
  List.append_nil _

private theorem armFn3_abiClean : abiClean armFn3Cert.code = true := by
  rw [armFn3Cert_code_eq]; t_kernel_rfl

private theorem armFn3_noLitAddr : noLitAddrProgRo armFn3Cert.code = true := by
  rw [armFn3Cert_code_eq]; t_kernel_rfl

private theorem armFn3Bounds_len : armFn3Bounds.length = 3 := by t_kernel_rfl

private theorem armPreCalleeBounds_le :
    (armFn3Bounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true := by
  t_kernel_rfl

private def armFn3Built (img : RoCodeImage) : Prop :=
  (∃ ablob, assembleArm64RoCodeImage fn3Exports armFn3Cert.code fn3_module.rodata =
    .ok (img, ablob)) ∧
  checkRoImgConformsAt img fn3_module.rodata = true

private def armFn3BuildOk : Bool :=
  match assembleArm64RoCodeImage fn3Exports armFn3Code fn3_module.rodata with
  | .ok (img, _) => fn3ImgOk img
  | .error _ => false

#guard armFn3BuildOk

private noncomputable def armFn3Realization {img : RoCodeImage} (hbuilt : armFn3Built img) :
    RealizationRoAt Arm64.Native.byteSemRoRel fn3_module (fn3Env armFn3Bounds)
      (stratifiedCodeSpec fn3_module (fn3Env armFn3Bounds) indBudgetVal armFn3Cert.bounds) :=
  Arm64.Native.realizeGenStratified fn3_module (fn3Env armFn3Bounds) armFn3Cert
    (by unfold maxNativeStack; decide) (by decide) (by decide)
    fn3Exports img hbuilt.1.choose hbuilt.1.choose_spec
    (RoImgConformsAt.of_check hbuilt.2)
    armFn3_abiClean armFn3_noLitAddr
    (fn3_realization_hfns armFn3Cert_bounds_eq)
    (fn3_realization_hfnBody armFn3Bounds_len armFn3Cert_bounds_eq)

theorem arm64_fn3_cpp0_byteSemRoRel_spec {img : RoCodeImage} (hbuilt : armFn3Built img) :
    img.Spec Arm64.Native.byteSemRoRel indDom "dispatch_ind" indAbi indPost :=
  fn3_cpp0_byteSemRoRel_spec_of (armFn3Realization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    armFn3Bounds_len armPreCalleeBounds_le armFn3Cert_bounds_eq

theorem arm64_fn3_cpp0_returns_03 {img : RoCodeImage} (hbuilt : armFn3Built img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x03]] obs ∧
      obs.rc = 25#64 ∧ obs.outs = #[] :=
  fn3_cpp0_returns_03_of (armFn3Realization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    armFn3Bounds_len armPreCalleeBounds_le armFn3Cert_bounds_eq

theorem arm64_fn3_cpp0_returns_0a {img : RoCodeImage} (hbuilt : armFn3Built img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x0a]] obs ∧
      obs.rc = 39#64 ∧ obs.outs = #[] :=
  fn3_cpp0_returns_0a_of (armFn3Realization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    armFn3Bounds_len armPreCalleeBounds_le armFn3Cert_bounds_eq

/-! ## 3. ELF64 `.data.rel.ro` (`R_AARCH64_ABS64`) Emission & `readelf` Verification -/

private def armFn3ElfInput? : Except String Elf64Input := do
  let lm ← Arm64.AsmV2.lowerDirectives fn3Exports armFn3Code false false
  mkElf64InputPartitionedRodata .aarch64 lm.blob.bytes 16 lm.blob.codeEnd lm.labels lm.relocs
    fn3_module.rodata [{ name := "$x", textOff := 0 }] none

private def armFn3ElfPropsOk : Bool :=
  fn3ElfPropsOk .aarch64 .aarch64Abs64 armFn3ElfInput?

#guard armFn3ElfPropsOk

theorem arm64_fn3_elf64_dataRelRo_props :
    let pureDefs := fn3_module.rodata.filter (!·.hasRelocs)
    let relRoDefs := fn3_module.rodata.filter (·.hasRelocs)
    pureDefs.length = 1 ∧
    relRoDefs.length = 1 ∧
    (match packRodataImage pureDefs, packRodataImage relRoDefs with
     | .ok pRo, .ok pRel =>
       pRo.bytes.size == 8 &&
       pRel.bytes.size == 24 &&
       (pRel.relocs.map (fun r => (r.offset, r.target, r.addend)) ==
         [(0, "add7", 0), (8, "add3", 0), (16, "k_tag_val", 0)])
     | _, _ => false) = true :=
  fn3_elf64_dataRelRo_props

#eval verifyFn3ElfReadelfOnly armFn3ElfInput? "fn3_arm64.o" "R_AARCH64_ABS64"

/-! ## 4. Native AArch64 Constant-Time `ctCheckProgInd` on Compiled C++0 Indirect Call (`BLR`) -/

private def armCtHints : List armIsa.Hints :=
  by_elab
    let hs := fn3ct_module.fns.map fun f => Spill.hints armIsa f []
    return Lean.toExpr hs

private def armCtCode : List Kraken.AArch64.Directive :=
  by_elab
    match compileModuleGenDirectAux ctCtx armIsa armIsa.frame.raBytes [] [] 0
        fn3ct_module.fns armCtHints with
    | .ok p => return Lean.toExpr p.1
    | .error e => throwError "armCtCode compile failed: {e}"

private noncomputable def entrySecX0PubX1 : CtEnv :=
  { gpr := fun | .X0 => .sec | .X1 => .pub | .X30 => .retAddr | _ => .pub
    sp := .spRel 0
    flags := .sec
    slots := [] }

private noncomputable def entrySecAllCallee : CtEnv :=
  { gpr := fun
      | .X19 | .X20 | .X21 | .X22 | .X23 | .X24 | .X25 | .X26 | .X27 | .X28 | .X29 => .pub
      | .X30 => .retAddr
      | _ => .sec
    sp := .spRel 0
    flags := .sec
    slots := [] }

private noncomputable def entrySecX0SecX1 : CtEnv :=
  { gpr := fun | .X0 => .sec | .X1 => .sec | .X30 => .retAddr | _ => .pub
    sp := .spRel 0
    flags := .sec
    slots := [] }

private noncomputable def ctCalleeSpecArm64 : CtFnSpec :=
  { name := "ct_callee", entryEnv := entrySecAllCallee, postEnv := CtEnv.aapcsPostEnv,
    inv := [], frameBound := 16, indTargets := [] }

private noncomputable def ctCallerSpecArm64 : CtFnSpec :=
  { name := "ct_caller", entryEnv := entrySecX0PubX1, postEnv := CtEnv.aapcsPostEnv,
    inv := [], frameBound := 64, indTargets := ["ct_callee"] }

private noncomputable def ctCallerSecSpecArm64 : CtFnSpec :=
  { ctCallerSpecArm64 with entryEnv := entrySecX0SecX1 }

private noncomputable def armFn3CtCheckRes : Bool :=
  ctCheckProgInd [] [ctCalleeSpecArm64, ctCallerSpecArm64] armCtCode

private noncomputable def armFn3CtSecRejectRes : Bool :=
  ctCheckProgInd [] [ctCalleeSpecArm64, ctCallerSecSpecArm64] armCtCode

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check armCtImg := armCtCode exports ["ct_callee", "ct_caller"]

private theorem armCtCode_noLitAddr : noLitAddrProg armCtCode = true := by
  t_kernel_rfl

private theorem armCtImg_ok : ImageOk armCtImg.image ["ct_callee", "ct_caller"] :=
  ImageOk.of_checkValidNat (LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_validNat armCtImg.core)

private theorem armCtImg_caller_entry :
    ∃ off, armCtImg.image.entry? "ct_caller" = some off ∧ off < armCtImg.image.text.size :=
  armCtImg_ok.entry_ok "ct_caller" (by decide)

theorem arm64_fn3_ct_blr_accepted : armFn3CtCheckRes = true := by
  unfold armFn3CtCheckRes; t_kernel_rfl

theorem arm64_fn3_ct_sec_blr_rejected : armFn3CtSecRejectRes = false := by
  unfold armFn3CtSecRejectRes; t_kernel_rfl

theorem arm64_fn3_ct_caller_byteSem_ct
    {baseAddr ra : Int64} (hfit : baseAddr.toUInt64.toNat + armCtImg.image.text.size < 2 ^ 64)
    (hraOut : RaOutsideImage baseAddr armCtImg.image.text.size ra)
    {sp₀ : BitVec 64} {off : Nat} (hent : armCtImg.image.entry? "ct_caller" = some off)
    {s₁ s₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow : CtLowEq sp₀ [] ra ctCallerSpecArm64.entryEnv s₁ s₂)
    (hsteps₁ : StepsCTInd arm64CtCheckCfg arm64CtCheckOps armCtImg.image baseAddr
      (LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf armCtImg.core baseAddr) armCtCode []
      [ctCalleeSpecArm64, ctCallerSpecArm64] ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT armCtImg.image baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ := by
  have hprog := LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf_prog armCtImg.core baseAddr
  have hload := armCtImg.loaded baseAddr hfit
  have hpref : armCtCode <+:
      (LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf armCtImg.core baseAddr).prog :=
    ⟨armCtImg.poolTail, hprog.symm⟩
  have hno : noLitAddrProg
      (LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf armCtImg.core baseAddr).prog = true :=
    noLitAddrProg_imageHostOf armCtImg.core armCtCode_noLitAddr baseAddr
  exact arm64_byteSem_constantTime_of_ctCheckInd_prefix (scrBufs := [])
    hpref hload armCtImg_ok.size_lt hno hraOut (fun _ hi => nomatch hi)
    arm64_fn3_ct_blr_accepted
    (List.mem_cons_of_mem _ List.mem_cons_self) hent hlow hsteps₁ hsteps₂

#assert_std3 arm64_fn3_cpp0_byteSemRoRel_spec
#assert_std3 arm64_fn3_cpp0_returns_03
#assert_std3 arm64_fn3_cpp0_returns_0a
#assert_std3 arm64_fn3_elf64_dataRelRo_props
#assert_std3 armCtImg_caller_entry
#assert_std3 arm64_fn3_ct_blr_accepted
#assert_std3 arm64_fn3_ct_sec_blr_rejected
#assert_std3 arm64_fn3_ct_caller_byteSem_ct

end LeanQbeTest.T.Fn3RealFnPtrArm64Test
