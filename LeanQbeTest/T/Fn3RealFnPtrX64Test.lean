/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Fn3RealFnPtrDualCommon
import LeanQbe.T.Amd64.Native.RealizeRo
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.Spill
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Native.ByteSemRo
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbeTest.T.Fn3RealFnPtrDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Phase `FN-3` End-to-End x86-64 C++0 Real 8-Byte FnPtr + `.data.rel.ro` Realization Suite

Strictly arch-isolated leaf test (`0` Arm64 imports, private imports only, `<= std3`) certifying
`fn3_module` and `fn3ct_module` from `Fn3RealFnPtrDualCommon` onto `Amd64.Native.byteSemRoRel`,
ELF64 `.data.rel.ro` (`R_X86_64_64`) object emission + dynamic `-no-pie`/`-pie` link & execution,
and `Amd64.Native.ctCheckProgInd` + `x64_byteSem_constantTime_of_ctCheckInd_prefix`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Fn3RealFnPtrX64Test

open Kraken.X64
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbeTest.T.Fn3RealFnPtrDualCommon

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` Arm64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "Fn3RealFnPtrX64Test"
end

/-! ## 2. Unified `DirectCertGen` Compilation & x86-64 `RoCodeImage` Realization -/

private def x64Fn3Hints : List x64Isa.Hints :=
  by_elab
    let hs := fn3_module.fns.map fun f => Spill.hints x64Isa f []
    return Lean.toExpr hs

private def x64Fn3Raw : List Kraken.X64.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleGenDirectAux fn3Ctx x64Isa x64Isa.frame.raBytes [] [] 0
        fn3_module.fns x64Fn3Hints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "x64Fn3Raw compile failed: {e}"

private def x64Fn3Code : List Kraken.X64.Directive := x64Fn3Raw.1
private def x64Fn3Bounds : List (Sym × Nat) := x64Fn3Raw.2

private def x64Fn3Cert : DirectCertGen x64Target fn3Ctx fn3_module [] [] 0 2048 :=
  mkFn3Cert x64Target x64Fn3Hints x64Fn3Code x64Fn3Bounds (by t_kernel_rfl) (by t_kernel_rfl)

private theorem x64Fn3Cert_code_eq : x64Fn3Cert.code = x64Fn3Code :=
  List.append_nil _

private theorem x64Fn3Cert_bounds_eq : x64Fn3Cert.bounds = x64Fn3Bounds :=
  List.append_nil _

private theorem x64Fn3_abiClean : abiClean x64Fn3Cert.code = true := by
  rw [x64Fn3Cert_code_eq]; t_kernel_rfl

private theorem x64Fn3_noBareRel : noBareRelLabelProg x64Fn3Cert.code = true := by
  rw [x64Fn3Cert_code_eq]; t_kernel_rfl

private theorem x64Fn3Bounds_len : x64Fn3Bounds.length = 3 := by t_kernel_rfl

private theorem x64PreCalleeBounds_le :
    (x64Fn3Bounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true := by
  t_kernel_rfl

private def x64Fn3Built (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} fn3Exports x64Fn3Cert.code fn3_module.rodata = .ok img ∧
  checkRoImgConformsAt img fn3_module.rodata = true

private def x64Fn3BuildOk : Bool :=
  match assembleX64RoCodeImage {} fn3Exports x64Fn3Code fn3_module.rodata with
  | .ok img => fn3ImgOk img
  | .error _ => false

#guard x64Fn3BuildOk

private def x64Fn3Realization {img : RoCodeImage} (hbuilt : x64Fn3Built img) :
    RealizationRoAt Amd64.Native.byteSemRoRel fn3_module (fn3Env x64Fn3Bounds)
      (stratifiedCodeSpec fn3_module (fn3Env x64Fn3Bounds) indBudgetVal x64Fn3Cert.bounds) :=
  Amd64.Native.realizeGenStratified fn3_module (fn3Env x64Fn3Bounds) x64Fn3Cert
    (by unfold maxNativeStack; decide) (by decide) (by decide)
    fn3Exports img hbuilt.1 (RoImgConformsAt.of_check hbuilt.2)
    x64Fn3_abiClean x64Fn3_noBareRel (fun _ h => nomatch h)
    (fn3_realization_hfns x64Fn3Cert_bounds_eq)
    (fn3_realization_hfnBody x64Fn3Bounds_len x64Fn3Cert_bounds_eq)

theorem x64_fn3_cpp0_byteSemRoRel_spec {img : RoCodeImage} (hbuilt : x64Fn3Built img) :
    img.Spec Amd64.Native.byteSemRoRel indDom "dispatch_ind" indAbi indPost :=
  fn3_cpp0_byteSemRoRel_spec_of (x64Fn3Realization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    x64Fn3Bounds_len x64PreCalleeBounds_le x64Fn3Cert_bounds_eq

theorem x64_fn3_cpp0_returns_03 {img : RoCodeImage} (hbuilt : x64Fn3Built img) :
    ∃ obs, img.Returns Amd64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x03]] obs ∧
      obs.rc = 25#64 ∧ obs.outs = #[] :=
  fn3_cpp0_returns_03_of (x64Fn3Realization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    x64Fn3Bounds_len x64PreCalleeBounds_le x64Fn3Cert_bounds_eq

theorem x64_fn3_cpp0_returns_0a {img : RoCodeImage} (hbuilt : x64Fn3Built img) :
    ∃ obs, img.Returns Amd64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x0a]] obs ∧
      obs.rc = 39#64 ∧ obs.outs = #[] :=
  fn3_cpp0_returns_0a_of (x64Fn3Realization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    x64Fn3Bounds_len x64PreCalleeBounds_le x64Fn3Cert_bounds_eq

/-! ## 3. ELF64 `.data.rel.ro` (`R_X86_64_64`) Emission, `readelf`, & Native Link/Exec -/

private def x64Fn3ElfInput? : Except String Elf64Input := do
  let lm ← Amd64.AsmV2.lowerDirectives fn3Exports x64Fn3Code false false
  rodataDefsToElf64Input fn3_module.rodata .x86_64 lm.bytes lm.labels lm.relocs [] 16 none

private def x64Fn3ElfPropsOk : Bool :=
  fn3ElfPropsOk .x86_64 .x86_64Abs64 x64Fn3ElfInput?

#guard x64Fn3ElfPropsOk

theorem x64_fn3_elf64_dataRelRo_props :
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

#eval verifyFn3ElfReadelfAndHostExec x64Fn3ElfInput? "fn3_x64.o" "R_X86_64_64"

/-! ## 4. Native x86-64 Constant-Time `ctCheckProgInd` on Compiled C++0 Indirect Call -/

private def x64CtHints : List x64Isa.Hints :=
  by_elab
    let hs := fn3ct_module.fns.map fun f => Spill.hints x64Isa f []
    return Lean.toExpr hs

private def x64CtCode : List Kraken.X64.Directive :=
  by_elab
    match compileModuleGenDirectAux ctCtx x64Isa x64Isa.frame.raBytes [] [] 0
        fn3ct_module.fns x64CtHints with
    | .ok p => return Lean.toExpr p.1
    | .error e => throwError "x64CtCode compile failed: {e}"

private noncomputable def entrySecRdiPubRsi : CtEnv :=
  { gpr := fun | .rdi => .sec | .rsi => .pub | .rsp => .spRel 0 | _ => .pub
    zmm := fun _ => .sec
    flags := .sec
    slots := [(0, .retAddr)] }

private noncomputable def entrySecAllCallee : CtEnv :=
  { gpr := fun | .rsp => .spRel 0 | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => .pub | _ => .sec
    zmm := fun _ => .sec
    flags := .sec
    slots := [(0, .retAddr)] }

private noncomputable def entrySecRdiSecRsi : CtEnv :=
  { gpr := fun | .rdi => .sec | .rsi => .sec | .rsp => .spRel 0 | _ => .pub
    zmm := fun _ => .sec
    flags := .sec
    slots := [(0, .retAddr)] }

private noncomputable def ctCalleeSpecX64 : CtFnSpec :=
  { name := "ct_callee", entryEnv := entrySecAllCallee, postEnv := CtEnv.sysvPostEnv,
    inv := [], frameBound := 16, indTargets := [] }

private noncomputable def ctCallerSpecX64 : CtFnSpec :=
  { name := "ct_caller", entryEnv := entrySecRdiPubRsi, postEnv := CtEnv.sysvPostEnv,
    inv := [], frameBound := 64, indTargets := ["ct_callee"] }

private noncomputable def ctCallerSecSpecX64 : CtFnSpec :=
  { ctCallerSpecX64 with entryEnv := entrySecRdiSecRsi }

private noncomputable def x64Fn3CtCheckRes : Bool :=
  ctCheckProgInd [] [ctCalleeSpecX64, ctCallerSpecX64] x64CtCode

private noncomputable def x64Fn3CtSecRejectRes : Bool :=
  ctCheckProgInd [] [ctCalleeSpecX64, ctCallerSecSpecX64] x64CtCode

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image x64CtImg := x64CtCode exports ["ct_callee", "ct_caller"]

private theorem x64CtCode_noBareRel : noBareRelLabelProg x64CtCode = true := by
  t_kernel_rfl

private theorem x64CtImg_caller_entry :
    ∃ off, x64CtImg.entry? "ct_caller" = some off ∧ off < x64CtImg.text.size :=
  (ImageOk.of_checkValidNat x64CtImg.valid).entry_ok "ct_caller" (by decide)

theorem x64_fn3_ct_callInd_accepted : x64Fn3CtCheckRes = true := by
  unfold x64Fn3CtCheckRes; t_kernel_rfl

theorem x64_fn3_ct_sec_callInd_rejected : x64Fn3CtSecRejectRes = false := by
  unfold x64Fn3CtSecRejectRes; t_kernel_rfl

theorem x64_fn3_ct_caller_byteSem_ct
    {baseAddr ra : Int64} (hfit : baseAddr.toUInt64.toNat + x64CtImg.text.size < 2 ^ 64)
    (hraOut : RaOutsideImage baseAddr x64CtImg.text.size ra)
    {sp₀ : BitVec 64} {off : Nat} (hent : x64CtImg.entry? "ct_caller" = some off)
    {s₁ s₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow : CtLowEq sp₀ [] ra ctCallerSpecX64.entryEnv s₁ s₂)
    (hsteps₁ : StepsCTInd x64CtCheckCfg x64CtCheckOps x64CtImg baseAddr
      (x64CtImg.hostOf baseAddr) x64CtCode []
      [ctCalleeSpecX64, ctCallerSpecX64] ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT x64CtImg baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ := by
  obtain ⟨hprog, _, hload⟩ :=
    LeanQbe.T.Amd64.AsmV2.ImageCheck.checkImage_loaded x64CtImg.check baseAddr hfit
  have hpref : x64CtCode <+: (x64CtImg.hostOf baseAddr).prog := by
    change x64CtCode <+: (LeanQbe.T.Amd64.AsmV2.ImageCheck.x64V2HostOfCheck x64CtImg.check
      baseAddr).prog
    rw [hprog]; exact List.prefix_refl _
  have hno : noBareRelLabelProg (x64CtImg.hostOf baseAddr).prog = true := by
    change noBareRelLabelProg (LeanQbe.T.Amd64.AsmV2.ImageCheck.x64V2HostOfCheck x64CtImg.check
      baseAddr).prog = true
    rw [hprog]; exact x64CtCode_noBareRel
  exact x64_byteSem_constantTime_of_ctCheckInd_prefix (scrBufs := [])
    hpref hload hno hraOut
    (fun _ hi => nomatch hi) x64_fn3_ct_callInd_accepted
    (List.mem_cons_of_mem _ List.mem_cons_self) hent hlow hsteps₁ hsteps₂

#assert_std3 x64_fn3_cpp0_byteSemRoRel_spec
#assert_std3 x64_fn3_cpp0_returns_03
#assert_std3 x64_fn3_cpp0_returns_0a
#assert_std3 x64_fn3_elf64_dataRelRo_props
#assert_std3 x64CtImg_caller_entry
#assert_std3 x64_fn3_ct_callInd_accepted
#assert_std3 x64_fn3_ct_sec_callInd_rejected
#assert_std3 x64_fn3_ct_caller_byteSem_ct

end LeanQbeTest.T.Fn3RealFnPtrX64Test
