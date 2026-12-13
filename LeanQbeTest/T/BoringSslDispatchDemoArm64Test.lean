/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.BoringSslDispatchDemoDualCommon
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Arm64.AsmV2.CodeImageBridge
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.BoringSslDispatchDemoDualCommon
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# BoringSSL 4-Subsystem End-to-End AAPCS64 AArch64 `byteSem` Suite
(`BoringSslDispatchDemoArm64Test`)

Strictly AArch64 arch-isolated leaf test (`0` `Amd64` / `Kraken.X64` imports, `0` `public import`,
`<= std3`) instantiating `BoringSslDispatchDemoDualCommon` onto `Arm64.Native.byteSem`, official
Arm `ISA_A64_xml` 4B trampoline decoding, and zero-relocation AArch64 ELF64 `.o` emission.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslDispatchDemoArm64Test

open Kraken LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbeTest.T.BoringSslDispatchDemoCommon
open LeanQbeTest.T.BoringSslDispatchDemoDualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "BoringSslDispatchDemoArm64Test"
end

/-! ## 1. AAPCS64 AArch64 `LinkedCertTables`, 4B Trampolines, & `byteSem` `Realization` -/

open scoped LeanQbe.T in
linked_seg_cert_tables! bsslArm64Cert
  armTarget armLayout armLegalTarget armLabelClean bsslDemoMod_module
  (hints := live) (chunkSize := 4) (maxBound := 2048)

arm64_image_check bsslArm64Img := bsslArm64Cert.code exports ["bssl_tls_checked_dispatch"]

private theorem bsslArm64Img_ok : ImageOk bsslArm64Img.image bsslExports :=
  ImageOk.of_checkValidNat (checkImageCore_validNat bsslArm64Img.core)

private theorem bsslArm64_abiClean : abiClean bsslArm64Cert.code = true := by t_kernel_rfl

private theorem bsslArm64_code_noLitAddr : noLitAddrProg bsslArm64Cert.code = true := by
  t_kernel_rfl

private theorem bsslArm64_noLitAddr (base : Int64)
    (_hfit : base.toUInt64.toNat + bsslArm64Img.image.text.size < 2 ^ 64) :
    noLitAddrProg (imageHostOf bsslArm64Img.core base).prog = true :=
  noLitAddrProg_imageHostOf bsslArm64Img.core bsslArm64_code_noLitAddr base

private theorem bsslArm64_tablesOk (base : Int64)
    (hfit : base.toUInt64.toNat + bsslArm64Img.image.text.size < 2 ^ 64) :
    armTarget.TablesOk (imageHostOf bsslArm64Img.core base) bsslArm64Cert.tablesList := by
  obtain ⟨hinf, hload⟩ := bsslArm64Img.hosts base hfit
  exact arm64_tablesOk_of_codeImage_flatMap hload (bsslTablesFlatInfix bsslArm64Cert hinf)

local instance : PostPairOkTables armTarget where
  label_mem _ := PostPairOk.label_mem (T := armTarget)
  lowerFn_tables_correct _ := armPostPair_lowerFn_tables_correct

private theorem bsslArm64_compileTables_sound (base : Int64)
    (hfit : base.toUInt64.toNat + bsslArm64Img.image.text.size < 2 ^ 64) :
    ∀ p ∈ bsslArm64Cert.bounds, ∃ f ∈ bsslDemoMod_module.fns,
      p.1 = f.name ∧ armTarget.Defined (imageHostOf bsslArm64Img.core base) p.1 ∧
      armTarget.FnSpec (imageHostOf bsslArm64Img.core base) p.1
        (legalEnv armLegalTarget (Env.ofModule bsslDemoMod_module bsslDemoUnit.bodyEnv)
          p.1 (armLegalTarget.legalSig f.as) (armLegalTarget.legalSig f.rs)) p.2 0 := by
  obtain ⟨hinf, hload⟩ := bsslArm64Img.hosts base hfit
  exact bssl_compileTables_sound_of bsslArm64Cert (imageHostOf bsslArm64Img.core base) hinf
    (fun i j l hi hj => hload.labels_unique i j l hi hj) (bsslArm64_tablesOk base hfit)

private theorem bsslArm64_nativeFnSpec (base : Int64)
    (hfit : base.toUInt64.toNat + bsslArm64Img.image.text.size < 2 ^ 64)
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ bsslDemoUnit.mod.fns) :
    armTarget.FnSpec (imageHostOf bsslArm64Img.core base) fn
      (bsslDemoUnit.nativeSpec fn l) (bsslArm64Cert.bound fn) 0 := by
  obtain ⟨hinf, hload⟩ := bsslArm64Img.hosts base hfit
  exact bssl_nativeFnSpec_of rfl bsslArm64Cert (imageHostOf bsslArm64Img.core base) hinf
    (fun i j l hi hj => hload.labels_unique i j l hi hj) (bsslArm64_tablesOk base hfit) hmem

private noncomputable def bsslArm64RealPinned :
    Realization (pinnedSem (imageHostOf bsslArm64Img.core)) bsslDemoUnit :=
  ⟨bsslArm64Img.image, bsslExports, fun {fn _ _ _} hfn hcall => by
    have ⟨_, hmem, _, _, _⟩ := hcall
    exact spec_of_nativeFnSpec bsslArm64Img_ok (bssl_bound_le_max bsslArm64Cert fn) hfn hcall
      fun base hfit =>
        ⟨(bsslArm64Img.hosts base hfit).2, bsslArm64_nativeFnSpec base hfit hmem⟩⟩

private noncomputable def bsslArm64Real : Realization byteSem bsslDemoUnit :=
  let _ := bsslArm64_abiClean
  realize_byteSem bsslArm64RealPinned bsslArm64Img_ok.size_lt bsslArm64_noLitAddr

private theorem bsslArm64_spec (mTag aTag dTag : UInt64) :
    bsslArm64Img.image.Spec byteSem (bsslDom mTag aTag dTag) "bssl_tls_checked_dispatch"
      (bsslAbi mTag aTag dTag) (bsslPost mTag aTag dTag) :=
  bssl_spec_of bsslArm64Real List.mem_cons_self mTag aTag dTag

private theorem bsslArm64_tls13_returns_byteSem :
    ∃ obs, bsslArm64Img.image.Returns byteSem "bssl_tls_checked_dispatch"
        (bsslAbi 0 0 0) #[] obs ∧
      (bsslProc 0 0 0).Returns #[] obs ∧ obs.rc = 0x000a01050070207a#64 :=
  bssl_tls13_returns_of bsslArm64Real List.mem_cons_self

private theorem bsslArm64_dtls13_returns_byteSem :
    ∃ obs, bsslArm64Img.image.Returns byteSem "bssl_tls_checked_dispatch"
        (bsslAbi 1 1 1) #[] obs ∧
      (bsslProc 1 1 1).Returns #[] obs ∧ obs.rc = 0x01140206007a6954#64 :=
  bssl_dtls13_returns_of bsslArm64Real List.mem_cons_self

private theorem bsslArm64_reject_returns_byteSem :
    ∃ obs, bsslArm64Img.image.Returns byteSem "bssl_tls_checked_dispatch"
        (bsslAbi 2 0 0) #[] obs ∧
      (bsslProc 2 0 0).Returns #[] obs ∧ obs.rc = 0#64 :=
  bssl_reject_returns_of bsslArm64Real List.mem_cons_self

private theorem bsslArm64_consistent (mTag aTag dTag : UInt64) :
    ¬ QbeCallSpec bsslDemoUnit "bssl_tls_checked_dispatch"
        (bsslAbi mTag aTag dTag) (bsslDom mTag aTag dTag) (fun _ _ => False) :=
  bssl_consistent_of bsslArm64Real List.mem_cons_self mTag aTag dTag

private theorem bsslArm64_trampoline_xml_decode :
    armFrame.callIdxReg? = some (.reg .X9) ∧
    armFrame.tableStride = 4 ∧
    decide (10 ≤ bsslArm64Cert.tablesList.length) = true ∧
    (decodeWord 0x17fffff0#32).isSome = true :=
  ⟨rfl, rfl, by t_kernel_rfl, by t_kernel_rfl⟩

/-! ## 2. AArch64 `Arm64/AsmV2/ElfLower` Zero-Reloc ELF64 `.o` Emission & `CodeImage` Parity -/

#eval show Lean.MetaM Unit from do
  let (globals, liveCode) ← match evalBsslLiveCode armTarget.toIsa armLegalTarget with
    | .ok p => pure p
    | .error e => throwError "Arm64 compileModuleTables failed: {e}"
  let lmNoAlign ← match lowerDirectives globals liveCode false true with
    | .ok m => pure m
    | .error e => throwError "Arm64 ElfLower (loopAlign=false) failed: {e}"
  let lmAlign ← match lowerDirectives globals liveCode true true with
    | .ok m => pure m
    | .error e => throwError "Arm64 ElfLower (loopAlign=true) failed: {e}"
  if !lmNoAlign.relocs.isEmpty || !lmAlign.relocs.isEmpty then
    throwError "expected 0 ELF relocs on closed AArch64 bsslArm64Cert.code"
  let ablob ← match assembleArm64 liveCode {} with
    | .ok ab => pure ab
    | .error e => throwError "assembleArm64 failed: {e}"
  if lmNoAlign.blob.bytes != ablob.bytes ||
     lmNoAlign.blob.bytes.size != bsslArm64Img.image.text.size then
    throwError "Arm64 ElfLower (loopAlign=false) byte/size parity mismatch"
  let codeEnd := lmNoAlign.blob.codeEnd
  let lastSlotBytes := (bsslArm64Img.image.text.extract (codeEnd - 4) codeEnd).data.toList
  if ((armDecodeWordList lastSlotBytes).bind decodeWord).isNone then
    throwError "Arm ISA_A64_xml decodeWord failed on trailing 4B trampoline slot"
  let elfObj ← match emitElf64 lmAlign (some bsslExports) with
    | .ok bs => pure bs
    | .error e => throwError "Arm64 emitElf64 failed: {e}"
  IO.FS.withTempDir fun dir => do
    let objPath := dir / "bssl_arm64.o"
    IO.FS.writeBinFile objPath elfObj
    let hdrOut ← IO.Process.output { cmd := "readelf", args := #["-hW", objPath.toString] }
    if hdrOut.exitCode != 0 || !hasSubstr hdrOut.stdout "AArch64" then
      throwError "expected AArch64 ELF64 header:\n{hdrOut.stdout}\n{hdrOut.stderr}"
    let relOut ← IO.Process.output { cmd := "readelf", args := #["-rW", objPath.toString] }
    if relOut.exitCode != 0 || !hasSubstr relOut.stdout "no relocations" then
      throwError "expected 0 ELF relocs in bssl_arm64.o:\n{relOut.stdout}"
    let symOut ← IO.Process.output { cmd := "readelf", args := #["-sW", objPath.toString] }
    if symOut.exitCode != 0 || !hasSubstr symOut.stdout "bssl_tls_checked_dispatch" ||
       !hasSubstr symOut.stdout "FUNC    GLOBAL DEFAULT" ||
       !hasSubstr symOut.stdout "FUNC    GLOBAL HIDDEN" then
      throwError "expected GLOBAL DEFAULT export + GLOBAL HIDDEN vthunks in bssl_arm64.o"

/-! ## 3. Strict `<= std3` Axiom Audit -/

private theorem co3_boringssl_arm64_suite_std3 : True :=
  let _ := @bsslArm64_compileTables_sound
  let _ := @bsslArm64_spec
  let _ := @bsslArm64_tls13_returns_byteSem
  let _ := @bsslArm64_dtls13_returns_byteSem
  let _ := @bsslArm64_reject_returns_byteSem
  let _ := @bsslArm64_consistent
  let _ := @bsslArm64_trampoline_xml_decode
  trivial

#assert_std3 co3_boringssl_arm64_suite_std3

end LeanQbeTest.T.BoringSslDispatchDemoArm64Test
