/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.BoringSslDispatchDemoCommon
import LeanQbe.T.IL
import LeanQbe.T.Module
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Portable
import LeanQbe.T.Native.CertBridge
import LeanQbe.T.MainLemmas
import LeanQbe.T.MainHints
import LeanQbe.T.MainLink
import LeanQbe.T.MainCertCore
import LeanQbe.T.MainCertProof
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
meta import LeanQbeTest.T.BoringSslDispatchDemoCommon
meta import LeanQbe.T.Module
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL 4-Subsystem End-to-End AAPCS64 AArch64 `byteSem` Suite (`exp/CO-3`, Arm64)

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, strict `[M6]` private-import leaf test,
`<= std3`) end-to-end AAPCS64 AArch64 compilation, 4-byte `[b f]` `.text` trampoline verification
(`adr x16, tbl; add x16, x16, x9, lsl #2; blr x16`), closed host-free `Arm64.Native.byteSem`
`Realization` & `Returns` execution, official Arm `ISA_A64_xml` trampoline decoding, and
zero-relocation AArch64 ELF64 `.o` emission across all 4 BoringSSL C++0 hierarchies, importing
shared `CoreProof` from `LeanQbeTest.T.BoringSslDispatchDemoCommon`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslDispatchDemoArm64Test

open LeanQbeTest.T.BoringSslDispatchDemoCommon

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "BoringSslDispatchDemoArm64Test leaked x86-64 imports: {x64Mods.toList}"

/-! ## 1. AAPCS64 AArch64 `LinkedCertTables`, `compileTables_sound`, & 4B Trampoline `byteSem` -/

section Arm64Native
open Kraken
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Native
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

open scoped LeanQbe.T in
linked_seg_cert_tables! bsslArm64Cert
  armTarget armLayout armLegalTarget armLabelClean bsslDemoMod_module
  (hints := live) (chunkSize := 4) (maxBound := 2048)

arm64_image_check bsslArm64Img := bsslArm64Cert.code exports ["bssl_tls_checked_dispatch"]

theorem bsslArm64Img_ok : ImageOk bsslArm64Img.image ["bssl_tls_checked_dispatch"] :=
  ImageOk.of_checkValidNat (checkImageCore_validNat bsslArm64Img.core)

theorem bsslArm64_abiClean : abiClean bsslArm64Cert.code = true := by t_kernel_rfl

theorem bsslArm64_code_noLitAddr : noLitAddrProg bsslArm64Cert.code = true := by t_kernel_rfl

theorem bsslArm64_noLitAddr (base : Int64)
    (_hfit : base.toUInt64.toNat + bsslArm64Img.image.text.size < 2 ^ 64) :
    noLitAddrProg (imageHostOf bsslArm64Img.core base).prog = true :=
  noLitAddrProg_imageHostOf bsslArm64Img.core bsslArm64_code_noLitAddr base

private theorem linkedCertTables_code_split
    {mod : Module} {tables : List CallTable} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCertTables armTarget armLayout armLegalTarget armLabelClean
      mod tables ext₀ exits nX maxBound) :
    cert.code = cert.fnCode ++ emitTables armTarget.toIsa cert.tablesList := rfl

/-- Closed (`0` build hypotheses): `arm64_tablesOk_of_codeImage_flatMap` (via
`arm64_tablesOk_of_codeImage`) discharges `armTarget.TablesOk` across all emitted 4-byte `[b f]`
`.text` trampoline tables at every load address `base`. -/
theorem bsslArm64_tablesOk (base : Int64)
    (hfit : base.toUInt64.toNat + bsslArm64Img.image.text.size < 2 ^ 64) :
    armTarget.TablesOk (imageHostOf bsslArm64Img.core base) bsslArm64Cert.tablesList := by
  have hgen : ∀ {mod : Module} {tables : List CallTable} {P : List Directive}
      (cert : LinkedCertTables armTarget armLayout armLegalTarget armLabelClean
        mod tables [] [] 0 2048),
      cert.code.IsInfixAt P 0 →
      (cert.tablesList.flatMap armFrame.emitTable).IsInfixAt P (0 + cert.fnCode.length) :=
    fun cert h => (List.IsInfixAt.append (linkedCertTables_code_split cert ▸ h)).2
  obtain ⟨hinf, hload⟩ := bsslArm64Img.hosts base hfit
  exact arm64_tablesOk_of_codeImage_flatMap hload (hgen bsslArm64Cert hinf)

local instance : PostPairOkTables armTarget where
  label_mem _ := PostPairOk.label_mem (T := armTarget)
  lowerFn_tables_correct _ := armPostPair_lowerFn_tables_correct

/-- Direct whole-module `compileTables_sound` verification over `bsslArm64Cert.compiled`. -/
theorem bsslArm64_compileTables_sound (base : Int64)
    (hfit : base.toUInt64.toNat + bsslArm64Img.image.text.size < 2 ^ 64) :
    ∀ p ∈ bsslArm64Cert.bounds, ∃ f ∈ bsslDemoMod_module.fns,
      p.1 = f.name ∧ armTarget.Defined (imageHostOf bsslArm64Img.core base) p.1 ∧
      armTarget.FnSpec (imageHostOf bsslArm64Img.core base) p.1
        (legalEnv armLegalTarget (Env.ofModule bsslDemoMod_module bsslDemoUnit.bodyEnv)
          p.1 (armLegalTarget.legalSig f.as) (armLegalTarget.legalSig f.rs)) p.2 0 := by
  have hcm : compileModuleTables armTarget.toIsa armLegalTarget armTarget.frame.raBytes [] [] 0
      bsslArm64Cert.tablesList bsslDemoMod_module.fns (chunksHintsTables bsslArm64Cert.chunks) =
      .ok (bsslArm64Cert.code, bsslArm64Cert.bounds) :=
    bsslArm64Cert.fns_eq ▸ bsslArm64Cert.compiled.compileModuleTables_eq
  obtain ⟨hinf, hload⟩ := bsslArm64Img.hosts base hfit
  have hu : armTarget.LabelsUnique (imageHostOf bsslArm64Img.core base) :=
    fun i j l hi hj => hload.labels_unique i j l hi hj
  exact compileTables_sound armTarget (imageHostOf bsslArm64Img.core base) armLegalTarget
    bsslDemoMod_module bsslDemoUnit.bodyEnv [] [] 0 bsslArm64Cert.tablesList
    (chunksHintsTables bsslArm64Cert.chunks) bsslArm64Cert.code bsslArm64Cert.bounds 0
    hcm hinf hu bsslDemoMod_checkAcyclic (fun f hf => bsslDemoUnit.fn_wf hf)
    bsslArm64Cert.supportsAll (fun f hf => bsslDemoUnit.bodyEnv_wp hf)
    (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) (bsslArm64_tablesOk base hfit)

theorem bsslArm64_nativeFnSpec (base : Int64)
    (hfit : base.toUInt64.toNat + bsslArm64Img.image.text.size < 2 ^ 64)
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ bsslDemoUnit.mod.fns) :
    armTarget.FnSpec (imageHostOf bsslArm64Img.core base) fn
      (bsslDemoUnit.nativeSpec fn l) (bsslArm64Cert.bound fn) 0 := by
  obtain ⟨hinf, hload⟩ := bsslArm64Img.hosts base hfit
  have hu : armTarget.LabelsUnique (imageHostOf bsslArm64Img.core base) :=
    fun i j l hi hj => hload.labels_unique i j l hi hj
  have hfn := (bsslArm64Cert.fnSpec (imageHostOf bsslArm64Img.core base) bsslDemoUnit.bodyEnv
    0 hinf hu bsslDemoMod_checkAcyclic (fun f hf => bsslDemoUnit.fn_wf hf)
    (fun f hf => bsslDemoUnit.bodyEnv_wp hf) (fun _ hx => nomatch hx)
    ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩ (fun _ hx => nomatch hx)
    (bsslArm64_tablesOk base hfit) hmem).2
  have hsig : (fn, nativeSig l, [i64]) ∈ bsslDemoUnit.mod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem (f := Fn.sig) hmem)
  refine Target.FnSpec.of_spec armTarget
    (fnSpec_of_legalEnv_legalSig_eq (nativeSig_legalSig (lt := armLegalTarget) rfl l)
      rfl hsig hfn) ?_
  intro xs m Q X hs
  obtain ⟨_, _, hΓ⟩ := QbeUnit.bodyEnv_of_nativeSpec hs
    (fun g cs ys m' => X g (armLegalTarget.legalSig cs) (encodeTup armLegalTarget cs ys) m')
  exact hΓ

noncomputable def bsslArm64RealPinned :
    Realization (pinnedSem (imageHostOf bsslArm64Img.core)) bsslDemoUnit :=
  ⟨bsslArm64Img.image, ["bssl_tls_checked_dispatch"], fun {fn _ _ _} hfn hcall => by
    have ⟨_, hmem, _, _, _⟩ := hcall
    exact spec_of_nativeFnSpec bsslArm64Img_ok
      (Nat.le_trans (bsslArm64Cert.bound_le_max fn) (by decide : 2048 ≤ maxNativeStack))
      hfn hcall fun base hfit =>
        ⟨(bsslArm64Img.hosts base hfit).2, bsslArm64_nativeFnSpec base hfit hmem⟩⟩

/-- Closed host-free AAPCS64 AArch64 `Realization byteSem` of `bsslDemoUnit` (`<= std3`). -/
noncomputable def bsslArm64Real : Realization byteSem bsslDemoUnit :=
  let _ := bsslArm64_abiClean
  realize_byteSem bsslArm64RealPinned bsslArm64Img_ok.size_lt bsslArm64_noLitAddr

theorem bsslArm64_spec (mTag aTag dTag : UInt64) :
    bsslArm64Img.image.Spec byteSem (bsslDom mTag aTag dTag) "bssl_tls_checked_dispatch"
      (bsslAbi mTag aTag dTag) (bsslPost mTag aTag dTag) :=
  bsslArm64Real.lift List.mem_cons_self (bssl_callSpec mTag aTag dTag)

/-- Closed operational `Arm64.Native.byteSem` `Returns` witness for TLS 1.3 + AES-128-GCM + SHA-256
+ `MemBio` RAII (`0x000a01050070207a#64`). -/
theorem bsslArm64_tls13_returns_byteSem :
    ∃ obs, bsslArm64Img.image.Returns byteSem "bssl_tls_checked_dispatch"
        (bsslAbi 0 0 0) #[] obs ∧
      (bsslProc 0 0 0).Returns #[] obs ∧ obs.rc = 0x000a01050070207a#64 :=
  bsslArm64Real.exists_returns (P := bsslProc 0 0 0) List.mem_cons_self (bsslDom_empty 0 0 0)

/-- Closed operational `Arm64.Native.byteSem` `Returns` witness for DTLS 1.3 + ChaCha20-Poly1305 +
SHA-384 + `CountingSinkBio` RAII (`0x01140206007a6954#64`). -/
theorem bsslArm64_dtls13_returns_byteSem :
    ∃ obs, bsslArm64Img.image.Returns byteSem "bssl_tls_checked_dispatch"
        (bsslAbi 1 1 1) #[] obs ∧
      (bsslProc 1 1 1).Returns #[] obs ∧ obs.rc = 0x01140206007a6954#64 :=
  bsslArm64Real.exists_returns (P := bsslProc 1 1 1) List.mem_cons_self (bsslDom_empty 1 1 1)

/-- Closed operational `Arm64.Native.byteSem` `Returns` witness for C-ABI boundary rejection
(`method_tag = 2 -> 0#64`). -/
theorem bsslArm64_reject_returns_byteSem :
    ∃ obs, bsslArm64Img.image.Returns byteSem "bssl_tls_checked_dispatch"
        (bsslAbi 2 0 0) #[] obs ∧
      (bsslProc 2 0 0).Returns #[] obs ∧ obs.rc = 0#64 :=
  bsslArm64Real.exists_returns (P := bsslProc 2 0 0) List.mem_cons_self (bsslDom_empty 2 0 0)

theorem bsslArm64_consistent (mTag aTag dTag : UInt64) :
    ¬ QbeCallSpec bsslDemoUnit "bssl_tls_checked_dispatch"
        (bsslAbi mTag aTag dTag) (bsslDom mTag aTag dTag) (fun _ _ => False) :=
  bsslArm64Real.consistent (P := bsslProc mTag aTag dTag) List.mem_cons_self
    (bsslDom_empty mTag aTag dTag)

/-- Official Arm `ISA_A64_xml` (`decodeWord`) decoding on a 4-byte unconditional branch (`b imm26`)
trampoline word (`0x17fffff0#32`), plus `>= 10` emitted `CallTable`s in `bsslArm64Cert.tablesList`
and `armFrame` 4-byte stride check. -/
theorem bsslArm64_trampoline_xml_decode :
    armFrame.callIdxReg? = some (.reg .X9) ∧
    armFrame.tableStride = 4 ∧
    decide (10 ≤ bsslArm64Cert.tablesList.length) = true ∧
    (decodeWord 0x17fffff0#32).isSome = true :=
  ⟨rfl, rfl, by t_kernel_rfl, by t_kernel_rfl⟩

/-! ## 2. AArch64 `Arm64/AsmV2/ElfLower` Zero-Reloc ELF64 `.o` Emission & `CodeImage` Parity -/

private meta def hasSubstr (s sub : String) : Bool := (s.splitOn sub).length > 1

#eval show Lean.MetaM Unit from do
  let fns := bsslDemoMod_module.fns
  let globals := fns.map Fn.name
  let hints := fns.map (Fn.computeHintsTables armTarget.toIsa armLegalTarget)
  let tables := (fns.flatMap (fun f => (f.midTables armLegalTarget).tables)).eraseDups
  let (liveCode, _) ← match compileModuleTables armTarget.toIsa armLegalTarget
      armTarget.frame.raBytes [] [] 0 tables fns hints with
    | .ok cb => pure cb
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
  match (armDecodeWordList lastSlotBytes).bind decodeWord with
  | some _ => pure ()
  | none => throwError "Arm ISA_A64_xml decodeWord failed on trailing 4B trampoline slot"
  let elfObj ← match emitElf64 lmAlign (some ["bssl_tls_checked_dispatch"]) with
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

end Arm64Native

/-! ## 3. Strict `<= std3` Axiom Audit & Public Headline Witness -/

public theorem co3_boringssl_arm64_suite_std3 : True := by
  have _ := @bsslArm64Img_ok
  have _ := @bsslArm64_abiClean
  have _ := @bsslArm64_code_noLitAddr
  have _ := @bsslArm64_noLitAddr
  have _ := @bsslArm64_tablesOk
  have _ := @bsslArm64_compileTables_sound
  have _ := @bsslArm64_nativeFnSpec
  have _ := @bsslArm64Real
  have _ := @bsslArm64_spec
  have _ := @bsslArm64_tls13_returns_byteSem
  have _ := @bsslArm64_dtls13_returns_byteSem
  have _ := @bsslArm64_reject_returns_byteSem
  have _ := @bsslArm64_consistent
  have _ := @bsslArm64_trampoline_xml_decode
  exact trivial

#assert_std3 bsslDemoMod_ok
#assert_std3 bssl_callSpec
#assert_std3 bsslArm64Img_ok
#assert_std3 bsslArm64_abiClean
#assert_std3 bsslArm64_code_noLitAddr
#assert_std3 bsslArm64_noLitAddr
#assert_std3 bsslArm64_tablesOk
#assert_std3 bsslArm64_compileTables_sound
#assert_std3 bsslArm64_nativeFnSpec
#assert_std3 bsslArm64Real
#assert_std3 bsslArm64_spec
#assert_std3 bsslArm64_tls13_returns_byteSem
#assert_std3 bsslArm64_dtls13_returns_byteSem
#assert_std3 bsslArm64_reject_returns_byteSem
#assert_std3 bsslArm64_consistent
#assert_std3 bsslArm64_trampoline_xml_decode
#assert_std3 co3_boringssl_arm64_suite_std3

end LeanQbeTest.T.BoringSslDispatchDemoArm64Test
