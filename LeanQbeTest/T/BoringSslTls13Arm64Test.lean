/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.BoringSslTls13DualCommon
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbeTest.T.BoringSslTls13DualCommon
meta import LeanQbe.T.Examples.Crypto.CbsCbb.Cert
meta import LeanQbe.T.Examples.Crypto.AesGcm.Cert
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Closed AAPCS64 AArch64 `ChaCha20-Poly1305` Realization & 8-Unit Zero-Reloc ELF64 `.o` Audit
(`BoringSslTls13Arm64Test`)

Strictly AArch64 arch-isolated leaf test (`0` `Amd64` / `Kraken.X64` imports, `0` `public import`,
`<= std3`) instantiating `BoringSslTls13DualCommon` (`ChaCha20-Poly1305` record layer) plus
zero-relocation AArch64 ELF64 `.o` emission & `readelf` verification across all 8 BSSL-M2 units.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13Arm64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
open LeanQbeTest.T.BoringSslTls13DualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "BoringSslTls13Arm64Test"
end

/-! ## 1. `tls13RecordChaChaUnit` AAPCS64 Realization, Soundness, Roundtrip, & Tamper Reject -/

open scoped LeanQbe.T in
linked_seg_cert! tls13RecordChaChaArm64Cert
  armTarget armLayout armLegalTarget armLabelClean tls13RecordChaChaUnit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

qbe_realize tls13RecordChaChaUnit
  exports ["tls13_record_seal_chacha20", "tls13_record_open_chacha20"]
  (name := tls13RecordChaChaArm64) (cert := tls13RecordChaChaArm64Cert) (imageShards := 4)

private theorem tls13RecordSealChaCha20_arm64_sound :
    Tls13RecordSealSoundProp .chacha20Poly1305Sha256 tls13RecordChaChaArm64Real :=
  tls13RecordSeal_sound_of .chacha20Poly1305Sha256 tls13RecordChaChaArm64Real rfl

private theorem tls13RecordOpenChaCha20_arm64_sound :
    Tls13RecordOpenSoundProp .chacha20Poly1305Sha256 tls13RecordChaChaArm64Real :=
  tls13RecordOpen_sound_of .chacha20Poly1305Sha256 tls13RecordChaChaArm64Real rfl

private theorem tls13RecordChaCha20_arm64_roundtrip :
    Tls13RecordRoundtripProp .chacha20Poly1305Sha256 tls13RecordChaChaArm64Real :=
  tls13Record_roundtrip_of .chacha20Poly1305Sha256 tls13RecordChaChaArm64Real rfl

private theorem tls13RecordChaCha20_arm64_tamper_reject :
    Tls13RecordTamperRejectProp .chacha20Poly1305Sha256 tls13RecordChaChaArm64Real :=
  tls13Record_tamper_reject_of .chacha20Poly1305Sha256 tls13RecordChaChaArm64Real rfl

/-! ## 2. Zero-Relocation AArch64 ELF64 `.o` Check Across All 8 BSSL-M2 Units -/

private meta def checkZeroRelocArm64Elf (dir : System.FilePath) (stem : String)
    (u : QbeUnit) (expSyms : List String) : Lean.MetaM Unit := do
  let (globals, code) ←
      match compileClosedMod armTarget.toIsa armLegalTarget armTarget.frame.raBytes u.mod with
    | .ok p => pure p
    | .error e => throwError "{stem}: Arm64 compileModule failed: {e}"
  let lmNoAlign ← match lowerDirectives globals code false true with
    | .ok m => pure m
    | .error e => throwError "{stem}: Arm64 ElfLower (loopAlign=false) failed: {e}"
  let lmAlign ← match lowerDirectives globals code true true with
    | .ok m => pure m
    | .error e => throwError "{stem}: Arm64 ElfLower (loopAlign=true) failed: {e}"
  if !lmNoAlign.relocs.isEmpty || !lmAlign.relocs.isEmpty then
    throwError "{stem}: expected 0 ELF relocs on closed AArch64 image"
  let ablob ← match assembleArm64 code {} with
    | .ok ab => pure ab
    | .error e => throwError "{stem}: assembleArm64 failed: {e}"
  if lmNoAlign.blob.bytes != ablob.bytes then
    throwError "{stem}: Arm64 ElfLower (loopAlign=false) byte parity mismatch"
  let elfObj ← match emitElf64 lmAlign (some expSyms) with
    | .ok bs => pure bs
    | .error e => throwError "{stem}: Arm64 emitElf64 failed: {e}"
  let objPath := dir / s!"{stem}.o"
  IO.FS.writeBinFile objPath elfObj
  let hdrOut ← IO.Process.output { cmd := "readelf", args := #["-hW", objPath.toString] }
  if hdrOut.exitCode != 0 || !hasSubstr hdrOut.stdout "AArch64" then
    throwError "{stem}: expected AArch64 ELF64 header:\n{hdrOut.stdout}\n{hdrOut.stderr}"
  let relOut ← IO.Process.output { cmd := "readelf", args := #["-rW", objPath.toString] }
  if relOut.exitCode != 0 || !hasSubstr relOut.stdout "no relocations" then
    throwError "{stem}: expected 0 ELF relocs in {stem}.o:\n{relOut.stdout}"
  let symOut ← IO.Process.output { cmd := "readelf", args := #["-sW", objPath.toString] }
  if symOut.exitCode != 0 || !hasSubstr symOut.stdout "FUNC    GLOBAL DEFAULT" ||
     !hasSubstr symOut.stdout "FUNC    GLOBAL HIDDEN" then
    throwError "{stem}: expected GLOBAL DEFAULT + GLOBAL HIDDEN symbols in {stem}.o"
  for sym in expSyms do
    if !hasSubstr symOut.stdout sym then
      throwError "{stem}: missing exported symbol '{sym}' in {stem}.o"

open LeanQbe.T.Examples.Crypto in
#eval show Lean.MetaM Unit from do
  IO.FS.withTempDir fun dir => do
    for (stem, u, exps) in
      [ ("bssl_cbs_cbb_arm64", CbsCbb.cbsCbbUnit, CbsCbb.cbsCbbExports)
      , ("bssl_sha384_arm64", Sha384.sha384Unit, Sha384.sha384Exports)
      , ("bssl_aes_gcm_arm64", AesGcm.aesGcmUnit, AesGcm.aesGcmExports)
      , ("bssl_tls13_ks256_arm64", tls13KeySched256Unit, tls13KeySched256Exports)
      , ("bssl_tls13_ks384_arm64", tls13KeySched384Unit, tls13KeySched384Exports)
      , ("bssl_tls13_rec_aes128_arm64", tls13RecordAesUnit, tls13RecordAesExports)
      , ("bssl_tls13_rec_aes256_arm64", tls13RecordAes256Unit, tls13RecordAes256Exports)
      , ("bssl_tls13_rec_chacha_arm64", tls13RecordChaChaUnit, tls13RecordChaChaExports) ] do
      checkZeroRelocArm64Elf dir stem u exps

private theorem recChaCha_arm64_suite_std3 : True :=
  let _ := @tls13RecordChaChaArm64Cert
  let _ := @tls13RecordChaChaArm64_abiClean
  let _ := @tls13RecordChaChaArm64_noLitAddr
  let _ := @tls13RecordChaChaArm64Real
  let _ := @tls13RecordSealChaCha20_arm64_sound
  let _ := @tls13RecordOpenChaCha20_arm64_sound
  let _ := @tls13RecordChaCha20_arm64_roundtrip
  let _ := @tls13RecordChaCha20_arm64_tamper_reject
  trivial

#assert_std3 realizeLinked
#assert_std3 tls13RecordChaChaUnit
#assert_std3 realizeLinked
#assert_std3 tls13RecordChaChaUnit
#assert_std3 recChaCha_arm64_suite_std3

end LeanQbeTest.T.BoringSslTls13Arm64Test
