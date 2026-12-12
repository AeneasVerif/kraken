/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Crypto.AesGcm.Cert
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Common.BsslM2FidShards.AesGcmX64Img
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SysV x86-64 `byteSem` Realization: NIST SP 800-38D AES-128-GCM & AES-256-GCM

Arch-isolated (`0` `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`):
- 6-shard `x64_chain_image` + `aesGcmX64Real : Realization byteSem aesGcmUnit` exporting
  `["aes128_gcm_seal", "aes128_gcm_open", "aes256_gcm_seal", "aes256_gcm_open"]`.
- Machine-level `ctOpCleanProg` certificate (`aesGcmX64_ctOpClean`).
- Soundness, roundtrip, and tamper-rejection/zeroization theorems for AES-128-GCM & AES-256-GCM.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13AesGcmX64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.AesGcm
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Common.BsslM2FidShards.AesGcmX64Img

/-! ## 0. Architecture-Isolation Guard (`0` `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "BoringSslTls13AesGcmX64Test leaked Arm64 imports: {armMods.toList}"

/-! ## 1. `aesGcmX64Real`, Soundness, Roundtrip, & Tamper Rejection -/

noncomputable def aesGcmX64Real : Realization byteSem aesGcmUnit :=
  realizeLinked aesGcmUnit aesGcmX64Cert (by decide) aesGcmX64Img
    ["aes128_gcm_seal", "aes128_gcm_open", "aes256_gcm_seal", "aes256_gcm_open"]
    (ImageOk.of_checkValidNat aesGcmX64Img.valid) aesGcmX64Img.hostOf aesGcmX64Img.loaded
    aesGcmX64_abiClean aesGcmX64_noBareRelLabel

theorem aes128GcmSeal_x64_sound (ptLen : Nat) :
    aesGcmX64Real.image.Spec byteSem (aes128GcmSealDom ptLen) "aes128_gcm_seal"
      (aes128GcmSealAbi ptLen) (aes128GcmSealPost ptLen) :=
  aes128GcmSeal_realized_sound aesGcmX64Real (by decide) ptLen

theorem aes128GcmOpen_x64_sound (ctLen : Nat) :
    aesGcmX64Real.image.Spec byteSem (aes128GcmOpenDom ctLen) "aes128_gcm_open"
      (aes128GcmOpenAbi ctLen) (aes128GcmOpenPost ctLen) :=
  aes128GcmOpen_realized_sound aesGcmX64Real (by decide) ctLen

theorem aes256GcmSeal_x64_sound (ptLen : Nat) :
    aesGcmX64Real.image.Spec byteSem (aes256GcmSealDom ptLen) "aes256_gcm_seal"
      (aes256GcmSealAbi ptLen) (aes256GcmSealPost ptLen) :=
  aes256GcmSeal_realized_sound aesGcmX64Real (by decide) ptLen

theorem aes256GcmOpen_x64_sound (ctLen : Nat) :
    aesGcmX64Real.image.Spec byteSem (aes256GcmOpenDom ctLen) "aes256_gcm_open"
      (aes256GcmOpenAbi ctLen) (aes256GcmOpenPost ctLen) :=
  aes256GcmOpen_realized_sound aesGcmX64Real (by decide) ctLen

theorem aes128Gcm_x64_roundtrip {keyIv28 aad pt : List UInt8} {obsSeal obsOpen : NativeObs}
    (hdomSeal : aes128GcmSealDom pt.length #[keyIv28, aad, pt] = true)
    (hrunSeal : aesGcmX64Real.image.Returns byteSem "aes128_gcm_seal"
      (aes128GcmSealAbi pt.length) #[keyIv28, aad, pt] obsSeal)
    (hdomOpen : aes128GcmOpenDom pt.length #[keyIv28, aad, obsSeal.outs[0]!] = true)
    (hrunOpen : aesGcmX64Real.image.Returns byteSem "aes128_gcm_open"
      (aes128GcmOpenAbi pt.length) #[keyIv28, aad, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧ obsOpen.outs[0]! = pt :=
  realization_aes128Gcm_roundtrip aesGcmX64Real aesGcmX64Real
    (by decide) (by decide) hdomSeal hrunSeal hdomOpen hrunOpen

theorem aes128Gcm_x64_tamper_reject {keyIv28 aad ctTag : List UInt8} {ctLen : Nat}
    {obsOpen : NativeObs}
    (hdomOpen : aes128GcmOpenDom ctLen #[keyIv28, aad, ctTag] = true)
    (htamper : ctTag.drop ctLen ≠
      gcmTagWithRks (expandKey128 (AesBlock.ofBytes (keyIv28.take 16)))
        (keyIv28.drop 16) aad (ctTag.take ctLen))
    (hrunOpen : aesGcmX64Real.image.Returns byteSem "aes128_gcm_open"
      (aes128GcmOpenAbi ctLen) #[keyIv28, aad, ctTag] obsOpen) :
    obsOpen.rc = 0#64 ∧ obsOpen.outs[0]! = List.replicate ctLen 0 :=
  realization_aes128Gcm_tamper_reject aesGcmX64Real
    (by decide) hdomOpen htamper hrunOpen

theorem aes256Gcm_x64_roundtrip {keyIv44 aad pt : List UInt8} {obsSeal obsOpen : NativeObs}
    (hdomSeal : aes256GcmSealDom pt.length #[keyIv44, aad, pt] = true)
    (hrunSeal : aesGcmX64Real.image.Returns byteSem "aes256_gcm_seal"
      (aes256GcmSealAbi pt.length) #[keyIv44, aad, pt] obsSeal)
    (hdomOpen : aes256GcmOpenDom pt.length #[keyIv44, aad, obsSeal.outs[0]!] = true)
    (hrunOpen : aesGcmX64Real.image.Returns byteSem "aes256_gcm_open"
      (aes256GcmOpenAbi pt.length) #[keyIv44, aad, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧ obsOpen.outs[0]! = pt :=
  realization_aes256Gcm_roundtrip aesGcmX64Real aesGcmX64Real
    (by decide) (by decide) hdomSeal hrunSeal hdomOpen hrunOpen

theorem aes256Gcm_x64_tamper_reject {keyIv44 aad ctTag : List UInt8} {ctLen : Nat}
    {obsOpen : NativeObs}
    (hdomOpen : aes256GcmOpenDom ctLen #[keyIv44, aad, ctTag] = true)
    (htamper : ctTag.drop ctLen ≠
      gcmTagWithRks (expandKey256 ⟨AesBlock.ofBytes ((keyIv44.take 32).take 16),
        AesBlock.ofBytes ((keyIv44.take 32).drop 16)⟩)
        (keyIv44.drop 32) aad (ctTag.take ctLen))
    (hrunOpen : aesGcmX64Real.image.Returns byteSem "aes256_gcm_open"
      (aes256GcmOpenAbi ctLen) #[keyIv44, aad, ctTag] obsOpen) :
    obsOpen.rc = 0#64 ∧ obsOpen.outs[0]! = List.replicate ctLen 0 :=
  realization_aes256Gcm_tamper_reject aesGcmX64Real
    (by decide) hdomOpen htamper hrunOpen

/-! ## 2. Strict `<= std3` Kernel Axiom Audit -/

#assert_std3 aesGcmX64Cert
#assert_std3 aesGcmX64Img.valid
#assert_std3 aesGcmX64_abiClean
#assert_std3 aesGcmX64_ctOpClean
#assert_std3 aesGcmX64_noBareRelLabel
#assert_std3 aesGcmX64Real
#assert_std3 aes128GcmSeal_x64_sound
#assert_std3 aes128GcmOpen_x64_sound
#assert_std3 aes256GcmSeal_x64_sound
#assert_std3 aes256GcmOpen_x64_sound
#assert_std3 aes128Gcm_x64_roundtrip
#assert_std3 aes128Gcm_x64_tamper_reject
#assert_std3 aes256Gcm_x64_roundtrip
#assert_std3 aes256Gcm_x64_tamper_reject

end LeanQbeTest.T.BoringSslTls13AesGcmX64Test
