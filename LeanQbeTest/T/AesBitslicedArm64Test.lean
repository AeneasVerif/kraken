/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Examples.Crypto.AesBitsliced.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.AesBitsliced.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AArch64 Realization & `<= std3` Audits for `Crypto.AesBitsliced`

Arch-isolated (`0` x86-64 imports), `<= std3`, `0` custom axioms:
1. **`aesArm64Cert` / `aesArm64Img` / `aesArm64Real`**: closed host-free AArch64 realization
   (`Realization Arm64.Native.byteSem aesBitslicedUnit`) exporting all three procedures
   `["aes128_bs4_entry", "aes256_bs4_entry", "ghash_entry"]` inside one checked machine-code image,
   with `abiClean` and `noLitAddrProg` verified by kernel reduction.
2. **AArch64 `CodeImage.Spec`, `Returns` Soundness, Consistency, & Totality**:
   machine-level `Arm64.Native.byteSem` guarantees for 4-block table-free bitsliced NIST FIPS-197
   AES-128 (`aes128Encrypt4Bytes`), AES-256 (`aes256Encrypt4Bytes`), and branch-free NIST SP 800-38D
   GHASH (`ghashBytes`).
3. **`#assert_std3` kernel environment guards** across `aesArm64Real` and all AArch64 theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AesBitslicedArm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 1. Closed AArch64 Realization (`aesArm64Real : Realization byteSem aesBitslicedUnit`) -/

abbrev aesExports : List Sym := ["aes128_bs4_entry", "aes256_bs4_entry", "ghash_entry"]

open scoped LeanQbe.T in
linked_seg_cert! aesArm64Cert
  armTarget armLayout armLegalTarget armLabelClean aesBitslicedFlatMod
  (hints := live) (chunkSize := 1) (staged := true)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check aesArm64Img := aesArm64Cert.code
  exports ["aes128_bs4_entry", "aes256_bs4_entry", "ghash_entry"]

theorem aesArm64_abiClean : abiClean aesArm64Cert.code = true := by
  t_kernel_rfl

private theorem aesArm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + aesArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf aesArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def aesArm64RealRaw : Realization byteSem aesBitslicedUnit :=
  realizeLinked aesBitslicedUnit aesArm64Cert (by decide)
    aesArm64Img.image aesExports
    (ImageOk.of_checkValidNat (checkImageCore_validNat aesArm64Img.core))
    (imageHostOf aesArm64Img.core) aesArm64Img.hosts aesArm64_abiClean aesArm64_noLitAddr

private theorem aesArm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ aesExports →
      QbeCallSpec aesBitslicedUnit fn abi dom post →
      aesArm64Img.image.Spec byteSem dom fn abi post :=
  aesArm64RealRaw.lift

/-- Closed host-free AArch64 realization of `aesBitslicedUnit` (`0` build hypotheses, `<= std3`). -/
@[native_realization] noncomputable def aesArm64Real : Realization byteSem aesBitslicedUnit :=
  Realization.mk aesArm64Img.image aesExports aesArm64Real_lift

theorem aesArm64_entries_len : aesArm64Img.image.entries.length = 3 := by decide

theorem aesArm64_has_aes128 :
    ∃ off, aesArm64Img.image.entry? "aes128_bs4_entry" = some off ∧
      off < aesArm64Img.image.text.size :=
  (ImageOk.of_checkValidNat (checkImageCore_validNat aesArm64Img.core)).entry_ok
    "aes128_bs4_entry" (by decide)

theorem aesArm64_has_aes256 :
    ∃ off, aesArm64Img.image.entry? "aes256_bs4_entry" = some off ∧
      off < aesArm64Img.image.text.size :=
  (ImageOk.of_checkValidNat (checkImageCore_validNat aesArm64Img.core)).entry_ok
    "aes256_bs4_entry" (by decide)

theorem aesArm64_has_ghash :
    ∃ off, aesArm64Img.image.entry? "ghash_entry" = some off ∧
      off < aesArm64Img.image.text.size :=
  (ImageOk.of_checkValidNat (checkImageCore_validNat aesArm64Img.core)).entry_ok
    "ghash_entry" (by decide)

/-! ## 2. Closed AArch64 `CodeImage.Spec`, Soundness, Consistency, & Totality (`<= std3`) -/

theorem aes128Bs4_arm64_spec :
    aesArm64Img.image.Spec byteSem aes128Bs4Dom "aes128_bs4_entry" aes128Bs4Abi aes128Bs4Post :=
  aesArm64Real.lift (by decide) aes128Bs4_callSpec

theorem aes256Bs4_arm64_spec :
    aesArm64Img.image.Spec byteSem aes256Bs4Dom "aes256_bs4_entry" aes256Bs4Abi aes256Bs4Post :=
  aesArm64Real.lift (by decide) aes256Bs4_callSpec

theorem ghash_arm64_spec :
    aesArm64Img.image.Spec byteSem ghashDom "ghash_entry" ghashAbi ghashPost :=
  aesArm64Real.lift (by decide) ghash_callSpec

/-- **Top-level AArch64 `byteSem` Soundness for 4-Block Bitsliced AES-128 (`<= std3`)**. -/
theorem aes128Bs4_arm64_sound {key16 pt64 : List UInt8} {obs : NativeObs}
    (hkl : key16.length = 16) (hpl : pt64.length = 64)
    (hret : aesArm64Real.image.Returns byteSem "aes128_bs4_entry"
      aes128Bs4Abi #[key16, pt64] obs) :
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = aes128Encrypt4Bytes key16 pt64 :=
  aes128Bs4_realized_sound aesArm64Real (by decide) hkl hpl hret

/-- **Top-level AArch64 `byteSem` Soundness for 4-Block Bitsliced AES-256 (`<= std3`)**. -/
theorem aes256Bs4_arm64_sound {key32 pt64 : List UInt8} {obs : NativeObs}
    (hkl : key32.length = 32) (hpl : pt64.length = 64)
    (hret : aesArm64Real.image.Returns byteSem "aes256_bs4_entry"
      aes256Bs4Abi #[key32, pt64] obs) :
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = aes256Encrypt4Bytes key32 pt64 :=
  aes256Bs4_realized_sound aesArm64Real (by decide) hkl hpl hret

/-- **Top-level AArch64 `byteSem` Soundness for Constant-Time SP 800-38D GHASH (`<= std3`)**. -/
theorem ghash_arm64_sound {h16 dataBs : List UInt8} {obs : NativeObs}
    (hhl : h16.length = 16) (hdmod : dataBs.length % 16 = 0)
    (hfit : 16 + dataBs.length + 16 ≤ maxNativeArenaBytes)
    (hret : aesArm64Real.image.Returns byteSem "ghash_entry"
      ghashAbi #[h16, dataBs] obs) :
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = ghashBytes h16 dataBs :=
  ghash_realized_sound aesArm64Real (by decide) hhl hdmod hfit hret

/-- Consistency on AArch64: none of the three procedures has a vacuous contract. -/
theorem aes_arm64_all_three_consistent :
    (¬ QbeCallSpec aesBitslicedUnit "aes128_bs4_entry" aes128Bs4Abi aes128Bs4Dom
        (fun _ _ => False)) ∧
    (¬ QbeCallSpec aesBitslicedUnit "aes256_bs4_entry" aes256Bs4Abi aes256Bs4Dom
        (fun _ _ => False)) ∧
    (¬ QbeCallSpec aesBitslicedUnit "ghash_entry" ghashAbi ghashDom
        (fun _ _ => False)) := by
  have hd128 : aes128Bs4Dom #[ [], [] ] = true :=
    aesBsDom_of_len_le (by decide) (by decide)
  have hd256 : aes256Bs4Dom #[ [], [] ] = true :=
    aesBsDom_of_len_le (by decide) (by decide)
  have hdgh : ghashDom #[ [], [] ] = true :=
    aesBsDom_of_len_le (by decide) (by decide)
  exact ⟨fun h => CodeImage.domOk_not_spec_false hd128 (aesArm64Real.lift (by decide) h),
         fun h => CodeImage.domOk_not_spec_false hd256 (aesArm64Real.lift (by decide) h),
         fun h => CodeImage.domOk_not_spec_false hdgh (aesArm64Real.lift (by decide) h)⟩

/-- Totality on AArch64 for `aes128_bs4_entry`: every valid `(key16, pt64)` has an AArch64
`byteSem` execution returning `obs.rc = 1#64` and `obs.outs[0]! = aes128Encrypt4Bytes key16 pt64`.
-/
theorem aes128Bs4_arm64_exists_returns {key16 pt64 : List UInt8}
    (hkl : key16.length = 16) (hpl : pt64.length = 64) :
    ∃ obs, aesArm64Img.image.Returns byteSem "aes128_bs4_entry" aes128Bs4Abi #[key16, pt64] obs ∧
      obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = aes128Encrypt4Bytes key16 pt64 := by
  have hdom : aes128Bs4Dom #[key16, pt64] = true :=
    aesBsDom_of_len_le (by decide) (by unfold maxNativeArenaBytes; omega)
  obtain ⟨obs, hret, _⟩ := CodeImage.exists_returns_of_spec aes128Bs4_arm64_spec hdom
  exact ⟨obs, hret, aes128Bs4_arm64_sound hkl hpl hret⟩

/-- Totality on AArch64 for `aes256_bs4_entry`: every valid `(key32, pt64)` has an AArch64
`byteSem` execution returning `obs.rc = 1#64` and `obs.outs[0]! = aes256Encrypt4Bytes key32 pt64`.
-/
theorem aes256Bs4_arm64_exists_returns {key32 pt64 : List UInt8}
    (hkl : key32.length = 32) (hpl : pt64.length = 64) :
    ∃ obs, aesArm64Img.image.Returns byteSem "aes256_bs4_entry" aes256Bs4Abi #[key32, pt64] obs ∧
      obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = aes256Encrypt4Bytes key32 pt64 := by
  have hdom : aes256Bs4Dom #[key32, pt64] = true :=
    aesBsDom_of_len_le (by decide) (by unfold maxNativeArenaBytes; omega)
  obtain ⟨obs, hret, _⟩ := CodeImage.exists_returns_of_spec aes256Bs4_arm64_spec hdom
  exact ⟨obs, hret, aes256Bs4_arm64_sound hkl hpl hret⟩

/-- Totality on AArch64 for `ghash_entry`: every valid `(h16, dataBs)` within arena bounds has an
AArch64 `byteSem` execution returning `obs.rc = 1#64` and `obs.outs[0]! = ghashBytes h16 dataBs`. -/
theorem ghash_arm64_exists_returns {h16 dataBs : List UInt8}
    (hhl : h16.length = 16) (hdmod : dataBs.length % 16 = 0)
    (hfit : 16 + dataBs.length + 16 ≤ maxNativeArenaBytes) :
    ∃ obs, aesArm64Img.image.Returns byteSem "ghash_entry" ghashAbi #[h16, dataBs] obs ∧
      obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]! = ghashBytes h16 dataBs := by
  have hdom : ghashDom #[h16, dataBs] = true :=
    aesBsDom_of_len_le (by decide) (by omega)
  obtain ⟨obs, hret, _⟩ := CodeImage.exists_returns_of_spec ghash_arm64_spec hdom
  exact ⟨obs, hret, ghash_arm64_sound hhl hdmod hfit hret⟩

/-! ## 3. `#assert_std3` Kernel Environment Guards -/

#assert_std3 aesArm64_abiClean
#assert_std3 aesArm64Real
#assert_std3 aesArm64_entries_len
#assert_std3 aesArm64_has_aes128
#assert_std3 aesArm64_has_aes256
#assert_std3 aesArm64_has_ghash
#assert_std3 aes128Bs4_arm64_spec
#assert_std3 aes256Bs4_arm64_spec
#assert_std3 ghash_arm64_spec
#assert_std3 aes128Bs4_arm64_sound
#assert_std3 aes256Bs4_arm64_sound
#assert_std3 ghash_arm64_sound
#assert_std3 aes_arm64_all_three_consistent
#assert_std3 aes128Bs4_arm64_exists_returns
#assert_std3 aes256Bs4_arm64_exists_returns
#assert_std3 ghash_arm64_exists_returns

end LeanQbeTest.T.AesBitslicedArm64Test
