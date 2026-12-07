/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.DataKernels.Cert
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.DataKernels.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed Host-Free AArch64 `byteSem` Realization for `DataKernels` (`CertArm64`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, private `Arm64` import boundary so
`LeanQbeTest.T.DataKernelsTest` can simultaneously import both `CertX64` and `CertArm64`:
1. `dataKernelsArm64Real : Realization arm64ByteSem dataKernelsUnit` exporting
   `["memchr_swar", "popcnt_buf", "utf8_validate"]` under official Arm `ISA_A64_xml` `byteSem`.
2. `#assert_std3` checks on all AArch64 `byteSem` realizations and lifted `CodeImage.Spec`s.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.DataKernels.CertArm64

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.DataKernels
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 1. Exported Host-Free AArch64 `byteSem` Handle -/

/-- Host-free AArch64 byte-fetching machine semantics (`Arm64.Native.byteSem`, official Arm
`ISA_A64_xml` 32-bit word decoder + Kraken AArch64 execution). Kept opaque across module
boundaries so `CertX64` and `CertArm64` compose in one downstream module. -/
public def arm64ByteSem : NativeSem := byteSem

public theorem arm64ByteSem_arch : arm64ByteSem.arch = .aarch64 := by
  unfold arm64ByteSem
  rfl

/-! ## 2. Closed AArch64 Realization of `dataKernelsUnit` -/

open scoped LeanQbe.T in
linked_seg_cert! dataKernelsArm64Cert
  armTarget armLayout armLegalTarget armLabelClean dataKernelsUnit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check dataKernelsArm64Img := dataKernelsArm64Cert.code
  exports ["memchr_swar", "popcnt_buf", "utf8_validate"]

private theorem dataKernels_arm64_abiClean : abiClean dataKernelsArm64Cert.code = true := by
  t_kernel_rfl

private theorem dataKernels_arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + dataKernelsArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf dataKernelsArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def dataKernelsArm64RealRaw : Realization arm64ByteSem dataKernelsUnit :=
  realizeLinked dataKernelsUnit dataKernelsArm64Cert (by decide)
    dataKernelsArm64Img.image ["memchr_swar", "popcnt_buf", "utf8_validate"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat dataKernelsArm64Img.core))
    (imageHostOf dataKernelsArm64Img.core) dataKernelsArm64Img.hosts
    dataKernels_arm64_abiClean dataKernels_arm64_noLitAddr

/-- Verified AArch64 `CodeImage` for `dataKernelsUnit` (`memchr_swar`, `popcnt_buf`,
`utf8_validate`). -/
public def dataKernelsArm64CodeImage : CodeImage := dataKernelsArm64Img.image

public theorem dataKernelsArm64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["memchr_swar", "popcnt_buf", "utf8_validate"] : List Sym) →
      QbeCallSpec dataKernelsUnit fn abi dom post →
      dataKernelsArm64CodeImage.Spec arm64ByteSem dom fn abi post := by
  unfold dataKernelsArm64CodeImage
  exact dataKernelsArm64RealRaw.lift

/-- Closed host-free AArch64 `byteSem` realization of `dataKernelsUnit` (`<= std3`). -/
@[native_realization] public def dataKernelsArm64Real :
    Realization arm64ByteSem dataKernelsUnit :=
  Realization.mk dataKernelsArm64CodeImage
    ["memchr_swar", "popcnt_buf", "utf8_validate"]
    dataKernelsArm64Real_lift

public theorem dataKernelsArm64Real_exports :
    dataKernelsArm64Real.exports = ["memchr_swar", "popcnt_buf", "utf8_validate"] := by
  unfold dataKernelsArm64Real
  rfl

public theorem dataKernelsArm64Real_image :
    dataKernelsArm64Real.image = dataKernelsArm64CodeImage := by
  unfold dataKernelsArm64Real
  rfl

public theorem memchr_arm64_spec (needle : UInt8) :
    dataKernelsArm64CodeImage.Spec arm64ByteSem (memchrDom needle) "memchr_swar"
      (memchrAbi needle) (memchrPost needle) :=
  dataKernelsArm64Real_lift List.mem_cons_self (memchr_callSpec needle)

public theorem popcnt_buf_arm64_spec :
    dataKernelsArm64CodeImage.Spec arm64ByteSem buf1Dom "popcnt_buf" buf1Abi popcntBufPost := by
  exact dataKernelsArm64Real_lift (List.mem_cons_of_mem _ List.mem_cons_self) popcntBuf_callSpec

public theorem utf8_validate_arm64_spec :
    dataKernelsArm64CodeImage.Spec arm64ByteSem buf1Dom "utf8_validate"
      buf1Abi utf8ValidatePost := by
  exact dataKernelsArm64Real_lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) utf8Validate_callSpec

public theorem memchr_arm64_exists_returns (needle : UInt8) {bs : List UInt8}
    (hlen : bs.length ≤ maxNativeArenaBytes) :
    ∃ obs, dataKernelsArm64CodeImage.Returns arm64ByteSem "memchr_swar"
        (memchrAbi needle) #[bs] obs ∧
      (memchrProc needle).Returns #[bs] obs ∧ memchrPost needle #[bs] obs := by
  change ∃ obs, dataKernelsArm64Real.image.Returns arm64ByteSem "memchr_swar"
      (memchrAbi needle) #[bs] obs ∧ _
  exact dataKernelsArm64Real.exists_returns (P := memchrProc needle)
    (by rw [dataKernelsArm64Real_exports]; exact List.mem_cons_self)
    (memchrDom_of_len needle hlen)

public theorem popcnt_buf_arm64_exists_returns {bs : List UInt8}
    (hlen : bs.length ≤ maxNativeArenaBytes) :
    ∃ obs, dataKernelsArm64CodeImage.Returns arm64ByteSem "popcnt_buf" buf1Abi #[bs] obs ∧
      popcntBufProc.Returns #[bs] obs ∧ popcntBufPost #[bs] obs := by
  change ∃ obs, dataKernelsArm64Real.image.Returns arm64ByteSem "popcnt_buf" buf1Abi #[bs] obs ∧ _
  exact dataKernelsArm64Real.exists_returns (P := popcntBufProc)
    (by rw [dataKernelsArm64Real_exports]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (buf1Dom_of_len hlen)

public theorem utf8_validate_arm64_exists_returns {bs : List UInt8}
    (hlen : bs.length ≤ maxNativeArenaBytes) :
    ∃ obs, dataKernelsArm64CodeImage.Returns arm64ByteSem "utf8_validate" buf1Abi #[bs] obs ∧
      utf8ValidateProc.Returns #[bs] obs ∧ utf8ValidatePost #[bs] obs := by
  change ∃ obs,
    dataKernelsArm64Real.image.Returns arm64ByteSem "utf8_validate" buf1Abi #[bs] obs ∧ _
  exact dataKernelsArm64Real.exists_returns (P := utf8ValidateProc)
    (by rw [dataKernelsArm64Real_exports];
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (buf1Dom_of_len hlen)

/-! ## 3. Strict `<= std3` Axiom Assertions -/

#assert_std3 arm64ByteSem
#assert_std3 dataKernelsArm64Real
#assert_std3 memchr_arm64_spec
#assert_std3 popcnt_buf_arm64_spec
#assert_std3 utf8_validate_arm64_spec
#assert_std3 memchr_arm64_exists_returns
#assert_std3 popcnt_buf_arm64_exists_returns
#assert_std3 utf8_validate_arm64_exists_returns

end LeanQbeTest.T.DataKernels.CertArm64
