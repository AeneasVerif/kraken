/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.DataKernels.Cert
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.DataKernels.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed Host-Free x86-64 `byteSem` Realizations for `DataKernels` (`CertX64`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, private `Amd64` import boundary so
`LeanQbeTest.T.DataKernelsTest` can simultaneously import both `CertX64` and `CertArm64`:
1. `dataKernelsX64Real : Realization x64ByteSem dataKernelsUnit` exporting
   `["memchr_swar", "popcnt_buf", "utf8_validate"]`.
2. `popcntHwX64Real : Realization x64ByteSem popcntHwUnit` exporting `["popcnt_buf_hw"]`
   (`4× popcntq` per 32-byte unrolled loop iteration).
3. `#assert_std3` checks on all x86-64 `byteSem` realizations and lifted `CodeImage.Spec`s.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.DataKernels.CertX64

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.DataKernels
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Exported Host-Free x86-64 `byteSem` Handle -/

/-- Host-free x86-64 byte-fetching machine semantics (`Amd64.Native.byteSem`, `292` Intel XED
decode blocks + Kraken x86-64 execution). Kept opaque across module boundaries so `CertX64` and
`CertArm64` compose in one downstream module with zero `_root_.Host` symbol collision. -/
public def x64ByteSem : NativeSem := byteSem

public theorem x64ByteSem_arch : x64ByteSem.arch = .x86_64 := by
  unfold x64ByteSem
  rfl

/-! ## 2. Closed x86-64 Realization of `dataKernelsUnit` -/

open scoped LeanQbe.T in
linked_seg_cert! dataKernelsX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean dataKernelsUnit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image dataKernelsX64Img := dataKernelsX64Cert.code
  exports ["memchr_swar", "popcnt_buf", "utf8_validate"]

private theorem dataKernels_x64_abiClean : abiClean dataKernelsX64Cert.code = true := by
  t_kernel_rfl

private theorem dataKernels_x64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + dataKernelsX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (dataKernelsX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck dataKernelsX64Img.check base).prog = true
  rw [(checkImage_loaded dataKernelsX64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def dataKernelsX64RealRaw : Realization x64ByteSem dataKernelsUnit :=
  realizeLinked dataKernelsUnit dataKernelsX64Cert (by decide)
    dataKernelsX64Img ["memchr_swar", "popcnt_buf", "utf8_validate"]
    (ImageOk.of_checkValidNat dataKernelsX64Img.valid)
    dataKernelsX64Img.hostOf dataKernelsX64Img.loaded
    dataKernels_x64_abiClean dataKernels_x64_noBareRelLabel

/-- Verified x86-64 `CodeImage` for `dataKernelsUnit`. -/
@[expose] public def dataKernelsX64CodeImage : CodeImage := dataKernelsX64Img

public theorem dataKernelsX64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["memchr_swar", "popcnt_buf", "utf8_validate"] : List Sym) →
      QbeCallSpec dataKernelsUnit fn abi dom post →
      dataKernelsX64CodeImage.Spec x64ByteSem dom fn abi post :=
  dataKernelsX64RealRaw.lift

/-- Closed host-free x86-64 `byteSem` realization of `dataKernelsUnit` (`<= std3`). -/
@[expose, native_realization] public def dataKernelsX64Real :
    Realization x64ByteSem dataKernelsUnit :=
  Realization.mk dataKernelsX64CodeImage
    ["memchr_swar", "popcnt_buf", "utf8_validate"]
    dataKernelsX64Real_lift

public theorem memchr_x64_spec (needle : UInt8) :
    dataKernelsX64CodeImage.Spec x64ByteSem (memchrDom needle) "memchr_swar"
      (memchrAbi needle) (memchrPost needle) :=
  dataKernelsX64Real.lift List.mem_cons_self (memchr_callSpec needle)

public theorem popcnt_buf_x64_spec :
    dataKernelsX64CodeImage.Spec x64ByteSem buf1Dom "popcnt_buf" buf1Abi popcntBufPost :=
  dataKernelsX64Real.lift (List.mem_cons_of_mem _ List.mem_cons_self) popcntBuf_callSpec

public theorem utf8_validate_x64_spec :
    dataKernelsX64CodeImage.Spec x64ByteSem buf1Dom "utf8_validate" buf1Abi utf8ValidatePost :=
  dataKernelsX64Real.lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) utf8Validate_callSpec

public theorem memchr_x64_exists_returns (needle : UInt8) {bs : List UInt8}
    (hlen : bs.length ≤ maxNativeArenaBytes) :
    ∃ obs, dataKernelsX64CodeImage.Returns x64ByteSem "memchr_swar" (memchrAbi needle) #[bs] obs ∧
      (memchrProc needle).Returns #[bs] obs ∧ memchrPost needle #[bs] obs :=
  dataKernelsX64Real.exists_returns (P := memchrProc needle) List.mem_cons_self
    (memchrDom_of_len needle hlen)

public theorem popcnt_buf_x64_exists_returns {bs : List UInt8}
    (hlen : bs.length ≤ maxNativeArenaBytes) :
    ∃ obs, dataKernelsX64CodeImage.Returns x64ByteSem "popcnt_buf" buf1Abi #[bs] obs ∧
      popcntBufProc.Returns #[bs] obs ∧ popcntBufPost #[bs] obs :=
  dataKernelsX64Real.exists_returns (P := popcntBufProc)
    (List.mem_cons_of_mem _ List.mem_cons_self) (buf1Dom_of_len hlen)

public theorem utf8_validate_x64_exists_returns {bs : List UInt8}
    (hlen : bs.length ≤ maxNativeArenaBytes) :
    ∃ obs, dataKernelsX64CodeImage.Returns x64ByteSem "utf8_validate" buf1Abi #[bs] obs ∧
      utf8ValidateProc.Returns #[bs] obs ∧ utf8ValidatePost #[bs] obs :=
  dataKernelsX64Real.exists_returns (P := utf8ValidateProc)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (buf1Dom_of_len hlen)

/-! ## 3. Closed x86-64 Realization of `popcntHwUnit` (`popcnt_buf_hw`, `4× popcntq`) -/

open scoped LeanQbe.T in
linked_seg_cert! popcntHwX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean popcntHwUnit.mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image popcntHwX64Img := popcntHwX64Cert.code
  exports ["popcnt_buf_hw"]

private theorem popcntHw_x64_abiClean : abiClean popcntHwX64Cert.code = true := by
  t_kernel_rfl

private theorem popcntHw_x64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + popcntHwX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (popcntHwX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck popcntHwX64Img.check base).prog = true
  rw [(checkImage_loaded popcntHwX64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def popcntHwX64RealRaw : Realization x64ByteSem popcntHwUnit :=
  realizeLinked popcntHwUnit popcntHwX64Cert (by decide)
    popcntHwX64Img ["popcnt_buf_hw"]
    (ImageOk.of_checkValidNat popcntHwX64Img.valid)
    popcntHwX64Img.hostOf popcntHwX64Img.loaded
    popcntHw_x64_abiClean popcntHw_x64_noBareRelLabel

/-- Verified x86-64 `CodeImage` for `popcntHwUnit` (`popcnt_buf_hw`, `4× popcntq`). -/
@[expose] public def popcntHwX64CodeImage : CodeImage := popcntHwX64Img

public theorem popcntHwX64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["popcnt_buf_hw"] : List Sym) →
      QbeCallSpec popcntHwUnit fn abi dom post →
      popcntHwX64CodeImage.Spec x64ByteSem dom fn abi post :=
  popcntHwX64RealRaw.lift

/-- Closed host-free x86-64 `byteSem` realization of `popcntHwUnit` (`<= std3`). -/
@[expose, native_realization] public def popcntHwX64Real :
    Realization x64ByteSem popcntHwUnit :=
  Realization.mk popcntHwX64CodeImage ["popcnt_buf_hw"] popcntHwX64Real_lift

public theorem popcnt_buf_hw_x64_spec :
    popcntHwX64CodeImage.Spec x64ByteSem buf1Dom "popcnt_buf_hw" buf1Abi popcntBufPost :=
  popcntHwX64Real.lift List.mem_cons_self popcntBufHw_callSpec

public theorem popcnt_buf_hw_x64_exists_returns {bs : List UInt8}
    (hlen : bs.length ≤ maxNativeArenaBytes) :
    ∃ obs, popcntHwX64CodeImage.Returns x64ByteSem "popcnt_buf_hw" buf1Abi #[bs] obs ∧
      popcntBufHwProc.Returns #[bs] obs ∧ popcntBufPost #[bs] obs :=
  popcntHwX64Real.exists_returns (P := popcntBufHwProc) List.mem_cons_self (buf1Dom_of_len hlen)

/-! ## 4. Strict `<= std3` Axiom Assertions -/

#assert_std3 x64ByteSem
#assert_std3 dataKernelsX64Real
#assert_std3 memchr_x64_spec
#assert_std3 popcnt_buf_x64_spec
#assert_std3 utf8_validate_x64_spec
#assert_std3 memchr_x64_exists_returns
#assert_std3 popcnt_buf_x64_exists_returns
#assert_std3 utf8_validate_x64_exists_returns
#assert_std3 popcntHwX64Real
#assert_std3 popcnt_buf_hw_x64_spec
#assert_std3 popcnt_buf_hw_x64_exists_returns

end LeanQbeTest.T.DataKernels.CertX64
