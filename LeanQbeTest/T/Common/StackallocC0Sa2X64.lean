/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Common.StackallocC0Sa2Common
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Targ
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.StackallocC0Sa2Common

/-!
# Closed x86-64 `byteSem` Realization for SA-2 C0/C++0 `.memOnly` Locals (`StackallocC0Sa2X64`)

Arch-isolated (`0` Arm64 imports, `<= std3`) x86-64 `LinkedCert`, `x64_native_image`, `abiClean`,
and closed host-free `Realization byteSem sa2Unit` exporting
`["c0_sa2_arr_struct", "cpp0_sa2_memonly_raii"]`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.StackallocC0Sa2X64

open Kraken
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Common.StackallocC0Sa2Common

open scoped LeanQbe.T in
linked_seg_cert! sa2X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean sa2Mod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image sa2X64Img := sa2X64Cert.code
  exports ["c0_sa2_arr_struct", "cpp0_sa2_memonly_raii"]

private theorem sa2X64_abiClean : abiClean sa2X64Cert.code = true := by t_kernel_rfl

private theorem sa2X64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + sa2X64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (sa2X64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck sa2X64Img.check base).prog = true
  rw [(checkImage_loaded sa2X64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def sa2X64RealRaw : Realization Amd64.Native.byteSem sa2Unit :=
  Amd64.Native.realizeLinked sa2Unit sa2X64Cert (by decide)
    sa2X64Img sa2Exports (ImageOk.of_checkValidNat sa2X64Img.valid)
    sa2X64Img.hostOf sa2X64Img.loaded sa2X64_abiClean sa2X64_noBareRelLabel

private theorem sa2C0_x64_byteSem_spec (x : UInt64) :
    sa2X64Img.Spec Amd64.Native.byteSem (sa2Dom x) "c0_sa2_arr_struct" (sa2Abi x)
      (sa2C0Post x) :=
  sa2X64RealRaw.lift List.mem_cons_self (sa2C0_callSpec x)

private theorem sa2C0_x64_byteSem_exists_returns (x : UInt64) :
    ∃ obs, sa2X64Img.Returns Amd64.Native.byteSem "c0_sa2_arr_struct" (sa2Abi x) #[] obs ∧
      sa2C0Post x #[] obs := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    sa2X64RealRaw.exists_returns (P := sa2C0Proc x) List.mem_cons_self (sa2Dom_empty x)
  exact ⟨obs, hret, hpost⟩

private theorem sa2Cpp0_x64_byteSem_spec (x : UInt64) :
    sa2X64Img.Spec Amd64.Native.byteSem (sa2Dom x) "cpp0_sa2_memonly_raii" (sa2Abi x)
      (sa2Cpp0Post x) :=
  sa2X64RealRaw.lift (List.mem_cons_of_mem _ List.mem_cons_self) (sa2Cpp0_callSpec x)

private theorem sa2Cpp0_x64_byteSem_exists_returns (x : UInt64) :
    ∃ obs, sa2X64Img.Returns Amd64.Native.byteSem "cpp0_sa2_memonly_raii" (sa2Abi x) #[] obs ∧
      sa2Cpp0Post x #[] obs := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    sa2X64RealRaw.exists_returns (P := sa2Cpp0Proc x)
      (List.mem_cons_of_mem _ List.mem_cons_self) (sa2Dom_empty x)
  exact ⟨obs, hret, hpost⟩

public theorem sa2X64_byteSem_total :
    ∃ (img : CodeImage) (sem : NativeSem),
      img.arch = .x86_64 ∧ sem.arch = .x86_64 ∧
      (∀ x : UInt64,
        img.Spec sem (sa2Dom x) "c0_sa2_arr_struct" (sa2Abi x) (sa2C0Post x) ∧
        (∃ obs, img.Returns sem "c0_sa2_arr_struct" (sa2Abi x) #[] obs ∧ sa2C0Post x #[] obs) ∧
        img.Spec sem (sa2Dom x) "cpp0_sa2_memonly_raii" (sa2Abi x) (sa2Cpp0Post x) ∧
        (∃ obs, img.Returns sem "cpp0_sa2_memonly_raii" (sa2Abi x) #[] obs ∧
          sa2Cpp0Post x #[] obs)) :=
  ⟨sa2X64Img, Amd64.Native.byteSem, rfl, rfl, fun x =>
    ⟨sa2C0_x64_byteSem_spec x, sa2C0_x64_byteSem_exists_returns x,
     sa2Cpp0_x64_byteSem_spec x, sa2Cpp0_x64_byteSem_exists_returns x⟩⟩

#assert_std3 sa2X64_abiClean
#assert_std3 sa2C0_x64_byteSem_spec
#assert_std3 sa2C0_x64_byteSem_exists_returns
#assert_std3 sa2Cpp0_x64_byteSem_spec
#assert_std3 sa2Cpp0_x64_byteSem_exists_returns
#assert_std3 sa2X64_byteSem_total

end LeanQbeTest.T.Common.StackallocC0Sa2X64
