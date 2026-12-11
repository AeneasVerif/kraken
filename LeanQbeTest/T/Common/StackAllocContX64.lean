/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Common.StackAllocContCommon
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
meta import LeanQbeTest.T.Common.StackAllocContCommon

/-!
# Closed x86-64 `byteSem` Realization for SA-1 `Expr.stackalloc` (`StackAllocContX64`)

Arch-isolated (`0` Arm64 imports, `<= std3`) x86-64 `LinkedCert`, `x64_native_image`, `abiClean`,
and closed host-free `Realization byteSem saUnit` exporting `["sa_loop_sum", "sa_nested"]`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.StackAllocContX64

open Kraken
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Common.StackAllocContCommon

open scoped LeanQbe.T in
linked_seg_cert! saX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean saMod
  (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image saX64Img := saX64Cert.code exports ["sa_loop_sum", "sa_nested"]

private theorem saX64_abiClean : abiClean saX64Cert.code = true := by t_kernel_rfl

private theorem saX64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + saX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (saX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck saX64Img.check base).prog = true
  rw [(checkImage_loaded saX64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def saX64RealRaw : Realization Amd64.Native.byteSem saUnit :=
  Amd64.Native.realizeLinked saUnit saX64Cert (by decide)
    saX64Img saExports (ImageOk.of_checkValidNat saX64Img.valid)
    saX64Img.hostOf saX64Img.loaded saX64_abiClean saX64_noBareRelLabel

private theorem saLoopSum_x64_byteSem_spec (x : UInt64) :
    saX64Img.Spec Amd64.Native.byteSem (saDom x) "sa_loop_sum" (saAbi x) (saLoopSumPost x) :=
  saX64RealRaw.lift List.mem_cons_self (saLoopSum_callSpec x)

private theorem saLoopSum_x64_byteSem_exists_returns (x : UInt64) :
    ∃ obs, saX64Img.Returns Amd64.Native.byteSem "sa_loop_sum" (saAbi x) #[] obs ∧
      saLoopSumPost x #[] obs := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    saX64RealRaw.exists_returns (P := saLoopSumProc x) List.mem_cons_self (saDom_empty x)
  exact ⟨obs, hret, hpost⟩

private theorem saNested_x64_byteSem_spec (x : UInt64) :
    saX64Img.Spec Amd64.Native.byteSem (saDom x) "sa_nested" (saAbi x) (saNestedPost x) :=
  saX64RealRaw.lift (List.mem_cons_of_mem _ List.mem_cons_self) (saNested_callSpec x)

private theorem saNested_x64_byteSem_exists_returns (x : UInt64) :
    ∃ obs, saX64Img.Returns Amd64.Native.byteSem "sa_nested" (saAbi x) #[] obs ∧
      saNestedPost x #[] obs := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    saX64RealRaw.exists_returns (P := saNestedProc x)
      (List.mem_cons_of_mem _ List.mem_cons_self) (saDom_empty x)
  exact ⟨obs, hret, hpost⟩

public theorem saX64_byteSem_total :
    ∃ (img : CodeImage) (sem : NativeSem),
      img.arch = .x86_64 ∧ sem.arch = .x86_64 ∧
      (∀ x : UInt64,
        img.Spec sem (saDom x) "sa_loop_sum" (saAbi x) (saLoopSumPost x) ∧
        (∃ obs, img.Returns sem "sa_loop_sum" (saAbi x) #[] obs ∧ saLoopSumPost x #[] obs) ∧
        img.Spec sem (saDom x) "sa_nested" (saAbi x) (saNestedPost x) ∧
        (∃ obs, img.Returns sem "sa_nested" (saAbi x) #[] obs ∧ saNestedPost x #[] obs)) :=
  ⟨saX64Img, Amd64.Native.byteSem, rfl, rfl, fun x =>
    ⟨saLoopSum_x64_byteSem_spec x, saLoopSum_x64_byteSem_exists_returns x,
     saNested_x64_byteSem_spec x, saNested_x64_byteSem_exists_returns x⟩⟩

#assert_std3 saX64_abiClean
#assert_std3 saLoopSum_x64_byteSem_spec
#assert_std3 saLoopSum_x64_byteSem_exists_returns
#assert_std3 saNested_x64_byteSem_spec
#assert_std3 saNested_x64_byteSem_exists_returns
#assert_std3 saX64_byteSem_total

end LeanQbeTest.T.Common.StackAllocContX64
