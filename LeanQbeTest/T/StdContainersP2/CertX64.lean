/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Src.BitSet
public import LeanQbe.T.Std.Containers.Src.RingBuf
public import LeanQbe.T.Std.Containers.Src.BinaryHeap
public import LeanQbe.T.Std.Containers.Spec.BitSet
public import LeanQbe.T.Std.Containers.Spec.RingBuf
public import LeanQbe.T.Std.Containers.Spec.BinaryHeap
public import LeanQbe.T.Std.Containers.Proofs.BitSet
public import LeanQbe.T.Std.Containers.Proofs.RingBuf
public import LeanQbe.T.Std.Containers.Proofs.BinaryHeap
public import LeanQbe.T.Native.Portable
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
meta import LeanQbe.T.Std.Containers.Src.BitSet
meta import LeanQbe.T.Std.Containers.Src.RingBuf
meta import LeanQbe.T.Std.Containers.Src.BinaryHeap
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed Host-Free x86-64 `byteSem` Realizations for P2 Containers (`StdContainersP2.CertX64`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, private `Amd64` import boundary so
`StdContainersP2Test` can compose x86-64 and AArch64 realizations simultaneously:
1. `bitsetX64Real : Realization x64ByteSem c0BitSetUnit` (`c0_bitset_exec`)
2. `ringX64Real : Realization x64ByteSem c0RingBufUnit` (`c0_ring_exec`)
3. `bheapX64Real : Realization x64ByteSem c0BinaryHeapUnit` (`c0_bheap_exec`)
4. Per-container `CodeImage.Spec`, consistency, totality (`exists_returns`), and `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.StdContainersP2.CertX64

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Std.Containers.Src.BitSet
open LeanQbe.T.Std.Containers.Src.RingBuf
open LeanQbe.T.Std.Containers.Src.BinaryHeap
open LeanQbe.T.Std.Containers.Spec.BitSet
open LeanQbe.T.Std.Containers.Spec.RingBuf
open LeanQbe.T.Std.Containers.Spec.BinaryHeap
open LeanQbe.T.Std.Containers.Proofs.BitSet
open LeanQbe.T.Std.Containers.Proofs.RingBuf
open LeanQbe.T.Std.Containers.Proofs.BinaryHeap
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Exported Host-Free x86-64 `byteSem` Handle -/

/-- Host-free x86-64 byte-fetching machine semantics (`Amd64.Native.byteSem`). -/
public def x64ByteSem : NativeSem := byteSem

public theorem x64ByteSem_arch : x64ByteSem.arch = .x86_64 := by
  unfold x64ByteSem
  rfl

/-! ## 2. Closed x86-64 Realization of `c0BitSetUnit` (`c0_bitset_exec`) -/

open scoped LeanQbe.T in
linked_seg_cert! bitsetX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean c0BitSetMod
  (hints := live) (chunkSize := 4) (staged := false)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image bitsetX64Img := bitsetX64Cert.code exports ["c0_bitset_exec"]

private theorem bitset_x64_abiClean : abiClean bitsetX64Cert.code = true := by
  t_kernel_rfl

private theorem bitset_x64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bitsetX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (bitsetX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck bitsetX64Img.check base).prog = true
  rw [(checkImage_loaded bitsetX64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def bitsetX64RealRaw : Realization x64ByteSem c0BitSetUnit :=
  realizeLinked c0BitSetUnit bitsetX64Cert (by decide)
    bitsetX64Img ["c0_bitset_exec"]
    (ImageOk.of_checkValidNat bitsetX64Img.valid)
    bitsetX64Img.hostOf bitsetX64Img.loaded
    bitset_x64_abiClean bitset_x64_noBareRelLabel

/-- Verified x86-64 `CodeImage` for `c0BitSetUnit`. -/
public def bitsetX64CodeImage : CodeImage := bitsetX64Img

public theorem bitsetX64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["c0_bitset_exec"] : List Sym) →
      QbeCallSpec c0BitSetUnit fn abi dom post →
      bitsetX64CodeImage.Spec x64ByteSem dom fn abi post := by
  unfold bitsetX64CodeImage
  exact bitsetX64RealRaw.lift

/-- Closed host-free x86-64 `byteSem` realization of `c0BitSetUnit` (`<= std3`). -/
@[native_realization] public def bitsetX64Real :
    Realization x64ByteSem c0BitSetUnit :=
  Realization.mk bitsetX64CodeImage ["c0_bitset_exec"] bitsetX64Real_lift

public theorem bitsetX64Real_exports :
    bitsetX64Real.exports = ["c0_bitset_exec"] := by
  unfold bitsetX64Real; rfl

public theorem bitsetX64Real_image :
    bitsetX64Real.image = bitsetX64CodeImage := by
  unfold bitsetX64Real; rfl

public theorem bitset_x64_spec :
    bitsetX64CodeImage.Spec x64ByteSem c0BitSetExecDom "c0_bitset_exec"
      c0BitSetExecAbi c0BitSetExecPost :=
  bitsetX64Real_lift List.mem_cons_self c0BitSetExecProc.spec

public theorem bitset_x64_consistent {ins : NativeInputs} (hdom : c0BitSetExecDom ins = true) :
    ¬ QbeCallSpec c0BitSetUnit "c0_bitset_exec" c0BitSetExecAbi c0BitSetExecDom
      (fun _ _ => False) :=
  bitsetX64Real.consistent (P := c0BitSetExecProc)
    (by rw [bitsetX64Real_exports]; exact List.mem_cons_self) hdom

public theorem bitset_x64_exists_returns {ins : NativeInputs}
    (hdom : c0BitSetExecDom ins = true) :
    ∃ obs,
      bitsetX64CodeImage.Returns x64ByteSem "c0_bitset_exec" c0BitSetExecAbi ins obs ∧
      c0BitSetExecProc.Returns ins obs ∧ c0BitSetExecPost ins obs := by
  change ∃ obs,
    bitsetX64Real.image.Returns x64ByteSem "c0_bitset_exec" c0BitSetExecAbi ins obs ∧ _
  exact bitsetX64Real.exists_returns (P := c0BitSetExecProc)
    (by rw [bitsetX64Real_exports]; exact List.mem_cons_self) hdom

/-! ## 3. Closed x86-64 Realization of `c0RingBufUnit` (`c0_ring_exec`) -/

open scoped LeanQbe.T in
linked_seg_cert! ringX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean c0RingBufMod
  (hints := live) (chunkSize := 4) (staged := false)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image ringX64Img := ringX64Cert.code exports ["c0_ring_exec"]

private theorem ring_x64_abiClean : abiClean ringX64Cert.code = true := by
  t_kernel_rfl

private theorem ring_x64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + ringX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (ringX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck ringX64Img.check base).prog = true
  rw [(checkImage_loaded ringX64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def ringX64RealRaw : Realization x64ByteSem c0RingBufUnit :=
  realizeLinked c0RingBufUnit ringX64Cert (by decide)
    ringX64Img ["c0_ring_exec"]
    (ImageOk.of_checkValidNat ringX64Img.valid)
    ringX64Img.hostOf ringX64Img.loaded
    ring_x64_abiClean ring_x64_noBareRelLabel

/-- Verified x86-64 `CodeImage` for `c0RingBufUnit`. -/
public def ringX64CodeImage : CodeImage := ringX64Img

public theorem ringX64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["c0_ring_exec"] : List Sym) →
      QbeCallSpec c0RingBufUnit fn abi dom post →
      ringX64CodeImage.Spec x64ByteSem dom fn abi post := by
  unfold ringX64CodeImage
  exact ringX64RealRaw.lift

/-- Closed host-free x86-64 `byteSem` realization of `c0RingBufUnit` (`<= std3`). -/
@[native_realization] public def ringX64Real :
    Realization x64ByteSem c0RingBufUnit :=
  Realization.mk ringX64CodeImage ["c0_ring_exec"] ringX64Real_lift

public theorem ringX64Real_exports :
    ringX64Real.exports = ["c0_ring_exec"] := by
  unfold ringX64Real; rfl

public theorem ringX64Real_image :
    ringX64Real.image = ringX64CodeImage := by
  unfold ringX64Real; rfl

public theorem ring_x64_spec :
    ringX64CodeImage.Spec x64ByteSem c0RingExecDom "c0_ring_exec"
      c0RingExecAbi c0RingExecPost :=
  ringX64Real_lift List.mem_cons_self c0RingExecProc.spec

public theorem ring_x64_consistent {ins : NativeInputs} (hdom : c0RingExecDom ins = true) :
    ¬ QbeCallSpec c0RingBufUnit "c0_ring_exec" c0RingExecAbi c0RingExecDom (fun _ _ => False) :=
  ringX64Real.consistent (P := c0RingExecProc)
    (by rw [ringX64Real_exports]; exact List.mem_cons_self) hdom

public theorem ring_x64_exists_returns {ins : NativeInputs} (hdom : c0RingExecDom ins = true) :
    ∃ obs,
      ringX64CodeImage.Returns x64ByteSem "c0_ring_exec" c0RingExecAbi ins obs ∧
      c0RingExecProc.Returns ins obs ∧ c0RingExecPost ins obs := by
  change ∃ obs,
    ringX64Real.image.Returns x64ByteSem "c0_ring_exec" c0RingExecAbi ins obs ∧ _
  exact ringX64Real.exists_returns (P := c0RingExecProc)
    (by rw [ringX64Real_exports]; exact List.mem_cons_self) hdom

/-! ## 4. Closed x86-64 Realization of `c0BinaryHeapUnit` (`c0_bheap_exec`) -/

open scoped LeanQbe.T in
linked_seg_cert! bheapX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean c0BinaryHeapMod
  (hints := live) (chunkSize := 4) (staged := false)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image bheapX64Img := bheapX64Cert.code exports ["c0_bheap_exec"]

private theorem bheap_x64_abiClean : abiClean bheapX64Cert.code = true := by
  t_kernel_rfl

private theorem bheap_x64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bheapX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (bheapX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck bheapX64Img.check base).prog = true
  rw [(checkImage_loaded bheapX64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def bheapX64RealRaw : Realization x64ByteSem c0BinaryHeapUnit :=
  realizeLinked c0BinaryHeapUnit bheapX64Cert (by decide)
    bheapX64Img ["c0_bheap_exec"]
    (ImageOk.of_checkValidNat bheapX64Img.valid)
    bheapX64Img.hostOf bheapX64Img.loaded
    bheap_x64_abiClean bheap_x64_noBareRelLabel

/-- Verified x86-64 `CodeImage` for `c0BinaryHeapUnit`. -/
public def bheapX64CodeImage : CodeImage := bheapX64Img

public theorem bheapX64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["c0_bheap_exec"] : List Sym) →
      QbeCallSpec c0BinaryHeapUnit fn abi dom post →
      bheapX64CodeImage.Spec x64ByteSem dom fn abi post := by
  unfold bheapX64CodeImage
  exact bheapX64RealRaw.lift

/-- Closed host-free x86-64 `byteSem` realization of `c0BinaryHeapUnit` (`<= std3`). -/
@[native_realization] public def bheapX64Real :
    Realization x64ByteSem c0BinaryHeapUnit :=
  Realization.mk bheapX64CodeImage ["c0_bheap_exec"] bheapX64Real_lift

public theorem bheapX64Real_exports :
    bheapX64Real.exports = ["c0_bheap_exec"] := by
  unfold bheapX64Real; rfl

public theorem bheapX64Real_image :
    bheapX64Real.image = bheapX64CodeImage := by
  unfold bheapX64Real; rfl

public theorem bheap_x64_spec :
    bheapX64CodeImage.Spec x64ByteSem c0BHeapExecDom "c0_bheap_exec"
      c0BHeapExecAbi c0BHeapExecPost :=
  bheapX64Real_lift List.mem_cons_self c0BHeapExecProc.spec

public theorem bheap_x64_consistent {ins : NativeInputs} (hdom : c0BHeapExecDom ins = true) :
    ¬ QbeCallSpec c0BinaryHeapUnit "c0_bheap_exec" c0BHeapExecAbi c0BHeapExecDom
      (fun _ _ => False) :=
  bheapX64Real.consistent (P := c0BHeapExecProc)
    (by rw [bheapX64Real_exports]; exact List.mem_cons_self) hdom

public theorem bheap_x64_exists_returns {ins : NativeInputs} (hdom : c0BHeapExecDom ins = true) :
    ∃ obs,
      bheapX64CodeImage.Returns x64ByteSem "c0_bheap_exec" c0BHeapExecAbi ins obs ∧
      c0BHeapExecProc.Returns ins obs ∧ c0BHeapExecPost ins obs := by
  change ∃ obs,
    bheapX64Real.image.Returns x64ByteSem "c0_bheap_exec" c0BHeapExecAbi ins obs ∧ _
  exact bheapX64Real.exists_returns (P := c0BHeapExecProc)
    (by rw [bheapX64Real_exports]; exact List.mem_cons_self) hdom

/-! ## 5. Strict `<= std3` Axiom Assertions -/

#assert_std3 x64ByteSem
#assert_std3 bitsetX64Real
#assert_std3 bitset_x64_spec
#assert_std3 bitset_x64_consistent
#assert_std3 bitset_x64_exists_returns
#assert_std3 ringX64Real
#assert_std3 ring_x64_spec
#assert_std3 ring_x64_consistent
#assert_std3 ring_x64_exists_returns
#assert_std3 bheapX64Real
#assert_std3 bheap_x64_spec
#assert_std3 bheap_x64_consistent
#assert_std3 bheap_x64_exists_returns

end LeanQbeTest.T.StdContainersP2.CertX64
