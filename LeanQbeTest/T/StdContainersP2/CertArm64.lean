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
meta import LeanQbe.T.Std.Containers.Src.BitSet
meta import LeanQbe.T.Std.Containers.Src.RingBuf
meta import LeanQbe.T.Std.Containers.Src.BinaryHeap
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed Host-Free AArch64 `byteSem` Realizations for P2 Containers (`StdContainersP2.CertArm64`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, private `Arm64` import boundary so
`StdContainersP2Test` can compose x86-64 and AArch64 realizations simultaneously:
1. `bitsetArm64Real : Realization arm64ByteSem c0BitSetUnit` (`c0_bitset_exec`)
2. `ringArm64Real : Realization arm64ByteSem c0RingBufUnit` (`c0_ring_exec`)
3. `bheapArm64Real : Realization arm64ByteSem c0BinaryHeapUnit` (`c0_bheap_exec`)
4. Per-container `CodeImage.Spec`, consistency, totality (`exists_returns`), and `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.StdContainersP2.CertArm64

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
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 1. Exported Host-Free AArch64 `byteSem` Handle -/

/-- Host-free AArch64 byte-fetching machine semantics (`Arm64.Native.byteSem`). -/
public def arm64ByteSem : NativeSem := byteSem

public theorem arm64ByteSem_arch : arm64ByteSem.arch = .aarch64 := by
  unfold arm64ByteSem
  rfl

/-! ## 2. Closed AArch64 Realization of `c0BitSetUnit` (`c0_bitset_exec`) -/

open scoped LeanQbe.T in
linked_seg_cert! bitsetArm64Cert
  armTarget armLayout armLegalTarget armLabelClean c0BitSetMod
  (hints := live) (chunkSize := 4) (staged := false)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check bitsetArm64Img := bitsetArm64Cert.code exports ["c0_bitset_exec"]

private theorem bitset_arm64_abiClean : abiClean bitsetArm64Cert.code = true := by
  t_kernel_rfl

private theorem bitset_arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + bitsetArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf bitsetArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def bitsetArm64RealRaw : Realization arm64ByteSem c0BitSetUnit :=
  realizeLinked c0BitSetUnit bitsetArm64Cert (by decide)
    bitsetArm64Img.image ["c0_bitset_exec"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat bitsetArm64Img.core))
    (imageHostOf bitsetArm64Img.core) bitsetArm64Img.hosts
    bitset_arm64_abiClean bitset_arm64_noLitAddr

/-- Verified AArch64 `CodeImage` for `c0BitSetUnit`. -/
public def bitsetArm64CodeImage : CodeImage := bitsetArm64Img.image

public theorem bitsetArm64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["c0_bitset_exec"] : List Sym) →
      QbeCallSpec c0BitSetUnit fn abi dom post →
      bitsetArm64CodeImage.Spec arm64ByteSem dom fn abi post := by
  unfold bitsetArm64CodeImage
  exact bitsetArm64RealRaw.lift

/-- Closed host-free AArch64 `byteSem` realization of `c0BitSetUnit` (`<= std3`). -/
@[native_realization] public def bitsetArm64Real :
    Realization arm64ByteSem c0BitSetUnit :=
  Realization.mk bitsetArm64CodeImage ["c0_bitset_exec"] bitsetArm64Real_lift

public theorem bitsetArm64Real_exports :
    bitsetArm64Real.exports = ["c0_bitset_exec"] := by
  unfold bitsetArm64Real; rfl

public theorem bitsetArm64Real_image :
    bitsetArm64Real.image = bitsetArm64CodeImage := by
  unfold bitsetArm64Real; rfl

public theorem bitset_arm64_spec :
    bitsetArm64CodeImage.Spec arm64ByteSem c0BitSetExecDom "c0_bitset_exec"
      c0BitSetExecAbi c0BitSetExecPost :=
  bitsetArm64Real_lift List.mem_cons_self c0BitSetExecProc.spec

public theorem bitset_arm64_consistent {ins : NativeInputs} (hdom : c0BitSetExecDom ins = true) :
    ¬ QbeCallSpec c0BitSetUnit "c0_bitset_exec" c0BitSetExecAbi c0BitSetExecDom
      (fun _ _ => False) :=
  bitsetArm64Real.consistent (P := c0BitSetExecProc)
    (by rw [bitsetArm64Real_exports]; exact List.mem_cons_self) hdom

public theorem bitset_arm64_exists_returns {ins : NativeInputs}
    (hdom : c0BitSetExecDom ins = true) :
    ∃ obs,
      bitsetArm64CodeImage.Returns arm64ByteSem "c0_bitset_exec" c0BitSetExecAbi ins obs ∧
      c0BitSetExecProc.Returns ins obs ∧ c0BitSetExecPost ins obs := by
  change ∃ obs,
    bitsetArm64Real.image.Returns arm64ByteSem "c0_bitset_exec" c0BitSetExecAbi ins obs ∧ _
  exact bitsetArm64Real.exists_returns (P := c0BitSetExecProc)
    (by rw [bitsetArm64Real_exports]; exact List.mem_cons_self) hdom

/-! ## 3. Closed AArch64 Realization of `c0RingBufUnit` (`c0_ring_exec`) -/

open scoped LeanQbe.T in
linked_seg_cert! ringArm64Cert
  armTarget armLayout armLegalTarget armLabelClean c0RingBufMod
  (hints := live) (chunkSize := 4) (staged := false)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check ringArm64Img := ringArm64Cert.code exports ["c0_ring_exec"]

private theorem ring_arm64_abiClean : abiClean ringArm64Cert.code = true := by
  t_kernel_rfl

private theorem ring_arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + ringArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf ringArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def ringArm64RealRaw : Realization arm64ByteSem c0RingBufUnit :=
  realizeLinked c0RingBufUnit ringArm64Cert (by decide)
    ringArm64Img.image ["c0_ring_exec"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat ringArm64Img.core))
    (imageHostOf ringArm64Img.core) ringArm64Img.hosts
    ring_arm64_abiClean ring_arm64_noLitAddr

/-- Verified AArch64 `CodeImage` for `c0RingBufUnit`. -/
public def ringArm64CodeImage : CodeImage := ringArm64Img.image

public theorem ringArm64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["c0_ring_exec"] : List Sym) →
      QbeCallSpec c0RingBufUnit fn abi dom post →
      ringArm64CodeImage.Spec arm64ByteSem dom fn abi post := by
  unfold ringArm64CodeImage
  exact ringArm64RealRaw.lift

/-- Closed host-free AArch64 `byteSem` realization of `c0RingBufUnit` (`<= std3`). -/
@[native_realization] public def ringArm64Real :
    Realization arm64ByteSem c0RingBufUnit :=
  Realization.mk ringArm64CodeImage ["c0_ring_exec"] ringArm64Real_lift

public theorem ringArm64Real_exports :
    ringArm64Real.exports = ["c0_ring_exec"] := by
  unfold ringArm64Real; rfl

public theorem ringArm64Real_image :
    ringArm64Real.image = ringArm64CodeImage := by
  unfold ringArm64Real; rfl

public theorem ring_arm64_spec :
    ringArm64CodeImage.Spec arm64ByteSem c0RingExecDom "c0_ring_exec"
      c0RingExecAbi c0RingExecPost :=
  ringArm64Real_lift List.mem_cons_self c0RingExecProc.spec

public theorem ring_arm64_consistent {ins : NativeInputs} (hdom : c0RingExecDom ins = true) :
    ¬ QbeCallSpec c0RingBufUnit "c0_ring_exec" c0RingExecAbi c0RingExecDom (fun _ _ => False) :=
  ringArm64Real.consistent (P := c0RingExecProc)
    (by rw [ringArm64Real_exports]; exact List.mem_cons_self) hdom

public theorem ring_arm64_exists_returns {ins : NativeInputs} (hdom : c0RingExecDom ins = true) :
    ∃ obs,
      ringArm64CodeImage.Returns arm64ByteSem "c0_ring_exec" c0RingExecAbi ins obs ∧
      c0RingExecProc.Returns ins obs ∧ c0RingExecPost ins obs := by
  change ∃ obs,
    ringArm64Real.image.Returns arm64ByteSem "c0_ring_exec" c0RingExecAbi ins obs ∧ _
  exact ringArm64Real.exists_returns (P := c0RingExecProc)
    (by rw [ringArm64Real_exports]; exact List.mem_cons_self) hdom

/-! ## 4. Closed AArch64 Realization of `c0BinaryHeapUnit` (`c0_bheap_exec`) -/

open scoped LeanQbe.T in
linked_seg_cert! bheapArm64Cert
  armTarget armLayout armLegalTarget armLabelClean c0BinaryHeapMod
  (hints := live) (chunkSize := 4) (staged := false)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check bheapArm64Img := bheapArm64Cert.code exports ["c0_bheap_exec"]

private theorem bheap_arm64_abiClean : abiClean bheapArm64Cert.code = true := by
  t_kernel_rfl

private theorem bheap_arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + bheapArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf bheapArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def bheapArm64RealRaw : Realization arm64ByteSem c0BinaryHeapUnit :=
  realizeLinked c0BinaryHeapUnit bheapArm64Cert (by decide)
    bheapArm64Img.image ["c0_bheap_exec"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat bheapArm64Img.core))
    (imageHostOf bheapArm64Img.core) bheapArm64Img.hosts
    bheap_arm64_abiClean bheap_arm64_noLitAddr

/-- Verified AArch64 `CodeImage` for `c0BinaryHeapUnit`. -/
public def bheapArm64CodeImage : CodeImage := bheapArm64Img.image

public theorem bheapArm64Real_lift :
    ∀ {fn abi dom post},
      fn ∈ (["c0_bheap_exec"] : List Sym) →
      QbeCallSpec c0BinaryHeapUnit fn abi dom post →
      bheapArm64CodeImage.Spec arm64ByteSem dom fn abi post := by
  unfold bheapArm64CodeImage
  exact bheapArm64RealRaw.lift

/-- Closed host-free AArch64 `byteSem` realization of `c0BinaryHeapUnit` (`<= std3`). -/
@[native_realization] public def bheapArm64Real :
    Realization arm64ByteSem c0BinaryHeapUnit :=
  Realization.mk bheapArm64CodeImage ["c0_bheap_exec"] bheapArm64Real_lift

public theorem bheapArm64Real_exports :
    bheapArm64Real.exports = ["c0_bheap_exec"] := by
  unfold bheapArm64Real; rfl

public theorem bheapArm64Real_image :
    bheapArm64Real.image = bheapArm64CodeImage := by
  unfold bheapArm64Real; rfl

public theorem bheap_arm64_spec :
    bheapArm64CodeImage.Spec arm64ByteSem c0BHeapExecDom "c0_bheap_exec"
      c0BHeapExecAbi c0BHeapExecPost :=
  bheapArm64Real_lift List.mem_cons_self c0BHeapExecProc.spec

public theorem bheap_arm64_consistent {ins : NativeInputs} (hdom : c0BHeapExecDom ins = true) :
    ¬ QbeCallSpec c0BinaryHeapUnit "c0_bheap_exec" c0BHeapExecAbi c0BHeapExecDom
      (fun _ _ => False) :=
  bheapArm64Real.consistent (P := c0BHeapExecProc)
    (by rw [bheapArm64Real_exports]; exact List.mem_cons_self) hdom

public theorem bheap_arm64_exists_returns {ins : NativeInputs}
    (hdom : c0BHeapExecDom ins = true) :
    ∃ obs,
      bheapArm64CodeImage.Returns arm64ByteSem "c0_bheap_exec" c0BHeapExecAbi ins obs ∧
      c0BHeapExecProc.Returns ins obs ∧ c0BHeapExecPost ins obs := by
  change ∃ obs,
    bheapArm64Real.image.Returns arm64ByteSem "c0_bheap_exec" c0BHeapExecAbi ins obs ∧ _
  exact bheapArm64Real.exists_returns (P := c0BHeapExecProc)
    (by rw [bheapArm64Real_exports]; exact List.mem_cons_self) hdom

/-! ## 5. Strict `<= std3` Axiom Assertions -/

#assert_std3 arm64ByteSem
#assert_std3 bitsetArm64Real
#assert_std3 bitset_arm64_spec
#assert_std3 bitset_arm64_consistent
#assert_std3 bitset_arm64_exists_returns
#assert_std3 ringArm64Real
#assert_std3 ring_arm64_spec
#assert_std3 ring_arm64_consistent
#assert_std3 ring_arm64_exists_returns
#assert_std3 bheapArm64Real
#assert_std3 bheap_arm64_spec
#assert_std3 bheap_arm64_consistent
#assert_std3 bheap_arm64_exists_returns

end LeanQbeTest.T.StdContainersP2.CertArm64
