/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Std.Containers.Src.BitSet
import LeanQbe.T.Std.Containers.Src.RingBuf
import LeanQbe.T.Std.Containers.Src.BinaryHeap
import LeanQbe.T.Std.Containers.Spec.BitSet
import LeanQbe.T.Std.Containers.Spec.RingBuf
import LeanQbe.T.Std.Containers.Spec.BinaryHeap
import LeanQbe.T.Std.Containers.Proofs.BitSet
import LeanQbe.T.Std.Containers.Proofs.RingBuf
import LeanQbe.T.Std.Containers.Proofs.BinaryHeap
import LeanQbeTest.T.StdContainersP2.CertX64
import LeanQbeTest.T.StdContainersP2.CertArm64
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.PrintC
import LeanQbe.T.Native.Image
import LeanQbe.T.Native.Portable
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Std.Containers.Src.BitSet
meta import LeanQbe.T.Std.Containers.Src.RingBuf
meta import LeanQbe.T.Std.Containers.Src.BinaryHeap
meta import LeanQbe.T.Std.Containers.Spec.BitSet
meta import LeanQbe.T.Std.Containers.Spec.RingBuf
meta import LeanQbe.T.Std.Containers.Spec.BinaryHeap
meta import LeanQbe.T.Std.Containers.Proofs.BitSet
meta import LeanQbe.T.Std.Containers.Proofs.RingBuf
meta import LeanQbe.T.Std.Containers.Proofs.BinaryHeap
meta import LeanQbeTest.T.StdContainersP2.CertX64
meta import LeanQbeTest.T.StdContainersP2.CertArm64
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.Portable
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Verified P2 Containers (`BitSet`, `RingBuf`, `BinaryHeap`) End-to-End Test Suite

M6 private-import leaf test verifying `c0BitSetMod`, `c0RingBufMod`, `c0BinaryHeapMod`, and
the combined `38`-function `c0ContainersP2Mod`:
1. Module structural checks (`checkAcyclic`, `0` externs/exits, `PrintC` emission) & pure
   kernel invariants (`BitSetWordsMatch`/`bsNextSet`, `ringView`/`ringRot` wrap-around deque
   laws, `IsMinHeap`/`bheapPushList`/`bheapPopList`/`heapifyList` + `List.Perm`).
2. Dual-arch (`x86-64` & `AArch64`) closed `byteSem` `CodeImage.Spec`, consistency, totality,
   and cross-architecture `obsX = obsA` determinism theorems (`<= std3`, `#assert_std3`).
3. `FlatInterp` bit-exact unit + adversarial driver differential tests on `c0ContainersP2Mod`.
4. `FastInterp` (`Verified6.ofSpec` + `.fuse` + `.pack64` + `checkPacked`) differential tests
   backed by formal `runFastInterpPacked_eq_expected` soundness theorems.
5. `PrintC` C99 ASan+UBSan compilation + W^X `mmap` native x86-64 differential parity.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.StdContainersP2Test

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.PrintC
open LeanQbe.T.Std.Containers
open LeanQbe.T.Std.Containers.Src.BitSet
open LeanQbe.T.Std.Containers.Src.RingBuf
open LeanQbe.T.Std.Containers.Src.BinaryHeap
open LeanQbe.T.Std.Containers.Proofs.BitSet
open LeanQbe.T.Std.Containers.Proofs.RingBuf
open LeanQbe.T.Std.Containers.Proofs.BinaryHeap
open LeanQbeTest.T.StdContainersP2.CertX64
open LeanQbeTest.T.StdContainersP2.CertArm64

/-! ## 1. Module Structure, `PrintC` Emission, & Pure Mathematical Invariants (`<= std3`) -/

#guard c0BitSetMod.fns.length == 12
#guard c0RingBufMod.fns.length == 14
#guard c0BinaryHeapMod.fns.length == 12
#guard c0ContainersP2Mod.fns.length == 38
#guard c0BitSetMod.externs.isEmpty && c0BitSetMod.exits.isEmpty
#guard c0RingBufMod.externs.isEmpty && c0RingBufMod.exits.isEmpty
#guard c0BinaryHeapMod.externs.isEmpty && c0BinaryHeapMod.exits.isEmpty
#guard c0ContainersP2Mod.externs.isEmpty && c0ContainersP2Mod.exits.isEmpty
#guard c0BitSetMod.checkAcyclic == true
#guard c0RingBufMod.checkAcyclic == true
#guard c0BinaryHeapMod.checkAcyclic == true
#guard c0ContainersP2Mod.checkAcyclic == true
#guard (ppTHeader c0ContainersP2Mod).isOk
#guard (ppTModule c0ContainersP2Mod).isOk
#guard Spec.BitSet.specs.length == 12
#guard Spec.RingBuf.specs.length == 14
#guard Spec.BinaryHeap.specs.length == 12

theorem bitset_word_inv (bs1 bs2 : List Bool) (code arg : BitVec 64)
    (hlen : bs1.length = bs2.length) (hlt : bs1.length < 2 ^ 58) :
    let r := Spec.BitSet.bitsetExecStep bs1 bs2 code arg
    r.1.length = r.2.1.length ∧ r.1.length < 2 ^ 58 ∧
    (Spec.BitSet.bsNextSet bs1 0 = none →
      ∀ k, k < bs1.length → bs1[k]! = false) := by
  refine ⟨(Spec.BitSet.bitsetExecStep_invariant bs1 bs2 code arg hlen hlt).1,
    (Spec.BitSet.bitsetExecStep_invariant bs1 bs2 code arg hlen hlt).2, fun hnone k hk => ?_⟩
  have hsp := Spec.BitSet.bsNextSet_spec bs1 0
  rw [hnone] at hsp
  exact hsp k (Nat.zero_le _) hk

theorem ring_wrap_deque_inv {slots : List (BitVec 64)} {head len : Nat}
    (v : BitVec 64) (hhead : head < slots.length) (hlen : len < slots.length) :
    let slots1 := slots.set (Spec.RingBuf.ringPhysIdx slots.length head len) v
    let q := Spec.RingBuf.ringView slots head len
    Spec.RingBuf.ringView slots1 head (len + 1) = q ++ [v] ∧
    Spec.RingBuf.ringView slots1 (Spec.RingBuf.ringNextHead slots.length head) len =
      (q ++ [v]).drop 1 ∧
    Spec.RingBuf.ringView (slots.set (Spec.RingBuf.ringPrevHead slots.length head) v)
      (Spec.RingBuf.ringPrevHead slots.length head) (len + 1) = v :: q := by
  dsimp only
  have hpush := Spec.RingBuf.ringView_push_back (slots := slots) (head := head)
    (len := len) v hhead hlen
  have hpop := (Spec.RingBuf.ringView_pop_front
    (slots := slots.set (Spec.RingBuf.ringPhysIdx slots.length head len) v)
    (head := head) (len := len + 1) (by simp [hhead]) (by omega) (by simp; omega)).1
  rw [List.length_set] at hpop
  rw [hpush, Nat.add_sub_cancel] at hpop
  exact ⟨hpush, hpop, Spec.RingBuf.ringView_push_front (slots := slots) (head := head)
    (len := len) v hhead hlen⟩

theorem bheap_push_pop_min_inv {xs : List (BitVec 64)} (x : BitVec 64)
    (h : Spec.BinaryHeap.IsMinHeap xs) :
    let pushed := Spec.BinaryHeap.bheapPushList xs x
    Spec.BinaryHeap.IsMinHeap pushed ∧
    pushed.Perm (xs ++ [x]) ∧
    (∀ y ∈ pushed, pushed[0]! ≤ y) ∧
    Spec.BinaryHeap.IsMinHeap (Spec.BinaryHeap.bheapPopList pushed) := by
  have hmin : Spec.BinaryHeap.IsMinHeap (Spec.BinaryHeap.bheapPushList xs x) :=
    Spec.BinaryHeap.isMinHeap_push x h
  have hperm : (Spec.BinaryHeap.bheapPushList xs x).Perm (xs ++ [x]) := by
    unfold Spec.BinaryHeap.bheapPushList
    exact Spec.BinaryHeap.siftUpList_perm (xs ++ [x]) xs.length
  have hne : Spec.BinaryHeap.bheapPushList xs x ≠ [] := by
    intro heq
    have hl := hperm.length_eq
    rw [heq, List.length_nil, List.length_append, List.length_singleton] at hl
    omega
  exact ⟨hmin, hperm, Spec.BinaryHeap.IsMinHeap.root_le_mem hmin hne,
    Spec.BinaryHeap.isMinHeap_pop hmin⟩

theorem bheap_heapify_inv (xs : List (BitVec 64)) :
    Spec.BinaryHeap.IsMinHeap (Spec.BinaryHeap.heapifyList xs) ∧
    (Spec.BinaryHeap.heapifyList xs).Perm xs ∧
    (xs ≠ [] →
      ∀ y ∈ Spec.BinaryHeap.heapifyList xs, (Spec.BinaryHeap.heapifyList xs)[0]! ≤ y) := by
  have hmin := Spec.BinaryHeap.isMinHeap_heapifyList xs
  have hperm := Spec.BinaryHeap.heapifyList_perm xs
  refine ⟨hmin, hperm, fun hne => ?_⟩
  have hne' : Spec.BinaryHeap.heapifyList xs ≠ [] := by
    intro heq
    exact hne (List.eq_nil_of_length_eq_zero (by simpa [heq] using hperm.length_eq.symm))
  exact Spec.BinaryHeap.IsMinHeap.root_le_mem hmin hne'

/-! ## 2. Closed Dual-Arch (`x86-64` & `AArch64`) `byteSem` Realizations & Determinism -/

theorem bitsetExecDom_of_len {bs : List UInt8}
    (hlen : bs.length + 128 ≤ maxNativeArenaBytes) :
    c0BitSetExecDom #[bs] = true := by
  simp only [c0BitSetExecDom, Bool.and_eq_true, decide_eq_true_eq,
    nativeArenaDom, NativeAbi.guardDom, Array.size_singleton]
  exact ⟨trivial, by decide, by simpa [c0BitSetExecAbi, NativeAbi.ofArgs] using hlen⟩

theorem ringExecDom_of_len {bs : List UInt8}
    (hlen : bs.length + 568 ≤ maxNativeArenaBytes) :
    c0RingExecDom #[bs] = true := by
  simp only [c0RingExecDom, Bool.and_eq_true, decide_eq_true_eq,
    nativeArenaDom, NativeAbi.guardDom, Array.size_singleton]
  exact ⟨trivial, by decide, by simpa [c0RingExecAbi, NativeAbi.ofArgs] using hlen⟩

theorem bheapExecDom_of_len {bs : List UInt8}
    (hlen : bs.length + 560 ≤ maxNativeArenaBytes) :
    c0BHeapExecDom #[bs] = true := by
  simp only [c0BHeapExecDom, Bool.and_eq_true, decide_eq_true_eq,
    nativeArenaDom, NativeAbi.guardDom, Array.size_singleton]
  exact ⟨trivial, by decide, by simpa [c0BHeapExecAbi, NativeAbi.ofArgs] using hlen⟩

theorem dual_bitset_spec :
    bitsetX64CodeImage.Spec x64ByteSem c0BitSetExecDom "c0_bitset_exec"
      c0BitSetExecAbi c0BitSetExecPost ∧
    bitsetArm64CodeImage.Spec arm64ByteSem c0BitSetExecDom "c0_bitset_exec"
      c0BitSetExecAbi c0BitSetExecPost :=
  ⟨bitset_x64_spec, bitset_arm64_spec⟩

theorem dual_ring_spec :
    ringX64CodeImage.Spec x64ByteSem c0RingExecDom "c0_ring_exec"
      c0RingExecAbi c0RingExecPost ∧
    ringArm64CodeImage.Spec arm64ByteSem c0RingExecDom "c0_ring_exec"
      c0RingExecAbi c0RingExecPost :=
  ⟨ring_x64_spec, ring_arm64_spec⟩

theorem dual_bheap_spec :
    bheapX64CodeImage.Spec x64ByteSem c0BHeapExecDom "c0_bheap_exec"
      c0BHeapExecAbi c0BHeapExecPost ∧
    bheapArm64CodeImage.Spec arm64ByteSem c0BHeapExecDom "c0_bheap_exec"
      c0BHeapExecAbi c0BHeapExecPost :=
  ⟨bheap_x64_spec, bheap_arm64_spec⟩

theorem dual_bitset_cross_arch_eq {bs : List UInt8}
    (hlen : bs.length + 128 ≤ maxNativeArenaBytes) {obsX obsA : NativeObs}
    (hrX : bitsetX64CodeImage.Returns x64ByteSem "c0_bitset_exec" c0BitSetExecAbi #[bs] obsX)
    (hrA : bitsetArm64CodeImage.Returns arm64ByteSem "c0_bitset_exec" c0BitSetExecAbi #[bs] obsA) :
    let res := Spec.BitSet.execBitSetModel bs
    obsX = obsA ∧ obsX.rc = res.1 ∧
    obsX.outs = #[Spec.BitSet.u64ToLeBytes res.1 ++ Spec.BitSet.u64ToLeBytes res.2] := by
  have hdom := bitsetExecDom_of_len hlen
  have hpX := CodeImage.post_of_returns bitset_x64_spec hdom hrX
  have hpA := CodeImage.post_of_returns bitset_arm64_spec hdom hrA
  simp only [c0BitSetExecPost, Array.getD] at hpX hpA
  have hobs : obsX = obsA := by
    rcases obsX with ⟨rX, oX⟩; rcases obsA with ⟨rA, oA⟩
    dsimp only at hpX hpA
    rw [hpX.1.trans hpA.1.symm, hpX.2.trans hpA.2.symm]
  exact ⟨hobs, hpX.1, hpX.2⟩

theorem dual_ring_cross_arch_eq {bs : List UInt8}
    (hlen : bs.length + 568 ≤ maxNativeArenaBytes) {obsX obsA : NativeObs}
    (hrX : ringX64CodeImage.Returns x64ByteSem "c0_ring_exec" c0RingExecAbi #[bs] obsX)
    (hrA : ringArm64CodeImage.Returns arm64ByteSem "c0_ring_exec" c0RingExecAbi #[bs] obsA) :
    let res := Spec.RingBuf.execRingModel bs
    obsX = obsA ∧ obsX.rc = res.1 ∧
    obsX.outs = #[Spec.RingBuf.u64ToLeBytes res.1 ++ Spec.RingBuf.u64ToLeBytes res.2] := by
  have hdom := ringExecDom_of_len hlen
  have hpX := CodeImage.post_of_returns ring_x64_spec hdom hrX
  have hpA := CodeImage.post_of_returns ring_arm64_spec hdom hrA
  simp only [c0RingExecPost, Array.getD] at hpX hpA
  have hobs : obsX = obsA := by
    rcases obsX with ⟨rX, oX⟩; rcases obsA with ⟨rA, oA⟩
    dsimp only at hpX hpA
    rw [hpX.1.trans hpA.1.symm, hpX.2.trans hpA.2.symm]
  exact ⟨hobs, hpX.1, hpX.2⟩

theorem dual_bheap_cross_arch_eq {bs : List UInt8}
    (hlen : bs.length + 560 ≤ maxNativeArenaBytes) {obsX obsA : NativeObs}
    (hrX : bheapX64CodeImage.Returns x64ByteSem "c0_bheap_exec" c0BHeapExecAbi #[bs] obsX)
    (hrA : bheapArm64CodeImage.Returns arm64ByteSem "c0_bheap_exec" c0BHeapExecAbi #[bs] obsA) :
    let res := Spec.BinaryHeap.execBHeapModel bs
    obsX = obsA ∧ obsX.rc = res.1 ∧
    obsX.outs = #[Spec.BinaryHeap.u64ToLeBytes res.1 ++ Spec.BinaryHeap.u64ToLeBytes res.2] := by
  have hdom := bheapExecDom_of_len hlen
  have hpX := CodeImage.post_of_returns bheap_x64_spec hdom hrX
  have hpA := CodeImage.post_of_returns bheap_arm64_spec hdom hrA
  simp only [c0BHeapExecPost, Array.getD] at hpX hpA
  have hobs : obsX = obsA := by
    rcases obsX with ⟨rX, oX⟩; rcases obsA with ⟨rA, oA⟩
    dsimp only at hpX hpA
    rw [hpX.1.trans hpA.1.symm, hpX.2.trans hpA.2.symm]
  exact ⟨hobs, hpX.1, hpX.2⟩

theorem dual_bitset_exists_eq {bs : List UInt8} (hlen : bs.length + 128 ≤ maxNativeArenaBytes) :
    ∃ obsX obsA,
      bitsetX64CodeImage.Returns x64ByteSem "c0_bitset_exec" c0BitSetExecAbi #[bs] obsX ∧
      bitsetArm64CodeImage.Returns arm64ByteSem "c0_bitset_exec" c0BitSetExecAbi #[bs] obsA ∧
      obsX = obsA ∧ c0BitSetExecPost #[bs] obsX := by
  obtain ⟨obsX, hrX, _, hpX⟩ := bitset_x64_exists_returns (bitsetExecDom_of_len hlen)
  obtain ⟨obsA, hrA, _, _⟩ := bitset_arm64_exists_returns (bitsetExecDom_of_len hlen)
  exact ⟨obsX, obsA, hrX, hrA, (dual_bitset_cross_arch_eq hlen hrX hrA).1, hpX⟩

theorem dual_ring_exists_eq {bs : List UInt8} (hlen : bs.length + 568 ≤ maxNativeArenaBytes) :
    ∃ obsX obsA,
      ringX64CodeImage.Returns x64ByteSem "c0_ring_exec" c0RingExecAbi #[bs] obsX ∧
      ringArm64CodeImage.Returns arm64ByteSem "c0_ring_exec" c0RingExecAbi #[bs] obsA ∧
      obsX = obsA ∧ c0RingExecPost #[bs] obsX := by
  obtain ⟨obsX, hrX, _, hpX⟩ := ring_x64_exists_returns (ringExecDom_of_len hlen)
  obtain ⟨obsA, hrA, _, _⟩ := ring_arm64_exists_returns (ringExecDom_of_len hlen)
  exact ⟨obsX, obsA, hrX, hrA, (dual_ring_cross_arch_eq hlen hrX hrA).1, hpX⟩

theorem dual_bheap_exists_eq {bs : List UInt8} (hlen : bs.length + 560 ≤ maxNativeArenaBytes) :
    ∃ obsX obsA,
      bheapX64CodeImage.Returns x64ByteSem "c0_bheap_exec" c0BHeapExecAbi #[bs] obsX ∧
      bheapArm64CodeImage.Returns arm64ByteSem "c0_bheap_exec" c0BHeapExecAbi #[bs] obsA ∧
      obsX = obsA ∧ c0BHeapExecPost #[bs] obsX := by
  obtain ⟨obsX, hrX, _, hpX⟩ := bheap_x64_exists_returns (bheapExecDom_of_len hlen)
  obtain ⟨obsA, hrA, _, _⟩ := bheap_arm64_exists_returns (bheapExecDom_of_len hlen)
  exact ⟨obsX, obsA, hrX, hrA, (dual_bheap_cross_arch_eq hlen hrX hrA).1, hpX⟩

/-! ## 3. Verified `FastInterp` (`Verified6.ofSpec` + `.fuse` + `.pack64`) Theorems (`<= std3`) -/

private def bitsetVerified6 {P : Prog} (hc : FastInterp.compile c0BitSetMod = .ok P) :
    Verified6 :=
  (Verified6.ofSpec c0BitSetMod_moduleOk rfl
    (by simp [c0BitSetMod, c0BitSet_fns]) c0BitSetFi6Spec6 hc)

private def ringVerified6 {P : Prog} (hc : FastInterp.compile c0RingBufMod = .ok P) :
    Verified6 :=
  (Verified6.ofSpec c0RingBufMod_moduleOk rfl
    (by simp [c0RingBufMod, c0RingBuf_fns]) c0RingFi6Spec6 hc)

private def bheapVerified6 {P : Prog} (hc : FastInterp.compile c0BinaryHeapMod = .ok P) :
    Verified6 :=
  (Verified6.ofSpec c0BinaryHeapMod_moduleOk rfl
    (by simp [c0BinaryHeapMod, c0BinaryHeap_fns]) c0BHeapFi6Spec6 hc)

private def bheapP2Verified6 {P : Prog} (hc : FastInterp.compile c0ContainersP2Mod = .ok P) :
    Verified6 :=
  (Verified6.ofSpec c0ContainersP2Mod_moduleOk rfl
    (by simp [c0ContainersP2Mod, c0BinaryHeap_fns]) c0BHeapP2Fi6Spec6 hc)

theorem bitsetFastInterp_eq_model {P : Prog} (hc : FastInterp.compile c0BitSetMod = .ok P)
    (opsBA : ByteArray) (workLen : Nat) (hw : 128 ≤ workLen)
    (hFit : opsBA.size + (⟨Array.replicate workLen 0⟩ : ByteArray).size + 16 < USize.size) :
    let V := bitsetVerified6 hc
    let hPre :
        V.Pre opsBA.data.toList (⟨Array.replicate workLen 0⟩ : ByteArray).data.toList 16 := by
      change c0BitSetFi6Pre opsBA.data.toList (Array.replicate workLen (0 : UInt8)).toList 16
      rw [c0BitSetFi6Pre, Array.length_toList, Array.size_replicate]
      exact ⟨hw, by decide⟩
    let exp := Spec.BitSet.execBitSetModel opsBA.data.toList
    runFastInterp V opsBA ⟨Array.replicate workLen 0⟩ 16 hPre hFit =
      (UInt64.ofBitVec exp.1,
        ⟨(Spec.BitSet.u64ToLeBytes exp.1 ++ Spec.BitSet.u64ToLeBytes exp.2).toArray⟩) := by
  intro V hPre exp
  refine runFastInterp_eq_expected V opsBA ⟨Array.replicate workLen 0⟩ 16 hPre hFit
    (fun bs1 _ _ =>
      let r := Spec.BitSet.execBitSetModel bs1
      (r.1, Spec.BitSet.u64ToLeBytes r.1 ++ Spec.BitSet.u64ToLeBytes r.2)) ?_
  intro r m' hpost
  rcases hpost with ⟨hrc, hload⟩
  exact ⟨Spec.BitSet.u64ToLeBytes (Spec.BitSet.execBitSetModel opsBA.data.toList).1 ++
    Spec.BitSet.u64ToLeBytes (Spec.BitSet.execBitSetModel opsBA.data.toList).2, hload,
    Prod.ext hrc rfl⟩

theorem bitsetFastInterpPacked_eq_model {P : Prog}
    (hc : FastInterp.compile c0BitSetMod = .ok P)
    (pp : PackedProg := (bitsetVerified6 hc).pack64)
    (opsBA : ByteArray) (workLen : Nat) (hw : 128 ≤ workLen)
    (hFit : opsBA.size + (⟨Array.replicate workLen 0⟩ : ByteArray).size + 16 < USize.size) :
    let V := bitsetVerified6 hc
    let hPre :
        V.Pre opsBA.data.toList (⟨Array.replicate workLen 0⟩ : ByteArray).data.toList 16 := by
      change c0BitSetFi6Pre opsBA.data.toList (Array.replicate workLen (0 : UInt8)).toList 16
      rw [c0BitSetFi6Pre, Array.length_toList, Array.size_replicate]
      exact ⟨hw, by decide⟩
    runFastInterpPacked V pp opsBA ⟨Array.replicate workLen 0⟩ 16 hPre hFit =
      runFastInterp V opsBA ⟨Array.replicate workLen 0⟩ 16 hPre hFit :=
  runFastInterpPacked_eq (bitsetVerified6 hc) pp opsBA ⟨Array.replicate workLen 0⟩ 16 _ hFit

theorem ringFastInterp_eq_model {P : Prog} (hc : FastInterp.compile c0RingBufMod = .ok P)
    (opsBA : ByteArray) (workLen : Nat) (hw : 568 ≤ workLen)
    (hFit : opsBA.size + (⟨Array.replicate workLen 0⟩ : ByteArray).size + 16 < USize.size) :
    let V := ringVerified6 hc
    let hPre :
        V.Pre opsBA.data.toList (⟨Array.replicate workLen 0⟩ : ByteArray).data.toList 16 := by
      change c0RingFi6Pre opsBA.data.toList (Array.replicate workLen (0 : UInt8)).toList 16
      rw [c0RingFi6Pre, Array.length_toList, Array.size_replicate]
      exact ⟨hw, by decide⟩
    let exp := Spec.RingBuf.execRingModel opsBA.data.toList
    runFastInterp V opsBA ⟨Array.replicate workLen 0⟩ 16 hPre hFit =
      (UInt64.ofBitVec exp.1,
        ⟨(Spec.RingBuf.u64ToLeBytes exp.1 ++ Spec.RingBuf.u64ToLeBytes exp.2).toArray⟩) := by
  intro V hPre exp
  refine runFastInterp_eq_expected V opsBA ⟨Array.replicate workLen 0⟩ 16 hPre hFit
    (fun bs1 _ _ =>
      let r := Spec.RingBuf.execRingModel bs1
      (r.1, Spec.RingBuf.u64ToLeBytes r.1 ++ Spec.RingBuf.u64ToLeBytes r.2)) ?_
  intro r m' hpost
  rcases hpost with ⟨hrc, hload⟩
  exact ⟨Spec.RingBuf.u64ToLeBytes (Spec.RingBuf.execRingModel opsBA.data.toList).1 ++
    Spec.RingBuf.u64ToLeBytes (Spec.RingBuf.execRingModel opsBA.data.toList).2, hload,
    Prod.ext hrc rfl⟩

theorem ringFastInterpPacked_eq_model {P : Prog}
    (hc : FastInterp.compile c0RingBufMod = .ok P)
    (pp : PackedProg := (ringVerified6 hc).pack64)
    (opsBA : ByteArray) (workLen : Nat) (hw : 568 ≤ workLen)
    (hFit : opsBA.size + (⟨Array.replicate workLen 0⟩ : ByteArray).size + 16 < USize.size) :
    let V := ringVerified6 hc
    let hPre :
        V.Pre opsBA.data.toList (⟨Array.replicate workLen 0⟩ : ByteArray).data.toList 16 := by
      change c0RingFi6Pre opsBA.data.toList (Array.replicate workLen (0 : UInt8)).toList 16
      rw [c0RingFi6Pre, Array.length_toList, Array.size_replicate]
      exact ⟨hw, by decide⟩
    runFastInterpPacked V pp opsBA ⟨Array.replicate workLen 0⟩ 16 hPre hFit =
      runFastInterp V opsBA ⟨Array.replicate workLen 0⟩ 16 hPre hFit :=
  runFastInterpPacked_eq (ringVerified6 hc) pp opsBA ⟨Array.replicate workLen 0⟩ 16 _ hFit

theorem bheapP2FastInterp_eq_model {P : Prog} (hc : FastInterp.compile c0ContainersP2Mod = .ok P)
    (opsBA : ByteArray) (workLen : Nat) (hw : 560 ≤ workLen)
    (hFit : opsBA.size + (⟨Array.replicate workLen 0⟩ : ByteArray).size + 16 < USize.size) :
    let V := bheapP2Verified6 hc
    let hPre :
        V.Pre opsBA.data.toList (⟨Array.replicate workLen 0⟩ : ByteArray).data.toList 16 := by
      change c0BHeapFi6Pre opsBA.data.toList (Array.replicate workLen (0 : UInt8)).toList 16
      rw [c0BHeapFi6Pre, Array.length_toList, Array.size_replicate]
      exact ⟨hw, by decide⟩
    let exp := Spec.BinaryHeap.execBHeapModel opsBA.data.toList
    runFastInterp V opsBA ⟨Array.replicate workLen 0⟩ 16 hPre hFit =
      (UInt64.ofBitVec exp.1,
        ⟨(Spec.BinaryHeap.u64ToLeBytes exp.1 ++
          Spec.BinaryHeap.u64ToLeBytes exp.2).toArray⟩) := by
  intro V hPre exp
  refine runFastInterp_eq_expected V opsBA ⟨Array.replicate workLen 0⟩ 16 hPre hFit
    (fun bs1 _ _ =>
      let r := Spec.BinaryHeap.execBHeapModel bs1
      (r.1, Spec.BinaryHeap.u64ToLeBytes r.1 ++ Spec.BinaryHeap.u64ToLeBytes r.2)) ?_
  intro r m' hpost
  rcases hpost with ⟨hrc, hload⟩
  exact ⟨Spec.BinaryHeap.u64ToLeBytes (Spec.BinaryHeap.execBHeapModel opsBA.data.toList).1 ++
    Spec.BinaryHeap.u64ToLeBytes (Spec.BinaryHeap.execBHeapModel opsBA.data.toList).2, hload,
    Prod.ext hrc rfl⟩

theorem bheapP2FastInterpPacked_eq_model {P : Prog}
    (hc : FastInterp.compile c0ContainersP2Mod = .ok P)
    (pp : PackedProg := (bheapP2Verified6 hc).pack64)
    (opsBA : ByteArray) (workLen : Nat) (hw : 560 ≤ workLen)
    (hFit : opsBA.size + (⟨Array.replicate workLen 0⟩ : ByteArray).size + 16 < USize.size) :
    let V := bheapP2Verified6 hc
    let hPre :
        V.Pre opsBA.data.toList (⟨Array.replicate workLen 0⟩ : ByteArray).data.toList 16 := by
      change c0BHeapFi6Pre opsBA.data.toList (Array.replicate workLen (0 : UInt8)).toList 16
      rw [c0BHeapFi6Pre, Array.length_toList, Array.size_replicate]
      exact ⟨hw, by decide⟩
    runFastInterpPacked V pp opsBA ⟨Array.replicate workLen 0⟩ 16 hPre hFit =
      runFastInterp V opsBA ⟨Array.replicate workLen 0⟩ 16 hPre hFit :=
  runFastInterpPacked_eq (bheapP2Verified6 hc) pp opsBA ⟨Array.replicate workLen 0⟩ 16 _ hFit

/-! ## 4. `FlatInterp` & `FastInterp` (`Pack64` + `Fuse`) Runtime Differential Execution -/

meta section

private def encodeOpPairs (ops : List (BitVec 64 × BitVec 64)) : List UInt8 :=
  ops.flatMap fun (c, a) => Spec.BitSet.u64ToLeBytes c ++ Spec.BitSet.u64ToLeBytes a

private def bitsetAdvOps : List (BitVec 64 × BitVec 64) :=
  [ (0#64, 0#64), (0#64, 63#64), (0#64, 64#64), (0#64, 191#64), (0#64, 255#64),
    (0#64, 256#64), (2#64, 191#64), (2#64, 256#64), (3#64, 0#64), (4#64, 65#64),
    (1#64, 191#64), (4#64, 65#64), (5#64, 191#64), (5#64, 255#64), (7#64, 0#64),
    (3#64, 0#64), (6#64, 0#64), (3#64, 0#64), (8#64, 0#64), (3#64, 0#64),
    (9#64, 130#64), (0#64, 129#64), (5#64, 1#64), (6#64, 0#64), (4#64, 2#64), (3#64, 0#64) ]

private def ringAdvOps : List (BitVec 64 × BitVec 64) :=
  let fills := (List.range 66).map fun i => (0#64, BitVec.ofNat 64 (i * 13 + 7))
  let pops := (List.range 20).map fun i =>
    (if i % 2 == 0 then 1#64 else 3#64, 0#64)
  let fronts := (List.range 22).map fun i => (2#64, BitVec.ofNat 64 (i * 101 + 3))
  let peeks := [ (4#64, 0#64), (5#64, 0#64), (5#64, 31#64), (5#64, 63#64),
                 (5#64, 64#64), (7#64, 0#64), (6#64, 0#64), (1#64, 0#64),
                 (3#64, 0#64), (2#64, 999#64), (0#64, 888#64), (7#64, 0#64) ]
  fills ++ pops ++ fronts ++ peeks

private def bheapAdvOps : List (BitVec 64 × BitVec 64) :=
  let raw := (List.range 40).map fun i => (4#64, BitVec.ofNat 64 ((40 - i) * 19 % 97))
  let pushes := [ (0#64, 0#64), (0#64, 0xFFFFFFFFFFFFFFFF#64), (0#64, 1#64), (0#64, 5#64) ]
  let pops := (List.range 20).map fun _ => (1#64, 0#64)
  let more := (List.range 66).map fun i => (0#64, BitVec.ofNat 64 (1000 - i * 11))
  raw ++ [(5#64, 0#64), (2#64, 0#64)] ++ pushes ++ pops ++ [(3#64, 0#64), (2#64, 0#64)] ++
    more ++ [(6#64, 0#64)]

private def expectOk {α : Type} (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def assertEq {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def runFlatCall (mMod : Module) (fn : Sym) (as rs : List Ty)
    (args : Tup Val as) (m0 : Mem 64) (fuel : Nat := 300000) :
    IO (Tup Val rs × Mem 64) :=
  match interpModule mMod fuel fn as rs args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

private def rdU64 (m : Mem 64) (a : BitVec 64) : BitVec 64 :=
  (List.range 8).foldl (fun acc i =>
    let b : BitVec 64 := BitVec.ofNat 64 ((m.get? (a + BitVec.ofNat 64 i)).getD 0).toNat
    acc ||| (b <<< (8 * i))) 0#64

private def mkExecMem (bs : List UInt8) (workSize : Nat) : Mem 64 :=
  ((bs ++ List.replicate (0x3000 - bs.length) 0 ++ List.replicate workSize 0).At 0x1000#64)

private def checkFlatDirectOps : IO Unit := do
  let m0 : Mem 64 := (List.replicate 0x4000 (0 : UInt8)).At 0x1000#64
  let p2 := c0ContainersP2Mod
  -- 1. BitSet multi-word test on c0ContainersP2Mod (nbits = 200 -> 4 words)
  let ((nw1, ()), m1) ← runFlatCall p2 "c0_bitset_init" [i64, i64, i64] [i64]
    (0x1000#64, 0x1100#64, 200#64, ()) m0
  assertEq nw1 4#64 "bitset init nwords=4"
  let (_, m2) ← runFlatCall p2 "c0_bitset_init" [i64, i64, i64] [i64]
    (0x1040#64, 0x1140#64, 200#64, ()) m1
  let ((prev0, ()), m3) ← runFlatCall p2 "c0_bitset_set" [i64, i64] [i64]
    (0x1000#64, 130#64, ()) m2
  assertEq prev0 0#64 "bitset set 130 fresh"
  let ((nx, ()), m4) ← runFlatCall p2 "c0_bitset_next_set" [i64, i64] [i64]
    (0x1000#64, 5#64, ()) m3
  assertEq nx 130#64 "bitset next_set skips empty word1"
  let ((_, ()), m5) ← runFlatCall p2 "c0_bitset_set" [i64, i64] [i64]
    (0x1040#64, 63#64, ()) m4
  let ((_, ()), m6) ← runFlatCall p2 "c0_bitset_set" [i64, i64] [i64]
    (0x1040#64, 130#64, ()) m5
  let ((okU, ()), m7) ← runFlatCall p2 "c0_bitset_union" [i64, i64] [i64]
    (0x1000#64, 0x1040#64, ()) m6
  assertEq okU 1#64 "bitset union ok"
  let ((cntU, ()), m8) ← runFlatCall p2 "c0_bitset_count" [i64] [i64] (0x1000#64, ()) m7
  assertEq cntU 2#64 "bitset count after union = 2"
  -- 2. RingBuf wrap-around cap=5 deque test on c0ContainersP2Mod
  let (_, r0) ← runFlatCall p2 "c0_ring_init" [i64, i64, i64] []
    (0x1200#64, 0x1300#64, 5#64, ()) m8
  let (_, r1) ← runFlatCall p2 "c0_ring_push_back" [i64, i64] [i64] (0x1200#64, 10#64, ()) r0
  let (_, r2) ← runFlatCall p2 "c0_ring_push_back" [i64, i64] [i64] (0x1200#64, 20#64, ()) r1
  let (_, r3) ← runFlatCall p2 "c0_ring_push_back" [i64, i64] [i64] (0x1200#64, 30#64, ()) r2
  let ((okPop, ()), r4) ← runFlatCall p2 "c0_ring_pop_front" [i64, i64] [i64]
    (0x1200#64, 0x1400#64, ()) r3
  assertEq (okPop, rdU64 r4 0x1400#64) (1#64, 10#64) "ring pop_front -> 10"
  let (_, r5) ← runFlatCall p2 "c0_ring_push_front" [i64, i64] [i64] (0x1200#64, 5#64, ()) r4
  let (_, r6) ← runFlatCall p2 "c0_ring_push_back" [i64, i64] [i64] (0x1200#64, 40#64, ()) r5
  let (_, r7) ← runFlatCall p2 "c0_ring_push_back" [i64, i64] [i64] (0x1200#64, 50#64, ()) r6
  let ((fullR, ()), r8) ← runFlatCall p2 "c0_ring_push_back" [i64, i64] [i64]
    (0x1200#64, 60#64, ()) r7
  assertEq fullR 0#64 "ring full push_back rejected"
  let ((okPk, ()), r9) ← runFlatCall p2 "c0_ring_peek_at" [i64, i64, i64] [i64]
    (0x1200#64, 4#64, 0x1400#64, ()) r8
  assertEq (okPk, rdU64 r9 0x1400#64) (1#64, 50#64) "ring wrap peek_at 4 -> 50"
  -- 3. BinaryHeap push & min-extracted pop sort check on c0ContainersP2Mod
  let (_, h0) ← runFlatCall p2 "c0_bheap_init" [i64, i64, i64] []
    (0x1500#64, 0x1600#64, 8#64, ()) r9
  let mut hm := h0
  for v in [42#64, 7#64, 99#64, 1#64, 17#64, 7#64] do
    let ((ok, ()), hm') ← runFlatCall p2 "c0_bheap_push" [i64, i64] [i64] (0x1500#64, v, ()) hm
    assertEq ok 1#64 "bheap push ok"
    hm := hm'
  let mut popped : List (BitVec 64) := []
  for _ in [:6] do
    let ((ok, ()), hm') ← runFlatCall p2 "c0_bheap_pop" [i64, i64] [i64]
      (0x1500#64, 0x1400#64, ()) hm
    assertEq ok 1#64 "bheap pop ok"
    popped := popped ++ [rdU64 hm' 0x1400#64]
    hm := hm'
  assertEq popped [1#64, 7#64, 7#64, 17#64, 42#64, 99#64] "bheap extracted sorted"

private def checkFlatAndFastDrivers : IO Unit := do
  let bsCases : List (List UInt8) :=
    [ [], [1, 2, 3], encodeOpPairs bitsetAdvOps, encodeOpPairs bitsetAdvOps ++ [0xAA, 0xBB, 0xCC] ]
  let rbCases : List (List UInt8) :=
    [ [], [9], encodeOpPairs ringAdvOps, encodeOpPairs ringAdvOps ++ [0x55] ]
  let hpCases : List (List UInt8) :=
    [ [], [42], encodeOpPairs bheapAdvOps, encodeOpPairs bheapAdvOps ++ [0x11, 0x22] ]
  -- FlatInterp driver parity on c0ContainersP2Mod
  for bs in bsCases do
    let mIn := mkExecMem bs 128
    let ((rc, ()), m') ← runFlatCall c0ContainersP2Mod "c0_bitset_exec" [i64, i64, i64, i64]
      [i64] (0x1000#64, BitVec.ofNat 64 bs.length, 0x4000#64, 128#64, ()) mIn 1000000
    let exp := Spec.BitSet.execBitSetModel bs
    assertEq (rc, rdU64 m' 0x4000#64, rdU64 m' 0x4008#64) (exp.1, exp.1, exp.2)
      "FlatInterp c0_bitset_exec parity"
  for bs in rbCases do
    let mIn := mkExecMem bs 568
    let ((rc, ()), m') ← runFlatCall c0ContainersP2Mod "c0_ring_exec" [i64, i64, i64, i64]
      [i64] (0x1000#64, BitVec.ofNat 64 bs.length, 0x4000#64, 568#64, ()) mIn 2000000
    let exp := Spec.RingBuf.execRingModel bs
    assertEq (rc, rdU64 m' 0x4000#64, rdU64 m' 0x4008#64) (exp.1, exp.1, exp.2)
      "FlatInterp c0_ring_exec parity"
  for bs in hpCases do
    let mIn := mkExecMem bs 560
    let ((rc, ()), m') ← runFlatCall c0ContainersP2Mod "c0_bheap_exec" [i64, i64, i64, i64]
      [i64] (0x1000#64, BitVec.ofNat 64 bs.length, 0x4000#64, 560#64, ()) mIn 4000000
    let exp := Spec.BinaryHeap.execBHeapModel bs
    assertEq (rc, rdU64 m' 0x4000#64, rdU64 m' 0x4008#64) (exp.1, exp.1, exp.2)
      "FlatInterp c0_bheap_exec parity"
  -- FastInterp Verified6 + Fuse + Pack64 runtime checks
  match hcB : FastInterp.compile c0BitSetMod,
        hcR : FastInterp.compile c0RingBufMod,
        hcH : FastInterp.compile c0BinaryHeapMod,
        hcP : FastInterp.compile c0ContainersP2Mod with
  | .error e, _, _, _ => throw (IO.userError s!"compile c0BitSetMod: {repr e}")
  | _, .error e, _, _ => throw (IO.userError s!"compile c0RingBufMod: {repr e}")
  | _, _, .error e, _ => throw (IO.userError s!"compile c0BinaryHeapMod: {repr e}")
  | _, _, _, .error e => throw (IO.userError s!"compile c0ContainersP2Mod: {repr e}")
  | .ok _, .ok _, .ok _, .ok _ =>
    let vB := (Verified6.ofSpec c0BitSetMod_moduleOk rfl
      (by simp [c0BitSetMod, c0BitSet_fns]) c0BitSetFi6Spec6 hcB)
    let vR := (Verified6.ofSpec c0RingBufMod_moduleOk rfl
      (by simp [c0RingBufMod, c0RingBuf_fns]) c0RingFi6Spec6 hcR)
    let vH := (Verified6.ofSpec c0BinaryHeapMod_moduleOk rfl
      (by simp [c0BinaryHeapMod, c0BinaryHeap_fns]) c0BHeapFi6Spec6 hcH)
    let vP := (Verified6.ofSpec c0ContainersP2Mod_moduleOk rfl
      (by simp [c0ContainersP2Mod, c0BinaryHeap_fns]) c0BHeapP2Fi6Spec6 hcP)
    let ppB := vB.pack64; let ppR := vR.pack64; let ppH := vH.pack64; let ppP := vP.pack64
    unless checkPacked vB.P ppB && checkPacked vR.P ppR &&
        checkPacked vH.P ppH && checkPacked vP.P ppP do
      throw (IO.userError "checkPacked failed on P2 container bundle")
    for bs in bsCases do
      let opsBA : ByteArray := ⟨bs.toArray⟩
      let workBA : ByteArray := ⟨Array.replicate 128 0⟩
      if hFit : opsBA.size + workBA.size + 16 < USize.size then
        have hPre : vB.Pre opsBA.data.toList workBA.data.toList 16 := by
          change c0BitSetFi6Pre bs (Array.replicate 128 (0 : UInt8)).toList 16
          rw [c0BitSetFi6Pre, Array.length_toList, Array.size_replicate]
          exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        let got := runFastInterpPacked vB ppB opsBA workBA 16 hPre hFit
        let exp := Spec.BitSet.execBitSetModel bs
        let want : List UInt8 := Spec.BitSet.u64ToLeBytes exp.1 ++ Spec.BitSet.u64ToLeBytes exp.2
        assertEq (got.1, got.2.data.toList) (UInt64.ofBitVec exp.1, want)
          "FastInterp BitSet parity"
    for bs in rbCases do
      let opsBA : ByteArray := ⟨bs.toArray⟩
      let workBA : ByteArray := ⟨Array.replicate 568 0⟩
      if hFit : opsBA.size + workBA.size + 16 < USize.size then
        have hPre : vR.Pre opsBA.data.toList workBA.data.toList 16 := by
          change c0RingFi6Pre bs (Array.replicate 568 (0 : UInt8)).toList 16
          rw [c0RingFi6Pre, Array.length_toList, Array.size_replicate]
          exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        let got := runFastInterpPacked vR ppR opsBA workBA 16 hPre hFit
        let exp := Spec.RingBuf.execRingModel bs
        let want : List UInt8 := Spec.RingBuf.u64ToLeBytes exp.1 ++ Spec.RingBuf.u64ToLeBytes exp.2
        assertEq (got.1, got.2.data.toList) (UInt64.ofBitVec exp.1, want)
          "FastInterp RingBuf parity"
    for bs in hpCases do
      let opsBA : ByteArray := ⟨bs.toArray⟩
      let workBA : ByteArray := ⟨Array.replicate 560 0⟩
      if hFit : opsBA.size + workBA.size + 16 < USize.size then
        have hPre : vH.Pre opsBA.data.toList workBA.data.toList 16 := by
          change c0BHeapFi6Pre bs (Array.replicate 560 (0 : UInt8)).toList 16
          rw [c0BHeapFi6Pre, Array.length_toList, Array.size_replicate]
          exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        have hPreP : vP.Pre opsBA.data.toList workBA.data.toList 16 := hPre
        let gotH := runFastInterpPacked vH ppH opsBA workBA 16 hPre hFit
        let gotP := runFastInterpPacked vP ppP opsBA workBA 16 hPreP hFit
        let exp := Spec.BinaryHeap.execBHeapModel bs
        let want : List UInt8 :=
          Spec.BinaryHeap.u64ToLeBytes exp.1 ++ Spec.BinaryHeap.u64ToLeBytes exp.2
        assertEq (gotH.1, gotH.2.data.toList) (UInt64.ofBitVec exp.1, want)
          "FastInterp BinHeap parity"
        assertEq (gotP.1, gotP.2.data.toList) (UInt64.ofBitVec exp.1, want)
          "FastInterp c0ContainersP2Mod BinHeap parity"

#eval checkFlatDirectOps
#eval checkFlatAndFastDrivers

/-! ## 5. `PrintC` C99 + ASan/UBSan + W^X `mmap` Native x86-64 Parity Stress -/

private def formatHexArray (name : String) (bs : ByteArray) : String := Id.run do
  let mut out := s!"static const uint8_t {name}[{bs.size}] = \{\n  "
  for i in [:bs.size] do
    let v := bs[i]!.toNat
    out := out ++ s!"0x{Nat.digitChar (v / 16)}{Nat.digitChar (v % 16)}"
    if i + 1 < bs.size then
      out := out ++ (if (i + 1) % 12 == 0 then ",\n  " else ", ")
  return out ++ "\n};\n"

private def mkStressDriverC (imgB imgR imgH : CodeImage)
    (offB offR offH : Nat) (bsOps rbOps hpOps : List UInt8)
    (expB expR expH : BitVec 64 × BitVec 64) : String :=
  "#define _GNU_SOURCE\n" ++
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include <string.h>\n#include <sys/mman.h>\n#include \"containers_p2.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  formatHexArray "BS_X64_IMG" imgB.text ++ "\n" ++
  formatHexArray "RB_X64_IMG" imgR.text ++ "\n" ++
  formatHexArray "HP_X64_IMG" imgH.text ++ "\n" ++
  formatHexArray "BS_OPS" ⟨bsOps.toArray⟩ ++ "\n" ++
  formatHexArray "RB_OPS" ⟨rbOps.toArray⟩ ++ "\n" ++
  formatHexArray "HP_OPS" ⟨hpOps.toArray⟩ ++ "\n" ++
  "typedef uint64_t (*exec4_fn)(uint64_t, uint64_t, uint64_t, uint64_t);\n\n" ++
  "static void *map_wx(const uint8_t *src, size_t len) {\n" ++
  "  size_t cap = ((len + 4095) / 4096) * 4096;\n" ++
  "  void *p = mmap(NULL, cap ? cap : 4096, PROT_READ | PROT_WRITE,\n" ++
  "                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);\n" ++
  "  if (p == MAP_FAILED) { perror(\"mmap\"); exit(10); }\n" ++
  "  memcpy(p, src, len);\n" ++
  "  if (mprotect(p, cap ? cap : 4096, PROT_READ | PROT_EXEC) != 0) {\n" ++
  "    perror(\"mprotect\"); exit(11);\n" ++
  "  }\n" ++
  "  return p;\n" ++
  "}\n\n" ++
  "int main(void) {\n" ++
  "  /* 1. BitSet C99 direct multi-word (256-bit) stress under ASan+UBSan */\n" ++
  "  uint8_t *b1 = (uint8_t *)malloc(24), *b2 = (uint8_t *)malloc(24);\n" ++
  "  uint64_t *w1 = (uint64_t *)malloc(4 * 8), *w2 = (uint64_t *)malloc(4 * 8);\n" ++
  "  ASSERT(c0_bitset_init((uint64_t)(uintptr_t)b1, (uint64_t)(uintptr_t)w1, 256u) == 4u);\n" ++
  "  ASSERT(c0_bitset_init((uint64_t)(uintptr_t)b2, (uint64_t)(uintptr_t)w2, 256u) == 4u);\n" ++
  "  for (uint64_t i = 0; i < 256u; i += 3u) {\n" ++
  "    ASSERT(c0_bitset_set((uint64_t)(uintptr_t)b1, i) == 0u);\n" ++
  "  }\n" ++
  "  ASSERT(c0_bitset_set((uint64_t)(uintptr_t)b1, 256u) == 0u);\n" ++
  "  ASSERT(c0_bitset_count((uint64_t)(uintptr_t)b1) == 86u);\n" ++
  "  ASSERT(c0_bitset_next_set((uint64_t)(uintptr_t)b1, 64u) == 66u);\n" ++
  "  ASSERT(c0_bitset_set((uint64_t)(uintptr_t)b2, 1u) == 0u);\n" ++
  "  ASSERT(c0_bitset_set((uint64_t)(uintptr_t)b2, 66u) == 0u);\n" ++
  "  ASSERT(c0_bitset_inter((uint64_t)(uintptr_t)b1, (uint64_t)(uintptr_t)b2) == 1u);\n" ++
  "  ASSERT(c0_bitset_count((uint64_t)(uintptr_t)b1) == 1u);\n" ++
  "  free(b1); free(b2); free(w1); free(w2);\n\n" ++
  "  /* 2. RingBuf C99 wrap-around cap=5 deque stress under ASan+UBSan */\n" ++
  "  uint8_t *rh = (uint8_t *)malloc(32);\n" ++
  "  uint64_t *rd = (uint64_t *)malloc(5 * 8), outv = 0;\n" ++
  "  c0_ring_init((uint64_t)(uintptr_t)rh, (uint64_t)(uintptr_t)rd, 5u);\n" ++
  "  for (uint64_t k = 10u; k < 15u; ++k) {\n" ++
  "    ASSERT(c0_ring_push_back((uint64_t)(uintptr_t)rh, k) == 1u);\n" ++
  "  }\n" ++
  "  ASSERT(c0_ring_push_back((uint64_t)(uintptr_t)rh, 99u) == 0u);\n" ++
  "  ASSERT(c0_ring_pop_front((uint64_t)(uintptr_t)rh, (uint64_t)(uintptr_t)&outv) == 1u);\n" ++
  "  ASSERT(outv == 10u);\n" ++
  "  ASSERT(c0_ring_push_back((uint64_t)(uintptr_t)rh, 20u) == 1u);\n" ++
  "  ASSERT(c0_ring_push_front((uint64_t)(uintptr_t)rh, 5u) == 0u);\n" ++
  "  ASSERT(c0_ring_pop_back((uint64_t)(uintptr_t)rh, (uint64_t)(uintptr_t)&outv) == 1u);\n" ++
  "  ASSERT(outv == 20u);\n" ++
  "  ASSERT(c0_ring_push_front((uint64_t)(uintptr_t)rh, 5u) == 1u);\n" ++
  "  ASSERT(c0_ring_peek_at((uint64_t)(uintptr_t)rh, 0u, (uint64_t)(uintptr_t)&outv) == 1u);\n" ++
  "  ASSERT(outv == 5u);\n" ++
  "  free(rh); free(rd);\n\n" ++
  "  /* 3. BinaryHeap C99 push/pop & Floyd heapify min-heap invariant stress */\n" ++
  "  uint8_t *hh = (uint8_t *)malloc(24);\n" ++
  "  uint64_t *hd = (uint64_t *)malloc(64 * 8);\n" ++
  "  c0_bheap_init((uint64_t)(uintptr_t)hh, (uint64_t)(uintptr_t)hd, 64u);\n" ++
  "  for (uint64_t i = 0; i < 64u; ++i) {\n" ++
  "    hd[i] = ((63u - i) * 37u + 11u) % 113u;\n" ++
  "  }\n" ++
  "  *(uint64_t *)(hh + 8) = 64u;\n" ++
  "  c0_bheap_heapify((uint64_t)(uintptr_t)hh);\n" ++
  "  for (size_t i = 0; i < 64u; ++i) {\n" ++
  "    if (2 * i + 1 < 64u) ASSERT(hd[i] <= hd[2 * i + 1]);\n" ++
  "    if (2 * i + 2 < 64u) ASSERT(hd[i] <= hd[2 * i + 2]);\n" ++
  "  }\n" ++
  "  uint64_t prev = 0, cur = 0;\n" ++
  "  for (size_t i = 0; i < 64u; ++i) {\n" ++
  "    ASSERT(c0_bheap_pop((uint64_t)(uintptr_t)hh, (uint64_t)(uintptr_t)&cur) == 1u);\n" ++
  "    if (i > 0) ASSERT(prev <= cur);\n" ++
  "    prev = cur;\n" ++
  "  }\n" ++
  "  ASSERT(c0_bheap_empty((uint64_t)(uintptr_t)hh) == 1u);\n" ++
  "  free(hh); free(hd);\n\n" ++
  "  /* 4. Differential parity: PrintC C99 == Lean Spec Model == Native x86-64 mmap */\n" ++
  "  uint64_t wb[16], wr[71], wh[70];\n" ++
  "  memset(wb, 0, sizeof(wb)); memset(wr, 0, sizeof(wr)); memset(wh, 0, sizeof(wh));\n" ++
  "  uint64_t brc = c0_bitset_exec((uint64_t)(uintptr_t)BS_OPS, sizeof(BS_OPS),\n" ++
  "    (uint64_t)(uintptr_t)wb, sizeof(wb));\n" ++
  "  uint64_t rrc = c0_ring_exec((uint64_t)(uintptr_t)RB_OPS, sizeof(RB_OPS),\n" ++
  "    (uint64_t)(uintptr_t)wr, sizeof(wr));\n" ++
  "  uint64_t hrc = c0_bheap_exec((uint64_t)(uintptr_t)HP_OPS, sizeof(HP_OPS),\n" ++
  "    (uint64_t)(uintptr_t)wh, sizeof(wh));\n" ++
  s!"  ASSERT(brc == {expB.1.toNat}ULL && wb[0] == brc && wb[1] == {expB.2.toNat}ULL);\n" ++
  s!"  ASSERT(rrc == {expR.1.toNat}ULL && wr[0] == rrc && wr[1] == {expR.2.toNat}ULL);\n" ++
  s!"  ASSERT(hrc == {expH.1.toNat}ULL && wh[0] == hrc && wh[1] == {expH.2.toNat}ULL);\n" ++
  "#if defined(__x86_64__)\n" ++
  "  uint8_t *mb = (uint8_t *)map_wx(BS_X64_IMG, sizeof(BS_X64_IMG));\n" ++
  "  uint8_t *mr = (uint8_t *)map_wx(RB_X64_IMG, sizeof(RB_X64_IMG));\n" ++
  "  uint8_t *mh = (uint8_t *)map_wx(HP_X64_IMG, sizeof(HP_X64_IMG));\n" ++
  s!"  exec4_fn nb = (exec4_fn)(mb + {offB});\n" ++
  s!"  exec4_fn nr = (exec4_fn)(mr + {offR});\n" ++
  s!"  exec4_fn nh = (exec4_fn)(mh + {offH});\n" ++
  "  memset(wb, 0, sizeof(wb)); memset(wr, 0, sizeof(wr)); memset(wh, 0, sizeof(wh));\n" ++
  "  ASSERT(nb((uint64_t)(uintptr_t)BS_OPS, sizeof(BS_OPS),\n" ++
  "            (uint64_t)(uintptr_t)wb, sizeof(wb))\n" ++
  s!"    == {expB.1.toNat}ULL && wb[0] == {expB.1.toNat}ULL && wb[1] == {expB.2.toNat}ULL);\n" ++
  "  ASSERT(nr((uint64_t)(uintptr_t)RB_OPS, sizeof(RB_OPS),\n" ++
  "            (uint64_t)(uintptr_t)wr, sizeof(wr))\n" ++
  s!"    == {expR.1.toNat}ULL && wr[0] == {expR.1.toNat}ULL && wr[1] == {expR.2.toNat}ULL);\n" ++
  "  ASSERT(nh((uint64_t)(uintptr_t)HP_OPS, sizeof(HP_OPS),\n" ++
  "            (uint64_t)(uintptr_t)wh, sizeof(wh))\n" ++
  s!"    == {expH.1.toNat}ULL && wh[0] == {expH.1.toNat}ULL && wh[1] == {expH.2.toNat}ULL);\n" ++
  "#endif\n" ++
  "  printf(\"STD_CONTAINERS_P2_ASAN_UBSAN_NATIVE_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let res ← IO.Process.output { cmd := cmd, args := args }
  unless res.exitCode == 0 do
    throw (IO.userError s!"{cmd} failed ({res.exitCode}):\n{res.stdout}\n{res.stderr}")
  return res.stdout

private def runPrintCAndNativeStress : IO Unit := do
  let hSrc ← expectOk (ppTHeader c0ContainersP2Mod)
  let cSrc ← expectOk (ppTModule c0ContainersP2Mod)
  let offB ← match bitsetX64CodeImage.entry? "c0_bitset_exec" with
    | some o => pure o | none => throw (IO.userError "missing c0_bitset_exec")
  let offR ← match ringX64CodeImage.entry? "c0_ring_exec" with
    | some o => pure o | none => throw (IO.userError "missing c0_ring_exec")
  let offH ← match bheapX64CodeImage.entry? "c0_bheap_exec" with
    | some o => pure o | none => throw (IO.userError "missing c0_bheap_exec")
  let bsOps := encodeOpPairs bitsetAdvOps ++ [0xDE, 0xAD]
  let rbOps := encodeOpPairs ringAdvOps ++ [0xBE]
  let hpOps := encodeOpPairs bheapAdvOps ++ [0xEF]
  let expB := Spec.BitSet.execBitSetModel bsOps
  let expR := Spec.RingBuf.execRingModel rbOps
  let expH := Spec.BinaryHeap.execBHeapModel hpOps
  let drvC := mkStressDriverC bitsetX64CodeImage ringX64CodeImage bheapX64CodeImage
    offB offR offH bsOps rbOps hpOps expB expR expH
  let pid ← IO.Process.getPID
  let dir : System.FilePath := s!"/tmp/leanqbe_std_containers_p2_{pid}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "containers_p2.h"
    let cFile := dir / "containers_p2.c"
    let dFile := dir / "stress_drv.c"
    let binFile := dir / "stress_p2"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile dFile drvC
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-g", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined,signed-integer-overflow,shift"
       , "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , cFile.toString, dFile.toString, "-o", binFile.toString ]
    let out ← runCmdChecked binFile.toString #[]
    unless out.trimAscii.toString.endsWith "STD_CONTAINERS_P2_ASAN_UBSAN_NATIVE_OK" do
      throw (IO.userError s!"unexpected C stress output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

#eval runPrintCAndNativeStress

end

/-! ## 6. Strict `#assert_std3` & `AxiomAudit` Verification -/

#assert_std3 Proofs.BitSet.c0BitSetMod_moduleOk
#assert_std3 Proofs.BitSet.c0BitSetExecProc
#assert_std3 Proofs.BitSet.c0BitSetFi6Spec6
#assert_std3 Proofs.RingBuf.c0RingBufMod_moduleOk
#assert_std3 Proofs.RingBuf.c0RingExecProc
#assert_std3 Proofs.RingBuf.c0RingFi6Spec6
#assert_std3 Proofs.BinaryHeap.c0BinaryHeapMod_moduleOk
#assert_std3 Proofs.BinaryHeap.c0BHeapExecProc
#assert_std3 Proofs.BinaryHeap.c0BHeapFi6Spec6
#assert_std3 Proofs.BinaryHeap.c0ContainersP2Mod_moduleOk
#assert_std3 Proofs.BinaryHeap.c0BHeap_p2_callSpec
#assert_std3 Proofs.BinaryHeap.c0BHeapP2Fi6Spec6
#assert_std3 bitset_word_inv
#assert_std3 ring_wrap_deque_inv
#assert_std3 bheap_push_pop_min_inv
#assert_std3 bheap_heapify_inv
#assert_std3 dual_bitset_spec
#assert_std3 dual_ring_spec
#assert_std3 dual_bheap_spec
#assert_std3 dual_bitset_cross_arch_eq
#assert_std3 dual_ring_cross_arch_eq
#assert_std3 dual_bheap_cross_arch_eq
#assert_std3 dual_bitset_exists_eq
#assert_std3 dual_ring_exists_eq
#assert_std3 dual_bheap_exists_eq

run_meta do
  let env ← Lean.getEnv
  for nm in
      [ ``Proofs.BitSet.c0BitSetMod_moduleOk
      , ``Proofs.BitSet.c0BitSetExecProc
      , ``Proofs.BitSet.c0BitSetFi6Spec6
      , ``Proofs.RingBuf.c0RingBufMod_moduleOk
      , ``Proofs.RingBuf.c0RingExecProc
      , ``Proofs.RingBuf.c0RingFi6Spec6
      , ``Proofs.BinaryHeap.c0BinaryHeapMod_moduleOk
      , ``Proofs.BinaryHeap.c0BHeapExecProc
      , ``Proofs.BinaryHeap.c0BHeapFi6Spec6
      , ``Proofs.BinaryHeap.c0ContainersP2Mod_moduleOk
      , ``Proofs.BinaryHeap.c0BHeap_p2_callSpec
      , ``Proofs.BinaryHeap.c0BHeapP2Fi6Spec6
      , ``bitsetX64Real
      , ``bitsetArm64Real
      , ``ringX64Real
      , ``ringArm64Real
      , ``bheapX64Real
      , ``bheapArm64Real
      , ``dual_bitset_cross_arch_eq
      , ``dual_ring_cross_arch_eq
      , ``dual_bheap_cross_arch_eq
      , ``dual_bitset_exists_eq
      , ``dual_ring_exists_eq
      , ``dual_bheap_exists_eq
      , ``bitsetVerified6
      , ``ringVerified6
      , ``bheapVerified6
      , ``bheapP2Verified6
      , ``bitsetFastInterp_eq_model
      , ``bitsetFastInterpPacked_eq_model
      , ``ringFastInterp_eq_model
      , ``ringFastInterpPacked_eq_model
      , ``bheapP2FastInterp_eq_model
      , ``bheapP2FastInterpPacked_eq_model
      ] do
    let axs := (← Lean.collectAxiomsCore nm).axioms
    let badAx := axs.filter fun a => !LeanQbeTest.T.Common.AxiomAudit.allowedStdAxioms.contains a
    if !badAx.isEmpty then
      throwError "Declaration {nm} depends on disallowed axioms: {badAx.toList}"
    let some ci := env.find? nm | throwError "Missing {nm}"
    if ci.isUnsafe then
      throwError "{nm} is unsafe"

end LeanQbeTest.T.StdContainersP2Test
