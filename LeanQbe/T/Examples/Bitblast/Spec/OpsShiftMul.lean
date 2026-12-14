/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsShiftMulExterns
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `OpsShiftMul` (`Spec.OpsShiftMul`)

Defines all `12` per-function `OpsShiftMul` contracts together with `specs` matching
`Src.OpsShiftMul.opsShiftMulFns`
1-to-1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

/-- Canonical spec for `bv_copy_lits(h, dst_off, src_off, w)`. -/
@[expose] def bvCopyLitsSpec : Spec [i64, i32, i32, i32] [] :=
  fun ⟨h, dstOff, srcOff, w, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (litsPool : List (BitVec 32)) (R : Mem 64 → Prop),
      litsPool.length < 2 ^ 32 ∧
      dstOff.toNat + w.toNat ≤ litsPool.length ∧
      srcOff.toNat + w.toNat ≤ litsPool.length ∧
      (dstOff.toNat + w.toNat ≤ srcOff.toNat ∨ srcOff.toNat + w.toNat ≤ dstOff.toNat) ∧
      (bvHdrMem h hdr ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ (litsPool' : List (BitVec 32)) (m' : Mem 64),
        litsPool'.length = litsPool.length →
        (∀ p, p < dstOff.toNat ∨ dstOff.toNat + w.toNat ≤ p →
          litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
        (∀ j < w.toNat,
          litsPool'.getD (dstOff.toNat + j) 0#32 = litsPool.getD (srcOff.toNat + j) 0#32) →
        (bvHdrMem h hdr ⋆ array (t := i32) hdr.lits_ptr litsPool' ⋆ R) m' →
        Q ⟨⟩ m'

/-- Canonical spec for `bv_blast_replicate(h, a_off, aw, n)`. -/
@[expose] def bvBlastReplicateSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, aw, n, ⟨⟩⟩ m Q _X =>
    bvLitsPureOpBody h
      (fun hdr => decide (hdr.oom = 0#32 ∧ sliceOkBool hdr aOff aw = true ∧
        aw.toNat * n.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat))
      (BitVec.ofNat 32 (aw.toNat * n.toNat))
      (fun j => aOff.toNat + j % aw.toNat) m Q

/-- Canonical spec for `bv_blast_rotl(h, a_off, w, n)`. -/
@[expose] def bvBlastRotlSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, w, n, ⟨⟩⟩ m Q _X =>
    bvLitsPureOpBody h
      (fun hdr => decide (hdr.oom = 0#32 ∧ sliceOkBool hdr aOff w = true ∧
        w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat))
      w
      (fun j =>
        let r := n.toNat % w.toNat
        aOff.toNat + (if j < r then w.toNat - r + j else j - r))
      m Q

/-- Canonical spec for `bv_blast_rotr(h, a_off, w, n)`. -/
@[expose] def bvBlastRotrSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, w, n, ⟨⟩⟩ m Q _X =>
    bvLitsPureOpBody h
      (fun hdr => decide (hdr.oom = 0#32 ∧ sliceOkBool hdr aOff w = true ∧
        w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat))
      w
      (fun j =>
        let r := n.toNat % w.toNat
        let cut := w.toNat - r
        aOff.toNat + (if j < cut then r + j else j - cut))
      m Q

/-- Canonical spec for `bv_blast_ashrc(h, a_off, w, n)`. -/
@[expose] def bvBlastAshrcSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, w, n, ⟨⟩⟩ m Q _X =>
    bvLitsPureOpBody h
      (fun hdr => decide (hdr.oom = 0#32 ∧ sliceOkBool hdr aOff w = true ∧
        w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat))
      w
      (fun j => aOff.toNat + (if n.toNat + j < w.toNat then n.toNat + j else w.toNat - 1))
      m Q

/-- Canonical spec for `bv_blast_reverse(h, a_off, w)`. -/
@[expose] def bvBlastReverseSpec : Spec [i64, i32, i32] [i32] :=
  fun ⟨h, aOff, w, ⟨⟩⟩ m Q _X =>
    bvLitsPureOpBody h
      (fun hdr => decide (hdr.oom = 0#32 ∧ sliceOkBool hdr aOff w = true ∧
        w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat))
      w
      (fun j => aOff.toNat + (w.toNat - 1 - j))
      m Q

/-- Canonical spec for `bv_blast_shift_var(h, a_off, w, b_off, nw, op)`. -/
@[expose] def bvBlastShiftVarSpec : Spec [i64, i32, i32, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, w, bOff, nw, op, ⟨⟩⟩ m Q _X =>
    bvBlastBinOpSpecBody h aOff w bOff nw
      (decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32)) (bvShiftSem op) false m Q

/-- Canonical spec for `bv_blast_shl(h, a_off, w, b_off, nw)`. -/
@[expose] def bvBlastShlSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, w, bOff, nw, ⟨⟩⟩ m Q _X =>
    bvBlastBinOpSpecBody h aOff w bOff nw true (· <<< ·) false m Q

/-- Canonical spec for `bv_blast_ushr(h, a_off, w, b_off, nw)`. -/
@[expose] def bvBlastUshrSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, w, bOff, nw, ⟨⟩⟩ m Q _X =>
    bvBlastBinOpSpecBody h aOff w bOff nw true (· >>> ·) false m Q

/-- Canonical spec for `bv_blast_ashr(h, a_off, w, b_off, nw)`. -/
@[expose] def bvBlastAshrSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, w, bOff, nw, ⟨⟩⟩ m Q _X =>
    bvBlastBinOpSpecBody h aOff w bOff nw true BitVec.sshiftRight' false m Q

/-- Canonical spec for `bv_blast_mul(h, a_off, b_off, w)`. -/
@[expose] def bvBlastMulSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, bOff, w, ⟨⟩⟩ m Q _X =>
    bvBlastBinOpSpecBody h aOff w bOff w true (· * ·) false m Q

/-- Canonical spec for `bv_blast_clz(h, a_off, w)`. -/
@[expose] def bvBlastClzSpec : Spec [i64, i32, i32] [i32] :=
  fun ⟨h, aOff, w, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (g : Aig) (aigWords : List (BitVec 64))
      (htSlots litsPool : List (BitVec 32)) (R : Mem 64 → Prop),
      AigInv hdr g aigWords htSlots ∧
      litsPool.length = hdr.lits_cap.toNat ∧
      (hdr.oom = 0#32 → sliceOkBool hdr aOff w = true →
        SliceLitsWf g litsPool aOff.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆
        array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
        (aigWords' : List (BitVec 64)) (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
        hdr.OpsFrame hdr' →
        g ≤ g' →
        AigInv hdr' g' aigWords' htSlots' →
        litsPool'.length = litsPool.length →
        hdr.lits_len.toNat ≤ hdr'.lits_len.toNat →
        (hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
        (∀ p < hdr.lits_len.toNat, litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
        (hdr.oom ≠ 0#32 ∨ sliceOkBool hdr aOff w = false → hdr'.oom ≠ 0#32) →
        (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ sliceOkBool hdr aOff w = true ∧
          ret = hdr.lits_len ∧
          hdr'.lits_len = hdr.lits_len + w ∧
          SliceLitsWf g' litsPool' ret.toNat w.toNat ∧
          ∀ (ρ : Nat → Bool) (va : BitVec w.toNat),
            SliceDenotes g ρ (litsSlice litsPool aOff.toNat w.toNat) va →
            SliceDenotes g' ρ (litsSlice litsPool' ret.toNat w.toNat) va.clz) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆
          array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical `12`-row `SpecEntry` table matching `Src.OpsShiftMul.opsShiftMulFns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_copy_lits", [i64, i32, i32, i32], [], bvCopyLitsSpec, true⟩
  , ⟨"bv_blast_replicate", [i64, i32, i32, i32], [i32], bvBlastReplicateSpec, true⟩
  , ⟨"bv_blast_rotl", [i64, i32, i32, i32], [i32], bvBlastRotlSpec, true⟩
  , ⟨"bv_blast_rotr", [i64, i32, i32, i32], [i32], bvBlastRotrSpec, true⟩
  , ⟨"bv_blast_ashrc", [i64, i32, i32, i32], [i32], bvBlastAshrcSpec, true⟩
  , ⟨"bv_blast_reverse", [i64, i32, i32], [i32], bvBlastReverseSpec, true⟩
  , ⟨"bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32], bvBlastShiftVarSpec, true⟩
  , ⟨"bv_blast_shl", [i64, i32, i32, i32, i32], [i32], bvBlastShlSpec, true⟩
  , ⟨"bv_blast_ushr", [i64, i32, i32, i32, i32], [i32], bvBlastUshrSpec, true⟩
  , ⟨"bv_blast_ashr", [i64, i32, i32, i32, i32], [i32], bvBlastAshrSpec, true⟩
  , ⟨"bv_blast_mul", [i64, i32, i32, i32], [i32], bvBlastMulSpec, true⟩
  , ⟨"bv_blast_clz", [i64, i32, i32], [i32], bvBlastClzSpec, true⟩ ]

end LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
end
