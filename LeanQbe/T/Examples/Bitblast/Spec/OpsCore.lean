/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsCoreTemplates
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `OpsCore` (`Spec.OpsCore`)

Defines all `13` per-function `OpsCore` contracts together with `specs` matching
`Src.OpsCore.opsCoreFns` 1-to-1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsCore

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

/-- Canonical spec for `bv_slice_ok(h, off, w)`. -/
@[expose] def bvSliceOkSpec : Spec [i64, i32, i32] [Ty.bool] :=
  fun (h, off, w, ⟨⟩) m Q _X =>
    ∃ hdr R, (bvHdrMem h hdr ⋆ R) m ∧ Q (sliceBoundsOk hdr off w, ⟨⟩) m

/-- Canonical spec for `bv_blast_extract(h, a_off, aw, start, len)`. -/
@[expose] def bvBlastExtractSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun (h, a_off, aw, start, len, ⟨⟩) m Q _X =>
    ∃ hdr litsPool R,
      (bvHdrMem h hdr ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (litsPool' : List (BitVec 32)) (m' : Mem 64),
        hdr.BlastFrame hdr' →
        hdr'.aig_len = hdr.aig_len →
        litsPool'.length = litsPool.length →
        (∀ i < hdr.lits_len.toNat, litsPool'.getD i 0#32 = litsPool.getD i 0#32) →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → extractValidOk hdr a_off aw len = true →
          len.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ extractValidOk hdr a_off aw len = true ∧
          len.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat ∧
          ret = hdr.lits_len ∧ hdr'.lits_len = hdr.lits_len + len ∧
          ∀ j < len.toNat, litsPool'.getD (ret.toNat + j) 0#32 =
            if start.toNat + j < aw.toNat then
              litsPool.getD (a_off.toNat + (start.toNat + j)) 0#32
            else 0#32) →
        (hdr'.oom ≠ 0#32 → hdr'.lits_len = hdr.lits_len ∧ litsPool' = litsPool ∧
          ret = 0xFFFFFFFF#32) →
        (bvHdrMem h hdr' ⋆ array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_append(h, lhs_off, lw, rhs_off, rw)`. -/
@[expose] def bvBlastAppendSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun (h, lhs_off, lw, rhs_off, rw, ⟨⟩) m Q _X =>
    ∃ hdr litsPool R,
      (bvHdrMem h hdr ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (litsPool' : List (BitVec 32)) (m' : Mem 64),
        hdr.BlastFrame hdr' →
        hdr'.aig_len = hdr.aig_len →
        litsPool'.length = litsPool.length →
        (∀ i < hdr.lits_len.toNat, litsPool'.getD i 0#32 = litsPool.getD i 0#32) →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → sliceBoundsOk hdr lhs_off lw = true →
          sliceBoundsOk hdr rhs_off rw = true →
          lw.toNat + rw.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ sliceBoundsOk hdr lhs_off lw = true ∧
          sliceBoundsOk hdr rhs_off rw = true ∧
          lw.toNat + rw.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat ∧
          ret = hdr.lits_len ∧ hdr'.lits_len = hdr.lits_len + (lw + rw) ∧
          (lw + rw).toNat = lw.toNat + rw.toNat ∧
          (∀ j < rw.toNat,
            litsPool'.getD (ret.toNat + j) 0#32 = litsPool.getD (rhs_off.toNat + j) 0#32) ∧
          (∀ j < lw.toNat,
            litsPool'.getD (ret.toNat + rw.toNat + j) 0#32 =
              litsPool.getD (lhs_off.toNat + j) 0#32)) →
        (hdr'.oom ≠ 0#32 → hdr'.lits_len = hdr.lits_len ∧ litsPool' = litsPool ∧
          ret = 0xFFFFFFFF#32) →
        (bvHdrMem h hdr' ⋆ array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_not(h, a_off, w)`. -/
@[expose] def bvBlastNotSpec : Spec [i64, i32, i32] [i32] :=
  fun (h, a_off, w, ⟨⟩) m Q _X =>
    ∃ hdr litsPool R,
      (bvHdrMem h hdr ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (litsPool' : List (BitVec 32)) (m' : Mem 64),
        hdr.BlastFrame hdr' →
        hdr'.aig_len = hdr.aig_len →
        litsPool'.length = litsPool.length →
        (∀ i < hdr.lits_len.toNat, litsPool'.getD i 0#32 = litsPool.getD i 0#32) →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → sliceBoundsOk hdr a_off w = true →
          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off w = true ∧
          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat ∧
          ret = hdr.lits_len ∧ hdr'.lits_len = hdr.lits_len + w ∧
          ∀ j < w.toNat, litsPool'.getD (ret.toNat + j) 0#32 =
            litsPool.getD (a_off.toNat + j) 0#32 ^^^ 1#32) →
        (hdr'.oom ≠ 0#32 → hdr'.lits_len = hdr.lits_len ∧ litsPool' = litsPool ∧
          ret = 0xFFFFFFFF#32) →
        (bvHdrMem h hdr' ⋆ array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_bin_bitwise(h, a_off, b_off, w, op)`. -/
@[expose] def bvBlastBinBitwiseSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun (h, a_off, b_off, w, op, ⟨⟩) m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInv hdr g aigWords htSlots ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      (hdr.oom = 0#32 → bitwiseOpValid op = true →
        sliceBoundsOk hdr a_off w = true → sliceBoundsOk hdr b_off w = true →
        SliceAigWf hdr.aig_len.toNat litsPool a_off.toNat w.toNat ∧
        SliceAigWf hdr.aig_len.toNat litsPool b_off.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Ref.Aig) (aigWords' : List (BitVec 64))
        (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
        hdr.BlastFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + bitwiseUnitGates op * w.toNat →
        AigInv hdr' g' aigWords' htSlots' →
        litsPool'.length = litsPool.length →
        (∀ i < hdr.lits_len.toNat, litsPool'.getD i 0#32 = litsPool.getD i 0#32) →
        hdr.lits_len.toNat ≤ hdr'.lits_len.toNat →
        hdr'.lits_len.toNat ≤ hdr.lits_len.toNat + w.toNat →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → bitwiseOpValid op = true →
          sliceBoundsOk hdr a_off w = true → sliceBoundsOk hdr b_off w = true →
          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat →
          g.A + 1 + g.nodes.size + bitwiseUnitGates op * w.toNat ≤ hdr.aig_cap.toNat →
          g.nodes.size + bitwiseUnitGates op * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ bitwiseOpValid op = true ∧
          sliceBoundsOk hdr a_off w = true ∧ sliceBoundsOk hdr b_off w = true ∧
          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat ∧
          ret = hdr.lits_len ∧ hdr'.lits_len = hdr.lits_len + w ∧
          SliceAigWf hdr'.aig_len.toNat litsPool' ret.toNat w.toNat ∧
          ∀ j < w.toNat, ∀ ρ : Nat → Bool,
            g'.evalLit ρ (UInt32.ofBitVec (litsPool'.getD (ret.toNat + j) 0#32)) =
              bitwiseOpFn op
                (g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (a_off.toNat + j) 0#32)))
                (g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (b_off.toNat + j) 0#32)))) →
        (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆ array (t := i32) hdr'.lits_ptr litsPool' ⋆
          R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_and(h, a_off, b_off, w)`. -/
@[expose] def bvBlastAndSpec : Spec [i64, i32, i32, i32] [i32] := bvBlastBitwiseSpec (· && ·) 1

/-- Canonical spec for `bv_blast_or(h, a_off, b_off, w)`. -/
@[expose] def bvBlastOrSpec : Spec [i64, i32, i32, i32] [i32] := bvBlastBitwiseSpec (· || ·) 1

/-- Canonical spec for `bv_blast_xor(h, a_off, b_off, w)`. -/
@[expose] def bvBlastXorSpec : Spec [i64, i32, i32, i32] [i32] := bvBlastBitwiseSpec (· ^^ ·) 3

/-- Canonical spec for `bv_full_adder_carry(h, a, b, cin)`. -/
@[expose] def bvFullAdderCarrySpec : Spec [i64, i32, i32, i32] [i32] :=
  fun (h, a, b, cin, ⟨⟩) m Q _X =>
    ∃ hdr g aigWords htSlots R,
      AigInv hdr g aigWords htSlots ∧
      (hdr.oom = 0#32 → (a >>> 1).toNat < hdr.aig_len.toNat ∧
        (b >>> 1).toNat < hdr.aig_len.toNat ∧ (cin >>> 1).toNat < hdr.aig_len.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ R) m ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Ref.Aig) (aigWords' : List (BitVec 64))
        (htSlots' : List (BitVec 32)) (m' : Mem 64),
        hdr.AigFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + 6 →
        AigInv hdr' g' aigWords' htSlots' →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 6 ≤ hdr.aig_cap.toNat →
          g.nodes.size + 6 ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 → hdr.oom = 0#32 ∧ (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
          ∀ ρ : Nat → Bool,
            g'.evalLit ρ (UInt32.ofBitVec ret) =
              (g.evalLit ρ (UInt32.ofBitVec a)).atLeastTwo
                (g.evalLit ρ (UInt32.ofBitVec b)) (g.evalLit ρ (UInt32.ofBitVec cin))) →
        (hdr'.oom ≠ 0#32 → ret = 0#32) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_add(h, a_off, b_off, w)`. -/
@[expose] def bvBlastAddSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun (h, a_off, b_off, w, ⟨⟩) m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInv hdr g aigWords htSlots ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      (hdr.oom = 0#32 → sliceBoundsOk hdr a_off w = true → sliceBoundsOk hdr b_off w = true →
        SliceAigWf hdr.aig_len.toNat litsPool a_off.toNat w.toNat ∧
        SliceAigWf hdr.aig_len.toNat litsPool b_off.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Ref.Aig) (aigWords' : List (BitVec 64))
        (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
        hdr.BlastFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + 12 * w.toNat →
        AigInv hdr' g' aigWords' htSlots' →
        litsPool'.length = litsPool.length →
        (∀ i < hdr.lits_len.toNat, litsPool'.getD i 0#32 = litsPool.getD i 0#32) →
        hdr.lits_len.toNat ≤ hdr'.lits_len.toNat →
        hdr'.lits_len.toNat ≤ hdr.lits_len.toNat + w.toNat →
        (hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
          hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → sliceBoundsOk hdr a_off w = true → sliceBoundsOk hdr b_off w = true →
          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat →
          g.A + 1 + g.nodes.size + 12 * w.toNat ≤ hdr.aig_cap.toNat →
          g.nodes.size + 12 * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off w = true ∧ sliceBoundsOk hdr b_off w = true ∧
          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat ∧
          ret = hdr.lits_len ∧ hdr'.lits_len = hdr.lits_len + w ∧
          SliceAigWf hdr'.aig_len.toNat litsPool' ret.toNat w.toNat ∧
          ∀ (ρ : Nat → Bool) (vA vB : BitVec w.toNat),
            SliceDenotes g ρ (litsSlice litsPool a_off.toNat w.toNat) vA →
            SliceDenotes g ρ (litsSlice litsPool b_off.toNat w.toNat) vB →
            SliceDenotes g' ρ (litsSlice litsPool' ret.toNat w.toNat) (vA + vB)) →
        (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆ array (t := i32) hdr'.lits_ptr litsPool' ⋆
          R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_eq(h, a_off, b_off, w)`. -/
@[expose] def bvBlastEqSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun (h, a_off, b_off, w, ⟨⟩) m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInv hdr g aigWords htSlots ∧
      hdr.lits_len.toNat ≤ litsPool.length ∧
      (hdr.oom = 0#32 → sliceBoundsOk hdr a_off w = true → sliceBoundsOk hdr b_off w = true →
        SliceAigWf hdr.aig_len.toNat litsPool a_off.toNat w.toNat ∧
        SliceAigWf hdr.aig_len.toNat litsPool b_off.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Ref.Aig) (aigWords' : List (BitVec 64))
        (htSlots' : List (BitVec 32)) (m' : Mem 64),
        hdr.AigFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + 4 * w.toNat →
        AigInv hdr' g' aigWords' htSlots' →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → sliceBoundsOk hdr a_off w = true → sliceBoundsOk hdr b_off w = true →
          g.A + 1 + g.nodes.size + 4 * w.toNat ≤ hdr.aig_cap.toNat →
          g.nodes.size + 4 * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off w = true ∧ sliceBoundsOk hdr b_off w = true ∧
          (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
          ∀ ρ : Nat → Bool,
            g'.evalLit ρ (UInt32.ofBitVec ret) =
              decide (∀ j < w.toNat,
                g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (a_off.toNat + j) 0#32)) =
                  g.evalLit ρ (UInt32.ofBitVec (litsPool.getD (b_off.toNat + j) 0#32)))) →
        (hdr'.oom ≠ 0#32 → ret = 0#32) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆ array (t := i32) hdr'.lits_ptr litsPool ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_ult(h, a_off, b_off, w)`. -/
@[expose] def bvBlastUltSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun (h, a_off, b_off, w, ⟨⟩) m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInv hdr g aigWords htSlots ∧
      hdr.lits_len.toNat ≤ litsPool.length ∧
      (hdr.oom = 0#32 → sliceBoundsOk hdr a_off w = true → sliceBoundsOk hdr b_off w = true →
        SliceAigWf hdr.aig_len.toNat litsPool a_off.toNat w.toNat ∧
        SliceAigWf hdr.aig_len.toNat litsPool b_off.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Ref.Aig) (aigWords' : List (BitVec 64))
        (htSlots' : List (BitVec 32)) (m' : Mem 64),
        hdr.AigFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + 6 * w.toNat →
        AigInv hdr' g' aigWords' htSlots' →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → sliceBoundsOk hdr a_off w = true → sliceBoundsOk hdr b_off w = true →
          g.A + 1 + g.nodes.size + 6 * w.toNat ≤ hdr.aig_cap.toNat →
          g.nodes.size + 6 * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off w = true ∧ sliceBoundsOk hdr b_off w = true ∧
          (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
          ∀ (ρ : Nat → Bool) (vA vB : BitVec w.toNat),
            SliceDenotes g ρ (litsSlice litsPool a_off.toNat w.toNat) vA →
            SliceDenotes g ρ (litsSlice litsPool b_off.toNat w.toNat) vB →
            g'.evalLit ρ (UInt32.ofBitVec ret) = vA.ult vB) →
        (hdr'.oom ≠ 0#32 → ret = 0#32) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆ array (t := i32) hdr'.lits_ptr litsPool ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_get_lsb_d(h, a_off, aw, idx)`. -/
@[expose] def bvBlastGetLsbDSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun (h, a_off, aw, idx, ⟨⟩) m Q _X =>
    ∃ hdr litsPool R,
      (bvHdrMem h hdr ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      hdr.lits_len.toNat ≤ litsPool.length ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (m' : Mem 64),
        hdr.AigFrame hdr' →
        hdr'.aig_len = hdr.aig_len →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → sliceBoundsOk hdr a_off aw = true → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off aw = true ∧
          ret = if idx < aw then litsPool.getD (a_off.toNat + idx.toNat) 0#32 else 0#32) →
        (hdr'.oom ≠ 0#32 → ret = 0#32) →
        (bvHdrMem h hdr' ⋆ array (t := i32) hdr'.lits_ptr litsPool ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical `13`-row `SpecEntry` table matching `Src.OpsCore.opsCoreFns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_slice_ok", [i64, i32, i32], [.bool], bvSliceOkSpec, true⟩
  , ⟨"bv_blast_extract", [i64, i32, i32, i32, i32], [i32], bvBlastExtractSpec, true⟩
  , ⟨"bv_blast_append", [i64, i32, i32, i32, i32], [i32], bvBlastAppendSpec, true⟩
  , ⟨"bv_blast_not", [i64, i32, i32], [i32], bvBlastNotSpec, true⟩
  , ⟨"bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32], bvBlastBinBitwiseSpec, true⟩
  , ⟨"bv_blast_and", [i64, i32, i32, i32], [i32], bvBlastAndSpec, true⟩
  , ⟨"bv_blast_or", [i64, i32, i32, i32], [i32], bvBlastOrSpec, true⟩
  , ⟨"bv_blast_xor", [i64, i32, i32, i32], [i32], bvBlastXorSpec, true⟩
  , ⟨"bv_full_adder_carry", [i64, i32, i32, i32], [i32], bvFullAdderCarrySpec, true⟩
  , ⟨"bv_blast_add", [i64, i32, i32, i32], [i32], bvBlastAddSpec, true⟩
  , ⟨"bv_blast_eq", [i64, i32, i32, i32], [i32], bvBlastEqSpec, true⟩
  , ⟨"bv_blast_ult", [i64, i32, i32, i32], [i32], bvBlastUltSpec, true⟩
  , ⟨"bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32], bvBlastGetLsbDSpec, true⟩ ]

end LeanQbe.T.Examples.Bitblast.Spec.OpsCore
end
