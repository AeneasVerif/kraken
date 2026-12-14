/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `OpsDivCpop` (`Spec.OpsDivCpop`)

Defines all `9` per-function `OpsDivCpop` contracts together with `specs` matching
`Src.OpsDivCpop.opsDivCpopFns` 1-to-1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

/-- Canonical spec for `bv_blast_ite_into`. -/
@[expose] def bvBlastIteIntoSpec : Spec [i64, i32, i32, i32, i32, i32] [Ty.bool] :=
  fun ⟨h, cond, t_off, f_off, out_off, w, ⟨⟩⟩ m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInv hdr g aigWords htSlots ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
        t_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        f_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        out_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        (0 < w.toNat → (cond >>> 1).toNat < hdr.aig_len.toNat) ∧
          SliceLitsWf hdr litsPool t_off.toNat w.toNat ∧
          SliceLitsWf hdr litsPool f_off.toNat w.toNat ∧
          DisjointSlice out_off.toNat w.toNat t_off.toNat w.toNat ∧
          DisjointSlice out_off.toNat w.toNat f_off.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ ret hdr' g' aigWords' htSlots' litsPool' m',
        hdr.AigFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + 3 * w.toNat →
        AigInv hdr' g' aigWords' htSlots' →
        litsPool'.length = litsPool.length →
        (∀ p, p < out_off.toNat ∨ out_off.toNat + w.toNat ≤ p →
          litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (ret = true ↔ hdr'.oom = 0#32) →
        (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
          (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
          t_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          f_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          out_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          g.A + 1 + g.nodes.size + 3 * w.toNat ≤ hdr.aig_cap.toNat →
          g.nodes.size + 3 * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
        (ret = true →
          SliceLitsWf hdr' litsPool' out_off.toNat w.toNat ∧
          ∀ ρ, sliceVal g' ρ litsPool' out_off.toNat w.toNat =
            if g.evalLit ρ (UInt32.ofBitVec cond) then
              sliceVal g ρ litsPool t_off.toNat w.toNat
            else sliceVal g ρ litsPool f_off.toNat w.toNat) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆
          array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_ite_slice`. -/
@[expose] def bvBlastIteSliceSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun ⟨h, cond, t_off, f_off, w, ⟨⟩⟩ m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInv hdr g aigWords htSlots ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
        t_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        f_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        (0 < w.toNat → (cond >>> 1).toNat < hdr.aig_len.toNat) ∧
          SliceLitsWf hdr litsPool t_off.toNat w.toNat ∧
          SliceLitsWf hdr litsPool f_off.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ ret hdr' g' aigWords' htSlots' litsPool' m',
        hdr.DcBlastFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + 3 * w.toNat →
        AigInv hdr' g' aigWords' htSlots' →
        litsPool'.length = litsPool.length →
        (∀ p, p < hdr.lits_len.toNat → litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
          (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
          t_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          f_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat →
          g.A + 1 + g.nodes.size + 3 * w.toNat ≤ hdr.aig_cap.toNat →
          g.nodes.size + 3 * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32 ∧ hdr'.lits_len = hdr.lits_len) →
        (hdr'.oom = 0#32 →
          ret = hdr.lits_len ∧
          hdr'.lits_len = hdr.lits_len + w ∧
          hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat ∧
          SliceLitsWf hdr' litsPool' ret.toNat w.toNat ∧
          ∀ ρ, sliceVal g' ρ litsPool' ret.toNat w.toNat =
            if g.evalLit ρ (UInt32.ofBitVec cond) then
              sliceVal g ρ litsPool t_off.toNat w.toNat
            else sliceVal g ρ litsPool f_off.toNat w.toNat) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆
          array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_sub_with_borrow`. -/
@[expose] def bvBlastSubWithBorrowSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun ⟨h, a_off, b_off, out_off, w, ⟨⟩⟩ m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInv hdr g aigWords htSlots ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
        a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        b_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        out_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        SliceLitsWf hdr litsPool a_off.toNat w.toNat ∧
          SliceLitsWf hdr litsPool b_off.toNat w.toNat ∧
          DisjointSlice out_off.toNat w.toNat a_off.toNat w.toNat ∧
          DisjointSlice out_off.toNat w.toNat b_off.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ ret hdr' g' aigWords' htSlots' litsPool' m',
        hdr.AigFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + 9 * w.toNat →
        AigInv hdr' g' aigWords' htSlots' →
        litsPool'.length = litsPool.length →
        (∀ p, p < out_off.toNat ∨ out_off.toNat + w.toNat ≤ p →
          litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
          (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
          a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          b_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          out_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          g.A + 1 + g.nodes.size + 9 * w.toNat ≤ hdr.aig_cap.toNat →
          g.nodes.size + 9 * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom ≠ 0#32 → ret = 0#32) →
        (hdr'.oom = 0#32 →
          SliceLitsWf hdr' litsPool' out_off.toNat w.toNat ∧
          (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
          ∀ ρ,
            sliceVal g' ρ litsPool' out_off.toNat w.toNat =
              sliceVal g ρ litsPool a_off.toNat w.toNat -
                sliceVal g ρ litsPool b_off.toNat w.toNat ∧
            g'.evalLit ρ (UInt32.ofBitVec ret) =
              (sliceVal g ρ litsPool a_off.toNat w.toNat).ult
                (sliceVal g ρ litsPool b_off.toNat w.toNat)) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆
          array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_udiv_umod`. -/
@[expose] def bvBlastUdivUmodSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun ⟨h, n_off, d_off, w, want_rem, ⟨⟩⟩ m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInv hdr g aigWords htSlots ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
        n_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        d_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        SliceLitsWf hdr litsPool n_off.toNat w.toNat ∧
          SliceLitsWf hdr litsPool d_off.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ ret hdr' g' aigWords' htSlots' litsPool' m',
        hdr.DcBlastFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat) →
        AigInv hdr' g' aigWords' htSlots' →
        litsPool'.length = litsPool.length →
        (∀ p, p < hdr.lits_len.toNat → litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
          (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
          n_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          d_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          5 * w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat →
          g.A + 1 + g.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat) ≤ hdr.aig_cap.toNat →
          g.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat) ≤ bvMaxGates →
          hdr'.oom = 0#32) →
        (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32 ∧ hdr'.lits_len = hdr.lits_len) →
        (hdr'.oom = 0#32 →
          ret = hdr.lits_len ∧
          hdr'.lits_len = hdr.lits_len + w ∧
          hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat ∧
          SliceLitsWf hdr' litsPool' ret.toNat w.toNat ∧
          ∀ ρ, sliceVal g' ρ litsPool' ret.toNat w.toNat =
            if want_rem ≠ 0#32 then
              sliceVal g ρ litsPool n_off.toNat w.toNat %
                sliceVal g ρ litsPool d_off.toNat w.toNat
            else
              sliceVal g ρ litsPool n_off.toNat w.toNat /
                sliceVal g ρ litsPool d_off.toNat w.toNat) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆
          array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_udiv`. -/
@[expose] def bvBlastUdivSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, n_off, d_off, w, ⟨⟩⟩ m Q X =>
    bvBlastUdivUmodSpec ⟨h, n_off, d_off, w, 0#32, ⟨⟩⟩ m Q X

/-- Canonical spec for `bv_blast_umod`. -/
@[expose] def bvBlastUmodSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, n_off, d_off, w, ⟨⟩⟩ m Q X =>
    bvBlastUdivUmodSpec ⟨h, n_off, d_off, w, 1#32, ⟨⟩⟩ m Q X

/-- Canonical spec for `bv_blast_add_into`. -/
@[expose] def bvBlastAddIntoSpec : Spec [i64, i32, i32, i32, i32] [Ty.bool] :=
  fun ⟨h, a_off, b_off, out_off, w, ⟨⟩⟩ m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInv hdr g aigWords htSlots ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
        a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        b_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        out_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        SliceLitsWf hdr litsPool a_off.toNat w.toNat ∧
          SliceLitsWf hdr litsPool b_off.toNat w.toNat ∧
          DisjointSlice out_off.toNat w.toNat a_off.toNat w.toNat ∧
          DisjointSlice out_off.toNat w.toNat b_off.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ ret hdr' g' aigWords' htSlots' litsPool' m',
        hdr.AigFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + 9 * w.toNat →
        AigInv hdr' g' aigWords' htSlots' →
        litsPool'.length = litsPool.length →
        (∀ p, p < out_off.toNat ∨ out_off.toNat + w.toNat ≤ p →
          litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (ret = true ↔ hdr'.oom = 0#32) →
        (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
          (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
          a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          b_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          out_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          g.A + 1 + g.nodes.size + 9 * w.toNat ≤ hdr.aig_cap.toNat →
          g.nodes.size + 9 * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
        (ret = true →
          SliceLitsWf hdr' litsPool' out_off.toNat w.toNat ∧
          ∀ ρ, sliceVal g' ρ litsPool' out_off.toNat w.toNat =
            sliceVal g ρ litsPool a_off.toNat w.toNat +
              sliceVal g ρ litsPool b_off.toNat w.toNat) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆
          array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_cpop_layer`. -/
@[expose] def bvBlastCpopLayerSpec : Spec [i64, i32, i32, i32, i32] [Ty.bool] :=
  fun ⟨h, in_off, out_off, in_len, w, ⟨⟩⟩ m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInv hdr g aigWords htSlots ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        in_len.toNat * w.toNat < 2 ^ 32 →
        (in_len.toNat + 1) / 2 * w.toNat < 2 ^ 32 →
        (0 < in_len.toNat * w.toNat → hdr.lits_ptr ≠ 0#64) →
        (0 < (in_len.toNat + 1) / 2 * w.toNat → hdr.lits_ptr ≠ 0#64) →
        in_off.toNat + in_len.toNat * w.toNat ≤ hdr.lits_len.toNat →
        out_off.toNat + (in_len.toNat + 1) / 2 * w.toNat ≤ hdr.lits_len.toNat →
        SliceLitsWf hdr litsPool in_off.toNat (in_len.toNat * w.toNat) ∧
          DisjointSlice out_off.toNat ((in_len.toNat + 1) / 2 * w.toNat)
            in_off.toNat (in_len.toNat * w.toNat)) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ ret hdr' g' aigWords' htSlots' litsPool' m',
        hdr.AigFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + (in_len.toNat / 2) * (9 * w.toNat) →
        AigInv hdr' g' aigWords' htSlots' →
        litsPool'.length = litsPool.length →
        (∀ p, p < out_off.toNat ∨ out_off.toNat + (in_len.toNat + 1) / 2 * w.toNat ≤ p →
          litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (ret = true ↔ hdr'.oom = 0#32) →
        (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
          in_len.toNat * w.toNat < 2 ^ 32 →
          (in_len.toNat + 1) / 2 * w.toNat < 2 ^ 32 →
          (0 < in_len.toNat * w.toNat → hdr.lits_ptr ≠ 0#64) →
          (0 < (in_len.toNat + 1) / 2 * w.toNat → hdr.lits_ptr ≠ 0#64) →
          in_off.toNat + in_len.toNat * w.toNat ≤ hdr.lits_len.toNat →
          out_off.toNat + (in_len.toNat + 1) / 2 * w.toNat ≤ hdr.lits_len.toNat →
          g.A + 1 + g.nodes.size + (in_len.toNat / 2) * (9 * w.toNat) ≤ hdr.aig_cap.toNat →
          g.nodes.size + (in_len.toNat / 2) * (9 * w.toNat) ≤ bvMaxGates → hdr'.oom = 0#32) →
        (ret = true →
          SliceLitsWf hdr' litsPool' out_off.toNat ((in_len.toNat + 1) / 2 * w.toNat) ∧
          ∀ ρ, sliceSum g' ρ litsPool' out_off.toNat ((in_len.toNat + 1) / 2) w.toNat =
            sliceSum g ρ litsPool in_off.toNat in_len.toNat w.toNat) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆
          array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical spec for `bv_blast_cpop`. -/
@[expose] def bvBlastCpopSpec : Spec [i64, i32, i32] [i32] :=
  fun ⟨h, a_off, w, ⟨⟩⟩ m Q _X =>
    ∃ hdr g aigWords htSlots litsPool R,
      AigInv hdr g aigWords htSlots ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
        a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        SliceLitsWf hdr litsPool a_off.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ ret hdr' g' aigWords' htSlots' litsPool' m',
        hdr.DcBlastFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + 9 * w.toNat * w.toNat →
        AigInv hdr' g' aigWords' htSlots' →
        litsPool'.length = litsPool.length →
        (∀ p, p < hdr.lits_len.toNat → litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
          (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
          a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
          w.toNat * w.toNat < 2 ^ 32 →
          (w.toNat + 1) / 2 * w.toNat < 2 ^ 32 →
          w.toNat + (if w.toNat ≤ 1 then 0 else
            w.toNat * w.toNat + (w.toNat + 1) / 2 * w.toNat) ≤
            hdr.lits_cap.toNat - hdr.lits_len.toNat →
          g.A + 1 + g.nodes.size + 9 * w.toNat * w.toNat ≤ hdr.aig_cap.toNat →
          g.nodes.size + 9 * w.toNat * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom ≠ 0#32 →
          ret = 0xFFFFFFFF#32 ∧ hdr.lits_len.toNat ≤ hdr'.lits_len.toNat ∧
          (w.toNat * w.toNat < 2 ^ 32 → (w.toNat + 1) / 2 * w.toNat < 2 ^ 32 →
            hdr'.lits_len = hdr.lits_len)) →
        (hdr'.oom = 0#32 →
          ret = hdr.lits_len ∧
          hdr'.lits_len = hdr.lits_len + w ∧
          hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat ∧
          SliceLitsWf hdr' litsPool' ret.toNat w.toNat ∧
          ∀ ρ, sliceVal g' ρ litsPool' ret.toNat w.toNat =
            (sliceVal g ρ litsPool a_off.toNat w.toNat).cpop) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆
          array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical `9`-row `SpecEntry` table matching `Src.OpsDivCpop.opsDivCpopFns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool], bvBlastIteIntoSpec, true⟩
  , ⟨"bv_blast_ite_slice", [i64, i32, i32, i32, i32], [i32], bvBlastIteSliceSpec, true⟩
  , ⟨"bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32], bvBlastSubWithBorrowSpec, true⟩
  , ⟨"bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32], bvBlastUdivUmodSpec, true⟩
  , ⟨"bv_blast_udiv", [i64, i32, i32, i32], [i32], bvBlastUdivSpec, true⟩
  , ⟨"bv_blast_umod", [i64, i32, i32, i32], [i32], bvBlastUmodSpec, true⟩
  , ⟨"bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool], bvBlastAddIntoSpec, true⟩
  , ⟨"bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool], bvBlastCpopLayerSpec, true⟩
  , ⟨"bv_blast_cpop", [i64, i32, i32], [i32], bvBlastCpopSpec, true⟩ ]

end LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
end
