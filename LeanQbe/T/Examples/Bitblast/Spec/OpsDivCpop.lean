/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `OpsDivCpop` (`Spec.OpsDivCpop`)

Defines all `9` per-function `OpsDivCpop` contracts together with `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` matching `Src.OpsDivCpop.opsDivCpopFns` 1-to-1.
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

theorem bvBlastIteIntoSpec_xfree : bvBlastIteIntoSpec.XFree := fun _ _ _ _ _ h => h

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

theorem bvBlastIteSliceSpec_xfree : bvBlastIteSliceSpec.XFree := fun _ _ _ _ _ h => h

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

theorem bvBlastSubWithBorrowSpec_xfree : bvBlastSubWithBorrowSpec.XFree := fun _ _ _ _ _ h => h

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

theorem bvBlastUdivUmodSpec_xfree : bvBlastUdivUmodSpec.XFree := fun _ _ _ _ _ h => h

/-- Canonical spec for `bv_blast_udiv`. -/
@[expose] def bvBlastUdivSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, n_off, d_off, w, ⟨⟩⟩ m Q X =>
    bvBlastUdivUmodSpec ⟨h, n_off, d_off, w, 0#32, ⟨⟩⟩ m Q X

theorem bvBlastUdivSpec_xfree : bvBlastUdivSpec.XFree := fun _ _ _ _ _ h => h

/-- Canonical spec for `bv_blast_umod`. -/
@[expose] def bvBlastUmodSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, n_off, d_off, w, ⟨⟩⟩ m Q X =>
    bvBlastUdivUmodSpec ⟨h, n_off, d_off, w, 1#32, ⟨⟩⟩ m Q X

theorem bvBlastUmodSpec_xfree : bvBlastUmodSpec.XFree := fun _ _ _ _ _ h => h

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

theorem bvBlastAddIntoSpec_xfree : bvBlastAddIntoSpec.XFree := fun _ _ _ _ _ h => h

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

theorem bvBlastCpopLayerSpec_xfree : bvBlastCpopLayerSpec.XFree := fun _ _ _ _ _ h => h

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

theorem bvBlastCpopSpec_xfree : bvBlastCpopSpec.XFree := fun _ _ _ _ _ h => h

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

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bvBlastIteIntoSpec_xfree
  · exact bvBlastIteSliceSpec_xfree
  · exact bvBlastSubWithBorrowSpec_xfree
  · exact bvBlastUdivUmodSpec_xfree
  · exact bvBlastUdivSpec_xfree
  · exact bvBlastUmodSpec_xfree
  · exact bvBlastAddIntoSpec_xfree
  · exact bvBlastCpopLayerSpec_xfree
  · exact bvBlastCpopSpec_xfree

theorem mem_bv_blast_ite_into :
    ⟨"bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool],
        bvBlastIteIntoSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem has_bv_blast_ite_into {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_ite_into" bvBlastIteIntoSpec :=
  Env.Sat.has h mem_bv_blast_ite_into bvBlastIteIntoSpec_xfree

theorem mem_bv_blast_ite_slice :
    ⟨"bv_blast_ite_slice", [i64, i32, i32, i32, i32], [i32], bvBlastIteSliceSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_bv_blast_ite_slice {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_ite_slice" bvBlastIteSliceSpec :=
  Env.Sat.has h mem_bv_blast_ite_slice bvBlastIteSliceSpec_xfree

theorem mem_bv_blast_sub_with_borrow :
    ⟨"bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32],
        bvBlastSubWithBorrowSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem has_bv_blast_sub_with_borrow {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_sub_with_borrow" bvBlastSubWithBorrowSpec :=
  Env.Sat.has h mem_bv_blast_sub_with_borrow bvBlastSubWithBorrowSpec_xfree

theorem mem_bv_blast_udiv_umod :
    ⟨"bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32], bvBlastUdivUmodSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_bv_blast_udiv_umod {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_udiv_umod" bvBlastUdivUmodSpec :=
  Env.Sat.has h mem_bv_blast_udiv_umod bvBlastUdivUmodSpec_xfree

theorem mem_bv_blast_udiv :
    ⟨"bv_blast_udiv", [i64, i32, i32, i32], [i32], bvBlastUdivSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_bv_blast_udiv {Γ : Env} (h : Γ.Sat specs) : Γ.Has "bv_blast_udiv" bvBlastUdivSpec :=
  Env.Sat.has h mem_bv_blast_udiv bvBlastUdivSpec_xfree

theorem mem_bv_blast_umod :
    ⟨"bv_blast_umod", [i64, i32, i32, i32], [i32], bvBlastUmodSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem has_bv_blast_umod {Γ : Env} (h : Γ.Sat specs) : Γ.Has "bv_blast_umod" bvBlastUmodSpec :=
  Env.Sat.has h mem_bv_blast_umod bvBlastUmodSpec_xfree

theorem mem_bv_blast_add_into :
    ⟨"bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool], bvBlastAddIntoSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem has_bv_blast_add_into {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_add_into" bvBlastAddIntoSpec :=
  Env.Sat.has h mem_bv_blast_add_into bvBlastAddIntoSpec_xfree

theorem mem_bv_blast_cpop_layer :
    ⟨"bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool],
        bvBlastCpopLayerSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem has_bv_blast_cpop_layer {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_cpop_layer" bvBlastCpopLayerSpec :=
  Env.Sat.has h mem_bv_blast_cpop_layer bvBlastCpopLayerSpec_xfree

theorem mem_bv_blast_cpop :
    ⟨"bv_blast_cpop", [i64, i32, i32], [i32], bvBlastCpopSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_blast_cpop {Γ : Env} (h : Γ.Sat specs) : Γ.Has "bv_blast_cpop" bvBlastCpopSpec :=
  Env.Sat.has h mem_bv_blast_cpop bvBlastCpopSpec_xfree

end LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
end
