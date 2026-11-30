/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.Base

/-!
# Spec for `bv_blast_sub_with_borrow` (`Spec.OpsDivCpop.bv_blast_sub_with_borrow`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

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

theorem bvBlastSubWithBorrowSpec_xfree : bvBlastSubWithBorrowSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
