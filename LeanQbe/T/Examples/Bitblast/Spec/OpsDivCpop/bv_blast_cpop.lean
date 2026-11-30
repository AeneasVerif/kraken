/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.Base

/-!
# Spec for `bv_blast_cpop` (`Spec.OpsDivCpop.bv_blast_cpop`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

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

theorem bvBlastCpopSpec_xfree : bvBlastCpopSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
