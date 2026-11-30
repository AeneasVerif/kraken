/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.Base

/-!
# Spec for `bv_blast_cpop_layer` (`Spec.OpsDivCpop.bv_blast_cpop_layer`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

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

theorem bvBlastCpopLayerSpec_xfree : bvBlastCpopLayerSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
