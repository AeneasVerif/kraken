/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.Base

/-!
# Spec for `bv_blast_eq` (`Spec.OpsCore.bv_blast_eq`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsCore

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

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

theorem bvBlastEqSpec_xfree : bvBlastEqSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsCore
