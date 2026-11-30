/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.Base

/-!
# Spec for `bv_full_adder_carry` (`Spec.OpsCore.bv_full_adder_carry`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsCore

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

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

theorem bvFullAdderCarrySpec_xfree : bvFullAdderCarrySpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsCore
