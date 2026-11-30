/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.Base

/-!
# Spec for `bv_aig_ite` (`Spec.Aig.bv_aig_ite`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Aig

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_aig_ite(h, c, t, f)`. -/
@[expose] def bvAigIteSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, c, t, f, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (g : Aig) (aigWords : List (BitVec 64))
      (htSlots : List (BitVec 32)) (R : Mem 64 → Prop),
      AigInv hdr g aigWords htSlots ∧
      (hdr.oom = 0#32 →
        (c >>> 1).toNat < hdr.aig_len.toNat ∧
        (t >>> 1).toNat < hdr.aig_len.toNat ∧
        (f >>> 1).toNat < hdr.aig_len.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆ R) m ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
        (aigWords' : List (BitVec 64)) (htSlots' : List (BitVec 32)) (m' : Mem 64),
        hdr.AigFrame hdr' →
        g ≤ g' →
        g'.nodes.size ≤ g.nodes.size + 3 →
        AigInv hdr' g' aigWords' htSlots' →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 3 ≤ hdr.aig_cap.toNat →
          g.nodes.size + 3 ≤ bvMaxGates → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
          ∀ ρ : Nat → Bool,
            g'.evalLit ρ (UInt32.ofBitVec ret) =
              cond (g.evalLit ρ (UInt32.ofBitVec c))
                (g.evalLit ρ (UInt32.ofBitVec t))
                (g.evalLit ρ (UInt32.ofBitVec f))) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

theorem bvAigIteSpec_xfree : bvAigIteSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Aig
