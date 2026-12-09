/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

public theorem bv32_mask_00C80000_props (x : BitVec 32)
    (h : (x &&& 0x00C80000#32) = 0#32) :
    (x &&& 0x00800000#32) = 0#32 ∧ (x &&& 0x00080000#32) = 0#32 ∧
    (x &&& 0x00400000#32) = 0#32 ∧ (x &&& 0x00880000#32) = 0#32 := by
  have hbit : ∀ m : BitVec 32, (0x00C80000#32 &&& m) = m → (x &&& m) = 0#32 := fun m hm => by
    have h1 : (x &&& (0x00C80000#32 &&& m)) = 0#32 := by
      rw [← BitVec.and_assoc, h, BitVec.zero_and]
    rwa [hm] at h1
  exact ⟨hbit 0x00800000#32 rfl, hbit 0x00080000#32 rfl,
    hbit 0x00400000#32 rfl, hbit 0x00880000#32 rfl⟩

public theorem bv32_clear_shrk_rsn (hdr : BitVec 32)
    (hng : (hdr &&& 0x00080000#32) = 0#32) :
    let nhdr := hdr &&& ~~~0x00A00000#32
    (nhdr &&& 0x00800000#32) = 0#32 ∧ (nhdr &&& 0x00080000#32) = 0#32 ∧
    (nhdr &&& 0x00880000#32) = 0#32 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.and_assoc, show (~~~0x00A00000#32 &&& 0x00800000#32) = 0#32 from rfl,
      BitVec.and_zero]
  · rw [BitVec.and_assoc,
      show (~~~0x00A00000#32 &&& 0x00080000#32) = 0x00080000#32 from rfl]
    exact hng
  · rw [BitVec.and_assoc,
      show (~~~0x00A00000#32 &&& 0x00880000#32) = 0x00080000#32 from rfl]
    exact hng

public theorem bv32_nhdr_bits (hdr0 : BitVec 32) (hng : (hdr0 &&& 0x00080000#32) = 0#32) :
    let nh := hdr0 &&& ~~~0x00A00000#32
    ((nh ||| 0x00200000#32) &&& 0x00800000#32) = 0#32 ∧
    ((nh ||| 0x00200000#32) &&& 0x00080000#32) = 0#32 ∧
    (nh &&& 0x00880000#32) = 0#32 ∧
    ((nh ||| 0x00200000#32) &&& 0x00880000#32) = 0#32 ∧
    (nh &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32) ∧
    ((nh ||| 0x00200000#32) &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32) := by
  have h1 := bv32_clear_shrk_rsn hdr0 hng
  refine ⟨?_, ?_, h1.2.2, ?_, ?_, ?_⟩
  · rw [BitVec.and_or_distrib_right, h1.1]; rfl
  · rw [BitVec.and_or_distrib_right, h1.2.1]; rfl
  · rw [BitVec.and_or_distrib_right, h1.2.2]; rfl
  · rw [BitVec.and_assoc]; rfl
  · rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
      show (~~~0x00A00000#32 &&& 0x00400000#32) = 0x00400000#32 from rfl,
      show (0x00200000#32 &&& 0x00400000#32) = 0#32 from rfl, BitVec.or_zero]

end LeanQbe.T.Examples.Kissat.Proofs.Collect
