/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
public import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit

/-!
# Shared Arithmetic, Memory-Slicing & Decoder Lemmas (`GrindCheckers.Cutsat.ProofsCommon`)

Reusable pure proof helpers (`<= std3`, zero `sorry`) for both Mode 0 (`i64`/`i128`) and Mode 1
(`LcnfC0BigNum`) WP proofs:
- Signed-magnitude `BitVec 64` arithmetic (`bv64_signed_mag`, `bv64_neg_toInt`,
  `bv64_add_no_ovf_toInt`, `bv64_umul128_nat`, `bv64_addc_nat`, `bv64_subb_nat`,
  `bv64_emod_of_neg_mag`)
- `array64` slicing, single-cell extraction, and `bytes`/`region` ↔ `array64` conversions
- `decodeFastFact`, `decodeFastFacts`, `decodeBnFact`, `sbnSlotWf` preservation lemmas
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.GrindCheckers.Common
open Int.Internal.Linear (Context)

export Common (bv64_signed_mag bv64_add_no_ovf_toInt bv64_neg_toInt
  bv64_toInt_of_lt_pow63 bv64_neg_mag_toInt bv64_neg_add_one_toInt
  bv64_umul128_eq neg_emod_eq array64_split_at array64_slice_out array64_slice_in
  array64_cell_out array64_cell_in exists_words64
  region_to_array64_tail array64_tail_to_region)

/-- `array64 p ws` equals `bytes p (bytes64 ws)`. -/
public theorem array64_eq_bytes_lia (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) : array64 p ws = bytes p (bytes64 ws) :=
  Common.array64_eq_bytes p ws h

/-! ## 1. Decoder Preservation Lemmas -/

public theorem decodeFastFact_coeffs_length (fs : List (BitVec 64)) (nVars stride idx : Nat) :
    (decodeFastFact fs nVars stride idx).coeffs.length = nVars := by
  simp [decodeFastFact]

public theorem decodeFastFact_eq_of_region (fs fs' : List (BitVec 64)) (nVars stride idx : Nat)
    (h : ∀ k, k < stride → fs'.getD (idx * stride + k) 0#64 = fs.getD (idx * stride + k) 0#64)
    (hs : stride = nVars + 3) :
    decodeFastFact fs' nVars stride idx = decodeFastFact fs nVars stride idx := by
  unfold decodeFastFact
  dsimp only
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2]
  congr 1
  apply List.map_congr_left
  intro v hv
  have hvlt : v < nVars := List.mem_range.mp hv
  have hk := h (3 + v) (by omega)
  exact congrArg BitVec.toInt (by simpa [Nat.add_assoc] using hk)

public theorem decodeFastFacts_getD (fs : List (BitVec 64)) (nVars stride maxFacts i : Nat)
    (hi : i < maxFacts) :
    (decodeFastFacts fs nVars stride maxFacts).getD i ⟨99, 0, 0, []⟩ =
      decodeFastFact fs nVars stride i := by
  unfold decodeFastFacts
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

public theorem decodeFastBStack_getD (bs : List (BitVec 64)) (nVars stride maxDepth j : Nat)
    (hj : j < maxDepth) :
    (decodeFastBStack bs nVars stride maxDepth).getD j ⟨0, ⟨99, 0, 0, []⟩⟩ =
      decodeFastFrame bs nVars stride j := by
  unfold decodeFastBStack
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

public theorem decodeFastBStack_length (bs : List (BitVec 64)) (nVars stride maxDepth : Nat) :
    (decodeFastBStack bs nVars stride maxDepth).length = maxDepth := by
  simp [decodeFastBStack]

public theorem decodeBnFact_coeffs_length (fs : List (BitVec 64)) (nVars ss fstr idx : Nat) :
    (decodeBnFact fs nVars ss fstr idx).coeffs.length = nVars := by
  simp [decodeBnFact]

public theorem decodeBnFacts_getD (fs : List (BitVec 64)) (nVars ss fstr maxFacts i : Nat)
    (hi : i < maxFacts) :
    (decodeBnFacts fs nVars ss fstr maxFacts).getD i ⟨99, 0, 0, []⟩ =
      decodeBnFact fs nVars ss fstr i := by
  unfold decodeBnFacts
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

public theorem decodeBnBStack_getD (bs : List (BitVec 64)) (nVars ss fstr maxDepth j : Nat)
    (hj : j < maxDepth) :
    (decodeBnBStack bs nVars ss fstr maxDepth).getD j ⟨0, ⟨99, 0, 0, []⟩⟩ =
      decodeBnFrame bs nVars ss fstr j := by
  unfold decodeBnBStack
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

public theorem decodeBnBStack_length (bs : List (BitVec 64)) (nVars ss fstr maxDepth : Nat) :
    (decodeBnBStack bs nVars ss fstr maxDepth).length = maxDepth := by
  simp [decodeBnBStack]

end LeanQbe.T.Examples.GrindCheckers.Cutsat
