/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.BRep.Ref.UvArrange
import Init.Data.BitVec.Lemmas
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Mathematical Soundness Lemmas for Stage 2a 2D UV Arrangement
  (`BRep/Proofs/UvArrangeMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 bv_decide`, `0 native_decide`, `#assert_std3` on every
public theorem) mathematical lemmas supporting `BRep/Proofs/UvArrangeWp.lean`:
1. Order-key saturating ULP widening: containment (`old ⊆ new`), order preservation, monotonicity.
2. Branchless two's-complement abs & exact 128-bit signed product equality over `ℤ`.
3. Exact 2D collinearity & forward monotonicity ↔ strict 2D betweenness & exact strict convex
   combination in `ℤ²`.
4. Arena-indirect DCEL twin-involution injectivity & `UV_POLE_EDGE` 2D retention corollary.
5. CW hole-nesting lowest-slab probe uniqueness.
6. UV face loop edge-sum prefix arithmetic & outer-loop uniqueness.
7. Coplanar sub-face merge exact `Set3` union preservation & 1-chain twin-seam flux cancellation.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Order-Key Finiteness & Saturating Outward ULP Widening -/

private theorem bv64_and_msb_ne_zero_iff_uv (k : BitVec 64) :
    ((k &&& 0x8000000000000000#64) != 0#64) = decide (2 ^ 63 ≤ k.toNat) := by
  have hlt := k.isLt
  have hmsb : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 := by decide
  have hbit : ∀ i : Fin 64,
      (0x8000000000000000#64 : BitVec 64).getLsbD i.val = decide (i.val = 63) := by decide
  have h63 : k.getLsbD 63 = decide (2 ^ 63 ≤ k.toNat) := by
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
    by_cases h : 2 ^ 63 ≤ k.toNat
    · have hd : k.toNat / 2 ^ 63 = 1 := by omega
      simp [h, hd]
    · have hd : k.toNat / 2 ^ 63 = 0 := by omega
      simp [h, hd]
  by_cases h : 2 ^ 63 ≤ k.toNat
  · simp only [h, decide_true, bne_iff_ne]
    intro heq
    have h63' := congrArg (fun x : BitVec 64 => x.getLsbD 63) heq
    simp only [BitVec.getLsbD_and, hbit ⟨63, by decide⟩, decide_true, Bool.and_true,
      h63, h] at h63'
    exact absurd h63' (by decide)
  · simp only [h, decide_false, bne_eq_false_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, hbit ⟨i, hi⟩]
    by_cases hi63 : i = 63
    · subst hi63; simp only [decide_true, Bool.and_true, h63, h, decide_false, BitVec.getLsbD_zero]
    · simp only [hi63, decide_false, Bool.and_false, BitVec.getLsbD_zero]

private theorem bv64_xor_msb_toNat_uv {k : BitVec 64} (hge : 2 ^ 63 ≤ k.toNat) :
    (k ^^^ 0x8000000000000000#64).toNat = k.toNat - 2 ^ 63 := by
  have hlt := k.isLt
  have hsum : (k ^^^ 0x8000000000000000#64) = k - 0x8000000000000000#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hsub : (k - 0x8000000000000000#64).toNat = k.toNat - 2 ^ 63 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hge)]; rfl
    have hbit : ∀ j : Fin 64,
        (0x8000000000000000#64 : BitVec 64).getLsbD j.val = decide (j.val = 63) := by decide
    rw [BitVec.getLsbD_xor, hbit ⟨i, hi⟩]
    simp only [BitVec.getLsbD, hsub, Nat.testBit, Nat.shiftRight_eq_div_pow]
    by_cases hi63 : i = 63
    · subst hi63
      have hd1 : k.toNat / 2 ^ 63 = 1 := by omega
      have hd2 : (k.toNat - 2 ^ 63) / 2 ^ 63 = 0 := by omega
      simp [hd1, hd2]
    · simp only [hi63, decide_false, Bool.xor_false]
      have hpow : 2 ^ 63 = 2 ^ i * (2 * 2 ^ (62 - i)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']
        congr 1; omega
      have hdiv : (k.toNat - 2 ^ 63) / 2 ^ i = k.toNat / 2 ^ i - 2 * 2 ^ (62 - i) := by
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
        have h1 : k.toNat = (k.toNat - 2 ^ 63) + 2 ^ 63 := by omega
        have h2 := Nat.add_mul_div_left (k.toNat - 2 ^ 63) (2 * 2 ^ (62 - i)) hpos
        rw [← hpow, ← h1] at h2
        exact Nat.eq_sub_of_add_eq h2.symm
      have hge2 : 2 * 2 ^ (62 - i) ≤ k.toNat / 2 ^ i := by
        have h1 : 2 ^ i * (2 * 2 ^ (62 - i)) ≤ k.toNat := by rw [← hpow]; exact hge
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
        have := Nat.div_le_div_right (c := 2 ^ i) h1
        rwa [Nat.mul_div_cancel_left _ hpos] at this
      rw [hdiv]
      have hmod : (k.toNat / 2 ^ i - 2 * 2 ^ (62 - i)) % 2 = (k.toNat / 2 ^ i) % 2 := by omega
      rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
  rw [hsum, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hge)]; rfl

private theorem f64BitsIsFinite_iff_mod (u : BitVec 64) :
    f64BitsIsFinite u = true ↔ u.toNat % 2 ^ 63 < 0x7FF0000000000000 := by
  unfold f64BitsIsFinite f64ExpBits
  rw [decide_eq_true_eq, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h7ff : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
  rw [h7ff, Nat.and_two_pow_sub_one_eq_mod]
  have hdiv : (u.toNat / 2 ^ 52) % 2 ^ 11 = (u.toNat % 2 ^ 63) / 2 ^ 52 := by
    have h63 : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
    have hmod := Nat.div_add_mod u.toNat (2 ^ 63)
    have hlt := Nat.mod_lt u.toNat (show 0 < 2 ^ 63 by decide)
    have h1 : u.toNat / 2 ^ 52 = (u.toNat / 2 ^ 63) * 2 ^ 11 + (u.toNat % 2 ^ 63) / 2 ^ 52 := by
      have hsplit : u.toNat = u.toNat % 2 ^ 63 + 2 ^ 52 * ((u.toNat / 2 ^ 63) * 2 ^ 11) := by
        calc u.toNat = 2 ^ 63 * (u.toNat / 2 ^ 63) + u.toNat % 2 ^ 63 := hmod.symm
          _ = u.toNat % 2 ^ 63 + 2 ^ 52 * ((u.toNat / 2 ^ 63) * 2 ^ 11) := by
            rw [h63, Nat.add_comm, Nat.mul_assoc, Nat.mul_comm (2 ^ 11)]
      conv => lhs; rw [hsplit, Nat.add_mul_div_left _ _ (show 0 < 2 ^ 52 by decide), Nat.add_comm]
    rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
    exact Nat.div_lt_of_lt_mul (by rw [← h63]; exact hlt)
  rw [hdiv]
  have hc : 0x7FF0000000000000 = 2047 * 2 ^ 52 := by decide
  rw [hc]
  have h52 : 0 < 2 ^ 52 := by decide
  constructor
  · intro h; omega
  · intro h; exact Nat.div_lt_of_lt_mul (by omega)

/-- Exact characterization of canonical finite IEEE-754 order-keys:
`keyIsFinite k = true ↔ k ∈ [KEY_NEG_DBL_MAX, KEY_POS_DBL_MAX] \ {0x7FFFFFFFFFFFFFFF}`. -/
public theorem keyIsFinite_iff_bounds (k : BitVec 64) :
    keyIsFinite k = true ↔ keyNegDblMax ≤ k ∧ k ≤ keyPosDblMax ∧ k ≠ keyNegZero := by
  unfold keyIsFinite keyToF64Bits keyNegDblMax keyPosDblMax keyNegZero
  rw [Bool.and_eq_true, bne_iff_ne]
  have hlt := k.isLt
  have hloN : (0x0010000000000000#64 : BitVec 64).toNat = 0x0010000000000000 := rfl
  have hhiN : (0xFFEFFFFFFFFFFFFF#64 : BitVec 64).toNat = 0xFFEFFFFFFFFFFFFF := rfl
  have hzN : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 := by decide
  have hnzN : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
  by_cases hmid : k == 0x8000000000000000#64
  · have hk : k = 0x8000000000000000#64 := eq_of_beq hmid
    subst hk; decide
  · simp only [hmid, Bool.false_eq_true, ↓reduceIte, bv64_and_msb_ne_zero_iff_uv]
    by_cases hge : 2 ^ 63 ≤ k.toNat
    · simp only [hge, decide_true, ↓reduceIte, f64BitsIsFinite_iff_mod,
        bv64_xor_msb_toNat_uv hge, Nat.mod_eq_of_lt (show k.toNat - 2 ^ 63 < 2 ^ 63 by omega),
        BitVec.le_def, hloN, hhiN]
      have hne : k ≠ 0x7FFFFFFFFFFFFFFF#64 := fun heq => by
        have := congrArg BitVec.toNat heq; rw [hnzN] at this; omega
      constructor
      · rintro ⟨_, hltF⟩; exact ⟨by omega, by omega, hne⟩
      · rintro ⟨_, hle, _⟩; exact ⟨hne, by omega⟩
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, f64BitsIsFinite_iff_mod,
        BitVec.le_def, hloN, hhiN]
      have hnotN : (~~~k).toNat = 2 ^ 64 - 1 - k.toNat := by
        rw [BitVec.toNat_not]
      rw [hnotN]
      have hmod : (2 ^ 64 - 1 - k.toNat) % 2 ^ 63 = 2 ^ 63 - 1 - k.toNat := by omega
      rw [hmod]
      constructor
      · rintro ⟨hne, hltF⟩; exact ⟨by omega, by omega, hne⟩
      · rintro ⟨hle, _, hne⟩; exact ⟨hne, by omega⟩

private def keyToDense (n : Nat) : Nat :=
  if 0x8000000000000000 ≤ n then n - 1 else n

private def denseToKey (n : Nat) : Nat :=
  if 0x7FFFFFFFFFFFFFFF ≤ n then n + 1 else n

private theorem keyToDense_mono {n1 n2 : Nat} (hle : n1 ≤ n2) :
    keyToDense n1 ≤ keyToDense n2 := by
  unfold keyToDense; split <;> split <;> omega

private theorem denseToKey_mono {a b : Nat} (hle : a ≤ b) :
    denseToKey a ≤ denseToKey b := by
  unfold denseToKey; split <;> split <;> omega

private theorem denseToKey_keyToDense {n : Nat} (hne : n ≠ 0x7FFFFFFFFFFFFFFF) :
    denseToKey (keyToDense n) = n := by
  unfold denseToKey keyToDense; split <;> split <;> omega

private theorem denseToKey_bounds {r : Nat}
    (hlo : 0x0010000000000000 ≤ r) (hhi : r ≤ 0xFFEFFFFFFFFFFFFE) :
    0x0010000000000000 ≤ denseToKey r ∧ denseToKey r ≤ 0xFFEFFFFFFFFFFFFF ∧
    denseToKey r ≠ 0x7FFFFFFFFFFFFFFF := by
  unfold denseToKey; split <;> omega

private theorem keySubSat_toNat_eq {k : BitVec 64} (hk : keyIsFinite k = true) (d : BitVec 64) :
    (keySubSat k d).toNat =
      let k' := keyToDense k.toNat
      denseToKey
        (if d.toNat < k' - 0x0010000000000000 then k' - d.toNat else 0x0010000000000000) := by
  rw [keyIsFinite_iff_bounds] at hk
  obtain ⟨hlo, hhi, hne⟩ := hk
  have hloN : keyNegDblMax.toNat = 0x0010000000000000 := rfl
  have hhiN : keyPosDblMax.toNat = 0xFFEFFFFFFFFFFFFF := rfl
  have hzN : keyPosZero.toNat = 0x8000000000000000 := rfl
  have hnzN : keyNegZero.toNat = 0x7FFFFFFFFFFFFFFF := rfl
  rw [BitVec.le_def, hloN] at hlo
  rw [BitVec.le_def, hhiN] at hhi
  have hneN : k.toNat ≠ 0x7FFFFFFFFFFFFFFF := fun h =>
    hne (BitVec.eq_of_toNat_eq (by rw [h, hnzN]))
  dsimp only; unfold keySubSat
  by_cases hkle : k ≤ keyNegDblMax
  · have hkEq : k.toNat = 0x0010000000000000 := by
      have := BitVec.le_def.mp hkle; rw [hloN] at this; omega
    simp only [hkle, ↓reduceIte, hloN, hkEq]
    have hkd : keyToDense 0x0010000000000000 = 0x0010000000000000 := rfl
    rw [hkd]; simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceIte]; rfl
  · simp only [hkle, ↓reduceIte]
    have hkgt : 0x0010000000000000 < k.toNat := by
      have : ¬ k.toNat ≤ 0x0010000000000000 := fun h => hkle (BitVec.le_def.mpr h); omega
    have hkm : (k - keyNegDblMax).toNat = k.toNat - 0x0010000000000000 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hloN]; omega)), hloN]
    by_cases hkz : 0x8000000000000000 ≤ k.toNat
    · have hkDense : keyToDense k.toNat = k.toNat - 1 := by
        unfold keyToDense; simp [hkz]
      rw [hkDense]
      by_cases hdl : d < k - keyNegDblMax
      · have hdlN : d.toNat < k.toNat - 0x0010000000000000 := by
          have := BitVec.lt_def.mp hdl; rwa [hkm] at this
        have hkd : (k - d).toNat = k.toNat - d.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
        simp only [hdl, ↓reduceIte]
        by_cases hrz : k.toNat - d.toNat < 0x8000000000000000
        · have hcr : keyPosZero ≤ k ∧ k - d < keyPosZero :=
            ⟨BitVec.le_def.mpr (by rw [hzN]; omega), BitVec.lt_def.mpr (by rw [hkd, hzN]; omega)⟩
          have hgtlo : keyNegDblMax < k - d := BitVec.lt_def.mpr (by rw [hloN, hkd]; omega)
          simp only [hcr, and_self, ↓reduceIte, hgtlo]
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ (k - d).toNat; omega)), hkd]
          change k.toNat - d.toNat - 1 = _
          split <;> (unfold denseToKey; (try split) <;> omega)
        · have hncr : ¬ (keyPosZero ≤ k ∧ k - d < keyPosZero) := fun h =>
            hrz (by have := BitVec.lt_def.mp h.2; rwa [hkd, hzN] at this)
          simp only [hncr, ↓reduceIte, hkd]
          split <;> (unfold denseToKey; (try split) <;> omega)
      · have hdlN : k.toNat - 0x0010000000000000 ≤ d.toNat := by
          have : ¬ d.toNat < (k - keyNegDblMax).toNat := fun h => hdl (BitVec.lt_def.mpr h)
          rw [hkm] at this; omega
        simp only [hdl, ↓reduceIte]
        have hlhs : (if keyPosZero ≤ k ∧ keyNegDblMax < keyPosZero then
            if keyNegDblMax < keyNegDblMax then keyNegDblMax - 1#64 else keyNegDblMax
            else keyNegDblMax).toNat = 0x0010000000000000 := by
          split <;> simp [hloN]
        rw [hlhs]; split <;> (unfold denseToKey; (try split) <;> omega)
    · have hkDense : keyToDense k.toNat = k.toNat := by
        unfold keyToDense; simp [hkz]
      rw [hkDense]
      have hncr : ∀ r : BitVec 64, ¬ (keyPosZero ≤ k ∧ r < keyPosZero) := fun _ h =>
        hkz (by have := BitVec.le_def.mp h.1; rwa [hzN] at this)
      by_cases hdl : d < k - keyNegDblMax
      · have hdlN : d.toNat < k.toNat - 0x0010000000000000 := by
          have := BitVec.lt_def.mp hdl; rwa [hkm] at this
        have hkd : (k - d).toNat = k.toNat - d.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
        simp only [hdl, ↓reduceIte, hncr, hkd]
        split <;> (unfold denseToKey; (try split) <;> omega)
      · have hdlN : k.toNat - 0x0010000000000000 ≤ d.toNat := by
          have : ¬ d.toNat < (k - keyNegDblMax).toNat := fun h => hdl (BitVec.lt_def.mpr h)
          rw [hkm] at this; omega
        simp only [hdl, ↓reduceIte, hncr, hloN]
        split <;> (unfold denseToKey; (try split) <;> omega)

private theorem keyAddSat_toNat_eq {k : BitVec 64} (hk : keyIsFinite k = true) (d : BitVec 64) :
    (keyAddSat k d).toNat =
      let k' := keyToDense k.toNat
      denseToKey
        (if d.toNat < 0xFFEFFFFFFFFFFFFE - k' then k' + d.toNat else 0xFFEFFFFFFFFFFFFE) := by
  rw [keyIsFinite_iff_bounds] at hk
  obtain ⟨hlo, hhi, hne⟩ := hk
  have hloN : keyNegDblMax.toNat = 0x0010000000000000 := rfl
  have hhiN : keyPosDblMax.toNat = 0xFFEFFFFFFFFFFFFF := rfl
  have hnzN : keyNegZero.toNat = 0x7FFFFFFFFFFFFFFF := rfl
  have hnmN : keyNegMin.toNat = 0x7FFFFFFFFFFFFFFE := rfl
  rw [BitVec.le_def, hloN] at hlo
  rw [BitVec.le_def, hhiN] at hhi
  have hneN : k.toNat ≠ 0x7FFFFFFFFFFFFFFF := fun h =>
    hne (BitVec.eq_of_toNat_eq (by rw [h, hnzN]))
  dsimp only; unfold keyAddSat
  by_cases hkge : keyPosDblMax ≤ k
  · have hkEq : k.toNat = 0xFFEFFFFFFFFFFFFF := by
      have := BitVec.le_def.mp hkge; rw [hhiN] at this; omega
    simp only [hkge, ↓reduceIte, hhiN, hkEq]
    have hkd : keyToDense 0xFFEFFFFFFFFFFFFF = 0xFFEFFFFFFFFFFFFE := rfl
    rw [hkd]; simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceIte]; rfl
  · simp only [hkge, ↓reduceIte]
    have hklt : k.toNat < 0xFFEFFFFFFFFFFFFF := by
      have : ¬ 0xFFEFFFFFFFFFFFFF ≤ k.toNat := fun h => hkge (BitVec.le_def.mpr h); omega
    have hmk : (keyPosDblMax - k).toNat = 0xFFEFFFFFFFFFFFFF - k.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hhiN]; omega)), hhiN]
    by_cases hkz : 0x8000000000000000 ≤ k.toNat
    · have hkDense : keyToDense k.toNat = k.toNat - 1 := by
        unfold keyToDense; simp [hkz]
      rw [hkDense]
      have hncr : ∀ r : BitVec 64, ¬ (k ≤ keyNegMin ∧ keyNegZero ≤ r) := fun _ h => by
        have := BitVec.le_def.mp h.1; rw [hnmN] at this; omega
      by_cases hdl : d < keyPosDblMax - k
      · have hdlN : d.toNat < 0xFFEFFFFFFFFFFFFF - k.toNat := by
          have := BitVec.lt_def.mp hdl; rwa [hmk] at this
        have hkd : (k + d).toNat = k.toNat + d.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        simp only [hdl, ↓reduceIte, hncr, hkd]
        split <;> (unfold denseToKey; (try split) <;> omega)
      · have hdlN : 0xFFEFFFFFFFFFFFFF - k.toNat ≤ d.toNat := by
          have : ¬ d.toNat < (keyPosDblMax - k).toNat := fun h => hdl (BitVec.lt_def.mpr h)
          rw [hmk] at this; omega
        simp only [hdl, ↓reduceIte, hncr, hhiN]
        split <;> (unfold denseToKey; (try split) <;> omega)
    · have hkDense : keyToDense k.toNat = k.toNat := by
        unfold keyToDense; simp [hkz]
      rw [hkDense]
      by_cases hdl : d < keyPosDblMax - k
      · have hdlN : d.toNat < 0xFFEFFFFFFFFFFFFF - k.toNat := by
          have := BitVec.lt_def.mp hdl; rwa [hmk] at this
        have hkd : (k + d).toNat = k.toNat + d.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        simp only [hdl, ↓reduceIte]
        by_cases hrn : 0x7FFFFFFFFFFFFFFF ≤ k.toNat + d.toNat
        · have hcr : k ≤ keyNegMin ∧ keyNegZero ≤ k + d :=
            ⟨BitVec.le_def.mpr (by rw [hnmN]; omega), BitVec.le_def.mpr (by rw [hkd, hnzN]; omega)⟩
          have hltHi : k + d < keyPosDblMax := BitVec.lt_def.mpr (by rw [hhiN, hkd]; omega)
          simp only [hcr, and_self, ↓reduceIte, hltHi]
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, hkd,
            Nat.mod_eq_of_lt (by omega)]
          split <;> (unfold denseToKey; (try split) <;> omega)
        · have hncr : ¬ (k ≤ keyNegMin ∧ keyNegZero ≤ k + d) := fun h =>
            hrn (by have := BitVec.le_def.mp h.2; rwa [hkd, hnzN] at this)
          simp only [hncr, ↓reduceIte, hkd]
          split <;> (unfold denseToKey; (try split) <;> omega)
      · have hdlN : 0xFFEFFFFFFFFFFFFF - k.toNat ≤ d.toNat := by
          have : ¬ d.toNat < (keyPosDblMax - k).toNat := fun h => hdl (BitVec.lt_def.mpr h)
          rw [hmk] at this; omega
        simp only [hdl, ↓reduceIte]
        have hlhs : (if k ≤ keyNegMin ∧ keyNegZero ≤ keyPosDblMax then
            if keyPosDblMax < keyPosDblMax then keyPosDblMax + 1#64 else keyPosDblMax
            else keyPosDblMax).toNat = 0xFFEFFFFFFFFFFFFF := by
          split <;> simp [hhiN]
        rw [hlhs]; split <;> (unfold denseToKey; (try split) <;> omega)

public theorem keySubSat_finite {k : BitVec 64} (hk : keyIsFinite k = true) (d : BitVec 64) :
    keyIsFinite (keySubSat k d) = true := by
  have h1 := keySubSat_toNat_eq hk d
  rw [keyIsFinite_iff_bounds] at hk ⊢
  have hloN : keyNegDblMax.toNat = 0x0010000000000000 := rfl
  have hhiN : keyPosDblMax.toNat = 0xFFEFFFFFFFFFFFFF := rfl
  have hnzN : keyNegZero.toNat = 0x7FFFFFFFFFFFFFFF := rfl
  have hklo : 0x0010000000000000 ≤ k.toNat := by have := BitVec.le_def.mp hk.1; rwa [hloN] at this
  have hkhi : k.toNat ≤ 0xFFEFFFFFFFFFFFFF := by have := BitVec.le_def.mp hk.2.1; rwa [hhiN] at this
  have hkne : k.toNat ≠ 0x7FFFFFFFFFFFFFFF := fun h =>
    hk.2.2 (BitVec.eq_of_toNat_eq (by rw [h, hnzN]))
  have hkD : 0x0010000000000000 ≤ keyToDense k.toNat ∧ keyToDense k.toNat ≤ 0xFFEFFFFFFFFFFFFE := by
    unfold keyToDense; split <;> omega
  have hrB : 0x0010000000000000 ≤
      (if d.toNat < keyToDense k.toNat - 0x0010000000000000
       then keyToDense k.toNat - d.toNat else 0x0010000000000000) ∧
      (if d.toNat < keyToDense k.toNat - 0x0010000000000000
       then keyToDense k.toNat - d.toNat else 0x0010000000000000) ≤ 0xFFEFFFFFFFFFFFFE := by
    split <;> omega
  obtain ⟨hb1, hb2, hb3⟩ := denseToKey_bounds hrB.1 hrB.2
  refine ⟨BitVec.le_def.mpr (by rw [hloN, h1]; exact hb1),
    BitVec.le_def.mpr (by rw [hhiN, h1]; exact hb2),
    fun heq => hb3 (by have := congrArg BitVec.toNat heq; rw [h1, hnzN] at this; exact this)⟩

public theorem keyAddSat_finite {k : BitVec 64} (hk : keyIsFinite k = true) (d : BitVec 64) :
    keyIsFinite (keyAddSat k d) = true := by
  have h1 := keyAddSat_toNat_eq hk d
  rw [keyIsFinite_iff_bounds] at hk ⊢
  have hloN : keyNegDblMax.toNat = 0x0010000000000000 := rfl
  have hhiN : keyPosDblMax.toNat = 0xFFEFFFFFFFFFFFFF := rfl
  have hnzN : keyNegZero.toNat = 0x7FFFFFFFFFFFFFFF := rfl
  have hklo : 0x0010000000000000 ≤ k.toNat := by have := BitVec.le_def.mp hk.1; rwa [hloN] at this
  have hkhi : k.toNat ≤ 0xFFEFFFFFFFFFFFFF := by have := BitVec.le_def.mp hk.2.1; rwa [hhiN] at this
  have hkne : k.toNat ≠ 0x7FFFFFFFFFFFFFFF := fun h =>
    hk.2.2 (BitVec.eq_of_toNat_eq (by rw [h, hnzN]))
  have hkD : 0x0010000000000000 ≤ keyToDense k.toNat ∧ keyToDense k.toNat ≤ 0xFFEFFFFFFFFFFFFE := by
    unfold keyToDense; split <;> omega
  have hrB : 0x0010000000000000 ≤
      (if d.toNat < 0xFFEFFFFFFFFFFFFE - keyToDense k.toNat
       then keyToDense k.toNat + d.toNat else 0xFFEFFFFFFFFFFFFE) ∧
      (if d.toNat < 0xFFEFFFFFFFFFFFFE - keyToDense k.toNat
       then keyToDense k.toNat + d.toNat else 0xFFEFFFFFFFFFFFFE) ≤ 0xFFEFFFFFFFFFFFFE := by
    split <;> omega
  obtain ⟨hb1, hb2, hb3⟩ := denseToKey_bounds hrB.1 hrB.2
  refine ⟨BitVec.le_def.mpr (by rw [hloN, h1]; exact hb1),
    BitVec.le_def.mpr (by rw [hhiN, h1]; exact hb2),
    fun heq => hb3 (by have := congrArg BitVec.toNat heq; rw [h1, hnzN] at this; exact this)⟩

public theorem keyWidenSat_finite {k : BitVec 64} (hk : keyIsFinite k = true)
    (d : BitVec 64) (isUpper : Bool) : keyIsFinite (keyWidenSat k d isUpper) = true := by
  cases isUpper
  · unfold keyWidenSat; simp only [Bool.false_eq_true, ↓reduceIte]; exact keySubSat_finite hk d
  · unfold keyWidenSat; simp only [↓reduceIte]; exact keyAddSat_finite hk d

/-- Widening `[+0.0, +0.0]` by `1` ULP strictly expands to `[-DBL_TRUE_MIN, +DBL_TRUE_MIN]`. -/
public theorem keyWidenSat_zero_one :
    keyWidenSat keyPosZero 1#64 false = 0x7FFFFFFFFFFFFFFE#64 ∧
    keyWidenSat keyPosZero 1#64 true = 0x8000000000000001#64 := by
  have hz : keyPosZero.toNat = 0x8000000000000000 := rfl
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have hlo : keyNegDblMax.toNat = 0x0010000000000000 := rfl
  have hhi : keyPosDblMax.toNat = 0xFFEFFFFFFFFFFFFF := rfl
  have hnz : keyNegZero.toNat = 0x7FFFFFFFFFFFFFFF := rfl
  have hfin : keyIsFinite keyPosZero = true := by
    rw [keyIsFinite_iff_bounds]
    refine ⟨BitVec.le_def.mpr (by rw [hlo, hz]; omega),
      BitVec.le_def.mpr (by rw [hz, hhi]; omega),
      fun h => by have := congrArg BitVec.toNat h; rw [hz, hnz] at this; omega⟩
  have hkD : keyToDense 0x8000000000000000 = 0x7FFFFFFFFFFFFFFF := by
    unfold keyToDense; simp only [show 0x8000000000000000 ≤ 0x8000000000000000 by omega, ↓reduceIte]
  constructor
  · apply BitVec.eq_of_toNat_eq
    unfold keyWidenSat; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [keySubSat_toNat_eq hfin 1#64]
    have hres : (0x7FFFFFFFFFFFFFFE#64 : BitVec 64).toNat = 0x7FFFFFFFFFFFFFFE := rfl
    dsimp only; rw [hz, h1, hres, hkD]
    simp only [show 1 < 0x7FFFFFFFFFFFFFFF - 0x0010000000000000 by omega, ↓reduceIte]
    unfold denseToKey
    simp only [show ¬(0x7FFFFFFFFFFFFFFF ≤ 0x7FFFFFFFFFFFFFFF - 1) by omega, ↓reduceIte]
  · apply BitVec.eq_of_toNat_eq
    unfold keyWidenSat; simp only [↓reduceIte]
    rw [keyAddSat_toNat_eq hfin 1#64]
    have hres : (0x8000000000000001#64 : BitVec 64).toNat = 0x8000000000000001 := rfl
    dsimp only; rw [hz, h1, hres, hkD]
    simp only [show 1 < 0xFFEFFFFFFFFFFFFE - 0x7FFFFFFFFFFFFFFF by omega, ↓reduceIte]
    unfold denseToKey
    simp only [show 0x7FFFFFFFFFFFFFFF ≤ 0x7FFFFFFFFFFFFFFF + 1 by omega, ↓reduceIte]

public theorem keySubSat_le {k : BitVec 64} (hk : keyIsFinite k = true) (d : BitVec 64) :
    keySubSat k d ≤ k := by
  have h1 := keySubSat_toNat_eq hk d
  rw [keyIsFinite_iff_bounds] at hk
  have hloN : keyNegDblMax.toNat = 0x0010000000000000 := rfl
  have hnzN : keyNegZero.toNat = 0x7FFFFFFFFFFFFFFF := rfl
  have hklo : 0x0010000000000000 ≤ k.toNat := by have := BitVec.le_def.mp hk.1; rwa [hloN] at this
  have hkne : k.toNat ≠ 0x7FFFFFFFFFFFFFFF := fun h =>
    hk.2.2 (BitVec.eq_of_toNat_eq (by rw [h, hnzN]))
  have hkD : 0x0010000000000000 ≤ keyToDense k.toNat := by unfold keyToDense; split <;> omega
  rw [BitVec.le_def, h1]
  conv => rhs; rw [← denseToKey_keyToDense hkne]
  apply denseToKey_mono; split <;> omega

public theorem le_keyAddSat {k : BitVec 64} (hk : keyIsFinite k = true) (d : BitVec 64) :
    k ≤ keyAddSat k d := by
  have h1 := keyAddSat_toNat_eq hk d
  rw [keyIsFinite_iff_bounds] at hk
  have hhiN : keyPosDblMax.toNat = 0xFFEFFFFFFFFFFFFF := rfl
  have hnzN : keyNegZero.toNat = 0x7FFFFFFFFFFFFFFF := rfl
  have hkhi : k.toNat ≤ 0xFFEFFFFFFFFFFFFF := by have := BitVec.le_def.mp hk.2.1; rwa [hhiN] at this
  have hkne : k.toNat ≠ 0x7FFFFFFFFFFFFFFF := fun h =>
    hk.2.2 (BitVec.eq_of_toNat_eq (by rw [h, hnzN]))
  have hkD : keyToDense k.toNat ≤ 0xFFEFFFFFFFFFFFFE := by unfold keyToDense; split <;> omega
  rw [BitVec.le_def, h1]
  conv => lhs; rw [← denseToKey_keyToDense hkne]
  apply denseToKey_mono; split <;> omega

public theorem keySubSat_mono_left {k1 k2 : BitVec 64}
    (hk1 : keyIsFinite k1 = true) (hk2 : keyIsFinite k2 = true)
    (h : k1 ≤ k2) (d : BitVec 64) : keySubSat k1 d ≤ keySubSat k2 d := by
  have h1 := keySubSat_toNat_eq hk1 d
  have h2 := keySubSat_toNat_eq hk2 d
  have hdle := keyToDense_mono (BitVec.le_def.mp h)
  rw [BitVec.le_def, h1, h2]
  apply denseToKey_mono
  split <;> split <;> omega

public theorem keyAddSat_mono_left {k1 k2 : BitVec 64}
    (hk1 : keyIsFinite k1 = true) (hk2 : keyIsFinite k2 = true)
    (h : k1 ≤ k2) (d : BitVec 64) : keyAddSat k1 d ≤ keyAddSat k2 d := by
  have h1 := keyAddSat_toNat_eq hk1 d
  have h2 := keyAddSat_toNat_eq hk2 d
  have hdle := keyToDense_mono (BitVec.le_def.mp h)
  rw [BitVec.le_def, h1, h2]
  apply denseToKey_mono
  split <;> split <;> omega

public theorem keySubSat_anti_right {k : BitVec 64} (hk : keyIsFinite k = true)
    {d1 d2 : BitVec 64} (h : d1 ≤ d2) : keySubSat k d2 ≤ keySubSat k d1 := by
  have h1 := keySubSat_toNat_eq hk d1
  have h2 := keySubSat_toNat_eq hk d2
  rw [BitVec.le_def] at h ⊢
  rw [h1, h2]
  apply denseToKey_mono
  split <;> split <;> omega

public theorem keyAddSat_mono_right {k : BitVec 64} (hk : keyIsFinite k = true)
    {d1 d2 : BitVec 64} (h : d1 ≤ d2) : keyAddSat k d1 ≤ keyAddSat k d2 := by
  have h1 := keyAddSat_toNat_eq hk d1
  have h2 := keyAddSat_toNat_eq hk d2
  rw [BitVec.le_def] at h ⊢
  rw [h1, h2]
  apply denseToKey_mono
  split <;> split <;> omega

public theorem ivBox3OrderKeys_widenUlp_allFinite {b : IvBox3OrderKeys}
    (hf : b.AllFinite) (d : BitVec 64) : (b.widenUlp d).AllFinite :=
  ⟨keySubSat_finite hf.1 d, keyAddSat_finite hf.2.1 d,
   keySubSat_finite hf.2.2.1 d, keyAddSat_finite hf.2.2.2.1 d,
   keySubSat_finite hf.2.2.2.2.1 d, keyAddSat_finite hf.2.2.2.2.2 d⟩

public theorem ivBox3OrderKeys_widenUlp_subBox {b : IvBox3OrderKeys}
    (hf : b.AllFinite) (d : BitVec 64) : b.SubBox (b.widenUlp d) :=
  ⟨keySubSat_le hf.1 d, le_keyAddSat hf.2.1 d,
   keySubSat_le hf.2.2.1 d, le_keyAddSat hf.2.2.2.1 d,
   keySubSat_le hf.2.2.2.2.1 d, le_keyAddSat hf.2.2.2.2.2 d⟩

public theorem ivBox3OrderKeys_widenUlp_ordered {b : IvBox3OrderKeys}
    (hf : b.AllFinite) (hb : b.Ordered) (d : BitVec 64) : (b.widenUlp d).Ordered := by
  have hs := ivBox3OrderKeys_widenUlp_subBox hf d
  exact ⟨BitVec.le_trans hs.1 (BitVec.le_trans hb.1 hs.2.1),
         BitVec.le_trans hs.2.2.1 (BitVec.le_trans hb.2.1 hs.2.2.2.1),
         BitVec.le_trans hs.2.2.2.2.1 (BitVec.le_trans hb.2.2 hs.2.2.2.2.2)⟩

public theorem ivBox3OrderKeys_widenUlp_wf {b : IvBox3OrderKeys}
    (hwf : b.toIvBox3Keys.Wf) (d : BitVec 64) : (b.widenUlp d).toIvBox3Keys.Wf := by
  have hf : b.AllFinite := ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1⟩
  have ho : b.Ordered := ⟨hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2⟩
  have hf' := ivBox3OrderKeys_widenUlp_allFinite hf d
  have ho' := ivBox3OrderKeys_widenUlp_ordered hf ho d
  exact ⟨hf'.1, hf'.2.1, hf'.2.2.1, hf'.2.2.2.1, hf'.2.2.2.2.1, hf'.2.2.2.2.2,
         ho'.1, ho'.2.1, ho'.2.2⟩

public theorem ivBox3OrderKeys_widenUlp_containsKey {b : IvBox3OrderKeys} {kx ky kz : BitVec 64}
    (hf : b.AllFinite) (h : b.ContainsKey kx ky kz) (d : BitVec 64) :
    (b.widenUlp d).ContainsKey kx ky kz := by
  have hs := ivBox3OrderKeys_widenUlp_subBox hf d
  exact ⟨BitVec.le_trans hs.1 h.1, BitVec.le_trans h.2.1 hs.2.1,
         BitVec.le_trans hs.2.2.1 h.2.2.1, BitVec.le_trans h.2.2.2.1 hs.2.2.2.1,
         BitVec.le_trans hs.2.2.2.2.1 h.2.2.2.2.1, BitVec.le_trans h.2.2.2.2.2 hs.2.2.2.2.2⟩

public theorem ivBox3OrderKeys_widenUlp_mono {a b : IvBox3OrderKeys}
    (hfa : a.AllFinite) (hfb : b.AllFinite) (h : a.SubBox b)
    {d1 d2 : BitVec 64} (hd : d1 ≤ d2) :
    (a.widenUlp d1).SubBox (b.widenUlp d2) :=
  ⟨BitVec.le_trans (keySubSat_anti_right hfb.1 hd) (keySubSat_mono_left hfb.1 hfa.1 h.1 d1),
   BitVec.le_trans (keyAddSat_mono_left hfa.2.1 hfb.2.1 h.2.1 d1)
     (keyAddSat_mono_right hfb.2.1 hd),
   BitVec.le_trans (keySubSat_anti_right hfb.2.2.1 hd)
     (keySubSat_mono_left hfb.2.2.1 hfa.2.2.1 h.2.2.1 d1),
   BitVec.le_trans (keyAddSat_mono_left hfa.2.2.2.1 hfb.2.2.2.1 h.2.2.2.1 d1)
     (keyAddSat_mono_right hfb.2.2.2.1 hd),
   BitVec.le_trans (keySubSat_anti_right hfb.2.2.2.2.1 hd)
     (keySubSat_mono_left hfb.2.2.2.2.1 hfa.2.2.2.2.1 h.2.2.2.2.1 d1),
   BitVec.le_trans (keyAddSat_mono_left hfa.2.2.2.2.2 hfb.2.2.2.2.2 h.2.2.2.2.2 d1)
     (keyAddSat_mono_right hfb.2.2.2.2.2 hd)⟩

#assert_std3 keyIsFinite_iff_bounds
#assert_std3 keySubSat_finite
#assert_std3 keyAddSat_finite
#assert_std3 keyWidenSat_finite
#assert_std3 keyWidenSat_zero_one
#assert_std3 keySubSat_le
#assert_std3 le_keyAddSat
#assert_std3 keySubSat_mono_left
#assert_std3 keyAddSat_mono_left
#assert_std3 keySubSat_anti_right
#assert_std3 keyAddSat_mono_right
#assert_std3 ivBox3OrderKeys_widenUlp_allFinite
#assert_std3 ivBox3OrderKeys_widenUlp_subBox
#assert_std3 ivBox3OrderKeys_widenUlp_ordered
#assert_std3 ivBox3OrderKeys_widenUlp_wf
#assert_std3 ivBox3OrderKeys_widenUlp_containsKey
#assert_std3 ivBox3OrderKeys_widenUlp_mono

/-! ## 2. Branchless Two's-Complement Abs & Exact 128-Bit Product Equality -/

public theorem bv64_branchless_abs_spec (x : BitVec 64) :
    let n : BitVec 64 := x >>> 63#64
    let m : BitVec 64 := 0#64 - n
    let ax : BitVec 64 := (x ^^^ m) - m
    (n = 0#64 ∨ n = 1#64) ∧
    (n = 1#64 ↔ x.toInt < 0) ∧
    ax.toNat = x.toInt.natAbs := by
  dsimp only
  have hlt64 : x.toNat < 2 ^ 64 := x.isLt
  have hnNat : (x >>> 63#64).toNat = x.toNat / 2 ^ 63 := by
    simp [Nat.shiftRight_eq_div_pow]
  have htoInt := BitVec.toInt_eq_toNat_cond x
  by_cases hneg : x.toNat < 2 ^ 63
  · have hn0 : x >>> 63#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hnNat]; change x.toNat / 2 ^ 63 = 0; omega
    have hxInt : x.toInt = (x.toNat : Int) := by
      rw [htoInt]; split
      · rfl
      · omega
    rw [hn0]
    refine ⟨Or.inl rfl, ⟨fun h => absurd h (by decide), fun h => by omega⟩, ?_⟩
    have hm : (0#64 - 0#64 : BitVec 64) = 0#64 := rfl
    rw [hm, BitVec.xor_zero, BitVec.sub_zero, hxInt, Int.natAbs_natCast]
  · have hge : 2 ^ 63 ≤ x.toNat := by omega
    have hn1 : x >>> 63#64 = 1#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hnNat]; change x.toNat / 2 ^ 63 = 1; omega
    have hxInt : x.toInt = (x.toNat : Int) - (2 ^ 64 : Int) := by
      rw [htoInt]; split
      · omega
      · rfl
    rw [hn1]
    refine ⟨Or.inr rfl, ⟨fun _ => by omega, fun _ => rfl⟩, ?_⟩
    have hax : (x ^^^ (0#64 - 1#64)) - (0#64 - 1#64) = 0#64 - x := by
      have hm1 : (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 := rfl
      rw [hm1, BitVec.xor_allOnes]
      have hnegEq : ~~~x - BitVec.allOnes 64 = ~~~x + 1#64 := by
        rw [BitVec.sub_eq_add_neg]; rfl
      rw [hnegEq, ← BitVec.neg_eq_not_add, BitVec.zero_sub]
    rw [hax, BitVec.zero_sub, BitVec.toNat_neg]
    have hxnz : x.toNat ≠ 0 := by omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

public theorem int_mul_eq_iff_natAbs_sign (a b c d : Int) (na nb nc nd : BitVec 64)
    (ha : (na = 0#64 ∨ na = 1#64) ∧ (na = 1#64 ↔ a < 0))
    (hb : (nb = 0#64 ∨ nb = 1#64) ∧ (nb = 1#64 ↔ b < 0))
    (hc : (nc = 0#64 ∨ nc = 1#64) ∧ (nc = 1#64 ↔ c < 0))
    (hd : (nd = 0#64 ∨ nd = 1#64) ∧ (nd = 1#64 ↔ d < 0)) :
    a * b = c * d ↔
      a.natAbs * b.natAbs = c.natAbs * d.natAbs ∧
      (a.natAbs * b.natAbs = 0 ∨ (na ^^^ nb) = (nc ^^^ nd)) := by
  have hAbs1 : (a * b).natAbs = a.natAbs * b.natAbs := Int.natAbs_mul a b
  have hAbs2 : (c * d).natAbs = c.natAbs * d.natAbs := Int.natAbs_mul c d
  have hSign : ∀ (x y : Int) (nx ny : BitVec 64),
      (nx = 0#64 ∨ nx = 1#64) → (nx = 1#64 ↔ x < 0) →
      (ny = 0#64 ∨ ny = 1#64) → (ny = 1#64 ↔ y < 0) →
      x * y ≠ 0 → ((nx ^^^ ny) = 1#64 ↔ x * y < 0) := by
    intro x y nx ny hnx hnxIff hny hnyIff hxy
    have hxnz : x ≠ 0 := fun h => hxy (by simp [h])
    have hynz : y ≠ 0 := fun h => hxy (by simp [h])
    rcases hnx with rfl | rfl <;> rcases hny with rfl | rfl
    · have hx : 0 < x := by
        have h1 : ¬ x < 0 := fun h => absurd (hnxIff.mpr h) (by decide)
        omega
      have hy : 0 < y := by
        have h1 : ¬ y < 0 := fun h => absurd (hnyIff.mpr h) (by decide)
        omega
      have hpos : 0 < x * y := Int.mul_pos hx hy
      exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
    · have hx : 0 < x := by
        have h1 : ¬ x < 0 := fun h => absurd (hnxIff.mpr h) (by decide)
        omega
      have hy : y < 0 := hnyIff.mp rfl
      have hneg : x * y < 0 := Int.mul_neg_of_pos_of_neg hx hy
      exact ⟨fun _ => hneg, fun _ => by decide⟩
    · have hx : x < 0 := hnxIff.mp rfl
      have hy : 0 < y := by
        have h1 : ¬ y < 0 := fun h => absurd (hnyIff.mpr h) (by decide)
        omega
      have hneg : x * y < 0 := Int.mul_neg_of_neg_of_pos hx hy
      exact ⟨fun _ => hneg, fun _ => by decide⟩
    · have hx : x < 0 := hnxIff.mp rfl
      have hy : y < 0 := hnyIff.mp rfl
      have hpos : 0 < x * y := Int.mul_pos_of_neg_of_neg hx hy
      exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  have hXorBit : ∀ (x y : BitVec 64),
      (x = 0#64 ∨ x = 1#64) → (y = 0#64 ∨ y = 1#64) →
      (x ^^^ y) = 0#64 ∨ (x ^^^ y) = 1#64 := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  have habBit := hXorBit na nb ha.1 hb.1
  have hcdBit := hXorBit nc nd hc.1 hd.1
  constructor
  · intro heq
    refine ⟨by rw [← hAbs1, ← hAbs2, heq], ?_⟩
    by_cases hz : a * b = 0
    · left; rw [← hAbs1, hz]; rfl
    · right
      have hz' : c * d ≠ 0 := by rw [← heq]; exact hz
      have h1 := hSign a b na nb ha.1 ha.2 hb.1 hb.2 hz
      have h2 := hSign c d nc nd hc.1 hc.2 hd.1 hd.2 hz'
      rw [heq] at h1
      rcases habBit with h10 | h11 <;> rcases hcdBit with h20 | h21
      · rw [h10, h20]
      · exfalso; exact absurd (h1.mpr (h2.mp h21)) (by rw [h10]; decide)
      · exfalso; exact absurd (h2.mpr (h1.mp h11)) (by rw [h20]; decide)
      · rw [h11, h21]
  · rintro ⟨hMag, hZorS⟩
    rcases hZorS with hz | hEqS
    · have h1 : a * b = 0 := Int.natAbs_eq_zero.mp (by rw [hAbs1]; exact hz)
      have h2 : c * d = 0 := Int.natAbs_eq_zero.mp (by rw [hAbs2, ← hMag]; exact hz)
      rw [h1, h2]
    · by_cases hz : a * b = 0
      · have hzN : a.natAbs * b.natAbs = 0 := by rw [← hAbs1, hz]; rfl
        have h2 : c * d = 0 := Int.natAbs_eq_zero.mp (by rw [hAbs2, ← hMag]; exact hzN)
        rw [hz, h2]
      · have hz' : c * d ≠ 0 := by
          intro h0; apply hz
          have : c.natAbs * d.natAbs = 0 := by rw [← hAbs2, h0]; rfl
          exact Int.natAbs_eq_zero.mp (by rw [hAbs1, hMag]; exact this)
        have h1 := hSign a b na nb ha.1 ha.2 hb.1 hb.2 hz
        have h2 := hSign c d nc nd hc.1 hc.2 hd.1 hd.2 hz'
        have hAbsEq : (a * b).natAbs = (c * d).natAbs := by rw [hAbs1, hAbs2, hMag]
        rcases Int.natAbs_eq_natAbs_iff.mp hAbsEq with heq | hneg
        · exact heq
        · exfalso
          by_cases hlt : a * b < 0
          · have hlt2 : c * d < 0 := h2.mp (hEqS ▸ h1.mpr hlt)
            omega
          · have hpos : 0 < a * b := by omega
            have hnot1 : (na ^^^ nb) ≠ 1#64 := fun h => hlt (h1.mp h)
            have hnot2 : ¬ (c * d < 0) := fun h => hnot1 (hEqS ▸ h2.mpr h)
            omega

public theorem bv64_sub_toInt_of_range {x y : BitVec 64}
    (hx : uvInCoordRange x.toInt) (hy : uvInCoordRange y.toInt) :
    (y - x).toInt = y.toInt - x.toInt ∧ (y - x) ≠ 0x8000000000000000#64 := by
  unfold uvInCoordRange uvCoordLimit at hx hy
  have hsub : (y - x).toInt = (y.toInt - x.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
  have hlo : -(2 ^ 63 : Int) < y.toInt - x.toInt := by omega
  have hhi : y.toInt - x.toInt < (2 ^ 63 : Int) := by omega
  have hbmod : (y.toInt - x.toInt).bmod (2 ^ 64) = y.toInt - x.toInt := by
    rw [Int.bmod_def]; split <;> omega
  have heq : (y - x).toInt = y.toInt - x.toInt := hsub.trans hbmod
  refine ⟨heq, ?_⟩
  intro hmin
  have hminInt : (0x8000000000000000#64 : BitVec 64).toInt = -(2 ^ 63 : Int) := by decide
  rw [hmin, hminInt] at heq
  omega

#assert_std3 bv64_branchless_abs_spec
#assert_std3 int_mul_eq_iff_natAbs_sign
#assert_std3 bv64_sub_toInt_of_range

/-! ## 3. Exact 2D Collinearity, Forward Monotonicity & Strict Betweenness in `ℤ²` -/

private theorem mul_nonneg_of_collinear_pos_left {du1 dv1 du2 dv2 : Int}
    (hcol : du1 * dv2 = dv1 * du2) (hpos : du1 * du2 > 0) :
    dv1 * dv2 ≥ 0 := by
  have hsq : du1 * du1 > 0 := by
    by_cases h : du1 > 0
    · exact Int.mul_pos h h
    · have hne : du1 ≠ 0 := fun h0 => by simp [h0] at hpos
      have hlt : du1 < 0 := by omega
      exact Int.mul_pos_of_neg_of_neg hlt hlt
  have hrel : (du1 * du1) * (dv1 * dv2) = (dv1 * dv1) * (du1 * du2) := by
    have h1 : (du1 * du1) * (dv1 * dv2) = (du1 * dv1) * (du1 * dv2) := by
      rw [Int.mul_assoc, Int.mul_left_comm du1 dv1 dv2, ← Int.mul_assoc]
    have h2 : (dv1 * dv1) * (du1 * du2) = (du1 * dv1) * (dv1 * du2) := by
      rw [Int.mul_assoc, Int.mul_left_comm dv1 du1 du2, ← Int.mul_assoc, Int.mul_comm dv1 du1]
    rw [h1, h2, hcol]
  have hdvSq : dv1 * dv1 ≥ 0 := by
    by_cases h : dv1 ≥ 0
    · exact Int.mul_nonneg h h
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
  have hrhs : (dv1 * dv1) * (du1 * du2) ≥ 0 := Int.mul_nonneg hdvSq (Int.le_of_lt hpos)
  by_cases hlt : dv1 * dv2 ≥ 0
  · exact hlt
  · exfalso
    have hneg : (du1 * du1) * (dv1 * dv2) < 0 := Int.mul_neg_of_pos_of_neg hsq (by omega)
    omega

public theorem uvForwardMono_iff_same_sign_of_collinear {u0 v0 u1 v1 u2 v2 : Int}
    (hcol : uvCollinearInt u0 v0 u1 v1 u2 v2) :
    uvForwardMonoInt u0 v0 u1 v1 u2 v2 ↔
      (((u1 - u0) > 0 ∧ (u2 - u1) > 0) ∨ ((u1 - u0) < 0 ∧ (u2 - u1) < 0) ∨
       ((v1 - v0) > 0 ∧ (v2 - v1) > 0) ∨ ((v1 - v0) < 0 ∧ (v2 - v1) < 0)) := by
  unfold uvCollinearInt at hcol
  unfold uvForwardMonoInt
  let du1 := u1 - u0
  let dv1 := v1 - v0
  let du2 := u2 - u1
  let dv2 := v2 - v1
  change du1 * dv2 = dv1 * du2 at hcol
  change du1 * du2 + dv1 * dv2 > 0 ↔
    (du1 > 0 ∧ du2 > 0) ∨ (du1 < 0 ∧ du2 < 0) ∨ (dv1 > 0 ∧ dv2 > 0) ∨ (dv1 < 0 ∧ dv2 < 0)
  constructor
  · intro hdot
    by_cases hu : du1 * du2 > 0
    · by_cases h1 : du1 > 0
      · left
        refine ⟨h1, ?_⟩
        by_cases h2 : du2 > 0
        · exact h2
        · exfalso
          have : du1 * du2 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          omega
      · right; left
        have h1' : du1 < 0 := by
          have hne : du1 ≠ 0 := fun h0 => by simp [h0] at hu
          omega
        refine ⟨h1', ?_⟩
        by_cases h2 : du2 < 0
        · exact h2
        · exfalso
          have : du1 * du2 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
    · have hv : dv1 * dv2 > 0 := by omega
      by_cases h1 : dv1 > 0
      · right; right; left
        refine ⟨h1, ?_⟩
        by_cases h2 : dv2 > 0
        · exact h2
        · exfalso
          have : dv1 * dv2 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          omega
      · right; right; right
        have h1' : dv1 < 0 := by
          have hne : dv1 ≠ 0 := fun h0 => by simp [h0] at hv
          omega
        refine ⟨h1', ?_⟩
        by_cases h2 : dv2 < 0
        · exact h2
        · exfalso
          have : dv1 * dv2 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
  · intro hcases
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hpos : du1 * du2 > 0 := Int.mul_pos h1 h2
      have hnn := mul_nonneg_of_collinear_pos_left hcol hpos
      omega
    · have hpos : du1 * du2 > 0 := Int.mul_pos_of_neg_of_neg h1 h2
      have hnn := mul_nonneg_of_collinear_pos_left hcol hpos
      omega
    · have hpos : dv1 * dv2 > 0 := Int.mul_pos h1 h2
      have hnn := mul_nonneg_of_collinear_pos_left hcol.symm hpos
      omega
    · have hpos : dv1 * dv2 > 0 := Int.mul_pos_of_neg_of_neg h1 h2
      have hnn := mul_nonneg_of_collinear_pos_left hcol.symm hpos
      omega

public theorem uvCollinear_forward_implies_strictBetween {u0 v0 u1 v1 u2 v2 : Int}
    (hcol : uvCollinearInt u0 v0 u1 v1 u2 v2)
    (hfwd : uvForwardMonoInt u0 v0 u1 v1 u2 v2) :
    uvStrictBetweenInt u0 v0 u1 v1 u2 v2 := by
  have hcol0 : (u1 - u0) * (v2 - v1) = (v1 - v0) * (u2 - u1) := hcol
  have h3pt : (u1 - u0) * (v2 - v0) = (v1 - v0) * (u2 - u0) := by
    have hv : v2 - v0 = (v1 - v0) + (v2 - v1) := by omega
    have hu : u2 - u0 = (u1 - u0) + (u2 - u1) := by omega
    rw [hv, hu, Int.mul_add, Int.mul_add, hcol0, Int.mul_comm (u1 - u0) (v1 - v0)]
  have hsame := (uvForwardMono_iff_same_sign_of_collinear hcol).mp hfwd
  have hdu_nn : (u1 - u0) * (u2 - u1) ≥ 0 := by
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Int.le_of_lt (Int.mul_pos h1 h2)
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h1 h2)
    · exact mul_nonneg_of_collinear_pos_left hcol0.symm (Int.mul_pos h1 h2)
    · exact mul_nonneg_of_collinear_pos_left hcol0.symm (Int.mul_pos_of_neg_of_neg h1 h2)
  have hdv_nn : (v1 - v0) * (v2 - v1) ≥ 0 := by
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_nonneg_of_collinear_pos_left hcol0 (Int.mul_pos h1 h2)
    · exact mul_nonneg_of_collinear_pos_left hcol0 (Int.mul_pos_of_neg_of_neg h1 h2)
    · exact Int.le_of_lt (Int.mul_pos h1 h2)
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h1 h2)
  have hBetween1D : ∀ a b c : Int, (b - a) * (c - b) ≥ 0 → min a c ≤ b ∧ b ≤ max a c := by
    intro a b c hnn
    by_cases h1 : b - a > 0
    · have h2 : c - b ≥ 0 := by
        by_cases hlt : c - b ≥ 0
        · exact hlt
        · exfalso
          have := Int.mul_neg_of_pos_of_neg h1 (by omega : c - b < 0); omega
      omega
    · by_cases h1' : b - a < 0
      · have h2 : c - b ≤ 0 := by
          by_cases hgt : c - b ≤ 0
          · exact hgt
          · exfalso
            have := Int.mul_neg_of_neg_of_pos h1' (by omega : c - b > 0); omega
        omega
      · have hba : b = a := by omega
        omega
  have huB := hBetween1D u0 u1 u2 hdu_nn
  have hvB := hBetween1D v0 v1 v2 hdv_nn
  refine ⟨h3pt, huB.1, huB.2, hvB.1, hvB.2, ?_⟩
  rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega

public theorem uvCollinear_forward_convex_comb {u0 v0 u1 v1 u2 v2 : Int}
    (hcol : uvCollinearInt u0 v0 u1 v1 u2 v2)
    (hfwd : uvForwardMonoInt u0 v0 u1 v1 u2 v2) :
    ∃ (α β : Int), 0 < α ∧ 0 < β ∧
      (α + β) * u1 = β * u0 + α * u2 ∧
      (α + β) * v1 = β * v0 + α * v2 := by
  let du1 := u1 - u0
  let dv1 := v1 - v0
  let du2 := u2 - u1
  let dv2 := v2 - v1
  have hcol0 : du1 * dv2 = dv1 * du2 := hcol
  have hsame := (uvForwardMono_iff_same_sign_of_collinear hcol).mp hfwd
  have hdu_nn : du1 * du2 ≥ 0 := by
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Int.le_of_lt (Int.mul_pos h1 h2)
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h1 h2)
    · exact mul_nonneg_of_collinear_pos_left hcol0.symm (Int.mul_pos h1 h2)
    · exact mul_nonneg_of_collinear_pos_left hcol0.symm (Int.mul_pos_of_neg_of_neg h1 h2)
  have hdv_nn : dv1 * dv2 ≥ 0 := by
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_nonneg_of_collinear_pos_left hcol0 (Int.mul_pos h1 h2)
    · exact mul_nonneg_of_collinear_pos_left hcol0 (Int.mul_pos_of_neg_of_neg h1 h2)
    · exact Int.le_of_lt (Int.mul_pos h1 h2)
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h1 h2)
  let α : Int := (du1.natAbs : Int) + (dv1.natAbs : Int)
  let β : Int := (du2.natAbs : Int) + (dv2.natAbs : Int)
  have hNatAbsNN : ∀ z : Int, z ≥ 0 → (z.natAbs : Int) = z := by intro z hz; omega
  have hNatAbsNP : ∀ z : Int, z ≤ 0 → (z.natAbs : Int) = -z := by intro z hz; omega
  have hα : 0 < α := by
    dsimp only [α, du1, dv1]
    rcases hsame with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hβ : 0 < β := by
    dsimp only [β, du2, dv2]
    rcases hsame with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hAbsSame : ∀ x y : Int, x * y ≥ 0 → (y.natAbs : Int) * x = (x.natAbs : Int) * y := by
    intro x y hnn
    by_cases hx0 : x = 0
    · subst hx0; simp
    · by_cases hx : x > 0
      · have hy : y ≥ 0 := by
          by_cases hlt : y ≥ 0
          · exact hlt
          · exfalso
            have := Int.mul_neg_of_pos_of_neg hx (by omega : y < 0); omega
        rw [hNatAbsNN x (by omega), hNatAbsNN y hy, Int.mul_comm]
      · have hy : y ≤ 0 := by
          by_cases hgt : y ≤ 0
          · exact hgt
          · exfalso
            have := Int.mul_neg_of_neg_of_pos (by omega : x < 0) (by omega : y > 0); omega
        rw [hNatAbsNP x (by omega), hNatAbsNP y hy, Int.neg_mul, Int.neg_mul, Int.mul_comm]
  have hAbsCross : ∀ x1 x2 y1 y2 : Int,
      x1 * x2 ≥ 0 → y1 * x2 = x1 * y2 →
      (x2.natAbs : Int) * y1 = (x1.natAbs : Int) * y2 := by
    intro x1 x2 y1 y2 hnn hcr
    by_cases hx1 : x1 > 0
    · have hx2 : x2 ≥ 0 := by
        by_cases hlt : x2 ≥ 0
        · exact hlt
        · exfalso
          have := Int.mul_neg_of_pos_of_neg hx1 (by omega : x2 < 0); omega
      rw [hNatAbsNN x1 (by omega), hNatAbsNN x2 hx2, Int.mul_comm x2 y1, hcr]
    · by_cases hx1' : x1 < 0
      · have hx2 : x2 ≤ 0 := by
          by_cases hgt : x2 ≤ 0
          · exact hgt
          · exfalso
            have := Int.mul_neg_of_neg_of_pos hx1' (by omega : x2 > 0); omega
        rw [hNatAbsNP x1 (by omega), hNatAbsNP x2 hx2, Int.neg_mul, Int.neg_mul,
            Int.mul_comm x2 y1, hcr]
      · have hx0 : x1 = 0 := by omega
        subst hx0
        simp only [Int.zero_mul] at hcr
        by_cases hx2 : x2 = 0
        · subst hx2; simp
        · have hy1 : y1 = 0 := by
            rcases Int.mul_eq_zero.mp hcr with h | h
            · exact h
            · exact absurd h hx2
          subst hy1; simp
  have hduEq : β * du1 = α * du2 := by
    dsimp only [α, β]
    rw [Int.add_mul, Int.add_mul, hAbsSame du1 du2 hdu_nn,
        hAbsCross dv1 dv2 du1 du2 hdv_nn hcol0]
  have hdvEq : β * dv1 = α * dv2 := by
    dsimp only [α, β]
    rw [Int.add_mul, Int.add_mul, hAbsCross du1 du2 dv1 dv2 hdu_nn hcol0.symm,
        hAbsSame dv1 dv2 hdv_nn]
  refine ⟨α, β, hα, hβ, ?_, ?_⟩
  · have : β * (u1 - u0) = α * (u2 - u1) := hduEq
    rw [Int.mul_sub, Int.mul_sub] at this
    rw [Int.add_mul]; omega
  · have : β * (v1 - v0) = α * (v2 - v1) := hdvEq
    rw [Int.mul_sub, Int.mul_sub] at this
    rw [Int.add_mul]; omega

public theorem bv64_xor_sign_zero_iff (x y : BitVec 64)
    (hx0 : x ≠ 0#64) (hy0 : y ≠ 0#64) :
    ((x ^^^ y) >>> 63#64) = 0#64 ↔
      (x.toInt > 0 ∧ y.toInt > 0) ∨ (x.toInt < 0 ∧ y.toInt < 0) := by
  have hsh : ((x ^^^ y) >>> 63#64) = (x >>> 63#64) ^^^ (y >>> 63#64) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  have hbit : ∀ z : BitVec 64,
      (z >>> 63#64 = 0#64 ∧ z.toInt ≥ 0) ∨ (z >>> 63#64 = 1#64 ∧ z.toInt < 0) := by
    intro z
    have hlt := z.isLt
    have hto := BitVec.toInt_eq_toNat_cond z
    have hshN : (z >>> 63#64).toNat = z.toNat / 2 ^ 63 := by
      simp [Nat.shiftRight_eq_div_pow]
    by_cases h : z.toNat < 2 ^ 63
    · left
      refine ⟨BitVec.eq_of_toNat_eq (by rw [hshN]; change z.toNat / 2 ^ 63 = 0; omega), ?_⟩
      rw [hto]; split <;> omega
    · right
      refine ⟨BitVec.eq_of_toNat_eq (by rw [hshN]; change z.toNat / 2 ^ 63 = 1; omega), ?_⟩
      rw [hto]; split <;> omega
  have hxne : x.toInt ≠ 0 := fun h => hx0 (BitVec.eq_of_toInt_eq (by simpa using h))
  have hyne : y.toInt ≠ 0 := fun h => hy0 (BitVec.eq_of_toInt_eq (by simpa using h))
  rw [hsh]
  rcases hbit x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hbit y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
    rw [hx1, hy1]
  · exact ⟨fun _ => Or.inl ⟨by omega, by omega⟩, fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun hc => by rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩
  · exact ⟨fun h => absurd h (by decide), fun hc => by rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩
  · exact ⟨fun _ => Or.inr ⟨hx2, hy2⟩, fun _ => by decide⟩

public theorem uvForwardMono_iff_xor_of_collinear
    {u0 v0 u1 v1 u2 v2 : Int} {du1 dv1 du2 dv2 : BitVec 64}
    (hcol : uvCollinearInt u0 v0 u1 v1 u2 v2)
    (hdu1 : du1.toInt = u1 - u0) (hdv1 : dv1.toInt = v1 - v0)
    (hdu2 : du2.toInt = u2 - u1) (hdv2 : dv2.toInt = v2 - v1) :
    uvForwardMonoInt u0 v0 u1 v1 u2 v2 ↔
      if du1 ≠ 0#64 then du2 ≠ 0#64 ∧ ((du1 ^^^ du2) >>> 63#64) = 0#64
      else dv1 ≠ 0#64 ∧ dv2 ≠ 0#64 ∧ ((dv1 ^^^ dv2) >>> 63#64) = 0#64 := by
  have hcol0 : (u1 - u0) * (v2 - v1) = (v1 - v0) * (u2 - u1) := hcol
  have hsame := uvForwardMono_iff_same_sign_of_collinear hcol
  rw [hsame]
  split
  · rename_i hdu1Ne
    have hu1Ne : u1 - u0 ≠ 0 := fun h => hdu1Ne (BitVec.eq_of_toInt_eq (by rw [hdu1, h]; rfl))
    constructor
    · intro hc
      have hu2Ne : du2 ≠ 0#64 := by
        intro h0
        have hu20 : u2 - u1 = 0 := by rw [← hdu2, h0]; rfl
        rw [hu20, Int.mul_zero] at hcol0
        have hv20 : v2 - v1 = 0 := by
          rcases Int.mul_eq_zero.mp hcol0 with h | h
          · exact absurd h hu1Ne
          · exact h
        rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      refine ⟨hu2Ne, (bv64_xor_sign_zero_iff du1 du2 hdu1Ne hu2Ne).mpr ?_⟩
      rw [hdu1, hdu2]
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · have hnn := mul_nonneg_of_collinear_pos_left hcol0.symm (Int.mul_pos h1 h2)
        have hu2NeZ : u2 - u1 ≠ 0 := fun h => hu2Ne (BitVec.eq_of_toInt_eq (by rw [hdu2, h]; rfl))
        by_cases hp : u1 - u0 > 0
        · left; refine ⟨hp, ?_⟩
          by_cases hp2 : u2 - u1 > 0
          · exact hp2
          · exfalso; have := Int.mul_neg_of_pos_of_neg hp (by omega : u2 - u1 < 0); omega
        · right; refine ⟨by omega, ?_⟩
          by_cases hn2 : u2 - u1 < 0
          · exact hn2
          · exfalso
            have := Int.mul_neg_of_neg_of_pos (by omega : u1 - u0 < 0) (by omega : u2 - u1 > 0)
            omega
      · have hnn := mul_nonneg_of_collinear_pos_left hcol0.symm (Int.mul_pos_of_neg_of_neg h1 h2)
        have hu2NeZ : u2 - u1 ≠ 0 := fun h => hu2Ne (BitVec.eq_of_toInt_eq (by rw [hdu2, h]; rfl))
        by_cases hp : u1 - u0 > 0
        · left; refine ⟨hp, ?_⟩
          by_cases hp2 : u2 - u1 > 0
          · exact hp2
          · exfalso; have := Int.mul_neg_of_pos_of_neg hp (by omega : u2 - u1 < 0); omega
        · right; refine ⟨by omega, ?_⟩
          by_cases hn2 : u2 - u1 < 0
          · exact hn2
          · exfalso
            have := Int.mul_neg_of_neg_of_pos (by omega : u1 - u0 < 0) (by omega : u2 - u1 > 0)
            omega
    · rintro ⟨hdu2Ne, hxor⟩
      have hss := (bv64_xor_sign_zero_iff du1 du2 hdu1Ne hdu2Ne).mp hxor
      rw [hdu1, hdu2] at hss
      rcases hss with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · rename_i hdu1Eq
    have hdu10 : du1 = 0#64 := by
      by_cases h : du1 = 0#64
      · exact h
      · exact absurd h hdu1Eq
    have hu10 : u1 - u0 = 0 := by rw [← hdu1, hdu10]; rfl
    constructor
    · intro hc
      rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · omega
      · have hv1Ne : dv1 ≠ 0#64 := fun h => by rw [← hdv1, h] at h1; exact absurd h1 (by decide)
        have hv2Ne : dv2 ≠ 0#64 := fun h => by rw [← hdv2, h] at h2; exact absurd h2 (by decide)
        exact ⟨hv1Ne, hv2Ne,
          (bv64_xor_sign_zero_iff dv1 dv2 hv1Ne hv2Ne).mpr (Or.inl ⟨by omega, by omega⟩)⟩
      · have hv1Ne : dv1 ≠ 0#64 := fun h => by rw [← hdv1, h] at h1; exact absurd h1 (by decide)
        have hv2Ne : dv2 ≠ 0#64 := fun h => by rw [← hdv2, h] at h2; exact absurd h2 (by decide)
        exact ⟨hv1Ne, hv2Ne,
          (bv64_xor_sign_zero_iff dv1 dv2 hv1Ne hv2Ne).mpr (Or.inr ⟨by omega, by omega⟩)⟩
    · rintro ⟨hv1Ne, hv2Ne, hxor⟩
      have hss := (bv64_xor_sign_zero_iff dv1 dv2 hv1Ne hv2Ne).mp hxor
      rw [hdv1, hdv2] at hss
      rcases hss with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))

#assert_std3 bv64_xor_sign_zero_iff
#assert_std3 uvForwardMono_iff_xor_of_collinear
#assert_std3 uvForwardMono_iff_same_sign_of_collinear
#assert_std3 uvCollinear_forward_implies_strictBetween
#assert_std3 uvCollinear_forward_convex_comb

/-! ## 4. DCEL Twin Involution & `UV_POLE_EDGE` Retention -/

public theorem dcelTwinsValid_twin_injective {hes : List UvHalfEdgeModel} {nV nL : Nat}
    (h : DcelTwinsValid hes nV nL) {e1 e2 : Nat} (h1 : e1 < hes.length) (h2 : e2 < hes.length)
    (heq : (hes[e1]'h1).twin = (hes[e2]'h2).twin) : e1 = e2 := by
  obtain ⟨_, _, _, _, hall⟩ := h
  obtain ⟨_, _, _, _, _, htw1, _, _, _, hinv1, _⟩ := hall e1 h1
  obtain ⟨_, _, _, _, _, htw2, _, _, _, hinv2, _⟩ := hall e2 h2
  have htwEq : hes[(hes[e1]'h1).twin]'htw1 = hes[(hes[e2]'h2).twin]'htw2 := by
    congr 1
  have := congrArg UvHalfEdgeModel.twin htwEq
  rw [hinv1, hinv2] at this
  exact this

public theorem dcelTwinsValid_pole_retained {hes : List UvHalfEdgeModel} {nV nL e : Nat}
    (h : DcelTwinsValid hes nV nL) (he : e < hes.length) (hpole : (hes[e]'he).isPole) :
    (hes[e]'he).isActive ∧
    ∃ (htw : (hes[e]'he).twin < hes.length) (hnx : (hes[e]'he).next < hes.length),
      (hes[(hes[e]'he).twin]'htw).isPole ∧
      (hes[(hes[e]'he).twin]'htw).isActive ∧
      (hes[e]'he).next ≠ e ∧
      (hes[(hes[e]'he).next]'hnx).loopId = (hes[e]'he).loopId ∧
      (hes[(hes[e]'he).next]'hnx).vFrom = (hes[e]'he).vTo := by
  obtain ⟨_, _, _, _, hall⟩ := h
  obtain ⟨_, _, _, _, hact, htw, hnx, _, _, _, _, _, hpoleTw, _, hnxNe, _, _, _, hnxLp, _, hnxVf⟩ :=
    hall e he
  obtain ⟨_, _, _, _, hactTw, _⟩ := hall (hes[e]'he).twin htw
  refine ⟨hact, htw, hnx, ?_, hactTw, hnxNe, hnxLp, hnxVf⟩
  unfold UvHalfEdgeModel.isPole at hpole ⊢
  rw [hpoleTw]; exact hpole

#assert_std3 dcelTwinsValid_twin_injective
#assert_std3 dcelTwinsValid_pole_retained

/-! ## 5. CW Hole-Nesting Lowest-Slab Probe Uniqueness -/

public theorem uvCwHoleProbeValid_unique {hes : List UvHalfEdgeModel} {sk : List (BitVec 64)}
    {lp mv e1 e2 : Nat}
    (h1 : UvCwHoleProbeValid hes sk lp mv e1)
    (h2 : UvCwHoleProbeValid hes sk lp mv e2) : e1 = e2 := by
  by_cases hne : e1 = e2
  · exact hne
  · exfalso
    obtain ⟨he1, hsk1, hact1, hlp1, hvt1, _, hmin1⟩ := h1
    obtain ⟨he2, hsk2, hact2, hlp2, hvt2, _, hmin2⟩ := h2
    have hlt12 : sk[e1]'hsk1 < sk[e2]'hsk2 :=
      hmin1 e2 he2 hsk2 (Ne.symm hne) ⟨hact2, hlp2, Or.inl hvt2⟩
    have hlt21 : sk[e2]'hsk2 < sk[e1]'hsk1 :=
      hmin2 e1 he1 hsk1 hne ⟨hact1, hlp1, Or.inl hvt1⟩
    rw [BitVec.lt_def] at hlt12 hlt21
    omega

#assert_std3 uvCwHoleProbeValid_unique

/-! ## 6. UV Face Loop Edge-Sum & Outer-Loop Uniqueness -/

public theorem uvLoopEdgeSum_append (xs ys : List UvLoopDescModel) :
    uvLoopEdgeSum (xs ++ ys) = uvLoopEdgeSum xs + uvLoopEdgeSum ys := by
  unfold uvLoopEdgeSum
  rw [List.foldl_append]
  suffices ∀ (zs : List UvLoopDescModel) (init : Nat),
      zs.foldl (fun acc l => acc + l.edgeCnt) init =
        init + zs.foldl (fun acc l => acc + l.edgeCnt) 0 by
    exact this ys _
  intro zs
  induction zs with
  | nil => intro init; simp
  | cons z rest ih =>
    intro init
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + z.edgeCnt), ih z.edgeCnt, Nat.add_assoc]

public theorem uvLoopEdgeSum_take_succ (loops : List UvLoopDescModel) (i : Nat)
    (hi : i < loops.length) :
    uvLoopEdgeSum (loops.take (i + 1)) = uvLoopEdgeSum (loops.take i) + (loops[i]'hi).edgeCnt := by
  rw [List.take_succ_eq_append_getElem hi, uvLoopEdgeSum_append]
  simp [uvLoopEdgeSum]

public theorem uvLoopEdgeSum_take_le (loops : List UvLoopDescModel) (i : Nat) :
    uvLoopEdgeSum (loops.take i) ≤ uvLoopEdgeSum loops := by
  have hsp : uvLoopEdgeSum loops = uvLoopEdgeSum (loops.take i ++ loops.drop i) :=
    congrArg uvLoopEdgeSum (List.take_append_drop i loops).symm
  rw [hsp, uvLoopEdgeSum_append]
  exact Nat.le_add_right _ _

public theorem faceNestingValid_unique_outer {loops : List UvLoopDescModel} {fid fcnt : Nat}
    (h : FaceNestingValid loops fid fcnt) {i j : Nat}
    (hi : i < loops.length) (hj : j < loops.length)
    (hoi : (loops[i]'hi).orient = uvLoopCcwOrient)
    (hoj : (loops[j]'hj).orient = uvLoopCcwOrient) : i = j := by
  obtain ⟨_, _, _, _, _, outerIdx, ho, _, _, hallHoles⟩ := h
  have h1 : i = outerIdx := by
    by_cases hne : i = outerIdx
    · exact hne
    · exfalso
      have := (hallHoles i hi hne).1
      rw [hoi] at this; exact absurd this (by decide)
  have h2 : j = outerIdx := by
    by_cases hne : j = outerIdx
    · exact hne
    · exfalso
      have := (hallHoles j hj hne).1
      rw [hoj] at this; exact absurd this (by decide)
  exact h1.trans h2.symm

#assert_std3 uvLoopEdgeSum_append
#assert_std3 uvLoopEdgeSum_take_succ
#assert_std3 uvLoopEdgeSum_take_le
#assert_std3 faceNestingValid_unique_outer

/-! ## 7. Coplanar Sub-Face Merge Set-Union Preservation & Twin-Seam Flux Cancellation -/

public theorem coplanarFacesMergeable_seam_flux_cancel {f1 f2 : CoplanarFaceDescModel}
    {hes : List UvHalfEdgeModel} {e1 : Nat}
    (h : CoplanarFacesMergeable f1 f2 hes e1) :
    ∃ (he1 : e1 < hes.length) (he2 : (hes[e1]'he1).twin < hes.length),
      ∀ (a b : Nat),
        boundaryEdgeFlux (hes[e1]'he1) a b +
        boundaryEdgeFlux (hes[(hes[e1]'he1).twin]'he2) a b = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, he1, he2, _, _, hvf, hvt, _⟩ := h
  refine ⟨he1, he2, fun a b => ?_⟩
  unfold boundaryEdgeFlux
  rw [hvf, hvt]
  by_cases h1 : ((hes[e1]'he1).vFrom == a && (hes[e1]'he1).vTo == b) = true <;>
  by_cases h2 : ((hes[e1]'he1).vFrom == b && (hes[e1]'he1).vTo == a) = true
  · have ha : (hes[e1]'he1).vTo == a := by simp only [Bool.and_eq_true] at h2; exact h2.2
    have hb : (hes[e1]'he1).vFrom == b := by simp only [Bool.and_eq_true] at h2; exact h2.1
    have hc : (hes[e1]'he1).vTo == b := by simp only [Bool.and_eq_true] at h1; exact h1.2
    have hd : (hes[e1]'he1).vFrom == a := by simp only [Bool.and_eq_true] at h1; exact h1.1
    simp [ha, hb, hc, hd]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
    have h2' : ((hes[e1]'he1).vTo == a && (hes[e1]'he1).vFrom == b) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hb : (hes[e1]'he1).vFrom = b
      · left; intro ha; exact h2 ⟨hb, ha⟩
      · right; exact hb
    have h1' : ((hes[e1]'he1).vTo == b && (hes[e1]'he1).vFrom == a) = true := by
      simp [h1.1, h1.2]
    have h1'' : ((hes[e1]'he1).vFrom == a && (hes[e1]'he1).vTo == b) = true := by
      simp [h1.1, h1.2]
    have h2'' : ((hes[e1]'he1).vFrom == b && (hes[e1]'he1).vTo == a) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hb : (hes[e1]'he1).vFrom = b
      · right; intro ha; exact h2 ⟨hb, ha⟩
      · left; exact hb
    rw [h1'', h2'', h2', h1']; decide
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
    have h1' : ((hes[e1]'he1).vTo == b && (hes[e1]'he1).vFrom == a) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases ha : (hes[e1]'he1).vFrom = a
      · left; intro hb; exact h1 ⟨ha, hb⟩
      · right; exact ha
    have h2' : ((hes[e1]'he1).vTo == a && (hes[e1]'he1).vFrom == b) = true := by
      simp [h2.1, h2.2]
    have h1'' : ((hes[e1]'he1).vFrom == a && (hes[e1]'he1).vTo == b) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases ha : (hes[e1]'he1).vFrom = a
      · right; intro hb; exact h1 ⟨ha, hb⟩
      · left; exact ha
    have h2'' : ((hes[e1]'he1).vFrom == b && (hes[e1]'he1).vTo == a) = true := by
      simp [h2.1, h2.2]
    rw [h1'', h2'', h2', h1']; decide
  · have h1f : ((hes[e1]'he1).vFrom == a && (hes[e1]'he1).vTo == b) = false :=
      Bool.eq_false_iff.mpr h1
    have h2f : ((hes[e1]'he1).vFrom == b && (hes[e1]'he1).vTo == a) = false :=
      Bool.eq_false_iff.mpr h2
    have h1f' : ((hes[e1]'he1).vTo == b && (hes[e1]'he1).vFrom == a) = false := by
      rw [Bool.and_comm]; exact h1f
    have h2f' : ((hes[e1]'he1).vTo == a && (hes[e1]'he1).vFrom == b) = false := by
      rw [Bool.and_comm]; exact h2f
    rw [h1f, h2f, h1f', h2f']; decide

public theorem coplanarFaceUnion_subset_plane {planePts s1 s2 : Set3}
    (hs1 : ∀ p, s1 p → planePts p) (hs2 : ∀ p, s2 p → planePts p) :
    ∀ p, CoplanarFaceUnion s1 s2 p → planePts p := by
  rintro p (h1 | h2)
  · exact hs1 p h1
  · exact hs2 p h2

public theorem coplanarFaceUnion_preserves_set3 (s1 s2 : Set3) :
    SetEq3 (CoplanarFaceUnion s1 s2) (fun p => s1 p ∨ s2 p) :=
  fun _ => Iff.rfl

#assert_std3 coplanarFacesMergeable_seam_flux_cancel
#assert_std3 coplanarFaceUnion_subset_plane
#assert_std3 coplanarFaceUnion_preserves_set3

end LeanQbe.T.Examples.BRep.Proofs
