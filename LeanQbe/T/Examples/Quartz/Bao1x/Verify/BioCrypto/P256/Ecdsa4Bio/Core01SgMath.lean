/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01FeMulMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.SharedField
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256CurveMath
import Kraken.RISCV.Semantics
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 0 & Core 1 Word-Level Algebra for `fe_freeze`, `sg_update_de_{p,n}`

Pure word-level arithmetic specifications (zero Kraken state) linking the exact RV32IMC
instruction sequences in `p256_4core_c0` and `p256_4core_c1` to `P256FieldMath` and
`P256SafeGcdMath`:
1. `feFreezeWords` + `evalWords32_feFreezeWords`: exact canonical reduction `x % p256`.
2. `sgMac8` + `sgMac8_spec`: exact 8-limb signed MAC `u * d + v * e = out + q0 * 2^256`.
3. `sgUpdateDePWords` + `evalWords32_sgUpdateDePWords`: 2-pass `FAST_SG_DE_P` fold matching
   `P256SafeGcdMath.sgUpdateDe2Fold p256Delta` and `sgUpdateDeP_spec`.
4. `sgUpdateDeNWords` + `evalWords32_sgUpdateDeNWords`: 2-pass `K_N` fold matching
   `P256SafeGcdMath.sgUpdateDe2Fold kN` and `sgUpdateDeN_spec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

theorem evalWords32_lt_pow256 {ws : List (BitVec 32)} (hl : ws.length = 8) :
    evalWords32 ws < 2 ^ 256 := evalWords32_8_lt hl

/-! ## 1. `fe_freeze`: Exact Canonical Reduction mod `p256` -/

/-- Exact 17-instruction constant-time `x ≥ p256` predicate computed by `fe_freeze`. -/
def feFreezeGeP (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) : BitVec 32 :=
  let a3 := ((w0 &&& w1) &&& w2) + 1#32
  let a5_0 : BitVec 32 := if a3.ult 1#32 then 1#32 else 0#32
  let a3_1 := (w3 ||| w4) ||| w5
  let a5_1 := a5_0 ||| a3_1
  let a5_2 : BitVec 32 := if (0#32 : BitVec 32).ult a5_1 then 1#32 else 0#32
  let a3_2 := w6 + a5_2
  let a4 : BitVec 32 := if a3_2.ult a5_2 then 1#32 else 0#32
  let a3_3 := a3_2 + (-2#32)
  let a5_3 : BitVec 32 := (if a3_3.ult (-2#32) then 1#32 else 0#32) ||| a4
  let a3_4 := w7 + a5_3
  if a3_4.ult a5_3 then 1#32 else 0#32

/-- Exact 8-word output of `fe_freeze` on `xs`. -/
def feFreezeWords (xs : List (BitVec 32)) : List (BitVec 32) :=
  let w0 := xs.getD 0 0#32
  let w1 := xs.getD 1 0#32
  let w2 := xs.getD 2 0#32
  let w3 := xs.getD 3 0#32
  let w4 := xs.getD 4 0#32
  let w5 := xs.getD 5 0#32
  let w6 := xs.getD 6 0#32
  let w7 := xs.getD 7 0#32
  lazyFoldAddWords w0 w1 w2 w3 w4 w5 w6 w7 (feFreezeGeP w0 w1 w2 w3 w4 w5 w6 w7)

private theorem evalWords32_8_eq (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] =
      (w0.toNat + 2 ^ 32 * w1.toNat + 2 ^ 64 * w2.toNat) +
      2 ^ 96 * (w3.toNat + 2 ^ 32 * w4.toNat + 2 ^ 64 * w5.toNat) +
      2 ^ 192 * w6.toNat + 2 ^ 224 * w7.toNat := by
  simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero, Nat.mul_add,
    ← Nat.mul_assoc, ← Nat.pow_add, Nat.reduceAdd, Nat.add_assoc]

private theorem bv32_and3_add1_eq_zero (w0 w1 w2 : BitVec 32) :
    ((w0 &&& w1) &&& w2) + 1#32 = 0#32 ↔
      w0.toNat = 2 ^ 32 - 1 ∧ w1.toNat = 2 ^ 32 - 1 ∧ w2.toNat = 2 ^ 32 - 1 := by
  have hall : ∀ w : BitVec 32, w = BitVec.allOnes 32 ↔ w.toNat = 2 ^ 32 - 1 := fun w =>
    ⟨fun h => by simp [h], fun h => BitVec.eq_of_toNat_eq (by simp [h])⟩
  rw [← hall, ← hall, ← hall]
  constructor
  · intro h
    have h1 : (w0 &&& w1) &&& w2 = BitVec.allOnes 32 := by
      have := congrArg (· - 1#32) h
      simpa [BitVec.add_sub_cancel] using this
    have eq1 : ∀ w : BitVec 32, (∀ i < 32, w.getLsbD i = true) → w = BitVec.allOnes 32 :=
      fun w hw => BitVec.eq_of_getLsbD_eq fun i hi => by
        rw [hw i hi, BitVec.getLsbD_allOnes, decide_eq_true hi]
    refine ⟨eq1 w0 fun i hi => ?_, eq1 w1 fun i hi => ?_, eq1 w2 fun i hi => ?_⟩ <;>
    · have hb := congrArg (·.getLsbD i) h1
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, decide_eq_true hi] at hb
      simp only [Bool.and_eq_true] at hb
      first | exact hb.1.1 | exact hb.1.2 | exact hb.2
  · rintro ⟨rfl, rfl, rfl⟩
    decide

private theorem bv32_or3_eq_zero (w3 w4 w5 : BitVec 32) :
    (w3 ||| w4) ||| w5 = 0#32 ↔ w3.toNat = 0 ∧ w4.toNat = 0 ∧ w5.toNat = 0 := by
  have hz : ∀ w : BitVec 32, w = 0#32 ↔ w.toNat = 0 := fun w =>
    ⟨fun h => by simp [h], fun h => BitVec.eq_of_toNat_eq h⟩
  rw [← hz, ← hz, ← hz]
  constructor
  · intro h
    have eq0 : ∀ w : BitVec 32, (∀ i < 32, w.getLsbD i = false) → w = 0#32 :=
      fun w hw => BitVec.eq_of_getLsbD_eq fun i hi => by rw [hw i hi, BitVec.getLsbD_zero]
    refine ⟨eq0 w3 fun i hi => ?_, eq0 w4 fun i hi => ?_, eq0 w5 fun i hi => ?_⟩ <;>
    · have hb := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      first | exact hb.1.1 | exact hb.1.2 | exact hb.2
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private theorem p256_le_evalWords32_iff (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    p256 ≤ evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] ↔
      w7.toNat = 2 ^ 32 - 1 ∧
      (2 ≤ w6.toNat ∨ (w6.toNat = 1 ∧
        (¬(w3.toNat = 0 ∧ w4.toNat = 0 ∧ w5.toNat = 0) ∨
         (w0.toNat = 2 ^ 32 - 1 ∧ w1.toNat = 2 ^ 32 - 1 ∧ w2.toNat = 2 ^ 32 - 1)))) := by
  have h0 := w0.isLt
  have h1 := w1.isLt
  have h2 := w2.isLt
  have h3 := w3.isLt
  have h4 := w4.isLt
  have h5 := w5.isLt
  have h6 := w6.isLt
  have h7 := w7.isLt
  let lo := w0.toNat + 2 ^ 32 * w1.toNat + 2 ^ 64 * w2.toNat
  let mid := w3.toNat + 2 ^ 32 * w4.toNat + 2 ^ 64 * w5.toNat
  have hloB : lo < 2 ^ 96 := by
    dsimp only [lo]
    omega
  have hmidB : mid < 2 ^ 96 := by
    dsimp only [mid]
    omega
  have hloMax : lo = 2 ^ 96 - 1 ↔
      w0.toNat = 2 ^ 32 - 1 ∧ w1.toNat = 2 ^ 32 - 1 ∧ w2.toNat = 2 ^ 32 - 1 := by
    dsimp only [lo]
    constructor <;> intro h <;> omega
  have hmid0 : mid = 0 ↔ w3.toNat = 0 ∧ w4.toNat = 0 ∧ w5.toNat = 0 := by
    dsimp only [mid]
    constructor <;> intro h <;> omega
  rw [evalWords32_8_eq, show p256 = (2 ^ 96 - 1) + 2 ^ 192 * 1 + 2 ^ 224 * (2 ^ 32 - 1) by
      unfold p256
      omega, ← hloMax, ← hmid0]
  change _ ≤ lo + 2 ^ 96 * mid + 2 ^ 192 * w6.toNat + 2 ^ 224 * w7.toNat ↔ _
  clear h0 h1 h2 h3 h4 h5 hloMax hmid0
  constructor
  · intro hle
    refine ⟨by omega, ?_⟩
    by_cases hw6 : 2 ≤ w6.toNat
    · exact Or.inl hw6
    · refine Or.inr ⟨by omega, ?_⟩
      by_cases hm : mid = 0
      · exact Or.inr (by omega)
      · exact Or.inl hm
  · rintro ⟨h7e, hw6 | ⟨hw6, hm | hl⟩⟩ <;> omega

private theorem bv32_add1_ult1 (w : BitVec 32) :
    (w + 1#32).ult 1#32 = decide (w.toNat = 2 ^ 32 - 1) := by
  have := w.isLt
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ult_iff_toNat_lt, decide_eq_true_iff, BitVec.toNat_add,
    show (1#32 : BitVec 32).toNat = 1 from rfl]
  omega

private theorem bv32_addm2_ultm2 (w : BitVec 32) :
    (w + (-2#32)).ult (-2#32) = decide (2 ≤ w.toNat) := by
  have := w.isLt
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ult_iff_toNat_lt, decide_eq_true_iff, BitVec.toNat_add,
    show (-2#32 : BitVec 32).toNat = 2 ^ 32 - 2 from rfl]
  omega

private theorem bv32_add1_addm2_ultm2 (w : BitVec 32) :
    (w + 1#32 + (-2#32)).ult (-2#32) = decide (1 ≤ w.toNat ∧ w.toNat < 2 ^ 32 - 1) := by
  have := w.isLt
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ult_iff_toNat_lt, decide_eq_true_iff, BitVec.toNat_add, BitVec.toNat_add,
    show (1#32 : BitVec 32).toNat = 1 from rfl,
    show (-2#32 : BitVec 32).toNat = 2 ^ 32 - 2 from rfl]
  omega

private theorem feFreeze_step67 (w6 w7 : BitVec 32) (mid : Bool) :
    (let a5_2 : BitVec 32 := if mid then 1#32 else 0#32
     let a3_2 := w6 + a5_2
     let a4 : BitVec 32 := if a3_2.ult a5_2 then 1#32 else 0#32
     let a3_3 := a3_2 + (-2#32)
     let a5_3 : BitVec 32 := (if a3_3.ult (-2#32) then 1#32 else 0#32) ||| a4
     let a3_4 := w7 + a5_3
     if a3_4.ult a5_3 then 1#32 else 0#32) =
    if w7.toNat = 2 ^ 32 - 1 ∧ (2 ≤ w6.toNat ∨ (w6.toNat = 1 ∧ mid = true))
    then 1#32 else 0#32 := by
  have := w6.isLt
  have := w7.isLt
  have h0 : ∀ w : BitVec 32, w.ult 0#32 = false := fun w => by simp [BitVec.ult]
  have h1or0 : (1#32 : BitVec 32) ||| 0#32 = 1#32 := rfl
  have h0or1 : (0#32 : BitVec 32) ||| 1#32 = 1#32 := rfl
  have h0or0 : (0#32 : BitVec 32) ||| 0#32 = 0#32 := rfl
  cases mid
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, h0, bv32_addm2_ultm2,
      and_false, or_false]
    by_cases h6 : 2 ≤ w6.toNat
    · simp only [h6, decide_true, ↓reduceIte, h1or0, bv32_add1_ult1, decide_eq_true_eq, and_true]
    · simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte, h0or0, BitVec.add_zero, h0,
        and_false]
  · simp only [↓reduceIte, bv32_add1_ult1, bv32_add1_addm2_ultm2, and_true]
    by_cases h6m : w6.toNat = 2 ^ 32 - 1
    · have h2 : 2 ≤ w6.toNat := by omega
      have hn : ¬(1 ≤ w6.toNat ∧ w6.toNat < 2 ^ 32 - 1) := by omega
      simp only [decide_eq_true h6m, decide_eq_false hn, Bool.false_eq_true, ↓reduceIte, h0or1,
        h2, true_or, bv32_add1_ult1, decide_eq_true_eq, and_true]
    · by_cases h6 : 1 ≤ w6.toNat
      · have hy : 1 ≤ w6.toNat ∧ w6.toNat < 2 ^ 32 - 1 := by omega
        have hor : 2 ≤ w6.toNat ∨ w6.toNat = 1 := by omega
        simp only [decide_eq_false h6m, decide_eq_true hy, Bool.false_eq_true, ↓reduceIte, h1or0,
          hor, bv32_add1_ult1, decide_eq_true_eq, and_true]
      · have hn : ¬(1 ≤ w6.toNat ∧ w6.toNat < 2 ^ 32 - 1) := by omega
        have hor : ¬(2 ≤ w6.toNat ∨ w6.toNat = 1) := by omega
        simp only [decide_eq_false h6m, decide_eq_false hn, Bool.false_eq_true, ↓reduceIte, h0or0,
          BitVec.add_zero, h0, hor, and_false]

theorem feFreezeGeP_eq_decide (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    feFreezeGeP w0 w1 w2 w3 w4 w5 w6 w7 =
      if p256 ≤ evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] then 1#32 else 0#32 := by
  let midP : Prop := ¬(w3.toNat = 0 ∧ w4.toNat = 0 ∧ w5.toNat = 0) ∨
    (w0.toNat = 2 ^ 32 - 1 ∧ w1.toNat = 2 ^ 32 - 1 ∧ w2.toNat = 2 ^ 32 - 1)
  have hult1 : (((w0 &&& w1) &&& w2) + 1#32).ult 1#32 =
      decide (((w0 &&& w1) &&& w2) + 1#32 = 0#32) := by
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.ult_iff_toNat_lt, decide_eq_true_iff]
    exact ⟨fun h => BitVec.eq_of_toNat_eq (by simp at h ⊢; omega), fun h => by simp [h]⟩
  have hmid : (if (0#32 : BitVec 32).ult
        ((if (((w0 &&& w1) &&& w2) + 1#32).ult 1#32 then (1#32 : BitVec 32) else 0#32) |||
         ((w3 ||| w4) ||| w5)) then (1#32 : BitVec 32) else 0#32) =
      if decide midP then 1#32 else 0#32 := by
    rw [hult1]
    have h0lt : ∀ x : BitVec 32, (0#32 : BitVec 32).ult x = true ↔ x ≠ 0#32 := fun x => by
      rw [BitVec.ult_iff_toNat_lt]
      exact ⟨fun h hz => by simp [hz] at h,
        fun h => by have : x.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz); simp; omega⟩
    by_cases hA : ((w0 &&& w1) &&& w2) + 1#32 = 0#32
    · have hne : (1#32 ||| ((w3 ||| w4) ||| w5)) ≠ 0#32 := fun hz => by
        have := congrArg (·.getLsbD 0) hz
        simp at this
      simp [midP, hA, (bv32_and3_add1_eq_zero w0 w1 w2).mp hA, (h0lt _).mpr hne]
    · by_cases hO : (w3 ||| w4) ||| w5 = 0#32
      · simp [midP, hA, hO, (bv32_or3_eq_zero w3 w4 w5).mp hO,
          mt (bv32_and3_add1_eq_zero w0 w1 w2).mpr hA]
      · simp [midP, hA, (h0lt _).mpr hO, mt (bv32_or3_eq_zero w3 w4 w5).mpr hO]
  dsimp only [feFreezeGeP]
  rw [hmid, feFreeze_step67]
  simp only [p256_le_evalWords32_iff, midP, decide_eq_true_eq]

/-- Exact correctness of `fe_freeze`: canonical output `< p256` equal to `evalWords32 xs % p256`. -/
theorem evalWords32_feFreezeWords {xs : List (BitVec 32)} (hx : xs.length = 8) :
    (feFreezeWords xs).length = 8 ∧
    evalWords32 (feFreezeWords xs) = evalWords32 xs % p256 ∧
    evalWords32 (feFreezeWords xs) < p256 := by
  match xs, hx with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    have hlt := evalWords32_8_lt (ws := [w0, w1, w2, w3, w4, w5, w6, w7]) rfl
    have hGe := feFreezeGeP_eq_decide w0 w1 w2 w3 w4 w5 w6 w7
    have hEv := evalWords32_lazyFoldAddWords w0 w1 w2 w3 w4 w5 w6 w7
      (feFreezeGeP w0 w1 w2 w3 w4 w5 w6 w7) (by rw [hGe]; split <;> simp)
    have hpD := p256_add_delta; have hpGt : 2 ^ 255 < p256 := by
      unfold p256
      omega
    have hval : evalWords32 (feFreezeWords [w0, w1, w2, w3, w4, w5, w6, w7]) =
        evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] % p256 := by
      dsimp only [feFreezeWords, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]
      rw [hEv, hGe]
      split <;> rename_i hc
      · rw [show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.one_mul, Nat.mod_eq_sub_mod hc,
          Nat.mod_eq_of_lt (show evalWords32 [w0, w1, w2, w3, w4, w5, w6,
            w7] - p256 < p256 by omega)]
        omega
      · rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero,
          Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, hval, by rw [hval]; exact Nat.mod_lt _ (by omega)⟩

/-! ## 2. Signed 8-Limb MAC (`sgMac8`) Shared by `sg_update_de_p` and `sg_update_de_n` -/

private theorem int_mul_bound_of_abs {u : Int} {x B : Nat} (hx : x ≤ B) :
    -((u.natAbs : Int) * (B : Int)) ≤ u * (x : Int) ∧
    u * (x : Int) ≤ (u.natAbs : Int) * (B : Int) := by
  have h1 : (u * (x : Int)).natAbs = u.natAbs * x := Int.natAbs_mul u x
  have h2 : u.natAbs * x ≤ u.natAbs * B := Nat.mul_le_mul_left u.natAbs hx
  have h3 : ((u * (x : Int)).natAbs : Int) ≤ ((u.natAbs * B : Nat) : Int) := by
    rw [h1]
    exact Int.ofNat_le.mpr h2
  rw [Int.natCast_mul] at h3
  omega

/-- Exact signed 64-bit split for `MUL` + `MULHSU`: `u.toInt * x.toNat = lo.toNat + hi.toInt *
2^32`. -/
theorem mulhsu32_spec (u x : BitVec 32) :
    u.toInt * (x.toNat : Int) = ((u * x).toNat : Int) + (rvMulhsu u x).toInt * (2 ^ 32 : Int) := by
  have hu := u.toInt_lt
  have huLo := u.le_toInt
  have hx := x.isLt
  have hB := int_mul_bound_of_abs (u := u.toInt) (x := x.toNat) (B := 2 ^ 32 - 1) (by omega)
  have huAbs : (u.toInt.natAbs : Int) ≤ 2 ^ 31 := by omega
  have hProdLo : -(2 ^ 63 : Int) ≤ u.toInt * (x.toNat : Int) := by
    have h1 : (u.toInt.natAbs : Int) * ((2 ^ 32 - 1 : Nat) : Int) ≤
        (2 ^ 31 : Int) * ((2 ^ 32 - 1 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right huAbs (by omega)
    have h32 : ((2 ^ 32 - 1 : Nat) : Int) = 2 ^ 32 - 1 := by omega
    rw [h32] at h1 hB
    omega
  have hProdHi : u.toInt * (x.toNat : Int) < (2 ^ 63 : Int) := by
    have h1 : (u.toInt.natAbs : Int) * ((2 ^ 32 - 1 : Nat) : Int) ≤
        (2 ^ 31 : Int) * ((2 ^ 32 - 1 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right huAbs (by omega)
    have h32 : ((2 ^ 32 - 1 : Nat) : Int) = 2 ^ 32 - 1 := by omega
    rw [h32] at h1 hB
    omega
  have hprod : (u.signExtend 64 * x.zeroExtend 64).toInt = u.toInt * (x.toNat : Int) := by
    have h1 : (u.signExtend 64).toInt = u.toInt := BitVec.toInt_signExtend_of_le (by decide)
    have h2 : (x.zeroExtend 64).toInt = (x.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.zeroExtend, BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
        ite_eq_left (by omega : 2 * x.toNat < 2 ^ 64)]
    rw [BitVec.toInt_mul, h1, h2, Int.bmod_def]
    split <;> omega
  have hlo : (u * x).toNat = (u.signExtend 64 * x.zeroExtend 64).toNat % 2 ^ 32 := by
    have hset : (u.signExtend 64 * x.zeroExtend 64).setWidth 32 = u * x := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.zeroExtend]
      have hsu : (u.signExtend 64).toNat % 2 ^ 32 = u.toNat := by
        rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth]
        have hu1 := u.isLt
        rw [Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]
        split <;> omega
      have hd : 2 ^ 32 ∣ 2 ^ 64 := by decide +kernel
      rw [Nat.mod_mod_of_dvd _ hd, Nat.mul_mod, hsu,
        Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]
    rw [← hset, BitVec.toNat_setWidth]
  have hhi : (rvMulhsu u x).toInt =
      ((u.signExtend 64 * x.zeroExtend 64).toInt -
        (((u.signExtend 64 * x.zeroExtend 64).toNat % 2 ^ 32 : Nat) : Int)) / (2 ^ 32 : Int) := by
    unfold rvMulhsu
    have hP := (u.signExtend 64 * x.zeroExtend 64).isLt
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hdiv : (u.signExtend 64 * x.zeroExtend 64).toNat / 2 ^ 32 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hdiv]
    split <;> split <;> omega
  have hdiv : (2 ^ 32 : Int) ∣ (u.toInt * (x.toNat : Int) - ((u * x).toNat : Int)) := by
    rw [← hprod, hlo, BitVec.toInt_eq_toNat_cond]
    have hP := (u.signExtend 64 * x.zeroExtend 64).isLt
    split <;> omega
  rw [hhi, ← hlo, hprod]
  omega

/-- Exact 1-limb signed MAC step shared by `.Lsdp_mac` (C0) and `.Lsdn_mac` (C1). -/
def sgMacLimb (u v d e carry : BitVec 32) : BitVec 32 × BitVec 32 :=
  let p0 := u * d
  let h0 := rvMulhsu u d
  let p1 := v * e
  let h1 := rvMulhsu v e
  let s1 := p0 + p1
  let c1 : BitVec 32 := if s1.ult p1 then 1#32 else 0#32
  let out := s1 + carry
  let c2 : BitVec 32 := if out.ult carry then 1#32 else 0#32
  let sc := carry.sshiftRight 31
  let carry' := ((sc + (h0 + h1)) + c1) + c2
  (out, carry')

private theorem sshiftRight31_toInt (x : BitVec 32) :
    (x.sshiftRight 31).toInt = if x.toInt < 0 then -1 else 0 := by
  have hx := x.toInt_lt
  have hxl := x.le_toInt
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  split <;> omega

private theorem bv32_toInt_eq_of_range {x : BitVec 32} {z : Int}
    (hlo : -(2 ^ 31 : Int) ≤ z) (hhi : z < (2 ^ 31 : Int))
    (hmod : (x.toNat : Int) % (2 ^ 32 : Int) = z % (2 ^ 32 : Int)) : x.toInt = z := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hx := x.isLt
  split <;> omega

private theorem bv32_toNat_emod (x : BitVec 32) :
    (x.toNat : Int) % (2 ^ 32 : Int) = x.toInt % (2 ^ 32 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

private theorem bv32_add_emod {a b : BitVec 32} {za zb : Int}
    (ha : (a.toNat : Int) % (2 ^ 32 : Int) = za % (2 ^ 32 : Int))
    (hb : (b.toNat : Int) % (2 ^ 32 : Int) = zb % (2 ^ 32 : Int)) :
    ((a + b).toNat : Int) % (2 ^ 32 : Int) = (za + zb) % (2 ^ 32 : Int) := by
  have h2 : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := by omega
  rw [BitVec.toNat_add, Int.natCast_emod, h2, Int.emod_emod, Int.natCast_add,
    Int.add_emod, ha, hb, ← Int.add_emod]

private theorem bv32_add_carry_int (a b : BitVec 32) :
    ((a + b).toNat : Int) + (if (a + b).ult b then (1 : Int) else 0) * (2 ^ 32 : Int) =
      (a.toNat : Int) + b.toNat := by
  have h := bv32_add_carry a b
  have h1 : ((if (a + b).ult b then (1#32 : BitVec 32) else 0#32).toNat : Int) =
      if (a + b).ult b then 1 else 0 := by split <;> simp
  omega

private theorem bv32_sra31_split (c : BitVec 32) :
    (c.toNat : Int) + (c.sshiftRight 31).toInt * (2 ^ 32 : Int) = c.toInt := by
  rw [sshiftRight31_toInt, BitVec.toInt_eq_toNat_cond]
  have := c.isLt
  split <;> omega

private theorem bv32_ite01_emod (b : Bool) :
    ((if b then (1#32 : BitVec 32) else 0#32).toNat : Int) % (2 ^ 32 : Int) =
      (if b then (1 : Int) else 0) % (2 ^ 32 : Int) := by
  cases b <;> rfl

theorem sgMacLimb_spec (u v d e carry : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hc : -(2 ^ 30 : Int) ≤ carry.toInt ∧ carry.toInt ≤ 2 ^ 30) :
    let (out, carry') := sgMacLimb u v d e carry
    u.toInt * (d.toNat : Int) + v.toInt * (e.toNat : Int) + carry.toInt =
      (out.toNat : Int) + carry'.toInt * (2 ^ 32 : Int) ∧
    (-(2 ^ 30 : Int) ≤ carry'.toInt ∧ carry'.toInt ≤ 2 ^ 30) := by
  dsimp only [sgMacLimb]
  have hm0 := mulhsu32_spec u d
  have hm1 := mulhsu32_spec v e
  have hc1 := bv32_add_carry_int (u * d) (v * e)
  have hc2 := bv32_add_carry_int (u * d + v * e) carry
  have hcs := bv32_sra31_split carry
  let z : Int := (carry.sshiftRight 31).toInt + (rvMulhsu u d).toInt + (rvMulhsu v e).toInt +
    (if (u * d + v * e).ult (v * e) then (1 : Int) else 0) +
    (if (u * d + v * e + carry).ult carry then (1 : Int) else 0)
  have hTot : u.toInt * (d.toNat : Int) + v.toInt * (e.toNat : Int) + carry.toInt =
      ((u * d + v * e + carry).toNat : Int) + z * (2 ^ 32 : Int) := by
        dsimp only [z]
        grind
  have hBnd : -(2 ^ 30 : Int) ≤ z ∧ z ≤ 2 ^ 30 := by
    have := d.isLt
    have := e.isLt
    have := (u * d + v * e + carry).isLt
    have h1 := int_mul_bound_of_abs (u := u.toInt) (x := d.toNat) (B := 2 ^ 32 - 1) (by omega)
    have h2 := int_mul_bound_of_abs (u := v.toInt) (x := e.toNat) (B := 2 ^ 32 - 1) (by omega)
    have huvS : (u.toInt.natAbs : Int) * (2 ^ 32 - 1) + (v.toInt.natAbs : Int) * (2 ^ 32 - 1) ≤
        2 ^ 30 * (2 ^ 32 - 1) := by
      have : (u.toInt.natAbs + v.toInt.natAbs) * (2 ^ 32 - 1) ≤ 2 ^ 30 * (2 ^ 32 - 1) :=
        Nat.mul_le_mul_right _ huv
      have hcast := Int.ofNat_le.mpr this
      grind
    have h32 : ((2 ^ 32 - 1 : Nat) : Int) = 2 ^ 32 - 1 := by omega
    rw [h32] at h1 h2
    omega
  have hzEq : (((carry.sshiftRight 31 + (rvMulhsu u d + rvMulhsu v e)) +
      (if (u * d + v * e).ult (v * e) then 1#32 else 0#32)) +
      (if (u * d + v * e + carry).ult carry then 1#32 else 0#32)).toInt = z := by
    apply bv32_toInt_eq_of_range (by omega) (by omega)
    have hm := bv32_add_emod
      (bv32_add_emod
        (bv32_add_emod (bv32_toNat_emod (carry.sshiftRight 31))
          (bv32_add_emod (bv32_toNat_emod (rvMulhsu u d)) (bv32_toNat_emod (rvMulhsu v e))))
        (bv32_ite01_emod ((u * d + v * e).ult (v * e))))
      (bv32_ite01_emod ((u * d + v * e + carry).ult carry))
    simpa only [z, Int.add_assoc] using hm
  rw [hzEq]
  exact ⟨hTot, hBnd⟩

/-- Recursive 8-limb signed MAC loop matching `.Lsdp_mac` (C0) and `.Lsdn_mac` (C1). -/
def sgMacGo (u v : BitVec 32) : List (BitVec 32) → List (BitVec 32) → BitVec 32 →
    List (BitVec 32) × BitVec 32
  | [], _, c => ([], c)
  | _, [], c => ([], c)
  | d :: ds, e :: es, c =>
    let r := sgMacLimb u v d e c
    let tl := sgMacGo u v ds es r.2
    (r.1 :: tl.1, tl.2)

theorem sgMacGo_spec (u v : BitVec 32) (ds es : List (BitVec 32)) (c : BitVec 32)
    (hlen : ds.length = es.length)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hc : -(2 ^ 30 : Int) ≤ c.toInt ∧ c.toInt ≤ 2 ^ 30) :
    let r := sgMacGo u v ds es c
    r.1.length = ds.length ∧
    u.toInt * (evalWords32 ds : Int) + v.toInt * (evalWords32 es : Int) + c.toInt =
      (evalWords32 r.1 : Int) + r.2.toInt * ((2 ^ (32 * ds.length) : Nat) : Int) ∧
    (-(2 ^ 30 : Int) ≤ r.2.toInt ∧ r.2.toInt ≤ 2 ^ 30) := by
  induction ds generalizing es c with
  | nil =>
    cases es with
    | nil =>
      refine ⟨rfl, ?_, hc⟩
      simp only [sgMacGo, List.length_nil, evalWords32, LimbGrind.evalRadix, List.map]
      omega
    | cons _ _ => cases hlen
  | cons d ds ih =>
    cases es with
    | nil => cases hlen
    | cons e es =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      dsimp only [sgMacGo]
      have h1 := sgMacLimb_spec u v d e c huv hc
      dsimp only at h1
      have h2 := ih es (sgMacLimb u v d e c).2 hlen h1.2
      dsimp only at h2
      refine ⟨by simp [h2.1], ?_, h2.2.2⟩
      have hpow : (2 : Int) ^ (32 * (ds.length + 1)) =
          (2 : Int) ^ 32 * (2 : Int) ^ (32 * ds.length) := by
        rw [Nat.mul_add, Nat.mul_one, Int.pow_add]
        grind
      change u.toInt * ((d.toNat : Int) + (2 ^ 32 : Int) * (evalWords32 ds : Int)) +
        v.toInt * ((e.toNat : Int) + (2 ^ 32 : Int) * (evalWords32 es : Int)) + c.toInt =
        (((sgMacLimb u v d e c).1.toNat : Int) +
          (2 ^ 32 : Int) * (evalWords32 (sgMacGo u v ds es (sgMacLimb u v d e c).2).1 : Int)) +
        (sgMacGo u v ds es (sgMacLimb u v d e c).2).2.toInt *
          ((2 ^ (32 * (ds.length + 1)) : Nat) : Int)
      rw [Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl, hpow]
      have h2' : u.toInt * (evalWords32 ds : Int) + v.toInt * (evalWords32 es : Int) +
          (sgMacLimb u v d e c).2.toInt =
          (evalWords32 (sgMacGo u v ds es (sgMacLimb u v d e c).2).1 : Int) +
          (sgMacGo u v ds es (sgMacLimb u v d e c).2).2.toInt * (2 : Int) ^ (32 * ds.length) := by
        have h2a := h2.2.1
        rw [Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl] at h2a
        exact h2a
      grind

/-- Exact 8-limb signed MAC output `(out, q0)`. -/
def sgMac8 (u v : BitVec 32) (ds es : List (BitVec 32)) : List (BitVec 32) × BitVec 32 :=
  sgMacGo u v ds es 0#32

theorem sgMac8_spec (u v : BitVec 32) {ds es : List (BitVec 32)}
    (hd : ds.length = 8) (he : es.length = 8)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    let r := sgMac8 u v ds es
    r.1.length = 8 ∧
    u.toInt * (evalWords32 ds : Int) + v.toInt * (evalWords32 es : Int) =
      (evalWords32 r.1 : Int) + r.2.toInt * (2 ^ 256 : Int) ∧
    (-(2 ^ 30 : Int) ≤ r.2.toInt ∧ r.2.toInt ≤ 2 ^ 30) := by
  have h := sgMacGo_spec u v ds es 0#32 (hd.trans he.symm) huv (by simp)
  rw [hd] at h
  simpa [sgMac8] using h

/-! ## 3. Shared Signed Fold Helpers (`sgProp1`, `sgAddQ1`, `sgMulQ1`) & 2-Pass Folds mod `p` / `n`
-/

/-- Exact 1-limb signed carry propagation (`srai t2, t1, 31; add; sltu; add`). -/
def sgProp1 (w c : BitVec 32) : BitVec 32 × BitVec 32 :=
  let w' := w + c
  let cy : BitVec 32 := if w'.ult c then 1#32 else 0#32
  (w', c.sshiftRight 31 + cy)

/-- Exact 1-limb signed add-Q step (`.Lsdp_addq` / `.Lsdn_qstep`). -/
def sgAddQ1 (w c q : BitVec 32) : BitVec 32 × BitVec 32 :=
  let w1 := w + c
  let c1 : BitVec 32 := c.sshiftRight 31 + (if w1.ult c then 1#32 else 0#32)
  let w2 := w1 + q
  let c2 : BitVec 32 := (c1 + q.sshiftRight 31) + (if w2.ult q then 1#32 else 0#32)
  (w2, c2)

/-- Exact 1-limb signed `w + c + q * k` step (`.Lsdn_l03`). -/
def sgMulQ1 (w c q k : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo := q * k
  let hi := rvMulhsu q k
  let w1 := w + lo
  let cy1 : BitVec 32 := if w1.ult lo then 1#32 else 0#32
  let w2 := w1 + c
  let cy2 : BitVec 32 := if w2.ult c then 1#32 else 0#32
  (w2, ((c.sshiftRight 31 + hi) + cy1) + cy2)

theorem sgProp1_spec (w c : BitVec 32) (_hc : -(2 ^ 30 : Int) ≤ c.toInt ∧ c.toInt ≤ 2 ^ 30) :
    let r := sgProp1 w c
    (w.toNat : Int) + c.toInt = (r.1.toNat : Int) + r.2.toInt * (2 ^ 32 : Int) ∧
    (-1 ≤ r.2.toInt ∧ r.2.toInt ≤ 1) := by
  dsimp only [sgProp1]
  have hsc := sshiftRight31_toInt c
  have hcy := bv32_add_carry_int w c
  have hcs := bv32_sra31_split c
  let z : Int := (c.sshiftRight 31).toInt + (if (w + c).ult c then 1 else 0)
  have hzB : -1 ≤ z ∧ z ≤ 1 := by
    dsimp only [z]
    rw [hsc]
    split <;> split <;> omega
  have hzEq : (c.sshiftRight 31 + (if (w + c).ult c then 1#32 else 0#32)).toInt = z :=
    bv32_toInt_eq_of_range (by omega) (by omega)
      (bv32_add_emod (bv32_toNat_emod (c.sshiftRight 31)) (bv32_ite01_emod _))
  rw [hzEq]
  exact ⟨by dsimp only [z]; omega, hzB⟩

theorem sgAddQ1_spec (w c q : BitVec 32)
    (hc : -(2 ^ 30 : Int) ≤ c.toInt ∧ c.toInt ≤ 2 ^ 30)
    (hq : -(2 ^ 30 : Int) ≤ q.toInt ∧ q.toInt ≤ 2 ^ 30) :
    let r := sgAddQ1 w c q
    (w.toNat : Int) + c.toInt + q.toInt = (r.1.toNat : Int) + r.2.toInt * (2 ^ 32 : Int) ∧
    (-2 ≤ r.2.toInt ∧ r.2.toInt ≤ 2) := by
  dsimp only [sgAddQ1]
  have h1 := sgProp1_spec w c hc
  have h2 := sgProp1_spec (w + c) q hq
  dsimp only [sgProp1] at h1 h2
  have hSum : ((c.sshiftRight 31 + (if (w + c).ult c then 1#32 else 0#32)) +
      q.sshiftRight 31 + (if (w + c + q).ult q then 1#32 else 0#32)).toInt =
      (c.sshiftRight 31 + (if (w + c).ult c then 1#32 else 0#32)).toInt +
      (q.sshiftRight 31 + (if (w + c + q).ult q then 1#32 else 0#32)).toInt := by
    rw [BitVec.add_assoc]
    exact bv32_toInt_eq_of_range (by omega) (by omega)
      (bv32_add_emod (bv32_toNat_emod _) (bv32_toNat_emod _))
  rw [hSum]
  exact ⟨by omega, by omega⟩

theorem sgMulQ1_spec (w c q k : BitVec 32)
    (hc : -(2 ^ 30 : Int) ≤ c.toInt ∧ c.toInt ≤ 2 ^ 30)
    (hq : -(2 ^ 30 : Int) ≤ q.toInt ∧ q.toInt ≤ 2 ^ 30) :
    let r := sgMulQ1 w c q k
    (w.toNat : Int) + c.toInt + q.toInt * (k.toNat : Int) =
      (r.1.toNat : Int) + r.2.toInt * (2 ^ 32 : Int) ∧
    (-(2 ^ 30 : Int) ≤ r.2.toInt ∧ r.2.toInt ≤ 2 ^ 30) := by
  dsimp only [sgMulQ1]
  have hm := mulhsu32_spec q k
  have hcy1 := bv32_add_carry_int w (q * k)
  have hcy2 := bv32_add_carry_int (w + q * k) c
  have hcs := bv32_sra31_split c
  let z : Int := (c.sshiftRight 31).toInt + (rvMulhsu q k).toInt +
    (if (w + q * k).ult (q * k) then 1 else 0) + (if (w + q * k + c).ult c then 1 else 0)
  have hTot : (w.toNat : Int) + c.toInt + q.toInt * (k.toNat : Int) =
      ((w + q * k + c).toNat : Int) + z * (2 ^ 32 : Int) := by
        dsimp only [z]
        grind
  have hzB : -(2 ^ 30 : Int) ≤ z ∧ z ≤ 2 ^ 30 := by
    have := w.isLt
    have := k.isLt
    have := (w + q * k + c).isLt
    have hqk := int_mul_bound_of_abs (u := q.toInt) (x := k.toNat) (B := 2 ^ 32 - 1) (by omega)
    have hqA : (q.toInt.natAbs : Int) * ((2 ^ 32 - 1 : Nat) : Int) ≤
        (2 ^ 30 : Int) * ((2 ^ 32 - 1 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h32 : ((2 ^ 32 - 1 : Nat) : Int) = 2 ^ 32 - 1 := by omega
    rw [h32] at hqk hqA
    omega
  have hzEq : (((c.sshiftRight 31 + rvMulhsu q k) +
      (if (w + q * k).ult (q * k) then 1#32 else 0#32)) +
      (if (w + q * k + c).ult c then 1#32 else 0#32)).toInt = z :=
    bv32_toInt_eq_of_range (by omega) (by omega)
      (bv32_add_emod (bv32_add_emod
        (bv32_add_emod (bv32_toNat_emod _) (bv32_toNat_emod (rvMulhsu q k)))
        (bv32_ite01_emod _)) (bv32_ite01_emod _))
  rw [hzEq]
  exact ⟨hTot, hzB⟩

/-- One pass of `FAST_SG_DE_P` fold adding `q * K_P`. -/
def sgFoldPPass (ws : List (BitVec 32)) (q : BitVec 32) : List (BitVec 32) × BitVec 32 :=
  let nq := -q
  let r0 := sgProp1 (ws.getD 0 0#32) q
  let r1 := sgProp1 (ws.getD 1 0#32) r0.2
  let r2 := sgProp1 (ws.getD 2 0#32) r1.2
  let r3 := sgAddQ1 (ws.getD 3 0#32) r2.2 nq
  let r4 := sgProp1 (ws.getD 4 0#32) r3.2
  let r5 := sgProp1 (ws.getD 5 0#32) r4.2
  let r6 := sgAddQ1 (ws.getD 6 0#32) r5.2 nq
  let r7 := sgAddQ1 (ws.getD 7 0#32) r6.2 q
  ([r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1], r7.2)

/-- Exact 8-word output of `sg_update_de_p` (Core 0). -/
def sgUpdateDePWords (u v : BitVec 32) (ds es : List (BitVec 32)) : List (BitVec 32) :=
  let m := sgMac8 u v ds es
  let f1 := sgFoldPPass m.1 m.2
  (sgFoldPPass f1.1 f1.2).1

/-- The 4 non-trivial low words of `K_N = 2^256 - n256` (`const_KN4` in Core 1 `.rodata`). -/
def constKN4Words : List (BitVec 32) :=
  [0x039cdaaf#32, 0x0c46353d#32, 0x58e8617b#32, 0x43190552#32]

/-- One pass of `sg_update_de_n` fold adding `q * K_N`. -/
def sgFoldNPass (ws : List (BitVec 32)) (q : BitVec 32) : List (BitVec 32) × BitVec 32 :=
  let nq := -q
  let r0 := sgMulQ1 (ws.getD 0 0#32) 0#32 q 0x039cdaaf#32
  let r1 := sgMulQ1 (ws.getD 1 0#32) r0.2 q 0x0c46353d#32
  let r2 := sgMulQ1 (ws.getD 2 0#32) r1.2 q 0x58e8617b#32
  let r3 := sgMulQ1 (ws.getD 3 0#32) r2.2 q 0x43190552#32
  let r4 := sgProp1 (ws.getD 4 0#32) r3.2
  let r5 := sgProp1 (ws.getD 5 0#32) r4.2
  let r6 := sgAddQ1 (ws.getD 6 0#32) r5.2 nq
  let r7 := sgAddQ1 (ws.getD 7 0#32) r6.2 q
  ([r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1], r7.2)

/-- Exact 8-word output of `sg_update_de_n` (Core 1). -/
def sgUpdateDeNWords (u v : BitVec 32) (ds es : List (BitVec 32)) : List (BitVec 32) :=
  let m := sgMac8 u v ds es
  let f1 := sgFoldNPass m.1 m.2
  (sgFoldNPass f1.1 f1.2).1

private theorem neg_toInt_of_range {q : BitVec 32}
    (hq : -(2 ^ 30 : Int) ≤ q.toInt ∧ q.toInt ≤ 2 ^ 30) : (-q).toInt = -q.toInt := by
  have hq' := q.isLt
  rw [BitVec.toInt_neg, Int.bmod_def]
  split <;> omega

/-- Pure Horner telescoping over 8 limbs (zero 256-bit `omega`!). -/
private theorem horner8_tele (B : Int)
    (w0 w1 w2 w3 w4 w5 w6 w7 d0 d1 d2 d3 d4 d5 d6 d7
     o0 o1 o2 o3 o4 o5 o6 o7 c0 c1 c2 c3 c4 c5 c6 c7 : Int)
    (h0 : w0 + d0 = o0 + c0 * B) (h1 : w1 + c0 + d1 = o1 + c1 * B)
    (h2 : w2 + c1 + d2 = o2 + c2 * B) (h3 : w3 + c2 + d3 = o3 + c3 * B)
    (h4 : w4 + c3 + d4 = o4 + c4 * B) (h5 : w5 + c4 + d5 = o5 + c5 * B)
    (h6 : w6 + c5 + d6 = o6 + c6 * B) (h7 : w7 + c6 + d7 = o7 + c7 * B) :
    (w0 + B * (w1 + B * (w2 + B * (w3 + B * (w4 + B * (w5 + B * (w6 + B * w7))))))) +
    (d0 + B * (d1 + B * (d2 + B * (d3 + B * (d4 + B * (d5 + B * (d6 + B * d7))))))) =
    (o0 + B * (o1 + B * (o2 + B * (o3 + B * (o4 + B * (o5 + B * (o6 + B * o7))))))) +
    c7 * (B * (B * (B * (B * (B * (B * (B * B))))))) := by
  grind

private theorem horner8_mul_p (B q : Int) :
    q + B * (0 + B * (0 + B * (-q + B * (0 + B * (0 + B * (-q + B * q)))))) =
    q * (1 + B * (0 + B * (0 + B * (-1 + B * (0 + B * (0 + B * (-1 + B * 1))))))) := by
  grind

private theorem horner8_mul_n (B q k0 k1 k2 k3 : Int) :
    q * k0 + B * (q * k1 + B * (q * k2 + B * (q * k3 +
      B * (0 + B * (0 + B * (-q + B * q)))))) =
    q * (k0 + B * (k1 + B * (k2 + B * (k3 +
      B * (0 + B * (0 + B * (-1 + B * 1))))))) := by
  grind

theorem sgFoldPPass_spec {ws : List (BitVec 32)} {q : BitVec 32} (hw : ws.length = 8)
    (hq : -(2 ^ 30 : Int) ≤ q.toInt ∧ q.toInt ≤ 2 ^ 30) :
    let r := sgFoldPPass ws q
    r.1.length = 8 ∧
    (evalWords32 ws : Int) + q.toInt * (p256Delta : Int) =
      (evalWords32 r.1 : Int) + r.2.toInt * (2 ^ 256 : Int) := by
  match ws, hw with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    have hnq : (-q).toInt = -q.toInt := neg_toInt_of_range hq
    have hnqB : -(2 ^ 30 : Int) ≤ (-q).toInt ∧ (-q).toInt ≤ 2 ^ 30 := by omega
    dsimp only [sgFoldPPass, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    rcases hr0 : sgProp1 w0 q with ⟨o0, c0⟩
    rcases hr1 : sgProp1 w1 c0 with ⟨o1, c1⟩
    rcases hr2 : sgProp1 w2 c1 with ⟨o2, c2⟩
    rcases hr3 : sgAddQ1 w3 c2 (-q) with ⟨o3, c3⟩
    rcases hr4 : sgProp1 w4 c3 with ⟨o4, c4⟩
    rcases hr5 : sgProp1 w5 c4 with ⟨o5, c5⟩
    rcases hr6 : sgAddQ1 w6 c5 (-q) with ⟨o6, c6⟩
    rcases hr7 : sgAddQ1 w7 c6 q with ⟨o7, c7⟩
    have h0 := sgProp1_spec w0 q hq
    rw [hr0] at h0
    dsimp only at h0
    have h1 := sgProp1_spec w1 c0 (by omega)
    rw [hr1] at h1
    dsimp only at h1
    have h2 := sgProp1_spec w2 c1 (by omega)
    rw [hr2] at h2
    dsimp only at h2
    have h3 := sgAddQ1_spec w3 c2 (-q) (by omega) hnqB
    rw [hr3, hnq] at h3
    dsimp only at h3
    have h4 := sgProp1_spec w4 c3 (by omega)
    rw [hr4] at h4
    dsimp only at h4
    have h5 := sgProp1_spec w5 c4 (by omega)
    rw [hr5] at h5
    dsimp only at h5
    have h6 := sgAddQ1_spec w6 c5 (-q) (by omega) hnqB
    rw [hr6, hnq] at h6
    dsimp only at h6
    have h7 := sgAddQ1_spec w7 c6 q (by omega) hq
    rw [hr7] at h7
    dsimp only at h7
    refine ⟨rfl, ?_⟩
    have ht := horner8_tele (2 ^ 32 : Int) w0.toNat w1.toNat w2.toNat w3.toNat w4.toNat w5.toNat
      w6.toNat w7.toNat q.toInt 0 0 (-q.toInt) 0 0 (-q.toInt) q.toInt
      o0.toNat o1.toNat o2.toNat o3.toNat o4.toNat o5.toNat o6.toNat o7.toNat
      c0.toInt c1.toInt c2.toInt c3.toInt c4.toInt c5.toInt c6.toInt c7.toInt
      h0.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h7.1
    have hB8 : (2 ^ 32 : Int) * ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * ((2 ^ 32 : Int) *
        ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * (2 ^ 32 : Int))))))) = 2 ^ 256 := by
      simp only [← Int.pow_add]
    have hD : q.toInt + (2 ^ 32 : Int) * (0 + (2 ^ 32 : Int) * (0 + (2 ^ 32 : Int) *
        (-q.toInt + (2 ^ 32 : Int) * (0 + (2 ^ 32 : Int) * (0 + (2 ^ 32 : Int) *
        (-q.toInt + (2 ^ 32 : Int) * q.toInt)))))) = q.toInt * (p256Delta : Int) := by
      have hp : (p256Delta : Int) =
          1 + (2 ^ 32 : Int) * (0 + (2 ^ 32 : Int) * (0 + (2 ^ 32 : Int) *
          (-1 + (2 ^ 32 : Int) * (0 + (2 ^ 32 : Int) * (0 + (2 ^ 32 : Int) *
          (-1 + (2 ^ 32 : Int) * 1)))))) := by
        have p64 : (2 ^ 32 : Int) * 2 ^ 32 = 2 ^ 64 := by rw [← Int.pow_add]
        have p96 : (2 ^ 32 : Int) * 2 ^ 64 = 2 ^ 96 := by rw [← Int.pow_add]
        have p128 : (2 ^ 32 : Int) * 2 ^ 96 = 2 ^ 128 := by rw [← Int.pow_add]
        have p160 : (2 ^ 32 : Int) * 2 ^ 128 = 2 ^ 160 := by rw [← Int.pow_add]
        have p192 : (2 ^ 32 : Int) * 2 ^ 160 = 2 ^ 192 := by rw [← Int.pow_add]
        have p224 : (2 ^ 32 : Int) * 2 ^ 192 = 2 ^ 224 := by rw [← Int.pow_add]
        simp only [Int.zero_add, Int.mul_add, Int.mul_one, Int.mul_neg,
          p64, p96, p128, p160, p192, p224]
        unfold p256Delta p256
        omega
      rw [hp]
      exact horner8_mul_p (2 ^ 32 : Int) q.toInt
    rw [hB8, hD] at ht
    simpa only [evalWords32, LimbGrind.evalRadix, List.map, Int.natCast_add, Int.natCast_mul,
      Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl, Int.ofNat_zero, Int.mul_zero,
      Int.add_zero] using ht

theorem sgFoldNPass_spec {ws : List (BitVec 32)} {q : BitVec 32} (hw : ws.length = 8)
    (hq : -(2 ^ 30 : Int) ≤ q.toInt ∧ q.toInt ≤ 2 ^ 30) :
    let r := sgFoldNPass ws q
    r.1.length = 8 ∧
    (evalWords32 ws : Int) + q.toInt * (kN : Int) =
      (evalWords32 r.1 : Int) + r.2.toInt * (2 ^ 256 : Int) := by
  match ws, hw with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    have hnq : (-q).toInt = -q.toInt := neg_toInt_of_range hq
    have hnqB : -(2 ^ 30 : Int) ≤ (-q).toInt ∧ (-q).toInt ≤ 2 ^ 30 := by omega
    dsimp only [sgFoldNPass, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    rcases hr0 : sgMulQ1 w0 0#32 q 0x039cdaaf#32 with ⟨o0, c0⟩
    rcases hr1 : sgMulQ1 w1 c0 q 0x0c46353d#32 with ⟨o1, c1⟩
    rcases hr2 : sgMulQ1 w2 c1 q 0x58e8617b#32 with ⟨o2, c2⟩
    rcases hr3 : sgMulQ1 w3 c2 q 0x43190552#32 with ⟨o3, c3⟩
    rcases hr4 : sgProp1 w4 c3 with ⟨o4, c4⟩
    rcases hr5 : sgProp1 w5 c4 with ⟨o5, c5⟩
    rcases hr6 : sgAddQ1 w6 c5 (-q) with ⟨o6, c6⟩
    rcases hr7 : sgAddQ1 w7 c6 q with ⟨o7, c7⟩
    have h0 := sgMulQ1_spec w0 0#32 q 0x039cdaaf#32 (by simp) hq
    rw [hr0] at h0
    dsimp only at h0
    have h1 := sgMulQ1_spec w1 c0 q 0x0c46353d#32 h0.2 hq
    rw [hr1] at h1
    dsimp only at h1
    have h2 := sgMulQ1_spec w2 c1 q 0x58e8617b#32 h1.2 hq
    rw [hr2] at h2
    dsimp only at h2
    have h3 := sgMulQ1_spec w3 c2 q 0x43190552#32 h2.2 hq
    rw [hr3] at h3
    dsimp only at h3
    have h4 := sgProp1_spec w4 c3 h3.2
    rw [hr4] at h4
    dsimp only at h4
    have h5 := sgProp1_spec w5 c4 (by omega)
    rw [hr5] at h5
    dsimp only at h5
    have h6 := sgAddQ1_spec w6 c5 (-q) (by omega) hnqB
    rw [hr6, hnq] at h6
    dsimp only at h6
    have h7 := sgAddQ1_spec w7 c6 q (by omega) hq
    rw [hr7] at h7
    dsimp only at h7
    refine ⟨rfl, ?_⟩
    have hz0 : (0#32 : BitVec 32).toInt = 0 := rfl
    rw [hz0] at h0
    have ht := horner8_tele (2 ^ 32 : Int) w0.toNat w1.toNat w2.toNat w3.toNat w4.toNat w5.toNat
      w6.toNat w7.toNat
      (q.toInt * ((0x039cdaaf#32 : BitVec 32).toNat : Int))
      (q.toInt * ((0x0c46353d#32 : BitVec 32).toNat : Int))
      (q.toInt * ((0x58e8617b#32 : BitVec 32).toNat : Int))
      (q.toInt * ((0x43190552#32 : BitVec 32).toNat : Int))
      0 0 (-q.toInt) q.toInt
      o0.toNat o1.toNat o2.toNat o3.toNat o4.toNat o5.toNat o6.toNat o7.toNat
      c0.toInt c1.toInt c2.toInt c3.toInt c4.toInt c5.toInt c6.toInt c7.toInt
      (by simpa only [Int.add_zero] using h0.1) h1.1 h2.1 h3.1
      (by simpa only [Int.add_zero] using h4.1) (by simpa only [Int.add_zero] using h5.1) h6.1 h7.1
    have hB8 : (2 ^ 32 : Int) * ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * ((2 ^ 32 : Int) *
        ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * (2 ^ 32 : Int))))))) = 2 ^ 256 := by
      simp only [← Int.pow_add]
    have hK : (kN : Int) =
        ((0x039cdaaf#32 : BitVec 32).toNat : Int) +
        (2 ^ 32 : Int) * (((0x0c46353d#32 : BitVec 32).toNat : Int) +
        (2 ^ 32 : Int) * (((0x58e8617b#32 : BitVec 32).toNat : Int) +
        (2 ^ 32 : Int) * (((0x43190552#32 : BitVec 32).toNat : Int) +
        (2 ^ 32 : Int) * (0 + (2 ^ 32 : Int) * (0 + (2 ^ 32 : Int) *
        (-1 + (2 ^ 32 : Int) * 1)))))) := by
      have hk0 : (0x039cdaaf#32 : BitVec 32).toNat = 0x039cdaaf := rfl
      have hk1 : (0x0c46353d#32 : BitVec 32).toNat = 0x0c46353d := rfl
      have hk2 : (0x58e8617b#32 : BitVec 32).toNat = 0x58e8617b := rfl
      have hk3 : (0x43190552#32 : BitVec 32).toNat = 0x43190552 := rfl
      have p64 : (2 ^ 32 : Int) * 2 ^ 32 = 2 ^ 64 := by rw [← Int.pow_add]
      rw [hk0, hk1, hk2, hk3]
      simp only [Int.zero_add, Int.mul_add, Int.mul_one, Int.mul_neg, ← Int.mul_assoc, p64]
      unfold kN n256
      omega
    have hD : q.toInt * ((0x039cdaaf#32 : BitVec 32).toNat : Int) +
        (2 ^ 32 : Int) * (q.toInt * ((0x0c46353d#32 : BitVec 32).toNat : Int) +
        (2 ^ 32 : Int) * (q.toInt * ((0x58e8617b#32 : BitVec 32).toNat : Int) +
        (2 ^ 32 : Int) * (q.toInt * ((0x43190552#32 : BitVec 32).toNat : Int) +
        (2 ^ 32 : Int) * (0 + (2 ^ 32 : Int) * (0 + (2 ^ 32 : Int) *
        (-q.toInt + (2 ^ 32 : Int) * q.toInt)))))) = q.toInt * (kN : Int) := by
      rw [hK]
      exact horner8_mul_n (2 ^ 32 : Int) q.toInt _ _ _ _
    rw [hB8, hD] at ht
    simpa only [evalWords32, LimbGrind.evalRadix, List.map, Int.natCast_add, Int.natCast_mul,
      Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl, Int.ofNat_zero, Int.mul_zero,
      Int.add_zero] using ht

private theorem int_ediv_emod_unique {s B l q : Int} (hB : 0 < B)
    (hl : 0 ≤ l ∧ l < B) (heq : s = l + q * B) :
    l = s.emod B ∧ q = s.ediv B := by
  have hmod : s.emod B = l := by
    rw [heq]
    change (l + q * B) % B = l
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hl.1 hl.2]
  have hdiv : s.ediv B = q := by
    rw [heq]
    change (l + q * B) / B = q
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hl.1 hl.2, Int.zero_add]
  exact ⟨hmod.symm, hdiv.symm⟩

private theorem twoFold_link {M K : Nat} (hMK : M + K = 2 ^ 256) (hK0 : 0 < K) (hK : K < 2 ^ 224)
    {u v : Int} {d e : Nat} (hd : d < 2 ^ 256) (he : e < 2 ^ 256)
    (huv : u.natAbs + v.natAbs ≤ 2 ^ 30)
    {l0 l1 l2 : Nat} {q0 q1 q2 : Int}
    (hl0 : l0 < 2 ^ 256) (hl1 : l1 < 2 ^ 256) (hl2 : l2 < 2 ^ 256)
    (hm : u * (d : Int) + v * (e : Int) = (l0 : Int) + q0 * (2 ^ 256 : Int))
    (hf1 : (l0 : Int) + q0 * (K : Int) = (l1 : Int) + q1 * (2 ^ 256 : Int))
    (hf2 : (l1 : Int) + q1 * (K : Int) = (l2 : Int) + q2 * (2 ^ 256 : Int)) :
    (l2 : Int) = sgUpdateDe2Fold K u v d e ∧ q2 = 0 ∧
    (l2 : Int) % (M : Int) = (u * (d : Int) + v * (e : Int)) % (M : Int) := by
  have hsp := sgUpdateDe2Fold_spec hMK hK0 hK hd he huv
  have hB : (0 : Int) < 2 ^ 256 := by omega
  have hl0Eq := int_ediv_emod_unique hB ⟨Int.natCast_nonneg l0, Int.ofNat_lt.mpr hl0⟩ hm
  rw [hl0Eq.1, hl0Eq.2] at hf1
  have hl1Eq := int_ediv_emod_unique hB ⟨Int.natCast_nonneg l1, Int.ofNat_lt.mpr hl1⟩ hf1
  rw [hl1Eq.1, hl1Eq.2] at hf2
  have hl2Eq := int_ediv_emod_unique hB ⟨Int.natCast_nonneg l2, Int.ofNat_lt.mpr hl2⟩ hf2
  have h2eq : (l2 : Int) = sgUpdateDe2Fold K u v d e ∧ q2 = 0 := by
    have hr := hsp.2.2.1
    rw [hl2Eq.1, hl2Eq.2]
    change (sgUpdateDe2Fold K u v d e).emod (2 ^ 256 : Int) = sgUpdateDe2Fold K u v d e ∧
      (sgUpdateDe2Fold K u v d e).ediv (2 ^ 256 : Int) = 0
    exact ⟨Int.emod_eq_of_lt hr.1 hr.2, Int.ediv_eq_zero_of_lt hr.1 hr.2⟩
  exact ⟨h2eq.1, h2eq.2, by rw [h2eq.1]; exact hsp.2.2.2⟩

private theorem sgUpdateDe_common {M K : Nat} (hMK : M + K = 2 ^ 256) (hK0 : 0 < K)
    (hK : K < 2 ^ 224) (foldPass : List (BitVec 32) → BitVec 32 → List (BitVec 32) × BitVec 32)
    (hFold : ∀ {ws : List (BitVec 32)} {q : BitVec 32}, ws.length = 8 →
      (-(2 ^ 30 : Int) ≤ q.toInt ∧ q.toInt ≤ 2 ^ 30) →
      let r := foldPass ws q
      r.1.length = 8 ∧
      (evalWords32 ws : Int) + q.toInt * (K : Int) =
        (evalWords32 r.1 : Int) + r.2.toInt * (2 ^ 256 : Int))
    (u v : BitVec 32) {ds es : List (BitVec 32)} (hd : ds.length = 8) (he : es.length = 8)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    let m := sgMac8 u v ds es
    let f1 := foldPass m.1 m.2
    let out := (foldPass f1.1 f1.2).1
    out.length = 8 ∧
    ((evalWords32 out : Int) =
      sgUpdateDe2Fold K u.toInt v.toInt (evalWords32 ds) (evalWords32 es)) ∧
    (evalWords32 out : Int) % (M : Int) =
      (u.toInt * (evalWords32 ds : Int) + v.toInt * (evalWords32 es : Int)) % (M : Int) := by
  have hm := sgMac8_spec u v hd he huv
  rcases hmEq : sgMac8 u v ds es with ⟨m0, q0⟩
  rw [hmEq] at hm
  dsimp only at hm
  have hf1 := hFold hm.1 hm.2.2
  rcases hf1Eq : foldPass m0 q0 with ⟨m1, q1⟩
  rw [hf1Eq] at hf1
  dsimp only at hf1
  have hB : (0 : Int) < 2 ^ 256 := by omega
  have hq0E := int_ediv_emod_unique hB
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (evalWords32_8_lt hm.1)⟩ hm.2.1
  have hf1e := hf1.2
  rw [hq0E.1, hq0E.2] at hf1e
  have hq1E := int_ediv_emod_unique hB
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (evalWords32_8_lt hf1.1)⟩ hf1e
  have hsp := sgUpdateDe2Fold_spec hMK hK0 hK (evalWords32_8_lt hd) (evalWords32_8_lt he) huv
  have hq1B : -1 ≤ q1.toInt ∧ q1.toInt ≤ 1 := by
    rw [hq1E.2]
    exact hsp.2.1
  have hf2 := hFold hf1.1 (q := q1) (by omega)
  rcases hf2Eq : foldPass m1 q1 with ⟨m2, q2⟩
  rw [hf2Eq] at hf2
  dsimp only at hf2
  have hlink := twoFold_link hMK hK0 hK (evalWords32_8_lt hd) (evalWords32_8_lt he) huv
    (evalWords32_8_lt hm.1) (evalWords32_8_lt hf1.1) (evalWords32_8_lt hf2.1)
    hm.2.1 hf1.2 hf2.2
  dsimp only
  rw [hf1Eq]
  dsimp only
  rw [hf2Eq]
  exact ⟨hf2.1, hlink.1, hlink.2.2⟩

/-- **Exact Word-Level Correctness of Core 0 `sg_update_de_p`**. -/
theorem evalWords32_sgUpdateDePWords (u v : BitVec 32) {ds es : List (BitVec 32)}
    (hd : ds.length = 8) (he : es.length = 8)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    (sgUpdateDePWords u v ds es).length = 8 ∧
    ((evalWords32 (sgUpdateDePWords u v ds es) : Int) =
      sgUpdateDe2Fold p256Delta u.toInt v.toInt (evalWords32 ds) (evalWords32 es)) ∧
    (evalWords32 (sgUpdateDePWords u v ds es) : Int) % (p256 : Int) =
      (u.toInt * (evalWords32 ds : Int) + v.toInt * (evalWords32 es : Int)) % (p256 : Int) :=
  sgUpdateDe_common p256_add_delta (by unfold p256Delta p256; omega) p256Delta_lt_pow224
    sgFoldPPass sgFoldPPass_spec u v hd he huv

/-- **Exact Word-Level Correctness of Core 1 `sg_update_de_n`**. -/
theorem evalWords32_sgUpdateDeNWords (u v : BitVec 32) {ds es : List (BitVec 32)}
    (hd : ds.length = 8) (he : es.length = 8)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    (sgUpdateDeNWords u v ds es).length = 8 ∧
    ((evalWords32 (sgUpdateDeNWords u v ds es) : Int) =
      sgUpdateDe2Fold kN u.toInt v.toInt (evalWords32 ds) (evalWords32 es)) ∧
    (evalWords32 (sgUpdateDeNWords u v ds es) : Int) % (n256 : Int) =
      (u.toInt * (evalWords32 ds : Int) + v.toInt * (evalWords32 es : Int)) % (n256 : Int) :=
  sgUpdateDe_common n256_add_kN kN_pos kN_lt_pow224 sgFoldNPass sgFoldNPass_spec u v hd he huv

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
