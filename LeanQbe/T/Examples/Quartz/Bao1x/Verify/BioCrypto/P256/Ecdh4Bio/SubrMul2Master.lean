/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrMul2Helper
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrField
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrFieldExt

/-!
# Certified 2-Core Streaming Montgomery Multiplication Master (`Ecdh4Bio.SubrMul2Master`)

Verifies `fe_mul2` on Core 0 (`0x0b58`, `m2h = 0`, `h2m = 1`, tail-jump to `0x06b8`)
and Core 3 (`0x0b80`, `m2h = 3`, `h2m = 2`, tail-jump to `0x06e0`), reusing `wmacBlock_exec`,
`hStep4`, `mul2HelperWords`, and `montRed8Lazy_c{0,3}_exec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (bv32_even_and_not1)

@[expose] public section

/-! ## 1. Pure 12+12 → 16-Word Combination Arithmetic -/

/-- One 3-way add-with-carry step: `(lo + hi + cin, cout)`. -/
def m2Adc (lo hi cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s1 := lo + hi
  let c1 := if s1.ult lo then 1#32 else 0#32
  let s2 := s1 + cin
  let c2 := if s2.ult cin then 1#32 else 0#32
  (s2, c2 + c1)

/-- One 2-way carry propagation step: `(cin + hi, cout)`. -/
def m2AddC (hi cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s := cin + hi
  (s, if s.ult cin then 1#32 else 0#32)

private theorem bv32_add_carry_nat (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult b then 1#32 else 0#32).toNat =
      a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.ult, BitVec.toNat_add]
  by_cases h : (a.toNat + b.toNat) % 2 ^ 32 < b.toNat <;>
    simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
      show (1#32 : BitVec 32).toNat = 1 from rfl, show (0#32 : BitVec 32).toNat = 0 from rfl] <;>
    omega

private theorem m2Adc_arith (lo hi cin : BitVec 32) (hcin : cin.toNat ≤ 1) :
    (m2Adc lo hi cin).1.toNat + 2 ^ 32 * (m2Adc lo hi cin).2.toNat =
      lo.toNat + hi.toNat + cin.toNat ∧ (m2Adc lo hi cin).2.toNat ≤ 1 := by
  unfold m2Adc; dsimp only
  have ha1 : (lo + hi).toNat + 2 ^ 32 * (if (lo + hi).ult lo then 1#32 else 0#32).toNat =
      lo.toNat + hi.toNat := by
    have := bv32_add_carry_nat hi lo; rw [BitVec.add_comm] at this; omega
  have ha2 := bv32_add_carry_nat (lo + hi) cin
  have hc1 : (if (lo + hi).ult lo then 1#32 else 0#32).toNat ≤ 1 := by
    unfold BitVec.ult; split <;> decide
  have hc2 : (if ((lo + hi) + cin).ult cin then 1#32 else 0#32).toNat ≤ 1 := by
    unfold BitVec.ult; split <;> decide
  have hle1 : (if ((lo + hi) + cin).ult cin then 1#32 else 0#32).toNat +
      (if (lo + hi).ult lo then 1#32 else 0#32).toNat ≤ 1 := by
    have hlo := lo.isLt; have hhi := hi.isLt; have hs2 := ((lo + hi) + cin).isLt
    omega
  have hcSum : ((if ((lo + hi) + cin).ult cin then 1#32 else 0#32) +
      (if (lo + hi).ult lo then 1#32 else 0#32)).toNat =
      (if ((lo + hi) + cin).ult cin then 1#32 else 0#32).toNat +
      (if (lo + hi).ult lo then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [hcSum]; exact ⟨by omega, hle1⟩

private theorem m2AddC_arith (hi cin : BitVec 32) (_hcin : cin.toNat ≤ 1) :
    (m2AddC hi cin).1.toNat + 2 ^ 32 * (m2AddC hi cin).2.toNat =
      hi.toNat + cin.toNat ∧ (m2AddC hi cin).2.toNat ≤ 1 := by
  unfold m2AddC; dsimp only
  have hc : (if (cin + hi).ult cin then 1#32 else 0#32).toNat ≤ 1 := by
    unfold BitVec.ult; split <;> decide
  have h1 := bv32_add_carry_nat hi cin
  rw [BitVec.add_comm] at h1
  exact ⟨by omega, hc⟩

/-- Ripple-add two equal-length word lists starting with carry `cin`. -/
def m2AdcList : List (BitVec 32) → List (BitVec 32) → BitVec 32 → List (BitVec 32) × BitVec 32
  | l :: ls, h :: hs, cin =>
    let (w, c') := m2Adc l h cin
    let (ws, cf) := m2AdcList ls hs c'
    (w :: ws, cf)
  | _, _, cin => ([], cin)

/-- Propagate carry `cin` across a list of words. -/
def m2AddCList : List (BitVec 32) → BitVec 32 → List (BitVec 32) × BitVec 32
  | h :: hs, cin =>
    let (w, c') := m2AddC h cin
    let (ws, cf) := m2AddCList hs c'
    (w :: ws, cf)
  | [], cin => ([], cin)

private theorem m2AdcList_arith (ls hs : List (BitVec 32)) (cin : BitVec 32)
    (hlen : ls.length = hs.length) (hcin : cin.toNat ≤ 1) :
    evalWords32 (m2AdcList ls hs cin).1 + 2 ^ (32 * ls.length) * (m2AdcList ls hs cin).2.toNat =
      evalWords32 ls + evalWords32 hs + cin.toNat ∧ (m2AdcList ls hs cin).2.toNat ≤ 1 := by
  induction ls generalizing hs cin with
  | nil =>
    cases hs with
    | nil =>
      simp only [m2AdcList, evalWords32, List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
      exact ⟨by show 0 + cin.toNat = 0 + 0 + cin.toNat; omega, hcin⟩
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons l ls ih =>
    cases hs with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons h hs =>
      simp only [List.length_cons] at hlen ⊢
      unfold m2AdcList; dsimp only
      have ⟨h1, hc1⟩ := m2Adc_arith l h cin hcin
      have ⟨h2, hc2⟩ := ih hs (m2Adc l h cin).2 (by omega) hc1
      rw [evalWords32_cons, evalWords32_cons, evalWords32_cons]
      have hpow : 2 ^ (32 * (ls.length + 1)) = 2 ^ 32 * 2 ^ (32 * ls.length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hpow]; lia

private theorem m2AddCList_arith (hs : List (BitVec 32)) (cin : BitVec 32)
    (hcin : cin.toNat ≤ 1) :
    evalWords32 (m2AddCList hs cin).1 + 2 ^ (32 * hs.length) * (m2AddCList hs cin).2.toNat =
      evalWords32 hs + cin.toNat ∧ (m2AddCList hs cin).2.toNat ≤ 1 := by
  induction hs generalizing cin with
  | nil =>
    simp only [m2AddCList, evalWords32, List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
    exact ⟨by dsimp only [LimbGrind.evalRadix], hcin⟩
  | cons h hs ih =>
    simp only [List.length_cons]
    unfold m2AddCList; dsimp only
    have ⟨h1, hc1⟩ := m2AddC_arith h cin hcin
    have ⟨h2, hc2⟩ := ih (m2AddC h cin).2 hc1
    rw [evalWords32_cons, evalWords32_cons]
    have hpow : 2 ^ (32 * (hs.length + 1)) = 2 ^ 32 * 2 ^ (32 * hs.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow]; lia

/-- Assemble the 16-word product `T` from 12-word `L` and 12-word `H`. -/
def m2Combine16 (L H : List (BitVec 32)) : Fe16 :=
  let (m8, c12) := m2AdcList (L.drop 4) (H.take 8) 0#32
  let (t3, c15) := m2AddCList ((H.drop 8).take 3) c12
  let w15 := c15 + H.getD 11 0#32
  { lo := { l0 := L.getD 0 0#32, l1 := L.getD 1 0#32, l2 := L.getD 2 0#32, l3 := L.getD 3 0#32,
            l4 := m8.getD 0 0#32, l5 := m8.getD 1 0#32, l6 := m8.getD 2 0#32,
              l7 := m8.getD 3 0#32 },
    hi := { l0 := m8.getD 4 0#32, l1 := m8.getD 5 0#32, l2 := m8.getD 6 0#32, l3 := m8.getD 7 0#32,
            l4 := t3.getD 0 0#32, l5 := t3.getD 1 0#32, l6 := t3.getD 2 0#32, l7 := w15 } }

private theorem evalWords32_fe8_eq (x : Fe8) :
    evalWords32 [x.l0, x.l1, x.l2, x.l3, x.l4, x.l5, x.l6, x.l7] = x.val := by
  simp only [evalWords32_cons, show evalWords32 [] = 0 from rfl, Fe8.val,
    Nat.mul_zero, Nat.add_zero, Nat.mul_add]
  have h1 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  have h2 : 2 ^ 32 * 2 ^ 64 = 2 ^ 96 := by decide
  have h3 : 2 ^ 32 * 2 ^ 96 = 2 ^ 128 := by decide
  have h4 : 2 ^ 32 * 2 ^ 128 = 2 ^ 160 := by decide
  have h5 : 2 ^ 32 * 2 ^ 160 = 2 ^ 192 := by decide
  have h6 : 2 ^ 32 * 2 ^ 192 = 2 ^ 224 := by decide
  simp only [← Nat.mul_assoc, h1, h2, h3, h4, h5, h6, Nat.add_assoc]

private theorem evalWords32_append (xs ys : List (BitVec 32)) :
    evalWords32 (xs ++ ys) = evalWords32 xs + 2 ^ (32 * xs.length) * evalWords32 ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
    show evalWords32 ys = 0 + evalWords32 ys
    omega
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, evalWords32_cons, ih]
    have hpow : 2 ^ (32 * (xs.length + 1)) = 2 ^ 32 * 2 ^ (32 * xs.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow]; lia

private theorem m2_tot_sym (L0 M T0 H11 L_all H07 H810 c12 c15 prod : Nat)
    (b1 b3 b4 : Nat)
    (hstep1 : L0 + b1 * M + b3 * c12 = L_all + b1 * H07)
    (hstep2 : b3 * T0 + b4 * c15 = b3 * H810 + b3 * c12)
    (hprod : L_all + (b1 * H07 + b3 * H810 + b4 * H11) = prod) :
    (L0 + b1 * M + b3 * T0) + b4 * (c15 + H11) = prod := by
  rw [Nat.mul_add]
  have h : (L0 + b1 * M + b3 * T0) + (b4 * c15 + b4 * H11) + b3 * c12 =
      prod + b3 * c12 := by
    omega
  exact Nat.add_right_cancel h

private theorem m2_comb_sym (L0 M0 M1 T0 W15 b1 b2 b3 b4 : Nat)
    (h1 : b1 * b1 = b2) (h2 : b2 * b1 = b3) :
    (L0 + b1 * M0) + b2 * (M1 + b1 * (T0 + b4 * W15)) =
    (L0 + b1 * (M0 + b1 * M1) + b3 * T0) + (b3 * b4) * W15 := by
  simp only [Nat.mul_add, ← Nat.mul_assoc, h1, h2]
  omega

theorem m2Combine16_val (a b : Fe8) :
    let L := mul2HelperWords a.l0 a.l1 a.l2 a.l3 [b.l0, b.l1, b.l2, b.l3, b.l4, b.l5, b.l6, b.l7]
    let H := mul2HelperWords a.l4 a.l5 a.l6 a.l7 [b.l0, b.l1, b.l2, b.l3, b.l4, b.l5, b.l6, b.l7]
    (m2Combine16 L H).val = a.val * b.val ∧
      (m2Combine16 L H).val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) := by
  dsimp only
  let bs := [b.l0, b.l1, b.l2, b.l3, b.l4, b.l5, b.l6, b.l7]
  let L := mul2HelperWords a.l0 a.l1 a.l2 a.l3 bs
  let H := mul2HelperWords a.l4 a.l5 a.l6 a.l7 bs
  have hLlen : L.length = 12 := mul2HelperLoop_length _ _ _ _ _ _ _ _ bs
  have hHlen : H.length = 12 := mul2HelperLoop_length _ _ _ _ _ _ _ _ bs
  have hLval : evalWords32 L =
      (a.l0.toNat + 2 ^ 32 * (a.l1.toNat + 2 ^ 32 * (a.l2.toNat + 2 ^ 32 * a.l3.toNat))) *
        b.val := by
    rw [evalWords32_mul2HelperWords, evalWords32_fe8_eq]
  have hHval : evalWords32 H =
      (a.l4.toNat + 2 ^ 32 * (a.l5.toNat + 2 ^ 32 * (a.l6.toNat + 2 ^ 32 * a.l7.toNat))) *
        b.val := by
    rw [evalWords32_mul2HelperWords, evalWords32_fe8_eq]
  have hLH : evalWords32 L + 2 ^ 128 * evalWords32 H = a.val * b.val := by
    have ha : a.val =
        (a.l0.toNat + 2 ^ 32 * (a.l1.toNat + 2 ^ 32 * (a.l2.toNat + 2 ^ 32 * a.l3.toNat))) +
        2 ^ 128 * (a.l4.toNat + 2 ^ 32 *
          (a.l5.toNat + 2 ^ 32 * (a.l6.toNat + 2 ^ 32 * a.l7.toNat))) := by
      have h := evalWords32_fe8_eq a
      rw [← h]
      have hsp := evalWords32_append [a.l0, a.l1, a.l2, a.l3] [a.l4, a.l5, a.l6, a.l7]
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hsp
      rw [hsp]
      simp only [evalWords32_cons, show evalWords32 [] = 0 from rfl, Nat.mul_zero, Nat.add_zero]
    rw [hLval, hHval, ha, ← Nat.mul_assoc, ← Nat.add_mul]
  have habLe : a.val * b.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt a.val_lt) (Nat.le_sub_one_of_lt b.val_lt)
  have h12 : ∀ (xs : List (BitVec 32)), xs.length = 12 →
      ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11,
        xs = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] := by
    intro xs hlen
    rcases xs with _ | ⟨x0,
      _ | ⟨x1, _ | ⟨x2, _ | ⟨x3,
        _ | ⟨x4, _ | ⟨x5, _ | ⟨x6,
          _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      first | exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
        rfl⟩ | (simp only [List.length_nil, List.length_cons] at hlen; omega)
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hLlist⟩ := h12 L hLlen
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hHlist⟩ := h12 H hHlen
  have ⟨hm8, hc12⟩ := m2AdcList_arith [l4, l5, l6, l7, l8, l9, l10, l11]
    [h0, h1, h2, h3, h4, h5, h6, h7] 0#32 rfl (by decide)
  have ⟨ht3, _⟩ := m2AddCList_arith [h8, h9, h10]
    (m2AdcList [l4, l5, l6, l7, l8, l9, l10, l11] [h0, h1, h2, h3, h4, h5, h6, h7] 0#32).2 hc12
  let pM := m2AdcList [l4, l5, l6, l7, l8, l9, l10, l11] [h0, h1, h2, h3, h4, h5, h6, h7] 0#32
  let pT := m2AddCList [h8, h9, h10] pM.2
  have hm8Len : pM.1.length = 8 := by simp only [pM, m2AdcList, List.length_cons, List.length_nil]
  have ht3Len : pT.1.length = 3 := by simp only [pT, m2AddCList, List.length_cons, List.length_nil]
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, hm8Eq⟩ :
      ∃ m0 m1 m2 m3 m4 m5 m6 m7, pM.1 = [m0, m1, m2, m3, m4, m5, m6, m7] := by
    generalize pM.1 = xs at hm8Len
    rcases xs with _ | ⟨m0,
      _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | ⟨m7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      first | exact ⟨_, _, _, _, _, _, _, _,
        rfl⟩ | (simp only [List.length_nil, List.length_cons] at hm8Len; omega)
  obtain ⟨t0, t1, t2, ht3Eq⟩ : ∃ t0 t1 t2, pT.1 = [t0, t1, t2] := by
    generalize pT.1 = xs at ht3Len
    rcases xs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩⟩ <;>
      first | exact ⟨_, _, _,
        rfl⟩ | (simp only [List.length_nil, List.length_cons] at ht3Len; omega)
  have hLsplit : evalWords32 L = evalWords32 [l0, l1, l2, l3] + 2 ^ 128 * evalWords32 [l4, l5, l6,
    l7, l8, l9, l10, l11] := by
    rw [hLlist]
    exact evalWords32_append [l0, l1, l2, l3] [l4, l5, l6, l7, l8, l9, l10, l11]
  have hHsplit : evalWords32 H = evalWords32 [h0, h1, h2, h3, h4, h5, h6, h7] +
      2 ^ 256 * (evalWords32 [h8, h9, h10] + 2 ^ 96 * h11.toNat) := by
    rw [hHlist]
    have hA : evalWords32 ([h0, h1, h2, h3, h4, h5, h6, h7] ++ [h8, h9, h10, h11]) =
        evalWords32 [h0, h1, h2, h3, h4, h5, h6, h7] + 2 ^ 256 * evalWords32 [h8, h9, h10, h11] :=
      evalWords32_append [h0, h1, h2, h3, h4, h5, h6, h7] [h8, h9, h10, h11]
    have hB : evalWords32 ([h8, h9, h10] ++ [h11]) = evalWords32 [h8, h9,
      h10] + 2 ^ 96 * evalWords32 [h11] :=
      evalWords32_append [h8, h9, h10] [h11]
    simp only [List.cons_append, List.nil_append] at hA hB
    rw [hA, hB]
    simp only [evalWords32_cons, show evalWords32 [] = 0 from rfl, Nat.mul_zero, Nat.add_zero]
  have hm8' : evalWords32 pM.1 + 2 ^ 256 * pM.2.toNat =
      evalWords32 [l4, l5, l6, l7, l8, l9, l10, l11] + evalWords32 [h0, h1, h2, h3, h4, h5, h6,
        h7] := by
    simpa only [List.length_cons, List.length_nil, show (0#32 : BitVec 32).toNat = 0 from rfl,
      Nat.add_zero] using hm8
  have ht3' : evalWords32 pT.1 + 2 ^ 96 * pT.2.toNat = evalWords32 [h8, h9, h10] + pM.2.toNat := by
    simpa only [List.length_cons, List.length_nil] using ht3
  let b1 : Nat := 2 ^ 128
  let b2 : Nat := 2 ^ 256
  let b3 : Nat := b1 * b2
  let b4 : Nat := b3 * 2 ^ 96
  have htot : (evalWords32 [l0, l1, l2, l3] + b1 * evalWords32 pM.1 +
      b3 * evalWords32 pT.1) + b4 * (pT.2.toNat + h11.toNat) = a.val * b.val := by
    have step1 : evalWords32 [l0, l1, l2, l3] + b1 * evalWords32 pM.1 + b3 * pM.2.toNat =
        evalWords32 L + b1 * evalWords32 [h0, h1, h2, h3, h4, h5, h6, h7] := by
      rw [hLsplit, Nat.add_assoc, show b3 = b1 * b2 from rfl, Nat.mul_assoc, ← Nat.mul_add, hm8',
        Nat.mul_add, ← Nat.add_assoc]
    have step2 : b3 * evalWords32 pT.1 + b4 * pT.2.toNat =
        b3 * evalWords32 [h8, h9, h10] + b3 * pM.2.toNat := by
      rw [show b4 = b3 * 2 ^ 96 from rfl, Nat.mul_assoc b3 (2 ^ 96), ← Nat.mul_add, ht3',
        Nat.mul_add]
    have step3 : b1 * evalWords32 H =
        b1 * evalWords32 [h0, h1, h2, h3, h4, h5, h6, h7] +
        b3 * evalWords32 [h8, h9, h10] + b4 * h11.toNat := by
      simp only [hHsplit, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]; rfl
    have hprod : evalWords32 L + (b1 * evalWords32 [h0, h1, h2, h3, h4, h5, h6, h7] +
        b3 * evalWords32 [h8, h9, h10] + b4 * h11.toNat) = a.val * b.val := by
      rw [← step3, hLH]
    exact m2_tot_sym (evalWords32 [l0, l1, l2, l3]) (evalWords32 pM.1) (evalWords32 pT.1)
      h11.toNat (evalWords32 L) (evalWords32 [h0, h1, h2, h3, h4, h5, h6, h7])
      (evalWords32 [h8, h9, h10]) pM.2.toNat pT.2.toNat (a.val * b.val)
      b1 b3 b4 step1 step2 hprod
  have hw15NoOv : pT.2.toNat + h11.toNat < 2 ^ 32 := by
    have h512 : a.val * b.val < b4 * 2 ^ 32 := by
      have h512eq : b2 * b2 = b4 * 2 ^ 32 := by
        have h96_32 : 2 ^ 96 * 2 ^ 32 = b1 := (Nat.pow_add 2 96 32).symm
        have h11 : b1 * b1 = b2 := (Nat.pow_add 2 128 128).symm
        show b2 * b2 = (b1 * b2 * 2 ^ 96) * 2 ^ 32
        rw [Nat.mul_assoc (b1 * b2), h96_32, Nat.mul_comm (b1 * b2), ← Nat.mul_assoc, h11,
          Nat.mul_comm]
      rw [← h512eq]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b.val (Nat.le_of_lt a.val_lt))
        (Nat.mul_lt_mul_of_pos_left b.val_lt (Nat.pow_pos (by decide)))
    have hleProd : b4 * (pT.2.toNat + h11.toNat) ≤ a.val * b.val :=
      htot ▸ Nat.le_add_left _ _
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hleProd h512)
  have hw15T : (pT.2 + h11).toNat = pT.2.toNat + h11.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hw15NoOv
  have hCombVal : (m2Combine16 L H).val = a.val * b.val := by
    unfold m2Combine16
    rw [hLlist, hHlist]; dsimp only [List.drop, List.take, List.getD]
    change (Fe16.mk
      (Fe8.mk l0 l1 l2 l3 (pM.1.getD 0 0#32) (pM.1.getD 1 0#32) (pM.1.getD 2 0#32)
        (pM.1.getD 3 0#32))
      (Fe8.mk (pM.1.getD 4 0#32) (pM.1.getD 5 0#32) (pM.1.getD 6 0#32) (pM.1.getD 7 0#32)
        (pT.1.getD 0 0#32) (pT.1.getD 1 0#32) (pT.1.getD 2 0#32) (pT.2 + h11))).val = a.val * b.val
    rw [hm8Eq, ht3Eq]; simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [Fe16.val, ← evalWords32_fe8_eq, ← evalWords32_fe8_eq]
    have hLo : evalWords32 [l0, l1, l2, l3, m0, m1, m2, m3] =
        evalWords32 [l0, l1, l2, l3] + b1 * evalWords32 [m0, m1, m2, m3] :=
      evalWords32_append [l0, l1, l2, l3] [m0, m1, m2, m3]
    have hHi : evalWords32 [m4, m5, m6, m7, t0, t1, t2, pT.2 + h11] =
        evalWords32 [m4, m5, m6,
          m7] + b1 * (evalWords32 [t0, t1, t2] + 2 ^ 96 * (pT.2 + h11).toNat) := by
      have hA : evalWords32 ([m4, m5, m6, m7] ++ [t0, t1, t2, pT.2 + h11]) =
          evalWords32 [m4, m5, m6, m7] + b1 * evalWords32 [t0, t1, t2, pT.2 + h11] :=
        evalWords32_append [m4, m5, m6, m7] [t0, t1, t2, pT.2 + h11]
      have hB : evalWords32 ([t0, t1, t2] ++ [pT.2 + h11]) =
          evalWords32 [t0, t1, t2] + 2 ^ 96 * evalWords32 [pT.2 + h11] :=
        evalWords32_append [t0, t1, t2] [pT.2 + h11]
      simp only [List.cons_append, List.nil_append] at hA hB
      rw [hA, hB]
      simp only [evalWords32_cons, show evalWords32 [] = 0 from rfl, Nat.mul_zero, Nat.add_zero]
    have hMsp : evalWords32 pM.1 = evalWords32 [m0, m1, m2, m3] + b1 * evalWords32 [m4, m5, m6,
      m7] := by
      rw [hm8Eq]; exact evalWords32_append [m0, m1, m2, m3] [m4, m5, m6, m7]
    have q1 : b1 * b1 = b2 := (Nat.pow_add 2 128 128).symm
    have q2 : b2 * b1 = b3 := Nat.mul_comm b2 b1
    rw [hLo, hHi, hw15T, ← htot, hMsp, ht3Eq]
    exact m2_comb_sym (evalWords32 [l0, l1, l2, l3]) (evalWords32 [m0, m1, m2, m3])
      (evalWords32 [m4, m5, m6, m7]) (evalWords32 [t0, t1, t2]) (pT.2.toNat + h11.toNat)
      b1 b2 b3 (2 ^ 96) q1 q2
  exact ⟨hCombVal, hCombVal ▸ habLe⟩

/-! ## 2. Machine Blocks & Cert for `fe_mul2` (`c0@0x0b58`, `c3@0x0b80`) -/

def m2ProBlock1a (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc,      .imm .addi .sp .sp (-80), 2),
   (basePc + 2,  .sw .ra .sp 64, 2),
   (basePc + 4,  .sw .a0 .sp 68, 2)]

def m2ProBlock1b (basePc : Nat) (m2h : FifoId) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 6,  .lw .a3 .a1 16, 2),
   (basePc + 8,  .fifoPush m2h .a3, 2),
   (basePc + 10, .lw .a3 .a1 20, 2),
   (basePc + 12, .fifoPush m2h .a3, 2),
   (basePc + 14, .lw .a3 .a1 24, 2),
   (basePc + 16, .fifoPush m2h .a3, 2),
   (basePc + 18, .lw .a3 .a1 28, 2),
   (basePc + 20, .fifoPush m2h .a3, 2)]

def m2ProBlock2 (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 22, .lw .s0 .a1 0, 4),
   (basePc + 26, .lw .s1 .a1 4, 4),
   (basePc + 30, .lw .gp .a1 8, 4),
   (basePc + 34, .lw .tp .a1 12, 4),
   (basePc + 38, .imm .addi .t0 .x0 0, 2),
   (basePc + 40, .imm .addi .t1 .x0 0, 2),
   (basePc + 42, .imm .addi .t2 .x0 0, 2),
   (basePc + 44, .imm .addi .x26 .x0 0, 2),
   (basePc + 46, .imm .addi .x27 .x0 (-1), 2),
   (basePc + 48, .bin .add .a1 .x0 .sp, 2),
   (basePc + 50, .nop, 2)]

def m2StepHeadBlock (pc : Nat) (m2h : FifoId) (bOff : Int64) (w0 : Reg) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc,      .lw .a0 .a2 bOff, 4),
   (pc + 4,  .fifoPush m2h .a0, 4),
   (pc + 8,  .bin .mul .a3 .s0 .a0, 4),
   (pc + 12, .bin .mulhu .ra .s0 .a0, 4),
   (pc + 16, .bin .add .a3 .a3 w0, 4),
   (pc + 20, .bin .sltu .a5 .a3 w0, 4),
   (pc + 24, .bin .add .ra .ra .a5, 4)]

def m2StepHiBlock (pc : Nat) (h2m : FifoId) (tOff : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc,      .addFifoPop .a4 .a3 h2m, 4),
   (pc + 4,  .bin .sltu .a5 .a4 .a3, 4),
   (pc + 8,  .bin .add .a4 .a4 .x27, 2),
   (pc + 10, .sw .a4 .a1 tOff, 2),
   (pc + 12, .bin .sltu .x27 .a4 .x27, 4),
   (pc + 16, .bin .add .x27 .x27 .a5, 4)]

def m2StepLoBlock (pc : Nat) (tOff : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .sw .a3 .a1 tOff, 4)]

noncomputable def m2RotBlock (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 316, .bin .add .a3 .x0 .t0, 2),
   (basePc + 318, .bin .add .t0 .x0 .t2, 2),
   (basePc + 320, .bin .add .t2 .x0 .a3, 2),
   (basePc + 322, .bin .add .a3 .x0 .t1, 2),
   (basePc + 324, .bin .add .t1 .x0 .x26, 2),
   (basePc + 326, .bin .add .x26 .x0 .a3, 2),
   (basePc + 328, .imm .addi .a2 .a2 8, 2),
   (basePc + 330, .imm .addi .a1 .a1 8, 2),
   (basePc + 332, .bin .sub .a3 .a1 .sp, 4),
   (basePc + 336, .imm .addi .a3 .a3 (-16), 4)]

noncomputable def m2MidInitBlock (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 354, .sw .t0 .sp 32, 2),
   (basePc + 356, .sw .t1 .sp 36, 2),
   (basePc + 358, .sw .t2 .sp 40, 2),
   (basePc + 360, .sw .x26 .sp 44, 2),
   (basePc + 362, .imm .addi .a2 .x0 4, 2)]

noncomputable def m2Tail4Block (basePc : Nat) (h2m : FifoId) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 364, .lw .a3 .a1 0, 4),
   (basePc + 368, .addFifoPop .a4 .a3 h2m, 4),
   (basePc + 372, .bin .sltu .a5 .a4 .a3, 4),
   (basePc + 376, .bin .add .a4 .a4 .x27, 2),
   (basePc + 378, .sw .a4 .a1 0, 2),
   (basePc + 380, .bin .sltu .x27 .a4 .x27, 4),
   (basePc + 384, .bin .add .x27 .x27 .a5, 4),
   (basePc + 388, .imm .addi .a1 .a1 4, 2),
   (basePc + 390, .imm .addi .a2 .a2 (-1), 2)]

noncomputable def m2Tail3Block (basePc : Nat) (h2m : FifoId) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 396, .addFifoPop .a3 .x27 h2m, 4),
   (basePc + 400, .bin .sltu .x27 .a3 .x27, 4),
   (basePc + 404, .sw .a3 .a1 0, 2),
   (basePc + 406, .imm .addi .a1 .a1 4, 2),
   (basePc + 408, .imm .addi .a2 .a2 (-1), 2)]

/-- Binary decode cert for `fe_mul2` (split in balanced small tuples for instant `decide +kernel`).
-/
abbrev FeMul2StepCert (cid : CoreId) (pc : Nat) (m2h h2m : FifoId)
    (bOff tOff : Int64) (w0 w1 w2 w3 : Reg) : Prop :=
  (decodeSLBlock4 cid pc 7 = some (m2StepHeadBlock pc m2h bOff w0) ∧
   checkBranchAt cid (pc + 28) 2 .x27 .x0 28 4 = true ∧
   decodeSLBlock4 cid (pc + 32) 6 = some (m2StepHiBlock (pc + 32) h2m tOff) ∧
   checkJalAt cid (pc + 52) .x0 8 4 = true) ∧
  (decodeSLBlock4 cid (pc + 56) 1 = some (m2StepLoBlock (pc + 56) tOff) ∧
   decodeSLBlock4 cid (pc + 60) 8 = some (wmacBlock (pc + 60) .s1 w1 .ra .a4) ∧
   decodeSLBlock4 cid (pc + 84) 8 = some (wmacBlock (pc + 84) .gp w2 .a4 .ra) ∧
   decodeSLBlock4 cid (pc + 108) 8 = some (wmacBlock (pc + 108) .tp w3 .ra w0))

abbrev FeMul2MasterCert (cid : CoreId) (basePc : Nat) (m2h h2m : FifoId) : Prop :=
  (decodeSLBlock4 cid basePc 3 = some (m2ProBlock1a basePc) ∧
   decodeSLBlock4 cid (basePc + 6) 8 = some (m2ProBlock1b basePc m2h) ∧
   decodeSLBlock4 cid (basePc + 22) 11 = some (m2ProBlock2 basePc)) ∧
  FeMul2StepCert cid (basePc + 52) m2h h2m 0 0 .t0 .t1 .t2 .x26 ∧
  FeMul2StepCert cid (basePc + 184) m2h h2m 4 4 .t1 .t2 .x26 .t0 ∧
  (decodeSLBlock4 cid (basePc + 316) 10 = some (m2RotBlock basePc) ∧
   checkBranchAt cid (basePc + 340) 1 .a3 .x0 6 4 = true ∧
   decodeSLBlock4 cid (basePc + 344) 1 = some [(basePc + 344, .imm .addi .x27 .x0 0, 2)] ∧
   decodeSLBlock4 cid (basePc + 346) 1 = some [(basePc + 346, .imm .addi .a3 .a3 (-16), 4)] ∧
   checkBranchAt cid (basePc + 350) 1 .a3 .x0 (-298) 4 = true) ∧
  (decodeSLBlock4 cid (basePc + 354) 5 = some (m2MidInitBlock basePc) ∧
   decodeSLBlock4 cid (basePc + 364) 9 = some (m2Tail4Block basePc h2m) ∧
   checkBranchAt cid (basePc + 392) 1 .a2 .x0 (-28) 2 = true ∧
   decodeSLBlock4 cid (basePc + 394) 1 = some [(basePc + 394, .imm .addi .a2 .x0 3, 2)] ∧
   decodeSLBlock4 cid (basePc + 396) 5 = some (m2Tail3Block basePc h2m) ∧
   checkBranchAt cid (basePc + 410) 1 .a2 .x0 (-14) 2 = true ∧
   decodeSLBlock4 cid (basePc + 412) 1 = some [(basePc + 412, .addFifoPop .t2 .x27 h2m, 4)] ∧
   checkJalAt cid (basePc + 416) .x0 (-1600) 4 = true)

noncomputable def checkFeMul2Step (cid : CoreId) (pc : Nat) (m2h h2m : FifoId)
    (bOff tOff : Int64) (w0 w1 w2 w3 : Reg) : Bool :=
  (decodeSLBlock4 cid pc 7 == some (m2StepHeadBlock pc m2h bOff w0)) &&
  checkBranchAt cid (pc + 28) 2 .x27 .x0 28 4 &&
  (decodeSLBlock4 cid (pc + 32) 6 == some (m2StepHiBlock (pc + 32) h2m tOff)) &&
  checkJalAt cid (pc + 52) .x0 8 4 &&
  (decodeSLBlock4 cid (pc + 56) 1 == some (m2StepLoBlock (pc + 56) tOff)) &&
  (decodeSLBlock4 cid (pc + 60) 8 == some (wmacBlock (pc + 60) .s1 w1 .ra .a4)) &&
  (decodeSLBlock4 cid (pc + 84) 8 == some (wmacBlock (pc + 84) .gp w2 .a4 .ra)) &&
  (decodeSLBlock4 cid (pc + 108) 8 == some (wmacBlock (pc + 108) .tp w3 .ra w0))

noncomputable def checkFeMul2Master (cid : CoreId) (basePc : Nat) (m2h h2m : FifoId) : Bool :=
  (decodeSLBlock4 cid basePc 3 == some (m2ProBlock1a basePc)) &&
  (decodeSLBlock4 cid (basePc + 6) 8 == some (m2ProBlock1b basePc m2h)) &&
  (decodeSLBlock4 cid (basePc + 22) 11 == some (m2ProBlock2 basePc)) &&
  checkFeMul2Step cid (basePc + 52) m2h h2m 0 0 .t0 .t1 .t2 .x26 &&
  checkFeMul2Step cid (basePc + 184) m2h h2m 4 4 .t1 .t2 .x26 .t0 &&
  (decodeSLBlock4 cid (basePc + 316) 10 == some (m2RotBlock basePc)) &&
  checkBranchAt cid (basePc + 340) 1 .a3 .x0 6 4 &&
  (decodeSLBlock4 cid (basePc + 344) 1 == some [(basePc + 344, .imm .addi .x27 .x0 0, 2)]) &&
  (decodeSLBlock4 cid (basePc + 346) 1 == some [(basePc + 346, .imm .addi .a3 .a3 (-16), 4)]) &&
  checkBranchAt cid (basePc + 350) 1 .a3 .x0 (-298) 4 &&
  (decodeSLBlock4 cid (basePc + 354) 5 == some (m2MidInitBlock basePc)) &&
  (decodeSLBlock4 cid (basePc + 364) 9 == some (m2Tail4Block basePc h2m)) &&
  checkBranchAt cid (basePc + 392) 1 .a2 .x0 (-28) 2 &&
  (decodeSLBlock4 cid (basePc + 394) 1 == some [(basePc + 394, .imm .addi .a2 .x0 3, 2)]) &&
  (decodeSLBlock4 cid (basePc + 396) 5 == some (m2Tail3Block basePc h2m)) &&
  checkBranchAt cid (basePc + 410) 1 .a2 .x0 (-14) 2 &&
  (decodeSLBlock4 cid (basePc + 412) 1 == some [(basePc + 412, .addFifoPop .t2 .x27 h2m, 4)]) &&
  checkJalAt cid (basePc + 416) .x0 (-1600) 4

private theorem feMul2StepCert_of_check {cid : CoreId} {pc : Nat} {m2h h2m : FifoId}
    {bOff tOff : Int64} {w0 w1 w2 w3 : Reg}
    (h : checkFeMul2Step cid pc m2h h2m bOff tOff w0 w1 w2 w3 = true) :
    FeMul2StepCert cid pc m2h h2m bOff tOff w0 w1 w2 w3 := by
  unfold checkFeMul2Step at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2⟩,
    ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩

private theorem feMul2MasterCert_of_check {cid : CoreId} {basePc : Nat} {m2h h2m : FifoId}
    (h : checkFeMul2Master cid basePc m2h h2m = true) :
    FeMul2MasterCert cid basePc m2h h2m := by
  unfold checkFeMul2Master at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
          h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    feMul2StepCert_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    feMul2StepCert_of_check h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.2,
     h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2⟩,
    ⟨h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
     h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩

theorem c0_feMul2_cert : FeMul2MasterCert 0 0x0b58 0 1 :=
  feMul2MasterCert_of_check (by decide +kernel)

theorem c3_feMul2_cert : FeMul2MasterCert 3 0x0b80 3 2 :=
  feMul2MasterCert_of_check (by decide +kernel)

/-! ## 3. Exact Traces & Execution Proofs for `fe_mul2` -/

/-- Exact trace of one `M2_STEP_2` in `lo` (`isHi = false`) or `hi` (`isHi = true`) phase. -/
def m2StepTrace (pc : Nat) (m2h h2m : FifoId) (bAddr tAddr : BitVec 32)
    (bVal : BitVec 32) (hOpt : Option (BitVec 32)) : List CoreStepSpec :=
  [(BitVec.ofNat 32 pc, some (false, bAddr, 4), .pure),
   (BitVec.ofNat 32 (pc + 4), none, .fifoPush m2h bVal),
   (BitVec.ofNat 32 (pc + 8), none, .pure),
   (BitVec.ofNat 32 (pc + 12), none, .pure),
   (BitVec.ofNat 32 (pc + 16), none, .pure),
   (BitVec.ofNat 32 (pc + 20), none, .pure),
   (BitVec.ofNat 32 (pc + 24), none, .pure),
   (BitVec.ofNat 32 (pc + 28), none, .pure)] ++
  (match hOpt with
   | none =>
     [(BitVec.ofNat 32 (pc + 56), some (true, tAddr, 4), .pure)]
   | some hVal =>
     [(BitVec.ofNat 32 (pc + 32), none, .fifoPop h2m hVal),
      (BitVec.ofNat 32 (pc + 36), none, .pure),
      (BitVec.ofNat 32 (pc + 40), none, .pure),
      (BitVec.ofNat 32 (pc + 42), some (true, tAddr, 4), .pure),
      (BitVec.ofNat 32 (pc + 44), none, .pure),
      (BitVec.ofNat 32 (pc + 48), none, .pure),
      (BitVec.ofNat 32 (pc + 52), none, .pure)]) ++
  wmacTrace (pc + 60) ++ wmacTrace (pc + 84) ++ wmacTrace (pc + 108)

def m2RotTrace (basePc : Nat) (setZero : Bool) : List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc + 316), none, .pure),
   (BitVec.ofNat 32 (basePc + 318), none, .pure),
   (BitVec.ofNat 32 (basePc + 320), none, .pure),
   (BitVec.ofNat 32 (basePc + 322), none, .pure),
   (BitVec.ofNat 32 (basePc + 324), none, .pure),
   (BitVec.ofNat 32 (basePc + 326), none, .pure),
   (BitVec.ofNat 32 (basePc + 328), none, .pure),
   (BitVec.ofNat 32 (basePc + 330), none, .pure),
   (BitVec.ofNat 32 (basePc + 332), none, .pure),
   (BitVec.ofNat 32 (basePc + 336), none, .pure),
   (BitVec.ofNat 32 (basePc + 340), none, .pure)] ++
  (if setZero then [(BitVec.ofNat 32 (basePc + 344), none, .pure)] else []) ++
  [(BitVec.ofNat 32 (basePc + 346), none, .pure),
   (BitVec.ofNat 32 (basePc + 350), none, .pure)]

def m2Tail4StepTrace (basePc : Nat) (h2m : FifoId) (tAddr hVal : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc + 364), some (false, tAddr, 4), .pure),
   (BitVec.ofNat 32 (basePc + 368), none, .fifoPop h2m hVal),
   (BitVec.ofNat 32 (basePc + 372), none, .pure),
   (BitVec.ofNat 32 (basePc + 376), none, .pure),
   (BitVec.ofNat 32 (basePc + 378), some (true, tAddr, 4), .pure),
   (BitVec.ofNat 32 (basePc + 380), none, .pure),
   (BitVec.ofNat 32 (basePc + 384), none, .pure),
   (BitVec.ofNat 32 (basePc + 388), none, .pure),
   (BitVec.ofNat 32 (basePc + 390), none, .pure),
   (BitVec.ofNat 32 (basePc + 392), none, .pure)]

def m2Tail3StepTrace (basePc : Nat) (h2m : FifoId) (tAddr hVal : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc + 396), none, .fifoPop h2m hVal),
   (BitVec.ofNat 32 (basePc + 400), none, .pure),
   (BitVec.ofNat 32 (basePc + 404), some (true, tAddr, 4), .pure),
   (BitVec.ofNat 32 (basePc + 406), none, .pure),
   (BitVec.ofNat 32 (basePc + 408), none, .pure),
   (BitVec.ofNat 32 (basePc + 410), none, .pure)]

/-- Full pre-reduction trace of `fe_mul2` (from `basePc` through `jal .Lmont_red8_lazy`). -/
def feMul2PreRedTrace (basePc : Nat) (m2h h2m : FifoId)
    (sp0 aPtr bPtr : BitVec 32) (a b : Fe8) (H : List (BitVec 32)) : List CoreStepSpec :=
  let sp1 := sp0 - 80#32
  [(BitVec.ofNat 32 basePc, none, .pure),
   (BitVec.ofNat 32 (basePc + 2), some (true, sp1 + 64#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 4), some (true, sp1 + 68#32, 4), .pure)] ++
  [(BitVec.ofNat 32 (basePc + 6), some (false, aPtr + 16#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 8), none, .fifoPush m2h a.l4),
   (BitVec.ofNat 32 (basePc + 10), some (false, aPtr + 20#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 12), none, .fifoPush m2h a.l5),
   (BitVec.ofNat 32 (basePc + 14), some (false, aPtr + 24#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 16), none, .fifoPush m2h a.l6),
   (BitVec.ofNat 32 (basePc + 18), some (false, aPtr + 28#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 20), none, .fifoPush m2h a.l7)] ++
  [(BitVec.ofNat 32 (basePc + 22), some (false, aPtr, 4), .pure),
   (BitVec.ofNat 32 (basePc + 26), some (false, aPtr + 4#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 30), some (false, aPtr + 8#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 34), some (false, aPtr + 12#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 38), none, .pure),
   (BitVec.ofNat 32 (basePc + 40), none, .pure),
   (BitVec.ofNat 32 (basePc + 42), none, .pure),
   (BitVec.ofNat 32 (basePc + 44), none, .pure),
   (BitVec.ofNat 32 (basePc + 46), none, .pure),
   (BitVec.ofNat 32 (basePc + 48), none, .pure),
   (BitVec.ofNat 32 (basePc + 50), none, .pure)] ++
  -- Iter 0 (lo): b0, b1 -> sp1+0, sp1+4
  m2StepTrace (basePc + 52) m2h h2m bPtr sp1 b.l0 none ++
  m2StepTrace (basePc + 184) m2h h2m (bPtr + 4#32) (sp1 + 4#32) b.l1 none ++
  m2RotTrace basePc false ++
  -- Iter 1 (lo): b2, b3 -> sp1+8, sp1+12, then x27 := 0
  m2StepTrace (basePc + 52) m2h h2m (bPtr + 8#32) (sp1 + 8#32) b.l2 none ++
  m2StepTrace (basePc + 184) m2h h2m (bPtr + 12#32) (sp1 + 12#32) b.l3 none ++
  m2RotTrace basePc true ++
  -- Iter 2 (hi): b4, b5 + H[0], H[1] -> sp1+16, sp1+20
  m2StepTrace (basePc + 52) m2h h2m (bPtr + 16#32) (sp1 + 16#32) b.l4 (some (H.getD 0 0#32)) ++
  m2StepTrace (basePc + 184) m2h h2m (bPtr + 20#32) (sp1 + 20#32) b.l5 (some (H.getD 1 0#32)) ++
  m2RotTrace basePc false ++
  -- Iter 3 (hi): b6, b7 + H[2], H[3] -> sp1+24, sp1+28
  m2StepTrace (basePc + 52) m2h h2m (bPtr + 24#32) (sp1 + 24#32) b.l6 (some (H.getD 2 0#32)) ++
  m2StepTrace (basePc + 184) m2h h2m (bPtr + 28#32) (sp1 + 28#32) b.l7 (some (H.getD 3 0#32)) ++
  m2RotTrace basePc false ++
  -- Mid init: store t0, t1, t2, x26 at sp1+32..44; li a2, 4
  [(BitVec.ofNat 32 (basePc + 354), some (true, sp1 + 32#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 356), some (true, sp1 + 36#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 358), some (true, sp1 + 40#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 360), some (true, sp1 + 44#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 362), none, .pure)] ++
  -- Tail4: 4 iterations at sp1+32, 36, 40, 44 with H[4..7]
  m2Tail4StepTrace basePc h2m (sp1 + 32#32) (H.getD 4 0#32) ++
  m2Tail4StepTrace basePc h2m (sp1 + 36#32) (H.getD 5 0#32) ++
  m2Tail4StepTrace basePc h2m (sp1 + 40#32) (H.getD 6 0#32) ++
  m2Tail4StepTrace basePc h2m (sp1 + 44#32) (H.getD 7 0#32) ++
  [(BitVec.ofNat 32 (basePc + 394), none, .pure)] ++
  -- Tail3: 3 iterations at sp1+48, 52, 56 with H[8..10]
  m2Tail3StepTrace basePc h2m (sp1 + 48#32) (H.getD 8 0#32) ++
  m2Tail3StepTrace basePc h2m (sp1 + 52#32) (H.getD 9 0#32) ++
  m2Tail3StepTrace basePc h2m (sp1 + 56#32) (H.getD 10 0#32) ++
  -- Final pop H[11] into t2 + jal .Lmont_red8_lazy
  [(BitVec.ofNat 32 (basePc + 412), none, .fifoPop h2m (H.getD 11 0#32))] ++
  [(BitVec.ofNat 32 (basePc + 416), none, .pure)]

/-- Full `fe_mul2` trace (pre-reduction + `.Lmont_red8_lazy` + `lazyFoldAdd`). -/
noncomputable def feMul2Trace (basePc : Nat) (redBase foldBase : BitVec 32) (m2h h2m : FifoId)
    (sp0 outPtr aPtr bPtr savedRa : BitVec 32) (a b : Fe8) (H : List (BitVec 32)) :
    List CoreStepSpec :=
  feMul2PreRedTrace basePc m2h h2m sp0 aPtr bPtr a b H ++
  montRed8LazyTrace redBase foldBase (sp0 - 80#32) outPtr savedRa

/-- Helper: `slt` check for `x27 = -1` vs `x27.toNat ≤ 1`. -/
private theorem bv32_neg1_slt_zero : (0xffffffff#32 : BitVec 32).slt 0#32 = true := rfl

private theorem bv32_le1_slt_zero {c : BitVec 32} (hc : c.toNat ≤ 1) : c.slt 0#32 = false := by
  have h : c = 0#32 ∨ c = 1#32 := by
    have h0 : c.toNat = 0 ∨ c.toNat = 1 := by omega
    rcases h0 with h0 | h0
    · left; apply BitVec.eq_of_toNat_eq; exact h0
    · right; apply BitVec.eq_of_toNat_eq; exact h0
  rcases h with rfl | rfl <;> rfl

private theorem bv32_pc_add_pos {pc k : Nat} (hfit : pc + k < 2 ^ 32) (hev : (pc + k) % 2 = 0) :
    (BitVec.ofNat 32 pc + BitVec.ofNat 32 k) &&& ~~~1#32 = BitVec.ofNat 32 (pc + k) := by
  rw [bv32_ofNat_add hfit]; exact bv32_even_and_not1 hev hfit

private theorem bv32_pc_add_neg {pc k n : Nat} {ofs : Int64} (hle : k ≤ pc) (hfit : pc < 2 ^ 32)
    (hev : (pc - k) % 2 = 0) (hn : n + k = 2 ^ 32)
    (hofs : ofs.toBitVec.setWidth 32 = BitVec.ofNat 32 n) :
    (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc - k) := by
  rw [hofs]
  have h1 : BitVec.ofNat 32 pc + BitVec.ofNat 32 n = BitVec.ofNat 32 (pc - k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [h1]; exact bv32_even_and_not1 hev (by omega)

/-- Non-dependent phase predicate for `M2_STEP_2`: `none` requires `x27 = -1`, `some _` requires
`x27 ≤ 1`. -/
private def m2PhaseOk (hOpt : Option (BitVec 32)) (x27 : BitVec 32) : Prop :=
  match hOpt with
  | none => x27 = 0xffffffff#32
  | some _ => x27.toNat ≤ 1

private def m2StepWord (out x27 : BitVec 32) : Option (BitVec 32) → BitVec 32
  | none => out
  | some h => (m2Adc out h x27).1

private def m2StepCarry (out x27 : BitVec 32) : Option (BitVec 32) → BitVec 32
  | none => x27
  | some h => (m2Adc out h x27).2

/-- Execute `M2_STEP_2` #1 (`bOff = 0, tOff = 0, w0..w3 = t0, t1, t2, x26`) in lo or hi phase. -/
private theorem m2Step1_exec {cid : CoreId} {pc : Nat} {m2h h2m : FifoId}
    (hc : FeMul2StepCert cid pc m2h h2m 0 0 .t0 .t1 .t2 .x26)
    (hfit : pc + 132 < 2 ^ 32) (hev : pc % 2 = 0)
    (r : SRegs) (im : Imem) (bVal out u1 u2 u3 u4 : BitVec 32)
    (hOpt : Option (BitVec 32)) (hload : coreImemLoaded cid im)
    (hbAddr : isLocalWordAddr r.a2) (htAddr : isCoreStackAddr cid r.a1)
    (hbRead : im.readWord (r.a2.extractLsb' 2 10) = bVal)
    (hstep : hStep4 r.s0 r.s1 r.gp r.tp bVal r.t0 r.t1 r.t2 r.x26 = (out, u1, u2, u3, u4))
    (hphase : m2PhaseOk hOpt r.x27) :
    let wStore := m2StepWord out r.x27 hOpt
    let x27' := m2StepCarry out r.x27 hOpt
    let im' := im.writeWord (r.a1.extractLsb' 2 10) wStore
    (∃ ra' a3' a4' a5',
      CoreObsIoExec cid (m2StepTrace pc m2h h2m r.a2 r.a1 bVal hOpt)
        (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
        (fun c0 im0 =>
          c0 = { r with ra := ra', a0 := bVal, a3 := a3', a4 := a4', a5 := a5',
                        t0 := u4, t1 := u1, t2 := u2, x26 := u3, x27 := x27' }.toCore
            (BitVec.ofNat 32 (pc + 132)) ∧ im0 = im')) ∧
    coreImemLoaded cid im' := by
  dsimp only
  let lo0 := r.s0 * bVal
  let out0 := lo0 + r.t0
  let c0 := rvMulhu r.s0 bVal + if out0.ult r.t0 then 1#32 else 0#32
  let r1 := { r with a0 := bVal, a3 := out0, a5 := if out0.ult r.t0 then 1#32 else 0#32, ra := c0 }
  have hz0 : ∀ p : BitVec 32, p + (0 : Int64).toBitVec.setWidth 32 = p := fun p => by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have hhd := slBlock4S_exec hc.1.1 (r := r) (r' := r1) (im := im) (im' := im)
    (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 pc, some (false, r.a2, 4), .pure),
            (BitVec.ofNat 32 (pc + 4), none, .fifoPush m2h bVal),
            (BitVec.ofNat 32 (pc + 8), none, .pure),
            (BitVec.ofNat 32 (pc + 12), none, .pure),
            (BitVec.ofNat 32 (pc + 16), none, .pure),
            (BitVec.ofNat 32 (pc + 20), none, .pure),
            (BitVec.ofNat 32 (pc + 24), none, .pure)]) hload
    (by
      simp only [m2StepHeadBlock, SLBlock4PreS, Mini4PreS, SRegs.get, hz0]; exact ⟨hbAddr,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    (by
      dsimp only [m2StepHeadBlock, evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set, r1,
        c0, out0, lo0]
      simp only [hz0, hbRead])
  have heh : slBlockEndPc pc (m2StepHeadBlock pc m2h 0 .t0) = pc + 28 := by
    simp only [m2StepHeadBlock, slBlockEndPc]
  rw [heh] at hhd
  have hEq : (out0, (wmac1 r.s1 bVal r.t1 c0).1,
      (wmac1 r.gp bVal r.t2 (wmac1 r.s1 bVal r.t1 c0).2).1,
      (wmac1 r.tp bVal r.x26 (wmac1 r.gp bVal r.t2 (wmac1 r.s1 bVal r.t1 c0).2).2).1,
      (wmac1 r.tp bVal r.x26 (wmac1 r.gp bVal r.t2 (wmac1 r.s1 bVal r.t1 c0).2).2).2) =
      (out, u1, u2, u3, u4) := hstep
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :
      out0 = out ∧
      (wmac1 r.s1 bVal r.t1 c0).1 = u1 ∧
      (wmac1 r.gp bVal r.t2 (wmac1 r.s1 bVal r.t1 c0).2).1 = u2 ∧
      (wmac1 r.tp bVal r.x26 (wmac1 r.gp bVal r.t2 (wmac1 r.s1 bVal r.t1 c0).2).2).1 = u3 ∧
      (wmac1 r.tp bVal r.x26 (wmac1 r.gp bVal r.t2 (wmac1 r.s1 bVal r.t1 c0).2).2).2 = u4 := by
    simpa only [Prod.mk.injEq] using hEq
  -- Execute lo or hi store branch to reach pc + 60
  have hmid :
      let wStore := match hOpt with | none => out0 | some h => (m2Adc out0 h r.x27).1
      let x27' := match hOpt with | none => r.x27 | some h => (m2Adc out0 h r.x27).2
      let im' := im.writeWord (r.a1.extractLsb' 2 10) wStore
      (∃ a4m a5m,
        CoreObsIoExec cid
          ((BitVec.ofNat 32 (pc + 28), none, .pure) ::
            match hOpt with
            | none => [(BitVec.ofNat 32 (pc + 56), some (true, r.a1, 4), .pure)]
            | some hVal =>
              [(BitVec.ofNat 32 (pc + 32), none, .fifoPop h2m hVal),
               (BitVec.ofNat 32 (pc + 36), none, .pure),
               (BitVec.ofNat 32 (pc + 40), none, .pure),
               (BitVec.ofNat 32 (pc + 42), some (true, r.a1, 4), .pure),
               (BitVec.ofNat 32 (pc + 44), none, .pure),
               (BitVec.ofNat 32 (pc + 48), none, .pure),
               (BitVec.ofNat 32 (pc + 52), none, .pure)])
          (fun c0 im0 => c0 = r1.toCore (BitVec.ofNat 32 (pc + 28)) ∧ im0 = im)
          (fun c0 im0 =>
            c0 = { r1 with a4 := a4m, a5 := a5m, x27 := x27' }.toCore
              (BitVec.ofNat 32 (pc + 60)) ∧ im0 = im')) ∧
      coreImemLoaded cid im' := by
    cases hOpt with
    | none =>
      dsimp only [m2PhaseOk] at hphase ⊢
      have hbr := branchS_exec hc.1.2.1 r1 im hload (taken := true) (nextPc := pc + 56)
        (by simp only [r1, SRegs.get, evalBrCond, hphase]; exact bv32_neg1_slt_zero)
        (by
          simp only [↓reduceIte,
            show (28 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 28 from rfl]
          simpa only [Nat.add_assoc] using bv32_pc_add_pos (pc := pc + 28) (k :=
            28) (by omega) (by omega))
      have hsw := slBlock4S_exec hc.2.1 (r := r1) (r' := r1) (im := im)
        (im' := im.writeWord (r.a1.extractLsb' 2 10) out0) (pops := []) (pops' := [])
        (tr := [(BitVec.ofNat 32 (pc + 56), some (true, r.a1, 4), .pure)]) hload
        (by
          simp only [m2StepLoBlock, SLBlock4PreS, Mini4PreS, r1, SRegs.get, hz0]; exact ⟨htAddr,
            trivial⟩)
        (by
          dsimp only [m2StepLoBlock, evalSLBlock4S, execMini4S, r1, SRegs.get,
            SRegs.set]; simp only [hz0])
      have hesw : slBlockEndPc (pc + 56) (m2StepLoBlock (pc + 56) 0) = pc + 60 := by
        simp only [m2StepLoBlock, slBlockEndPc]
      rw [hesw] at hsw
      exact ⟨⟨r1.a4, r1.a5, hbr.trans hsw.1⟩, hsw.2⟩
    | some hVal =>
      dsimp only
      have hbr := branchS_exec hc.1.2.1 r1 im hload (taken := false) (nextPc := pc + 32)
        (by simp only [r1, SRegs.get, evalBrCond]; exact bv32_le1_slt_zero hphase)
        (by
          simp only [Bool.false_eq_true, ↓reduceIte]
          simpa only [Nat.add_assoc] using bv32_pc_add_pos (pc := pc + 28) (k :=
            4) (by omega) (by omega))
      let s1 := out0 + hVal
      let c1 := if s1.ult out0 then 1#32 else 0#32
      let s2 := s1 + r.x27
      let c2 := if s2.ult r.x27 then 1#32 else 0#32
      let rHi := { r1 with a4 := s2, a5 := c1, x27 := c2 + c1 }
      have hhi := slBlock4S_exec hc.1.2.2.1 (r := r1) (r' := rHi) (im := im)
        (im' := im.writeWord (r.a1.extractLsb' 2 10) s2) (pops := [hVal]) (pops' := [])
        (tr := [(BitVec.ofNat 32 (pc + 32), none, .fifoPop h2m hVal),
                (BitVec.ofNat 32 (pc + 36), none, .pure),
                (BitVec.ofNat 32 (pc + 40), none, .pure),
                (BitVec.ofNat 32 (pc + 42), some (true, r.a1, 4), .pure),
                (BitVec.ofNat 32 (pc + 44), none, .pure),
                (BitVec.ofNat 32 (pc + 48), none, .pure)]) hload
        (by
          simp only [m2StepHiBlock, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set, r1,
            hz0]
          exact ⟨List.cons_ne_nil _ _, trivial, trivial, htAddr, trivial, trivial, trivial⟩)
        (by
          dsimp only [m2StepHiBlock, evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set,
            List.headD_cons, List.tail_cons, r1, rHi, s1, c1, s2, c2]
          simp only [hz0])
      have hehi : slBlockEndPc (pc + 32) (m2StepHiBlock (pc + 32) h2m 0) = pc + 52 := by
        simp only [m2StepHiBlock, slBlockEndPc]
      rw [hehi] at hhi
      have hj := jal0S_exec hc.1.2.2.2 rHi (im.writeWord (r.a1.extractLsb' 2 10) s2) hhi.2
        (tgtPc := pc + 60) (by
          rw [show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 from rfl]
          simpa only [Nat.add_assoc] using bv32_pc_add_pos (pc := pc + 52) (k :=
            8) (by omega) (by omega))
      exact ⟨⟨s2, c1, (hbr.trans hhi.1).trans hj⟩, hhi.2⟩
  obtain ⟨⟨a4m, a5m, hmidExec⟩, him'Load⟩ := hmid
  let wStore := m2StepWord out0 r.x27 hOpt
  let x27' := m2StepCarry out0 r.x27 hOpt
  let im' := im.writeWord (r.a1.extractLsb' 2 10) wStore
  have him'Load' : coreImemLoaded cid im' := by cases hOpt <;> exact him'Load
  let rM := { r1 with a4 := a4m, a5 := a5m, x27 := x27' }
  have hmidExec' : CoreObsIoExec cid
      ((BitVec.ofNat 32 (pc + 28), none, .pure) ::
        match hOpt with
        | none => [(BitVec.ofNat 32 (pc + 56), some (true, r.a1, 4), .pure)]
        | some hVal =>
          [(BitVec.ofNat 32 (pc + 32), none, .fifoPop h2m hVal),
           (BitVec.ofNat 32 (pc + 36), none, .pure),
           (BitVec.ofNat 32 (pc + 40), none, .pure),
           (BitVec.ofNat 32 (pc + 42), some (true, r.a1, 4), .pure),
           (BitVec.ofNat 32 (pc + 44), none, .pure),
           (BitVec.ofNat 32 (pc + 48), none, .pure),
           (BitVec.ofNat 32 (pc + 52), none, .pure)])
      (fun c0 im0 => c0 = r1.toCore (BitVec.ofNat 32 (pc + 28)) ∧ im0 = im)
      (fun c0 im0 => c0 = rM.toCore (BitVec.ofNat 32 (pc + 60)) ∧ im0 = im') := by
    cases hOpt <;> exact hmidExec
  have hm1 := wmacBlock_exec hc.2.2.1 rM im' him'Load' (.inl ⟨rfl, rfl, rfl, rfl⟩)
  dsimp only [SRegs.get, SRegs.set] at hm1
  let w1p := wmac1 r.s1 bVal r.t1 c0
  let s1_1 := r.s1 * bVal + c0
  let r2 := { rM with
    t1 := w1p.1, a4 := w1p.2,
    a3 := if w1p.1.ult s1_1 then 1#32 else 0#32, a5 := if s1_1.ult c0 then 1#32 else 0#32 }
  have hm2 := wmacBlock_exec hc.2.2.2.1 r2 im' him'Load' (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))
  dsimp only [SRegs.get, SRegs.set] at hm2
  let w2p := wmac1 r.gp bVal r.t2 w1p.2
  let s1_2 := r.gp * bVal + w1p.2
  let r3 := { r2 with
    t2 := w2p.1, ra := w2p.2,
    a3 := if w2p.1.ult s1_2 then 1#32 else 0#32, a5 := if s1_2.ult w1p.2 then 1#32 else 0#32 }
  have hm3 := wmacBlock_exec hc.2.2.2.2 r3 im' him'Load' (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))
  dsimp only [SRegs.get, SRegs.set] at hm3
  let w3p := wmac1 r.tp bVal r.x26 w2p.2
  let s1_3 := r.tp * bVal + w2p.2
  have h1 : pc + 60 + 24 = pc + 84 := by omega
  have h2 : pc + 84 + 24 = pc + 108 := by omega
  have h3 : pc + 108 + 24 = pc + 132 := by omega
  rw [h1] at hm1; rw [h2] at hm2; rw [h3] at hm3
  refine ⟨⟨w2p.2, if w3p.1.ult s1_3 then 1#32 else 0#32, w1p.2,
    if s1_3.ult w2p.2 then 1#32 else 0#32, ?_⟩, ?_⟩
  · have hcomb := (((hhd.1.trans hmidExec').trans hm1).trans hm2).trans hm3
    dsimp only [m2StepTrace, r3, r2, rM, r1, w3p, w2p, w1p, s1_3, s1_2, s1_1] at hcomb ⊢
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hcomb ⊢
    cases hOpt <;> exact hcomb
  · cases hOpt <;> exact him'Load'

/-- Execute `M2_STEP_2` #2 (`bOff = 4, tOff = 4, w0..w3 = t1, t2, x26, t0`) in lo or hi phase. -/
private theorem m2Step2_exec {cid : CoreId} {pc : Nat} {m2h h2m : FifoId}
    (hc : FeMul2StepCert cid pc m2h h2m 4 4 .t1 .t2 .x26 .t0)
    (hfit : pc + 132 < 2 ^ 32) (hev : pc % 2 = 0)
    (r : SRegs) (im : Imem) (bVal out u1 u2 u3 u4 : BitVec 32)
    (hOpt : Option (BitVec 32)) (hload : coreImemLoaded cid im)
    (hbAddr : isLocalWordAddr (r.a2 + 4#32)) (htAddr : isCoreStackAddr cid (r.a1 + 4#32))
    (hbRead : im.readWord ((r.a2 + 4#32).extractLsb' 2 10) = bVal)
    (hstep : hStep4 r.s0 r.s1 r.gp r.tp bVal r.t1 r.t2 r.x26 r.t0 = (out, u1, u2, u3, u4))
    (hphase : m2PhaseOk hOpt r.x27) :
    let wStore := m2StepWord out r.x27 hOpt
    let x27' := m2StepCarry out r.x27 hOpt
    let im' := im.writeWord ((r.a1 + 4#32).extractLsb' 2 10) wStore
    (∃ ra' a3' a4' a5',
      CoreObsIoExec cid (m2StepTrace pc m2h h2m (r.a2 + 4#32) (r.a1 + 4#32) bVal hOpt)
        (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
        (fun c0 im0 =>
          c0 = { r with ra := ra', a0 := bVal, a3 := a3', a4 := a4', a5 := a5',
                        t1 := u4, t2 := u1, x26 := u2, t0 := u3, x27 := x27' }.toCore
            (BitVec.ofNat 32 (pc + 132)) ∧ im0 = im')) ∧
    coreImemLoaded cid im' := by
  dsimp only
  let lo0 := r.s0 * bVal
  let out0 := lo0 + r.t1
  let c0 := rvMulhu r.s0 bVal + if out0.ult r.t1 then 1#32 else 0#32
  let r1 := { r with a0 := bVal, a3 := out0, a5 := if out0.ult r.t1 then 1#32 else 0#32, ra := c0 }
  have ho4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hhd := slBlock4S_exec hc.1.1 (r := r) (r' := r1) (im := im) (im' := im)
    (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 pc, some (false, r.a2 + 4#32, 4), .pure),
            (BitVec.ofNat 32 (pc + 4), none, .fifoPush m2h bVal),
            (BitVec.ofNat 32 (pc + 8), none, .pure),
            (BitVec.ofNat 32 (pc + 12), none, .pure),
            (BitVec.ofNat 32 (pc + 16), none, .pure),
            (BitVec.ofNat 32 (pc + 20), none, .pure),
            (BitVec.ofNat 32 (pc + 24), none, .pure)]) hload
    (by
      simp only [m2StepHeadBlock, SLBlock4PreS, Mini4PreS, SRegs.get, ho4]; exact ⟨hbAddr,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    (by
      dsimp only [m2StepHeadBlock, evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set, r1,
        c0, out0, lo0]
      simp only [ho4, hbRead])
  have heh : slBlockEndPc pc (m2StepHeadBlock pc m2h 4 .t1) = pc + 28 := by
    simp only [m2StepHeadBlock, slBlockEndPc]
  rw [heh] at hhd
  have hEq : (out0, (wmac1 r.s1 bVal r.t2 c0).1,
      (wmac1 r.gp bVal r.x26 (wmac1 r.s1 bVal r.t2 c0).2).1,
      (wmac1 r.tp bVal r.t0 (wmac1 r.gp bVal r.x26 (wmac1 r.s1 bVal r.t2 c0).2).2).1,
      (wmac1 r.tp bVal r.t0 (wmac1 r.gp bVal r.x26 (wmac1 r.s1 bVal r.t2 c0).2).2).2) =
      (out, u1, u2, u3, u4) := hstep
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :
      out0 = out ∧
      (wmac1 r.s1 bVal r.t2 c0).1 = u1 ∧
      (wmac1 r.gp bVal r.x26 (wmac1 r.s1 bVal r.t2 c0).2).1 = u2 ∧
      (wmac1 r.tp bVal r.t0 (wmac1 r.gp bVal r.x26 (wmac1 r.s1 bVal r.t2 c0).2).2).1 = u3 ∧
      (wmac1 r.tp bVal r.t0 (wmac1 r.gp bVal r.x26 (wmac1 r.s1 bVal r.t2 c0).2).2).2 = u4 := by
    simpa only [Prod.mk.injEq] using hEq
  have hmid :
      let wStore := match hOpt with | none => out0 | some h => (m2Adc out0 h r.x27).1
      let x27' := match hOpt with | none => r.x27 | some h => (m2Adc out0 h r.x27).2
      let im' := im.writeWord ((r.a1 + 4#32).extractLsb' 2 10) wStore
      (∃ a4m a5m,
        CoreObsIoExec cid
          ((BitVec.ofNat 32 (pc + 28), none, .pure) ::
            match hOpt with
            | none => [(BitVec.ofNat 32 (pc + 56), some (true, r.a1 + 4#32, 4), .pure)]
            | some hVal =>
              [(BitVec.ofNat 32 (pc + 32), none, .fifoPop h2m hVal),
               (BitVec.ofNat 32 (pc + 36), none, .pure),
               (BitVec.ofNat 32 (pc + 40), none, .pure),
               (BitVec.ofNat 32 (pc + 42), some (true, r.a1 + 4#32, 4), .pure),
               (BitVec.ofNat 32 (pc + 44), none, .pure),
               (BitVec.ofNat 32 (pc + 48), none, .pure),
               (BitVec.ofNat 32 (pc + 52), none, .pure)])
          (fun c0 im0 => c0 = r1.toCore (BitVec.ofNat 32 (pc + 28)) ∧ im0 = im)
          (fun c0 im0 =>
            c0 = { r1 with a4 := a4m, a5 := a5m, x27 := x27' }.toCore
              (BitVec.ofNat 32 (pc + 60)) ∧ im0 = im')) ∧
      coreImemLoaded cid im' := by
    cases hOpt with
    | none =>
      dsimp only [m2PhaseOk] at hphase ⊢
      have hbr := branchS_exec hc.1.2.1 r1 im hload (taken := true) (nextPc := pc + 56)
        (by simp only [r1, SRegs.get, evalBrCond, hphase]; exact bv32_neg1_slt_zero)
        (by
          simp only [↓reduceIte,
            show (28 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 28 from rfl]
          simpa only [Nat.add_assoc] using bv32_pc_add_pos (pc := pc + 28) (k :=
            28) (by omega) (by omega))
      have hsw := slBlock4S_exec hc.2.1 (r := r1) (r' := r1) (im := im)
        (im' := im.writeWord ((r.a1 + 4#32).extractLsb' 2 10) out0) (pops := []) (pops' := [])
        (tr := [(BitVec.ofNat 32 (pc + 56), some (true, r.a1 + 4#32, 4), .pure)]) hload
        (by
          simp only [m2StepLoBlock, SLBlock4PreS, Mini4PreS, r1, SRegs.get, ho4]; exact ⟨htAddr,
            trivial⟩)
        (by
          dsimp only [m2StepLoBlock, evalSLBlock4S, execMini4S, r1, SRegs.get,
            SRegs.set]; simp only [ho4])
      have hesw : slBlockEndPc (pc + 56) (m2StepLoBlock (pc + 56) 4) = pc + 60 := by
        simp only [m2StepLoBlock, slBlockEndPc]
      rw [hesw] at hsw
      exact ⟨⟨r1.a4, r1.a5, hbr.trans hsw.1⟩, hsw.2⟩
    | some hVal =>
      dsimp only
      have hbr := branchS_exec hc.1.2.1 r1 im hload (taken := false) (nextPc := pc + 32)
        (by simp only [r1, SRegs.get, evalBrCond]; exact bv32_le1_slt_zero hphase)
        (by
          simp only [Bool.false_eq_true, ↓reduceIte]
          simpa only [Nat.add_assoc] using bv32_pc_add_pos (pc := pc + 28) (k :=
            4) (by omega) (by omega))
      let s1 := out0 + hVal
      let c1 := if s1.ult out0 then 1#32 else 0#32
      let s2 := s1 + r.x27
      let c2 := if s2.ult r.x27 then 1#32 else 0#32
      let rHi := { r1 with a4 := s2, a5 := c1, x27 := c2 + c1 }
      have hhi := slBlock4S_exec hc.1.2.2.1 (r := r1) (r' := rHi) (im := im)
        (im' := im.writeWord ((r.a1 + 4#32).extractLsb' 2 10) s2) (pops := [hVal]) (pops' := [])
        (tr := [(BitVec.ofNat 32 (pc + 32), none, .fifoPop h2m hVal),
                (BitVec.ofNat 32 (pc + 36), none, .pure),
                (BitVec.ofNat 32 (pc + 40), none, .pure),
                (BitVec.ofNat 32 (pc + 42), some (true, r.a1 + 4#32, 4), .pure),
                (BitVec.ofNat 32 (pc + 44), none, .pure),
                (BitVec.ofNat 32 (pc + 48), none, .pure)]) hload
        (by
          simp only [m2StepHiBlock, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set, r1,
            ho4]
          exact ⟨List.cons_ne_nil _ _, trivial, trivial, htAddr, trivial, trivial, trivial⟩)
        (by
          dsimp only [m2StepHiBlock, evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set,
            List.headD_cons, List.tail_cons, r1, rHi, s1, c1, s2, c2]
          simp only [ho4])
      have hehi : slBlockEndPc (pc + 32) (m2StepHiBlock (pc + 32) h2m 4) = pc + 52 := by
        simp only [m2StepHiBlock, slBlockEndPc]
      rw [hehi] at hhi
      have hj := jal0S_exec hc.1.2.2.2 rHi (im.writeWord ((r.a1 + 4#32).extractLsb' 2 10) s2) hhi.2
        (tgtPc := pc + 60) (by
          rw [show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 from rfl]
          simpa only [Nat.add_assoc] using bv32_pc_add_pos (pc := pc + 52) (k :=
            8) (by omega) (by omega))
      exact ⟨⟨s2, c1, (hbr.trans hhi.1).trans hj⟩, hhi.2⟩
  obtain ⟨⟨a4m, a5m, hmidExec⟩, him'Load⟩ := hmid
  let wStore := m2StepWord out0 r.x27 hOpt
  let x27' := m2StepCarry out0 r.x27 hOpt
  let im' := im.writeWord ((r.a1 + 4#32).extractLsb' 2 10) wStore
  have him'Load' : coreImemLoaded cid im' := by cases hOpt <;> exact him'Load
  let rM := { r1 with a4 := a4m, a5 := a5m, x27 := x27' }
  have hmidExec' : CoreObsIoExec cid
      ((BitVec.ofNat 32 (pc + 28), none, .pure) ::
        match hOpt with
        | none => [(BitVec.ofNat 32 (pc + 56), some (true, r.a1 + 4#32, 4), .pure)]
        | some hVal =>
          [(BitVec.ofNat 32 (pc + 32), none, .fifoPop h2m hVal),
           (BitVec.ofNat 32 (pc + 36), none, .pure),
           (BitVec.ofNat 32 (pc + 40), none, .pure),
           (BitVec.ofNat 32 (pc + 42), some (true, r.a1 + 4#32, 4), .pure),
           (BitVec.ofNat 32 (pc + 44), none, .pure),
           (BitVec.ofNat 32 (pc + 48), none, .pure),
           (BitVec.ofNat 32 (pc + 52), none, .pure)])
      (fun c0 im0 => c0 = r1.toCore (BitVec.ofNat 32 (pc + 28)) ∧ im0 = im)
      (fun c0 im0 => c0 = rM.toCore (BitVec.ofNat 32 (pc + 60)) ∧ im0 = im') := by
    cases hOpt <;> exact hmidExec
  have hm1 := wmacBlock_exec hc.2.2.1 rM im' him'Load' (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl,
    rfl⟩))))
  dsimp only [SRegs.get, SRegs.set] at hm1
  let w1p := wmac1 r.s1 bVal r.t2 c0
  let s1_1 := r.s1 * bVal + c0
  let r2 := { rM with
    t2 := w1p.1, a4 := w1p.2,
    a3 := if w1p.1.ult s1_1 then 1#32 else 0#32, a5 := if s1_1.ult c0 then 1#32 else 0#32 }
  have hm2 := wmacBlock_exec hc.2.2.2.1 r2 im' him'Load' (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl,
    rfl, rfl⟩)))))
  dsimp only [SRegs.get, SRegs.set] at hm2
  let w2p := wmac1 r.gp bVal r.x26 w1p.2
  let s1_2 := r.gp * bVal + w1p.2
  let r3 := { r2 with
    x26 := w2p.1, ra := w2p.2,
    a3 := if w2p.1.ult s1_2 then 1#32 else 0#32, a5 := if s1_2.ult w1p.2 then 1#32 else 0#32 }
  have hm3 := wmacBlock_exec hc.2.2.2.2 r3 im' him'Load' (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl,
    rfl, rfl⟩)))))
  dsimp only [SRegs.get, SRegs.set] at hm3
  let w3p := wmac1 r.tp bVal r.t0 w2p.2
  let s1_3 := r.tp * bVal + w2p.2
  have h1 : pc + 60 + 24 = pc + 84 := by omega
  have h2 : pc + 84 + 24 = pc + 108 := by omega
  have h3 : pc + 108 + 24 = pc + 132 := by omega
  rw [h1] at hm1; rw [h2] at hm2; rw [h3] at hm3
  refine ⟨⟨w2p.2, if w3p.1.ult s1_3 then 1#32 else 0#32, w1p.2,
    if s1_3.ult w2p.2 then 1#32 else 0#32, ?_⟩, ?_⟩
  · have hcomb := (((hhd.1.trans hmidExec').trans hm1).trans hm2).trans hm3
    dsimp only [m2StepTrace, r3, r2, rM, r1, w3p, w2p, w1p, s1_3, s1_2, s1_1] at hcomb ⊢
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hcomb ⊢
    cases hOpt <;> exact hcomb
  · cases hOpt <;> exact him'Load'

private theorem bv32_neg16_eq : (-16 : Int64).toBitVec.setWidth 32 = -16#32 := by
  rw [show (-16 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4294967280 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

private theorem bv32_sub_eq_zero_iff (a b : BitVec 32) : (a - b == 0#32) = (a == b) := by
  by_cases h : a = b
  · subst h; simp only [BitVec.sub_self, beq_self_eq_true]
  · have hne : a - b ≠ 0#32 := by
      intro hz
      have h1 := congrArg (· + b) hz
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      exact h h1
    simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

/-- Execute `.Lm2_2x` rotation + loop-control block (`+316 .. +354` / back to `+52`). -/
private theorem m2Rot_exec {cid : CoreId} {basePc : Nat} {m2h h2m : FifoId}
    (hc : FeMul2MasterCert cid basePc m2h h2m)
    (hfit : basePc + 420 < 2 ^ 32) (hev : basePc % 2 = 0)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im)
    {k : Nat} (hk : k < 4) (ha1 : r.a1 = r.sp + BitVec.ofNat 32 (8 * k)) :
    let setZero := decide (k = 1)
    let cont := decide (k < 3)
    let x27' := if setZero then 0#32 else r.x27
    let a3' := BitVec.ofNat 32 (8 * k + 8) - 32#32
    let nextPc := if cont then basePc + 52 else basePc + 354
    CoreObsIoExec cid (m2RotTrace basePc setZero)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 (basePc + 316)) ∧ im0 = im)
      (fun c0 im0 =>
        c0 = { r with t0 := r.t2, t2 := r.t0, t1 := r.x26, x26 := r.t1,
                      a2 := r.a2 + 8#32, a1 := r.a1 + 8#32,
                      a3 := a3', x27 := x27' }.toCore
          (BitVec.ofNat 32 nextPc) ∧ im0 = im) := by
  dsimp only
  have ha3Mid : (r.a1 + 8#32) - r.sp + (-16 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (8 * k + 8) - 16#32 := by
    rw [ha1, bv32_neg16_eq]
    have : r.sp + BitVec.ofNat 32 (8 * k) + 8#32 - r.sp = BitVec.ofNat 32 (8 * k + 8) := by
      have h8 : BitVec.ofNat 32 (8 * k) + 8#32 = BitVec.ofNat 32 (8 * k + 8) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [BitVec.add_assoc, h8, BitVec.add_comm, BitVec.add_sub_cancel]
    rw [this, BitVec.sub_eq_add_neg]
  let r1 := { r with
    t0 := r.t2, t2 := r.t0, t1 := r.x26, x26 := r.t1,
    a2 := r.a2 + 8#32, a1 := r.a1 + 8#32,
    a3 := BitVec.ofNat 32 (8 * k + 8) - 16#32 }
  have hrot := slBlock4S_exec hc.2.2.2.1.1 (r := r) (r' := r1) (im := im) (im' := im)
    (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 (basePc + 316), none, .pure),
            (BitVec.ofNat 32 (basePc + 318), none, .pure),
            (BitVec.ofNat 32 (basePc + 320), none, .pure),
            (BitVec.ofNat 32 (basePc + 322), none, .pure),
            (BitVec.ofNat 32 (basePc + 324), none, .pure),
            (BitVec.ofNat 32 (basePc + 326), none, .pure),
            (BitVec.ofNat 32 (basePc + 328), none, .pure),
            (BitVec.ofNat 32 (basePc + 330), none, .pure),
            (BitVec.ofNat 32 (basePc + 332), none, .pure),
            (BitVec.ofNat 32 (basePc + 336), none, .pure)]) hload
    (by simp only [m2RotBlock, SLBlock4PreS, Mini4PreS, and_self])
    (by
      dsimp only [m2RotBlock, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4, SRegs.get,
        SRegs.set, r1]
      simp only [BitVec.zero_add, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl, ha3Mid])
  have heRot : slBlockEndPc (basePc + 316) (m2RotBlock basePc) = basePc + 340 := by
    simp only [m2RotBlock, slBlockEndPc]
  rw [heRot] at hrot
  -- Branch at +340: bnez a3, +6 (taken iff k ≠ 1)
  have hbr1 := branchS_exec hc.2.2.2.1.2.1 r1 im hload
    (taken := decide (k ≠ 1)) (nextPc := if k = 1 then basePc + 344 else basePc + 346)
    (by
      simp only [r1, SRegs.get, evalBrCond, bne, bv32_sub_eq_zero_iff]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl)
    (by
      have h6 : (BitVec.ofNat 32 (basePc + 340) + (6 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
          BitVec.ofNat 32 (basePc + 346) := by
        rw [show (6 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 6 from rfl]
        simpa only [Nat.add_assoc] using bv32_pc_add_pos (pc := basePc + 340) (k :=
          6) (by omega) (by omega)
      have h4 : (BitVec.ofNat 32 (basePc + 340) + 4#32) &&& ~~~1#32 =
          BitVec.ofNat 32 (basePc + 344) := by
        simpa only [Nat.add_assoc] using bv32_pc_add_pos (pc := basePc + 340) (k :=
          4) (by omega) (by omega)
      rw [h6, h4]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl)
  let r2 := { r1 with x27 := if decide (k = 1) then 0#32 else r.x27 }
  have hmid : CoreObsIoExec cid
      ((BitVec.ofNat 32 (basePc + 340), none, .pure) ::
        (if decide (k = 1) then [(BitVec.ofNat 32 (basePc + 344), none, .pure)] else []))
      (fun c0 im0 => c0 = r1.toCore (BitVec.ofNat 32 (basePc + 340)) ∧ im0 = im)
      (fun c0 im0 => c0 = r2.toCore (BitVec.ofNat 32 (basePc + 346)) ∧ im0 = im) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
    · exact hbr1
    · have hsz := slBlock4S_exec hc.2.2.2.1.2.2.1 (r := r1) (r' := r2) (im := im) (im' := im)
        (pops := []) (pops' := []) (tr := [(BitVec.ofNat 32 (basePc + 344), none, .pure)]) hload
        (by simp only [SLBlock4PreS, Mini4PreS, and_self])
        (by
          dsimp only [evalSLBlock4S, execMini4S, evalImmOp4, SRegs.get, SRegs.set, r2, r1]
          simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
            decide_true, ↓reduceIte])
      have hesz : slBlockEndPc (basePc + 344) [(basePc + 344, .imm .addi .x27 .x0 0,
        2)] = basePc + 346 := by
        simp only [slBlockEndPc]
      rw [hesz] at hsz
      exact hbr1.trans hsz.1
    · exact hbr1
    · exact hbr1
  let r3 := { r2 with a3 := BitVec.ofNat 32 (8 * k + 8) - 32#32 }
  have ha3End : (BitVec.ofNat 32 (8 * k + 8) - 16#32) + (-16 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (8 * k + 8) - 32#32 := by
    rw [bv32_neg16_eq, ← BitVec.sub_eq_add_neg]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have h16 : (16#32 : BitVec 32).toNat = 16 := rfl
    have h32 : (32#32 : BitVec 32).toNat = 32 := rfl
    omega
  have hdec := slBlock4S_exec hc.2.2.2.1.2.2.2.1 (r := r2) (r' := r3) (im := im) (im' := im)
    (pops := []) (pops' := []) (tr := [(BitVec.ofNat 32 (basePc + 346), none, .pure)]) hload
    (by simp only [SLBlock4PreS, Mini4PreS, and_self])
    (by
      dsimp only [evalSLBlock4S, execMini4S, evalImmOp4, SRegs.get, SRegs.set, r3, r2, r1]
      simp only [ha3End])
  have hedec : slBlockEndPc (basePc + 346) [(basePc + 346, .imm .addi .a3 .a3 (-16),
    4)] = basePc + 350 := by
    simp only [slBlockEndPc]
  rw [hedec] at hdec
  have hbr2 := branchS_exec hc.2.2.2.1.2.2.2.2 r3 im hload
    (taken := decide (k < 3)) (nextPc := if decide (k < 3) then basePc + 52 else basePc + 354)
    (by
      simp only [r3, SRegs.get, evalBrCond, bne, bv32_sub_eq_zero_iff]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl)
    (by
      have hback : (BitVec.ofNat 32 (basePc + 350) +
        (-298 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
          BitVec.ofNat 32 (basePc + 52) := by
        simpa only [show basePc + 350 - 298 = basePc + 52 by omega] using
          bv32_pc_add_neg (pc := basePc + 350) (k := 298) (n :=
            4294966998) (by omega) (by omega) (by omega) (by omega) rfl
      have hfall : (BitVec.ofNat 32 (basePc + 350) + 4#32) &&& ~~~1#32 =
          BitVec.ofNat 32 (basePc + 354) := by
        simpa only [Nat.add_assoc] using bv32_pc_add_pos (pc := basePc + 350) (k :=
          4) (by omega) (by omega)
      rw [hback, hfall]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl)
  have hall := ((hrot.1.trans hmid).trans hdec.1).trans hbr2
  dsimp only [m2RotTrace, r3, r2, r1] at hall ⊢
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hall ⊢
  exact hall

/-- Execute one iteration of `.Lm2_tail4` (`basePc + 364 .. +392`). -/
private theorem m2Tail4Step_exec {cid : CoreId} {basePc : Nat} {m2h h2m : FifoId}
    (hc : FeMul2MasterCert cid basePc m2h h2m)
    (hfit : basePc + 420 < 2 ^ 32) (hev : basePc % 2 = 0)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im)
    {cnt : Nat} (hcnt : 1 ≤ cnt ∧ cnt ≤ 4) (ha2 : r.a2 = BitVec.ofNat 32 cnt)
    (haddr : isCoreStackAddr cid r.a1) (lVal hVal w' c' : BitVec 32)
    (hlRead : im.readWord (r.a1.extractLsb' 2 10) = lVal)
    (hadc : m2Adc lVal hVal r.x27 = (w', c')) :
    let nextPc := if cnt = 1 then basePc + 394 else basePc + 364
    let im' := im.writeWord (r.a1.extractLsb' 2 10) w'
    (∃ a5',
      CoreObsIoExec cid (m2Tail4StepTrace basePc h2m r.a1 hVal)
        (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 (basePc + 364)) ∧ im0 = im)
        (fun c0 im0 =>
          c0 = { r with a3 := lVal, a4 := w', a5 := a5', x27 := c',
                        a1 := r.a1 + 4#32, a2 := BitVec.ofNat 32 (cnt - 1) }.toCore
            (BitVec.ofNat 32 nextPc) ∧ im0 = im')) ∧
    coreImemLoaded cid im' := by
  dsimp only
  let s1 := lVal + hVal
  let c1 := if s1.ult lVal then 1#32 else 0#32
  let s2 := s1 + r.x27
  let c2 := if s2.ult r.x27 then 1#32 else 0#32
  obtain ⟨rfl, rfl⟩ : s2 = w' ∧ c2 + c1 = c' := by
    simpa only [m2Adc, Prod.mk.injEq] using hadc
  let r1 := { r with a3 := lVal, a4 := s2, a5 := c1, x27 := c2 + c1,
                     a1 := r.a1 + 4#32, a2 := BitVec.ofNat 32 (cnt - 1) }
  have hdec1 : r.a2 + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (cnt - 1) := by
    rw [ha2, show (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4294967295 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hz0 : r.a1 + (0 : Int64).toBitVec.setWidth 32 = r.a1 := by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have hblk := slBlock4S_exec hc.2.2.2.2.2.1 (r := r) (r' := r1) (im := im)
    (im' := im.writeWord (r.a1.extractLsb' 2 10) s2) (pops := [hVal]) (pops' := [])
    (tr := [(BitVec.ofNat 32 (basePc + 364), some (false, r.a1, 4), .pure),
            (BitVec.ofNat 32 (basePc + 368), none, .fifoPop h2m hVal),
            (BitVec.ofNat 32 (basePc + 372), none, .pure),
            (BitVec.ofNat 32 (basePc + 376), none, .pure),
            (BitVec.ofNat 32 (basePc + 378), some (true, r.a1, 4), .pure),
            (BitVec.ofNat 32 (basePc + 380), none, .pure),
            (BitVec.ofNat 32 (basePc + 384), none, .pure),
            (BitVec.ofNat 32 (basePc + 388), none, .pure),
            (BitVec.ofNat 32 (basePc + 390), none, .pure)]) hload
    (by
      simp only [m2Tail4Block, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hz0]
      exact ⟨haddr.2, List.cons_ne_nil _ _, trivial, trivial, haddr, trivial, trivial, trivial,
        trivial, trivial⟩)
    (by
      dsimp only [m2Tail4Block, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4, SRegs.get,
        SRegs.set,
        List.headD_cons, List.tail_cons, r1, s1, c1, s2, c2]
      simp only [hz0, hlRead, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hdec1])
  have he : slBlockEndPc (basePc + 364) (m2Tail4Block basePc h2m) = basePc + 392 := by
    simp only [m2Tail4Block, slBlockEndPc]
  rw [he] at hblk
  have hbr := branchS_exec hc.2.2.2.2.2.2.1 r1 (im.writeWord (r.a1.extractLsb' 2 10) s2) hblk.2
    (taken := decide (cnt ≠ 1)) (nextPc := if cnt = 1 then basePc + 394 else basePc + 364)
    (by
      simp only [r1, SRegs.get, evalBrCond]
      rcases (show cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 by omega) with rfl | rfl | rfl | rfl <;>
        rfl)
    (by
      have hback : (BitVec.ofNat 32 (basePc + 392) +
        (-28 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
          BitVec.ofNat 32 (basePc + 364) := by
        simpa only [show basePc + 392 - 28 = basePc + 364 by omega] using
          bv32_pc_add_neg (pc := basePc + 392) (k := 28) (n :=
            4294967268) (by omega) (by omega) (by omega) (by omega) rfl
      have hfall : (BitVec.ofNat 32 (basePc + 392) + 2#32) &&& ~~~1#32 =
          BitVec.ofNat 32 (basePc + 394) := by
        simpa only [Nat.add_assoc] using bv32_pc_add_pos (pc := basePc + 392) (k :=
          2) (by omega) (by omega)
      rw [hback, hfall]
      rcases (show cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 by omega) with rfl | rfl | rfl | rfl <;>
        rfl)
  refine ⟨⟨c1, ?_⟩, hblk.2⟩
  have hcomb := hblk.1.trans hbr
  dsimp only [m2Tail4StepTrace, r1, s1, c1, s2, c2] at hcomb ⊢
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcomb

/-- Execute one iteration of `.Lm2_tail3` (`basePc + 396 .. +410`). -/
private theorem m2Tail3Step_exec {cid : CoreId} {basePc : Nat} {m2h h2m : FifoId}
    (hc : FeMul2MasterCert cid basePc m2h h2m)
    (hfit : basePc + 420 < 2 ^ 32) (hev : basePc % 2 = 0)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im)
    {cnt : Nat} (hcnt : 1 ≤ cnt ∧ cnt ≤ 3) (ha2 : r.a2 = BitVec.ofNat 32 cnt)
    (haddr : isCoreStackAddr cid r.a1) (hVal w' c' : BitVec 32)
    (hadd : m2AddC hVal r.x27 = (w', c')) :
    let nextPc := if cnt = 1 then basePc + 412 else basePc + 396
    let im' := im.writeWord (r.a1.extractLsb' 2 10) w'
    CoreObsIoExec cid (m2Tail3StepTrace basePc h2m r.a1 hVal)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 (basePc + 396)) ∧ im0 = im)
      (fun c0 im0 =>
        c0 = { r with a3 := w', x27 := c',
                      a1 := r.a1 + 4#32, a2 := BitVec.ofNat 32 (cnt - 1) }.toCore
          (BitVec.ofNat 32 nextPc) ∧ im0 = im') ∧
    coreImemLoaded cid im' := by
  dsimp only
  let s := r.x27 + hVal
  let c := if s.ult r.x27 then 1#32 else 0#32
  obtain ⟨rfl, rfl⟩ : s = w' ∧ c = c' := by
    simpa only [m2AddC, Prod.mk.injEq] using hadd
  let r1 := { r with a3 := s, x27 := c, a1 := r.a1 + 4#32, a2 := BitVec.ofNat 32 (cnt - 1) }
  have hdec1 : r.a2 + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (cnt - 1) := by
    rw [ha2, show (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4294967295 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hz0 : r.a1 + (0 : Int64).toBitVec.setWidth 32 = r.a1 := by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have hblk := slBlock4S_exec hc.2.2.2.2.2.2.2.2.1 (r := r) (r' := r1) (im := im)
    (im' := im.writeWord (r.a1.extractLsb' 2 10) s) (pops := [hVal]) (pops' := [])
    (tr := [(BitVec.ofNat 32 (basePc + 396), none, .fifoPop h2m hVal),
            (BitVec.ofNat 32 (basePc + 400), none, .pure),
            (BitVec.ofNat 32 (basePc + 404), some (true, r.a1, 4), .pure),
            (BitVec.ofNat 32 (basePc + 406), none, .pure),
            (BitVec.ofNat 32 (basePc + 408), none, .pure)]) hload
    (by
      simp only [m2Tail3Block, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set, hz0]
      exact ⟨List.cons_ne_nil _ _, trivial, haddr, trivial, trivial, trivial⟩)
    (by
      dsimp only [m2Tail3Block, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4, SRegs.get,
        SRegs.set,
        List.headD_cons, List.tail_cons, r1, s, c]
      simp only [hz0, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hdec1])
  have he : slBlockEndPc (basePc + 396) (m2Tail3Block basePc h2m) = basePc + 410 := by
    simp only [m2Tail3Block, slBlockEndPc]
  rw [he] at hblk
  have hbr := branchS_exec hc.2.2.2.2.2.2.2.2.2.1 r1 (im.writeWord (r.a1.extractLsb' 2 10) s) hblk.2
    (taken := decide (cnt ≠ 1)) (nextPc := if cnt = 1 then basePc + 412 else basePc + 396)
    (by
      simp only [r1, SRegs.get, evalBrCond]
      rcases (show cnt = 1 ∨ cnt = 2 ∨ cnt = 3 by omega) with rfl | rfl | rfl <;> rfl)
    (by
      have hback : (BitVec.ofNat 32 (basePc + 410) +
        (-14 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
          BitVec.ofNat 32 (basePc + 396) := by
        simpa only [show basePc + 410 - 14 = basePc + 396 by omega] using
          bv32_pc_add_neg (pc := basePc + 410) (k := 14) (n :=
            4294967282) (by omega) (by omega) (by omega) (by omega) rfl
      have hfall : (BitVec.ofNat 32 (basePc + 410) + 2#32) &&& ~~~1#32 =
          BitVec.ofNat 32 (basePc + 412) := by
        simpa only [Nat.add_assoc] using bv32_pc_add_pos (pc := basePc + 410) (k :=
          2) (by omega) (by omega)
      rw [hback, hfall]
      rcases (show cnt = 1 ∨ cnt = 2 ∨ cnt = 3 by omega) with rfl | rfl | rfl <;> rfl)
  refine ⟨?_, hblk.2⟩
  have hcomb := hblk.1.trans hbr
  dsimp only [m2Tail3StepTrace, r1, s, c] at hcomb ⊢
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcomb

/-- Helper: word index of `p + 4*i` equals `p.toNat / 4 + i`. -/
private theorem frame_idx_eq {p : BitVec 32} {i : Nat}
    (hal : p.toNat % 4 = 0) (hfit : p.toNat + 4 * i < 0x1000) :
    ((p + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10) = BitVec.ofNat 10 (p.toNat / 4 + i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, bv32_add_const_toNat (by omega), BitVec.toNat_ofNat]
  simp only [Nat.shiftRight_eq_div_pow]
  omega

/-- Helper: writing to `sp1 + 4*i` (`i < 20`) preserves any word outside `[sp1/4, sp1/4 + 20)`. -/
private theorem frame_write_agreeOutside {im₀ im : Imem} {sp1 : BitVec 32} {i : Nat} {v : BitVec 32}
    (hal : sp1.toNat % 4 = 0) (hfit : sp1.toNat + 80 ≤ 0x1000) (hi : i < 20)
    (hagr : imemAgreeOutside im₀ im (sp1.toNat / 4) (sp1.toNat / 4 + 20)) :
    imemAgreeOutside im₀ (im.writeWord ((sp1 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10) v)
      (sp1.toNat / 4) (sp1.toNat / 4 + 20) := by
  intro w hw1024 hw
  have hidx := frame_idx_eq hal (i := i) (by omega)
  rw [hidx]
  have hne : BitVec.ofNat 10 w ≠ BitVec.ofNat 10 (sp1.toNat / 4 + i) := by
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2 ^ 10),
        Nat.mod_eq_of_lt (by omega : sp1.toNat / 4 + i < 2 ^ 10)] at h1
    omega
  have hwr : (im.writeWord (BitVec.ofNat 10 (sp1.toNat / 4 + i)) v).readWord (BitVec.ofNat 10 w) =
      im.readWord (BitVec.ofNat 10 w) := by
    apply WordMem.readWord_writeWord_ne; exact hne.symm
  rw [hwr]
  exact hagr w hw1024 hw

/-- Helper: reading `p + 4*j` when `p` is disjoint from `[sp1, sp1+80)` matches `im₀`. -/
private theorem frame_read_disj {im₀ im : Imem} {sp1 p : BitVec 32} {j : Nat}
    (halP : p.toNat % 4 = 0) (hfitP : p.toNat + 32 ≤ 0x1000) (hj : j < 8)
    (hdisj : p.toNat / 4 + 8 ≤ sp1.toNat / 4 ∨ sp1.toNat / 4 + 20 ≤ p.toNat / 4)
    (hagr : imemAgreeOutside im₀ im (sp1.toNat / 4) (sp1.toNat / 4 + 20)) :
    im.readWord ((p + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
      im₀.readWord ((p + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) := by
  rw [frame_idx_eq halP (by omega)]
  exact hagr (p.toNat / 4 + j) (by omega) (by omega)

/-- Helper: `writeWord` at `sp1 + 4*i` followed by `readWord` at `sp1 + 4*j` (`i ≠ j`). -/
private theorem frame_write_read_ne {im : Imem} {sp1 v : BitVec 32} {i j : Nat}
    (hal : sp1.toNat % 4 = 0) (hfit : sp1.toNat + 80 ≤ 0x1000)
    (hi : i < 20) (hj : j < 20) (hne : i ≠ j) :
    (im.writeWord ((sp1 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10) v).readWord
      ((sp1 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
    im.readWord ((sp1 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) := by
  rw [frame_idx_eq hal (by omega), frame_idx_eq hal (by omega)]
  apply WordMem.readWord_writeWord_ne
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
  have hlti : sp1.toNat / 4 + i < 1024 := by omega
  have hltj : sp1.toNat / 4 + j < 1024 := by omega
  rw [Nat.mod_eq_of_lt hlti, Nat.mod_eq_of_lt hltj] at h1
  omega

/-- Helper: `isCoreStackAddr cid (sp1 + 4*i)` for `i < 20`. -/
private theorem frame_stack_addr {cid : CoreId} {sp1 : BitVec 32} {i : Nat}
    (hsp1 : isCoreStackAddr cid sp1) (hfit : sp1.toNat + 80 ≤ 0x1000) (hi : i < 20) :
    isCoreStackAddr cid (sp1 + BitVec.ofNat 32 (4 * i)) :=
  isCoreStackAddr_off hsp1 (k := i) (by omega)

/-- Helper: `sp0 + (-80)` = `sp0 - 80#32`. -/
private theorem sp_sub_80_eq (sp0 : BitVec 32) :
    sp0 + (-80 : Int64).toBitVec.setWidth 32 = sp0 - 80#32 := by
  have h : (-80 : Int64).toBitVec.setWidth 32 = -80#32 := by
    rw [show (-80 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4294967216 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [h, BitVec.sub_eq_add_neg]

/-- Helper: `Fe8` limb accessor (0..7). -/
private def fe8Limb (x : Fe8) : Nat → BitVec 32
  | 0 => x.l0 | 1 => x.l1 | 2 => x.l2 | 3 => x.l3
  | 4 => x.l4 | 5 => x.l5 | 6 => x.l6 | _ => x.l7

private theorem fe8Limb_read (im : Imem) {p : BitVec 32}
    (hal : p.toNat % 4 = 0) (hfit : p.toNat + 32 ≤ 0x1000) {j : Nat} (hj : j < 8) :
    im.readWord ((p + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
      fe8Limb (imemReadFe8 im p) j := by
  have heq : (p + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 =
      BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * j)).toNat / 4) := by
    rw [frame_idx_eq hal (by omega), bv32_add_const_toNat (by omega)]
    congr 1; omega
  rw [heq]
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.mul_zero, BitVec.add_zero, imemReadFe8, fe8Limb]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Pointwise lifting of `CoreObsIoExec` over any precondition `P`. -/
theorem coreObsIoExec_pointwise {cid : CoreId} {tr : List CoreStepSpec}
    {P Q : BioCoreState → Imem → Prop}
    (h : ∀ c₀ im₀, P c₀ im₀ → CoreObsIoExec cid tr (fun c im => c = c₀ ∧ im = im₀) Q) :
    CoreObsIoExec cid tr P Q := by
  induction tr generalizing P with
  | nil =>
    refine .nil fun c im hp => ?_
    cases h c im hp with | nil hq => exact hq c im ⟨rfl, rfl⟩
  | cons s rest ih =>
    rcases s with ⟨pc, mem, op⟩
    let M : BioCoreState → Imem → Prop := fun c' im' =>
      ∃ M' : BioCoreState → Imem → Prop, CoreObsIoExec cid rest M' Q ∧ M' c' im'
    refine .step (M := M) (fun c im sh hp him => ?_) (ih fun c' im' ⟨M', hrest, hm'⟩ =>
      hrest.conseq (fun _ _ ⟨hc, him⟩ => hc ▸ him ▸ hm') (fun _ _ hq => hq))
    cases h c im hp with
    | step hs hrest =>
      obtain ⟨hpc, hnt, hmem, hnq, hng, hio⟩ := hs c im sh ⟨rfl, rfl⟩ him
      exact ⟨hpc, hnt, hmem, hnq, hng, ioStepMatches_mono (fun c' im' hm => ⟨_, hrest, hm⟩) hio⟩

private def m2TailImem (imI3 : Imem) (sp1 l8 l9 l10 l11 m4 m5 m6 m7 t0 t1 t2 : BitVec 32) :
    Imem :=
  let imM := (((imI3.writeWord ((sp1 + 32#32).extractLsb' 2 10) l8).writeWord
    ((sp1 + 36#32).extractLsb' 2 10) l9).writeWord
    ((sp1 + 40#32).extractLsb' 2 10) l10).writeWord ((sp1 + 44#32).extractLsb' 2 10) l11
  let imT4a := imM.writeWord ((sp1 + 32#32).extractLsb' 2 10) m4
  let imT4b := imT4a.writeWord ((sp1 + 36#32).extractLsb' 2 10) m5
  let imT4c := imT4b.writeWord ((sp1 + 40#32).extractLsb' 2 10) m6
  let imT4d := imT4c.writeWord ((sp1 + 44#32).extractLsb' 2 10) m7
  let imT3a := imT4d.writeWord ((sp1 + 48#32).extractLsb' 2 10) t0
  let imT3b := imT3a.writeWord ((sp1 + 52#32).extractLsb' 2 10) t1
  imT3b.writeWord ((sp1 + 56#32).extractLsb' 2 10) t2

private def m2TailTrace (basePc : Nat) (h2m : FifoId) (sp1 h4 h5 h6 h7 h8 h9 h10 h11 : BitVec 32) :
    List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc + 354), some (true, sp1 + 32#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 356), some (true, sp1 + 36#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 358), some (true, sp1 + 40#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 360), some (true, sp1 + 44#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 362), none, .pure)] ++
  m2Tail4StepTrace basePc h2m (sp1 + 32#32) h4 ++
  m2Tail4StepTrace basePc h2m (sp1 + 36#32) h5 ++
  m2Tail4StepTrace basePc h2m (sp1 + 40#32) h6 ++
  m2Tail4StepTrace basePc h2m (sp1 + 44#32) h7 ++
  [(BitVec.ofNat 32 (basePc + 394), none, .pure)] ++
  m2Tail3StepTrace basePc h2m (sp1 + 48#32) h8 ++
  m2Tail3StepTrace basePc h2m (sp1 + 52#32) h9 ++
  m2Tail3StepTrace basePc h2m (sp1 + 56#32) h10 ++
  [(BitVec.ofNat 32 (basePc + 412), none, .fifoPop h2m h11)] ++
  [(BitVec.ofNat 32 (basePc + 416), none, .pure)]

private theorem feMul2PreRed_tail_exec {cid : CoreId} {basePc redPc : Nat} {m2h h2m : FifoId}
    (hc : FeMul2MasterCert cid basePc m2h h2m)
    (hfit : basePc + 420 < 2 ^ 32) (hev : basePc % 2 = 0)
    (hred : redPc + 1600 = basePc + 416)
    {sp1 : BitVec 32} (hsp1 : isCoreStackAddr cid sp1) (hsp1Fit : sp1.toNat + 80 ≤ 0x1000)
    {rI3 : SRegs} {imI3 : Imem} (himI3L : coreImemLoaded cid imI3)
    {l8 l9 l10 l11 h4 h5 h6 h7 h8 h9 h10 h11 m4 m5 m6 m7 c3 c4 c5 c6 c7 t0 t1 t2 d0 d1 d2 :
      BitVec 32}
    (hi3sp : rI3.sp = sp1) (hi3a1 : rI3.a1 = sp1 + 32#32)
    (hi3t0 : rI3.t0 = l8) (hi3t1 : rI3.t1 = l9) (hi3t2 : rI3.t2 = l10)
    (hi3x26 : rI3.x26 = l11) (hi3x27 : rI3.x27 = c3)
    (hm4 : m2Adc l8 h4 c3 = (m4, c4)) (hm5 : m2Adc l9 h5 c4 = (m5, c5))
    (hm6 : m2Adc l10 h6 c5 = (m6, c6)) (hm7 : m2Adc l11 h7 c6 = (m7, c7))
    (ht0 : m2AddC h8 c7 = (t0, d0)) (ht1 : m2AddC h9 d0 = (t1, d1))
    (ht2 : m2AddC h10 d1 = (t2, d2)) :
    let imF := m2TailImem imI3 sp1 l8 l9 l10 l11 m4 m5 m6 m7 t0 t1 t2
    (∃ rFin : SRegs,
      rFin.sp = sp1 ∧ rFin.t2 = d2 + h11 ∧
      CoreObsIoExec cid (m2TailTrace basePc h2m sp1 h4 h5 h6 h7 h8 h9 h10 h11)
        (fun c im => c = rI3.toCore (BitVec.ofNat 32 (basePc + 354)) ∧ im = imI3)
        (fun c im => c = rFin.toCore (BitVec.ofNat 32 redPc) ∧ im = imF)) ∧
    coreImemLoaded cid imF := by
  have hsp1Al : sp1.toNat % 4 = 0 := hsp1.2.2
  let imM := (((imI3.writeWord ((sp1 + 32#32).extractLsb' 2 10) l8).writeWord
    ((sp1 + 36#32).extractLsb' 2 10) l9).writeWord
    ((sp1 + 40#32).extractLsb' 2 10) l10).writeWord ((sp1 + 44#32).extractLsb' 2 10) l11
  let rM := { rI3 with a2 := 4#32 }
  have hmidI := slBlock4S_exec hc.2.2.2.2.1 (r := rI3) (r' := rM) (im := imI3) (im' := imM)
    (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 (basePc + 354), some (true, sp1 + 32#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 356), some (true, sp1 + 36#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 358), some (true, sp1 + 40#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 360), some (true, sp1 + 44#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 362), none, .pure)]) himI3L
    (by
      simp only [m2MidInitBlock, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, hi3sp,
        show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
        show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
        show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
        show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl]
      exact ⟨frame_stack_addr hsp1 hsp1Fit (i := 8) (by decide),
        frame_stack_addr hsp1 hsp1Fit (i := 9) (by decide),
        frame_stack_addr hsp1 hsp1Fit (i := 10) (by decide),
        frame_stack_addr hsp1 hsp1Fit (i := 11) (by decide), trivial, trivial⟩)
    (by
      dsimp only [m2MidInitBlock, evalSLBlock4S, execMini4S, evalImmOp4, SRegs.get, SRegs.set,
        rM, imM]
      simp only [hi3sp, hi3t0, hi3t1, hi3t2, hi3x26, BitVec.zero_add,
        show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
        show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
        show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
        show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl])
  have heM : slBlockEndPc (basePc + 354) (m2MidInitBlock basePc) = basePc + 364 := by
    simp only [m2MidInitBlock, slBlockEndPc]
  rw [heM] at hmidI
  have hspStep : ∀ i : Nat, i < 19 →
      (sp1 + BitVec.ofNat 32 (4 * i)) + 4#32 = sp1 + BitVec.ofNat 32 (4 * (i + 1)) := by
    intro i hi
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hrmL8 : imM.readWord ((sp1 + 32#32).extractLsb' 2 10) = l8 := by
    simp only [imM]
    rw [frame_write_read_ne hsp1Al hsp1Fit (i := 11) (j := 8) (by decide) (by decide) (by decide),
      frame_write_read_ne hsp1Al hsp1Fit (i := 10) (j := 8) (by decide) (by decide) (by decide),
      frame_write_read_ne hsp1Al hsp1Fit (i := 9) (j := 8) (by decide) (by decide) (by decide),
      WordMem.readWord_writeWord_same]
  have ⟨⟨a5_t4a, hExT4a⟩, himT4aL⟩ := m2Tail4Step_exec hc hfit hev rM imM hmidI.2 (cnt := 4)
    (by decide) rfl
    (by
      show isCoreStackAddr cid rI3.a1; rw [hi3a1]; exact frame_stack_addr hsp1 hsp1Fit (i :=
        8) (by decide))
    l8 h4 m4 c4 (by show imM.readWord (rI3.a1.extractLsb' 2 10) = l8; rw [hi3a1]; exact hrmL8)
    (by show m2Adc l8 h4 rI3.x27 = (m4, c4); rw [hi3x27]; exact hm4)
  have hrMa1 : rM.a1 = sp1 + 32#32 := hi3a1
  rw [hrMa1] at hExT4a himT4aL
  let imT4a := imM.writeWord ((sp1 + 32#32).extractLsb' 2 10) m4
  let rT4a := { rM with a3 := l8, a4 := m4, a5 := a5_t4a, x27 := c4, a1 := sp1 + 36#32, a2 := 3#32 }
  rw [hspStep 8 (by decide)] at hExT4a
  have hrmL9 : imT4a.readWord ((sp1 + 36#32).extractLsb' 2 10) = l9 := by
    simp only [imT4a, imM]
    rw [frame_write_read_ne hsp1Al hsp1Fit (i := 8) (j := 9) (by decide) (by decide) (by decide),
      frame_write_read_ne hsp1Al hsp1Fit (i := 11) (j := 9) (by decide) (by decide) (by decide),
      frame_write_read_ne hsp1Al hsp1Fit (i := 10) (j := 9) (by decide) (by decide) (by decide),
      WordMem.readWord_writeWord_same]
  have ⟨⟨a5_t4b, hExT4b⟩, himT4bL⟩ := m2Tail4Step_exec hc hfit hev rT4a imT4a himT4aL (cnt := 3)
    (by decide) rfl (frame_stack_addr hsp1 hsp1Fit (i := 9) (by decide)) l9 h5 m5 c5 hrmL9 hm5
  dsimp only [rT4a] at hExT4b himT4bL
  let imT4b := imT4a.writeWord ((sp1 + 36#32).extractLsb' 2 10) m5
  let rT4b :=
    { rT4a with
      a3 := l9, a4 := m5, a5 := a5_t4b, x27 := c5, a1 := sp1 + 40#32,
      a2 := 2#32 }
  rw [hspStep 9 (by decide)] at hExT4b
  have hrmL10 : imT4b.readWord ((sp1 + 40#32).extractLsb' 2 10) = l10 := by
    simp only [imT4b, imT4a, imM]
    rw [frame_write_read_ne hsp1Al hsp1Fit (i := 9) (j := 10) (by decide) (by decide) (by decide),
      frame_write_read_ne hsp1Al hsp1Fit (i := 8) (j := 10) (by decide) (by decide) (by decide),
      frame_write_read_ne hsp1Al hsp1Fit (i := 11) (j := 10) (by decide) (by decide) (by decide),
      WordMem.readWord_writeWord_same]
  have ⟨⟨a5_t4c, hExT4c⟩, himT4cL⟩ := m2Tail4Step_exec hc hfit hev rT4b imT4b himT4bL (cnt := 2)
    (by decide) rfl (frame_stack_addr hsp1 hsp1Fit (i := 10) (by decide)) l10 h6 m6 c6 hrmL10 hm6
  dsimp only [rT4b] at hExT4c himT4cL
  let imT4c := imT4b.writeWord ((sp1 + 40#32).extractLsb' 2 10) m6
  let rT4c :=
    { rT4b with
      a3 := l10, a4 := m6, a5 := a5_t4c, x27 := c6, a1 := sp1 + 44#32,
      a2 := 1#32 }
  rw [hspStep 10 (by decide)] at hExT4c
  have hrmL11 : imT4c.readWord ((sp1 + 44#32).extractLsb' 2 10) = l11 := by
    simp only [imT4c, imT4b, imT4a, imM]
    rw [frame_write_read_ne hsp1Al hsp1Fit (i := 10) (j := 11) (by decide) (by decide) (by decide),
      frame_write_read_ne hsp1Al hsp1Fit (i := 9) (j := 11) (by decide) (by decide) (by decide),
      frame_write_read_ne hsp1Al hsp1Fit (i := 8) (j := 11) (by decide) (by decide) (by decide),
      WordMem.readWord_writeWord_same]
  have ⟨⟨a5_t4d, hExT4d⟩, himT4dL⟩ := m2Tail4Step_exec hc hfit hev rT4c imT4c himT4cL (cnt := 1)
    (by decide) rfl (frame_stack_addr hsp1 hsp1Fit (i := 11) (by decide)) l11 h7 m7 c7 hrmL11 hm7
  dsimp only [rT4c] at hExT4d himT4dL
  let imT4d := imT4c.writeWord ((sp1 + 44#32).extractLsb' 2 10) m7
  let rT4d :=
    { rT4c with
      a3 := l11, a4 := m7, a5 := a5_t4d, x27 := c7, a1 := sp1 + 48#32,
      a2 := 0#32 }
  rw [hspStep 11 (by decide)] at hExT4d
  let rT3in := { rT4d with a2 := 3#32 }
  have hli3 := slBlock4S_exec hc.2.2.2.2.2.2.2.1 (r := rT4d) (r' := rT3in) (im := imT4d)
    (im' := imT4d) (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 (basePc + 394), none, .pure)]) himT4dL
    (by simp only [SLBlock4PreS, Mini4PreS, and_self])
    (by
      dsimp only [evalSLBlock4S, execMini4S, evalImmOp4, SRegs.get, SRegs.set, rT3in]
      simp only [BitVec.zero_add, show (3 : Int64).toBitVec.setWidth 32 = 3#32 from rfl])
  have heli3 : slBlockEndPc (basePc + 394) [(basePc + 394, .imm .addi .a2 .x0 3, 2)] =
      basePc + 396 := by
    simp only [slBlockEndPc]
  rw [heli3] at hli3
  have ⟨hExT3a, himT3aL⟩ := m2Tail3Step_exec hc hfit hev rT3in imT4d himT4dL (cnt := 3)
    (by decide) rfl (frame_stack_addr hsp1 hsp1Fit (i := 12) (by decide)) h8 t0 d0 ht0
  dsimp only [rT3in, rT4d] at hExT3a himT3aL
  let imT3a := imT4d.writeWord ((sp1 + 48#32).extractLsb' 2 10) t0
  let rT3a := { rT3in with a3 := t0, x27 := d0, a1 := sp1 + 52#32, a2 := 2#32 }
  rw [hspStep 12 (by decide)] at hExT3a
  have ⟨hExT3b, himT3bL⟩ := m2Tail3Step_exec hc hfit hev rT3a imT3a himT3aL (cnt := 2)
    (by decide) rfl (frame_stack_addr hsp1 hsp1Fit (i := 13) (by decide)) h9 t1 d1 ht1
  dsimp only [rT3a] at hExT3b himT3bL
  let imT3b := imT3a.writeWord ((sp1 + 52#32).extractLsb' 2 10) t1
  let rT3b := { rT3a with a3 := t1, x27 := d1, a1 := sp1 + 56#32, a2 := 1#32 }
  rw [hspStep 13 (by decide)] at hExT3b
  have ⟨hExT3c, himT3cL⟩ := m2Tail3Step_exec hc hfit hev rT3b imT3b himT3bL (cnt := 1)
    (by decide) rfl (frame_stack_addr hsp1 hsp1Fit (i := 14) (by decide)) h10 t2 d2 ht2
  dsimp only [rT3b] at hExT3c himT3cL
  let imF := imT3b.writeWord ((sp1 + 56#32).extractLsb' 2 10) t2
  let rT3c := { rT3b with a3 := t2, x27 := d2, a1 := sp1 + 60#32, a2 := 0#32 }
  rw [hspStep 14 (by decide)] at hExT3c
  let rFin := { rT3c with t2 := d2 + h11 }
  have hpopF := slBlock4S_exec hc.2.2.2.2.2.2.2.2.2.2.1 (r := rT3c) (r' := rFin) (im := imF)
    (im' := imF) (pops := [h11]) (pops' := [])
    (tr := [(BitVec.ofNat 32 (basePc + 412), none, .fifoPop h2m h11)]) himT3cL
    (by simp only [SLBlock4PreS, Mini4PreS]; exact ⟨List.cons_ne_nil _ _, trivial⟩)
    (by
      dsimp only [evalSLBlock4S, execMini4S, SRegs.get, SRegs.set, List.headD_cons,
        List.tail_cons, rFin, rT3c])
  have hepopF : slBlockEndPc (basePc + 412) [(basePc + 412, .addFifoPop .t2 .x27 h2m, 4)] =
      basePc + 416 := by
    simp only [slBlockEndPc]
  rw [hepopF] at hpopF
  have hjal := jal0S_exec hc.2.2.2.2.2.2.2.2.2.2.2 rFin imF himT3cL (tgtPc := redPc) (by
    simpa only [show basePc + 416 - 1600 = redPc by omega] using
      bv32_pc_add_neg (pc := basePc + 416) (k := 1600) (n := 4294965696)
        (by omega) (by omega) (by omega) (by omega) rfl)
  have htail :=
    ((((((((hmidI.1.trans hExT4a).trans hExT4b).trans hExT4c).trans hExT4d).trans hli3.1).trans
      hExT3a).trans hExT3b).trans hExT3c).trans (hpopF.1.trans hjal)
  refine ⟨⟨rFin, hi3sp, rfl, ?_⟩, himT3cL⟩
  dsimp only [m2TailImem]
  simpa only [m2TailTrace, List.append_assoc] using htail

private theorem feMul2_frame_rw {sp1 : BitVec 32} (hsp1Fit : sp1.toNat + 80 ≤ 0x1000)
    (imX : Imem) (i j : Nat) (v : BitVec 32) (hi : i < 20) (hj : j < 20) :
    (imX.writeWord (BitVec.ofNat 10 (sp1.toNat / 4 + i)) v).readWord
      (BitVec.ofNat 10 (sp1.toNat / 4 + j)) =
    if i = j then v else imX.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + j)) := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, WordMem.readWord_writeWord_same]
  · simp only [hij, ↓reduceIte]
    apply WordMem.readWord_writeWord_ne
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : sp1.toNat / 4 + j < 2 ^ 10),
      Nat.mod_eq_of_lt (by omega : sp1.toNat / 4 + i < 2 ^ 10)] at h1
    omega

private theorem feMul2PreRed_iter_exec {cid : CoreId} {basePc : Nat} {m2h h2m : FifoId}
    (hc : FeMul2MasterCert cid basePc m2h h2m) (hfit : basePc + 420 < 2 ^ 32) (hev : basePc % 2 = 0)
    {im₀ : Imem} {sp1 bPtr : BitVec 32} {a b : Fe8}
    (hsp1 : isCoreStackAddr cid sp1) (hsp1Fit : sp1.toNat + 80 ≤ 0x1000)
    (hb : isLocalWordAddr bPtr ∧ bPtr.toNat + 32 ≤ 0x1000)
    (hbR : ∀ (imX : Imem) (j : Nat), j < 8 →
      imemAgreeOutside im₀ imX (sp1.toNat / 4) (sp1.toNat / 4 + 20) →
      imX.readWord ((bPtr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) = fe8Limb b j)
    (k : Nat) (hk : k < 4) (r : SRegs) (im : Imem)
    (w0 w1 w2 w3 ba bb oa ob u1a u2a u3a u4a u1b u2b u3b u4b : BitVec 32)
    (hOptA hOptB : Option (BitVec 32))
    (himL : coreImemLoaded cid im)
    (himA : imemAgreeOutside im₀ im (sp1.toNat / 4) (sp1.toNat / 4 + 20))
    (hrsp : r.sp = sp1) (hs0 : r.s0 = a.l0) (hs1 : r.s1 = a.l1)
    (hgp : r.gp = a.l2) (htp : r.tp = a.l3)
    (hra1 : r.a1 = sp1 + BitVec.ofNat 32 (8 * k))
    (hra2 : r.a2 = bPtr + BitVec.ofNat 32 (8 * k))
    (ht0 : r.t0 = w0) (ht1 : r.t1 = w1) (ht2 : r.t2 = w2) (hx26 : r.x26 = w3)
    (hba : ba = fe8Limb b (2 * k)) (hbb : bb = fe8Limb b (2 * k + 1))
    (hstA : hStep4 a.l0 a.l1 a.l2 a.l3 ba w0 w1 w2 w3 = (oa, u1a, u2a, u3a, u4a))
    (hstB : hStep4 a.l0 a.l1 a.l2 a.l3 bb u1a u2a u3a u4a = (ob, u1b, u2b, u3b, u4b))
    (hph : match hOptA with
      | none => r.x27 = 0xffffffff#32 ∧ hOptB = none
      | some _ => r.x27.toNat ≤ 1 ∧ (∃ hB, hOptB = some hB)) :
    let wA := m2StepWord oa r.x27 hOptA
    let x27A := m2StepCarry oa r.x27 hOptA
    let wB := m2StepWord ob x27A hOptB
    let x27B := m2StepCarry ob x27A hOptB
    let x27F := if decide (k = 1) then 0#32 else x27B
    let im2 := (im.writeWord ((sp1 + BitVec.ofNat 32 (8 * k)).extractLsb' 2 10) wA).writeWord
      ((sp1 + BitVec.ofNat 32 (8 * k + 4)).extractLsb' 2 10) wB
    (∃ r' : SRegs,
      CoreObsIoExec cid
        (m2StepTrace (basePc + 52) m2h h2m (bPtr + BitVec.ofNat 32 (8 * k))
          (sp1 + BitVec.ofNat 32 (8 * k)) ba hOptA ++
         m2StepTrace (basePc + 184) m2h h2m (bPtr + BitVec.ofNat 32 (8 * k + 4))
          (sp1 + BitVec.ofNat 32 (8 * k + 4)) bb hOptB ++
         m2RotTrace basePc (decide (k = 1)))
        (fun c1 imA => c1 = r.toCore (BitVec.ofNat 32 (basePc + 52)) ∧ imA = im)
        (fun c1 imA =>
          c1 = r'.toCore (BitVec.ofNat 32 (if decide (k < 3) then basePc + 52 else basePc + 354)) ∧
          imA = im2) ∧
      r'.sp = sp1 ∧ r'.s0 = a.l0 ∧ r'.s1 = a.l1 ∧ r'.gp = a.l2 ∧ r'.tp = a.l3 ∧
      r'.a1 = sp1 + BitVec.ofNat 32 (8 * (k + 1)) ∧ r'.a2 = bPtr + BitVec.ofNat 32 (8 * (k + 1)) ∧
      r'.t0 = u1b ∧ r'.t1 = u2b ∧ r'.t2 = u3b ∧ r'.x26 = u4b ∧ r'.x27 = x27F) ∧
    coreImemLoaded cid im2 ∧ imemAgreeOutside im₀ im2 (sp1.toNat / 4) (sp1.toNat / 4 + 20) := by
  dsimp only
  have hsp1Al : sp1.toNat % 4 = 0 := hsp1.2.2
  have h8k4 : ∀ p : BitVec 32,
      (p + BitVec.ofNat 32 (8 * k)) + 4#32 = p + BitVec.ofNat 32 (8 * k + 4) := fun p => by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have h8k8 : ∀ p : BitVec 32,
      (p + BitVec.ofNat 32 (8 * k)) + 8#32 = p + BitVec.ofNat 32 (8 * (k + 1)) := fun p => by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hphA : m2PhaseOk hOptA r.x27 := by
    cases hOptA with
    | none => exact hph.1
    | some _ => exact hph.1
  have hsA := m2Step1_exec hc.2.1 (by omega) (by omega) r im ba oa u1a u2a u3a u4a hOptA himL
    (by
      rw [hra2, show 8 * k = 4 * (2 * k) by omega]
      exact isLocalWordAddr_off hb.1 (k := 2 * k) (by omega))
    (by
      rw [hra1, show 8 * k = 4 * (2 * k) by omega]
      exact frame_stack_addr hsp1 hsp1Fit (i := 2 * k) (by omega))
    (by
      rw [hra2, show 8 * k = 4 * (2 * k) by omega, hba]
      exact hbR im (2 * k) (by omega) himA)
    (by rw [hs0, hs1, hgp, htp, ht0, ht1, ht2, hx26]; exact hstA) hphA
  obtain ⟨⟨ra1, a3_1, a4_1, a5_1, hExA⟩, him1L⟩ := hsA
  rw [hra1, hra2] at hExA
  rw [hra1] at him1L
  let wA := m2StepWord oa r.x27 hOptA
  let x27A := m2StepCarry oa r.x27 hOptA
  let im1 := im.writeWord ((sp1 + BitVec.ofNat 32 (8 * k)).extractLsb' 2 10) wA
  have him1A : imemAgreeOutside im₀ im1 (sp1.toNat / 4) (sp1.toNat / 4 + 20) := by
    simpa only [im1, show 8 * k = 4 * (2 * k) by omega] using
      frame_write_agreeOutside hsp1Al hsp1Fit (i := 2 * k) (by omega) himA
  let rA : SRegs := { r with
    ra := ra1, a0 := ba, a1 := sp1 + BitVec.ofNat 32 (8 * k), a2 := bPtr + BitVec.ofNat 32 (8 * k),
    a3 := a3_1, a4 := a4_1, a5 := a5_1,
    t0 := u4a, t1 := u1a, t2 := u2a, x26 := u3a, x27 := x27A }
  have hphB : m2PhaseOk hOptB rA.x27 := by
    cases hOptA with
    | none =>
      cases hOptB with
      | none => exact hph.1
      | some _ => cases hph.2
    | some hA =>
      cases hOptB with
      | none =>
        rcases hph.2 with ⟨_, hne⟩
        cases hne
      | some _ => exact (m2Adc_arith oa hA r.x27 hph.1).2
  have hsB := m2Step2_exec hc.2.2.1 (by omega) (by omega) rA im1 bb ob u1b u2b u3b u4b hOptB him1L
    (by
      show isLocalWordAddr ((bPtr + BitVec.ofNat 32 (8 * k)) + 4#32)
      rw [h8k4, show 8 * k + 4 = 4 * (2 * k + 1) by omega]
      exact isLocalWordAddr_off hb.1 (k := 2 * k + 1) (by omega))
    (by
      show isCoreStackAddr cid ((sp1 + BitVec.ofNat 32 (8 * k)) + 4#32)
      rw [h8k4, show 8 * k + 4 = 4 * (2 * k + 1) by omega]
      exact frame_stack_addr hsp1 hsp1Fit (i := 2 * k + 1) (by omega))
    (by
      show im1.readWord (((bPtr + BitVec.ofNat 32 (8 * k)) + 4#32).extractLsb' 2 10) = bb
      rw [h8k4, show 8 * k + 4 = 4 * (2 * k + 1) by omega, hbb]
      exact hbR im1 (2 * k + 1) (by omega) him1A)
    (by
      show hStep4 r.s0 r.s1 r.gp r.tp bb u1a u2a u3a u4a = _
      rw [hs0, hs1, hgp, htp]
      exact hstB) hphB
  obtain ⟨⟨ra2, a3_2, a4_2, a5_2, hExB⟩, him2L⟩ := hsB
  have hrAa1 : rA.a1 + 4#32 = sp1 + BitVec.ofNat 32 (8 * k + 4) := h8k4 sp1
  have hrAa2 : rA.a2 + 4#32 = bPtr + BitVec.ofNat 32 (8 * k + 4) := h8k4 bPtr
  rw [hrAa1, hrAa2] at hExB
  rw [hrAa1] at him2L
  let wB := m2StepWord ob x27A hOptB
  let x27B := m2StepCarry ob x27A hOptB
  let im2 := im1.writeWord ((sp1 + BitVec.ofNat 32 (8 * k + 4)).extractLsb' 2 10) wB
  have him2A : imemAgreeOutside im₀ im2 (sp1.toNat / 4) (sp1.toNat / 4 + 20) := by
    simpa only [im2, show 8 * k + 4 = 4 * (2 * k + 1) by omega] using
      frame_write_agreeOutside hsp1Al hsp1Fit (i := 2 * k + 1) (by omega) him1A
  let rB : SRegs := { rA with
    ra := ra2, a0 := bb, a3 := a3_2, a4 := a4_2, a5 := a5_2,
    t1 := u4b, t2 := u1b, x26 := u2b, t0 := u3b, x27 := x27B }
  have hrot := m2Rot_exec hc hfit hev rB im2 him2L hk
    (by show sp1 + BitVec.ofNat 32 (8 * k) = r.sp + _; rw [hrsp])
  have h12 : basePc + 52 + 132 = basePc + 184 := by omega
  have h23 : basePc + 184 + 132 = basePc + 316 := by omega
  rw [h12] at hExA
  rw [h23] at hExB
  have hcomb := (hExA.trans hExB).trans hrot
  refine ⟨⟨{ rB with t0 := rB.t2, t2 := rB.t0, t1 := rB.x26, x26 := rB.t1,
                     a2 := rB.a2 + 8#32, a1 := rB.a1 + 8#32,
                     a3 := BitVec.ofNat 32 (8 * k + 8) - 32#32,
                     x27 := if decide (k = 1) then 0#32 else x27B },
    hcomb, hrsp, hs0, hs1, hgp, htp,
    h8k8 sp1, h8k8 bPtr,
    rfl, rfl, rfl, rfl, rfl⟩, him2L, him2A⟩

/-- Pre-reduction execution of `fe_mul2` from `basePc` to `redPc` (`basePc + 416 - 1600`). -/
theorem feMul2PreRed_exec {cid : CoreId} {basePc redPc : Nat} {m2h h2m : FifoId}
    (hc : FeMul2MasterCert cid basePc m2h h2m)
    (hfit : basePc + 420 < 2 ^ 32) (hev : basePc % 2 = 0)
    (hred : redPc + 1600 = basePc + 416)
    {c₀ : BioCoreState} {im₀ : Imem} {sp0 outPtr aPtr bPtr ra : BitVec 32}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc)
    (hspReg : c₀.regs.get .sp = sp0) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = aPtr) (ha2 : c₀.regs.get .a2 = bPtr)
    (hspGe : 80 ≤ sp0.toNat) (hspLe : sp0.toNat ≤ 0x1000)
    (hsp1 : isCoreStackAddr cid (sp0 - 80#32))
    (ha : isLocalWordAddr aPtr ∧ aPtr.toNat + 32 ≤ 0x1000)
    (hb : isLocalWordAddr bPtr ∧ bPtr.toNat + 32 ≤ 0x1000)
    (haDisj : aPtr.toNat / 4 + 8 ≤ (sp0 - 80#32).toNat / 4 ∨ (sp0 - 80#32).toNat / 4 +
      20 ≤ aPtr.toNat / 4)
    (hbDisj : bPtr.toNat / 4 + 8 ≤ (sp0 - 80#32).toNat / 4 ∨ (sp0 - 80#32).toNat / 4 +
      20 ≤ bPtr.toNat / 4)
    (H : List (BitVec 32)) (hHlen : H.length = 12) :
    let a := imemReadFe8 im₀ aPtr
    let b := imemReadFe8 im₀ bPtr
    let L := mul2HelperWords a.l0 a.l1 a.l2 a.l3 [b.l0, b.l1, b.l2, b.l3, b.l4, b.l5, b.l6, b.l7]
    let T := m2Combine16 L H
    let sp1 := sp0 - 80#32
    CoreObsIoExec cid (feMul2PreRedTrace basePc m2h h2m sp0 aPtr bPtr a b H)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 redPc ∧ c'.regs.get .sp = sp1 ∧ c'.regs.get .t2 = T.hi.l7 ∧
        imemReadFe8 im' sp1 = T.lo ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = T.hi.l0 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = T.hi.l1 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 40#32).toNat / 4)) = T.hi.l2 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 44#32).toNat / 4)) = T.hi.l3 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 48#32).toNat / 4)) = T.hi.l4 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 52#32).toNat / 4)) = T.hi.l5 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 56#32).toNat / 4)) = T.hi.l6 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 64#32).toNat / 4)) = ra ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 68#32).toNat / 4)) = outPtr ∧
        imemAgreeOutside im₀ im' (sp1.toNat / 4) (sp1.toNat / 4 + 20)) := by
  dsimp only
  let a := imemReadFe8 im₀ aPtr
  let b := imemReadFe8 im₀ bPtr
  let sp1 := sp0 - 80#32
  have hsp1ToNat : sp1.toNat = sp0.toNat - 80 := by
    rw [show sp1 = sp0 - 80#32 from rfl, BitVec.toNat_sub]
    have : (80#32 : BitVec 32).toNat = 80 := rfl
    omega
  have hsp1Fit : sp1.toNat + 80 ≤ 0x1000 := by omega
  have hsp1Al : sp1.toNat % 4 = 0 := hsp1.2.2
  have hsp1Add : ∀ k : Nat,
    k < 20 → (sp1 + BitVec.ofNat 32 (4 * k)).toNat / 4 = sp1.toNat / 4 + k := by
    intro k hk; rw [bv32_add_const_toNat (by omega)]; omega
  -- Unpack H into 12 explicit words
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hHlist⟩ :
      ∃ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11,
        H = [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] := by
    rcases H with _ | ⟨h0,
      _ | ⟨h1, _ | ⟨h2, _ | ⟨h3,
        _ | ⟨h4, _ | ⟨h5, _ | ⟨h6,
          _ | ⟨h7, _ | ⟨h8, _ | ⟨h9, _ | ⟨h10, _ | ⟨h11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      first | exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
        rfl⟩ | (simp only [List.length_nil, List.length_cons] at hHlen; omega)
  subst hHlist
  -- Name the 8 hStep4 states of L = mul2HelperWords a.l0..a.l3 b[0..7]
  obtain ⟨l0, u01, u02, u03, u04, hp0⟩ : ∃ o u1 u2 u3 u4,
    hStep4 a.l0 a.l1 a.l2 a.l3 b.l0 0#32 0#32 0#32 0#32 = (o, u1, u2, u3, u4) := ⟨_, _, _, _, _,
      rfl⟩
  obtain ⟨l1, u11, u12, u13, u14, hp1⟩ : ∃ o u1 u2 u3 u4,
    hStep4 a.l0 a.l1 a.l2 a.l3 b.l1 u01 u02 u03 u04 = (o, u1, u2, u3, u4) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨l2, u21, u22, u23, u24, hp2⟩ : ∃ o u1 u2 u3 u4,
    hStep4 a.l0 a.l1 a.l2 a.l3 b.l2 u11 u12 u13 u14 = (o, u1, u2, u3, u4) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨l3, u31, u32, u33, u34, hp3⟩ : ∃ o u1 u2 u3 u4,
    hStep4 a.l0 a.l1 a.l2 a.l3 b.l3 u21 u22 u23 u24 = (o, u1, u2, u3, u4) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨l4, u41, u42, u43, u44, hp4⟩ : ∃ o u1 u2 u3 u4,
    hStep4 a.l0 a.l1 a.l2 a.l3 b.l4 u31 u32 u33 u34 = (o, u1, u2, u3, u4) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨l5, u51, u52, u53, u54, hp5⟩ : ∃ o u1 u2 u3 u4,
    hStep4 a.l0 a.l1 a.l2 a.l3 b.l5 u41 u42 u43 u44 = (o, u1, u2, u3, u4) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨l6, u61, u62, u63, u64, hp6⟩ : ∃ o u1 u2 u3 u4,
    hStep4 a.l0 a.l1 a.l2 a.l3 b.l6 u51 u52 u53 u54 = (o, u1, u2, u3, u4) := ⟨_, _, _, _, _, rfl⟩
  obtain ⟨l7, l8, l9, l10, l11, hp7⟩ : ∃ o u1 u2 u3 u4,
    hStep4 a.l0 a.l1 a.l2 a.l3 b.l7 u61 u62 u63 u64 = (o, u1, u2, u3, u4) := ⟨_, _, _, _, _, rfl⟩
  have hLlist : mul2HelperWords a.l0 a.l1 a.l2 a.l3 [b.l0, b.l1, b.l2, b.l3, b.l4, b.l5, b.l6,
    b.l7] =
      [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] := by
    unfold mul2HelperWords
    have hs : ∀ (x0 x1 x2 x3 bb o u0 u1 u2 u3 : BitVec 32) (rs : List (BitVec 32)),
        hStep4 a.l0 a.l1 a.l2 a.l3 bb x0 x1 x2 x3 = (o, u0, u1, u2, u3) →
        mul2HelperLoop a.l0 a.l1 a.l2 a.l3 x0 x1 x2 x3 (bb :: rs) =
        o :: mul2HelperLoop a.l0 a.l1 a.l2 a.l3 u0 u1 u2 u3 rs := by
      intro x0 x1 x2 x3 bb o u0 u1 u2 u3 rs h; unfold mul2HelperLoop; rw [h]; cases rs <;> rfl
    rw [hs _ _ _ _ _ _ _ _ _ _ _ hp0, hs _ _ _ _ _ _ _ _ _ _ _ hp1, hs _ _ _ _ _ _ _ _ _ _ _ hp2,
        hs _ _ _ _ _ _ _ _ _ _ _ hp3, hs _ _ _ _ _ _ _ _ _ _ _ hp4, hs _ _ _ _ _ _ _ _ _ _ _ hp5,
        hs _ _ _ _ _ _ _ _ _ _ _ hp6, hs _ _ _ _ _ _ _ _ _ _ _ hp7]
    rfl
  -- Name the ripple-add outputs & carries
  obtain ⟨m0, c0, hm0⟩ : ∃ w c, m2Adc l4 h0 0#32 = (w, c) := ⟨_, _, rfl⟩
  obtain ⟨m1, c1, hm1⟩ : ∃ w c, m2Adc l5 h1 c0 = (w, c) := ⟨_, _, rfl⟩
  obtain ⟨m2, c2, hm2⟩ : ∃ w c, m2Adc l6 h2 c1 = (w, c) := ⟨_, _, rfl⟩
  obtain ⟨m3, c3, hm3⟩ : ∃ w c, m2Adc l7 h3 c2 = (w, c) := ⟨_, _, rfl⟩
  obtain ⟨m4, c4, hm4⟩ : ∃ w c, m2Adc l8 h4 c3 = (w, c) := ⟨_, _, rfl⟩
  obtain ⟨m5, c5, hm5⟩ : ∃ w c, m2Adc l9 h5 c4 = (w, c) := ⟨_, _, rfl⟩
  obtain ⟨m6, c6, hm6⟩ : ∃ w c, m2Adc l10 h6 c5 = (w, c) := ⟨_, _, rfl⟩
  obtain ⟨m7, c7, hm7⟩ : ∃ w c, m2Adc l11 h7 c6 = (w, c) := ⟨_, _, rfl⟩
  obtain ⟨t0, d0, ht0⟩ : ∃ w c, m2AddC h8 c7 = (w, c) := ⟨_, _, rfl⟩
  obtain ⟨t1, d1, ht1⟩ : ∃ w c, m2AddC h9 d0 = (w, c) := ⟨_, _, rfl⟩
  obtain ⟨t2, d2, ht2⟩ : ∃ w c, m2AddC h10 d1 = (w, c) := ⟨_, _, rfl⟩
  have hc0Le : c0.toNat ≤ 1 := by
    have := (m2Adc_arith l4 h0 0#32 (by decide)).2; rw [hm0] at this; exact this
  have hc1Le : c1.toNat ≤ 1 := by
    have := (m2Adc_arith l5 h1 c0 hc0Le).2; rw [hm1] at this; exact this
  have hc2Le : c2.toNat ≤ 1 := by
    have := (m2Adc_arith l6 h2 c1 hc1Le).2; rw [hm2] at this; exact this
  have hc3Le : c3.toNat ≤ 1 := by
    have := (m2Adc_arith l7 h3 c2 hc2Le).2; rw [hm3] at this; exact this
  -- Rewrite m2Combine16 directly in terms of these 16 words!
  have hCombEq : m2Combine16 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11]
      [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] =
      Fe16.mk (Fe8.mk l0 l1 l2 l3 m0 m1 m2 m3) (Fe8.mk m4 m5 m6 m7 t0 t1 t2 (d2 + h11)) := by
    unfold m2Combine16
    dsimp only [List.drop, List.take]
    simp only [m2AdcList, m2AddCList, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, ht0, ht1, ht2,
      List.getD_cons_zero, List.getD_cons_succ]
  -- Initial SRegs & Prologue (basePc .. basePc + 52)
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore (BitVec.ofNat 32 basePc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp0' : r₀.sp = sp0 := hspReg; have hra' : r₀.ra = ra := hra
  have ha0' : r₀.a0 = outPtr := ha0; have ha1' : r₀.a1 = aPtr := ha1
  have ha2' : r₀.a2 = bPtr := ha2
  let imP := (im₀.writeWord ((sp1 + 64#32).extractLsb' 2 10) ra).writeWord ((sp1 +
    68#32).extractLsb' 2 10) outPtr
  have himPAgr : imemAgreeOutside im₀ imP (sp1.toNat / 4) (sp1.toNat / 4 + 20) :=
    frame_write_agreeOutside hsp1Al hsp1Fit (i := 17) (by decide)
      (frame_write_agreeOutside hsp1Al hsp1Fit (i := 16) (by decide) (imemAgreeOutside_refl _ _ _))
  have haR : ∀ (imX : Imem) (j : Nat) (hj : j < 8),
      imemAgreeOutside im₀ imX (sp1.toNat / 4) (sp1.toNat / 4 + 20) →
      imX.readWord ((aPtr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) = fe8Limb a j :=
        fun imX j hj hagr => by
    rw [frame_read_disj ha.1.2 ha.2 hj haDisj hagr]; exact fe8Limb_read im₀ ha.1.2 ha.2 hj
  have hbR : ∀ (imX : Imem) (j : Nat) (hj : j < 8),
      imemAgreeOutside im₀ imX (sp1.toNat / 4) (sp1.toNat / 4 + 20) →
      imX.readWord ((bPtr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) = fe8Limb b j :=
        fun imX j hj hagr => by
    rw [frame_read_disj hb.1.2 hb.2 hj hbDisj hagr]; exact fe8Limb_read im₀ hb.1.2 hb.2 hj
  let rP0 := { r₀ with sp := sp1 }
  let rP1 := { rP0 with a3 := a.l7 }
  let rP2 := { rP1 with
    s0 := a.l0, s1 := a.l1, gp := a.l2, tp := a.l3,
    t0 := 0#32, t1 := 0#32, t2 := 0#32, x26 := 0#32, x27 := 0xffffffff#32, a1 := sp1 }
  have hpro1a := slBlock4S_exec hc.1.1 (r := r₀) (r' := rP0) (im := im₀) (im' := imP)
    (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 basePc, none, .pure),
            (BitVec.ofNat 32 (basePc + 2), some (true, sp1 + 64#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 4), some (true, sp1 + 68#32, 4), .pure)]) hload
    (by
      simp only [m2ProBlock1a, SLBlock4PreS, Mini4PreS, execMini4S, evalImmOp4, SRegs.get,
        SRegs.set,
        hsp0', sp_sub_80_eq,
        show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
        show (68 : Int64).toBitVec.setWidth 32 = 68#32 from rfl]
      exact ⟨trivial, frame_stack_addr hsp1 hsp1Fit (i := 16) (by decide),
        frame_stack_addr hsp1 hsp1Fit (i := 17) (by decide), trivial⟩)
    (by
      dsimp only [m2ProBlock1a, evalSLBlock4S, execMini4S, evalImmOp4, SRegs.get, SRegs.set, rP0,
        imP]
      simp only [hsp0', hra', ha0', sp_sub_80_eq,
        show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
        show (68 : Int64).toBitVec.setWidth 32 = 68#32 from rfl]
      rw [← hra', ← ha0'])
  have hpro1b := slBlock4S_exec hc.1.2.1 (r := rP0) (r' := rP1) (im := imP) (im' := imP)
    (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 (basePc + 6), some (false, aPtr + 16#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 8), none, .fifoPush m2h a.l4),
            (BitVec.ofNat 32 (basePc + 10), some (false, aPtr + 20#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 12), none, .fifoPush m2h a.l5),
            (BitVec.ofNat 32 (basePc + 14), some (false, aPtr + 24#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 16), none, .fifoPush m2h a.l6),
            (BitVec.ofNat 32 (basePc + 18), some (false, aPtr + 28#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 20), none, .fifoPush m2h a.l7)]) hpro1a.2
    (by
      simp only [m2ProBlock1b, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set, rP0, ha1',
        show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
        show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
        show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
        show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl]
      exact ⟨isLocalWordAddr_off ha.1 (k := 4) (by omega), trivial,
        isLocalWordAddr_off ha.1 (k := 5) (by omega), trivial,
        isLocalWordAddr_off ha.1 (k := 6) (by omega), trivial,
        isLocalWordAddr_off ha.1 (k := 7) (by omega), trivial, trivial⟩)
    (by
      have ha4 : imP.readWord ((aPtr + 16#32).extractLsb' 2 10) = a.l4 :=
        haR imP 4 (by decide) himPAgr
      have ha5 : imP.readWord ((aPtr + 20#32).extractLsb' 2 10) = a.l5 :=
        haR imP 5 (by decide) himPAgr
      have ha6 : imP.readWord ((aPtr + 24#32).extractLsb' 2 10) = a.l6 :=
        haR imP 6 (by decide) himPAgr
      have ha7 : imP.readWord ((aPtr + 28#32).extractLsb' 2 10) = a.l7 :=
        haR imP 7 (by decide) himPAgr
      dsimp only [m2ProBlock1b, evalSLBlock4S, execMini4S, SRegs.get, SRegs.set, rP1, rP0]
      simp only [ha1', show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
        show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
        show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
        show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl, ha4, ha5, ha6, ha7])
  have hpro2 := slBlock4S_exec hc.1.2.2 (r := rP1) (r' := rP2) (im := imP) (im' := imP)
    (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 (basePc + 22), some (false, aPtr, 4), .pure),
            (BitVec.ofNat 32 (basePc + 26), some (false, aPtr + 4#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 30), some (false, aPtr + 8#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 34), some (false, aPtr + 12#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 38), none, .pure),
            (BitVec.ofNat 32 (basePc + 40), none, .pure),
            (BitVec.ofNat 32 (basePc + 42), none, .pure),
            (BitVec.ofNat 32 (basePc + 44), none, .pure),
            (BitVec.ofNat 32 (basePc + 46), none, .pure),
            (BitVec.ofNat 32 (basePc + 48), none, .pure),
            (BitVec.ofNat 32 (basePc + 50), none, .pure)]) hpro1b.2
    (by
      simp only [m2ProBlock2, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set, rP1, rP0,
        ha1',
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
        show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl]
      exact ⟨ha.1, isLocalWordAddr_off ha.1 (k := 1) (by omega),
        isLocalWordAddr_off ha.1 (k := 2) (by omega), isLocalWordAddr_off ha.1 (k := 3) (by omega),
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    (by
      have ha0r : imP.readWord (aPtr.extractLsb' 2 10) = a.l0 := by
        simpa only [Nat.mul_zero, BitVec.add_zero, fe8Limb] using haR imP 0 (by decide) himPAgr
      have ha1r : imP.readWord ((aPtr + 4#32).extractLsb' 2 10) = a.l1 :=
        haR imP 1 (by decide) himPAgr
      have ha2r : imP.readWord ((aPtr + 8#32).extractLsb' 2 10) = a.l2 :=
        haR imP 2 (by decide) himPAgr
      have ha3r : imP.readWord ((aPtr + 12#32).extractLsb' 2 10) = a.l3 :=
        haR imP 3 (by decide) himPAgr
      dsimp only [m2ProBlock2, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4, SRegs.get,
        SRegs.set, rP2, rP1, rP0]
      simp only [ha1', show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
        show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
        show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
        BitVec.add_zero, BitVec.zero_add, ha0r, ha1r, ha2r, ha3r])
  have heP1a : slBlockEndPc basePc (m2ProBlock1a basePc) = basePc + 6 := by
    simp only [m2ProBlock1a, slBlockEndPc]
  have heP1b : slBlockEndPc (basePc + 6) (m2ProBlock1b basePc m2h) = basePc + 22 := by
    simp only [m2ProBlock1b, slBlockEndPc]
  have heP2 : slBlockEndPc (basePc + 22) (m2ProBlock2 basePc) = basePc + 52 := by
    simp only [m2ProBlock2, slBlockEndPc]
  rw [heP1a] at hpro1a; rw [heP1b] at hpro1b; rw [heP2] at hpro2
  -- Helper to execute one full 2x-unrolled iteration k ∈ {0, 1, 2, 3}
  have hIter := feMul2PreRed_iter_exec hc hfit hev (im₀ := im₀) (sp1 := sp1) (a := a)
    hsp1 hsp1Fit hb hbR
  -- Execute the 4 iterations k = 0, 1, 2, 3
  have hbL0 : b.l0 = fe8Limb b 0 := rfl; have hbL1 : b.l1 = fe8Limb b 1 := rfl
  have hbL2 : b.l2 = fe8Limb b 2 := rfl; have hbL3 : b.l3 = fe8Limb b 3 := rfl
  have hbL4 : b.l4 = fe8Limb b 4 := rfl; have hbL5 : b.l5 = fe8Limb b 5 := rfl
  have hbL6 : b.l6 = fe8Limb b 6 := rfl; have hbL7 : b.l7 = fe8Limb b 7 := rfl
  have ⟨⟨rI0, hExI0, hi0sp, hi0s0, hi0s1, hi0gp, hi0tp, hi0a1, hi0a2, hi0t0, hi0t1, hi0t2, hi0x26,
    hi0x27⟩, himI0L, himI0A⟩ :=
    hIter 0 (by decide) rP2 imP 0#32 0#32 0#32 0#32 b.l0 b.l1 l0 l1 u01 u02 u03 u04 u11 u12 u13 u14
      none none
      hpro2.2 himPAgr rfl rfl rfl rfl rfl (by simp only [rP2, Nat.mul_zero, BitVec.add_zero])
      (by
        simp only [rP2, rP1, rP0, ha2', Nat.mul_zero,
          BitVec.add_zero]) rfl rfl rfl rfl hbL0 hbL1 hp0 hp1 ⟨rfl, rfl⟩
  dsimp only [m2StepWord, m2StepCarry] at hExI0 hi0x27 himI0L himI0A
  let imI0 := (imP.writeWord (sp1.extractLsb' 2 10) l0).writeWord ((sp1 + 4#32).extractLsb' 2 10) l1
  simp only [Nat.mul_zero, BitVec.add_zero, Nat.zero_add, show decide (0 = 1) = false from rfl,
    show decide (0 < 3) = true from rfl, ↓reduceIte,
      Bool.false_eq_true] at hExI0 hi0x27 himI0L himI0A
  have ⟨⟨rI1, hExI1, hi1sp, hi1s0, hi1s1, hi1gp, hi1tp, hi1a1, hi1a2, hi1t0, hi1t1, hi1t2, hi1x26,
    hi1x27⟩, himI1L, himI1A⟩ :=
    hIter 1 (by decide) rI0 imI0 u11 u12 u13 u14 b.l2 b.l3 l2 l3 u21 u22 u23 u24 u31 u32 u33 u34
      none none
      himI0L himI0A hi0sp hi0s0 hi0s1 hi0gp hi0tp hi0a1 hi0a2 hi0t0 hi0t1 hi0t2 hi0x26 hbL2 hbL3 hp2
        hp3 ⟨hi0x27, rfl⟩
  dsimp only [m2StepWord, m2StepCarry] at hExI1 hi1x27 himI1L himI1A
  let imI1 := (imI0.writeWord ((sp1 + 8#32).extractLsb' 2 10) l2).writeWord ((sp1 +
    12#32).extractLsb' 2 10) l3
  simp only [decide_true, show decide (1 < 3) = true from rfl,
    ↓reduceIte] at hExI1 hi1x27 himI1L himI1A
  have ⟨⟨rI2, hExI2, hi2sp, hi2s0, hi2s1, hi2gp, hi2tp, hi2a1, hi2a2, hi2t0, hi2t1, hi2t2, hi2x26,
    hi2x27⟩, himI2L, himI2A⟩ :=
    hIter 2 (by decide) rI1 imI1 u31 u32 u33 u34 b.l4 b.l5 l4 l5 u41 u42 u43 u44 u51 u52 u53 u54
      (some h0) (some h1)
      himI1L himI1A hi1sp hi1s0 hi1s1 hi1gp hi1tp hi1a1 hi1a2 hi1t0 hi1t1 hi1t2 hi1x26 hbL4 hbL5 hp4
        hp5
      ⟨by rw [hi1x27]; decide, ⟨h1, rfl⟩⟩
  dsimp only [m2StepWord, m2StepCarry] at hExI2 hi2x27 himI2L himI2A
  rw [hi1x27, hm0] at hExI2 hi2x27 himI2L himI2A
  dsimp only at hExI2 hi2x27 himI2L himI2A
  rw [hm1] at hExI2 hi2x27 himI2L himI2A
  dsimp only at hExI2 hi2x27 himI2L himI2A
  let imI2 := (imI1.writeWord ((sp1 + 16#32).extractLsb' 2 10) m0).writeWord ((sp1 +
    20#32).extractLsb' 2 10) m1
  simp only [show decide (2 = 1) = false from rfl, show decide (2 < 3) = true from rfl, ↓reduceIte,
    Bool.false_eq_true] at hExI2 hi2x27 himI2L himI2A
  have ⟨⟨rI3, hExI3, hi3sp, _, _, _, _, hi3a1, _, hi3t0, hi3t1, hi3t2, hi3x26, hi3x27⟩, himI3L,
    himI3A⟩ :=
    hIter 3 (by decide) rI2 imI2 u51 u52 u53 u54 b.l6 b.l7 l6 l7 u61 u62 u63 u64 l8 l9 l10 l11
      (some h2) (some h3)
      himI2L himI2A hi2sp hi2s0 hi2s1 hi2gp hi2tp hi2a1 hi2a2 hi2t0 hi2t1 hi2t2 hi2x26 hbL6 hbL7 hp6
        hp7
      ⟨by rw [hi2x27]; exact hc1Le, ⟨h3, rfl⟩⟩
  dsimp only [m2StepWord, m2StepCarry] at hExI3 hi3x27 himI3L himI3A
  rw [hi2x27, hm2] at hExI3 hi3x27 himI3L himI3A
  dsimp only at hExI3 hi3x27 himI3L himI3A
  rw [hm3] at hExI3 hi3x27 himI3L himI3A
  dsimp only at hExI3 hi3x27 himI3L himI3A
  let imI3 := (imI2.writeWord ((sp1 + 24#32).extractLsb' 2 10) m2).writeWord ((sp1 +
    28#32).extractLsb' 2 10) m3
  simp only [show decide (3 = 1) = false from rfl, show decide (3 < 3) = false from rfl, ↓reduceIte,
    Bool.false_eq_true] at hExI3 hi3x27 himI3L himI3A
  -- Mid init + Tail4 + Tail3 + final pop + jal (via feMul2PreRed_tail_exec)
  have ⟨⟨rFin, hrFinSp, hrFinT2, hTailEx⟩, himT3cL⟩ := feMul2PreRed_tail_exec hc hfit hev hred
    (h11 := h11) hsp1 hsp1Fit himI3L hi3sp hi3a1 hi3t0 hi3t1 hi3t2 hi3x26 hi3x27
    hm4 hm5 hm6 hm7 ht0 ht1 ht2
  let imF := m2TailImem imI3 sp1 l8 l9 l10 l11 m4 m5 m6 m7 t0 t1 t2
  -- Chain all steps together!
  have hall :=
    ((((((hpro1a.1.trans hpro1b.1).trans hpro2.1).trans hExI0).trans hExI1).trans
      hExI2).trans hExI3).trans hTailEx
  -- Frame agreement outside [sp1/4, sp1/4 + 20)
  have himMA : imemAgreeOutside im₀
      ((((imI3.writeWord ((sp1 + 32#32).extractLsb' 2 10) l8).writeWord
        ((sp1 + 36#32).extractLsb' 2 10) l9).writeWord
        ((sp1 + 40#32).extractLsb' 2 10) l10).writeWord ((sp1 + 44#32).extractLsb' 2 10) l11)
      (sp1.toNat / 4) (sp1.toNat / 4 + 20) :=
    frame_write_agreeOutside hsp1Al hsp1Fit (i := 11) (by decide)
      (frame_write_agreeOutside hsp1Al hsp1Fit (i := 10) (by decide)
        (frame_write_agreeOutside hsp1Al hsp1Fit (i := 9) (by decide)
          (frame_write_agreeOutside hsp1Al hsp1Fit (i := 8) (by decide) himI3A)))
  have himFA : imemAgreeOutside im₀ imF (sp1.toNat / 4) (sp1.toNat / 4 + 20) :=
    frame_write_agreeOutside hsp1Al hsp1Fit (i := 14) (by decide)
      (frame_write_agreeOutside hsp1Al hsp1Fit (i := 13) (by decide)
        (frame_write_agreeOutside hsp1Al hsp1Fit (i := 12) (by decide)
          (frame_write_agreeOutside hsp1Al hsp1Fit (i := 11) (by decide)
            (frame_write_agreeOutside hsp1Al hsp1Fit (i := 10) (by decide)
              (frame_write_agreeOutside hsp1Al hsp1Fit (i := 9) (by decide)
                (frame_write_agreeOutside hsp1Al hsp1Fit (i := 8) (by decide) himMA))))))
  -- Verify all 17 word slots of imF in O(1) via indexed BitVec 10 rewrites!
  have hRw := feMul2_frame_rw hsp1Fit
  have hIdx0 : sp1.extractLsb' 2 10 = BitVec.ofNat 10 (sp1.toNat / 4 + 0) := by
    simpa only [Nat.mul_zero, BitVec.add_zero] using frame_idx_eq hsp1Al (i := 0) (by omega)
  have hIdx : ∀ i : Nat, i < 20 →
      (sp1 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 = BitVec.ofNat 10 (sp1.toNat / 4 + i) :=
    fun i hi => frame_idx_eq hsp1Al (by omega)
  have hImRead : ∀ (j : Nat) (hj : j < 18), j ≠ 15 →
      imF.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + j)) =
      match j with
      | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => m0 | 5 => m1 | 6 => m2 | 7 => m3
      | 8 => m4 | 9 => m5 | 10 => m6 | 11 => m7 | 12 => t0 | 13 => t1 | 14 => t2
      | 16 => ra | _ => outPtr := by
    intro j hj hj15
    have hRwJ : ∀ (imX : Imem) (i : Nat) (v : BitVec 32), i < 20 →
        (imX.writeWord (BitVec.ofNat 10 (sp1.toNat / 4 + i)) v).readWord
          (BitVec.ofNat 10 (sp1.toNat / 4 + j)) =
        if i = j then v else imX.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + j)) :=
      fun imX i v hi => hRw imX i j v hi (by omega)
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 16 ∨ j = 17 := by omega
    simp only [imF, m2TailImem, imI3, imI2, imI1, imI0, imP,
      hIdx0, hIdx 1 (by decide), hIdx 2 (by decide), hIdx 3 (by decide), hIdx 4 (by decide),
      hIdx 5 (by decide), hIdx 6 (by decide), hIdx 7 (by decide), hIdx 8 (by decide),
      hIdx 9 (by decide), hIdx 10 (by decide), hIdx 11 (by decide), hIdx 12 (by decide),
      hIdx 13 (by decide), hIdx 14 (by decide), hIdx 16 (by decide), hIdx 17 (by decide)]
    rw [hRwJ _ 14 _ (by decide), hRwJ _ 13 _ (by decide), hRwJ _ 12 _ (by decide),
      hRwJ _ 11 _ (by decide), hRwJ _ 10 _ (by decide), hRwJ _ 9 _ (by decide),
      hRwJ _ 8 _ (by decide), hRwJ _ 11 _ (by decide), hRwJ _ 10 _ (by decide),
      hRwJ _ 9 _ (by decide), hRwJ _ 8 _ (by decide), hRwJ _ 7 _ (by decide),
      hRwJ _ 6 _ (by decide), hRwJ _ 5 _ (by decide), hRwJ _ 4 _ (by decide),
      hRwJ _ 3 _ (by decide), hRwJ _ 2 _ (by decide), hRwJ _ 1 _ (by decide),
      hRwJ _ 0 _ (by decide), hRwJ _ 17 _ (by decide), hRwJ _ 16 _ (by decide)]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> rfl
  have hFinalExec : CoreObsIoExec cid
      (feMul2PreRedTrace basePc m2h h2m sp0 aPtr bPtr a b
        [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 redPc ∧ c'.regs.get .sp = sp1 ∧ c'.regs.get .t2 = d2 + h11 ∧
        imemReadFe8 im' sp1 = Fe8.mk l0 l1 l2 l3 m0 m1 m2 m3 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = m4 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = m5 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 40#32).toNat / 4)) = m6 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 44#32).toNat / 4)) = m7 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 48#32).toNat / 4)) = t0 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 52#32).toNat / 4)) = t1 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 56#32).toNat / 4)) = t2 ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 64#32).toNat / 4)) = ra ∧
        im'.readWord (BitVec.ofNat 10 ((sp1 + 68#32).toNat / 4)) = outPtr ∧
        imemAgreeOutside im₀ im' (sp1.toNat / 4) (sp1.toNat / 4 + 20)) := by
    have hall' : CoreObsIoExec cid
        (feMul2PreRedTrace basePc m2h h2m sp0 aPtr bPtr a b
          [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11])
        (fun c0 im0 => c0 = r₀.toCore (BitVec.ofNat 32 basePc) ∧ im0 = im₀)
        (fun c0 im0 => c0 = rFin.toCore (BitVec.ofNat 32 redPc) ∧ im0 = imF) := by
      dsimp only [feMul2PreRedTrace]
      simpa only [m2TailTrace, List.getD_cons_zero, List.getD_cons_succ, List.append_assoc]
        using hall
    refine hall'.conseq (fun c im ⟨hc, him⟩ => ⟨hc.trans hc0Eq.symm, him⟩) fun c' im' ⟨hc', him'⟩ =>
      ?_
    subst hc' him'
    have hIm0 : imF.readWord (BitVec.ofNat 10 (sp1.toNat / 4)) = l0 :=
      hImRead 0 (by decide) (by decide)
    have hlo : imemReadFe8 imF sp1 = Fe8.mk l0 l1 l2 l3 m0 m1 m2 m3 := by
      unfold imemReadFe8
      simp only [hIm0,
        hsp1Add 1 (by decide), hsp1Add 2 (by decide), hsp1Add 3 (by decide),
        hsp1Add 4 (by decide), hsp1Add 5 (by decide), hsp1Add 6 (by decide), hsp1Add 7 (by decide),
        hImRead 1 (by decide) (by decide),
        hImRead 2 (by decide) (by decide), hImRead 3 (by decide) (by decide),
        hImRead 4 (by decide) (by decide), hImRead 5 (by decide) (by decide),
        hImRead 6 (by decide) (by decide), hImRead 7 (by decide) (by decide)]
    refine ⟨himT3cL, rfl, rfl, rfl, hrFinSp, hrFinT2, hlo,
      by rw [hsp1Add 8 (by decide)]; exact hImRead 8 (by decide) (by decide),
      by rw [hsp1Add 9 (by decide)]; exact hImRead 9 (by decide) (by decide),
      by rw [hsp1Add 10 (by decide)]; exact hImRead 10 (by decide) (by decide),
      by rw [hsp1Add 11 (by decide)]; exact hImRead 11 (by decide) (by decide),
      by rw [hsp1Add 12 (by decide)]; exact hImRead 12 (by decide) (by decide),
      by rw [hsp1Add 13 (by decide)]; exact hImRead 13 (by decide) (by decide),
      by rw [hsp1Add 14 (by decide)]; exact hImRead 14 (by decide) (by decide),
      by rw [hsp1Add 16 (by decide)]; exact hImRead 16 (by decide) (by decide),
      by rw [hsp1Add 17 (by decide)]; exact hImRead 17 (by decide) (by decide),
      himFA⟩
  rw [hLlist, hCombEq]
  exact hFinalExec

/-- End-to-end Core 0 `fe_mul2` (`0x0b58`, `m2h=0`, `h2m=1`, tail-jump to `0x06b8`). -/
theorem feMul2_c0_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 outPtr aPtr bPtr ra : BitVec 32}
    (hload : coreImemLoaded 0 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0b58#32)
    (hspReg : c₀.regs.get .sp = sp0) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = aPtr) (ha2 : c₀.regs.get .a2 = bPtr)
    (hspGe : 80 ≤ sp0.toNat) (hspLe : sp0.toNat ≤ 0x1000)
    (hsp1 : isCoreStackAddr 0 (sp0 - 80#32))
    (hout : isCoreStackAddr 0 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (ha : isLocalWordAddr aPtr ∧ aPtr.toNat + 32 ≤ 0x1000)
    (hb : isLocalWordAddr bPtr ∧ bPtr.toNat + 32 ≤ 0x1000)
    (haDisj : aPtr.toNat / 4 + 8 ≤ (sp0 - 80#32).toNat / 4 ∨ (sp0 - 80#32).toNat / 4 +
      20 ≤ aPtr.toNat / 4)
    (hbDisj : bPtr.toNat / 4 + 8 ≤ (sp0 - 80#32).toNat / 4 ∨ (sp0 - 80#32).toNat / 4 +
      20 ≤ bPtr.toNat / 4) :
    let a := imemReadFe8 im₀ aPtr
    let b := imemReadFe8 im₀ bPtr
    let H := mul2HelperWords a.l4 a.l5 a.l6 a.l7 [b.l0, b.l1, b.l2, b.l3, b.l4, b.l5, b.l6, b.l7]
    CoreObsIoExec 0 (feMul2Trace 0x0b58 0x06b8#32 0x048c#32 0 1 sp0 outPtr aPtr bPtr ra a b H)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 0 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .ra = ra ∧ c'.regs.get .sp = sp0 ∧
        (imemReadFe8 im' outPtr).val = montRed8LazyVal (a.val * b.val) ∧
        (imemReadFe8 im' outPtr).val % p256 = montMul a.val b.val ∧
        (∀ w : Nat, w < 1024 →
          (w < (sp0 - 80#32).toNat / 4 ∨ (sp0 - 80#32).toNat / 4 + 20 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  let a := imemReadFe8 im₀ aPtr
  let b := imemReadFe8 im₀ bPtr
  let bs := [b.l0, b.l1, b.l2, b.l3, b.l4, b.l5, b.l6, b.l7]
  obtain ⟨L, hLeq⟩ : ∃ v, v = mul2HelperWords a.l0 a.l1 a.l2 a.l3 bs := ⟨_, rfl⟩
  obtain ⟨H, hHeq⟩ : ∃ v, v = mul2HelperWords a.l4 a.l5 a.l6 a.l7 bs := ⟨_, rfl⟩
  obtain ⟨T, hTeq⟩ : ∃ v, v = m2Combine16 L H := ⟨_, rfl⟩
  have hHlen : H.length = 12 := hHeq ▸ mul2HelperLoop_length _ _ _ _ _ _ _ _ bs
  have ⟨hTval, hTle⟩ : T.val = a.val * b.val ∧ T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) := by
    rw [hTeq, hLeq, hHeq]; exact m2Combine16_val a b
  have hpre := feMul2PreRed_exec c0_feMul2_cert (redPc :=
    0x06b8) (by decide) (by decide) (by decide)
    hload hnt hnp hpc hspReg hra ha0 ha1 ha2 hspGe hspLe hsp1 ha hb haDisj hbDisj H hHlen
  dsimp only at hpre
  rw [← hLeq, ← hTeq] at hpre
  rw [← hHeq]
  have hsp1Fit : (sp0 - 80#32).toNat + 72 ≤ 0x1000 := by
    rw [BitVec.toNat_sub]; have : (80#32 : BitVec 32).toNat = 80 := rfl; omega
  have hspBack : (sp0 - 80#32) + 80#32 = sp0 := BitVec.sub_add_cancel _ _
  refine hpre.trans (coreObsIoExec_pointwise fun c₁ im₁ h1 => ?_)
  obtain ⟨h1L, h1nt, h1np, h1pc, h1sp, h1t2, h1lo, h1h0, h1h1, h1h2, h1h3, h1h4, h1h5, h1h6, h1ra,
    h1out, h1agr⟩ := h1
  have hred := montRed8Lazy_c0_exec (T := T) h1L h1nt h1np h1pc h1sp h1t2 ⟨hsp1, hsp1Fit⟩ hout
    hTle h1lo h1h0 h1h1 h1h2 h1h3 h1h4 h1h5 h1h6 h1ra h1out
  refine hred.conseq (fun _ _ h => h) fun c' im' h2 => ?_
  obtain ⟨h2L, h2nt, h2np, h2pc, h2a0, h2ra, h2sp, h2val, _, h2mul, h2agr⟩ := h2
  rw [hspBack] at h2sp
  exact ⟨h2L, h2nt, h2np, h2pc, h2a0, h2ra, h2sp, hTval ▸ h2val, h2mul a.val b.val hTval,
    fun w hw1024 hw1 hw2 => (h2agr w hw1024 hw2).trans (h1agr w hw1024 hw1)⟩

/-- End-to-end Core 3 `fe_mul2` (`0x0b80`, `m2h=3`, `h2m=2`, tail-jump to `0x06e0`). -/
theorem feMul2_c3_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 outPtr aPtr bPtr ra : BitVec 32}
    (hload : coreImemLoaded 3 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0b80#32)
    (hspReg : c₀.regs.get .sp = sp0) (hra : c₀.regs.get .ra = ra)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = aPtr) (ha2 : c₀.regs.get .a2 = bPtr)
    (hspGe : 80 ≤ sp0.toNat) (hspLe : sp0.toNat ≤ 0x1000)
    (hsp1 : isCoreStackAddr 3 (sp0 - 80#32))
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (ha : isLocalWordAddr aPtr ∧ aPtr.toNat + 32 ≤ 0x1000)
    (hb : isLocalWordAddr bPtr ∧ bPtr.toNat + 32 ≤ 0x1000)
    (haDisj : aPtr.toNat / 4 + 8 ≤ (sp0 - 80#32).toNat / 4 ∨ (sp0 - 80#32).toNat / 4 +
      20 ≤ aPtr.toNat / 4)
    (hbDisj : bPtr.toNat / 4 + 8 ≤ (sp0 - 80#32).toNat / 4 ∨ (sp0 - 80#32).toNat / 4 +
      20 ≤ bPtr.toNat / 4) :
    let a := imemReadFe8 im₀ aPtr
    let b := imemReadFe8 im₀ bPtr
    let H := mul2HelperWords a.l4 a.l5 a.l6 a.l7 [b.l0, b.l1, b.l2, b.l3, b.l4, b.l5, b.l6, b.l7]
    CoreObsIoExec 3 (feMul2Trace 0x0b80 0x06e0#32 0x044c#32 3 2 sp0 outPtr aPtr bPtr ra a b H)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .ra = ra ∧ c'.regs.get .sp = sp0 ∧
        (imemReadFe8 im' outPtr).val = montRed8LazyVal (a.val * b.val) ∧
        (imemReadFe8 im' outPtr).val % p256 = montMul a.val b.val ∧
        (∀ w : Nat, w < 1024 →
          (w < (sp0 - 80#32).toNat / 4 ∨ (sp0 - 80#32).toNat / 4 + 20 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  let a := imemReadFe8 im₀ aPtr
  let b := imemReadFe8 im₀ bPtr
  let bs := [b.l0, b.l1, b.l2, b.l3, b.l4, b.l5, b.l6, b.l7]
  obtain ⟨L, hLeq⟩ : ∃ v, v = mul2HelperWords a.l0 a.l1 a.l2 a.l3 bs := ⟨_, rfl⟩
  obtain ⟨H, hHeq⟩ : ∃ v, v = mul2HelperWords a.l4 a.l5 a.l6 a.l7 bs := ⟨_, rfl⟩
  obtain ⟨T, hTeq⟩ : ∃ v, v = m2Combine16 L H := ⟨_, rfl⟩
  have hHlen : H.length = 12 := hHeq ▸ mul2HelperLoop_length _ _ _ _ _ _ _ _ bs
  have ⟨hTval, hTle⟩ : T.val = a.val * b.val ∧ T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) := by
    rw [hTeq, hLeq, hHeq]; exact m2Combine16_val a b
  have hpre := feMul2PreRed_exec c3_feMul2_cert (redPc :=
    0x06e0) (by decide) (by decide) (by decide)
    hload hnt hnp hpc hspReg hra ha0 ha1 ha2 hspGe hspLe hsp1 ha hb haDisj hbDisj H hHlen
  dsimp only at hpre
  rw [← hLeq, ← hTeq] at hpre
  rw [← hHeq]
  have hsp1Fit : (sp0 - 80#32).toNat + 72 ≤ 0x1000 := by
    rw [BitVec.toNat_sub]; have : (80#32 : BitVec 32).toNat = 80 := rfl; omega
  have hspBack : (sp0 - 80#32) + 80#32 = sp0 := BitVec.sub_add_cancel _ _
  refine hpre.trans (coreObsIoExec_pointwise fun c₁ im₁ h1 => ?_)
  obtain ⟨h1L, h1nt, h1np, h1pc, h1sp, h1t2, h1lo, h1h0, h1h1, h1h2, h1h3, h1h4, h1h5, h1h6, h1ra,
    h1out, h1agr⟩ := h1
  have hred := montRed8Lazy_c3_exec (T := T) h1L h1nt h1np h1pc h1sp h1t2 ⟨hsp1, hsp1Fit⟩ hout
    hTle h1lo h1h0 h1h1 h1h2 h1h3 h1h4 h1h5 h1h6 h1ra h1out
  refine hred.conseq (fun _ _ h => h) fun c' im' h2 => ?_
  obtain ⟨h2L, h2nt, h2np, h2pc, h2a0, h2ra, h2sp, h2val, _, h2mul, h2agr⟩ := h2
  rw [hspBack] at h2sp
  exact ⟨h2L, h2nt, h2np, h2pc, h2a0, h2ra, h2sp, hTval ▸ h2val, h2mul a.val b.val hTval,
    fun w hw1024 hw1 hw2 => (h2agr w hw1024 hw2).trans (h1agr w hw1024 hw1)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
