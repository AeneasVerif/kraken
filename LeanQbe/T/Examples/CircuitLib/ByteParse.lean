/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.CircuitLib.Aiger19
public import LeanQbe.T.Logic.Bytes

/-!
# Shared LEB128 Varint, ASCII Decimal, & Binary AIGER Section Helpers (`CircuitLib.ByteParse`)

Pure parser loop states and step/prefix lemmas shared across `Arisca.Proofs.Parse.{ar_pvarint,
ar_pnum}` and `Cec.Witness.Proofs.LoadAig` (`0` `Kissat` / `Spec` / `Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.CircuitLib.ByteParse

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.CircuitLib.Aiger19

/-! ## 1. 7-Bit LEB128 Varint Step Lemmas -/

private theorem nat_lor_shl_disj (acc v sh : Nat) (hacc : acc < 2 ^ sh) :
    Nat.lor acc (Nat.shiftLeft v sh) = acc + v * 2 ^ sh := by
  show acc ||| (v <<< sh) = acc + v * 2 ^ sh
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < sh
  · have hpow : 2 ^ sh = (2 * 2 ^ (sh - i - 1)) * 2 ^ i := by
      have h1 : 2 * 2 ^ (sh - i - 1) = 2 ^ (sh - i) := by
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, show sh - i - 1 + 1 = sh - i by omega]
      rw [h1, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hmul : v * 2 ^ sh = (2 * (v * 2 ^ (sh - i - 1))) * 2 ^ i := by
      rw [hpow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hpowPos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have h0 : (v * 2 ^ sh).testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hmul, Nat.mul_div_left _ hpowPos,
        Nat.and_comm 1, Nat.and_one_is_mod, Nat.mul_mod_right]; decide
    have ha1 : (acc + v * 2 ^ sh) / 2 ^ i % 2 = acc / 2 ^ i % 2 := by
      rw [hmul, Nat.add_mul_div_right _ _ hpowPos, Nat.mul_comm 2, Nat.add_mul_mod_self_right]
    rw [h0, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, ha1]
  · have hge : sh ≤ i := by omega
    have hpow : 2 ^ i = 2 ^ sh * 2 ^ (i - sh) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have ha0 : acc.testBit i = false := by
      have hlti : acc < 2 ^ i := Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) hge)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlti]; decide
    have hv1 : (acc + v * 2 ^ sh) / 2 ^ i = v / 2 ^ (i - sh) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hacc, Nat.zero_add]
    have hv2 : (v * 2 ^ sh) / 2 ^ i = v / 2 ^ (i - sh) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_left v (Nat.pow_pos (by decide))]
    rw [ha0, Bool.false_or]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hv1, hv2]

public theorem pvar_bv_step (x : BitVec 64) (c : BitVec 8) (i : BitVec 32)
    (hi : i.toNat < 5) (hx : x.toNat < 2 ^ (7 * i.toNat)) :
    let x' := x ||| (BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32) <<<
      ((BitVec.setWidth 64 (7#32 * i)).toNat % 64))
    x'.toNat = Nat.lor x.toNat (Nat.shiftLeft (Nat.land c.toNat 127) (7 * i.toNat)) ∧
    x'.toNat < 2 ^ (7 * (i.toNat + 1)) := by
  have hi7 : (7#32 * i).toNat = 7 * i.toNat := by bv_omega
  have hc7 : (c.setWidth 32 &&& 0x7F#32).toNat = Nat.land c.toNat 127 := by
    have hlt256 := c.isLt
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32)]
    rfl
  have hc_lt : Nat.land c.toNat 127 < 128 := by
    rw [← hc7, BitVec.toNat_and, show (0x7F#32 : BitVec 32).toNat = 127 from rfl]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hmsb : (c.setWidth 32 &&& 0x7F#32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hc7]; omega
  have hsext : (BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32)).toNat = Nat.land c.toNat 127 := by
    rw [BitVec.toNat_signExtend, hmsb]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hc7]
  have hsh_lt64 : Nat.land c.toNat 127 * 2 ^ (7 * i.toNat) < 2 ^ 64 := by
    have hsh_lt : Nat.land c.toNat 127 * 2 ^ (7 * i.toNat) < 2 ^ (7 * (i.toNat + 1)) := by
      have hpow : 2 ^ (7 * (i.toNat + 1)) = 128 * 2 ^ (7 * i.toNat) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (by decide))
    have hpow : 2 ^ (7 * (i.toNat + 1)) ≤ 2 ^ 35 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have himod : (BitVec.setWidth 64 (7#32 * i)).toNat % 64 = 7 * i.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hi7,
      Nat.mod_eq_of_lt (by omega)]
  have hsh : (BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32) <<<
      ((BitVec.setWidth 64 (7#32 * i)).toNat % 64)).toNat =
      Nat.shiftLeft (Nat.land c.toNat 127) (7 * i.toNat) := by
    rw [BitVec.toNat_shiftLeft, hsext, himod, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hsh_lt64]
    exact (Nat.shiftLeft_eq _ _).symm
  have hlor : (x ||| (BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32) <<<
      ((BitVec.setWidth 64 (7#32 * i)).toNat % 64))).toNat =
      Nat.lor x.toNat (Nat.shiftLeft (Nat.land c.toNat 127) (7 * i.toNat)) := by
    rw [BitVec.toNat_or, hsh]; rfl
  refine ⟨hlor, ?_⟩
  change (x ||| BitVec.signExtend 64 (c.setWidth 32 &&& 0x7F#32) <<<
      ((BitVec.setWidth 64 (7#32 * i)).toNat % 64)).toNat < 2 ^ (7 * (i.toNat + 1))
  rw [hlor, nat_lor_shl_disj _ _ _ hx]
  have hpow : 2 ^ (7 * (i.toNat + 1)) = 2 ^ (7 * i.toNat) + 127 * 2 ^ (7 * i.toNat) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, show 2 ^ 7 = 1 + 127 by decide, Nat.mul_add,
      Nat.mul_one]
    omega
  have hle : Nat.land c.toNat 127 * 2 ^ (7 * i.toNat) ≤ 127 * 2 ^ (7 * i.toNat) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem u8_and_128_eq_zero (b : UInt8) (h : b.toNat &&& 128 = 0) : b.toNat < 128 := by
  have hb := b.toNat_lt
  have htb : b.toNat.testBit 7 = false := by
    have ht := Nat.testBit_and b.toNat 128 7
    rw [h, Nat.zero_testBit] at ht
    simpa [show (128 : Nat).testBit 7 = true by decide] using ht
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show (2 ^ 7 : Nat) = 128 from rfl] at htb
  rcases (by omega : b.toNat / 128 = 0 ∨ b.toNat / 128 = 1) with h0 | h1
  · omega
  · rw [h1] at htb; cases htb

private theorem u8_and_128_ne_zero (b : UInt8) (h : b.toNat &&& 128 ≠ 0) : 128 ≤ b.toNat := by
  by_cases hlt : b.toNat < 128
  · exfalso; apply h
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : j = 7
    · subst hj
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    · have h128 : (128 : Nat).testBit j = false := by
        rcases (by omega : j < 7 ∨ 7 < j) with hjlt | hjgt
        · rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 128 = 2 ^ j * (2 * 2 ^ (6 - j)) := by
            rw [← Nat.pow_succ', ← Nat.pow_add, show j + (6 - j + 1) = 7 by omega]
          rw [hpow, Nat.mul_div_right _ (Nat.pow_pos (by decide)), Nat.and_comm 1,
            Nat.and_one_is_mod, Nat.mul_mod_right]; decide
        · have hdiv : 128 / 2 ^ j = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 128 < 2 ^ 8)
              (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; decide
      rw [h128, Bool.and_false]
  · omega

public theorem u8_bv32_and_128_lt (b : UInt8)
    (h : BitVec.setWidth 32 b.toBitVec &&& 128#32 = 0#32) : b.toNat < 128 := by
  have hand : (BitVec.setWidth 32 b.toBitVec &&& 0x80#32).toNat = 0 := by
    rw [h, BitVec.toNat_zero]
  have hlt := b.toNat_lt
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
    show (0x80#32 : BitVec 32).toNat = 128 from rfl] at hand
  exact u8_and_128_eq_zero b hand

public theorem u8_bv32_and_128_ge (b : UInt8)
    (h : ¬ (BitVec.setWidth 32 b.toBitVec &&& 128#32 = 0#32)) : 128 ≤ b.toNat := by
  have hand : (BitVec.setWidth 32 b.toBitVec &&& 0x80#32).toNat ≠ 0 := by
    intro h0; apply h; apply BitVec.eq_of_toNat_eq; rw [h0, BitVec.toNat_zero]
  have hlt := b.toNat_lt
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
    show (0x80#32 : BitVec 32).toNat = 128 from rfl] at hand
  exact u8_and_128_ne_zero b hand

/-! ## 2. ASCII Decimal Step Lemmas -/

private theorem bv32_toInt_of_lt (x : Nat) (hx : x < 2 ^ 31) :
    (BitVec.ofNat 32 x).toInt = (x : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)]
  simp only [show 2 * x < 2 ^ 32 by omega, ↓reduceIte]

private theorem bv32_setWidth_u8_toInt (b : UInt8) :
    (b.toBitVec.setWidth 32).toInt = (b.toNat : Int) := by
  have hb := b.toNat_lt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
  simp only [show 2 * b.toNat < 2 ^ 32 by omega, ↓reduceIte]

public theorem u8_sle_lo (k : Nat) (hk : k < 2 ^ 31) (b : UInt8)
    (h : (BitVec.ofNat 32 k).sle (b.toBitVec.setWidth 32) = true) : k ≤ b.toNat := by
  rw [BitVec.sle_eq_decide, decide_eq_true_eq, bv32_toInt_of_lt k hk, bv32_setWidth_u8_toInt] at h
  omega

public theorem u8_sle_lo_false (k : Nat) (hk : k < 2 ^ 31) (b : UInt8)
    (h : (BitVec.ofNat 32 k).sle (b.toBitVec.setWidth 32) = false) : b.toNat < k := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not, bv32_toInt_of_lt k hk,
    bv32_setWidth_u8_toInt] at h
  omega

public theorem u8_sle_hi (k : Nat) (hk : k < 2 ^ 31) (b : UInt8)
    (h : (b.toBitVec.setWidth 32).sle (BitVec.ofNat 32 k) = true) : b.toNat ≤ k := by
  rw [BitVec.sle_eq_decide, decide_eq_true_eq, bv32_toInt_of_lt k hk, bv32_setWidth_u8_toInt] at h
  omega

public theorem u8_sle_hi_false (k : Nat) (hk : k < 2 ^ 31) (b : UInt8)
    (h : (b.toBitVec.setWidth 32).sle (BitVec.ofNat 32 k) = false) : k < b.toNat := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not, bv32_toInt_of_lt k hk,
    bv32_setWidth_u8_toInt] at h
  omega

public theorem pnum_bv_step (v : BitVec 64) (b : UInt8) (hv : v.toNat ≤ 0xFFFFFFFF)
    (hge : 48 ≤ b.toNat) (hle : b.toNat ≤ 57) :
    (v * 10#64 + BitVec.signExtend 64 (BitVec.setWidth 32 b.toBitVec - 48#32)).toNat =
      v.toNat * 10 + (b.toNat - 48) := by
  have hlt := b.toNat_lt
  let d32 := BitVec.setWidth 32 b.toBitVec - 48#32
  have hsub32 : d32.toNat = b.toNat - 48 := by
    dsimp only [d32]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
      show 48 ≤ _; omega)),
      BitVec.toNat_setWidth, UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
    rfl
  have hmsb : d32.msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hsub32]; omega
  have hsext : (BitVec.signExtend 64 d32).toNat = b.toNat - 48 := by
    rw [BitVec.toNat_signExtend, hmsb]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hsub32]
  have hvlt : v.toNat * 10 + (b.toNat - 48) < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (10#64 : BitVec 64).toNat = 10 from rfl, hsext,
    Nat.mod_eq_of_lt (by omega : v.toNat * 10 < 2 ^ 64), Nat.mod_eq_of_lt hvlt]

/-! ## 3. Binary AIGER Latch, Literal, & Delta-AND Section Helpers -/

public theorem parseLatchesAux_step_nl {bs : List UInt8} {I M total idx pos pos1 : Nat}
    {accN : Array UInt32} {accR : Array LatchReset} {nxt : UInt32}
    (hIdx : idx < total) (hDec : parseDec bs pos = some (nxt, pos1))
    (hNxt : nxt.toNat ≤ 2 * M + 1) (hp1 : pos1 < bs.length) (hCh : bs[pos1] = 10) :
    parseLatchesAux bs I M total idx pos accN accR =
      parseLatchesAux bs I M total (idx + 1) (pos1 + 1)
        (accN.push nxt) (accR.push .zero) := by
  conv => lhs; unfold parseLatchesAux
  have hN : ¬ 2 * M + 1 < nxt.toNat := by omega
  simp [hIdx, hDec, hN, hp1, hCh]

public theorem parseLatchesAux_step_sp {bs : List UInt8}
    {I M total idx pos pos1 pos2 pos3 : Nat}
    {accN : Array UInt32} {accR : Array LatchReset} {nxt rst : UInt32} {r : LatchReset}
    (hIdx : idx < total) (hDec : parseDec bs pos = some (nxt, pos1))
    (hNxt : nxt.toNat ≤ 2 * M + 1) (hp1 : pos1 < bs.length) (hCh : bs[pos1] = 32)
    (hRst : parseDec bs (pos1 + 1) = some (rst, pos2))
    (hNl : parseCh bs pos2 10 = some pos3)
    (hLr : (if rst == 0 then some LatchReset.zero
            else if rst == 1 then some LatchReset.one
            else if rst.toNat == 2 * (I + 1 + idx) then some LatchReset.undef
            else none) = some r) :
    parseLatchesAux bs I M total idx pos accN accR =
      parseLatchesAux bs I M total (idx + 1) pos3 (accN.push nxt) (accR.push r) := by
  conv => lhs; unfold parseLatchesAux
  have hN : ¬ 2 * M + 1 < nxt.toNat := by omega
  have hNe10 : (bs[pos1] == 10) = false := by rw [hCh]; decide
  have hEq32 : (bs[pos1] == 32) = true := by rw [hCh]; decide
  simp only [hIdx, ↓reduceIte, hDec, hN, hp1, ↓reduceDIte, hNe10, Bool.false_eq_true, hEq32, hRst,
    hNl]
  by_cases h0 : (rst == 0) = true
  · simp [h0] at hLr ⊢; subst hLr; rfl
  · by_cases h1 : (rst == 1) = true
    · simp [h0, h1] at hLr ⊢; subst hLr; rfl
    · by_cases h2 : (rst.toNat == 2 * (I + 1 + idx)) = true
      · simp [h0, h1, h2] at hLr ⊢; subst hLr; rfl
      · simp [h0, h1, h2] at hLr

public theorem parseLitSecAux_step {bs : List UInt8} {M rem pos pos1 pos2 : Nat}
    {acc : Array UInt32} {lit : UInt32}
    (hDec : parseDec bs pos = some (lit, pos1)) (hMax : lit.toNat ≤ 2 * M + 1)
    (hCh : parseCh bs pos1 10 = some pos2) :
    parseLitSecAux bs M (rem + 1) pos acc =
      parseLitSecAux bs M rem pos2 (acc.push lit) := by
  unfold parseLitSecAux
  conv => lhs; unfold parseAigOutsAux
  have hN : ¬ 2 * M + 1 < lit.toNat := by omega
  simp [hDec, hN, hCh]

public theorem parseAigAndsAux_step {bs : List UInt8} {I L total j pos pos1 pos2 : Nat}
    {acc : Array (UInt32 × UInt32)} {d0 d1 : UInt32}
    (hj : j < total)
    (hV0 : parseVarint bs pos = some (d0, pos1))
    (hd0Ne : d0 ≠ 0) (hd0Le : d0.toNat ≤ 2 * (I + L + 1 + j))
    (hV1 : parseVarint bs pos1 = some (d1, pos2))
    (hd1Le : d1.toNat ≤ 2 * (I + L + 1 + j) - d0.toNat) :
    parseAigAndsAux bs I L total j pos acc =
      parseAigAndsAux bs I L total (j + 1) pos2
        (acc.push (UInt32.ofNat (2 * (I + L + 1 + j) - d0.toNat - d1.toNat),
          UInt32.ofNat (2 * (I + L + 1 + j) - d0.toNat))) := by
  conv => lhs; unfold parseAigAndsAux
  have h0b : (d0 == 0) = false := beq_false_of_ne hd0Ne
  have h1 : ¬ 2 * (I + L + 1 + j) < d0.toNat := by omega
  have h2 : ¬ 2 * (I + L + 1 + j) - d0.toNat < d1.toNat := by omega
  simp [hj, hV0, h0b, h1, hV1, h2]

public theorem parseLitSecAux_size {bs : List UInt8} {M : Nat} :
    ∀ k pos (acc arr : Array UInt32) pEnd,
      parseLitSecAux bs M k pos acc = some (arr, pEnd) →
      arr.size = acc.size + k := by
  intro k
  induction k with
  | zero =>
    intro pos acc arr pEnd h
    unfold parseLitSecAux parseAigOutsAux at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; simp
  | succ k ih =>
    intro pos acc arr pEnd h
    unfold parseLitSecAux parseAigOutsAux at h
    rcases hd : parseDec bs pos with _ | ⟨lit, p1⟩; · simp [hd] at h
    simp only [hd] at h
    by_cases hgt : 2 * M + 1 < lit.toNat
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      rcases hc : parseCh bs p1 10 with _ | p2; · simp [hc] at h
      simp only [hc] at h
      have hSub := ih p2 (acc.push lit) arr pEnd h
      simp only [Array.size_push] at hSub
      omega

/-! ## 4. Array-Accumulator Prefix & Byte-Set Lemmas -/

public theorem list_getElem?_set_of_lt {α : Type} {xs : List α} {idx k : Nat} {v : α}
    (hidx : idx < xs.length) :
    (xs.set idx v)[k]? = if k = idx then some v else xs[k]? := by
  by_cases hEq : k = idx
  · subst hEq
    simp only [↓reduceIte]
    rw [List.getElem?_eq_getElem (by simp [hidx]), List.getElem_set_self]
  · simp only [hEq, ↓reduceIte]
    exact List.getElem?_set_ne (Ne.symm hEq)

public theorem array_getD_push_of_eq {α : Type} {a : Array α} {x d : α} {k : Nat}
    (hk : k = a.size) : (a.push x).getD k d = x := by
  subst hk; simp [Array.getD]

public theorem array_getD_push_of_lt {α : Type} {a : Array α} {x d : α} {k : Nat}
    (hk : k < a.size) : (a.push x).getD k d = a.getD k d := by
  simp [Array.getD, hk, show k < a.size + 1 by omega, Array.getElem_push_lt hk]

public theorem list_set_pref_push {α β : Type} {xs : List β} {acc : Array α}
    {f : α → β} {d : α} {idx : Nat} {x : α} {y : β}
    (hIdx : idx < xs.length) (hAcc : acc.size = idx) (hy : y = f x)
    (hPref : ∀ k < idx, xs[k]? = some (f (acc.getD k d))) :
    ∀ k < idx + 1, (xs.set idx y)[k]? = some (f ((acc.push x).getD k d)) := by
  intro k hk
  rw [list_getElem?_set_of_lt hIdx]
  by_cases hkEq : k = idx
  · subst hkEq; simp [hy, array_getD_push_of_eq hAcc.symm]
  · have hkLt : k < idx := by omega
    simp [hkEq, array_getD_push_of_lt (by omega : k < acc.size), hPref k hkLt]

public theorem list_eq_array_map_of_prefix {α β : Type} {xs : List β} {acc : Array α}
    {f : α → β} {d : α} {n : Nat}
    (hLen : xs.length = n) (hAcc : acc.size = n)
    (hPref : ∀ k < n, xs[k]? = some (f (acc.getD k d))) :
    xs = acc.toList.map f := by
  apply List.ext_getElem
  · simp [hLen, hAcc]
  · intro i h1 _
    have hP := hPref i (by omega)
    rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hP
    have hD : acc.getD i d = acc[i]'(by omega) := by simp [Array.getD, show i < acc.size by omega]
    rw [hD] at hP
    simpa [Array.getElem_toList] using hP

private theorem int_toBytes1_bv8 (x : BitVec 8) : Int.toBytes 1 x.toInt = [UInt8.ofBitVec x] := by
  simp only [Int.toBytes, Int.take]
  congr 1
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hlt := x.isLt
  have heq : (x.toInt % (2 ^ 8 : Int)).toNat = x.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', heq, Nat.mod_eq_of_lt hlt]

public theorem list_take_set_drop_byte {xs : List UInt8} {idx : Nat} {x : BitVec 8}
    (hidx : idx < xs.length) :
    xs.take idx ++ Int.toBytes 1 x.toInt ++ xs.drop (idx + 1) =
      xs.set idx (UInt8.ofBitVec x) := by
  rw [int_toBytes1_bv8]
  apply List.ext_getElem
  · simp; omega
  · intro i _ h2
    simp only [List.length_set] at h2
    by_cases hi1 : i < idx
    · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_take, List.getElem_set_ne (by omega)]
    · by_cases hi2 : i = idx
      · subst hi2
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp [show i ≤ xs.length by omega]
      · rw [List.getElem_append_right (by simp; omega),
          List.getElem_drop, List.getElem_set_ne (by omega)]
        congr 1; simp; omega

end LeanQbe.T.Examples.CircuitLib.ByteParse
