/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.EmitLemmasBase
import LeanQbe.T.FastInterp.WordLemmas
import LeanQbe.T.FastInterp.WordDescrLemmas
import LeanQbe.T.FastInterp.WordBitLemmas
import LeanQbe.T.FastInterp.OpSimLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# Shift, Rotate, and Bit-Count Emission Soundness (`EmitLemmasShift`)

Proves:
* `emitOp_shift_sound`: `shl`, `lshr`, `ashr`, `rotl`, `rotr` across `.bool` and `.bits n`
  (`n ∈ [0, 64]`).
* `emitOp_bit_sound`: `bswap`, `clz`, `ctz`, `popcnt`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## Word Equivalence Helpers for Shifts, Rotates, and `ctz` -/

private theorem evalSra64_eq_ashrWord64 (va vb : BitVec 64) :
    evalSra64 (encVal (t := .bits 64) va) (encVal (t := .bits 64) vb) =
      ashrWord 64 (enc (.bits 64) va) (enc (.bits 64) vb) := by
  rw [← evalAshr_eq_ashrWord (by decide) (Nat.le_refl 64) va vb]
  dsimp only [evalSra64, evalAshr]
  rw [show (UInt8.ofNat 64).toUInt64 = (64 : UInt64) by decide,
    show (64 : UInt64) - 64 = 0 by decide, widthMask_64, u64_and_mask64,
    UInt64.shiftLeft_zero, UInt64.zero_add, u64_and63_eq_mod64,
    encVal_eq_enc, encVal_eq_enc]

private theorem evalSrai64_eq_ashrWord64 (va vb : BitVec 64) :
    evalSrai64 (UInt8.ofNat (vb.toNat % 64)) (encVal (t := .bits 64) va) =
      ashrWord 64 (enc (.bits 64) va) (enc (.bits 64) vb) := by
  rw [← evalSra64_eq_ashrWord64 va vb]
  dsimp only [evalSrai64, evalSra64]
  have h : (UInt8.ofNat (vb.toNat % 64) &&& 63).toUInt64 =
      encVal (t := .bits 64) vb &&& 63 := by
    rw [u8_and63_ofNat_toUInt64 (Nat.mod_lt _ (by decide)), u64_and63_eq_mod64]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_ofNat', UInt64.toNat_mod, encVal_bits_toNat (Nat.le_refl 64),
      show (64 : UInt64).toNat = 64 by decide,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  rw [h]

private theorem evalSrazw_eq_ashrWord32 (va vb : BitVec 32) :
    evalSrazw (encVal (t := .bits 32) va) (encVal (t := .bits 32) vb) =
      ashrWord 32 (enc (.bits 32) va) (enc (.bits 32) vb) := by
  rw [← evalAshr_eq_ashrWord (by decide) (by decide) va vb]
  dsimp only [evalSrazw, evalAshr]
  rw [show (UInt8.ofNat 32).toUInt64 = (32 : UInt64) by decide,
    show (64 : UInt64) - 32 = 32 by decide, widthMask_32, u64_and31_eq_mod32,
    encVal_eq_enc, encVal_eq_enc]

private theorem zext32_evalSraiw_eq_ashrWord32 (va vb : BitVec 32) :
    zext32 (evalSraiw (UInt8.ofNat (vb.toNat % 32)) (encVal (t := .bits 32) va)) =
      ashrWord 32 (enc (.bits 32) va) (enc (.bits 32) vb) := by
  rw [← evalSrazw_eq_ashrWord32 va vb]
  dsimp only [zext32, evalSraiw, evalSrazw]
  have h : (UInt8.ofNat (vb.toNat % 32) &&& 31).toUInt64 =
      encVal (t := .bits 32) vb &&& 31 := by
    rw [u8_and31_ofNat_toUInt64 (Nat.mod_lt _ (by decide)), u64_and31_eq_mod32]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_ofNat', UInt64.toNat_mod, encVal_bits_toNat (by decide),
      show (32 : UInt64).toNat = 32 by decide,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  rw [h]

private theorem evalRol64_eq_rotlWord64 (va vb : BitVec 64) :
    evalRol64 (encVal (t := .bits 64) va) (encVal (t := .bits 64) vb) =
      rotlWord 64 (enc (.bits 64) va) (enc (.bits 64) vb) := by
  rw [← evalRotl_eq_rotlWord (by decide) (Nat.le_refl 64) va vb]
  dsimp only [evalRol64, evalRotl]
  rw [show (UInt8.ofNat 64).toUInt64 = (64 : UInt64) by decide, widthMask_64, u64_and_mask64,
    u64_and63_eq_mod64, encVal_eq_enc, encVal_eq_enc]
  have hmod : (enc (.bits 64) vb % 64).toNat < 64 := by
    rw [UInt64.toNat_mod, show (64 : UInt64).toNat = 64 by decide]
    exact Nat.mod_lt _ (by decide)
  by_cases hz : enc (.bits 64) vb % 64 = 0
  · rw [hz, show ((64 : UInt64) - 0) &&& 63 = 0 by decide,
      show (64 : UInt64) - 0 = 64 by decide]
    apply UInt64.toNat.inj
    simp [UInt64.toNat_or, UInt64.toNat_shiftRight]
  · have hlt : (64 - enc (.bits 64) vb % 64).toNat < 64 := by
      have hpos : 0 < (enc (.bits 64) vb % 64).toNat :=
        Nat.pos_of_ne_zero (fun h => hz (UInt64.toNat.inj h))
      rw [UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, show (64 : UInt64).toNat = 64 by decide]; omega),
        show (64 : UInt64).toNat = 64 by decide]
      omega
    rw [u64_and63_of_lt hlt]

private theorem evalRor64_eq_rotrWord64 (va vb : BitVec 64) :
    evalRor64 (encVal (t := .bits 64) va) (encVal (t := .bits 64) vb) =
      rotrWord 64 (enc (.bits 64) va) (enc (.bits 64) vb) := by
  rw [← evalRotr_eq_rotrWord (by decide) (Nat.le_refl 64) va vb]
  dsimp only [evalRor64, evalRotr]
  rw [show (UInt8.ofNat 64).toUInt64 = (64 : UInt64) by decide, widthMask_64, u64_and_mask64,
    u64_and63_eq_mod64, encVal_eq_enc, encVal_eq_enc]
  have hmod : (enc (.bits 64) vb % 64).toNat < 64 := by
    rw [UInt64.toNat_mod, show (64 : UInt64).toNat = 64 by decide]
    exact Nat.mod_lt _ (by decide)
  by_cases hz : enc (.bits 64) vb % 64 = 0
  · rw [hz, show ((64 : UInt64) - 0) &&& 63 = 0 by decide,
      show (64 : UInt64) - 0 = 64 by decide]
    apply UInt64.toNat.inj
    simp [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  · have hlt : (64 - enc (.bits 64) vb % 64).toNat < 64 := by
      have hpos : 0 < (enc (.bits 64) vb % 64).toNat :=
        Nat.pos_of_ne_zero (fun h => hz (UInt64.toNat.inj h))
      rw [UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, show (64 : UInt64).toNat = 64 by decide]; omega),
        show (64 : UInt64).toNat = 64 by decide]
      omega
    rw [u64_and63_of_lt hlt]

private theorem evalRori64_rotl64 (va vb : BitVec 64) (hpos : 0 < vb.toNat % 64) :
    evalRori64 (UInt8.ofNat (64 - vb.toNat % 64)) (encVal (t := .bits 64) va) =
      rotlWord 64 (enc (.bits 64) va) (enc (.bits 64) vb) := by
  rw [← evalRol64_eq_rotlWord64 va vb]
  dsimp only [evalRori64, evalRol64]
  have hbm : vb.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hsh : encVal (t := .bits 64) vb &&& 63 = UInt64.ofNat (vb.toNat % 64) := by
    rw [u64_and63_eq_mod64]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_mod, encVal_bits_toNat (Nat.le_refl 64),
      show (64 : UInt64).toNat = 64 by decide, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : vb.toNat % 64 < 2 ^ 64)]
  have h1 : (UInt8.ofNat (64 - vb.toNat % 64) &&& 63).toUInt64 =
      UInt64.ofNat (64 - vb.toNat % 64) := u8_and63_ofNat_toUInt64 (by omega)
  have hlt1 : 64 - vb.toNat % 64 < 2 ^ 64 := by omega
  have hlt2 : vb.toNat % 64 < 2 ^ 64 := by omega
  have h2 : (64 - UInt64.ofNat (64 - vb.toNat % 64)) &&& 63 = UInt64.ofNat (vb.toNat % 64) := by
    have hsub : 64 - UInt64.ofNat (64 - vb.toNat % 64) = UInt64.ofNat (vb.toNat % 64) := by
      apply UInt64.toNat.inj
      rw [UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', show (64 : UInt64).toNat = 64 by decide,
          Nat.mod_eq_of_lt hlt1]; omega),
        show (64 : UInt64).toNat = 64 by decide, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
      omega
    rw [hsub]
    exact u64_and63_of_lt (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt2]; omega)
  have h3 : (64 - UInt64.ofNat (vb.toNat % 64)) &&& 63 = UInt64.ofNat (64 - vb.toNat % 64) := by
    have hsub : 64 - UInt64.ofNat (vb.toNat % 64) = UInt64.ofNat (64 - vb.toNat % 64) := by
      apply UInt64.toNat.inj
      rw [UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', show (64 : UInt64).toNat = 64 by decide,
          Nat.mod_eq_of_lt hlt2]; omega),
        show (64 : UInt64).toNat = 64 by decide, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]
    rw [hsub]
    exact u64_and63_of_lt (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt1]; omega)
  rw [h1, h2, hsh, h3, UInt64.or_comm]

private theorem evalRori64_rotr64 (va vb : BitVec 64) :
    evalRori64 (UInt8.ofNat (vb.toNat % 64)) (encVal (t := .bits 64) va) =
      rotrWord 64 (enc (.bits 64) va) (enc (.bits 64) vb) := by
  rw [← evalRor64_eq_rotrWord64 va vb]
  dsimp only [evalRori64, evalRor64]
  have hbm : vb.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have h1 : (UInt8.ofNat (vb.toNat % 64) &&& 63).toUInt64 =
      encVal (t := .bits 64) vb &&& 63 := by
    rw [u8_and63_ofNat_toUInt64 hbm, u64_and63_eq_mod64]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_ofNat', UInt64.toNat_mod, encVal_bits_toNat (Nat.le_refl 64),
      show (64 : UInt64).toNat = 64 by decide, Nat.mod_eq_of_lt (by omega)]
  rw [h1]

/-! ## `ctz64 (x ||| (1 <<< n)) = evalCtz n x` -/

private theorem ctz64_pow2_eq :
    ∀ (k : Fin 64), ctz64 ((1 : UInt64) <<< k.val.toUInt64) = UInt64.ofNat k.val := by
  decide

private theorem ctz64_or_step (k m : Nat) (mk : UInt64)
    (hk : 0 < k) (hk64 : k < 64) (hm : m < 64) (hmk : mk = FastInterp.mask64 k)
    (y : UInt64) (hy0 : 0 < y.toNat) (hym : y.toNat < 2 ^ m) :
    let bit := (1 : UInt64) <<< m.toUInt64
    let b1 := (y ||| bit) &&& mk == 0
    let b2 := y &&& mk == 0
    b1 = b2 ∧
      (b2 = true → k < m ∧ (y ||| bit) >>> UInt64.ofNat k =
        (y >>> UInt64.ofNat k) ||| ((1 : UInt64) <<< (m - k).toUInt64) ∧
        0 < (y >>> UInt64.ofNat k).toNat ∧ (y >>> UInt64.ofNat k).toNat < 2 ^ (m - k)) := by
  dsimp only
  have hbit_toNat : ((1 : UInt64) <<< m.toUInt64).toNat = 2 ^ m := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_one, nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt hm, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hm)]
  have hor_toNat : (y ||| ((1 : UInt64) <<< m.toUInt64)).toNat = y.toNat + 2 ^ m := by
    rw [UInt64.toNat_or, hbit_toNat]
    have h1 := Nat.shiftLeft_add_eq_or_of_lt (a := 1) hym
    rw [Nat.shiftLeft_eq, Nat.one_mul] at h1
    rw [Nat.or_comm, ← h1, Nat.add_comm]
  have hb_eq : (((y ||| ((1 : UInt64) <<< m.toUInt64)) &&& mk) == 0) = ((y &&& mk) == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, hmk]
    constructor
    · intro h
      have hnat := congrArg UInt64.toNat h
      rw [and_mask64_toNat (by omega), hor_toNat, UInt64.toNat_zero] at hnat
      by_cases hkm : k ≤ m
      · have hd : 2 ^ k ∣ 2 ^ m := ⟨2 ^ (m - k), by rw [← Nat.pow_add, Nat.add_sub_cancel' hkm]⟩
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod] at hnat
        apply UInt64.toNat.inj
        rw [and_mask64_toNat (by omega), UInt64.toNat_zero]; exact hnat
      · have hlt : y.toNat + 2 ^ m < 2 ^ k := by
          have : 2 ^ m * 2 ≤ 2 ^ k := by
            rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [Nat.mod_eq_of_lt hlt] at hnat
        omega
    · intro h
      have hnat := congrArg UInt64.toNat h
      rw [and_mask64_toNat (by omega), UInt64.toNat_zero] at hnat
      have hkm : k ≤ m := by
        by_cases hle : k ≤ m
        · exact hle
        · exfalso
          have : y.toNat < 2 ^ k :=
            Nat.lt_of_lt_of_le hym (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.mod_eq_of_lt this] at hnat
          omega
      have hd : 2 ^ k ∣ 2 ^ m := ⟨2 ^ (m - k), by rw [← Nat.pow_add, Nat.add_sub_cancel' hkm]⟩
      apply UInt64.toNat.inj
      rw [and_mask64_toNat (by omega), hor_toNat, UInt64.toNat_zero, Nat.add_mod,
        Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod, hnat]
  refine ⟨hb_eq, fun hb => ?_⟩
  have hnat : y.toNat % 2 ^ k = 0 := by
    have h0 := congrArg UInt64.toNat (beq_iff_eq.mp hb)
    rwa [hmk, and_mask64_toNat (by omega), UInt64.toNat_zero] at h0
  have hkm : k < m := by
    by_cases hlt : k < m
    · exact hlt
    · exfalso
      have : y.toNat < 2 ^ k :=
        Nat.lt_of_lt_of_le hym (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.mod_eq_of_lt this] at hnat
      omega
  have hshr_y : (y >>> UInt64.ofNat k).toNat = y.toNat / 2 ^ k := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt hk64, Nat.shiftRight_eq_div_pow]
  have hdiv_pos : 0 < y.toNat / 2 ^ k := by
    have hge : 2 ^ k ≤ y.toNat := by
      have hd := Nat.dvd_of_mod_eq_zero hnat
      exact Nat.le_of_dvd hy0 hd
    exact Nat.div_pos hge (Nat.pow_pos (by decide))
  have hdiv_lt : y.toNat / 2 ^ k < 2 ^ (m - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add,
      Nat.sub_add_cancel (by omega)]
    exact hym
  refine ⟨hkm, ?_, by rw [hshr_y]; exact hdiv_pos, by rw [hshr_y]; exact hdiv_lt⟩
  apply UInt64.toNat.inj
  have hbit2 : ((1 : UInt64) <<< (m - k).toUInt64).toNat = 2 ^ (m - k) := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_one, nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : m - k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m - k < 64),
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  rw [UInt64.toNat_shiftRight, hor_toNat, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk64, Nat.shiftRight_eq_div_pow,
    UInt64.toNat_or, hshr_y, hbit2]
  have hpow : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
  have h1 := Nat.shiftLeft_add_eq_or_of_lt (a := 1) hdiv_lt
  rw [Nat.shiftLeft_eq, Nat.one_mul] at h1
  rw [Nat.or_comm, ← h1, Nat.add_comm]

private theorem ctz64_or_pow2_eq_self {n : Nat} (hn : n < 64) (y : UInt64)
    (hy0 : 0 < y.toNat) (hyn : y.toNat < 2 ^ n) :
    ctz64 (y ||| ((1 : UInt64) <<< n.toUInt64)) = ctz64 y := by
  have hyne : (y == 0) = false := beq_false_of_ne (fun h => by rw [h] at hy0; cases hy0)
  have hbit_toNat : ((1 : UInt64) <<< n.toUInt64).toNat = 2 ^ n := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_one, nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hn)]
  have horne : ((y ||| ((1 : UInt64) <<< n.toUInt64)) == 0) = false := by
    apply beq_false_of_ne; intro h
    have h0 := congrArg (fun z : UInt64 => z.toNat.testBit n) h
    rw [UInt64.toNat_or, hbit_toNat, UInt64.toNat_zero, Nat.testBit_or, Nat.zero_testBit,
      Nat.testBit_two_pow_self] at h0
    simp at h0
  have hstep : ∀ (k : Nat) (mk : UInt64), 0 < k → k < 64 → mk = FastInterp.mask64 k →
      ∀ (m : Nat) (x : UInt64), m < 64 → 0 < x.toNat → x.toNat < 2 ^ m →
      let b1 := (x ||| ((1 : UInt64) <<< m.toUInt64)) &&& mk == 0
      let b2 := x &&& mk == 0
      b1 = b2 ∧
      ∃ m', m' < 64 ∧
        (if b1 then (x ||| ((1 : UInt64) <<< m.toUInt64)) >>> UInt64.ofNat k
         else (x ||| ((1 : UInt64) <<< m.toUInt64))) =
        (if b2 then x >>> UInt64.ofNat k else x) ||| ((1 : UInt64) <<< m'.toUInt64) ∧
        0 < (if b2 then x >>> UInt64.ofNat k else x).toNat ∧
        (if b2 then x >>> UInt64.ofNat k else x).toNat < 2 ^ m' := by
    intro k mk hk hk64 hmk m x hm hx0 hxm
    have hs := ctz64_or_step k m mk hk hk64 hm hmk x hx0 hxm
    dsimp only at hs ⊢
    refine ⟨hs.1, ?_⟩
    cases hb : (x &&& mk == 0)
    · rw [hs.1, hb]; exact ⟨m, hm, rfl, hx0, hxm⟩
    · rcases hs.2 hb with ⟨hkm, hshr, hpos, hlt⟩
      rw [hs.1, hb]; exact ⟨m - k, by omega, hshr, hpos, hlt⟩
  dsimp only [ctz64]
  simp only [horne, hyne, Bool.false_eq_true, ↓reduceIte]
  rcases hstep 32 0x00000000ffffffff (by decide) (by decide) (by decide) n y hn hy0 hyn with
    ⟨hb32, m1, hm1, heq1, hp1, hl1⟩
  rw [show (32 : UInt64) = UInt64.ofNat 32 from rfl, heq1, hb32]
  rcases hstep 16 0x000000000000ffff (by decide) (by decide) (by decide) m1 _ hm1 hp1 hl1 with
    ⟨hb16, m2, hm2, heq2, hp2, hl2⟩
  rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl, heq2, hb16]
  rcases hstep 8 0x00000000000000ff (by decide) (by decide) (by decide) m2 _ hm2 hp2 hl2 with
    ⟨hb8, m3, hm3, heq3, hp3, hl3⟩
  rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, heq3, hb8]
  rcases hstep 4 0x000000000000000f (by decide) (by decide) (by decide) m3 _ hm3 hp3 hl3 with
    ⟨hb4, m4, hm4, heq4, hp4, hl4⟩
  rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, heq4, hb4]
  rcases hstep 2 0x0000000000000003 (by decide) (by decide) (by decide) m4 _ hm4 hp4 hl4 with
    ⟨hb2, m5, hm5, heq5, hp5, hl5⟩
  rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, heq5, hb2]
  rcases hstep 1 0x0000000000000001 (by decide) (by decide) (by decide) m5 _ hm5 hp5 hl5 with
    ⟨hb1, _, _, _, _, _⟩
  rw [hb1]

private theorem ctz64_le_64 (x : UInt64) : (ctz64 x).toNat ≤ 64 := by
  dsimp only [ctz64]
  by_cases hx : (x == 0) = true
  · simp [hx]
  · have hxf : (x == 0) = false := Bool.eq_false_iff.mpr hx
    simp only [hxf, Bool.false_eq_true, ↓reduceIte]
    have hstep : ∀ (acc : UInt64) (k : Nat) (b : Bool) (bound : Nat),
        acc.toNat ≤ bound → bound + k ≤ 64 →
        (if b then acc + UInt64.ofNat k else acc).toNat ≤ bound + k := by
      intro acc k b bound hacc hbd
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, UInt64.toNat_add, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : acc.toNat + k < 2 ^ 64)]
        omega
    let b1 := (x &&& 0x00000000ffffffff == 0)
    let y1 := if b1 then x >>> 32 else x
    let n1 : UInt64 := if b1 then 0 + 32 else 0
    let b2 := (y1 &&& 0x000000000000ffff == 0)
    let y2 := if b2 then y1 >>> 16 else y1
    let n2 := if b2 then n1 + 16 else n1
    let b3 := (y2 &&& 0x00000000000000ff == 0)
    let y3 := if b3 then y2 >>> 8 else y2
    let n3 := if b3 then n2 + 8 else n2
    let b4 := (y3 &&& 0x000000000000000f == 0)
    let y4 := if b4 then y3 >>> 4 else y3
    let n4 := if b4 then n3 + 4 else n3
    let b5 := (y4 &&& 0x0000000000000003 == 0)
    let y5 := if b5 then y4 >>> 2 else y4
    let n5 := if b5 then n4 + 2 else n4
    let b6 := (y5 &&& 0x0000000000000001 == 0)
    have h1 : n1.toNat ≤ 32 := hstep 0 32 b1 0 (by decide) (by decide)
    have h2 : n2.toNat ≤ 48 := hstep n1 16 b2 32 h1 (by decide)
    have h3 : n3.toNat ≤ 56 := hstep n2 8 b3 48 h2 (by decide)
    have h4 : n4.toNat ≤ 60 := hstep n3 4 b4 56 h3 (by decide)
    have h5 : n5.toNat ≤ 62 := hstep n4 2 b5 60 h4 (by decide)
    have h6 := hstep n5 1 b6 62 h5 (by decide)
    exact Nat.le_trans h6 (by decide)

private theorem ctz64_or_pow2_eq_evalCtz {n : Nat} (hn0 : 0 < n) (hn : n < 64) (va : BitVec n) :
    ctz64 (encVal (t := .bits n) va ||| ((1 : UInt64) <<< n.toUInt64)) =
      evalCtz (UInt8.ofNat n) (enc (.bits n) va) := by
  by_cases ha0 : va = 0#n
  · subst ha0
    have hz : encVal (t := .bits n) (0#n) = 0 := by
      apply UInt64.toNat.inj; rw [encVal_bits_toNat (by omega)]; rfl
    have hz' : enc (.bits n) (0#n) = 0 := by rw [← encVal_eq_enc]; exact hz
    rw [hz, hz', UInt64.zero_or]
    have hctz := ctz64_pow2_eq ⟨n, hn⟩
    dsimp only at hctz
    rw [hctz]
    dsimp only [evalCtz]
    rw [show ctz64 0 = 64 by decide, u8_ofNat_toUInt64 (by omega)]
    have hgt : (64 : UInt64) > UInt64.ofNat n := by
      rw [show ((64 : UInt64) > UInt64.ofNat n) = ((UInt64.ofNat n).toNat < (64 : UInt64).toNat)
        from rfl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
        show (64 : UInt64).toNat = 64 by decide]
      exact hn
    simp [hgt]
  · have hpos : 0 < (encVal (t := .bits n) va).toNat := by
      rw [encVal_bits_toNat (by omega)]
      exact Nat.pos_of_ne_zero (fun h => ha0 (BitVec.eq_of_toNat_eq h))
    have hlt : (encVal (t := .bits n) va).toNat < 2 ^ n := by
      rw [encVal_bits_toNat (by omega)]; exact va.isLt
    rw [ctz64_or_pow2_eq_self hn _ hpos hlt]
    have hlt_n : (evalCtz (UInt8.ofNat n) (enc (.bits n) va)).toNat < n := by
      rw [evalCtz_eq_ctzAux hn0 (by omega) va, ctzAux_eq (by omega) va,
        enc_bits_toNat (by omega), BitVec.toNat_clz]
      have hrev : va.reverse ≠ 0 := by
        intro hr
        apply ha0
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_zero]
        have h1 := congrArg (fun x : BitVec n => x[n - 1 - i]'(by omega)) hr
        rw [BitVec.getElem_reverse, BitVec.getMsbD_eq_getLsbD,
          show (0 : BitVec n)[n - 1 - i]'(by omega) = false from BitVec.getElem_zero _] at h1
        simp only [show n - 1 - i < n by omega, decide_true, Bool.true_and,
          show n - 1 - (n - 1 - i) = i by omega] at h1
        rw [← BitVec.getLsbD_eq_getElem hi]
        exact h1
      have hne : va.reverse.toNat ≠ 0 := fun h => hrev (BitVec.eq_of_toNat_eq h)
      have hlog : va.reverse.toNat.log2 < n := (Nat.log2_lt hne).mpr va.reverse.isLt
      rw [ite_eq_right (fun h => absurd h hrev)]
      omega
    dsimp only [evalCtz] at hlt_n ⊢
    rw [encVal_eq_enc]
    by_cases hgt : ctz64 (enc (.bits n) va) > (UInt8.ofNat n).toUInt64
    · exfalso
      simp only [hgt, ↓reduceIte] at hlt_n
      rw [u8_ofNat_toUInt64 (by omega), UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at hlt_n
      omega
    · simp [hgt]

/-! ## Shift Cases (`shl`, `lshr`, `ashr`) -/

private theorem emitOp_shift_shl {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t])
    (hsup : opRB64Supported (.shl t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.shl t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.shl t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.shl t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.shl t, (a, b, ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.shl t, (a, b, ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.shl t) (a, b, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.shl t) (opRB64Supported_eq (.shl t) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
  rcases evalArgs_two hxs with ⟨ha, hb⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  cases t with
  | bool =>
    rw [opReqSlots_shl_bool] at hreq
    have hval : encVal vr = encVal va := by
      have h0 : shlWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
      rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
      rw [← h0]; cases va <;> cases vb <;> decide
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hlen ha
  | bits n =>
    rw [opReqSlots_shl_bits] at hreq
    simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
    have hsim' : shlWord n (encVal va) (encVal vb) = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hreq
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      have hsh : (encVal va <<< (encVal vb % UInt64.ofNat n)) &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup]; simpa [shlWord, hne0] using hsim'
      by_cases hn64 : n = 64
      · subst hn64
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hreq
        rw [widthMask_64, u64_and_mask64] at hsh
        exact reachIn_emitShiftFixed h65 s vs 64 a b va vb vr .sll .slli
          (fun x y => x <<< (y &&& 63)) (fun amt x => x <<< (amt &&& 63).toUInt64)
          (fun st _ _ _ hg hga => by have hs := step_of_codeAt_sll hg; rw [hga] at hs; exact hs)
          (fun st _ _ _ hg hga => by have hs := step_of_codeAt_slli hg; rw [hga] at hs; exact hs)
          (by rw [u64_and63_eq_mod64]; exact hsh)
          (by rw [u8_and63_ofNat_toUInt64 (Nat.mod_lt _ (by decide)),
                ← u8_ofNat_toUInt64 (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
                u8_mod_toUInt64 (by decide) (Nat.le_refl 64) vb]; exact hsh)
          hcode hrel hreq hlen ha hb
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        by_cases hn32 : n = 32
        · subst hn32
          simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte] at hreq
          rw [widthMask_32] at hsh
          exact reachIn_emitShiftFixed h65 s vs 32 a b va vb vr .sllzw .sllizw
            (fun x y => (x <<< (y &&& 31)) &&& RB64.mask32)
            (fun amt x => (x <<< (amt &&& 31).toUInt64) &&& RB64.mask32)
            (fun st _ _ _ hg hga => by
              have hs := step_of_codeAt_sllzw hg; rw [hga] at hs; exact hs)
            (fun st _ _ _ hg hga => by
              have hs := step_of_codeAt_sllizw hg; rw [hga] at hs; exact hs)
            (by rw [u64_and31_eq_mod32]; exact hsh)
            (by rw [u8_and31_ofNat_toUInt64 (Nat.mod_lt _ (by decide)),
                  ← u8_ofNat_toUInt64 (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
                  u8_mod_toUInt64 (by decide) (by decide) vb]; exact hsh)
            hcode hrel hreq hlen ha hb
        · have hne32 : (n == 32) = false := beq_false_of_ne hn32
          simp only [hne0, hne32, hne64, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hreq
          have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
          cases b with
          | imm c =>
            let code : List RB64.Instr :=
              let d := UInt16.ofNat vs.length
              if n == 0 then [.movi d 0]
              else if n == 64 then QbeToRB64.emitShiftFixed vs.length n a (.imm c) .sll .slli
              else if n == 32 then QbeToRB64.emitShiftFixed vs.length n a (.imm c) .sllzw .sllizw
              else
                let (pre, sa, _) := QbeToRB64.materializeArg vs.length vs.length a
                pre ++ [.slli d sa (UInt8.ofNat (c.toNat % n)), .andi d d (widthMask n)]
            change RB64.CodeSliceAt R.code s.pc code at hcode
            change ∃ frame', RB64.ReachIn R code.length s
              { s with pc := s.pc + code.length, frame := frame' } ∧ _
            dsimp only [code] at hcode ⊢
            simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            dsimp only [evalArg] at hb; injection hb with hb; subst hb
            have hca := argImmCost_le_one a
            rcases reachIn_materializeArg (codeSliceAt_append_left hcode) hrel ha (Nat.le_refl _)
                (by omega) h65 hlen with ⟨f1, hr1, hflen1, _, hpres1, hga, _, _⟩
            rcases codeSliceAt_cons.mp (codeSliceAt_append_right hcode) with ⟨hg1, hrest⟩
            let m1 := QbeToRB64.materializeArg vs.length vs.length a
            let s1 : AVM.State := { s with pc := s.pc + m1.1.length, frame := f1 }
            have hs1 := step_of_codeAt_slli (s := s1) hg1
            have hbm : c.toNat % n < n := Nat.mod_lt _ hpos
            have hamt : (UInt8.ofNat (c.toNat % n) &&& 63).toUInt64 =
                encVal (t := .bits n) c % UInt64.ofNat n := by
              rw [u8_and63_ofNat_toUInt64 (by omega),
                ← u8_ofNat_toUInt64 (by omega), u8_mod_toUInt64 hpos hsup c]
            rw [show s1.frame = f1 from rfl, hga, hamt] at hs1
            let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length)
              (encVal va <<< (encVal c % UInt64.ofNat n))
            have hr12 : RB64.ReachIn R (m1.1.length + 1) s
                { s with pc := s.pc + (m1.1.length + 1), frame := f2 } := by
              simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 (reachIn_step hs1)
            have hcAnd : RB64.CodeSliceAt R.code (s.pc + (m1.1.length + 1))
                [.andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (widthMask n)] := by
              simpa only [Nat.add_assoc] using hrest
            let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + 1), frame := f2 }
            have hs2 := step_of_codeAt_andi (s := s2) (codeSliceAt_singleton_get hcAnd)
            have hfg : AVM.frameGet f2 (UInt16.ofNat vs.length) =
                encVal va <<< (encVal c % UInt64.ofNat n) :=
              frameGet_frameSet_self _ (by omega)
            rw [show s2.frame = f2 from rfl, hfg, hsh] at hs2
            let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length) (encVal vr)
            have hpres3 : ∀ k, k < vs.length → f3[k]? = s.frame[k]? := fun k hk =>
              (frameSet_getElem?_ne _ (by omega)).trans
                ((frameSet_getElem?_ne _ (by omega)).trans (hpres1 k hk))
            have hv3 : f3[vs.length]? = some (encVal vr) := by
              simpa only [hdu] using frameSet_getElem?_self (f := f2)
                (s := UInt16.ofNat vs.length) (encVal vr) (by rw [frameSet_length, hflen1]; omega)
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact ⟨f3, by simpa only [s2,
              Nat.add_assoc] using reachIn_trans hr12 (reachIn_step hs2),
              by rw [frameSet_length, frameSet_length, hflen1], by omega,
              envRel_push1 hrel (by rw [frameSet_length, frameSet_length, hflen1, hlen])
                (by omega) (by omega) hpres3 vr hv3,
              hpres3⟩
          | var j =>
            let code : List RB64.Instr :=
              let d := UInt16.ofNat vs.length
              if n == 0 then [.movi d 0]
              else if n == 64 then QbeToRB64.emitShiftFixed vs.length n a (.var j) .sll .slli
              else if n == 32 then QbeToRB64.emitShiftFixed vs.length n a (.var j) .sllzw .sllizw
              else
                let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
                let (pre2, sb, sc2) :=
                  QbeToRB64.materializeArg vs.length sc1 (.var j : Arg K (.bits n))
                let tn := UInt16.ofNat sc2
                pre1 ++ pre2 ++ [.movi tn n.toUInt64, .uremt tn sb tn, .sll d sa tn,
                  .andi d d (widthMask n)]
            change RB64.CodeSliceAt R.code s.pc code at hcode
            change ∃ frame', RB64.ReachIn R code.length s
              { s with pc := s.pc + code.length, frame := frame' } ∧ _
            dsimp only [code] at hcode ⊢
            simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            have hca := argImmCost_le_one a
            let m1 := QbeToRB64.materializeArg vs.length (vs.length + 1) a
            let m2 := QbeToRB64.materializeArg vs.length m1.2.2 (.var j : Arg K (.bits n))
            let tn := UInt16.ofNat m2.2.2
            have hcode' : RB64.CodeSliceAt R.code s.pc
                ((m1.1 ++ m2.1) ++ [.movi tn n.toUInt64, .uremt tn m2.2.1 tn,
                  .sll (UInt16.ofNat vs.length) m1.2.1 tn,
                  .andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (widthMask n)]) := by
              simpa only [List.append_assoc] using hcode
            have hcb0 : argImmCost (.var j : Arg K (.bits n)) = 0 := rfl
            rcases reachIn_mat2 a (.var j) va vb (codeSliceAt_append_left hcode') hrel ha hb
                (by omega) (by rw [hcb0]; omega) h65 hlen with
              ⟨f2, hr2, hflen2, _, hpres2, hga, hgb, hlt1, hlt2, hsc2⟩
            have hsc2' : m2.2.2 = vs.length + 1 + argImmCost a := by
              change _ = vs.length + 1 + argImmCost a + 0 at hsc2; omega
            have htn : tn.toNat = m2.2.2 := u16_toNat_ofNat_lt (by omega)
            have hm12 : m1.2.2 = m2.2.2 := rfl
            have hne_tn_a : tn.toNat ≠ m1.2.1.toNat := by
              have : m1.2.1.toNat < m1.2.2 := hlt1
              omega
            have hne_tn_b : tn.toNat ≠ m2.2.1.toNat := by
              have : m2.2.1.toNat < m2.2.2 := hlt2
              omega
            have hcTail := codeSliceAt_append_right hcode'
            rw [List.length_append] at hcTail
            rcases codeSliceAt_cons.mp hcTail with ⟨hg0, hc1⟩
            rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
            rcases codeSliceAt_cons.mp hc2 with ⟨hg2, hc3⟩
            have hg3 := codeSliceAt_singleton_get hc3
            let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
            have hs0 := step_of_codeAt_movi (s := s2) hg0
            let f3 := AVM.frameSet f2 tn n.toUInt64
            let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
            have hs1 := step_of_codeAt_uremt (s :=
              s3) (by simpa only [s3, s2, Nat.add_assoc] using hg1)
            have hnz : (n.toUInt64 == 0) = false := by
              apply beq_false_of_ne; intro h
              have := congrArg UInt64.toNat h
              rw [nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat', UInt64.toNat_zero,
                Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at this
              omega
            have htn3 : AVM.frameGet f3 tn = n.toUInt64 := frameGet_frameSet_self _ (by omega)
            have hgb3 : AVM.frameGet f3 m2.2.1 = encVal vb := by
              rw [frameGet_frameSet_ne _ hne_tn_b, hgb]
            rw [show s3.frame = f3 from rfl, htn3, hgb3, hnz] at hs1
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1
            let remv := encVal vb % n.toUInt64
            let f4 := AVM.frameSet f3 tn remv
            let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
            have hs2 := step_of_codeAt_sll (s :=
              s4) (by simpa only [s4, s3, s2, Nat.add_assoc] using hg2)
            have htn4 : AVM.frameGet f4 tn = remv :=
              frameGet_frameSet_self _ (by rw [frameSet_length, hflen2]; omega)
            have hga4 : AVM.frameGet f4 m1.2.1 = encVal va := by
              rw [frameGet_frameSet_ne _ hne_tn_a, frameGet_frameSet_ne _ hne_tn_a, hga]
            have hrem_lt : remv.toNat < 64 := by
              dsimp only [remv]
              rw [UInt64.toNat_mod, nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat',
                Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
              exact Nat.lt_trans (Nat.mod_lt _ hpos) (by omega)
            rw [show s4.frame = f4 from rfl, hga4, htn4, u64_and63_of_lt hrem_lt] at hs2
            let f5 := AVM.frameSet f4 (UInt16.ofNat vs.length) (encVal va <<< remv)
            let s5 : AVM.State := { s4 with pc := s4.pc + 1, frame := f5 }
            have hs3 := step_of_codeAt_andi (s :=
              s5) (by simpa only [s5, s4, s3, s2, Nat.add_assoc] using hg3)
            have hd5 : AVM.frameGet f5 (UInt16.ofNat vs.length) = encVal va <<< remv :=
              frameGet_frameSet_self _ (by rw [frameSet_length, frameSet_length, hflen2]; omega)
            have hsh' : (encVal va <<< remv) &&& widthMask n = encVal vr := by
              dsimp only [remv]; rw [nat_toUInt64_eq_ofNat]; exact hsh
            rw [show s5.frame = f5 from rfl, hd5, hsh'] at hs3
            let f6 := AVM.frameSet f5 (UInt16.ofNat vs.length) (encVal vr)
            have hrAll := reachIn_trans hr2 (reachIn_trans (reachIn_step hs0)
              (reachIn_trans (reachIn_step hs1)
                (reachIn_trans (reachIn_step hs2) (reachIn_step hs3))))
            have hpres6 : ∀ k, k < vs.length → f6[k]? = s.frame[k]? := fun k hk =>
              (frameSet_getElem?_ne _ (by omega)).trans
                ((frameSet_getElem?_ne _ (by omega)).trans
                  ((frameSet_getElem?_ne _ (by omega)).trans
                    ((frameSet_getElem?_ne _ (by omega)).trans (hpres2 k (by omega)))))
            have hv6 : f6[vs.length]? = some (encVal vr) := by
              simpa only [hdu] using frameSet_getElem?_self (f := f5)
                (s := UInt16.ofNat vs.length) (encVal vr)
                (by rw [frameSet_length, frameSet_length, frameSet_length, hflen2]; omega)
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact ⟨f6, by simpa only [s5, s4, s3, s2, Nat.add_assoc] using hrAll,
              by simp only [f6, f5, f4, f3, frameSet_length, hflen2], by omega,
              envRel_push1 hrel (by simp only [f6, f5, f4, f3, frameSet_length, hflen2, hlen])
                (by omega) (by omega) hpres6 vr hv6,
              hpres6⟩
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

private theorem emitOp_shift_lshr {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t])
    (hsup : opRB64Supported (.lshr t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.lshr t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.lshr t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.lshr t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.lshr t, (a, b, ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.lshr t, (a, b, ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.lshr t) (a, b, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.lshr t) (opRB64Supported_eq (.lshr t) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
  rcases evalArgs_two hxs with ⟨ha, hb⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  cases t with
  | bool =>
    rw [opReqSlots_lshr_bool] at hreq
    have hval : encVal vr = encVal va := by
      have h0 : lshrWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
      rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
      rw [← h0]; cases va <;> cases vb <;> decide
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hlen ha
  | bits n =>
    rw [opReqSlots_lshr_bits] at hreq
    simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
    have hsim' : lshrWord n (encVal va) (encVal vb) = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hreq
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      have hsh : encVal va >>> (encVal vb % UInt64.ofNat n) = encVal vr := by
        simpa [lshrWord, hne0] using hsim'
      by_cases hn64 : n = 64
      · subst hn64
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hreq
        exact reachIn_emitShiftFixed h65 s vs 64 a b va vb vr .srl .srli
          (fun x y => x >>> (y &&& 63)) (fun amt x => x >>> (amt &&& 63).toUInt64)
          (fun st _ _ _ hg hga => by have hs := step_of_codeAt_srl hg; rw [hga] at hs; exact hs)
          (fun st _ _ _ hg hga => by have hs := step_of_codeAt_srli hg; rw [hga] at hs; exact hs)
          (by rw [u64_and63_eq_mod64]; exact hsh)
          (by rw [u8_and63_ofNat_toUInt64 (Nat.mod_lt _ (by decide)),
                ← u8_ofNat_toUInt64 (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
                u8_mod_toUInt64 (by decide) (Nat.le_refl 64) vb]; exact hsh)
          hcode hrel hreq hlen ha hb
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        by_cases hn32 : n = 32
        · subst hn32
          simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte] at hreq
          exact reachIn_emitShiftFixed h65 s vs 32 a b va vb vr .srlzw .srli
            (fun x y => x >>> (y &&& 31)) (fun amt x => x >>> (amt &&& 63).toUInt64)
            (fun st _ _ _ hg hga => by
              have hs := step_of_codeAt_srlzw hg; rw [hga] at hs; exact hs)
            (fun st _ _ _ hg hga => by
              have hs := step_of_codeAt_srli hg; rw [hga] at hs; exact hs)
            (by rw [u64_and31_eq_mod32]; exact hsh)
            (by rw [u8_and63_ofNat_toUInt64 (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
                  ← u8_ofNat_toUInt64 (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
                  u8_mod_toUInt64 (by decide) (by decide) vb]; exact hsh)
            hcode hrel hreq hlen ha hb
        · have hne32 : (n == 32) = false := beq_false_of_ne hn32
          simp only [hne0, hne32, hne64, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hreq
          have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
          cases b with
          | imm c =>
            let code : List RB64.Instr :=
              let d := UInt16.ofNat vs.length
              if n == 0 then [.movi d 0]
              else if n == 64 then QbeToRB64.emitShiftFixed vs.length n a (.imm c) .srl .srli
              else if n == 32 then QbeToRB64.emitShiftFixed vs.length n a (.imm c) .srlzw .srli
              else
                let (pre, sa, _) := QbeToRB64.materializeArg vs.length vs.length a
                pre ++ [.srli d sa (UInt8.ofNat (c.toNat % n))]
            change RB64.CodeSliceAt R.code s.pc code at hcode
            change ∃ frame', RB64.ReachIn R code.length s
              { s with pc := s.pc + code.length, frame := frame' } ∧ _
            dsimp only [code] at hcode ⊢
            simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            dsimp only [evalArg] at hb; injection hb with hb; subst hb
            have hca := argImmCost_le_one a
            rcases reachIn_materializeArg (codeSliceAt_append_left hcode) hrel ha (Nat.le_refl _)
                (by omega) h65 hlen with ⟨f1, hr1, hflen1, _, hpres1, hga, _, _⟩
            let m1 := QbeToRB64.materializeArg vs.length vs.length a
            let s1 : AVM.State := { s with pc := s.pc + m1.1.length, frame := f1 }
            have hs1 := step_of_codeAt_srli (s := s1)
              (codeSliceAt_singleton_get (codeSliceAt_append_right hcode))
            have hbm : c.toNat % n < n := Nat.mod_lt _ hpos
            have hamt : (UInt8.ofNat (c.toNat % n) &&& 63).toUInt64 =
                encVal (t := .bits n) c % UInt64.ofNat n := by
              rw [u8_and63_ofNat_toUInt64 (by omega),
                ← u8_ofNat_toUInt64 (by omega), u8_mod_toUInt64 hpos hsup c]
            rw [show s1.frame = f1 from rfl, hga, hamt, hsh] at hs1
            let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (encVal vr)
            have hpres2 : ∀ k, k < vs.length → f2[k]? = s.frame[k]? := fun k hk =>
              (frameSet_getElem?_ne _ (by omega)).trans (hpres1 k hk)
            have hv2 : f2[vs.length]? = some (encVal vr) := by
              simpa only [hdu] using frameSet_getElem?_self (f := f1)
                (s := UInt16.ofNat vs.length) (encVal vr) (by omega)
            simp only [List.length_append, List.length_singleton]
            exact ⟨f2, by simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 (reachIn_step hs1),
              by rw [frameSet_length, hflen1], by omega,
              envRel_push1 hrel (by rw [frameSet_length, hflen1, hlen]) (by omega) (by omega)
                hpres2 vr hv2,
              hpres2⟩
          | var j =>
            let code : List RB64.Instr :=
              let d := UInt16.ofNat vs.length
              if n == 0 then [.movi d 0]
              else if n == 64 then QbeToRB64.emitShiftFixed vs.length n a (.var j) .srl .srli
              else if n == 32 then QbeToRB64.emitShiftFixed vs.length n a (.var j) .srlzw .srli
              else
                let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
                let (pre2, sb, sc2) :=
                  QbeToRB64.materializeArg vs.length sc1 (.var j : Arg K (.bits n))
                let tn := UInt16.ofNat sc2
                pre1 ++ pre2 ++ [.movi tn n.toUInt64, .uremt tn sb tn, .srl d sa tn]
            change RB64.CodeSliceAt R.code s.pc code at hcode
            change ∃ frame', RB64.ReachIn R code.length s
              { s with pc := s.pc + code.length, frame := frame' } ∧ _
            dsimp only [code] at hcode ⊢
            simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            have hca := argImmCost_le_one a
            let m1 := QbeToRB64.materializeArg vs.length (vs.length + 1) a
            let m2 := QbeToRB64.materializeArg vs.length m1.2.2 (.var j : Arg K (.bits n))
            let tn := UInt16.ofNat m2.2.2
            have hcode' : RB64.CodeSliceAt R.code s.pc
                ((m1.1 ++ m2.1) ++ [.movi tn n.toUInt64, .uremt tn m2.2.1 tn,
                  .srl (UInt16.ofNat vs.length) m1.2.1 tn]) := by
              simpa only [List.append_assoc] using hcode
            have hcb0 : argImmCost (.var j : Arg K (.bits n)) = 0 := rfl
            rcases reachIn_mat2 a (.var j) va vb (codeSliceAt_append_left hcode') hrel ha hb
                (by omega) (by rw [hcb0]; omega) h65 hlen with
              ⟨f2, hr2, hflen2, _, hpres2, hga, hgb, hlt1, hlt2, hsc2⟩
            have hsc2' : m2.2.2 = vs.length + 1 + argImmCost a := by
              change _ = vs.length + 1 + argImmCost a + 0 at hsc2; omega
            have htn : tn.toNat = m2.2.2 := u16_toNat_ofNat_lt (by omega)
            have hm12 : m1.2.2 = m2.2.2 := rfl
            have hne_tn_a : tn.toNat ≠ m1.2.1.toNat := by
              have : m1.2.1.toNat < m1.2.2 := hlt1
              omega
            have hne_tn_b : tn.toNat ≠ m2.2.1.toNat := by
              have : m2.2.1.toNat < m2.2.2 := hlt2
              omega
            have hcTail := codeSliceAt_append_right hcode'
            rw [List.length_append] at hcTail
            rcases codeSliceAt_cons.mp hcTail with ⟨hg0, hc1⟩
            rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
            have hg2 := codeSliceAt_singleton_get hc2
            let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
            have hs0 := step_of_codeAt_movi (s := s2) hg0
            let f3 := AVM.frameSet f2 tn n.toUInt64
            let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
            have hs1 := step_of_codeAt_uremt (s :=
              s3) (by simpa only [s3, s2, Nat.add_assoc] using hg1)
            have hnz : (n.toUInt64 == 0) = false := by
              apply beq_false_of_ne; intro h
              have := congrArg UInt64.toNat h
              rw [nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat', UInt64.toNat_zero,
                Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at this
              omega
            have htn3 : AVM.frameGet f3 tn = n.toUInt64 := frameGet_frameSet_self _ (by omega)
            have hgb3 : AVM.frameGet f3 m2.2.1 = encVal vb := by
              rw [frameGet_frameSet_ne _ hne_tn_b, hgb]
            rw [show s3.frame = f3 from rfl, htn3, hgb3, hnz] at hs1
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1
            let remv := encVal vb % n.toUInt64
            let f4 := AVM.frameSet f3 tn remv
            let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
            have hs2 := step_of_codeAt_srl (s :=
              s4) (by simpa only [s4, s3, s2, Nat.add_assoc] using hg2)
            have htn4 : AVM.frameGet f4 tn = remv :=
              frameGet_frameSet_self _ (by rw [frameSet_length, hflen2]; omega)
            have hga4 : AVM.frameGet f4 m1.2.1 = encVal va := by
              rw [frameGet_frameSet_ne _ hne_tn_a, frameGet_frameSet_ne _ hne_tn_a, hga]
            have hrem_lt : remv.toNat < 64 := by
              dsimp only [remv]
              rw [UInt64.toNat_mod, nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat',
                Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
              exact Nat.lt_trans (Nat.mod_lt _ hpos) (by omega)
            rw [show s4.frame = f4 from rfl, hga4, htn4, u64_and63_of_lt hrem_lt] at hs2
            have hsh' : encVal va >>> remv = encVal vr := by
              dsimp only [remv]; rw [nat_toUInt64_eq_ofNat]; exact hsh
            rw [hsh'] at hs2
            let f5 := AVM.frameSet f4 (UInt16.ofNat vs.length) (encVal vr)
            have hrAll := reachIn_trans hr2 (reachIn_trans (reachIn_step hs0)
              (reachIn_trans (reachIn_step hs1) (reachIn_step hs2)))
            have hpres5 : ∀ k, k < vs.length → f5[k]? = s.frame[k]? := fun k hk =>
              (frameSet_getElem?_ne _ (by omega)).trans
                ((frameSet_getElem?_ne _ (by omega)).trans
                  ((frameSet_getElem?_ne _ (by omega)).trans (hpres2 k (by omega))))
            have hv5 : f5[vs.length]? = some (encVal vr) := by
              simpa only [hdu] using frameSet_getElem?_self (f := f4)
                (s := UInt16.ofNat vs.length) (encVal vr)
                (by rw [frameSet_length, frameSet_length, hflen2]; omega)
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact ⟨f5, by simpa only [s4, s3, s2, Nat.add_assoc] using hrAll,
              by simp only [f5, f4, f3, frameSet_length, hflen2], by omega,
              envRel_push1 hrel (by simp only [f5, f4, f3, frameSet_length, hflen2, hlen])
                (by omega) (by omega) hpres5 vr hv5,
              hpres5⟩
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

private theorem emitOp_shift_ashr {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t])
    (hsup : opRB64Supported (.ashr t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.ashr t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.ashr t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.ashr t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.ashr t, (a, b, ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.ashr t, (a, b, ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.ashr t) (a, b, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.ashr t) (opRB64Supported_eq (.ashr t) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
  rcases evalArgs_two hxs with ⟨ha, hb⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  cases t with
  | bool =>
    rw [opReqSlots_ashr_bool] at hreq
    have hval : encVal vr = encVal va := by
      have h0 : ashrWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
      rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
      rw [← h0]; cases va <;> cases vb <;> decide
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hlen ha
  | bits n =>
    rw [opReqSlots_ashr_bits] at hreq
    simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hreq
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      by_cases hn64 : n = 64
      · subst hn64
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hreq
        exact reachIn_emitShiftFixed h65 s vs 64 a b va vb vr .sra .srai evalSra64 evalSrai64
          (fun st _ _ _ hg hga => by have hs := step_of_codeAt_sra hg; rw [hga] at hs; exact hs)
          (fun st _ _ _ hg hga => by have hs := step_of_codeAt_srai hg; rw [hga] at hs; exact hs)
          (by rw [evalSra64_eq_ashrWord64, encVal_eq_enc]; exact hsim.1)
          (by rw [evalSrai64_eq_ashrWord64, encVal_eq_enc]; exact hsim.1)
          hcode hrel hreq hlen ha hb
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        by_cases hn32 : n = 32
        · subst hn32
          simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte] at hreq
          have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
          have hrr : evalSrazw (encVal va) (encVal vb) = encVal vr := by
            rw [evalSrazw_eq_ashrWord32, encVal_eq_enc]; exact hsim.1
          have hri : zext32 (evalSraiw (UInt8.ofNat (vb.toNat % 32)) (encVal va)) = encVal vr := by
            rw [zext32_evalSraiw_eq_ashrWord32, encVal_eq_enc]; exact hsim.1
          cases a with
          | var i =>
            have hga := envRel_lookupV hrel (by omega) ha
            cases b with
            | imm c =>
              dsimp only [evalArg] at hb; injection hb with hb; subst hb
              change RB64.CodeSliceAt R.code s.pc
                [.sraiw (UInt16.ofNat vs.length) (slotOf vs.length i) (UInt8.ofNat (c.toNat % 32)),
                 .zextw (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)] at hcode
              change ∃ frame', RB64.ReachIn R 2 s { s with pc := s.pc + 2, frame := frame' } ∧ _
              rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
              have hs0 := step_of_codeAt_sraiw hg0
              rw [hga] at hs0
              let v1 := evalSraiw (UInt8.ofNat (c.toNat % 32)) (encVal va)
              let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) v1
              let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
              have hs1 := step_of_codeAt_zextw (s := s1) (codeSliceAt_singleton_get hrest)
              have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = v1 :=
                frameGet_frameSet_self _ (by omega)
              rw [show s1.frame = f1 from rfl, hd1, hri] at hs1
              let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (encVal vr)
              have hpres2 : ∀ k, k < vs.length → f2[k]? = s.frame[k]? := fun k hk =>
                (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega))
              have hv2 : f2[vs.length]? = some (encVal vr) := by
                simpa only [hdu] using frameSet_getElem?_self (f := f1)
                  (s := UInt16.ofNat vs.length) (encVal vr) (by rw [frameSet_length, hlen]; omega)
              have hr12 := reachIn_trans (reachIn_step hs0) (reachIn_step hs1)
              exact ⟨f2, by simpa only [s1, Nat.add_assoc] using hr12,
                by rw [frameSet_length, frameSet_length, hlen], by omega,
                envRel_push1 hrel (by rw [frameSet_length, frameSet_length])
                  (by omega) (by omega) hpres2 vr hv2,
                hpres2⟩
            | var j =>
              have hgb := envRel_lookupV hrel (by omega) hb
              change RB64.CodeSliceAt R.code s.pc
                [.srazw (UInt16.ofNat vs.length) (slotOf vs.length i) (slotOf vs.length j)] at hcode
              change ∃ frame', RB64.ReachIn R 1 s { s with pc := s.pc + 1, frame := frame' } ∧ _
              have hs0 := step_of_codeAt_srazw (codeSliceAt_singleton_get hcode)
              rw [hga, hgb, hrr] at hs0
              let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal vr)
              have hpres1 : ∀ k, k < vs.length → f1[k]? = s.frame[k]? := fun k hk =>
                frameSet_getElem?_ne _ (by omega)
              have hv1 : f1[vs.length]? = some (encVal vr) := by
                simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
                  (s := UInt16.ofNat vs.length) (encVal vr) (by omega)
              exact ⟨f1, reachIn_step hs0, by rw [frameSet_length, hlen], by omega,
                envRel_push1 hrel (by rw [frameSet_length]) (by omega) (by omega)
                  hpres1 vr hv1,
                hpres1⟩
          | imm c1 =>
            dsimp only [evalArg] at ha; injection ha with ha; subst ha
            cases b with
            | imm c2 =>
              dsimp only [evalArg] at hb; injection hb with hb; subst hb
              change RB64.CodeSliceAt R.code s.pc
                [.movi (UInt16.ofNat vs.length) (encVal c1),
                 .sraiw (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
                   (UInt8.ofNat (c2.toNat % 32)),
                 .zextw (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)] at hcode
              change ∃ frame', RB64.ReachIn R 3 s { s with pc := s.pc + 3, frame := frame' } ∧ _
              rcases codeSliceAt_cons.mp hcode with ⟨hg0, hc1⟩
              rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
              have hs0 := step_of_codeAt_movi hg0
              let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal c1)
              let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
              have hs1 := step_of_codeAt_sraiw (s := s1) hg1
              have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = encVal c1 :=
                frameGet_frameSet_self _ (by omega)
              rw [show s1.frame = f1 from rfl, hd1] at hs1
              let v2 := evalSraiw (UInt8.ofNat (c2.toNat % 32)) (encVal c1)
              let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) v2
              let s2 : AVM.State := { s1 with pc := s1.pc + 1, frame := f2 }
              have hs2 := step_of_codeAt_zextw (s := s2)
                (by simpa only [s2, s1, Nat.add_assoc] using codeSliceAt_singleton_get hc2)
              have hd2 : AVM.frameGet f2 (UInt16.ofNat vs.length) = v2 :=
                frameGet_frameSet_self _ (by rw [frameSet_length, hlen]; omega)
              rw [show s2.frame = f2 from rfl, hd2, hri] at hs2
              let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length) (encVal vr)
              have hpres3 : ∀ k, k < vs.length → f3[k]? = s.frame[k]? := fun k hk =>
                (frameSet_getElem?_ne _ (by omega)).trans
                  ((frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega)))
              have hv3 : f3[vs.length]? = some (encVal vr) := by
                simpa only [hdu] using frameSet_getElem?_self (f := f2)
                  (s := UInt16.ofNat vs.length) (encVal vr)
                  (by rw [frameSet_length, frameSet_length, hlen]; omega)
              have hr123 := reachIn_trans (reachIn_step hs0)
                (reachIn_trans (reachIn_step hs1) (reachIn_step hs2))
              exact ⟨f3, by simpa only [s2, s1, Nat.add_assoc] using hr123,
                by rw [frameSet_length, frameSet_length, frameSet_length, hlen], by omega,
                envRel_push1 hrel (by rw [frameSet_length, frameSet_length, frameSet_length])
                  (by omega) (by omega) hpres3 vr hv3,
                hpres3⟩
            | var j =>
              have hgb := envRel_lookupV hrel (by omega) hb
              have hjlt : (slotOf vs.length j).toNat < vs.length := by
                have hlt : j < vs.length := by
                  dsimp only [evalArg, lookupV] at hb
                  rw [listGet?_eq_getElem?] at hb
                  cases hg : vs[j]? with
                  | none => rw [hg] at hb; cases hb
                  | some _ => exact Nat.lt_of_not_ge (fun hge => by
                      rw [List.getElem?_eq_none hge] at hg; cases hg)
                exact (slotOf_toNat hlt (by omega)).2
              change RB64.CodeSliceAt R.code s.pc
                [.movi (UInt16.ofNat vs.length) (encVal c1),
                 .srazw (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
                   (slotOf vs.length j)] at hcode
              change ∃ frame', RB64.ReachIn R 2 s { s with pc := s.pc + 2, frame := frame' } ∧ _
              rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
              have hs0 := step_of_codeAt_movi hg0
              let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal c1)
              let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
              have hs1 := step_of_codeAt_srazw (s := s1) (codeSliceAt_singleton_get hrest)
              have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = encVal c1 :=
                frameGet_frameSet_self _ (by omega)
              have hgb1 : AVM.frameGet f1 (slotOf vs.length j) = encVal vb := by
                dsimp only [f1]
                rw [frameGet_frameSet_ne _
                  (by omega : (UInt16.ofNat vs.length).toNat ≠ (slotOf vs.length j).toNat), hgb]
              rw [show s1.frame = f1 from rfl, hd1, hgb1, hrr] at hs1
              let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (encVal vr)
              have hpres2 : ∀ k, k < vs.length → f2[k]? = s.frame[k]? := fun k hk =>
                (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega))
              have hv2 : f2[vs.length]? = some (encVal vr) := by
                simpa only [hdu] using frameSet_getElem?_self (f := f1)
                  (s := UInt16.ofNat vs.length) (encVal vr) (by rw [frameSet_length, hlen]; omega)
              have hr12 := reachIn_trans (reachIn_step hs0) (reachIn_step hs1)
              exact ⟨f2, by simpa only [s1, Nat.add_assoc] using hr12,
                by rw [frameSet_length, frameSet_length, hlen], by omega,
                envRel_push1 hrel (by rw [frameSet_length, frameSet_length])
                  (by omega) (by omega) hpres2 vr hv2,
                hpres2⟩
        · have hne32 : (n == 32) = false := beq_false_of_ne hn32
          simp only [hne0, hne32, hne64, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hreq
          have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
          let sh := UInt8.ofNat (64 - n)
          have hsh63 : (sh &&& 63).toUInt64 = sh.toUInt64 := by
            rw [u8_and63_ofNat_toUInt64 (by omega), u8_ofNat_toUInt64 (by omega)]
          cases b with
          | imm c =>
            have hcode_eq : QbeToRB64.emitOp vs.length ⟨.ashr (.bits n), (a, .imm c, ())⟩ =
                let d := UInt16.ofNat vs.length
                let amt := UInt8.ofNat (c.toNat % n)
                let m := QbeToRB64.materializeArg vs.length vs.length a
                m.1 ++ [.slli d m.2.1 sh, .srai d d (sh + amt), .andi d d (widthMask n)] := by
              change (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _) = _
              simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte]; rfl
            rw [hcode_eq] at hcode ⊢
            dsimp only [evalArg] at hb; injection hb with hb; subst hb
            have hca := argImmCost_le_one a
            rcases reachIn_materializeArg (codeSliceAt_append_left hcode) hrel ha (Nat.le_refl _)
                (by omega) h65 hlen with ⟨f1, hr1, hflen1, _, hpres1, hga, _, _⟩
            rcases codeSliceAt_cons.mp (codeSliceAt_append_right hcode) with ⟨hg0, hc1⟩
            rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
            have hg2 := codeSliceAt_singleton_get hc2
            let m1 := QbeToRB64.materializeArg vs.length vs.length a
            let s1 : AVM.State := { s with pc := s.pc + m1.1.length, frame := f1 }
            have hs0 := step_of_codeAt_slli (s := s1) hg0
            rw [show s1.frame = f1 from rfl, hga, hsh63] at hs0
            let v1 := encVal va <<< sh.toUInt64
            let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) v1
            let s2 : AVM.State := { s1 with pc := s1.pc + 1, frame := f2 }
            have hs1 := step_of_codeAt_srai (s :=
              s2) (by simpa only [s2, s1, Nat.add_assoc] using hg1)
            have hd2 : AVM.frameGet f2 (UInt16.ofNat vs.length) = v1 :=
              frameGet_frameSet_self _ (by omega)
            rw [show s2.frame = f2 from rfl, hd2] at hs1
            let amt := UInt8.ofNat (c.toNat % n)
            have hsum_lt : (64 - n) + c.toNat % n < 64 := by
              have := Nat.mod_lt c.toNat hpos; omega
            have hsh_add : ((sh + amt) &&& 63).toUInt64 = sh.toUInt64 + amt.toUInt64 := by
              apply UInt64.toNat.inj
              rw [UInt8.toNat_toUInt64, UInt8.toNat_and, UInt8.toNat_add,
                UInt8.toNat_ofNat', UInt8.toNat_ofNat',
                Nat.mod_eq_of_lt (by omega : 64 - n < 2 ^ 8),
                Nat.mod_eq_of_lt (by omega : c.toNat % n < 2 ^ 8),
                Nat.mod_eq_of_lt (by omega : 64 - n + c.toNat % n < 2 ^ 8),
                show (63 : UInt8).toNat = 2 ^ 6 - 1 by decide,
                Nat.and_two_pow_sub_one_eq_mod,
                  Nat.mod_eq_of_lt (by omega : 64 - n + c.toNat % n < 2 ^ 6),
                UInt64.toNat_add, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64,
                UInt8.toNat_ofNat', UInt8.toNat_ofNat',
                Nat.mod_eq_of_lt (by omega : 64 - n < 2 ^ 8),
                Nat.mod_eq_of_lt (by omega : c.toNat % n < 2 ^ 8),
                Nat.mod_eq_of_lt (by omega : 64 - n + c.toNat % n < 2 ^ 64)]
            let v2 := evalSrai64 (sh + amt) v1
            let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length) v2
            let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
            have hs2 := step_of_codeAt_andi (s := s3)
              (by simpa only [s3, s2, s1, Nat.add_assoc] using hg2)
            have hd3 : AVM.frameGet f3 (UInt16.ofNat vs.length) = v2 :=
              frameGet_frameSet_self _ (by rw [frameSet_length, hflen1]; omega)
            have hres : v2 &&& widthMask n = encVal vr := by
              have h0 := evalAshrI_eq_ashrWord hpos hsup va c
              rw [← encVal_eq_enc va, ← encVal_eq_enc c] at h0
              have hs0 : ashrWord n (encVal va) (encVal c) = encVal vr := by
                rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
              rw [hs0] at h0
              rw [← h0]
              dsimp only [v2, v1, evalSrai64, evalAshrI]
              rw [hsh_add]
            rw [show s3.frame = f3 from rfl, hd3, hres] at hs2
            let f4 := AVM.frameSet f3 (UInt16.ofNat vs.length) (encVal vr)
            have hrAll := reachIn_trans hr1 (reachIn_trans (reachIn_step hs0)
              (reachIn_trans (reachIn_step hs1) (reachIn_step hs2)))
            have hpres4 : ∀ k, k < vs.length → f4[k]? = s.frame[k]? := fun k hk =>
              (frameSet_getElem?_ne _ (by omega)).trans
                ((frameSet_getElem?_ne _ (by omega)).trans
                  ((frameSet_getElem?_ne _ (by omega)).trans (hpres1 k hk)))
            have hv4 : f4[vs.length]? = some (encVal vr) := by
              simpa only [hdu] using frameSet_getElem?_self (f := f3)
                (s := UInt16.ofNat vs.length) (encVal vr)
                (by rw [frameSet_length, frameSet_length, hflen1]; omega)
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact ⟨f4, by simpa only [s3, s2, s1, Nat.add_assoc] using hrAll,
              by simp only [f4, f3, f2, frameSet_length, hflen1], by omega,
              envRel_push1 hrel (by simp only [f4, f3, f2, frameSet_length, hflen1, hlen])
                (by omega) (by omega) hpres4 vr hv4,
              hpres4⟩
          | var j =>
            have hcode_eq : QbeToRB64.emitOp vs.length ⟨.ashr (.bits n), (a, .var j, ())⟩ =
                let d := UInt16.ofNat vs.length
                let m1 := QbeToRB64.materializeArg vs.length (vs.length + 1) a
                let m2 := QbeToRB64.materializeArg vs.length m1.2.2 (.var j : Arg K (.bits n))
                let tn := UInt16.ofNat m2.2.2
                m1.1 ++ m2.1 ++ [.slli d m1.2.1 sh, .srai d d sh, .movi tn n.toUInt64,
                  .uremt tn m2.2.1 tn, .sra d d tn, .andi d d (widthMask n)] := by
              change (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _) = _
              simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte]; rfl
            rw [hcode_eq] at hcode ⊢
            have hca := argImmCost_le_one a
            let m1 := QbeToRB64.materializeArg vs.length (vs.length + 1) a
            let m2 := QbeToRB64.materializeArg vs.length m1.2.2 (.var j : Arg K (.bits n))
            let tn := UInt16.ofNat m2.2.2
            let d := UInt16.ofNat vs.length
            have hcode' : RB64.CodeSliceAt R.code s.pc
                ((m1.1 ++ m2.1) ++ [.slli d m1.2.1 sh, .srai d d sh, .movi tn n.toUInt64,
                  .uremt tn m2.2.1 tn, .sra d d tn, .andi d d (widthMask n)]) := by
              simpa only [List.append_assoc] using hcode
            have hcb0 : argImmCost (.var j : Arg K (.bits n)) = 0 := rfl
            rcases reachIn_mat2 a (.var j) va vb (codeSliceAt_append_left hcode') hrel ha hb
                (by omega) (by rw [hcb0]; omega) h65 hlen with
              ⟨f2, hr2, hflen2, _, hpres2, hga, hgb, hlt1, hlt2, hsc2⟩
            have hsc2' : m2.2.2 = vs.length + 1 + argImmCost a := by
              change _ = vs.length + 1 + argImmCost a + 0 at hsc2; omega
            have hdu' : d.toNat = vs.length := hdu
            have htn : tn.toNat = m2.2.2 := u16_toNat_ofNat_lt (by omega)
            have hne_d_b : d.toNat ≠ m2.2.1.toNat := by
              have hjlt := (envRel_evalArg hrel (by omega) hb).2
              dsimp only [m2, QbeToRB64.materializeArg]; omega
            have hne_tn_b : tn.toNat ≠ m2.2.1.toNat := by
              have : m2.2.1.toNat < m2.2.2 := hlt2
              omega
            have hne_tn_d : tn.toNat ≠ d.toNat := by omega
            have hcTail := codeSliceAt_append_right hcode'
            rw [List.length_append] at hcTail
            rcases codeSliceAt_cons.mp hcTail with ⟨hg0, hc1⟩
            rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
            rcases codeSliceAt_cons.mp hc2 with ⟨hg2, hc3⟩
            rcases codeSliceAt_cons.mp hc3 with ⟨hg3, hc4⟩
            rcases codeSliceAt_cons.mp hc4 with ⟨hg4, hc5⟩
            have hg5 := codeSliceAt_singleton_get hc5
            let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
            have hs0 := step_of_codeAt_slli (s := s2) hg0
            rw [show s2.frame = f2 from rfl, hga, hsh63] at hs0
            let f3 := AVM.frameSet f2 d (encVal va <<< sh.toUInt64)
            let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
            have hs1 := step_of_codeAt_srai (s :=
              s3) (by simpa only [s3, s2, Nat.add_assoc] using hg1)
            have hd3 : AVM.frameGet f3 d = encVal va <<< sh.toUInt64 :=
              frameGet_frameSet_self _ (by omega)
            have hsext : evalSrai64 sh (encVal va <<< sh.toUInt64) =
                (sext64 sh (encVal va)).toUInt64 := by
              dsimp only [evalSrai64, sext64]; rw [hsh63]
            rw [show s3.frame = f3 from rfl, hd3, hsext] at hs1
            let sx := (sext64 sh (encVal va)).toUInt64
            let f4 := AVM.frameSet f3 d sx
            let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
            have hs2 := step_of_codeAt_movi (s :=
              s4) (by simpa only [s4, s3, s2, Nat.add_assoc] using hg2)
            let f5 := AVM.frameSet f4 tn n.toUInt64
            let s5 : AVM.State := { s4 with pc := s4.pc + 1, frame := f5 }
            have hs3 := step_of_codeAt_uremt (s := s5)
              (by simpa only [s5, s4, s3, s2, Nat.add_assoc] using hg3)
            have hnz : (n.toUInt64 == 0) = false := by
              apply beq_false_of_ne; intro h
              have := congrArg UInt64.toNat h
              rw [nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat', UInt64.toNat_zero,
                Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at this
              omega
            have htn5 : AVM.frameGet f5 tn = n.toUInt64 :=
              frameGet_frameSet_self _ (by rw [frameSet_length, frameSet_length, hflen2]; omega)
            have hgb5 : AVM.frameGet f5 m2.2.1 = encVal vb := by
              rw [frameGet_frameSet_ne _ hne_tn_b, frameGet_frameSet_ne _ hne_d_b,
                frameGet_frameSet_ne _ hne_d_b, hgb]
            rw [show s5.frame = f5 from rfl, htn5, hgb5, hnz] at hs3
            simp only [Bool.false_eq_true, ↓reduceIte] at hs3
            let remv := encVal vb % n.toUInt64
            let f6 := AVM.frameSet f5 tn remv
            let s6 : AVM.State := { s5 with pc := s5.pc + 1, frame := f6 }
            have hs4 := step_of_codeAt_sra (s := s6)
              (by simpa only [s6, s5, s4, s3, s2, Nat.add_assoc] using hg4)
            have htn6 : AVM.frameGet f6 tn = remv :=
              frameGet_frameSet_self _ (by simp only [f5, f4, f3, frameSet_length, hflen2]; omega)
            have hd6 : AVM.frameGet f6 d = sx := by
              rw [frameGet_frameSet_ne _ hne_tn_d, frameGet_frameSet_ne _ hne_tn_d]
              exact frameGet_frameSet_self _ (by rw [frameSet_length, hflen2]; omega)
            rw [show s6.frame = f6 from rfl, hd6, htn6] at hs4
            let f7 := AVM.frameSet f6 d (evalSra64 sx remv)
            let s7 : AVM.State := { s6 with pc := s6.pc + 1, frame := f7 }
            have hs5 := step_of_codeAt_andi (s := s7)
              (by simpa only [s7, s6, s5, s4, s3, s2, Nat.add_assoc] using hg5)
            have hd7 : AVM.frameGet f7 d = evalSra64 sx remv :=
              frameGet_frameSet_self _
                (by simp only [f6, f5, f4, f3, frameSet_length, hflen2]; omega)
            have hrem_lt : remv.toNat < 64 := by
              dsimp only [remv]
              rw [UInt64.toNat_mod, nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat',
                Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
              exact Nat.lt_trans (Nat.mod_lt _ hpos) (by omega)
            have hres : evalSra64 sx remv &&& widthMask n = encVal vr := by
              dsimp only [evalSra64, sx]
              rw [u64_and63_of_lt hrem_lt, widthMask_eq_mask64 hsup]
              dsimp only [remv]
              rw [nat_toUInt64_eq_ofNat, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]
              have hsx : ((sext64 sh (enc (.bits n) va)).toUInt64).toInt64 =
                  (sextWord n 64 (enc (.bits n) va)).toInt64 := by
                rw [sext64_eq_toInt64_sextWord hpos hsup va]; rfl
              rw [hsx]
              simpa [ashrWord, Ty.wordWidth, hne0] using hsim.1
            rw [show s7.frame = f7 from rfl, hd7, hres] at hs5
            let f8 := AVM.frameSet f7 d (encVal vr)
            have hrAll := reachIn_trans hr2 (reachIn_trans (reachIn_step hs0)
              (reachIn_trans (reachIn_step hs1) (reachIn_trans (reachIn_step hs2)
                (reachIn_trans (reachIn_step hs3) (reachIn_trans (reachIn_step hs4)
                  (reachIn_step hs5))))))
            have hpres8 : ∀ k, k < vs.length → f8[k]? = s.frame[k]? := fun k hk =>
              (frameSet_getElem?_ne _ (by omega)).trans
                ((frameSet_getElem?_ne _ (by omega)).trans
                  ((frameSet_getElem?_ne _ (by omega)).trans
                    ((frameSet_getElem?_ne _ (by omega)).trans
                      ((frameSet_getElem?_ne _ (by omega)).trans
                        ((frameSet_getElem?_ne _ (by omega)).trans (hpres2 k (by omega)))))))
            have hv8 : f8[vs.length]? = some (encVal vr) := by
              simpa only [hdu'] using frameSet_getElem?_self (f := f7) (s := d) (encVal vr)
                (by simp only [f7, f6, f5, f4, f3, frameSet_length, hflen2]; omega)
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact ⟨f8, by simpa only [s7, s6, s5, s4, s3, s2, Nat.add_assoc] using hrAll,
              by simp only [f8, f7, f6, f5, f4, f3, frameSet_length, hflen2], by omega,
              envRel_push1 hrel (by simp only [f8, f7, f6, f5, f4, f3, frameSet_length, hflen2,
                hlen])
                (by omega) (by omega) hpres8 vr hv8,
              hpres8⟩
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

/-! ## Rotate Cases (`rotl`, `rotr`) -/

private theorem reachIn_rot_sub64_imm {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {n : Nat} (hn0 : 0 < n) (hn64 : n < 64)
    (a : Arg K (.bits n)) (va vr : Val (.bits n)) (amt : Nat) (hamt0 : 0 < amt) (hamt : amt < n)
    (isLeft : Bool)
    (hres : ((if isLeft then encVal va <<< UInt64.ofNat amt else encVal va >>> UInt64.ofNat amt) |||
      (if isLeft then encVal va >>> UInt64.ofNat (n - amt)
        else encVal va <<< UInt64.ofNat (n - amt))) &&&
      widthMask n = encVal vr)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (let d := UInt16.ofNat vs.length
       let (pre, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
       let tlo := UInt16.ofNat sc1
       pre ++ [if isLeft then .slli tlo sa (UInt8.ofNat amt) else .srli tlo sa (UInt8.ofNat amt),
               if isLeft then .srli d sa (UInt8.ofNat (n - amt))
                 else .slli d sa (UInt8.ofNat (n - amt)),
               .or d tlo d, .andi d d (widthMask n)]))
    (hrel : EnvRel vs s.frame) (hreq : vs.length + 6 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (ha : evalArg vs a = some va) :
    let d := UInt16.ofNat vs.length
    let (pre, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
    let tlo := UInt16.ofNat sc1
    let code :=
      pre ++ [if isLeft then .slli tlo sa (UInt8.ofNat amt) else .srli tlo sa (UInt8.ofNat amt),
                        if isLeft then .srli d sa (UInt8.ofNat (n - amt))
                          else .slli d sa (UInt8.ofNat (n - amt)),
                        .or d tlo d, .andi d d (widthMask n)]
    ∃ frame',
      RB64.ReachIn R code.length s { s with pc := s.pc + code.length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [.bits n]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  dsimp only at hcode ⊢
  have hca := argImmCost_le_one a
  let m1 := QbeToRB64.materializeArg vs.length (vs.length + 1) a
  rcases reachIn_materializeArg (codeSliceAt_append_left hcode) hrel ha (by omega)
      (by omega) h65 hlen with ⟨f1, hr1, hflen1, _, hpres1, hga, hlt1, hsc1⟩
  let d := UInt16.ofNat vs.length
  let tlo := UInt16.ofNat m1.2.2
  have hsc1' : m1.2.2 = vs.length + 1 + argImmCost a := hsc1
  have hdu : d.toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  have htlo : tlo.toNat = m1.2.2 := u16_toNat_ofNat_lt (by omega)
  have hne_tlo_a : tlo.toNat ≠ m1.2.1.toNat := by
    have : m1.2.1.toNat < m1.2.2 := by rw [hsc1']; exact hlt1
    omega
  have hne_d_tlo : d.toNat ≠ tlo.toNat := by omega
  rcases codeSliceAt_cons.mp (codeSliceAt_append_right hcode) with ⟨hg0, hc1⟩
  rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
  rcases codeSliceAt_cons.mp hc2 with ⟨hg2, hc3⟩
  have hg3 := codeSliceAt_singleton_get hc3
  let s1 : AVM.State := { s with pc := s.pc + m1.1.length, frame := f1 }
  let vlo := if isLeft then encVal va <<< UInt64.ofNat amt else encVal va >>> UInt64.ofNat amt
  let vhi :=
    if isLeft then encVal va >>> UInt64.ofNat (n - amt) else encVal va <<< UInt64.ofNat (n - amt)
  have hs0 : RB64.step R s1 = .next
      { s1 with pc := s1.pc + 1, frame := AVM.frameSet f1 tlo vlo } := by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hg0 ⊢
      have hs := step_of_codeAt_srli (s := s1) hg0
      rw [show s1.frame = f1 from rfl, hga, u8_and63_ofNat_toUInt64 (by omega)] at hs
      exact hs
    · simp only [↓reduceIte] at hg0 ⊢
      have hs := step_of_codeAt_slli (s := s1) hg0
      rw [show s1.frame = f1 from rfl, hga, u8_and63_ofNat_toUInt64 (by omega)] at hs
      exact hs
  let f2 := AVM.frameSet f1 tlo vlo
  let s2 : AVM.State := { s1 with pc := s1.pc + 1, frame := f2 }
  have hga2 : AVM.frameGet f2 m1.2.1 = encVal va := by rw [frameGet_frameSet_ne _ hne_tlo_a, hga]
  have hs1 : RB64.step R s2 = .next { s2 with pc := s2.pc + 1, frame := AVM.frameSet f2 d vhi } :=
    by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hg1 ⊢
      have hs := step_of_codeAt_slli (s := s2) (by simpa only [s2, s1, Nat.add_assoc] using hg1)
      rw [show s2.frame = f2 from rfl, hga2, u8_and63_ofNat_toUInt64 (by omega)] at hs
      exact hs
    · simp only [↓reduceIte] at hg1 ⊢
      have hs := step_of_codeAt_srli (s := s2) (by simpa only [s2, s1, Nat.add_assoc] using hg1)
      rw [show s2.frame = f2 from rfl, hga2, u8_and63_ofNat_toUInt64 (by omega)] at hs
      exact hs
  let f3 := AVM.frameSet f2 d vhi
  let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
  have hs2 := step_of_codeAt_or (s := s3) (by simpa only [s3, s2, s1, Nat.add_assoc] using hg2)
  have htlo3 : AVM.frameGet f3 tlo = vlo := by
    rw [frameGet_frameSet_ne _ hne_d_tlo]; exact frameGet_frameSet_self _ (by omega)
  have hd3 : AVM.frameGet f3 d = vhi :=
    frameGet_frameSet_self _ (by rw [frameSet_length, hflen1]; omega)
  rw [show s3.frame = f3 from rfl, htlo3, hd3] at hs2
  let f4 := AVM.frameSet f3 d (vlo ||| vhi)
  let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
  have hs3 := step_of_codeAt_andi (s :=
    s4) (by simpa only [s4, s3, s2, s1, Nat.add_assoc] using hg3)
  have hd4 : AVM.frameGet f4 d = vlo ||| vhi :=
    frameGet_frameSet_self _ (by rw [frameSet_length, frameSet_length, hflen1]; omega)
  rw [show s4.frame = f4 from rfl, hd4, hres] at hs3
  let f5 := AVM.frameSet f4 d (encVal vr)
  have hrAll := reachIn_trans hr1 (reachIn_trans (reachIn_step hs0)
    (reachIn_trans (reachIn_step hs1) (reachIn_trans (reachIn_step hs2) (reachIn_step hs3))))
  have hpres5 : ∀ k, k < vs.length → f5[k]? = s.frame[k]? := fun k hk =>
    (frameSet_getElem?_ne _ (by omega)).trans
      ((frameSet_getElem?_ne _ (by omega)).trans
        ((frameSet_getElem?_ne _ (by omega)).trans
          ((frameSet_getElem?_ne _ (by omega)).trans (hpres1 k (by omega)))))
  have hv5 : f5[vs.length]? = some (encVal vr) := by
    simpa only [hdu] using frameSet_getElem?_self (f := f4) (s := d) (encVal vr)
      (by simp only [f4, f3, f2, frameSet_length, hflen1]; omega)
  simp only [List.length_append, List.length_cons, List.length_nil]
  exact ⟨f5, by simpa only [s4, s3, s2, s1, Nat.add_assoc] using hrAll,
    by simp only [f5, f4, f3, f2, frameSet_length, hflen1], by omega,
    envRel_push1 hrel (by simp only [f5, f4, f3, f2, frameSet_length, hflen1, hlen])
      (by omega) (by omega) hpres5 vr hv5,
    hpres5⟩

private theorem reachIn_rot_sub64_var {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {n : Nat} (hn0 : 0 < n) (hn64 : n < 64)
    (a : Arg K (.bits n)) (j : Nat) (va vb vr : Val (.bits n))
    (isLeft : Bool)
    (hres :
      let amt := encVal vb % UInt64.ofNat n
      let rsh := UInt64.ofNat n - amt
      ((if isLeft then encVal va <<< amt else encVal va >>> amt) |||
       (if isLeft then encVal va >>> rsh else encVal va <<< rsh)) &&&
      widthMask n = encVal vr)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (let d := UInt16.ofNat vs.length
       let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
       let (pre2, sb, sc2) := QbeToRB64.materializeArg vs.length sc1 (.var j : Arg K (.bits n))
       let tn := UInt16.ofNat sc2
       let tamt := UInt16.ofNat (sc2 + 1)
       let trsh := UInt16.ofNat (sc2 + 2)
       let tlo := UInt16.ofNat (sc2 + 3)
       pre1 ++ pre2 ++ [.movi tn n.toUInt64, .uremt tamt sb tn, .sub trsh tn tamt,
         if isLeft then .sll tlo sa tamt else .srl tlo sa tamt,
         if isLeft then .srl d sa trsh else .sll d sa trsh,
         .or d tlo d, .andi d d (widthMask n)]))
    (hrel : EnvRel vs s.frame) (hreq : vs.length + 6 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs (.var j : Arg K (.bits n)) = some vb) :
    let d := UInt16.ofNat vs.length
    let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
    let (pre2, sb, sc2) := QbeToRB64.materializeArg vs.length sc1 (.var j : Arg K (.bits n))
    let tn := UInt16.ofNat sc2
    let tamt := UInt16.ofNat (sc2 + 1)
    let trsh := UInt16.ofNat (sc2 + 2)
    let tlo := UInt16.ofNat (sc2 + 3)
    let code := pre1 ++ pre2 ++ [.movi tn n.toUInt64, .uremt tamt sb tn, .sub trsh tn tamt,
      if isLeft then .sll tlo sa tamt else .srl tlo sa tamt,
      if isLeft then .srl d sa trsh else .sll d sa trsh,
      .or d tlo d, .andi d d (widthMask n)]
    ∃ frame',
      RB64.ReachIn R code.length s { s with pc := s.pc + code.length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [.bits n]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  dsimp only at hcode ⊢
  have hca := argImmCost_le_one a
  let m1 := QbeToRB64.materializeArg vs.length (vs.length + 1) a
  let m2 := QbeToRB64.materializeArg vs.length m1.2.2 (.var j : Arg K (.bits n))
  let d := UInt16.ofNat vs.length
  let tn := UInt16.ofNat m2.2.2
  let tamt := UInt16.ofNat (m2.2.2 + 1)
  let trsh := UInt16.ofNat (m2.2.2 + 2)
  let tlo := UInt16.ofNat (m2.2.2 + 3)
  have hcode' : RB64.CodeSliceAt R.code s.pc
      ((m1.1 ++ m2.1) ++ [.movi tn n.toUInt64, .uremt tamt m2.2.1 tn, .sub trsh tn tamt,
        if isLeft then .sll tlo m1.2.1 tamt else .srl tlo m1.2.1 tamt,
        if isLeft then .srl d m1.2.1 trsh else .sll d m1.2.1 trsh,
        .or d tlo d, .andi d d (widthMask n)]) := by
    simpa only [List.append_assoc] using hcode
  have hcb0 : argImmCost (.var j : Arg K (.bits n)) = 0 := rfl
  rcases reachIn_mat2 a (.var j) va vb (codeSliceAt_append_left hcode') hrel ha hb
      (by omega) (by rw [hcb0]; omega) h65 hlen with
    ⟨f2, hr2, hflen2, _, hpres2, hga, hgb, hlt1, hlt2, hsc2⟩
  have hsc2' : m2.2.2 = vs.length + 1 + argImmCost a := by
    change _ = vs.length + 1 + argImmCost a + 0 at hsc2; omega
  have hdu : d.toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  have htn : tn.toNat = m2.2.2 := u16_toNat_ofNat_lt (by omega)
  have htamt : tamt.toNat = m2.2.2 + 1 := u16_toNat_ofNat_lt (by omega)
  have htrsh : trsh.toNat = m2.2.2 + 2 := u16_toNat_ofNat_lt (by omega)
  have htlo : tlo.toNat = m2.2.2 + 3 := u16_toNat_ofNat_lt (by omega)
  have hm12 : m1.2.2 = m2.2.2 := rfl
  have hlt1' : m1.2.1.toNat < m2.2.2 := hlt1
  have hlt2' : m2.2.1.toNat < m2.2.2 := hlt2
  have hcTail := codeSliceAt_append_right hcode'
  rw [List.length_append] at hcTail
  rcases codeSliceAt_cons.mp hcTail with ⟨hg0, hc1⟩
  rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
  rcases codeSliceAt_cons.mp hc2 with ⟨hg2, hc3⟩
  rcases codeSliceAt_cons.mp hc3 with ⟨hg3, hc4⟩
  rcases codeSliceAt_cons.mp hc4 with ⟨hg4, hc5⟩
  rcases codeSliceAt_cons.mp hc5 with ⟨hg5, hc6⟩
  have hg6 := codeSliceAt_singleton_get hc6
  let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
  have hs0 := step_of_codeAt_movi (s := s2) hg0
  let f3 := AVM.frameSet f2 tn n.toUInt64
  let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
  have hs1 := step_of_codeAt_uremt (s := s3) (by simpa only [s3, s2, Nat.add_assoc] using hg1)
  have hnz : (n.toUInt64 == 0) = false := by
    apply beq_false_of_ne; intro h
    have := congrArg UInt64.toNat h
    rw [nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat', UInt64.toNat_zero,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at this
    omega
  have htn3 : AVM.frameGet f3 tn = n.toUInt64 := frameGet_frameSet_self _ (by omega)
  have hgb3 : AVM.frameGet f3 m2.2.1 = encVal vb := by
    rw [frameGet_frameSet_ne _ (by omega), hgb]
  rw [show s3.frame = f3 from rfl, htn3, hgb3, hnz] at hs1
  simp only [Bool.false_eq_true, ↓reduceIte] at hs1
  let amtv := encVal vb % UInt64.ofNat n
  let rshv := UInt64.ofNat n - amtv
  let f4 := AVM.frameSet f3 tamt amtv
  let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
  have hs2 := step_of_codeAt_sub (s := s4) (by simpa only [s4, s3, s2, Nat.add_assoc] using hg2)
  have htn4 : AVM.frameGet f4 tn = UInt64.ofNat n := by
    rw [frameGet_frameSet_ne _ (by omega), htn3]
  have htamt4 : AVM.frameGet f4 tamt = amtv :=
    frameGet_frameSet_self _ (by rw [frameSet_length, hflen2]; omega)
  rw [show s4.frame = f4 from rfl, htn4, htamt4] at hs2
  let f5 := AVM.frameSet f4 trsh rshv
  let s5 : AVM.State := { s4 with pc := s4.pc + 1, frame := f5 }
  have hamt_lt : amtv.toNat < n := by
    dsimp only [amtv]
    rw [UInt64.toNat_mod, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    exact Nat.mod_lt _ hn0
  have hrsh_lt : rshv.toNat < 64 := by
    dsimp only [rshv]
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
      omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    omega
  have hga5 : AVM.frameGet f5 m1.2.1 = encVal va := by
    rw [frameGet_frameSet_ne _ (by omega), frameGet_frameSet_ne _ (by omega),
      frameGet_frameSet_ne _ (by omega), hga]
  have htamt5 : AVM.frameGet f5 tamt = amtv := by
    rw [frameGet_frameSet_ne _ (by omega), htamt4]
  let vlo := if isLeft then encVal va <<< amtv else encVal va >>> amtv
  let vhi := if isLeft then encVal va >>> rshv else encVal va <<< rshv
  have hs3 : RB64.step R s5 = .next
      { s5 with pc := s5.pc + 1, frame := AVM.frameSet f5 tlo vlo } := by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hg3 ⊢
      have hs := step_of_codeAt_srl (s :=
        s5) (by simpa only [s5, s4, s3, s2, Nat.add_assoc] using hg3)
      rw [show s5.frame = f5 from rfl, hga5, htamt5, u64_and63_of_lt (by omega)] at hs; exact hs
    · simp only [↓reduceIte] at hg3 ⊢
      have hs := step_of_codeAt_sll (s :=
        s5) (by simpa only [s5, s4, s3, s2, Nat.add_assoc] using hg3)
      rw [show s5.frame = f5 from rfl, hga5, htamt5, u64_and63_of_lt (by omega)] at hs; exact hs
  let f6 := AVM.frameSet f5 tlo vlo
  let s6 : AVM.State := { s5 with pc := s5.pc + 1, frame := f6 }
  have hga6 : AVM.frameGet f6 m1.2.1 = encVal va := by
    rw [frameGet_frameSet_ne _ (by omega), hga5]
  have htrsh6 : AVM.frameGet f6 trsh = rshv := by
    rw [frameGet_frameSet_ne _ (by omega)]
    exact frameGet_frameSet_self _ (by simp only [f4, f3, frameSet_length, hflen2]; omega)
  have hs4 : RB64.step R s6 = .next { s6 with pc := s6.pc + 1, frame := AVM.frameSet f6 d vhi } :=
    by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hg4 ⊢
      have hs := step_of_codeAt_sll (s :=
        s6) (by simpa only [s6, s5, s4, s3, s2, Nat.add_assoc] using hg4)
      rw [show s6.frame = f6 from rfl, hga6, htrsh6, u64_and63_of_lt hrsh_lt] at hs; exact hs
    · simp only [↓reduceIte] at hg4 ⊢
      have hs := step_of_codeAt_srl (s :=
        s6) (by simpa only [s6, s5, s4, s3, s2, Nat.add_assoc] using hg4)
      rw [show s6.frame = f6 from rfl, hga6, htrsh6, u64_and63_of_lt hrsh_lt] at hs; exact hs
  let f7 := AVM.frameSet f6 d vhi
  let s7 : AVM.State := { s6 with pc := s6.pc + 1, frame := f7 }
  have hs5 := step_of_codeAt_or (s :=
    s7) (by simpa only [s7, s6, s5, s4, s3, s2, Nat.add_assoc] using hg5)
  have htlo7 : AVM.frameGet f7 tlo = vlo := by
    rw [frameGet_frameSet_ne _ (by omega)]
    exact frameGet_frameSet_self _ (by simp only [f5, f4, f3, frameSet_length, hflen2]; omega)
  have hd7 : AVM.frameGet f7 d = vhi :=
    frameGet_frameSet_self _ (by simp only [f6, f5, f4, f3, frameSet_length, hflen2]; omega)
  rw [show s7.frame = f7 from rfl, htlo7, hd7] at hs5
  let f8 := AVM.frameSet f7 d (vlo ||| vhi)
  let s8 : AVM.State := { s7 with pc := s7.pc + 1, frame := f8 }
  have hs6 := step_of_codeAt_andi (s := s8)
    (by simpa only [s8, s7, s6, s5, s4, s3, s2, Nat.add_assoc] using hg6)
  have hd8 : AVM.frameGet f8 d = vlo ||| vhi :=
    frameGet_frameSet_self _ (by simp only [f7, f6, f5, f4, f3, frameSet_length, hflen2]; omega)
  rw [show s8.frame = f8 from rfl, hd8, hres] at hs6
  let f9 := AVM.frameSet f8 d (encVal vr)
  have hrAll := reachIn_trans hr2 (reachIn_trans (reachIn_step hs0)
    (reachIn_trans (reachIn_step hs1) (reachIn_trans (reachIn_step hs2)
      (reachIn_trans (reachIn_step hs3) (reachIn_trans (reachIn_step hs4)
        (reachIn_trans (reachIn_step hs5) (reachIn_step hs6)))))))
  have hpres9 : ∀ k, k < vs.length → f9[k]? = s.frame[k]? := fun k hk =>
    (frameSet_getElem?_ne _ (by omega)).trans
      ((frameSet_getElem?_ne _ (by omega)).trans
        ((frameSet_getElem?_ne _ (by omega)).trans
          ((frameSet_getElem?_ne _ (by omega)).trans
            ((frameSet_getElem?_ne _ (by omega)).trans
              ((frameSet_getElem?_ne _ (by omega)).trans
                ((frameSet_getElem?_ne _ (by omega)).trans (hpres2 k (by omega))))))))
  have hv9 : f9[vs.length]? = some (encVal vr) := by
    simpa only [hdu] using frameSet_getElem?_self (f := f8) (s := d) (encVal vr)
      (by simp only [f8, f7, f6, f5, f4, f3, frameSet_length, hflen2]; omega)
  simp only [List.length_append, List.length_cons, List.length_nil]
  exact ⟨f9, by simpa only [s8, s7, s6, s5, s4, s3, s2, Nat.add_assoc] using hrAll,
    by simp only [f9, f8, f7, f6, f5, f4, f3, frameSet_length, hflen2], by omega,
    envRel_push1 hrel (by simp only [f9, f8, f7, f6, f5, f4, f3, frameSet_length, hflen2, hlen])
      (by omega) (by omega) hpres9 vr hv9,
    hpres9⟩

private theorem emitOp_shift_rotl {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t])
    (hsup : opRB64Supported (.rotl t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.rotl t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.rotl t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.rotl t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.rotl t, (a, b, ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.rotl t, (a, b, ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.rotl t) (a, b, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.rotl t) (opRB64Supported_eq (.rotl t) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
  rcases evalArgs_two hxs with ⟨ha, hb⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  cases t with
  | bool =>
    rw [opReqSlots_rotl_bool] at hreq
    have hval : encVal vr = encVal va := by
      have h0 : rotlWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
      rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
      rw [← h0]; cases va <;> cases vb <;> decide
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hlen ha
  | bits n =>
    rw [opReqSlots_rotl_bits] at hreq
    simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
    dsimp only [Ty.wordWidth] at hsim
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hreq
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hreq
      by_cases hn64 : n = 64
      · subst hn64
        simp only [beq_self_eq_true, ↓reduceIte] at hreq
        have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
        have hrol : evalRol64 (encVal va) (encVal vb) = encVal vr := by
          rw [evalRol64_eq_rotlWord64, encVal_eq_enc]; exact hsim.1
        cases a with
        | imm c1 =>
          cases b with
          | imm c2 =>
            dsimp only [evalArg] at ha hb
            injection ha with ha; subst ha; injection hb with hb; subst hb
            have hv : evalRotl 64 RB64.mask64 (encVal c1) (encVal c2) = encVal vr := by
              rw [← widthMask_64, show (64 : UInt8) = UInt8.ofNat 64 from rfl,
                encVal_eq_enc, encVal_eq_enc, encVal_eq_enc,
                evalRotl_eq_rotlWord (by decide) (Nat.le_refl 64) c1 c2]
              exact hsim.1
            exact reachIn_emitMovi h65 s vs vr _ hv hcode hrel (by omega) hlen
          | var j =>
            exact reachIn_emitBinNoImm h65 s vs (.imm c1) (.var j) va vb vr .rol
              (fun st _ _ _ hg hga hgb => by
                have hs := step_of_codeAt_rol hg; rw [hga, hgb, hrol] at hs; exact hs)
              hcode hrel hreq hlen ha hb
        | var i =>
          cases b with
          | var j =>
            exact reachIn_emitBinNoImm h65 s vs (.var i) (.var j) va vb vr .rol
              (fun st _ _ _ hg hga hgb => by
                have hs := step_of_codeAt_rol hg; rw [hga, hgb, hrol] at hs; exact hs)
              hcode hrel hreq hlen ha hb
          | imm c =>
            dsimp only [evalArg] at hb; injection hb with hb; subst hb
            have hla := envRel_lookupV hrel (by omega) ha
            let code : List RB64.Instr :=
              let d := UInt16.ofNat vs.length
              let amt := c.toNat % 64
              let sa := slotOf vs.length i
              if amt == 0 then [.mov d sa] else [.rori d sa (UInt8.ofNat (64 - amt))]
            change RB64.CodeSliceAt R.code s.pc code at hcode
            change ∃ frame', RB64.ReachIn R code.length s
              { s with pc := s.pc + code.length, frame := frame' } ∧ _
            dsimp only [code] at hcode ⊢
            by_cases hamt : c.toNat % 64 = 0
            · have hb0 : (c.toNat % 64 == 0) = true := beq_iff_eq.mpr hamt
              simp only [hb0, ↓reduceIte] at hcode ⊢
              have hv : encVal va = encVal vr := by
                have hmod : enc (.bits 64) c % 64 = 0 := by
                  apply UInt64.toNat.inj
                  rw [UInt64.toNat_mod, enc_bits_toNat (Nat.le_refl 64),
                    show (64 : UInt64).toNat = 64 by decide, UInt64.toNat_zero]
                  exact hamt
                rw [encVal_eq_enc, encVal_eq_enc, ← hsim.1]
                simp [rotlWord, hmod]
              have hs := step_of_codeAt_mov (codeSliceAt_singleton_get hcode)
              rw [hla, hv] at hs
              exact ⟨_, reachIn_step hs, by rw [frameSet_length, hlen], by omega,
                envRel_cons hrel (by omega) (by omega) (.bits 64) vr,
                fun k hk => frameSet_getElem?_ne _ (by omega)⟩
            · have hb0 : (c.toNat % 64 == 0) = false := beq_false_of_ne hamt
              simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
              have hs := step_of_codeAt_rori (codeSliceAt_singleton_get hcode)
              have hri : evalRori64 (UInt8.ofNat (64 - c.toNat % 64)) (encVal va) = encVal vr := by
                rw [evalRori64_rotl64 va c (Nat.pos_of_ne_zero hamt), encVal_eq_enc]; exact hsim.1
              rw [hla, hri] at hs
              exact ⟨_, reachIn_step hs, by rw [frameSet_length, hlen], by omega,
                envRel_cons hrel (by omega) (by omega) (.bits 64) vr,
                fun k hk => frameSet_getElem?_ne _ (by omega)⟩
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hreq
        have hemit_rotl : QbeToRB64.emitOp vs.length
            ⟨.rotl (.bits n), (a, b, ())⟩ =
            match b with
            | .imm c =>
              let amt := c.toNat % n
              if amt == 0 then QbeToRB64.emitMoveArg vs.length a
              else
                let (pre, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
                let tlo := UInt16.ofNat sc1
                pre ++ [.slli tlo sa (UInt8.ofNat amt),
                  .srli (UInt16.ofNat vs.length) sa (UInt8.ofNat (n - amt)),
                  .or (UInt16.ofNat vs.length) tlo (UInt16.ofNat vs.length),
                  .andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (widthMask n)]
            | .var j =>
              let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
              let (pre2, sb, sc2) := QbeToRB64.materializeArg vs.length sc1
                (.var j : Arg K (.bits n))
              let tn := UInt16.ofNat sc2
              let tamt := UInt16.ofNat (sc2 + 1)
              let trsh := UInt16.ofNat (sc2 + 2)
              let tlo := UInt16.ofNat (sc2 + 3)
              pre1 ++ pre2 ++ [.movi tn n.toUInt64, .uremt tamt sb tn, .sub trsh tn tamt,
                .sll tlo sa tamt, .srl (UInt16.ofNat vs.length) sa trsh,
                .or (UInt16.ofNat vs.length) tlo (UInt16.ofNat vs.length),
                .andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (widthMask n)] := by
          cases a <;> cases b <;>
            (change (if n == 0 then _ else if n == 64 then _ else _) = _;
             simp only [hne0, hne64, Bool.false_eq_true, ↓reduceIte])
        rw [hemit_rotl] at hcode ⊢
        cases b with
        | imm c =>
          dsimp only [evalArg] at hb; injection hb with hb; subst hb
          dsimp only at hcode ⊢
          by_cases hamt : c.toNat % n = 0
          · have hb0 : (c.toNat % n == 0) = true := beq_iff_eq.mpr hamt
            simp only [hb0, ↓reduceIte] at hcode ⊢
            have hv : encVal vr = encVal va := by
              have hmod : enc (.bits n) c % UInt64.ofNat n = 0 := by
                apply UInt64.toNat.inj
                rw [UInt64.toNat_mod, enc_bits_toNat hsup, UInt64.toNat_ofNat',
                  Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), UInt64.toNat_zero]
                exact hamt
              rw [encVal_eq_enc, encVal_eq_enc, ← hsim.1]
              simp [rotlWord, hn0, hmod]
            exact reachIn_emitMoveArg h65 s vs a va vr hv hcode hrel (by omega) hlen ha
          · have hb0 : (c.toNat % n == 0) = false := beq_false_of_ne hamt
            simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            have hres : ((encVal va <<< UInt64.ofNat (c.toNat % n)) |||
                (encVal va >>> UInt64.ofNat (n - c.toNat % n))) &&& widthMask n = encVal vr := by
              have h0 := evalRotlI_eq_rotlWord hpos hsup va c
              rw [hsim.1, ← encVal_eq_enc vr] at h0
              rw [← h0]; dsimp only [evalRotlI]
              have hlt : c.toNat % n < n := Nat.mod_lt _ hpos
              have hsub : (UInt8.ofNat n - UInt8.ofNat (c.toNat % n)).toUInt64 =
                  UInt64.ofNat (n - c.toNat % n) := by
                apply UInt64.toNat.inj
                rw [UInt8.toNat_toUInt64, UInt8.toNat_sub_of_le _ _ (by
                  rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
                    Nat.mod_eq_of_lt (by omega : c.toNat % n < 2 ^ 8),
                    Nat.mod_eq_of_lt (by omega : n < 2 ^ 8)]; omega),
                  UInt8.toNat_ofNat', UInt8.toNat_ofNat',
                  Nat.mod_eq_of_lt (by omega : n < 2 ^ 8),
                  Nat.mod_eq_of_lt (by omega : c.toNat % n < 2 ^ 8),
                  UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n - c.toNat % n < 2 ^ 64)]
              rw [u8_ofNat_toUInt64 (by omega), hsub, encVal_eq_enc]
            exact reachIn_rot_sub64_imm h65 s vs hpos (by omega) a va vr (c.toNat % n)
              (Nat.pos_of_ne_zero hamt) (Nat.mod_lt _ hpos) true hres hcode hrel hreq hlen ha
        | var j =>
          dsimp only at hcode ⊢
          have hres : ((encVal va <<< (encVal vb % UInt64.ofNat n)) |||
              (encVal va >>> (UInt64.ofNat n - encVal vb % UInt64.ofNat n))) &&&
              widthMask n = encVal vr := by
            have h0 := evalRotl_eq_rotlWord hpos hsup va vb
            rw [hsim.1, ← encVal_eq_enc vr] at h0
            rw [← h0]; dsimp only [evalRotl]
            rw [u8_ofNat_toUInt64 (by omega), encVal_eq_enc, encVal_eq_enc]
          exact reachIn_rot_sub64_var h65 s vs hpos (by omega) a j va vb vr true
            hres hcode hrel hreq hlen ha hb
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

private theorem emitOp_shift_rotr {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t])
    (hsup : opRB64Supported (.rotr t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.rotr t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.rotr t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.rotr t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.rotr t, (a, b, ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.rotr t, (a, b, ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.rotr t) (a, b, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.rotr t) (opRB64Supported_eq (.rotr t) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
  rcases evalArgs_two hxs with ⟨ha, hb⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  cases t with
  | bool =>
    rw [opReqSlots_rotr_bool] at hreq
    have hval : encVal vr = encVal va := by
      have h0 : rotrWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
      rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
      rw [← h0]; cases va <;> cases vb <;> decide
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hlen ha
  | bits n =>
    rw [opReqSlots_rotr_bits] at hreq
    simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
    dsimp only [Ty.wordWidth] at hsim
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hreq
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hreq
      by_cases hn64 : n = 64
      · subst hn64
        simp only [beq_self_eq_true, ↓reduceIte] at hreq
        have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
        have hror : evalRor64 (encVal va) (encVal vb) = encVal vr := by
          rw [evalRor64_eq_rotrWord64, encVal_eq_enc]; exact hsim.1
        cases a with
        | imm c1 =>
          cases b with
          | imm c2 =>
            dsimp only [evalArg] at ha hb
            injection ha with ha; subst ha; injection hb with hb; subst hb
            have hv : evalRotr 64 RB64.mask64 (encVal c1) (encVal c2) = encVal vr := by
              rw [← widthMask_64, show (64 : UInt8) = UInt8.ofNat 64 from rfl,
                encVal_eq_enc, encVal_eq_enc, encVal_eq_enc,
                evalRotr_eq_rotrWord (by decide) (Nat.le_refl 64) c1 c2]
              exact hsim.1
            exact reachIn_emitMovi h65 s vs vr _ hv hcode hrel (by omega) hlen
          | var j =>
            exact reachIn_emitBinNoImm h65 s vs (.imm c1) (.var j) va vb vr .ror
              (fun st _ _ _ hg hga hgb => by
                have hs := step_of_codeAt_ror hg; rw [hga, hgb, hror] at hs; exact hs)
              hcode hrel hreq hlen ha hb
        | var i =>
          cases b with
          | var j =>
            exact reachIn_emitBinNoImm h65 s vs (.var i) (.var j) va vb vr .ror
              (fun st _ _ _ hg hga hgb => by
                have hs := step_of_codeAt_ror hg; rw [hga, hgb, hror] at hs; exact hs)
              hcode hrel hreq hlen ha hb
          | imm c =>
            dsimp only [evalArg] at hb; injection hb with hb; subst hb
            have hla := envRel_lookupV hrel (by omega) ha
            let code : List RB64.Instr :=
              let d := UInt16.ofNat vs.length
              let amt := c.toNat % 64
              let sa := slotOf vs.length i
              if amt == 0 then [.mov d sa] else [.rori d sa (UInt8.ofNat amt)]
            change RB64.CodeSliceAt R.code s.pc code at hcode
            change ∃ frame', RB64.ReachIn R code.length s
              { s with pc := s.pc + code.length, frame := frame' } ∧ _
            dsimp only [code] at hcode ⊢
            by_cases hamt : c.toNat % 64 = 0
            · have hb0 : (c.toNat % 64 == 0) = true := beq_iff_eq.mpr hamt
              simp only [hb0, ↓reduceIte] at hcode ⊢
              have hv : encVal va = encVal vr := by
                have hmod : enc (.bits 64) c % 64 = 0 := by
                  apply UInt64.toNat.inj
                  rw [UInt64.toNat_mod, enc_bits_toNat (Nat.le_refl 64),
                    show (64 : UInt64).toNat = 64 by decide, UInt64.toNat_zero]
                  exact hamt
                rw [encVal_eq_enc, encVal_eq_enc, ← hsim.1]
                simp [rotrWord, hmod]
              have hs := step_of_codeAt_mov (codeSliceAt_singleton_get hcode)
              rw [hla, hv] at hs
              exact ⟨_, reachIn_step hs, by rw [frameSet_length, hlen], by omega,
                envRel_cons hrel (by omega) (by omega) (.bits 64) vr,
                fun k hk => frameSet_getElem?_ne _ (by omega)⟩
            · have hb0 : (c.toNat % 64 == 0) = false := beq_false_of_ne hamt
              simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
              have hs := step_of_codeAt_rori (codeSliceAt_singleton_get hcode)
              have hri : evalRori64 (UInt8.ofNat (c.toNat % 64)) (encVal va) = encVal vr := by
                rw [evalRori64_rotr64 va c, encVal_eq_enc]; exact hsim.1
              rw [hla, hri] at hs
              exact ⟨_, reachIn_step hs, by rw [frameSet_length, hlen], by omega,
                envRel_cons hrel (by omega) (by omega) (.bits 64) vr,
                fun k hk => frameSet_getElem?_ne _ (by omega)⟩
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hreq
        have hemit_rotr : QbeToRB64.emitOp vs.length
            ⟨.rotr (.bits n), (a, b, ())⟩ =
            match b with
            | .imm c =>
              let amt := c.toNat % n
              if amt == 0 then QbeToRB64.emitMoveArg vs.length a
              else
                let (pre, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
                let tlo := UInt16.ofNat sc1
                pre ++ [.srli tlo sa (UInt8.ofNat amt),
                  .slli (UInt16.ofNat vs.length) sa (UInt8.ofNat (n - amt)),
                  .or (UInt16.ofNat vs.length) tlo (UInt16.ofNat vs.length),
                  .andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (widthMask n)]
            | .var j =>
              let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
              let (pre2, sb, sc2) := QbeToRB64.materializeArg vs.length sc1
                (.var j : Arg K (.bits n))
              let tn := UInt16.ofNat sc2
              let tamt := UInt16.ofNat (sc2 + 1)
              let trsh := UInt16.ofNat (sc2 + 2)
              let tlo := UInt16.ofNat (sc2 + 3)
              pre1 ++ pre2 ++ [.movi tn n.toUInt64, .uremt tamt sb tn, .sub trsh tn tamt,
                .srl tlo sa tamt, .sll (UInt16.ofNat vs.length) sa trsh,
                .or (UInt16.ofNat vs.length) tlo (UInt16.ofNat vs.length),
                .andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (widthMask n)] := by
          cases a <;> cases b <;>
            (change (if n == 0 then _ else if n == 64 then _ else _) = _;
             simp only [hne0, hne64, Bool.false_eq_true, ↓reduceIte])
        rw [hemit_rotr] at hcode ⊢
        cases b with
        | imm c =>
          dsimp only [evalArg] at hb; injection hb with hb; subst hb
          dsimp only at hcode ⊢
          by_cases hamt : c.toNat % n = 0
          · have hb0 : (c.toNat % n == 0) = true := beq_iff_eq.mpr hamt
            simp only [hb0, ↓reduceIte] at hcode ⊢
            have hv : encVal vr = encVal va := by
              have hmod : enc (.bits n) c % UInt64.ofNat n = 0 := by
                apply UInt64.toNat.inj
                rw [UInt64.toNat_mod, enc_bits_toNat hsup, UInt64.toNat_ofNat',
                  Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), UInt64.toNat_zero]
                exact hamt
              rw [encVal_eq_enc, encVal_eq_enc, ← hsim.1]
              simp [rotrWord, hn0, hmod]
            exact reachIn_emitMoveArg h65 s vs a va vr hv hcode hrel (by omega) hlen ha
          · have hb0 : (c.toNat % n == 0) = false := beq_false_of_ne hamt
            simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            have hres : ((encVal va >>> UInt64.ofNat (c.toNat % n)) |||
                (encVal va <<< UInt64.ofNat (n - c.toNat % n))) &&& widthMask n = encVal vr := by
              have h0 := evalRotrI_eq_rotrWord hpos hsup va c
              rw [hsim.1, ← encVal_eq_enc vr] at h0
              rw [← h0]; dsimp only [evalRotrI]
              have hlt : c.toNat % n < n := Nat.mod_lt _ hpos
              have hsub : (UInt8.ofNat n - UInt8.ofNat (c.toNat % n)).toUInt64 =
                  UInt64.ofNat (n - c.toNat % n) := by
                apply UInt64.toNat.inj
                rw [UInt8.toNat_toUInt64, UInt8.toNat_sub_of_le _ _ (by
                  rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
                    Nat.mod_eq_of_lt (by omega : c.toNat % n < 2 ^ 8),
                    Nat.mod_eq_of_lt (by omega : n < 2 ^ 8)]; omega),
                  UInt8.toNat_ofNat', UInt8.toNat_ofNat',
                  Nat.mod_eq_of_lt (by omega : n < 2 ^ 8),
                  Nat.mod_eq_of_lt (by omega : c.toNat % n < 2 ^ 8),
                  UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n - c.toNat % n < 2 ^ 64)]
              rw [u8_ofNat_toUInt64 (by omega), hsub, encVal_eq_enc]
            exact reachIn_rot_sub64_imm h65 s vs hpos (by omega) a va vr (c.toNat % n)
              (Nat.pos_of_ne_zero hamt) (Nat.mod_lt _ hpos) false hres hcode hrel hreq hlen ha
        | var j =>
          dsimp only at hcode ⊢
          have hres : ((encVal va >>> (encVal vb % UInt64.ofNat n)) |||
              (encVal va <<< (UInt64.ofNat n - encVal vb % UInt64.ofNat n))) &&&
              widthMask n = encVal vr := by
            have h0 := evalRotr_eq_rotrWord hpos hsup va vb
            rw [hsim.1, ← encVal_eq_enc vr] at h0
            rw [← h0]; dsimp only [evalRotr]
            rw [u8_ofNat_toUInt64 (by omega), encVal_eq_enc, encVal_eq_enc]
          exact reachIn_rot_sub64_var h65 s vs hpos (by omega) a j va vb vr false
            hres hcode hrel hreq hlen ha hb
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

/-! ## Public Shift & Bit-Count Dispatchers -/

theorem emitOp_shift_sound {R : RB64.Prog} {info : RB64.FnInfo} (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (hsup : opRB64Supported c = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨c,
      args⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨c, args⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨c, args⟩ = some r)
    (hc : match c with | .shl _ | .lshr _ | .ashr _ | .rotl _ | .rotr _ => True | _ => False) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨c, args⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨c, args⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  cases c with
  | shl _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_shift_shl h65 s vs a b r hsup hcode hrel hreq hlen heval
  | lshr _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_shift_lshr h65 s vs a b r hsup hcode hrel hreq hlen heval
  | ashr _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_shift_ashr h65 s vs a b r hsup hcode hrel hreq hlen heval
  | rotl _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_shift_rotl h65 s vs a b r hsup hcode hrel hreq hlen heval
  | rotr _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_shift_rotr h65 s vs a b r hsup hcode hrel hreq hlen heval
  | _ => cases hc

theorem emitOp_bit_sound {R : RB64.Prog} {info : RB64.FnInfo} (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (hsup : opRB64Supported c = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨c,
      args⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨c, args⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨c, args⟩ = some r)
    (hc : match c with | .bswap _ | .clz _ | .ctz _ | .popcnt _ => True | _ => False) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨c, args⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨c, args⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold c args r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim c (opRB64Supported_eq c ▸ hsup) xs r hceval
  cases c with
  | bswap t =>
    clear hc
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    cases t with
    | bits n =>
      rw [opReqSlots_bswap] at hreq
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      simp only [Ty.wordSupported, Ty.bswapOk, hsup] at hsim
      split at hsim <;> try cases hsim
      rename_i h8
      have h8' : n % 8 = 0 := beq_iff_eq.mp h8
      have hnb : (n % 8 != 0) = false := Bool.eq_false_iff.mpr (by simp [h8'])
      let code : List RB64.Instr :=
        let d := UInt16.ofNat vs.length
        if n % 8 != 0 then [.trap]
        else if n == 0 then [.movi d 0]
        else if n == 64 then QbeToRB64.emitUnary vs.length a .rev8
        else QbeToRB64.emitUnary vs.length a .rev8 ++ [.srli d d (UInt8.ofNat (64 - n))]
      change RB64.CodeSliceAt R.code s.pc code at hcode
      change ∃ frame', RB64.ReachIn R code.length s
        { s with pc := s.pc + code.length, frame := frame' } ∧ _
      dsimp only [code] at hcode ⊢
      simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      by_cases hn0 : n = 0
      · subst hn0
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
      · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
        have hne0 : (n == 0) = false := beq_false_of_ne hn0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        simp only [Option.some.injEq, Prod.mk.injEq] at hsim
        have hx : bswap64 (encVal va) >>> (UInt8.ofNat (64 - n)).toUInt64 = encVal vr := by
          rw [encVal_eq_enc, encVal_eq_enc, bswap64_shr_eq_bswapWord hpos hsup h8' va]
          exact hsim.1
        by_cases hn64 : n = 64
        · subst hn64
          simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
          rw [show (UInt8.ofNat 0).toUInt64 = 0 by decide, UInt64.shiftRight_zero] at hx
          exact reachIn_emitUnary h65 s vs a va vr .rev8 bswap64
            (fun _ _ _ hg => step_of_codeAt_rev8 hg) hx hcode hrel hreq hlen ha
        · have hne64 : (n == 64) = false := beq_false_of_ne hn64
          simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          rcases reachIn_emitUnary_val h65 s vs a va .rev8 bswap64
              (fun _ _ _ hg => step_of_codeAt_rev8 hg) (codeSliceAt_append_left hcode)
              hrel hreq hlen ha with ⟨f1, hr1, hflen1, hpres1, hv1⟩
          rcases reachIn_append_unary_d h65 s vs (· >>> (UInt8.ofNat (64 - n) &&& 63).toUInt64)
              hr1 hflen1 hpres1 hv1 hreq (codeSliceAt_append_right hcode)
              (fun _ hg => step_of_codeAt_srli hg) with ⟨f2, hr2, hflen2, hpres2, hv2⟩
          rw [u8_and63_ofNat_toUInt64 (by omega), ← u8_ofNat_toUInt64 (by omega), hx] at hv2
          exact ⟨f2, hr2, hflen2, hreq,
            envRel_push1 hrel (by omega) (by omega) (by omega) hpres2 vr hv2, hpres2⟩
    | bool | float _ | pair _ _ => simp [Ty.wordSupported, Ty.bswapOk] at hsup hsim
  | clz n =>
    clear hc
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_clz] at hreq
    let code : List RB64.Instr :=
      let d := UInt16.ofNat vs.length
      if n == 0 then [.movi d 0]
      else if n == 64 then QbeToRB64.emitUnary vs.length a .clz
      else QbeToRB64.emitUnary vs.length a .clz ++ [.addi d d (0 - (64 - n).toUInt64)]
    change RB64.CodeSliceAt R.code s.pc code at hcode
    change ∃ frame', RB64.ReachIn R code.length s
      { s with pc := s.pc + code.length, frame := frame' } ∧ _
    dsimp only [code] at hcode ⊢
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      have hx : clz64 (encVal va) - (UInt8.ofNat (64 - n)).toUInt64 = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc, clz64_sub_eq_clzAux hpos hsup va]; exact hsim.1
      by_cases hn64 : n = 64
      · subst hn64
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        rw [show (UInt8.ofNat 0).toUInt64 = 0 by decide, UInt64.sub_zero] at hx
        exact reachIn_emitUnary h65 s vs a va vr .clz clz64
          (fun _ _ _ hg => step_of_codeAt_clz hg) hx hcode hrel hreq hlen ha
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        rcases reachIn_emitUnary_val h65 s vs a va .clz clz64
            (fun _ _ _ hg => step_of_codeAt_clz hg) (codeSliceAt_append_left hcode)
            hrel hreq hlen ha with ⟨f1, hr1, hflen1, hpres1, hv1⟩
        rcases reachIn_append_unary_d h65 s vs (· + (0 - (64 - n).toUInt64))
            hr1 hflen1 hpres1 hv1 hreq (codeSliceAt_append_right hcode)
            (fun _ hg => step_of_codeAt_addi hg) with ⟨f2, hr2, hflen2, hpres2, hv2⟩
        rw [u64_add_neg_eq_sub, nat_toUInt64_eq_ofNat, ← u8_ofNat_toUInt64 (by omega), hx] at hv2
        exact ⟨f2, hr2, hflen2, hreq,
          envRel_push1 hrel (by omega) (by omega) (by omega) hpres2 vr hv2, hpres2⟩
  | ctz n =>
    clear hc
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_ctz] at hreq
    let code : List RB64.Instr :=
      let d := UInt16.ofNat vs.length
      if n == 0 then [.movi d 0]
      else if n == 64 then QbeToRB64.emitUnary vs.length a .ctz
      else
        let (pre, sa, _) := QbeToRB64.materializeArg vs.length vs.length a
        pre ++ [.ori d sa ((1 : UInt64) <<< n.toUInt64), .ctz d d]
    change RB64.CodeSliceAt R.code s.pc code at hcode
    change ∃ frame', RB64.ReachIn R code.length s
      { s with pc := s.pc + code.length, frame := frame' } ∧ _
    dsimp only [code] at hcode ⊢
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      have hx : evalCtz (UInt8.ofNat n) (enc (.bits n) va) = encVal vr := by
        rw [encVal_eq_enc, evalCtz_eq_ctzAux hpos hsup va]; exact hsim.1
      by_cases hn64 : n = 64
      · subst hn64
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        have hx64 : ctz64 (encVal va) = encVal vr := by
          rw [← hx, encVal_eq_enc]; dsimp only [evalCtz]
          rw [show (UInt8.ofNat 64).toUInt64 = (64 : UInt64) by decide]
          have hle : ¬ (ctz64 (enc (.bits 64) va) > (64 : UInt64)) := by
            have h64 := ctz64_le_64 (enc (.bits 64) va)
            rw [show (ctz64 (enc (.bits 64) va) > (64 : UInt64)) =
              ((64 : UInt64).toNat < (ctz64 (enc (.bits 64) va)).toNat) from rfl,
              show (64 : UInt64).toNat = 64 by decide]
            omega
          simp [hle]
        exact reachIn_emitUnary h65 s vs a va vr .ctz ctz64
          (fun _ _ _ hg => step_of_codeAt_ctz hg) hx64 hcode hrel hreq hlen ha
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        have hca := argImmCost_le_one a
        have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
        rcases reachIn_materializeArg (codeSliceAt_append_left hcode) hrel ha (Nat.le_refl _)
            (by omega) h65 hlen with ⟨f1, hr1, hflen1, _, hpres1, hga, _, _⟩
        rcases codeSliceAt_cons.mp (codeSliceAt_append_right hcode) with ⟨hg0, hrest⟩
        let m1 := QbeToRB64.materializeArg vs.length vs.length a
        let s1 : AVM.State := { s with pc := s.pc + m1.1.length, frame := f1 }
        have hs0 := step_of_codeAt_ori (s := s1) hg0
        rw [show s1.frame = f1 from rfl, hga] at hs0
        let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length)
          (encVal va ||| ((1 : UInt64) <<< n.toUInt64))
        let s2 : AVM.State := { s1 with pc := s1.pc + 1, frame := f2 }
        have hs1 := step_of_codeAt_ctz (s := s2)
          (by simpa only [s2, s1, Nat.add_assoc] using codeSliceAt_singleton_get hrest)
        have hd2 : AVM.frameGet f2 (UInt16.ofNat vs.length) =
            encVal va ||| ((1 : UInt64) <<< n.toUInt64) := frameGet_frameSet_self _ (by omega)
        rw [show s2.frame = f2 from rfl, hd2, ctz64_or_pow2_eq_evalCtz hpos (by omega) va,
          hx] at hs1
        let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length) (encVal vr)
        have hpres3 : ∀ k, k < vs.length → f3[k]? = s.frame[k]? := fun k hk =>
          (frameSet_getElem?_ne _ (by omega)).trans
            ((frameSet_getElem?_ne _ (by omega)).trans (hpres1 k hk))
        have hv3 : f3[vs.length]? = some (encVal vr) := by
          simpa only [hdu] using frameSet_getElem?_self (f := f2) (s := UInt16.ofNat vs.length)
            (encVal vr) (by rw [frameSet_length, hflen1]; omega)
        simp only [List.length_append, List.length_cons, List.length_nil]
        exact ⟨f3, by simpa only [s2, s1, Nat.add_assoc] using
            reachIn_trans hr1 (reachIn_trans (reachIn_step hs0) (reachIn_step hs1)),
          by rw [frameSet_length, frameSet_length, hflen1], hreq,
          envRel_push1 hrel (by rw [frameSet_length, frameSet_length, hflen1, hlen])
            (by omega) (by omega) hpres3 vr hv3,
          hpres3⟩
  | popcnt n =>
    clear hc
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_popcnt] at hreq
    let code : List RB64.Instr :=
      if n == 0 then [.movi (UInt16.ofNat vs.length) 0]
      else QbeToRB64.emitUnary vs.length a .cpop
    change RB64.CodeSliceAt R.code s.pc code at hcode
    change ∃ frame', RB64.ReachIn R code.length s
      { s with pc := s.pc + code.length, frame := frame' } ∧ _
    dsimp only [code] at hcode ⊢
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      have hx : popcnt64 (encVal va) = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc, popcnt64_eq_popcntAux hpos hsup va]; exact hsim.1
      exact reachIn_emitUnary h65 s vs a va vr .cpop popcnt64
        (fun _ _ _ hg => step_of_codeAt_cpop hg) hx hcode hrel hreq hlen ha
  | _ => cases hc

end LeanQbe.T.FastInterp.RB64
