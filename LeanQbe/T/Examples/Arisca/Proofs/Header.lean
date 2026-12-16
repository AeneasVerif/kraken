/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Header
public import LeanQbe.T.Examples.Arisca.Spec.Header
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.BytesWord

/-!
# Segment Certificate & WP Soundness Proofs for `Arisca.Src.Header` (`Arisca.Proofs.Header`)

Coalesced WP soundness proofs for all `10` `Header` functions (`ar_rd32`, `ar_next_word`,
`ar_aalloc`, `u64_mul128`, `ar_cmul`, `ar_cadd`, `ar_csub`, `ar_cneg`, `ar_cfrom_small`,
`ar_cpow2`) establishing `specs_sigs` and `SegCert [] Src.Header.fns Spec.Header.specs`
(`0` `public section`, `0` exported internal `*Lemmas*`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

/-! ## 1. Shared `BitVec` & `coeff128` Arithmetic Helpers -/

private theorem bv_eq_sub_of_add_eq {w : Nat} {a b c : BitVec w} (h : a + b = c) :
    a = c - b := by rw [← h, BitVec.add_sub_cancel]

private theorem bv_eq_neg_of_add_eq_zero {w : Nat} {a b : BitVec w} (h : a + b = 0#w) :
    a = -b := by rw [bv_eq_sub_of_add_eq h, BitVec.zero_sub]

private theorem mod_pow128_mul64 (a b : Nat) :
    (a + 2 ^ 64 * (b % 2 ^ 64)) % 2 ^ 128 = (a + 2 ^ 64 * b) % 2 ^ 128 := by
  have hpow : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
  rw [hpow, Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left, ← Nat.add_mod]

private theorem toNat_add3_mod64 (x y z : BitVec 64) :
    (x + y + z).toNat = (x.toNat + y.toNat + z.toNat) % 2 ^ 64 := by
  simp only [BitVec.toNat_add, Nat.mod_add_mod]

private theorem coeff128_add_of_nat (n : Nat) (a b c d : BitVec 64) :
    coeff128 n a b + coeff128 n c d =
      BitVec.ofNat n ((a.toNat + 2 ^ 64 * b.toNat) + (c.toNat + 2 ^ 64 * d.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [coeff128, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

/-! ## 2. Word Cursor & Bump Allocator (`ar_rd32`, `ar_next_word`, `ar_aalloc`) -/

private theorem u32LE_bv32 (b0 b1 b2 b3 : UInt8) :
    b0.toBitVec.setWidth 32 |||
      (b1.toBitVec.setWidth 32 <<< (8 : Nat)) |||
      (b2.toBitVec.setWidth 32 <<< (16 : Nat)) |||
      (b3.toBitVec.setWidth 32 <<< (24 : Nat)) =
      BitVec.ofNat 32 (u32LE b0 b1 b2 b3) := by
  have hb (b : UInt8) : b.toBitVec = BitVec.ofNat 8 b.toNat := BitVec.eq_of_toNat_eq (by simp)
  rw [hb b0, hb b1, hb b2, hb b3, FC.BytesU32.u32OfBytesLE_pack]
  congr 1; unfold u32LE FC.BytesU32.u32OfBytesLE; omega

private theorem ar_rd32_wp (Γ : T.Env) :
    ∀ xs m Q X, arRd32Spec xs m Q X → Func.wp Γ ar_rd32_body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨base, bs, off, R, rfl, hfit, hlen, hm, hQ⟩
  sym => fsteps; ftactic =>
      refine Eq.mpr ?_ hQ
      congr 2
      simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
      exact u32LE_bv32 _ _ _ _

private theorem ar_next_word_wp (Γ : T.Env)
    (hRd : Γ.Has "ar_rd32" arRd32Spec) :
    ∀ xs m Q X, arNextWordSpec xs m Q X → Func.wp Γ ar_next_word_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, artBytes, R, hart, hnw, hm, hQ⟩
  sym =>
    fsteps
    · ftactic =>
        have hge : ¬ s.pos.toNat < s.nw.toNat := by wnf_omega
        exact hQ false 0#32 s m (by simp [hge]) hm
    · fcall (Env.Has.of_le (as := [i64]) (bs := [i32]) hRd
        (S := fun ⟨p, ⟨⟩⟩ m Q _ => ∃ base bs R,
          p = base + BitVec.ofNat 64 (4 * s.pos.toNat) ∧
          4 * s.pos.toNat + 4 ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧ (bytes base bs ⋆ R) m ∧
          Q (BitVec.ofNat 32 (wordAt bs s.pos.toNat), ⟨⟩) m)
        fun _ _ _ _ ⟨base, bs, R, h⟩ => ⟨base, bs, 4 * s.pos.toNat, R, h⟩)
      fsteps
      ftactic =>
        have hlt : s.pos.toNat < s.nw.toNat := by wnf_omega
        exact hQ true (BitVec.ofNat 32 (wordAt artBytes s.pos.toNat))
          { s with pos := s.pos + 1 } _ (by simp [hlt])
          (by rw [arCtxMem_eq_bytes (by have := (‹ArCtxLengthsOk s ∧ _›).1; ar_ctx_lengths)]
              simp only [toArCtx_set_pos] at *; fperm)

private theorem ar_aalloc_wp (Γ : T.Env) :
    ∀ xs m Q X, arAallocSpec xs m Q X → Func.wp Γ ar_aalloc_body xs m Q X := by
  rintro ⟨cx, nbytes, ⟨⟩⟩ m Q X ⟨s, R, hwpos, htop, hfit, hm, hQ⟩
  have hpad_nat := bv64_pad8_toNat s.top
  sym =>
    fsteps
    · ftactic => exact hQ 0#64 s m (Or.inl ⟨rfl, rfl, hm⟩)
    · ftactic => exact hQ 0#64 s m (Or.inl ⟨rfl, rfl, hm⟩)
    · ftactic =>
        let pad := (8 - s.top.toNat % 8) % 8
        let t := s.top.toNat + pad
        have hfit_t : t + nbytes.toNat ≤ s.wlen.toNat := by dsimp only [t, pad]; wnf_omega
        have hadr1 : s.top + ((8 - (s.top &&& 7)) &&& 7) = BitVec.ofNat 64 t := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hpad_nat, BitVec.toNat_ofNat]
        have htop_eq : s.top + ((8 - (s.top &&& 7)) &&& 7) + nbytes =
            BitVec.ofNat 64 (t + nbytes.toNat) := by
          rw [hadr1]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have hret_ne : s.w + BitVec.ofNat 64 t ≠ 0#64 := by
          intro h0
          have := congrArg BitVec.toNat h0
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0#64).toNat = 0 from rfl] at this
          dsimp only [t, pad] at this hfit_t; omega
        rw [hadr1]
        have hreg : region (s.w + s.top) (s.wlen.toNat - s.top.toNat) =
            (region (s.w + s.top) pad ⋆ region (s.w + BitVec.ofNat 64 t) nbytes.toNat ⋆
              region (s.w + BitVec.ofNat 64 (t + nbytes.toNat))
                (s.wlen.toNat - (t + nbytes.toNat))) := by
          have h1 := region_merge_eq (a := s.w + BitVec.ofNat 64 t)
            (n1 := nbytes.toNat) (n2 := s.wlen.toNat - (t + nbytes.toNat))
            (n := s.wlen.toNat - t) (by omega) (by omega)
          have h2 := region_merge_eq (a := s.w + s.top) (n1 := pad) (n2 := s.wlen.toNat - t)
            (n := s.wlen.toNat - s.top.toNat) (by dsimp only [t, pad]; omega) (by omega)
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
          have hst : s.w + s.top + BitVec.ofNat 64 pad = s.w + BitVec.ofNat 64 t := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            dsimp only [t, pad]; omega
          rw [hst] at h2; rw [← h2, ← h1]; fperm
        have htop_eq' : s.top + (8#64 - (s.top &&& 7#64) &&& 7#64) + nbytes =
            BitVec.ofNat 64 (t + nbytes.toNat) := htop_eq
        exact hQ (s.w + BitVec.ofNat 64 t) { s with top := BitVec.ofNat 64 (t + nbytes.toNat) } _
          (Or.inr ⟨hret_ne, hfit_t, rfl, rfl, by
            rw [arCtxMem_eq_bytes (by have := (‹ArCtxLengthsOk s ∧ _›).1; ar_ctx_lengths)]
            simp only [toArCtx_set_top, htop_eq', hreg] at *
            dsimp only [t, pad] at *; fperm⟩)

/-! ## 3. 128-Bit Modular Arithmetic (`u64_mul128`, `ar_cmul`, `ar_cadd`, `ar_csub`, `ar_cneg`) -/

private theorem bv64_and_lo32 (x : BitVec 64) : (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

private theorem bv64_ushr32 (x : BitVec 64) : (x >>> (32 : Nat)).toNat = x.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem nat_or_shl32 (a c : Nat) (ha : a < 2 ^ 32) : a ||| (c <<< 32) = a + (c <<< 32) := by
  rw [Nat.shiftLeft_eq]; apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 32
  · have hpow : 2 ^ 32 = (2 * 2 ^ (32 - i - 1)) * 2 ^ i := by
      have h1 : 2 * 2 ^ (32 - i - 1) = 2 ^ (32 - i) := by
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, show 32 - i - 1 + 1 = 32 - i by omega]
      rw [h1, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hmul : c * 2 ^ 32 = (2 * (c * 2 ^ (32 - i - 1))) * 2 ^ i := by
      rw [hpow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hpowPos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have h0 : (c * 2 ^ 32).testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hmul, Nat.mul_div_left _ hpowPos,
        Nat.and_comm 1, Nat.and_one_is_mod, Nat.mul_mod_right]; decide
    have ha1 : (a + c * 2 ^ 32) / 2 ^ i % 2 = a / 2 ^ i % 2 := by
      rw [hmul, Nat.add_mul_div_right _ _ hpowPos, Nat.mul_comm 2, Nat.add_mul_mod_self_right]
    rw [h0, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, ha1]
  · have hge : 32 ≤ i := by omega
    have hpow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have ha0 : a.testBit i = false := by
      have hlti : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlti]; decide
    have hc1 : (a + c * 2 ^ 32) / 2 ^ i = c / 2 ^ (i - 32) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt ha, Nat.zero_add]
    have hc2 : (c * 2 ^ 32) / 2 ^ i = c / 2 ^ (i - 32) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_left c (by decide : 0 < 2 ^ 32)]
    rw [ha0, Bool.false_or]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hc1, hc2]

private theorem or_shl32_eq (x y : BitVec 64) :
    ((x &&& 0xFFFFFFFF#64) ||| (y <<< (32 : Nat))).toNat =
      x.toNat % 2 ^ 32 + 2 ^ 32 * (y.toNat % 2 ^ 32) := by
  have hx := bv64_and_lo32 x
  have hy_sh : (y <<< (32 : Nat)).toNat = (y.toNat % 2 ^ 32) <<< 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hpow : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    rw [hpow, Nat.mul_comm y.toNat (2 ^ 32), Nat.mul_mod_mul_left, Nat.mul_comm (2 ^ 32)]
  have hlt : (x &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := hx ▸ Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_or, hy_sh, nat_or_shl32 _ _ hlt, Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 32), hx]

private theorem u64_mul128_wp (Γ : T.Env) :
    ∀ xs m Q X, u64Mul128Spec xs m Q X → Func.wp Γ u64_mul128_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  sym => fsteps; ftactic =>
      let a0 := a &&& 0xFFFFFFFF#64
      let a1 := a >>> (32 : Nat)
      let b0 := b &&& 0xFFFFFFFF#64
      let b1 := b >>> (32 : Nat)
      let p00 := a0 * b0
      let p01 := a0 * b1
      let p10 := a1 * b0
      let p11 := a1 * b1
      let mid := (p00 >>> (32 : Nat)) + (p01 &&& 0xFFFFFFFF#64) + (p10 &&& 0xFFFFFFFF#64)
      change ((p00 &&& 0xFFFFFFFF#64) ||| (mid <<< (32 : Nat))).toNat +
          2 ^ 64 *
            (p11 + (p01 >>> (32 : Nat)) + (p10 >>> (32 : Nat)) + (mid >>> (32 : Nat))).toNat =
        a.toNat * b.toNat
      have ha0 : a0.toNat = a.toNat % 2 ^ 32 := bv64_and_lo32 a
      have ha1 : a1.toNat = a.toNat / 2 ^ 32 := bv64_ushr32 a
      have hb0 : b0.toNat = b.toNat % 2 ^ 32 := bv64_and_lo32 b
      have hb1 : b1.toNat = b.toNat / 2 ^ 32 := bv64_ushr32 b
      have ha0lt : a0.toNat < 2 ^ 32 := ha0 ▸ Nat.mod_lt _ (by decide)
      have ha1lt : a1.toNat < 2 ^ 32 := by rw [ha1]; have := a.isLt; omega
      have hb0lt : b0.toNat < 2 ^ 32 := hb0 ▸ Nat.mod_lt _ (by decide)
      have hb1lt : b1.toNat < 2 ^ 32 := by rw [hb1]; have := b.isLt; omega
      have hp00 : p00.toNat = a0.toNat * b0.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.mul_lt_mul'' ha0lt hb0lt)]
      have hp01 : p01.toNat = a0.toNat * b1.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.mul_lt_mul'' ha0lt hb1lt)]
      have hp10 : p10.toNat = a1.toNat * b0.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.mul_lt_mul'' ha1lt hb0lt)]
      have hp11 : p11.toNat = a1.toNat * b1.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.mul_lt_mul'' ha1lt hb1lt)]
      have hmid : mid.toNat = p00.toNat / 2 ^ 32 + p01.toNat % 2 ^ 32 + p10.toNat % 2 ^ 32 := by
        have hlt : p00.toNat / 2 ^ 32 + p01.toNat % 2 ^ 32 + p10.toNat % 2 ^ 32 < 2 ^ 64 := by
          have : p00.toNat / 2 ^ 32 < 2 ^ 32 := by
            have := Nat.mul_lt_mul'' ha0lt hb0lt; rw [← hp00] at this; omega
          have := Nat.mod_lt p01.toNat (by decide : 0 < 2 ^ 32)
          have := Nat.mod_lt p10.toNat (by decide : 0 < 2 ^ 32)
          omega
        simp only [mid, BitVec.toNat_add, bv64_ushr32, bv64_and_lo32]
        rw [Nat.mod_eq_of_lt (by omega : p00.toNat / 2 ^ 32 + p01.toNat % 2 ^ 32 < 2 ^ 64),
          Nat.mod_eq_of_lt hlt]
      have hhi_lt :
          p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 + mid.toNat / 2 ^ 32 < 2 ^ 64 := by
        have h11 : p11.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
          rw [hp11]; exact Nat.mul_le_mul (by omega) (by omega)
        have h00 : p00.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
          have : p00.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
            rw [hp00]; exact Nat.mul_le_mul (by omega) (by omega)
          omega
        have h01 : p01.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
          have : p01.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
            rw [hp01]; exact Nat.mul_le_mul (by omega) (by omega)
          omega
        have h10 : p10.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
          have : p10.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
            rw [hp10]; exact Nat.mul_le_mul (by omega) (by omega)
          omega
        have hm : mid.toNat / 2 ^ 32 ≤ 2 := by
          have := Nat.mod_lt p01.toNat (by decide : 0 < 2 ^ 32)
          have := Nat.mod_lt p10.toNat (by decide : 0 < 2 ^ 32)
          rw [hmid]; omega
        omega
      have hlo : ((p00 &&& 0xFFFFFFFF#64) ||| (mid <<< (32 : Nat))).toNat =
          p00.toNat % 2 ^ 32 + 2 ^ 32 * (mid.toNat % 2 ^ 32) := or_shl32_eq p00 mid
      have hhi : (p11 + (p01 >>> (32 : Nat)) + (p10 >>> (32 : Nat)) + (mid >>> (32 : Nat))).toNat =
          p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 + mid.toNat / 2 ^ 32 := by
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
          bv64_ushr32, bv64_ushr32, bv64_ushr32,
          Nat.mod_eq_of_lt (by omega : p11.toNat + p01.toNat / 2 ^ 32 < 2 ^ 64),
          Nat.mod_eq_of_lt
            (by omega : p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 < 2 ^ 64),
          Nat.mod_eq_of_lt hhi_lt]
      have ha_eq : a.toNat = a0.toNat + 2 ^ 32 * a1.toNat := by rw [ha0, ha1]; omega
      have hb_eq : b.toNat = b0.toNat + 2 ^ 32 * b1.toNat := by rw [hb0, hb1]; omega
      rw [hlo, hhi]
      have hmid_split : mid.toNat = mid.toNat % 2 ^ 32 + 2 ^ 32 * (mid.toNat / 2 ^ 32) := by omega
      have hp00_split : p00.toNat = p00.toNat % 2 ^ 32 + 2 ^ 32 * (p00.toNat / 2 ^ 32) := by omega
      have hp01_split : p01.toNat = p01.toNat % 2 ^ 32 + 2 ^ 32 * (p01.toNat / 2 ^ 32) := by omega
      have hp10_split : p10.toNat = p10.toNat % 2 ^ 32 + 2 ^ 32 * (p10.toNat / 2 ^ 32) := by omega
      have hpow64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
      rw [ha_eq, hb_eq]
      calc
        p00.toNat % 2 ^ 32 + 2 ^ 32 * (mid.toNat % 2 ^ 32) +
            2 ^ 64 * (p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 + mid.toNat / 2 ^ 32)
          = p00.toNat % 2 ^ 32 + 2 ^ 32 * (mid.toNat % 2 ^ 32 + 2 ^ 32 * (mid.toNat / 2 ^ 32)) +
            2 ^ 64 * (p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32) := by
            rw [hpow64]; simp only [Nat.mul_add, Nat.mul_assoc]; ac_rfl
        _ = p00.toNat % 2 ^ 32 + 2 ^ 32 * mid.toNat +
            2 ^ 64 * (p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32) := by rw [← hmid_split]
        _ = (p00.toNat % 2 ^ 32 + 2 ^ 32 * (p00.toNat / 2 ^ 32)) +
            2 ^ 32 * ((p01.toNat % 2 ^ 32 + 2 ^ 32 * (p01.toNat / 2 ^ 32)) +
              (p10.toNat % 2 ^ 32 + 2 ^ 32 * (p10.toNat / 2 ^ 32))) +
            2 ^ 64 * p11.toNat := by
            rw [hmid, hpow64]; simp only [Nat.mul_add, Nat.mul_assoc]; ac_rfl
        _ = p00.toNat + 2 ^ 32 * (p01.toNat + p10.toNat) + 2 ^ 64 * p11.toNat := by
            rw [← hp00_split, ← hp01_split, ← hp10_split]
        _ = (a0.toNat + 2 ^ 32 * a1.toNat) * (b0.toNat + 2 ^ 32 * b1.toNat) := by
            rw [hp00, hp01, hp10, hp11, hpow64]
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; ac_rfl

private theorem ar_cmul_wp (Γ : T.Env)
    (hMul : Γ.Has "u64_mul128" u64Mul128Spec) :
    ∀ xs m Q X, arCmulSpec xs m Q X → Func.wp Γ ar_cmul_body xs m Q X := by
  rintro ⟨cx, al, ah, bl, bh, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  sym => fsteps; ftactic =>
      refine wp_call_of_spec _ _ (hMul _ _ _ _ fun l h hm128 => ?_)
      sym => fsteps; ftactic =>
          rw [coeff128_mask hmasks]
          have hmul_eq : coeff128 s.modW al ah * coeff128 s.modW bl bh =
              BitVec.ofNat s.modW
                ((al.toNat + 2 ^ 64 * ah.toNat) * (bl.toNat + 2 ^ 64 * bh.toNat)) := by
            apply BitVec.eq_of_toNat_eq
            simp only [coeff128, BitVec.toNat_mul, BitVec.toNat_ofNat,
              Nat.mul_mod_mod, Nat.mod_mul_mod]
          rw [hmul_eq]; apply coeff128_eq_of_mod128 hmasks.2.1
          have hpow : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
          have hh : (h + al * bh + ah * bl).toNat =
              (h.toNat + al.toNat * bh.toNat + ah.toNat * bl.toNat) % 2 ^ 64 := by
            simp [BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod, Nat.mul_mod]
          rw [hh, mod_pow128_mul64]
          have hrhs : (al.toNat + 2 ^ 64 * ah.toNat) * (bl.toNat + 2 ^ 64 * bh.toNat) =
              (al.toNat * bl.toNat + 2 ^ 64 * (al.toNat * bh.toNat + ah.toNat * bl.toNat)) +
                2 ^ 128 * (ah.toNat * bh.toNat) := by
            rw [hpow]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; ac_rfl
          change l.toNat + 2 ^ 64 * h.toNat = al.toNat * bl.toNat at hm128
          rw [hrhs, Nat.add_mul_mod_self_left, ← hm128]
          congr 1; simp only [Nat.mul_add]; ac_rfl

private theorem ar_cadd_wp (Γ : T.Env) :
    ∀ xs m Q X, arCaddSpec xs m Q X → Func.wp Γ ar_cadd_body xs m Q X := by
  rintro ⟨cx, al, ah, bl, bh, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  sym =>
    fsteps
    all_goals ftactic =>
      rw [coeff128_mask hmasks, coeff128_add_of_nat]; apply coeff128_eq_of_mod128 hmasks.2.1
      rw [toNat_add3_mod64, mod_pow128_mul64]
      congr 1
      wnf_omega

private theorem ar_csub_wp (Γ : T.Env) :
    ∀ xs m Q X, arCsubSpec xs m Q X → Func.wp Γ ar_csub_body xs m Q X := by
  rintro ⟨cx, al, ah, bl, bh, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  sym =>
    fsteps
    all_goals ftactic =>
      rw [coeff128_mask hmasks]; apply bv_eq_sub_of_add_eq
      rw [coeff128_add_of_nat]; apply coeff128_eq_of_mod128 hmasks.2.1
      wnf_omega

private theorem toNat_not64 (x : BitVec 64) : (~~~x).toNat = 2 ^ 64 - 1 - x.toNat := by
  rw [BitVec.toNat_not]

private theorem ar_cneg_wp (Γ : T.Env) :
    ∀ xs m Q X, arCnegSpec xs m Q X → Func.wp Γ ar_cneg_body xs m Q X := by
  rintro ⟨cx, al, ah, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  sym =>
    fsteps
    all_goals ftactic =>
      rw [coeff128_mask hmasks]; apply bv_eq_neg_of_add_eq_zero
      rw [coeff128_add_of_nat]; apply coeff128_eq_of_mod128 hmasks.2.1
      have hal := al.isLt
      have hah := ah.isLt
      simp only [← BitVec.toNat_inj, BitVec.toNat_add, toNat_not64,
        show (1 : BitVec 64).toNat = 1 from rfl, show (0 : BitVec 64).toNat = 0 from rfl] at *
      omega

/-! ## 4. Small Constants & Power-of-Two (`ar_cfrom_small`, `ar_cpow2`) -/

private theorem nat_add_sub_mid (x M K : Nat) (hx : x ≤ K) : x + M + (K - x) = M + K := by omega

private theorem pow64_mul_pred_add : 2 ^ 64 * (2 ^ 64 - 1) + 2 ^ 64 = 2 ^ 128 := by
  have h1 : 2 ^ 64 * (2 ^ 64 - 1) + 2 ^ 64 = 2 ^ 64 * ((2 ^ 64 - 1) + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [h1, Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 2)), ← Nat.pow_add]

private theorem coeff128_from_small_neg (n : Nat) (hn2 : n ≤ 128) (v : BitVec 64)
    (hmsb : 2 ^ 63 ≤ v.toNat) : coeff128 n v (~~~0) = BitVec.ofInt n v.toInt := by
  have hadd_eq : coeff128 n v (~~~0) + BitVec.ofNat n (2 ^ 64 - v.toNat) = 0#n := by
    apply BitVec.eq_of_toNat_eq
    have hvlt := v.isLt
    have htot : (v.toNat + 2 ^ 64 * (~~~0 : BitVec 64).toNat) + (2 ^ 64 - v.toNat) =
        2 ^ n * 2 ^ (128 - n) := by
      rw [toNat_not64, show (0 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero,
        nat_add_sub_mid v.toNat (2 ^ 64 * (2 ^ 64 - 1)) (2 ^ 64) (Nat.le_of_lt hvlt),
        pow64_mul_pred_add, ← Nat.pow_add, Nat.add_sub_cancel' hn2]
    dsimp only [coeff128]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      ← Nat.add_mod, htot, Nat.mul_mod_right]
    exact (Nat.zero_mod _).symm
  have hneg := bv_eq_neg_of_add_eq_zero hadd_eq
  have hvint : v.toInt = (v.toNat : Int) - ((2 ^ 64 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    by_cases h : 2 * v.toNat < 2 ^ 64
    · omega
    · simp only [h, ↓reduceIte]
  rw [hneg, hvint]
  have : (v.toNat : Int) - ((2 ^ 64 : Nat) : Int) = -((2 ^ 64 - v.toNat : Nat) : Int) := by
    have := v.isLt; omega
  rw [this, BitVec.ofInt_neg, BitVec.ofInt_natCast]

private theorem coeff128_from_small_pos (n : Nat) (v : BitVec 64) (hmsb : v.toNat < 2 ^ 63) :
    coeff128 n v 0 = BitVec.ofInt n v.toInt := by
  have hvint : v.toInt = (v.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    by_cases h : 2 * v.toNat < 2 ^ 64
    · simp only [h, ↓reduceIte]
    · omega
  rw [hvint, BitVec.ofInt_natCast]
  rw [coeff128, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]

private theorem ar_cfrom_small_wp (Γ : T.Env) :
    ∀ xs m Q X, arCfromSmallSpec xs m Q X → Func.wp Γ ar_cfrom_small_body xs m Q X := by
  rintro ⟨cx, v, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  sym =>
    fsteps
    · ftactic =>
        rw [coeff128_mask hmasks]
        have hmsb : 2 ^ 63 ≤ v.toNat := by
          have hnz : (v >>> (63 : Nat)).toNat ≠ 0 :=
            fun h => ‹¬v >>> (63 : Nat) = 0› (BitVec.eq_of_toNat_eq h)
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hnz; omega
        exact coeff128_from_small_neg s.modW hmasks.2.1 v hmsb
    · ftactic =>
        rw [coeff128_mask hmasks]
        have hmsb : v.toNat < 2 ^ 63 := by
          have hz : (v >>> (63 : Nat)).toNat = 0 := congrArg BitVec.toNat ‹v >>> (63 : Nat) = 0›
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hz; omega
        exact coeff128_from_small_pos s.modW v hmsb

private theorem coeff128_pow2_lo (n : Nat) (e : BitVec 32) (hlt : e.toNat < 64) :
    coeff128 n ((1 : BitVec 64) <<< ((BitVec.setWidth 64 e).toNat % 64)) 0 =
      BitVec.ofNat n (2 ^ e.toNat) := by
  have h1 : ((1 : BitVec 64) <<< ((BitVec.setWidth 64 e).toNat % 64)).toNat = 2 ^ e.toNat := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : e.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)]
  rw [coeff128, h1, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]

private theorem coeff128_pow2_hi (n : Nat) (e : BitVec 32) (hge64 : 64 ≤ e.toNat)
    (hlt128 : e.toNat < 128) :
    coeff128 n 0 ((1 : BitVec 64) <<< ((BitVec.setWidth 64 (e - 64)).toNat % 64)) =
      BitVec.ofNat n (2 ^ e.toNat) := by
  have hsub : (e - 64).toNat = e.toNat - 64 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge64)
  have hlt2 : e.toNat - 64 < 64 := by omega
  have h1 : ((1 : BitVec 64) <<< ((BitVec.setWidth 64 (e - 64)).toNat % 64)).toNat =
      2 ^ (e.toNat - 64) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hsub,
      show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : e.toNat - 64 < 2 ^ 64),
      Nat.mod_eq_of_lt hlt2, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt2)]
  rw [coeff128, h1, show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_add,
    ← Nat.pow_add, Nat.add_sub_cancel' hge64]

private theorem ar_cpow2_wp (Γ : T.Env) :
    ∀ xs m Q X, arCpow2Spec xs m Q X → Func.wp Γ ar_cpow2_body xs m Q X := by
  rintro ⟨cx, e, ⟨⟩⟩ m Q X ⟨s, R, hmasks, hm, hQ⟩
  sym =>
    fsteps
    · ftactic =>
        have hlt : e.toNat < 64 := by wnf_omega
        have hlt128 : e.toNat < 128 := by omega
        rw [coeff128_mask hmasks]
        simp only [hlt128, ↓reduceIte]; exact coeff128_pow2_lo s.modW e hlt
    · ftactic =>
        have hge64 : 64 ≤ e.toNat := by wnf_omega
        have hlt128 : e.toNat < 128 := by wnf_omega
        rw [coeff128_mask hmasks]
        simp only [hlt128, ↓reduceIte]; exact coeff128_pow2_hi s.modW e hge64 hlt128
    · ftactic =>
        have hge128 : ¬ e.toNat < 128 := by wnf_omega
        rw [coeff128_mask hmasks]; simp only [hge128, ↓reduceIte]; exact coeff128_zero _

/-! ## 5. Segment Certificate (`specs_sigs` & `cert`) -/

/-- Signature list of `Spec.Header.specs` matches `Src.Header.fns` 1-to-1. -/
public theorem specs_sigs :
    specs.map SpecEntry.sig = fns.map Fn.sig := rfl

private theorem has_at {Γ : T.Env} {ts : List SpecEntry} (h : Γ.Sat ts) (i : Nat)
    {e : SpecEntry} (he : ts[i]? = some e) (hx : e.spec.XFree := by xfree) :
    Γ.Has e.name e.spec :=
  T.Env.Sat.has h (List.mem_of_getElem? he) hx

/-- Canonical segment certificate for `Arisca.Src.Header` (`10` functions, `deps = []`). -/
public theorem cert :
    SegCert ([] : List SpecEntry) fns specs := by
  intro Γ _ hSat
  have hRd := has_at hSat 0 rfl
  have hMul := has_at hSat 3 rfl
  simp only [TableImpl, fns, arisca_hdr_fns, specs]
  exact
    ⟨ SpecEntry.Impl.of (ar_rd32_wp Γ)
    , SpecEntry.Impl.of (ar_next_word_wp Γ hRd)
    , SpecEntry.Impl.of (ar_aalloc_wp Γ)
    , SpecEntry.Impl.of (u64_mul128_wp Γ)
    , SpecEntry.Impl.of (ar_cmul_wp Γ hMul)
    , SpecEntry.Impl.of (ar_cadd_wp Γ)
    , SpecEntry.Impl.of (ar_csub_wp Γ)
    , SpecEntry.Impl.of (ar_cneg_wp Γ)
    , SpecEntry.Impl.of (ar_cfrom_small_wp Γ)
    , SpecEntry.Impl.of (ar_cpow2_wp Γ)
    , trivial
    ⟩

end LeanQbe.T.Examples.Arisca.Proofs.Header
