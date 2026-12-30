/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrSqrC2Comba
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrField

/-!
# Core 2 Inline `fe_sqr` Stage 2+3 & End-to-End Execution (`Ecdh4Bio.SubrSqrC2`)

Certifies Stage 2 (`0x07ac .. 0x0960`, inline 1-pass Montgomery reduction) and Stage 3
(`0x0960 .. 0x09bc`, epilogue + inline lazy fold + `ret`) of Core 2 `fe_sqr`, and composes
with `feSqrC2_comba_exec` (`0x038c .. 0x07ac`) to yield the complete `feSqr_c2_exec` theorem:
  `(imemReadFe8 im' outPtr).val % p256 = montMul x.val x.val`
with exact secret-independent `CoreObsIoExec 2` trace and clean stack + output framing.
-/

set_option autoImplicit false
set_option exponentiation.threshold 520

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Pure BitVec 32 & 512-Bit Montgomery / Lazy-Fold Arithmetic -/

private theorem bv32_add_carry_c2 (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult b then 1#32 else 0#32).toNat =
      a.toNat + b.toNat := by
  have := a.isLt; have := b.isLt
  split <;> rename_i h
  · rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_add] at h
    rw [BitVec.toNat_add]; change _ + 2 ^ 32 * 1 = _; omega
  · rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_add] at h
    rw [BitVec.toNat_add]; change _ + 2 ^ 32 * 0 = _; omega

private theorem bv32_sub_borrow_c2 (a b : BitVec 32) :
    (a - b).toNat + b.toNat =
      a.toNat + 2 ^ 32 * (if a.ult b then 1#32 else 0#32).toNat := by
  have := a.isLt; have := b.isLt
  split <;> rename_i h
  · rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h
    rw [BitVec.toNat_sub]; change _ = _ + 2 ^ 32 * 1; omega
  · rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h
    rw [BitVec.toNat_sub]; change _ = _ + 2 ^ 32 * 0; omega

private theorem bv32_sub_c_xori1 (a b : BitVec 32) :
    (a - b).toNat + b.toNat +
      2 ^ 32 * ((if a.ult b then 1#32 else 0#32) ^^^ 1#32).toNat =
      a.toNat + 2 ^ 32 := by
  have hb := bv32_sub_borrow_c2 a b
  cases h : a.ult b <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hb ⊢
  · change _ + 2 ^ 32 * 1 = _; change _ = _ + 2 ^ 32 * 0 at hb; omega
  · change _ + 2 ^ 32 * 0 = _; change _ = _ + 2 ^ 32 * 1 at hb; omega

private theorem bv32_not_toNat (a : BitVec 32) :
    (a ^^^ 0xffffffff#32).toNat + a.toNat + 1 = 2 ^ 32 := by
  have h1 : a ^^^ 0xffffffff#32 = ~~~a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hf : ∀ k : Fin 32, (0xffffffff#32 : BitVec 32).getLsbD k.val = true := by decide
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_not, hf ⟨i, hi⟩]
    simp only [hi, decide_true, Bool.true_and, Bool.xor_true]
  rw [h1, BitVec.toNat_not]; have := a.isLt; omega

private theorem bv32_seqz_dec (a : BitVec 32) :
    (a + 0xffffffff#32).toNat + 1 =
      a.toNat + 2 ^ 32 * (if a.ult 1#32 then 1#32 else 0#32).toNat := by
  have := a.isLt
  by_cases h0 : a.toNat = 0
  · obtain rfl : a = 0#32 := BitVec.eq_of_toNat_eq h0; decide
  · have hlt : a.ult 1#32 = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]; change ¬(a.toNat < 1); omega
    rw [hlt]; change (a + 0xffffffff#32).toNat + 1 = a.toNat + 2 ^ 32 * 0
    rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl]; omega

private theorem bv32_add_noov {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv32_sub_toNat_le {a b : BitVec 32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have := a.isLt; have := b.isLt; rw [BitVec.toNat_sub]; omega

private theorem addC_eq {a b s c : BitVec 32} (hs : a + b = s)
    (hc : (if s.ult b then 1#32 else 0#32) = c) :
    s.toNat + 2 ^ 32 * c.toNat = a.toNat + b.toNat ∧ c.toNat ≤ 1 := by
  subst hs hc; exact ⟨bv32_add_carry_c2 a b, by split <;> decide⟩

private theorem subB_eq {a b d bor : BitVec 32} (hd : a - b = d)
    (hbor : (if a.ult b then 1#32 else 0#32) = bor) :
    d.toNat + b.toNat = a.toNat + 2 ^ 32 * bor.toNat ∧ bor.toNat ≤ 1 := by
  subst hd hbor; exact ⟨bv32_sub_borrow_c2 a b, by split <;> decide⟩

private theorem accC_eq {a b kIn s c kOut : BitVec 32} (hs : a + b = s)
    (hc : (if s.ult b then 1#32 else 0#32) = c) (hk : kIn + c = kOut) (hkIn : kIn.toNat < 16) :
    s.toNat + 2 ^ 32 * kOut.toNat = a.toNat + b.toNat + 2 ^ 32 * kIn.toNat ∧
    kOut.toNat ≤ kIn.toNat + 1 := by
  have ⟨e1, hc1⟩ := addC_eq hs hc
  have hno := hk ▸ bv32_add_noov (a := kIn) (b := c) (by omega)
  exact ⟨by omega, by omega⟩

private theorem add2C_eq {a b c sa ca s cb k : BitVec 32}
    (h1 : a + b = sa) (hc1 : (if sa.ult b then 1#32 else 0#32) = ca)
    (h2 : sa + c = s) (hc2 : (if s.ult c then 1#32 else 0#32) = cb) (hk : cb + ca = k) :
    s.toNat + 2 ^ 32 * k.toNat = a.toNat + b.toNat + c.toNat := by
  have ⟨e1, b1⟩ := addC_eq h1 hc1
  have ⟨e2, b2⟩ := addC_eq h2 hc2
  have := hk ▸ bv32_add_noov (a := cb) (b := ca) (by omega); omega

private theorem add3C_eq {a b c d sa ca sb cb cab s cc k : BitVec 32}
    (h1 : a + b = sa) (hc1 : (if sa.ult b then 1#32 else 0#32) = ca)
    (h2 : sa + c = sb) (hc2 : (if sb.ult c then 1#32 else 0#32) = cb) (hcab : ca + cb = cab)
    (h3 : sb + d = s) (hc3 : (if s.ult d then 1#32 else 0#32) = cc) (hk : cc + cab = k) :
    s.toNat + 2 ^ 32 * k.toNat = a.toNat + b.toNat + c.toNat + d.toNat := by
  have ⟨e1, b1⟩ := addC_eq h1 hc1; have ⟨e2, b2⟩ := addC_eq h2 hc2
  have := hcab ▸ bv32_add_noov (a := ca) (b := cb) (by omega)
  have ⟨e3, b3⟩ := addC_eq h3 hc3
  have := hk ▸ bv32_add_noov (a := cc) (b := cab) (by omega); omega

private theorem subAdd3C_eq {a b c d e s0 b0 k0 s1 ca k1 s2 cb k2 s cc k : BitVec 32}
    (h0 : a - b = s0) (hb0 : (if a.ult b then 1#32 else 0#32) = b0) (hk0 : b0 ^^^ 1#32 = k0)
    (h1 : s0 + c = s1) (hca : (if s1.ult s0 then 1#32 else 0#32) = ca) (hk1 : k0 + ca = k1)
    (h2 : s1 + d = s2) (hcb : (if s2.ult d then 1#32 else 0#32) = cb) (hk2 : k1 + cb = k2)
    (h3 : s2 + e = s) (hcc : (if s.ult e then 1#32 else 0#32) = cc) (hk : cc + k2 = k) :
    s.toNat + b.toNat + 2 ^ 32 * k.toNat = a.toNat + 2 ^ 32 + c.toNat + d.toNat + e.toNat := by
  have e0 : s0.toNat + b.toNat + 2 ^ 32 * k0.toNat = a.toNat + 2 ^ 32 := by
    subst h0 hb0 hk0; exact bv32_sub_c_xori1 a b
  have bk0 : k0.toNat ≤ 1 := by subst hb0 hk0; split <;> decide
  have ⟨e1, b1⟩ := addC_eq ((BitVec.add_comm c s0).trans h1) hca
  have := hk1 ▸ bv32_add_noov (a := k0) (b := ca) (by omega)
  have ⟨e2, b2⟩ := addC_eq h2 hcb
  have := hk2 ▸ bv32_add_noov (a := k1) (b := cb) (by omega)
  have ⟨e3, b3⟩ := addC_eq h3 hcc
  have := hk ▸ bv32_add_noov (a := cc) (b := k2) (by omega); omega

private theorem acc2C_eq {a b c s1 k1 s2 d2 k2 : BitVec 32}
    (h1 : a + b = s1) (hk1 : (if s1.ult b then 1#32 else 0#32) = k1)
    (h2 : s1 + c = s2) (hd2 : (if s2.ult c then 1#32 else 0#32) = d2) (hk2 : k1 + d2 = k2) :
    s2.toNat + 2 ^ 32 * k2.toNat = a.toNat + b.toNat + c.toNat := by
  have ⟨e1, b1⟩ := addC_eq h1 hk1
  have ⟨e2, _⟩ := accC_eq h2 hd2 hk2 (by omega); omega

private theorem acc3C_eq {a b c d s1 k1 s2 d2 k2 s3 d3 k3 : BitVec 32}
    (h1 : a + b = s1) (hk1 : (if s1.ult b then 1#32 else 0#32) = k1)
    (h2 : s1 + c = s2) (hd2 : (if s2.ult c then 1#32 else 0#32) = d2) (hk2 : k1 + d2 = k2)
    (h3 : s2 + d = s3) (hd3 : (if s3.ult d then 1#32 else 0#32) = d3) (hk3 : k2 + d3 = k3) :
    s3.toNat + 2 ^ 32 * k3.toNat = a.toNat + b.toNat + c.toNat + d.toNat := by
  have ⟨e1, b1⟩ := addC_eq h1 hk1
  have ⟨e2, b2⟩ := accC_eq h2 hd2 hk2 (by omega)
  have ⟨e3, _⟩ := accC_eq h3 hd3 hk3 (by omega); omega

private theorem acc4C_eq {a b c d e s1 k1 s2 d2 k2 s3 d3 k3 s4 d4 k4 : BitVec 32}
    (h1 : a + b = s1) (hk1 : (if s1.ult b then 1#32 else 0#32) = k1)
    (h2 : s1 + c = s2) (hd2 : (if s2.ult c then 1#32 else 0#32) = d2) (hk2 : k1 + d2 = k2)
    (h3 : s2 + d = s3) (hd3 : (if s3.ult d then 1#32 else 0#32) = d3) (hk3 : k2 + d3 = k3)
    (h4 : s3 + e = s4) (hd4 : (if s4.ult e then 1#32 else 0#32) = d4) (hk4 : k3 + d4 = k4) :
    s4.toNat + 2 ^ 32 * k4.toNat = a.toNat + b.toNat + c.toNat + d.toNat + e.toNat := by
  have ⟨e1, b1⟩ := addC_eq h1 hk1; have ⟨e2, b2⟩ := accC_eq h2 hd2 hk2 (by omega)
  have ⟨e3, b3⟩ := accC_eq h3 hd3 hk3 (by omega)
  have ⟨e4, _⟩ := accC_eq h4 hd4 hk4 (by omega); omega

private theorem acc5C_eq {a b c d e f s1 k1 s2 d2 k2 s3 d3 k3 s4 d4 k4 s5 d5 k5 : BitVec 32}
    (h1 : a + b = s1) (hk1 : (if s1.ult b then 1#32 else 0#32) = k1)
    (h2 : s1 + c = s2) (hd2 : (if s2.ult c then 1#32 else 0#32) = d2) (hk2 : k1 + d2 = k2)
    (h3 : s2 + d = s3) (hd3 : (if s3.ult d then 1#32 else 0#32) = d3) (hk3 : k2 + d3 = k3)
    (h4 : s3 + e = s4) (hd4 : (if s4.ult e then 1#32 else 0#32) = d4) (hk4 : k3 + d4 = k4)
    (h5 : s4 + f = s5) (hd5 : (if s5.ult f then 1#32 else 0#32) = d5) (hk5 : k4 + d5 = k5) :
    s5.toNat + 2 ^ 32 * k5.toNat = a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat := by
  have ⟨e1, b1⟩ := addC_eq h1 hk1; have ⟨e2, b2⟩ := accC_eq h2 hd2 hk2 (by omega)
  have ⟨e3, b3⟩ := accC_eq h3 hd3 hk3 (by omega); have ⟨e4, b4⟩ := accC_eq h4 hd4 hk4 (by omega)
  have ⟨e5, _⟩ := accC_eq h5 hd5 hk5 (by omega); omega

private theorem p256_add_224_1_c2 : p256 + 2 ^ 224 + 1 = 2 ^ 256 + 2 ^ 192 + 2 ^ 96 := by
  decide

private theorem montRed8_sum_lt_c2 {t m : Nat} (hm : m < 2 ^ 256)
    (ht : t ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1)) :
    t + m * p256 < 2 * 2 ^ 512 := by
  have h1 : m * p256 ≤ (2 ^ 256 - 1) * p256 := Nat.mul_le_mul_right p256 (by omega)
  have h2 : (2 ^ 256 - 1) * (2 ^ 256 - 1) + (2 ^ 256 - 1) * p256 < 2 * 2 ^ 512 := by decide
  omega

/-- Exact 512-bit Montgomery reduction arithmetic for Core 2 `fe_sqr` Stage 2. -/
private theorem c2MontRed8_arith {T : Fe16}
    {m3 m4 m5 m6 m7 c4 c5 c6 c7 c8in n1 n2 n3 n4 n5 n6 n7 : BitVec 32}
    {u0 u1 u2 u3 u4 u5 u6 u7p u7 c9 c10 c11 c12 c13 c14 c15 c16p bor : BitVec 32}
    (hL3 : m3.toNat + 2 ^ 32 * c4.toNat = T.lo.l3.toNat + T.lo.l0.toNat)
    (hL4 : m4.toNat + 2 ^ 32 * c5.toNat = T.lo.l4.toNat + T.lo.l1.toNat + c4.toNat)
    (hL5 : m5.toNat + 2 ^ 32 * c6.toNat = T.lo.l5.toNat + T.lo.l2.toNat + c5.toNat)
    (hL6 : m6.toNat + 2 ^ 32 * c7.toNat = T.lo.l6.toNat + m3.toNat + T.lo.l0.toNat + c6.toNat)
    (hL7 : m7.toNat + T.lo.l0.toNat + 2 ^ 32 * c8in.toNat =
      T.lo.l7.toNat + 2 ^ 32 + m4.toNat + T.lo.l1.toNat + c7.toNat)
    (hn1 : n1.toNat + T.lo.l1.toNat + 1 = 2 ^ 32)
    (hn2 : n2.toNat + T.lo.l2.toNat + 1 = 2 ^ 32)
    (hn3 : n3.toNat + m3.toNat + 1 = 2 ^ 32)
    (hn4 : n4.toNat + m4.toNat + 1 = 2 ^ 32)
    (hn5 : n5.toNat + m5.toNat + 1 = 2 ^ 32)
    (hn6 : n6.toNat + m6.toNat + 1 = 2 ^ 32)
    (hn7 : n7.toNat + m7.toNat + 1 = 2 ^ 32)
    (hL8 : u0.toNat + 2 ^ 32 * c9.toNat =
      T.hi.l0.toNat + c8in.toNat + n1.toNat + T.lo.l0.toNat + T.lo.l2.toNat + m5.toNat)
    (hL9 : u1.toNat + 2 ^ 32 * c10.toNat =
      T.hi.l1.toNat + c9.toNat + n2.toNat + T.lo.l1.toNat + m3.toNat + m6.toNat)
    (hL10 : u2.toNat + 2 ^ 32 * c11.toNat =
      T.hi.l2.toNat + c10.toNat + n3.toNat + T.lo.l2.toNat + m4.toNat + m7.toNat)
    (hL11 : u3.toNat + 2 ^ 32 * c12.toNat =
      T.hi.l3.toNat + c11.toNat + n4.toNat + m3.toNat + m5.toNat)
    (hL12 : u4.toNat + 2 ^ 32 * c13.toNat =
      T.hi.l4.toNat + c12.toNat + n5.toNat + m4.toNat + m6.toNat)
    (hL13 : u5.toNat + 2 ^ 32 * c14.toNat =
      T.hi.l5.toNat + c13.toNat + n6.toNat + m5.toNat + m7.toNat)
    (hL14 : u6.toNat + 2 ^ 32 * c15.toNat =
      T.hi.l6.toNat + c14.toNat + n7.toNat + m6.toNat)
    (hL15 : u7p.toNat + 2 ^ 32 * c16p.toNat = T.hi.l7.toNat + c15.toNat + m7.toNat)
    (hu7 : u7.toNat + 1 = u7p.toNat + 2 ^ 32 * bor.toNat)
    (hTle : T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1)) :
    let mFe : Fe8 := ⟨T.lo.l0, T.lo.l1, T.lo.l2, m3, m4, m5, m6, m7⟩
    let uFe : Fe8 := ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
    bor.toNat ≤ c16p.toNat ∧ c16p.toNat - bor.toNat ≤ 1 ∧
      T.val + mFe.val * p256 = 2 ^ 256 * (uFe.val + (c16p.toNat - bor.toNat) * 2 ^ 256) := by
  dsimp only
  let mFe : Fe8 := ⟨T.lo.l0, T.lo.l1, T.lo.l2, m3, m4, m5, m6, m7⟩
  let uFe : Fe8 := ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  have hraw : T.val + mFe.val * p256 + 2 ^ 512 * bor.toNat =
      2 ^ 256 * uFe.val + 2 ^ 512 * c16p.toNat := by
    have hlo : T.lo.val + (T.lo.l0.toNat + 2 ^ 32 * T.lo.l1.toNat + 2 ^ 64 * T.lo.l2.toNat +
        2 ^ 96 * m3.toNat + 2 ^ 128 * m4.toNat) * 2 ^ 96 +
        (T.lo.l0.toNat + 2 ^ 32 * T.lo.l1.toNat) * 2 ^ 192 + 2 ^ 256 =
        mFe.val + 2 ^ 224 * T.lo.l0.toNat + 2 ^ 256 * c8in.toNat := by
      clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15 hu7 hTle
      dsimp only [Fe8.val, mFe]
      omega
    have hhiA : (u0.toNat + 2 ^ 32 * u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 96 * u3.toNat) +
        (T.lo.l1.toNat + 2 ^ 32 * T.lo.l2.toNat + 2 ^ 64 * m3.toNat + 2 ^ 96 * m4.toNat) +
        1 + 2 ^ 128 * c12.toNat =
        (T.hi.l0.toNat + 2 ^ 32 * T.hi.l1.toNat + 2 ^ 64 * T.hi.l2.toNat + 2 ^ 96 * T.hi.l3.toNat) +
        c8in.toNat + (m5.toNat + 2 ^ 32 * m6.toNat + 2 ^ 64 * m7.toNat) +
        (T.lo.l2.toNat + 2 ^ 32 * m3.toNat + 2 ^ 64 * m4.toNat + 2 ^ 96 * m5.toNat) +
        (T.lo.l0.toNat + 2 ^ 32 * T.lo.l1.toNat + 2 ^ 64 * T.lo.l2.toNat + 2 ^ 96 * m3.toNat) +
        2 ^ 128 := by
      clear hL3 hL4 hL5 hL6 hL7 hL12 hL13 hL14 hL15 hu7 hn5 hn6 hn7 hTle hlo
      omega
    have hhiB : (u4.toNat + 2 ^ 32 * u5.toNat + 2 ^ 64 * u6.toNat + 2 ^ 96 * u7.toNat) +
        (m5.toNat + 2 ^ 32 * m6.toNat + 2 ^ 64 * m7.toNat) +
        1 + 2 ^ 128 * c16p.toNat =
        (T.hi.l4.toNat + 2 ^ 32 * T.hi.l5.toNat + 2 ^ 64 * T.hi.l6.toNat + 2 ^ 96 * T.hi.l7.toNat) +
        c12.toNat + (m6.toNat + 2 ^ 32 * m7.toNat) +
        (m4.toNat + 2 ^ 32 * m5.toNat + 2 ^ 64 * m6.toNat + 2 ^ 96 * m7.toNat) +
        2 ^ 128 * bor.toNat := by
      clear hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hn1 hn2 hn3 hn4 hTle hlo hhiA
      omega
    have hhi : uFe.val + (T.lo.l1.toNat + 2 ^ 32 * T.lo.l2.toNat + 2 ^ 64 * m3.toNat +
        2 ^ 96 * m4.toNat + 2 ^ 128 * m5.toNat + 2 ^ 160 * m6.toNat + 2 ^ 192 * m7.toNat) +
        1 + 2 ^ 256 * c16p.toNat =
        T.hi.val + c8in.toNat + (m5.toNat + 2 ^ 32 * m6.toNat + 2 ^ 64 * m7.toNat) +
        (T.lo.l2.toNat + 2 ^ 32 * m3.toNat + 2 ^ 64 * m4.toNat + 2 ^ 96 * m5.toNat +
         2 ^ 128 * m6.toNat + 2 ^ 160 * m7.toNat) + mFe.val + 2 ^ 256 * bor.toNat := by
      clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15
        hu7 hTle hlo
      dsimp only [Fe8.val, uFe, mFe]
      omega
    have hmp : mFe.val * p256 + mFe.val * 2 ^ 224 + mFe.val =
        mFe.val * 2 ^ 256 + mFe.val * 2 ^ 192 + mFe.val * 2 ^ 96 := by
      simpa only [Nat.mul_add, Nat.mul_one] using congrArg (mFe.val * ·) p256_add_224_1_c2
    have hme : mFe.val = T.lo.l0.toNat + 2 ^ 32 * T.lo.l1.toNat + 2 ^ 64 * T.lo.l2.toNat +
        2 ^ 96 * m3.toNat + 2 ^ 128 * m4.toNat + 2 ^ 160 * m5.toNat +
        2 ^ 192 * m6.toNat + 2 ^ 224 * m7.toNat := rfl
    have hTe : T.val = T.lo.val + 2 ^ 256 * T.hi.val := rfl
    clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15
      hu7 hTle hhiA hhiB
    omega
  have hsumLt : T.val + mFe.val * p256 < 2 * 2 ^ 512 := montRed8_sum_lt_c2 mFe.val_lt hTle
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15
    hu7 hTle
  have hUlt := uFe.val_lt
  have hpos : bor.toNat ≤ c16p.toNat := by
    by_cases hlt : c16p.toNat < bor.toNat
    · have : 2 ^ 512 * (c16p.toNat + 1) ≤ 2 ^ 512 * bor.toNat := Nat.mul_le_mul_left _ hlt
      omega
    · omega
  exact ⟨hpos, by omega, by
    change T.val + mFe.val * p256 = 2 ^ 256 * (uFe.val + (c16p.toNat - bor.toNat) * 2 ^ 256)
    omega⟩

/-- Exact inline lazy-fold arithmetic (`out = (u + k * p256Delta) mod 2^256`) for `k ≤ 1`. -/
private theorem c2LazyFold_arith {u : Fe8} {k : BitVec 32} (hk : k.toNat ≤ 1)
    {o0 c0 o1 c1 o2 c2 d3 b3 o3 o4 b4 o5 b5 d6 o6 b6 d7 o7 : BitVec 32}
    (ho0 : u.l0 + k = o0) (hc0e : (if o0.ult k then 1#32 else 0#32) = c0)
    (ho1 : u.l1 + c0 = o1) (hc1e : (if o1.ult c0 then 1#32 else 0#32) = c1)
    (ho2 : u.l2 + c1 = o2) (hc2e : (if o2.ult c1 then 1#32 else 0#32) = c2)
    (hd3e : k - c2 = d3) (hb3e : (if u.l3.ult d3 then 1#32 else 0#32) = b3) (ho3 : u.l3 - d3 = o3)
    (ho4 : u.l4 - b3 = o4) (hb4e : (if u.l4.ult b3 then 1#32 else 0#32) = b4)
    (ho5 : u.l5 - b4 = o5) (hb5e : (if u.l5.ult b4 then 1#32 else 0#32) = b5)
    (hd6e : b5 + k = d6) (ho6 : u.l6 - d6 = o6) (hb6e : (if u.l6.ult d6 then 1#32 else 0#32) = b6)
    (hd7e : k - b6 = d7) (ho7 : u.l7 + d7 = o7) :
    ({ l0 := o0, l1 := o1, l2 := o2, l3 := o3, l4 := o4, l5 := o5, l6 := o6, l7 := o7 } : Fe8).val =
      (u.val + k.toNat * p256Delta) % 2 ^ 256 := by
  have ⟨e0, hc0⟩ := addC_eq ho0 hc0e
  have ⟨e1, hc1⟩ := addC_eq ho1 hc1e
  have ⟨e2, hc2⟩ := addC_eq ho2 hc2e
  have ⟨e3, hb3⟩ := subB_eq ho3 hb3e
  have ⟨e4, hb4⟩ := subB_eq ho4 hb4e
  have ⟨e5, hb5⟩ := subB_eq ho5 hb5e
  have ⟨e6, hb6⟩ := subB_eq ho6 hb6e
  have hd6 : d6.toNat = b5.toNat + k.toNat := hd6e ▸ bv32_add_noov (by omega)
  have hc2le : c2.toNat ≤ k.toNat := by
    have := u.l0.isLt; have := u.l1.isLt; have := u.l2.isLt; omega
  have hd3 : d3.toNat = k.toNat - c2.toNat := hd3e ▸ bv32_sub_toNat_le hc2le
  have hb6le : b6.toNat ≤ k.toNat := by
    have := u.l3.isLt; have := u.l4.isLt; have := u.l5.isLt; have := u.l6.isLt; omega
  have hd7 : d7.toNat = k.toNat - b6.toNat := hd7e ▸ bv32_sub_toNat_le hb6le
  have hkp : k.toNat * p256Delta + k.toNat * (2 ^ 192 + 2 ^ 96) = k.toNat * (2 ^ 224 + 1) := by
    rw [← Nat.mul_add, p256Delta_formula]
  have ho7q : o7.toNat + 2 ^ 32 * ((u.l7.toNat + d7.toNat) / 2 ^ 32) = u.l7.toNat + d7.toNat := by
    rw [← ho7, BitVec.toNat_add]; exact Nat.mod_add_div _ _
  have hval : ({ l0 := o0, l1 := o1, l2 := o2, l3 := o3, l4 := o4, l5 := o5, l6 := o6,
                 l7 := o7 } : Fe8).val +
      2 ^ 256 * ((u.l7.toNat + d7.toNat) / 2 ^ 32) = u.val + k.toNat * p256Delta := by
    dsimp only [Fe8.val]
    have hmul : k.toNat * (2 ^ 192 + 2 ^ 96) = 2 ^ 192 * k.toNat + 2 ^ 96 * k.toNat := by
      rw [Nat.mul_add, Nat.mul_comm k.toNat, Nat.mul_comm k.toNat]
    have hmul2 : k.toNat * (2 ^ 224 + 1) = 2 ^ 224 * k.toNat + k.toNat := by
      rw [Nat.mul_add, Nat.mul_comm k.toNat, Nat.mul_one]
    omega
  rw [← hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fe8.val_lt _)]

/-- Montgomery cancellation: `T = x^2`, `T + M*p256 = 2^256*(u + c8*2^256)`,
`out = (u + c8*Δ) mod 2^256` implies `out % p256 = montMul x x`. -/
private theorem c2MontRed8_mod_eq {x : Fe8} {T : Fe16} {u out : Fe8} {M c8 : Nat}
    (hTval : T.val = x.val * x.val) (hTle : T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1))
    (hMlt : M < 2 ^ 256) (hc8 : c8 ≤ 1)
    (hid : T.val + M * p256 = 2 ^ 256 * (u.val + c8 * 2 ^ 256))
    (hout : out.val = (u.val + c8 * p256Delta) % 2 ^ 256) :
    out.val % p256 = montMul x.val x.val := by
  have hdel : p256 + p256Delta = 2 ^ 256 := p256_add_delta
  have hnoWrap : u.val + c8 * p256Delta < 2 ^ 256 := by
    rcases (show c8 = 0 ∨ c8 = 1 by omega) with rfl | rfl
    · simpa using u.val_lt
    · have hMle : M * p256 ≤ (2 ^ 256 - 1) * p256 := Nat.mul_le_mul_right p256 (by omega)
      have h1 : (2 ^ 256 - 1) * (2 ^ 256 - 1) + (2 ^ 256 - 1) * p256 < 2 ^ 256 *
        (p256 + 2 ^ 256) := by
        decide
      have huLt : u.val < p256 := by omega
      omega
  have houtEq : out.val = u.val + c8 * p256Delta := by
    rw [hout, Nat.mod_eq_of_lt hnoWrap]
  have hcong : (2 ^ 256 * out.val) % p256 = (x.val * x.val) % p256 := by
    have hmul : c8 * p256 + c8 * p256Delta = c8 * 2 ^ 256 := by
      rw [← Nat.mul_add, hdel]
    have h1 : out.val + c8 * p256 = u.val + c8 * 2 ^ 256 := by omega
    have h2 : 2 ^ 256 * out.val + (2 ^ 256 * c8) * p256 = x.val * x.val + M * p256 := by
      calc 2 ^ 256 * out.val + (2 ^ 256 * c8) * p256
          = 2 ^ 256 * out.val + 2 ^ 256 * (c8 * p256) := by rw [Nat.mul_assoc]
        _ = 2 ^ 256 * (out.val + c8 * p256) := (Nat.mul_add ..).symm
        _ = 2 ^ 256 * (u.val + c8 * 2 ^ 256) := by rw [h1]
        _ = T.val + M * p256 := hid.symm
        _ = x.val * x.val + M * p256 := by rw [hTval]
    have h3 := congrArg (· % p256) h2
    simpa only [Nat.add_mul_mod_self_right] using h3
  have hm : (2 ^ 256 * (out.val % p256)) % p256 = (x.val * x.val) % p256 := by
    rw [Nat.mul_mod_mod, hcong]
  exact mont_cancel_mod hm (show (2 ^ 256 * p256RInv) % p256 = 1 by decide) (Nat.mod_lt _ p256_pos)

/-! ## 2. Straight-Line Instruction Blocks (`0x07ac .. 0x09bc`) & Kernel Certificate -/

def c2RedM345Block : List (Nat × MiniOp4 × Nat) :=
  [(0x07ac, .lw .t1 .sp 0, 2), (0x07ae, .lw .a0 .sp 4, 2),
   (0x07b0, .lw .a5 .sp 8, 2), (0x07b2, .lw .a3 .sp 12, 2),
   (0x07b4, .bin .add .t2 .a3 .t1, 4), (0x07b8, .bin .sltu .t0 .t2 .t1, 4),
   (0x07bc, .sw .t2 .sp 12, 2), (0x07be, .lw .a3 .sp 16, 2),
   (0x07c0, .bin .add .ra .a3 .a0, 4), (0x07c4, .bin .sltu .a4 .ra .a0, 4),
   (0x07c8, .bin .add .ra .ra .t0, 2), (0x07ca, .sw .ra .sp 16, 2),
   (0x07cc, .bin .sltu .t0 .ra .t0, 4), (0x07d0, .bin .add .t0 .t0 .a4, 2),
   (0x07d2, .lw .a3 .sp 20, 2), (0x07d4, .bin .add .a3 .a3 .a5, 4),
   (0x07d8, .bin .sltu .a4 .a3 .a5, 4), (0x07dc, .bin .add .a3 .a3 .t0, 2),
   (0x07de, .sw .a3 .sp 20, 2), (0x07e0, .bin .sltu .t0 .a3 .t0, 4),
   (0x07e4, .bin .add .t0 .t0 .a4, 2)]

noncomputable def c2RedM67Block : List (Nat × MiniOp4 × Nat) :=
  [(0x07e6, .lw .a3 .sp 24, 2), (0x07e8, .bin .add .a3 .a3 .t2, 4),
   (0x07ec, .bin .sltu .a4 .a3 .t2, 4), (0x07f0, .bin .add .a3 .a3 .t1, 4),
   (0x07f4, .bin .sltu .t2 .a3 .t1, 4), (0x07f8, .bin .add .a4 .a4 .t2, 2),
   (0x07fa, .bin .add .a3 .a3 .t0, 2), (0x07fc, .bin .sltu .t0 .a3 .t0, 4),
   (0x0800, .bin .add .t2 .x0 .a3, 2), (0x0802, .bin .add .t0 .t0 .a4, 2),
   (0x0804, .lw .a3 .sp 28, 4), (0x0808, .bin .sub .a4 .a3 .t1, 4),
   (0x080c, .bin .sltu .a3 .a3 .t1, 4), (0x0810, .imm .xori .a3 .a3 1, 4),
   (0x0814, .bin .add .ra .a4 .ra, 4), (0x0818, .bin .sltu .a4 .ra .a4, 4),
   (0x081c, .bin .add .a3 .a3 .a4, 2), (0x081e, .bin .add .ra .ra .a0, 2),
   (0x0820, .bin .sltu .a4 .ra .a0, 4), (0x0824, .bin .add .a3 .a3 .a4, 2),
   (0x0826, .bin .add .ra .ra .t0, 2), (0x0828, .bin .sltu .t0 .ra .t0, 4),
   (0x082c, .imm .xori .a4 .a0 (-1), 4), (0x0830, .bin .add .t0 .t0 .a3, 2)]

noncomputable def c2RedU0Block : List (Nat × MiniOp4 × Nat) :=
  [(0x0832, .bin .add .a1 .a1 .t0, 2), (0x0834, .bin .sltu .t0 .a1 .t0, 4),
   (0x0838, .bin .add .a1 .a1 .a4, 4), (0x083c, .bin .sltu .a4 .a1 .a4, 4),
   (0x0840, .bin .add .t0 .t0 .a4, 2), (0x0842, .bin .add .a1 .a1 .t1, 2),
   (0x0844, .bin .sltu .a4 .a1 .t1, 4), (0x0848, .lw .t1 .sp 20, 2),
   (0x084a, .bin .add .t0 .t0 .a4, 2), (0x084c, .bin .add .a1 .a1 .a5, 4),
   (0x0850, .bin .sltu .a4 .a1 .a5, 4), (0x0854, .bin .add .t0 .t0 .a4, 2),
   (0x0856, .bin .add .a1 .a1 .t1, 2), (0x0858, .bin .sltu .a4 .a1 .t1, 4),
   (0x085c, .imm .xori .a3 .a5 (-1), 4), (0x0860, .bin .add .t0 .t0 .a4, 2)]

noncomputable def c2RedU1Block : List (Nat × MiniOp4 × Nat) :=
  [(0x0862, .bin .add .a2 .a2 .t0, 2), (0x0864, .bin .sltu .t0 .a2 .t0, 4),
   (0x0868, .bin .add .a2 .a2 .a3, 4), (0x086c, .bin .sltu .a4 .a2 .a3, 4),
   (0x0870, .bin .add .t0 .t0 .a4, 2), (0x0872, .bin .add .a2 .a2 .a0, 2),
   (0x0874, .bin .sltu .a4 .a2 .a0, 4), (0x0878, .lw .a0 .sp 12, 2),
   (0x087a, .bin .add .t0 .t0 .a4, 2), (0x087c, .bin .add .a2 .a2 .a0, 4),
   (0x0880, .bin .sltu .a4 .a2 .a0, 4), (0x0884, .bin .add .t0 .t0 .a4, 2),
   (0x0886, .bin .add .a2 .a2 .t2, 2), (0x0888, .bin .sltu .a4 .a2 .t2, 4),
   (0x088c, .imm .xori .a3 .a0 (-1), 4), (0x0890, .bin .add .t0 .t0 .a4, 2)]

noncomputable def c2RedU2Block : List (Nat × MiniOp4 × Nat) :=
  [(0x0892, .bin .add .s0 .s0 .t0, 2), (0x0894, .bin .sltu .t0 .s0 .t0, 4),
   (0x0898, .bin .add .s0 .s0 .a3, 4), (0x089c, .bin .sltu .a4 .s0 .a3, 4),
   (0x08a0, .bin .add .t0 .t0 .a4, 2), (0x08a2, .bin .add .s0 .s0 .a5, 2),
   (0x08a4, .bin .sltu .a4 .s0 .a5, 4), (0x08a8, .lw .a5 .sp 16, 2),
   (0x08aa, .bin .add .t0 .t0 .a4, 2), (0x08ac, .bin .add .s0 .s0 .a5, 4),
   (0x08b0, .bin .sltu .a4 .s0 .a5, 4), (0x08b4, .bin .add .t0 .t0 .a4, 2),
   (0x08b6, .bin .add .s0 .s0 .ra, 2), (0x08b8, .bin .sltu .a4 .s0 .ra, 4),
   (0x08bc, .imm .xori .a3 .a5 (-1), 4), (0x08c0, .bin .add .t0 .t0 .a4, 2)]

noncomputable def c2RedU3Block : List (Nat × MiniOp4 × Nat) :=
  [(0x08c2, .bin .add .s1 .s1 .t0, 2), (0x08c4, .bin .sltu .t0 .s1 .t0, 4),
   (0x08c8, .bin .add .s1 .s1 .a3, 4), (0x08cc, .bin .sltu .a4 .s1 .a3, 4),
   (0x08d0, .bin .add .t0 .t0 .a4, 2), (0x08d2, .bin .add .s1 .s1 .a0, 2),
   (0x08d4, .bin .sltu .a4 .s1 .a0, 4), (0x08d8, .bin .add .t0 .t0 .a4, 2),
   (0x08da, .bin .add .s1 .s1 .t1, 2), (0x08dc, .bin .sltu .a4 .s1 .t1, 4),
   (0x08e0, .imm .xori .a3 .t1 (-1), 4), (0x08e4, .bin .add .t0 .t0 .a4, 2)]

noncomputable def c2RedU4Block : List (Nat × MiniOp4 × Nat) :=
  [(0x08e6, .bin .add .gp .gp .t0, 2), (0x08e8, .bin .sltu .t0 .gp .t0, 4),
   (0x08ec, .bin .add .gp .gp .a3, 4), (0x08f0, .bin .sltu .a4 .gp .a3, 4),
   (0x08f4, .bin .add .t0 .t0 .a4, 2), (0x08f6, .bin .add .gp .gp .a5, 2),
   (0x08f8, .bin .sltu .a4 .gp .a5, 4), (0x08fc, .bin .add .t0 .t0 .a4, 2),
   (0x08fe, .bin .add .gp .gp .t2, 2), (0x0900, .bin .sltu .a4 .gp .t2, 4),
   (0x0904, .imm .xori .a3 .t2 (-1), 4), (0x0908, .bin .add .t0 .t0 .a4, 2)]

noncomputable def c2RedU5Block : List (Nat × MiniOp4 × Nat) :=
  [(0x090a, .bin .add .tp .tp .t0, 2), (0x090c, .bin .sltu .t0 .tp .t0, 4),
   (0x0910, .bin .add .tp .tp .a3, 4), (0x0914, .bin .sltu .a4 .tp .a3, 4),
   (0x0918, .bin .add .t0 .t0 .a4, 2), (0x091a, .bin .add .tp .tp .t1, 2),
   (0x091c, .bin .sltu .a4 .tp .t1, 4), (0x0920, .bin .add .t0 .t0 .a4, 2),
   (0x0922, .bin .add .tp .tp .ra, 2), (0x0924, .bin .sltu .a4 .tp .ra, 4),
   (0x0928, .imm .xori .a3 .ra (-1), 4), (0x092c, .bin .add .t0 .t0 .a4, 2)]

noncomputable def c2RedU67Block : List (Nat × MiniOp4 × Nat) :=
  [(0x092e, .bin .add .x26 .x26 .t0, 2), (0x0930, .bin .sltu .t0 .x26 .t0, 4),
   (0x0934, .bin .add .x26 .x26 .a3, 4), (0x0938, .bin .sltu .a4 .x26 .a3, 4),
   (0x093c, .bin .add .t0 .t0 .a4, 2), (0x093e, .bin .add .x26 .x26 .t2, 2),
   (0x0940, .bin .sltu .a4 .x26 .t2, 4), (0x0944, .bin .add .t0 .t0 .a4, 2),
   (0x0946, .bin .add .x27 .x27 .t0, 2), (0x0948, .bin .sltu .t0 .x27 .t0, 4),
   (0x094c, .bin .add .x27 .x27 .ra, 4), (0x0950, .bin .sltu .a4 .x27 .ra, 4),
   (0x0954, .imm .sltiu .a5 .x27 1, 4), (0x0958, .bin .add .t0 .t0 .a4, 2),
   (0x095a, .imm .addi .x27 .x27 (-1), 2), (0x095c, .bin .sub .a5 .t0 .a5, 4)]

noncomputable def c2RedFold1Block : List (Nat × MiniOp4 × Nat) :=
  [(0x0960, .lw .ra .sp 32, 2), (0x0962, .lw .a0 .sp 36, 2),
   (0x0964, .imm .addi .sp .sp 48, 2), (0x0966, .bin .add .a1 .a1 .a5, 2),
   (0x0968, .bin .sltu .a4 .a1 .a5, 4), (0x096c, .sw .a1 .a0 0, 2),
   (0x096e, .bin .add .a2 .a2 .a4, 2), (0x0970, .bin .sltu .a4 .a2 .a4, 4),
   (0x0974, .sw .a2 .a0 4, 2), (0x0976, .bin .add .s0 .s0 .a4, 2),
   (0x0978, .bin .sltu .a4 .s0 .a4, 4), (0x097c, .sw .s0 .a0 8, 4),
   (0x0980, .bin .sub .a4 .a5 .a4, 4), (0x0984, .bin .sltu .a3 .s1 .a4, 4),
   (0x0988, .bin .sub .s1 .s1 .a4, 2), (0x098a, .sw .s1 .a0 12, 2)]

noncomputable def c2RedFold2Block : List (Nat × MiniOp4 × Nat) :=
  [(0x098c, .bin .sub .a4 .gp .a3, 4), (0x0990, .bin .sltu .a3 .gp .a3, 4),
   (0x0994, .sw .a4 .a0 16, 4), (0x0998, .bin .sub .a4 .tp .a3, 4),
   (0x099c, .bin .sltu .a3 .tp .a3, 4), (0x09a0, .sw .a4 .a0 20, 2),
   (0x09a2, .bin .add .a3 .a3 .a5, 2), (0x09a4, .bin .sub .a4 .x26 .a3, 4),
   (0x09a8, .bin .sltu .a3 .x26 .a3, 4), (0x09ac, .sw .a4 .a0 24, 4),
   (0x09b0, .bin .sub .a5 .a5 .a3, 4), (0x09b4, .bin .add .x27 .x27 .a5, 4),
   (0x09b8, .sw .x27 .a0 28, 4)]

noncomputable def checkC2SqrRed : Bool :=
  (decodeSLBlock4 2 0x07ac c2RedM345Block.length == some c2RedM345Block) &&
  (decodeSLBlock4 2 0x07e6 c2RedM67Block.length == some c2RedM67Block) &&
  (decodeSLBlock4 2 0x0832 c2RedU0Block.length == some c2RedU0Block) &&
  (decodeSLBlock4 2 0x0862 c2RedU1Block.length == some c2RedU1Block) &&
  (decodeSLBlock4 2 0x0892 c2RedU2Block.length == some c2RedU2Block) &&
  (decodeSLBlock4 2 0x08c2 c2RedU3Block.length == some c2RedU3Block) &&
  (decodeSLBlock4 2 0x08e6 c2RedU4Block.length == some c2RedU4Block) &&
  (decodeSLBlock4 2 0x090a c2RedU5Block.length == some c2RedU5Block) &&
  (decodeSLBlock4 2 0x092e c2RedU67Block.length == some c2RedU67Block) &&
  (decodeSLBlock4 2 0x0960 c2RedFold1Block.length == some c2RedFold1Block) &&
  (decodeSLBlock4 2 0x098c c2RedFold2Block.length == some c2RedFold2Block) &&
  checkRetAt 2 0x09bc 4

theorem c2_sqrRed_cert : checkC2SqrRed = true := by decide +kernel

/-! ## 3. Exact Secret-Independent Traces -/

def c2RedM345Trace (sp1 : BitVec 32) : List CoreStepSpec :=
  [(0x07ac#32, some (false, sp1, 4), .pure),
   (0x07ae#32, some (false, sp1 + 4#32, 4), .pure),
   (0x07b0#32, some (false, sp1 + 8#32, 4), .pure),
   (0x07b2#32, some (false, sp1 + 12#32, 4), .pure),
   (0x07b4#32, none, .pure), (0x07b8#32, none, .pure),
   (0x07bc#32, some (true, sp1 + 12#32, 4), .pure),
   (0x07be#32, some (false, sp1 + 16#32, 4), .pure),
   (0x07c0#32, none, .pure), (0x07c4#32, none, .pure), (0x07c8#32, none, .pure),
   (0x07ca#32, some (true, sp1 + 16#32, 4), .pure),
   (0x07cc#32, none, .pure), (0x07d0#32, none, .pure),
   (0x07d2#32, some (false, sp1 + 20#32, 4), .pure),
   (0x07d4#32, none, .pure), (0x07d8#32, none, .pure), (0x07dc#32, none, .pure),
   (0x07de#32, some (true, sp1 + 20#32, 4), .pure),
   (0x07e0#32, none, .pure), (0x07e4#32, none, .pure)]

def c2RedM67Trace (sp1 : BitVec 32) : List CoreStepSpec :=
  [(0x07e6#32, some (false, sp1 + 24#32, 4), .pure),
   (0x07e8#32, none, .pure), (0x07ec#32, none, .pure), (0x07f0#32, none, .pure),
   (0x07f4#32, none, .pure), (0x07f8#32, none, .pure), (0x07fa#32, none, .pure),
   (0x07fc#32, none, .pure), (0x0800#32, none, .pure), (0x0802#32, none, .pure),
   (0x0804#32, some (false, sp1 + 28#32, 4), .pure),
   (0x0808#32, none, .pure), (0x080c#32, none, .pure), (0x0810#32, none, .pure),
   (0x0814#32, none, .pure), (0x0818#32, none, .pure), (0x081c#32, none, .pure),
   (0x081e#32, none, .pure), (0x0820#32, none, .pure), (0x0824#32, none, .pure),
   (0x0826#32, none, .pure), (0x0828#32, none, .pure), (0x082c#32, none, .pure),
   (0x0830#32, none, .pure)]

def c2RedU0Trace (sp1 : BitVec 32) : List CoreStepSpec :=
  [(0x0832#32, none, .pure), (0x0834#32, none, .pure), (0x0838#32, none, .pure),
   (0x083c#32, none, .pure), (0x0840#32, none, .pure), (0x0842#32, none, .pure),
   (0x0844#32, none, .pure), (0x0848#32, some (false, sp1 + 20#32, 4), .pure),
   (0x084a#32, none, .pure), (0x084c#32, none, .pure), (0x0850#32, none, .pure),
   (0x0854#32, none, .pure), (0x0856#32, none, .pure), (0x0858#32, none, .pure),
   (0x085c#32, none, .pure), (0x0860#32, none, .pure)]

def c2RedU1Trace (sp1 : BitVec 32) : List CoreStepSpec :=
  [(0x0862#32, none, .pure), (0x0864#32, none, .pure), (0x0868#32, none, .pure),
   (0x086c#32, none, .pure), (0x0870#32, none, .pure), (0x0872#32, none, .pure),
   (0x0874#32, none, .pure), (0x0878#32, some (false, sp1 + 12#32, 4), .pure),
   (0x087a#32, none, .pure), (0x087c#32, none, .pure), (0x0880#32, none, .pure),
   (0x0884#32, none, .pure), (0x0886#32, none, .pure), (0x0888#32, none, .pure),
   (0x088c#32, none, .pure), (0x0890#32, none, .pure)]

def c2RedU2Trace (sp1 : BitVec 32) : List CoreStepSpec :=
  [(0x0892#32, none, .pure), (0x0894#32, none, .pure), (0x0898#32, none, .pure),
   (0x089c#32, none, .pure), (0x08a0#32, none, .pure), (0x08a2#32, none, .pure),
   (0x08a4#32, none, .pure), (0x08a8#32, some (false, sp1 + 16#32, 4), .pure),
   (0x08aa#32, none, .pure), (0x08ac#32, none, .pure), (0x08b0#32, none, .pure),
   (0x08b4#32, none, .pure), (0x08b6#32, none, .pure), (0x08b8#32, none, .pure),
   (0x08bc#32, none, .pure), (0x08c0#32, none, .pure)]

def c2RedU3Trace : List CoreStepSpec :=
  [(0x08c2#32, none, .pure), (0x08c4#32, none, .pure), (0x08c8#32, none, .pure),
   (0x08cc#32, none, .pure), (0x08d0#32, none, .pure), (0x08d2#32, none, .pure),
   (0x08d4#32, none, .pure), (0x08d8#32, none, .pure), (0x08da#32, none, .pure),
   (0x08dc#32, none, .pure), (0x08e0#32, none, .pure), (0x08e4#32, none, .pure)]

def c2RedU4Trace : List CoreStepSpec :=
  [(0x08e6#32, none, .pure), (0x08e8#32, none, .pure), (0x08ec#32, none, .pure),
   (0x08f0#32, none, .pure), (0x08f4#32, none, .pure), (0x08f6#32, none, .pure),
   (0x08f8#32, none, .pure), (0x08fc#32, none, .pure), (0x08fe#32, none, .pure),
   (0x0900#32, none, .pure), (0x0904#32, none, .pure), (0x0908#32, none, .pure)]

def c2RedU5Trace : List CoreStepSpec :=
  [(0x090a#32, none, .pure), (0x090c#32, none, .pure), (0x0910#32, none, .pure),
   (0x0914#32, none, .pure), (0x0918#32, none, .pure), (0x091a#32, none, .pure),
   (0x091c#32, none, .pure), (0x0920#32, none, .pure), (0x0922#32, none, .pure),
   (0x0924#32, none, .pure), (0x0928#32, none, .pure), (0x092c#32, none, .pure)]

def c2RedU67Trace : List CoreStepSpec :=
  [(0x092e#32, none, .pure), (0x0930#32, none, .pure), (0x0934#32, none, .pure),
   (0x0938#32, none, .pure), (0x093c#32, none, .pure), (0x093e#32, none, .pure),
   (0x0940#32, none, .pure), (0x0944#32, none, .pure), (0x0946#32, none, .pure),
   (0x0948#32, none, .pure), (0x094c#32, none, .pure), (0x0950#32, none, .pure),
   (0x0954#32, none, .pure), (0x0958#32, none, .pure), (0x095a#32, none, .pure),
   (0x095c#32, none, .pure)]

def c2RedFold1Trace (sp1 outPtr : BitVec 32) : List CoreStepSpec :=
  [(0x0960#32, some (false, sp1 + 32#32, 4), .pure),
   (0x0962#32, some (false, sp1 + 36#32, 4), .pure),
   (0x0964#32, none, .pure), (0x0966#32, none, .pure), (0x0968#32, none, .pure),
   (0x096c#32, some (true, outPtr, 4), .pure),
   (0x096e#32, none, .pure), (0x0970#32, none, .pure),
   (0x0974#32, some (true, outPtr + 4#32, 4), .pure),
   (0x0976#32, none, .pure), (0x0978#32, none, .pure),
   (0x097c#32, some (true, outPtr + 8#32, 4), .pure),
   (0x0980#32, none, .pure), (0x0984#32, none, .pure), (0x0988#32, none, .pure),
   (0x098a#32, some (true, outPtr + 12#32, 4), .pure)]

def c2RedFold2Trace (outPtr : BitVec 32) : List CoreStepSpec :=
  [(0x098c#32, none, .pure), (0x0990#32, none, .pure),
   (0x0994#32, some (true, outPtr + 16#32, 4), .pure),
   (0x0998#32, none, .pure), (0x099c#32, none, .pure),
   (0x09a0#32, some (true, outPtr + 20#32, 4), .pure),
   (0x09a2#32, none, .pure), (0x09a4#32, none, .pure), (0x09a8#32, none, .pure),
   (0x09ac#32, some (true, outPtr + 24#32, 4), .pure),
   (0x09b0#32, none, .pure), (0x09b4#32, none, .pure),
   (0x09b8#32, some (true, outPtr + 28#32, 4), .pure)]

def c2SqrRedTrace (sp1 outPtr : BitVec 32) : List CoreStepSpec :=
  (c2RedM345Trace sp1 ++ c2RedM67Trace sp1) ++
  (((c2RedU0Trace sp1 ++ c2RedU1Trace sp1) ++ c2RedU2Trace sp1) ++
   ((((c2RedU3Trace ++ c2RedU4Trace) ++ c2RedU5Trace) ++ c2RedU67Trace) ++
    ((c2RedFold1Trace sp1 outPtr ++ c2RedFold2Trace outPtr) ++
     [(0x09bc#32, none, .pure)])))

/-- Full secret-independent trace of Core 2 `fe_sqr` (`0x038c .. 0x09bc`). -/
def feSqrC2Trace (sp0 outPtr inPtr : BitVec 32) : List CoreStepSpec :=
  c2SqrCombaTrace sp0 inPtr ++ c2SqrRedTrace (sp0 - 48#32) outPtr

/-! ## 4. Fast O(1) Opaque-Bound Straight-Line Evaluation Helpers -/

private theorem c2_red_certs :
    decodeSLBlock4 2 0x07ac c2RedM345Block.length = some c2RedM345Block ∧
    decodeSLBlock4 2 0x07e6 c2RedM67Block.length = some c2RedM67Block ∧
    decodeSLBlock4 2 0x0832 c2RedU0Block.length = some c2RedU0Block ∧
    decodeSLBlock4 2 0x0862 c2RedU1Block.length = some c2RedU1Block ∧
    decodeSLBlock4 2 0x0892 c2RedU2Block.length = some c2RedU2Block ∧
    decodeSLBlock4 2 0x08c2 c2RedU3Block.length = some c2RedU3Block ∧
    decodeSLBlock4 2 0x08e6 c2RedU4Block.length = some c2RedU4Block ∧
    decodeSLBlock4 2 0x090a c2RedU5Block.length = some c2RedU5Block ∧
    decodeSLBlock4 2 0x092e c2RedU67Block.length = some c2RedU67Block ∧
    decodeSLBlock4 2 0x0960 c2RedFold1Block.length = some c2RedFold1Block ∧
    decodeSLBlock4 2 0x098c c2RedFold2Block.length = some c2RedFold2Block ∧
    checkRetAt 2 0x09bc 4 = true := by
  have h := c2_sqrRed_cert
  unfold checkC2SqrRed at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem sp_idx_k {sp1 : BitVec 32} (hspOk : isCoreStackAddr 2 sp1 ∧ sp1.toNat + 48 ≤ 0x1000)
    (k : Nat) (hk : k < 12) :
    (sp1 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 = BitVec.ofNat 10 (sp1.toNat / 4 + k) := by
  have := hspOk.2; have := hspOk.1.2.2
  rw [sgFg_idx_eq this (by omega), bv32_add_const_toNat (by omega)]; congr 1; omega

private theorem sp_div_k {sp1 : BitVec 32} (hspOk : isCoreStackAddr 2 sp1 ∧ sp1.toNat + 48 ≤ 0x1000)
    (k : Nat) (hk : k < 12) :
    (sp1 + BitVec.ofNat 32 (4 * k)).toNat / 4 = sp1.toNat / 4 + k := by
  have := hspOk.2; have := hspOk.1.2.2; rw [bv32_add_const_toNat (by omega)]; omega

private theorem idx_ne_of_lt {base n a b : Nat} (hfit : base + n ≤ 1024)
    (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    BitVec.ofNat 10 (base + a) ≠ BitVec.ofNat 10 (base + b) := by
  intro heq; have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base + a < 2 ^ 10),
    Nat.mod_eq_of_lt (by omega : base + b < 2 ^ 10)] at h1; omega

private theorem c2_readFe8_write8 {im₀ : Imem} {p : BitVec 32} (hp : p.toNat + 32 ≤ 0x1000)
    (hal : p.toNat % 4 = 0) (o0 o1 o2 o3 o4 o5 o6 o7 : BitVec 32) :
    let b := p.toNat / 4
    let im := (((((((im₀.writeWord (BitVec.ofNat 10 b) o0).writeWord
      (BitVec.ofNat 10 (b + 1)) o1).writeWord (BitVec.ofNat 10 (b + 2)) o2).writeWord
      (BitVec.ofNat 10 (b + 3)) o3).writeWord (BitVec.ofNat 10 (b + 4)) o4).writeWord
      (BitVec.ofNat 10 (b + 5)) o5).writeWord (BitVec.ofNat 10 (b + 6)) o6).writeWord
      (BitVec.ofNat 10 (b + 7)) o7
    imemReadFe8 im p = ⟨o0, o1, o2, o3, o4, o5, o6, o7⟩ := by
  intro b im
  have hdiv : ∀ k < 8, (p + BitVec.ofNat 32 (4 * k)).toNat / 4 = b + k := fun k hk => by
    rw [bv32_add_const_toNat (by omega)]; omega
  have hne : ∀ {j k : Nat}, j < 8 → k < 8 → j ≠ k →
      BitVec.ofNat 10 (b + j) ≠ BitVec.ofNat 10 (b + k) := fun hj hk h =>
    idx_ne_of_lt (n := 8) (by omega) hj hk h
  have hne0 : ∀ {j : Nat}, j < 8 → j ≠ 0 → BitVec.ofNat 10 (b + j) ≠ BitVec.ofNat 10 b :=
    fun hj h => by simpa [Nat.add_zero] using hne hj (by decide) h
  unfold imemReadFe8
  rw [hdiv 1 (by decide), hdiv 2 (by decide), hdiv 3 (by decide), hdiv 4 (by decide),
    hdiv 5 (by decide), hdiv 6 (by decide), hdiv 7 (by decide)]
  have h7 : im.readWord (BitVec.ofNat 10 (b + 7)) = o7 := WordMem.readWord_writeWord_same _ _ _
  have h6 : im.readWord (BitVec.ofNat 10 (b + 6)) = o6 := by
    rw [imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  have h5 : im.readWord (BitVec.ofNat 10 (b + 5)) = o5 := by
    rw [imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  have h4 : im.readWord (BitVec.ofNat 10 (b + 4)) = o4 := by
    rw [imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  have h3 : im.readWord (BitVec.ofNat 10 (b + 3)) = o3 := by
    rw [imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  have h2 : im.readWord (BitVec.ofNat 10 (b + 2)) = o2 := by
    rw [imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  have h1 : im.readWord (BitVec.ofNat 10 (b + 1)) = o1 := by
    rw [imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne (by decide) (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  have h0 : im.readWord (BitVec.ofNat 10 b) = o0 := by
    rw [imemReadWord_writeWord_ne _ (hne0 (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne0 (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne0 (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne0 (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne0 (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne0 (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hne0 (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem c2_agreeOutside_write8 {im₀ : Imem} {b : Nat} (hb : b + 8 ≤ 1024)
    (o0 o1 o2 o3 o4 o5 o6 o7 : BitVec 32) :
    imemAgreeOutside im₀
      ((((((((im₀.writeWord (BitVec.ofNat 10 b) o0).writeWord
        (BitVec.ofNat 10 (b + 1)) o1).writeWord (BitVec.ofNat 10 (b + 2)) o2).writeWord
        (BitVec.ofNat 10 (b + 3)) o3).writeWord (BitVec.ofNat 10 (b + 4)) o4).writeWord
        (BitVec.ofNat 10 (b + 5)) o5).writeWord (BitVec.ofNat 10 (b + 6)) o6).writeWord
        (BitVec.ofNat 10 (b + 7)) o7) b (b + 8) := by
  have hstep : ∀ (im : Imem) (k : Nat) (v : BitVec 32), k < 8 →
      imemAgreeOutside im (im.writeWord (BitVec.ofNat 10 (b + k)) v) b (b + 8) :=
    fun im k v hk => imemAgreeOutside_writeWord im v (by omega) (by omega) (by omega)
  have h0 : imemAgreeOutside im₀ (im₀.writeWord (BitVec.ofNat 10 b) o0) b (b + 8) :=
    imemAgreeOutside_writeWord im₀ o0 (by omega) (by omega) (by omega)
  exact imemAgreeOutside_trans (imemAgreeOutside_trans (imemAgreeOutside_trans
    (imemAgreeOutside_trans (imemAgreeOutside_trans (imemAgreeOutside_trans
      (imemAgreeOutside_trans h0 (hstep _ 1 o1 (by decide)))
      (hstep _ 2 o2 (by decide))) (hstep _ 3 o3 (by decide)))
      (hstep _ 4 o4 (by decide))) (hstep _ 5 o5 (by decide)))
      (hstep _ 6 o6 (by decide))) (hstep _ 7 o7 (by decide))

private theorem sl_step_split {cid : CoreId} {b1 b2 : List (Nat × MiniOp4 × Nat)}
    {r r1 r2 : SRegs} {im im1 im2 : Imem} {tr1 tr2 : List CoreStepSpec}
    (h1 : SLBlock4PreS cid b1 r im [] ∧ evalSLBlock4S b1 r im [] = (r1, im1, [], tr1))
    (h2 : SLBlock4PreS cid b2 r1 im1 [] ∧ evalSLBlock4S b2 r1 im1 [] = (r2, im2, [], tr2)) :
    SLBlock4PreS cid (b1 ++ b2) r im [] ∧
      evalSLBlock4S (b1 ++ b2) r im [] = (r2, im2, [], tr1 ++ tr2) := by
  refine ⟨?_, ?_⟩
  · rw [slBlock4PreS_append]; refine ⟨h1.1, ?_⟩; rw [h1.2]; exact h2.1
  · rw [evalSLBlock4S_append, h1.2]; dsimp only; rw [h2.2]

private theorem sl_step_split2 {cid : CoreId} {b : List (Nat × MiniOp4 × Nat)} {n : Nat}
    {r r1 r2 : SRegs} {im im1 im2 : Imem} {tr : List CoreStepSpec}
    (hb : b.take n ++ b.drop n = b) (ht : tr.take n ++ tr.drop n = tr)
    (h1 : SLBlock4PreS cid (b.take n) r im [] ∧
      evalSLBlock4S (b.take n) r im [] = (r1, im1, [], tr.take n))
    (h2 : SLBlock4PreS cid (b.drop n) r1 im1 [] ∧
      evalSLBlock4S (b.drop n) r1 im1 [] = (r2, im2, [], tr.drop n)) :
    SLBlock4PreS cid b r im [] ∧ evalSLBlock4S b r im [] = (r2, im2, [], tr) := by
  rw [← hb, ← ht]; exact sl_step_split h1 h2

private theorem sl_step_split3 {cid : CoreId} {b : List (Nat × MiniOp4 × Nat)} {n m : Nat}
    {r r1 r2 r3 : SRegs} {im im1 im2 im3 : Imem} {tr : List CoreStepSpec}
    (hb : (b.take n ++ (b.drop n).take m) ++ b.drop (n + m) = b)
    (ht : (tr.take n ++ (tr.drop n).take m) ++ tr.drop (n + m) = tr)
    (h1 : SLBlock4PreS cid (b.take n) r im [] ∧
      evalSLBlock4S (b.take n) r im [] = (r1, im1, [], tr.take n))
    (h2 : SLBlock4PreS cid ((b.drop n).take m) r1 im1 [] ∧
      evalSLBlock4S ((b.drop n).take m) r1 im1 [] = (r2, im2, [], (tr.drop n).take m))
    (h3 : SLBlock4PreS cid (b.drop (n + m)) r2 im2 [] ∧
      evalSLBlock4S (b.drop (n + m)) r2 im2 [] = (r3, im3, [], tr.drop (n + m))) :
    SLBlock4PreS cid b r im [] ∧ evalSLBlock4S b r im [] = (r3, im3, [], tr) := by
  rw [← hb, ← ht]; exact sl_step_split (sl_step_split h1 h2) h3

local macro "bind_add " s:ident c:ident hs:ident hc:ident " := " a:term "," b:term : tactic =>
  `(tactic| (obtain ⟨$s, $hs⟩ : ∃ v, ($a : BitVec 32) + $b = v := ⟨_, rfl⟩
             obtain ⟨$c, $hc⟩ : ∃ v,
               (if ($s : BitVec 32).ult $b then 1#32 else 0#32) = v := ⟨_, rfl⟩))

local macro "bind_sub " s:ident b:ident hs:ident hb:ident " := " x:term "," y:term : tactic =>
  `(tactic| (obtain ⟨$s, $hs⟩ : ∃ v, ($x : BitVec 32) - $y = v := ⟨_, rfl⟩
             obtain ⟨$b, $hb⟩ : ∃ v,
               (if ($x : BitVec 32).ult $y then 1#32 else 0#32) = v := ⟨_, rfl⟩))

local macro "bind_eq " x:ident hx:ident " := " t:term : tactic =>
  `(tactic| (obtain ⟨$x, $hx⟩ : ∃ v, ($t : BitVec 32) = v := ⟨_, rfl⟩))


local macro "i64_bv " n:term " => " w:term : term =>
  `(show ($n : Int64).toBitVec.setWidth 32 = $w from rfl)

/-- Stage 2A (`0x07ac -> 0x0832`): computes `m3..m7`, `c8in`, `n1`, and stores `m3, m4, m5`. -/
private theorem c2RedLo_exec {r₀ : SRegs} {im₀ : Imem} {sp1 ra0 outPtr : BitVec 32} {T : Fe16}
    (hload : coreImemLoaded 2 im₀)
    (hspOk : isCoreStackAddr 2 sp1 ∧ sp1.toNat + 48 ≤ 0x1000)
    (hsp : r₀.sp = sp1)
    (hlo : imemReadFe8 im₀ sp1 = T.lo)
    (hRaS : im₀.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = ra0)
    (hA0S : im₀.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = outPtr) :
    CoreObsIoExec 2 (c2RedM345Trace sp1 ++ c2RedM67Trace sp1)
      (fun c im => c = r₀.toCore (BitVec.ofNat 32 0x07ac) ∧ im = im₀)
      (fun c' im' =>
        ∃ (r' : SRegs) (m3 m4 m5 m6 m7 c4 c5 c6 c7 c8in n1 : BitVec 32),
          c' = r'.toCore (BitVec.ofNat 32 0x0832) ∧ coreImemLoaded 2 im' ∧
          r'.sp = sp1 ∧
          r'.a1 = r₀.a1 ∧ r'.a2 = r₀.a2 ∧ r'.s0 = r₀.s0 ∧ r'.s1 = r₀.s1 ∧
          r'.gp = r₀.gp ∧ r'.tp = r₀.tp ∧ r'.x26 = r₀.x26 ∧ r'.x27 = r₀.x27 ∧
          r'.t1 = T.lo.l0 ∧ r'.a0 = T.lo.l1 ∧ r'.a5 = T.lo.l2 ∧
          r'.t2 = m6 ∧ r'.ra = m7 ∧ r'.t0 = c8in ∧ r'.a4 = n1 ∧
          im'.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 3)) = m3 ∧
          im'.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 4)) = m4 ∧
          im'.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 5)) = m5 ∧
          im'.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = ra0 ∧
          im'.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = outPtr ∧
          imemAgreeOutside im₀ im' (sp1.toNat / 4) (sp1.toNat / 4 + 8) ∧
          m3.toNat + 2 ^ 32 * c4.toNat = T.lo.l3.toNat + T.lo.l0.toNat ∧
          m4.toNat + 2 ^ 32 * c5.toNat = T.lo.l4.toNat + T.lo.l1.toNat + c4.toNat ∧
          m5.toNat + 2 ^ 32 * c6.toNat = T.lo.l5.toNat + T.lo.l2.toNat + c5.toNat ∧
          m6.toNat + 2 ^ 32 * c7.toNat = T.lo.l6.toNat + m3.toNat + T.lo.l0.toNat + c6.toNat ∧
          m7.toNat + T.lo.l0.toNat + 2 ^ 32 * c8in.toNat =
            T.lo.l7.toNat + 2 ^ 32 + m4.toNat + T.lo.l1.toNat + c7.toNat ∧
          n1.toNat + T.lo.l1.toNat + 1 = 2 ^ 32) := by
  rcases r₀ with ⟨ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, x26, x27⟩
  dsimp only at hsp; subst sp
  let r0 : SRegs := ⟨ra, sp1, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, x26, x27⟩
  have hfit := hspOk.2
  have hIdx := fun k (hk : k < 12) => sp_idx_k hspOk k hk
  have hDiv := fun k (hk : k < 12) => sp_div_k hspOk k hk
  have hNe : ∀ {a b : Nat}, a < 12 → b < 12 → a ≠ b →
      BitVec.ofNat 10 (sp1.toNat / 4 + a) ≠ BitVec.ofNat 10 (sp1.toNat / 4 + b) :=
    fun ha hb h => idx_ne_of_lt (n := 12) (by omega) ha hb h
  have hIdx0 : sp1.extractLsb' 2 10 = BitVec.ofNat 10 (sp1.toNat / 4) := by
    simpa only [Nat.mul_zero, BitVec.add_zero, Nat.add_zero] using hIdx 0 (by decide)
  have hR0 : im₀.readWord (BitVec.ofNat 10 (sp1.toNat / 4)) = T.lo.l0 := by
    have := congrArg Fe8.l0 hlo; simpa [imemReadFe8] using this
  have hR1 : im₀.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 1)) = T.lo.l1 := by
    have := congrArg Fe8.l1 hlo; rw [← hDiv 1 (by decide)]; simpa [imemReadFe8] using this
  have hR2 : im₀.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 2)) = T.lo.l2 := by
    have := congrArg Fe8.l2 hlo; rw [← hDiv 2 (by decide)]; simpa [imemReadFe8] using this
  have hR3 : im₀.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 3)) = T.lo.l3 := by
    have := congrArg Fe8.l3 hlo; rw [← hDiv 3 (by decide)]; simpa [imemReadFe8] using this
  have hR4 : im₀.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 4)) = T.lo.l4 := by
    have := congrArg Fe8.l4 hlo; rw [← hDiv 4 (by decide)]; simpa [imemReadFe8] using this
  have hR5 : im₀.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 5)) = T.lo.l5 := by
    have := congrArg Fe8.l5 hlo; rw [← hDiv 5 (by decide)]; simpa [imemReadFe8] using this
  have hR6 : im₀.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 6)) = T.lo.l6 := by
    have := congrArg Fe8.l6 hlo; rw [← hDiv 6 (by decide)]; simpa [imemReadFe8] using this
  have hR7 : im₀.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 7)) = T.lo.l7 := by
    have := congrArg Fe8.l7 hlo; rw [← hDiv 7 (by decide)]; simpa [imemReadFe8] using this
  bind_add m3 c4 hm3 hc4 := T.lo.l3, T.lo.l0
  bind_add m4a c5a hm4a hc5a := T.lo.l4, T.lo.l1
  bind_add m4 c5b hm4 hc5b := m4a, c4
  bind_eq c5 hc5 := c5b + c5a
  bind_add m5a c6a hm5a hc6a := T.lo.l5, T.lo.l2
  bind_add m5 c6b hm5 hc6b := m5a, c5
  bind_eq c6 hc6 := c6b + c6a
  let imA := im₀.writeWord (BitVec.ofNat 10 (sp1.toNat / 4 + 3)) m3
  let imB := imA.writeWord (BitVec.ofNat 10 (sp1.toNat / 4 + 4)) m4
  let im1 := imB.writeWord (BitVec.ofNat 10 (sp1.toNat / 4 + 5)) m5
  let rA : SRegs := ⟨ra, sp1, gp, tp, c4, T.lo.l0, m3, s0, s1, T.lo.l1, a1, a2, T.lo.l3, a4,
    T.lo.l2, x26, x27⟩
  let rB : SRegs := ⟨m4, sp1, gp, tp, c5, T.lo.l0, m3, s0, s1, T.lo.l1, a1, a2, T.lo.l4, c5a,
    T.lo.l2, x26, x27⟩
  let r1 : SRegs := ⟨m4, sp1, gp, tp, c6, T.lo.l0, m3, s0, s1, T.lo.l1, a1, a2, m5, c6a,
    T.lo.l2, x26, x27⟩
  have hp1 : SLBlock4PreS 2 c2RedM345Block r0 im₀ [] ∧
      evalSLBlock4S c2RedM345Block r0 im₀ [] = (r1, im1, [], c2RedM345Trace sp1) := by
    have hA : SLBlock4PreS 2 (c2RedM345Block.take 7) r0 im₀ [] ∧
        evalSLBlock4S (c2RedM345Block.take 7) r0 im₀ [] =
          (rA, imA, [], (c2RedM345Trace sp1).take 7) := by
      refine ⟨?_, ?_⟩
      · dsimp only [c2RedM345Block, List.take, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set, r0]
        rw [i64_bv 0 => 0#32, i64_bv 4 => 4#32, i64_bv 8 => 8#32, i64_bv 12 => 12#32,
          BitVec.add_zero]
        exact ⟨hspOk.1.2, isLocalWordAddr_off hspOk.1.2 (k := 1) (by omega),
          isLocalWordAddr_off hspOk.1.2 (k := 2) (by omega),
          isLocalWordAddr_off hspOk.1.2 (k := 3) (by omega), trivial, trivial,
          isCoreStackAddr_off hspOk.1 (k := 3) (by omega), trivial⟩
      · dsimp only [c2RedM345Block, c2RedM345Trace, List.take, evalSLBlock4S, execMini4S,
          evalBinOp4, SRegs.get, SRegs.set, r0]
        rw [i64_bv 0 => 0#32, i64_bv 4 => 4#32, i64_bv 8 => 8#32, i64_bv 12 => 12#32,
          BitVec.add_zero, hIdx0, hIdx 1 (by decide), hIdx 2 (by decide), hIdx 3 (by decide),
          hR0, hR1, hR2, hR3, hm3, hc4]
    have hB : SLBlock4PreS 2 ((c2RedM345Block.drop 7).take 7) rA imA [] ∧
        evalSLBlock4S ((c2RedM345Block.drop 7).take 7) rA imA [] =
          (rB, imB, [], ((c2RedM345Trace sp1).drop 7).take 7) := by
      have hR4A : imA.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 4)) = T.lo.l4 := by
        rw [imemReadWord_writeWord_ne _ (hNe (by decide) (by decide) (by decide)), hR4]
      refine ⟨?_, ?_⟩
      · dsimp only [c2RedM345Block, List.drop, List.take, SLBlock4PreS, Mini4PreS, execMini4S,
          evalBinOp4, SRegs.get, SRegs.set, rA]
        rw [i64_bv 16 => 16#32]
        exact ⟨isLocalWordAddr_off hspOk.1.2 (k := 4) (by omega), trivial, trivial, trivial,
          isCoreStackAddr_off hspOk.1 (k := 4) (by omega), trivial, trivial, trivial⟩
      · dsimp only [c2RedM345Block, c2RedM345Trace, List.drop, List.take, evalSLBlock4S, execMini4S,
          evalBinOp4, SRegs.get, SRegs.set, rA]
        rw [i64_bv 16 => 16#32, hIdx 4 (by decide), hR4A, hm4a, hc5a, hm4, hc5b, hc5]
    have hC : SLBlock4PreS 2 (c2RedM345Block.drop 14) rB imB [] ∧
        evalSLBlock4S (c2RedM345Block.drop 14) rB imB [] =
          (r1, im1, [], (c2RedM345Trace sp1).drop 14) := by
      have hR5B : imB.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 5)) = T.lo.l5 := by
        rw [imemReadWord_writeWord_ne _ (hNe (by decide) (by decide) (by decide)),
          imemReadWord_writeWord_ne _ (hNe (by decide) (by decide) (by decide)), hR5]
      refine ⟨?_, ?_⟩
      · dsimp only [c2RedM345Block, List.drop, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set, rB]
        rw [i64_bv 20 => 20#32]
        exact ⟨isLocalWordAddr_off hspOk.1.2 (k := 5) (by omega), trivial, trivial, trivial,
          isCoreStackAddr_off hspOk.1 (k := 5) (by omega), trivial, trivial, trivial⟩
      · dsimp only [c2RedM345Block, c2RedM345Trace, List.drop, evalSLBlock4S, execMini4S,
          evalBinOp4, SRegs.get, SRegs.set, rB]
        rw [i64_bv 20 => 20#32, hIdx 5 (by decide), hR5B, hm5a, hc6a, hm5, hc6b, hc6]
    exact sl_step_split3 (n := 7) (m := 7) rfl rfl hA hB hC
  have hb1 := slBlock4S_exec c2_red_certs.1 hload hp1.1 hp1.2
  rw [show slBlockEndPc 0x07ac c2RedM345Block = 0x07e6 from rfl] at hb1
  have hAgr1 : imemAgreeOutside im₀ im1 (sp1.toNat / 4) (sp1.toNat / 4 + 8) :=
    imemAgreeOutside_trans
      (imemAgreeOutside_trans
        (imemAgreeOutside_writeWord _ _ (by omega) (by omega) (by omega))
        (imemAgreeOutside_writeWord _ _ (by omega) (by omega) (by omega)))
      (imemAgreeOutside_writeWord _ _ (by omega) (by omega) (by omega))
  have hR6_1 : im1.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 6)) = T.lo.l6 := by
    rw [imemReadWord_writeWord_ne _ (hNe (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hNe (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hNe (by decide) (by decide) (by decide)), hR6]
  have hR7_1 : im1.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 7)) = T.lo.l7 := by
    rw [imemReadWord_writeWord_ne _ (hNe (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hNe (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hNe (by decide) (by decide) (by decide)), hR7]
  bind_add m6a c7a hm6a hc7a := T.lo.l6, m3
  bind_add m6b c7b hm6b hc7b := m6a, T.lo.l0
  bind_eq c7ab hc7ab := c7a + c7b
  bind_add m6 c7c hm6 hc7c := m6b, c6
  bind_eq c7 hc7 := c7c + c7ab
  bind_sub m7s b7s hm7s hb7s := T.lo.l7, T.lo.l0
  bind_eq k0 hk0 := b7s ^^^ 1#32
  bind_eq m7a hm7a := m7s + m4
  bind_eq c8a hc8a := if m7a.ult m7s then 1#32 else 0#32
  bind_eq k1 hk1 := k0 + c8a
  bind_add m7b c8b hm7b hc8b := m7a, T.lo.l1
  bind_eq k2 hk2 := k1 + c8b
  bind_add m7 c8c hm7 hc8c := m7b, c7
  bind_eq n1 hn1 := T.lo.l1 ^^^ 0xffffffff#32
  bind_eq c8in hc8in := c8c + k2
  let r2A : SRegs := ⟨m4, sp1, gp, tp, c6, T.lo.l0, c7b, s0, s1, T.lo.l1, a1, a2, m6b, c7ab,
    T.lo.l2, x26, x27⟩
  let r2B : SRegs := ⟨m4, sp1, gp, tp, c7, T.lo.l0, m6, s0, s1, T.lo.l1, a1, a2, m6, c7ab,
    T.lo.l2, x26, x27⟩
  let r2C : SRegs := ⟨m7a, sp1, gp, tp, c7, T.lo.l0, m6, s0, s1, T.lo.l1, a1, a2, k1, c8a,
    T.lo.l2, x26, x27⟩
  let r2  : SRegs := ⟨m7, sp1, gp, tp, c8in, T.lo.l0, m6, s0, s1, T.lo.l1, a1, a2, k2, n1,
    T.lo.l2, x26, x27⟩
  have hp2 : SLBlock4PreS 2 c2RedM67Block r1 im1 [] ∧
      evalSLBlock4S c2RedM67Block r1 im1 [] = (r2, im1, [], c2RedM67Trace sp1) := by
    have hA : SLBlock4PreS 2 (c2RedM67Block.take 6) r1 im1 [] ∧
        evalSLBlock4S (c2RedM67Block.take 6) r1 im1 [] =
          (r2A, im1, [], (c2RedM67Trace sp1).take 6) := by
      refine ⟨?_, ?_⟩
      · dsimp only [c2RedM67Block, List.take, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set, r1]
        rw [i64_bv 24 => 24#32]
        exact ⟨isLocalWordAddr_off hspOk.1.2 (k := 6) (by omega), trivial, trivial, trivial,
          trivial, trivial, trivial⟩
      · dsimp only [c2RedM67Block, c2RedM67Trace, List.take, evalSLBlock4S, execMini4S,
          evalBinOp4, SRegs.get, SRegs.set, r1]
        rw [i64_bv 24 => 24#32, hIdx 6 (by decide), hR6_1, hm6a, hc7a, hm6b, hc7b, hc7ab]
    have hB : SLBlock4PreS 2 ((c2RedM67Block.drop 6).take 4) r2A im1 [] ∧
        evalSLBlock4S ((c2RedM67Block.drop 6).take 4) r2A im1 [] =
          (r2B, im1, [], ((c2RedM67Trace sp1).drop 6).take 4) := by
      refine ⟨by unfold c2RedM67Block; dsimp only [List.take, List.drop,
        SLBlock4PreS]; repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), ?_⟩
      dsimp only [c2RedM67Block, c2RedM67Trace, List.drop, List.take, evalSLBlock4S, execMini4S,
        evalBinOp4, SRegs.get, SRegs.set, r2A]
      rw [BitVec.zero_add, hm6, hc7c, hc7]
    have hC : SLBlock4PreS 2 ((c2RedM67Block.drop 10).take 7) r2B im1 [] ∧
        evalSLBlock4S ((c2RedM67Block.drop 10).take 7) r2B im1 [] =
          (r2C, im1, [], ((c2RedM67Trace sp1).drop 10).take 7) := by
      refine ⟨?_, ?_⟩
      · dsimp only [c2RedM67Block, List.drop, List.take, SLBlock4PreS, Mini4PreS, execMini4S,
          evalBinOp4, evalImmOp4, SRegs.get, SRegs.set, r2B]
        rw [i64_bv 28 => 28#32]
        exact ⟨isLocalWordAddr_off hspOk.1.2 (k := 7) (by omega), trivial, trivial, trivial,
          trivial, trivial, trivial, trivial⟩
      · dsimp only [c2RedM67Block, c2RedM67Trace, List.drop, List.take, evalSLBlock4S, execMini4S,
          evalBinOp4, evalImmOp4, SRegs.get, SRegs.set, r2B]
        rw [i64_bv 28 => 28#32, i64_bv 1 => 1#32, hIdx 7 (by decide), hR7_1,
          hm7s, hb7s, hk0, hm7a, hc8a, hk1]
    have hD : SLBlock4PreS 2 (c2RedM67Block.drop 17) r2C im1 [] ∧
        evalSLBlock4S (c2RedM67Block.drop 17) r2C im1 [] =
          (r2, im1, [], (c2RedM67Trace sp1).drop 17) := by
      refine ⟨by unfold c2RedM67Block; dsimp only [List.take, List.drop,
        SLBlock4PreS]; repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), ?_⟩
      dsimp only [c2RedM67Block, c2RedM67Trace, List.drop, evalSLBlock4S, execMini4S,
        evalBinOp4, evalImmOp4, SRegs.get, SRegs.set, r2C]
      rw [i64_bv (-1) => 0xffffffff#32, hm7b, hc8b, hk2, hm7, hc8c, hn1, hc8in]
    have hbEq : (((c2RedM67Block.take 6 ++ (c2RedM67Block.drop 6).take 4) ++
        (c2RedM67Block.drop 10).take 7) ++ c2RedM67Block.drop 17) = c2RedM67Block := rfl
    have htEq : ((((c2RedM67Trace sp1).take 6 ++ ((c2RedM67Trace sp1).drop 6).take 4) ++
        ((c2RedM67Trace sp1).drop 10).take 7) ++ (c2RedM67Trace sp1).drop 17) =
        c2RedM67Trace sp1 := rfl
    rw [← hbEq, ← htEq]
    exact sl_step_split (sl_step_split (sl_step_split hA hB) hC) hD
  have hb2 := slBlock4S_exec c2_red_certs.2.1 hb1.2 hp2.1 hp2.2
  rw [show slBlockEndPc 0x07e6 c2RedM67Block = 0x0832 from rfl] at hb2
  have hm3R : im1.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 3)) = m3 := by
    rw [imemReadWord_writeWord_ne _ (hNe (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hNe (by decide) (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  have hm4R : im1.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 4)) = m4 := by
    rw [imemReadWord_writeWord_ne _ (hNe (by decide) (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  have hRa1 : im1.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = ra0 := by
    rw [hDiv 8 (by decide), hAgr1 (sp1.toNat / 4 + 8) (by omega) (.inr (by omega)),
      ← hDiv 8 (by decide), hRaS]
  have hA01 : im1.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = outPtr := by
    rw [hDiv 9 (by decide), hAgr1 (sp1.toNat / 4 + 9) (by omega) (.inr (by omega)),
      ← hDiv 9 (by decide), hA0S]
  refine (hb1.1.trans hb2.1).conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  rw [him']
  exact ⟨r2, m3, m4, m5, m6, m7, c4, c5, c6, c7, c8in, n1, hc', hb2.2, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hm3R, hm4R, WordMem.readWord_writeWord_same _ _ _, hRa1, hA01, hAgr1,
    (addC_eq hm3 hc4).1, add2C_eq hm4a hc5a hm4 hc5b hc5, add2C_eq hm5a hc6a hm5 hc6b hc6,
    add3C_eq hm6a hc7a hm6b hc7b hc7ab hm6 hc7c hc7,
    subAdd3C_eq hm7s hb7s hk0 hm7a hc8a hk1 hm7b hc8b hk2 hm7 hc8c hc8in,
    hn1 ▸ bv32_not_toNat T.lo.l1⟩

/-- Stage 2B (`0x0832 -> 0x08c2`): computes `u0, u1, u2` (`a1, a2, s0`), `c9, c10, c11`, `n2, n3,
n4`. -/
private theorem c2RedMid_exec {r₀ : SRegs} {im₀ : Imem} {sp1 : BitVec 32} {T : Fe16}
    {m3 m4 m5 m6 m7 c8in n1 : BitVec 32}
    (hload : coreImemLoaded 2 im₀)
    (hspOk : isCoreStackAddr 2 sp1 ∧ sp1.toNat + 48 ≤ 0x1000)
    (hsp : r₀.sp = sp1)
    (ha1 : r₀.a1 = T.hi.l0) (ha2 : r₀.a2 = T.hi.l1) (hs0 : r₀.s0 = T.hi.l2)
    (ht1 : r₀.t1 = T.lo.l0) (ha0 : r₀.a0 = T.lo.l1) (ha5 : r₀.a5 = T.lo.l2)
    (ht2 : r₀.t2 = m6) (hra : r₀.ra = m7) (ht0 : r₀.t0 = c8in) (ha4 : r₀.a4 = n1)
    (hm3 : im₀.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 3)) = m3)
    (hm4 : im₀.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 4)) = m4)
    (hm5 : im₀.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 5)) = m5) :
    CoreObsIoExec 2 ((c2RedU0Trace sp1 ++ c2RedU1Trace sp1) ++ c2RedU2Trace sp1)
      (fun c im => c = r₀.toCore (BitVec.ofNat 32 0x0832) ∧ im = im₀)
      (fun c' im' =>
        ∃ (r' : SRegs) (u0 u1 u2 c9 c10 c11 n2 n3 n4 : BitVec 32),
          c' = r'.toCore (BitVec.ofNat 32 0x08c2) ∧ im' = im₀ ∧
          r'.sp = sp1 ∧
          r'.a1 = u0 ∧ r'.a2 = u1 ∧ r'.s0 = u2 ∧ r'.s1 = r₀.s1 ∧
          r'.gp = r₀.gp ∧ r'.tp = r₀.tp ∧ r'.x26 = r₀.x26 ∧ r'.x27 = r₀.x27 ∧
          r'.a0 = m3 ∧ r'.a5 = m4 ∧ r'.t1 = m5 ∧ r'.t2 = m6 ∧ r'.ra = m7 ∧
          r'.t0 = c11 ∧ r'.a3 = n4 ∧
          n2.toNat + T.lo.l2.toNat + 1 = 2 ^ 32 ∧
          n3.toNat + m3.toNat + 1 = 2 ^ 32 ∧
          n4.toNat + m4.toNat + 1 = 2 ^ 32 ∧
          u0.toNat + 2 ^ 32 * c9.toNat =
            T.hi.l0.toNat + c8in.toNat + n1.toNat + T.lo.l0.toNat + T.lo.l2.toNat + m5.toNat ∧
          u1.toNat + 2 ^ 32 * c10.toNat =
            T.hi.l1.toNat + c9.toNat + n2.toNat + T.lo.l1.toNat + m3.toNat + m6.toNat ∧
          u2.toNat + 2 ^ 32 * c11.toNat =
            T.hi.l2.toNat + c10.toNat + n3.toNat + T.lo.l2.toNat + m4.toNat + m7.toNat) := by
  rcases r₀ with ⟨ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, x26, x27⟩
  dsimp only at hsp ha1 ha2 hs0 ht1 ha0 ha5 ht2 hra ht0 ha4
  subst sp a1 a2 s0 t1 a0 a5 t2 ra t0 a4
  let r0 : SRegs := ⟨m7, sp1, gp, tp, c8in, T.lo.l0, m6, T.hi.l2, s1, T.lo.l1, T.hi.l0, T.hi.l1,
    a3, n1, T.lo.l2, x26, x27⟩
  have hfit := hspOk.2
  have hIdx := fun k (hk : k < 12) => sp_idx_k hspOk k hk
  bind_add s01 k01 hs01 hk01 := T.hi.l0, c8in
  bind_add s02 d02 hs02 hd02 := s01, n1; bind_eq k02 hk02 := k01 + d02
  bind_add s03 d03 hs03 hd03 := s02, T.lo.l0; bind_eq k03 hk03 := k02 + d03
  bind_add s04 d04 hs04 hd04 := s03, T.lo.l2; bind_eq k04 hk04 := k03 + d04
  bind_add u0 d05 hu0 hd05 := s04, m5; bind_eq c9 hc9 := k04 + d05
  bind_eq n2 hn2 := T.lo.l2 ^^^ 0xffffffff#32
  let r1A : SRegs := ⟨m7, sp1, gp, tp, k02, T.lo.l0, m6, T.hi.l2, s1, T.lo.l1, s02, T.hi.l1, a3,
    d02, T.lo.l2, x26, x27⟩
  let r1B : SRegs := ⟨m7, sp1, gp, tp, k03, m5, m6, T.hi.l2, s1, T.lo.l1, s03, T.hi.l1, a3, d03,
    T.lo.l2, x26, x27⟩
  let r1  : SRegs := ⟨m7, sp1, gp, tp, c9, m5, m6, T.hi.l2, s1, T.lo.l1, u0, T.hi.l1, n2, d05,
    T.lo.l2, x26, x27⟩
  have hp0 : SLBlock4PreS 2 c2RedU0Block r0 im₀ [] ∧
      evalSLBlock4S c2RedU0Block r0 im₀ [] = (r1, im₀, [], c2RedU0Trace sp1) := by
    have hA : SLBlock4PreS 2 (c2RedU0Block.take 5) r0 im₀ [] ∧
        evalSLBlock4S (c2RedU0Block.take 5) r0 im₀ [] =
          (r1A, im₀, [], (c2RedU0Trace sp1).take 5) := by
      refine ⟨by unfold c2RedU0Block; dsimp only [List.take, List.drop,
        SLBlock4PreS]; repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), ?_⟩
      dsimp only [c2RedU0Block, c2RedU0Trace, List.take, evalSLBlock4S, execMini4S, evalBinOp4,
        SRegs.get, SRegs.set, r0]
      rw [hs01, hk01, hs02, hd02, hk02]
    have hB : SLBlock4PreS 2 ((c2RedU0Block.drop 5).take 4) r1A im₀ [] ∧
        evalSLBlock4S ((c2RedU0Block.drop 5).take 4) r1A im₀ [] =
          (r1B, im₀, [], ((c2RedU0Trace sp1).drop 5).take 4) := by
      refine ⟨?_, ?_⟩
      · dsimp only [c2RedU0Block, List.drop, List.take, SLBlock4PreS, Mini4PreS, execMini4S,
          evalBinOp4, SRegs.get, SRegs.set, r1A]
        rw [i64_bv 20 => 20#32]
        exact ⟨trivial, trivial, isLocalWordAddr_off hspOk.1.2 (k := 5) (by omega), trivial,
          trivial⟩
      · dsimp only [c2RedU0Block, c2RedU0Trace, List.drop, List.take, evalSLBlock4S, execMini4S,
          evalBinOp4, SRegs.get, SRegs.set, r1A]
        rw [i64_bv 20 => 20#32, hIdx 5 (by decide), hm5, hs03, hd03, hk03]
    have hC : SLBlock4PreS 2 (c2RedU0Block.drop 9) r1B im₀ [] ∧
        evalSLBlock4S (c2RedU0Block.drop 9) r1B im₀ [] =
          (r1, im₀, [], (c2RedU0Trace sp1).drop 9) := by
      refine ⟨by
        unfold c2RedU0Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), ?_⟩
      dsimp only [c2RedU0Block, c2RedU0Trace, List.drop, evalSLBlock4S, execMini4S, evalBinOp4,
        evalImmOp4, SRegs.get, SRegs.set, r1B]
      rw [i64_bv (-1) => 0xffffffff#32, hs04, hd04, hk04, hu0, hd05, hn2, hc9]
    exact sl_step_split3 (n := 5) (m := 4) rfl rfl hA hB hC
  have hb0 := slBlock4S_exec c2_red_certs.2.2.1 hload hp0.1 hp0.2
  rw [show slBlockEndPc 0x0832 c2RedU0Block = 0x0862 from rfl] at hb0
  bind_add s11 k11 hs11 hk11 := T.hi.l1, c9
  bind_add s12 d12 hs12 hd12 := s11, n2; bind_eq k12 hk12 := k11 + d12
  bind_add s13 d13 hs13 hd13 := s12, T.lo.l1; bind_eq k13 hk13 := k12 + d13
  bind_add s14 d14 hs14 hd14 := s13, m3; bind_eq k14 hk14 := k13 + d14
  bind_add u1 d15 hu1 hd15 := s14, m6; bind_eq c10 hc10 := k14 + d15
  bind_eq n3 hn3 := m3 ^^^ 0xffffffff#32
  let r2A : SRegs := ⟨m7, sp1, gp, tp, k12, m5, m6, T.hi.l2, s1, T.lo.l1, u0, s12, n2, d12,
    T.lo.l2, x26, x27⟩
  let r2B : SRegs := ⟨m7, sp1, gp, tp, k13, m5, m6, T.hi.l2, s1, m3, u0, s13, n2, d13,
    T.lo.l2, x26, x27⟩
  let r2  : SRegs := ⟨m7, sp1, gp, tp, c10, m5, m6, T.hi.l2, s1, m3, u0, u1, n3, d15,
    T.lo.l2, x26, x27⟩
  have hp1 : SLBlock4PreS 2 c2RedU1Block r1 im₀ [] ∧
      evalSLBlock4S c2RedU1Block r1 im₀ [] = (r2, im₀, [], c2RedU1Trace sp1) := by
    have hA : SLBlock4PreS 2 (c2RedU1Block.take 5) r1 im₀ [] ∧
        evalSLBlock4S (c2RedU1Block.take 5) r1 im₀ [] =
          (r2A, im₀, [], (c2RedU1Trace sp1).take 5) := by
      refine ⟨by
        unfold c2RedU1Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), ?_⟩
      dsimp only [c2RedU1Block, c2RedU1Trace, List.take, evalSLBlock4S, execMini4S, evalBinOp4,
        SRegs.get, SRegs.set, r1]
      rw [hs11, hk11, hs12, hd12, hk12]
    have hB : SLBlock4PreS 2 ((c2RedU1Block.drop 5).take 4) r2A im₀ [] ∧
        evalSLBlock4S ((c2RedU1Block.drop 5).take 4) r2A im₀ [] =
          (r2B, im₀, [], ((c2RedU1Trace sp1).drop 5).take 4) := by
      refine ⟨?_, ?_⟩
      · dsimp only [c2RedU1Block, List.drop, List.take, SLBlock4PreS, Mini4PreS, execMini4S,
          evalBinOp4, SRegs.get, SRegs.set, r2A]
        rw [i64_bv 12 => 12#32]
        exact ⟨trivial, trivial, isLocalWordAddr_off hspOk.1.2 (k := 3) (by omega), trivial,
          trivial⟩
      · dsimp only [c2RedU1Block, c2RedU1Trace, List.drop, List.take, evalSLBlock4S, execMini4S,
          evalBinOp4, SRegs.get, SRegs.set, r2A]
        rw [i64_bv 12 => 12#32, hIdx 3 (by decide), hm3, hs13, hd13, hk13]
    have hC : SLBlock4PreS 2 (c2RedU1Block.drop 9) r2B im₀ [] ∧
        evalSLBlock4S (c2RedU1Block.drop 9) r2B im₀ [] =
          (r2, im₀, [], (c2RedU1Trace sp1).drop 9) := by
      refine ⟨by
        unfold c2RedU1Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), ?_⟩
      dsimp only [c2RedU1Block, c2RedU1Trace, List.drop, evalSLBlock4S, execMini4S, evalBinOp4,
        evalImmOp4, SRegs.get, SRegs.set, r2B]
      rw [i64_bv (-1) => 0xffffffff#32, hs14, hd14, hk14, hu1, hd15, hn3, hc10]
    exact sl_step_split3 (n := 5) (m := 4) rfl rfl hA hB hC
  have hb1 := slBlock4S_exec c2_red_certs.2.2.2.1 hload hp1.1 hp1.2
  rw [show slBlockEndPc 0x0862 c2RedU1Block = 0x0892 from rfl] at hb1
  bind_add s21 k21 hs21 hk21 := T.hi.l2, c10
  bind_add s22 d22 hs22 hd22 := s21, n3; bind_eq k22 hk22 := k21 + d22
  bind_add s23 d23 hs23 hd23 := s22, T.lo.l2; bind_eq k23 hk23 := k22 + d23
  bind_add s24 d24 hs24 hd24 := s23, m4; bind_eq k24 hk24 := k23 + d24
  bind_add u2 d25 hu2 hd25 := s24, m7; bind_eq c11 hc11 := k24 + d25
  bind_eq n4 hn4 := m4 ^^^ 0xffffffff#32
  let r3A : SRegs := ⟨m7, sp1, gp, tp, k22, m5, m6, s22, s1, m3, u0, u1, n3, d22,
    T.lo.l2, x26, x27⟩
  let r3B : SRegs := ⟨m7, sp1, gp, tp, k23, m5, m6, s23, s1, m3, u0, u1, n3, d23,
    m4, x26, x27⟩
  let r3  : SRegs := ⟨m7, sp1, gp, tp, c11, m5, m6, u2, s1, m3, u0, u1, n4, d25,
    m4, x26, x27⟩
  have hp2 : SLBlock4PreS 2 c2RedU2Block r2 im₀ [] ∧
      evalSLBlock4S c2RedU2Block r2 im₀ [] = (r3, im₀, [], c2RedU2Trace sp1) := by
    have hA : SLBlock4PreS 2 (c2RedU2Block.take 5) r2 im₀ [] ∧
        evalSLBlock4S (c2RedU2Block.take 5) r2 im₀ [] =
          (r3A, im₀, [], (c2RedU2Trace sp1).take 5) := by
      refine ⟨by
        unfold c2RedU2Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), ?_⟩
      dsimp only [c2RedU2Block, c2RedU2Trace, List.take, evalSLBlock4S, execMini4S, evalBinOp4,
        SRegs.get, SRegs.set, r2]
      rw [hs21, hk21, hs22, hd22, hk22]
    have hB : SLBlock4PreS 2 ((c2RedU2Block.drop 5).take 4) r3A im₀ [] ∧
        evalSLBlock4S ((c2RedU2Block.drop 5).take 4) r3A im₀ [] =
          (r3B, im₀, [], ((c2RedU2Trace sp1).drop 5).take 4) := by
      refine ⟨?_, ?_⟩
      · dsimp only [c2RedU2Block, List.drop, List.take, SLBlock4PreS, Mini4PreS, execMini4S,
          evalBinOp4, SRegs.get, SRegs.set, r3A]
        rw [i64_bv 16 => 16#32]
        exact ⟨trivial, trivial, isLocalWordAddr_off hspOk.1.2 (k := 4) (by omega), trivial,
          trivial⟩
      · dsimp only [c2RedU2Block, c2RedU2Trace, List.drop, List.take, evalSLBlock4S, execMini4S,
          evalBinOp4, SRegs.get, SRegs.set, r3A]
        rw [i64_bv 16 => 16#32, hIdx 4 (by decide), hm4, hs23, hd23, hk23]
    have hC : SLBlock4PreS 2 (c2RedU2Block.drop 9) r3B im₀ [] ∧
        evalSLBlock4S (c2RedU2Block.drop 9) r3B im₀ [] =
          (r3, im₀, [], (c2RedU2Trace sp1).drop 9) := by
      refine ⟨by
        unfold c2RedU2Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), ?_⟩
      dsimp only [c2RedU2Block, c2RedU2Trace, List.drop, evalSLBlock4S, execMini4S, evalBinOp4,
        evalImmOp4, SRegs.get, SRegs.set, r3B]
      rw [i64_bv (-1) => 0xffffffff#32, hs24, hd24, hk24, hu2, hd25, hn4, hc11]
    exact sl_step_split3 (n := 5) (m := 4) rfl rfl hA hB hC
  have hb2 := slBlock4S_exec c2_red_certs.2.2.2.2.1 hload hp2.1 hp2.2
  rw [show slBlockEndPc 0x0892 c2RedU2Block = 0x08c2 from rfl] at hb2
  refine ((hb0.1.trans hb1.1).trans hb2.1).conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  exact ⟨r3, u0, u1, u2, c9, c10, c11, n2, n3, n4, hc', him', rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hn2 ▸ bv32_not_toNat T.lo.l2, hn3 ▸ bv32_not_toNat m3, hn4 ▸ bv32_not_toNat m4,
    acc5C_eq hs01 hk01 hs02 hd02 hk02 hs03 hd03 hk03 hs04 hd04 hk04 hu0 hd05 hc9,
    acc5C_eq hs11 hk11 hs12 hd12 hk12 hs13 hd13 hk13 hs14 hd14 hk14 hu1 hd15 hc10,
    acc5C_eq hs21 hk21 hs22 hd22 hk22 hs23 hd23 hk23 hs24 hd24 hk24 hu2 hd25 hc11⟩

/-- Stage 2C (`0x08c2 -> 0x0960`): computes `u3..u7` (`s1, gp, tp, x26, x27`) and `c8 = c16p - bor`.
-/
private theorem c2RedHi_exec {r₀ : SRegs} {im₀ : Imem} {sp1 : BitVec 32} {T : Fe16}
    {m3 m4 m5 m6 m7 c11 n4 : BitVec 32}
    (hload : coreImemLoaded 2 im₀) (hsp : r₀.sp = sp1)
    (hs1 : r₀.s1 = T.hi.l3) (hgp : r₀.gp = T.hi.l4) (htp : r₀.tp = T.hi.l5)
    (hx26 : r₀.x26 = T.hi.l6) (hx27 : r₀.x27 = T.hi.l7)
    (ha0 : r₀.a0 = m3) (ha5 : r₀.a5 = m4) (ht1 : r₀.t1 = m5) (ht2 : r₀.t2 = m6)
    (hra : r₀.ra = m7) (ht0 : r₀.t0 = c11) (ha3 : r₀.a3 = n4) :
    CoreObsIoExec 2 (((c2RedU3Trace ++ c2RedU4Trace) ++ c2RedU5Trace) ++ c2RedU67Trace)
      (fun c im => c = r₀.toCore (BitVec.ofNat 32 0x08c2) ∧ im = im₀)
      (fun c' im' =>
        ∃ (r' : SRegs) (u3 u4 u5 u6 u7p u7 c12 c13 c14 c15 c16p bor n5 n6 n7 : BitVec 32),
          c' = r'.toCore (BitVec.ofNat 32 0x0960) ∧ im' = im₀ ∧
          r'.sp = sp1 ∧
          r'.a1 = r₀.a1 ∧ r'.a2 = r₀.a2 ∧ r'.s0 = r₀.s0 ∧
          r'.s1 = u3 ∧ r'.gp = u4 ∧ r'.tp = u5 ∧ r'.x26 = u6 ∧ r'.x27 = u7 ∧
          r'.a5 = c16p - bor ∧
          n5.toNat + m5.toNat + 1 = 2 ^ 32 ∧
          n6.toNat + m6.toNat + 1 = 2 ^ 32 ∧
          n7.toNat + m7.toNat + 1 = 2 ^ 32 ∧
          u3.toNat + 2 ^ 32 * c12.toNat = T.hi.l3.toNat + c11.toNat + n4.toNat + m3.toNat +
            m5.toNat ∧
          u4.toNat + 2 ^ 32 * c13.toNat = T.hi.l4.toNat + c12.toNat + n5.toNat + m4.toNat +
            m6.toNat ∧
          u5.toNat + 2 ^ 32 * c14.toNat = T.hi.l5.toNat + c13.toNat + n6.toNat + m5.toNat +
            m7.toNat ∧
          u6.toNat + 2 ^ 32 * c15.toNat = T.hi.l6.toNat + c14.toNat + n7.toNat + m6.toNat ∧
          u7p.toNat + 2 ^ 32 * c16p.toNat = T.hi.l7.toNat + c15.toNat + m7.toNat ∧
          u7.toNat + 1 = u7p.toNat + 2 ^ 32 * bor.toNat) := by
  rcases r₀ with ⟨ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, x26, x27⟩
  dsimp only at hsp hs1 hgp htp hx26 hx27 ha0 ha5 ht1 ht2 hra ht0 ha3
  subst sp s1 gp tp x26 x27 a0 a5 t1 t2 ra t0 a3
  let r0 : SRegs := ⟨m7, sp1, T.hi.l4, T.hi.l5, c11, m5, m6, s0, T.hi.l3, m3, a1, a2, n4, a4,
    m4, T.hi.l6, T.hi.l7⟩
  bind_add s31 k31 hs31 hk31 := T.hi.l3, c11
  bind_add s32 d32 hs32 hd32 := s31, n4; bind_eq k32 hk32 := k31 + d32
  bind_add s33 d33 hs33 hd33 := s32, m3; bind_eq k33 hk33 := k32 + d33
  bind_add u3 d34 hu3 hd34 := s33, m5; bind_eq c12 hc12 := k33 + d34
  bind_eq n5 hn5 := m5 ^^^ 0xffffffff#32
  let r1A : SRegs := ⟨m7, sp1, T.hi.l4, T.hi.l5, k32, m5, m6, s0, s32, m3, a1, a2, n4, d32,
    m4, T.hi.l6, T.hi.l7⟩
  let r1  : SRegs := ⟨m7, sp1, T.hi.l4, T.hi.l5, c12, m5, m6, s0, u3, m3, a1, a2, n5, d34,
    m4, T.hi.l6, T.hi.l7⟩
  have hp3 : SLBlock4PreS 2 c2RedU3Block r0 im₀ [] ∧
      evalSLBlock4S c2RedU3Block r0 im₀ [] = (r1, im₀, [], c2RedU3Trace) :=
    sl_step_split2 (n := 5) (r1 := r1A) (im1 := im₀) rfl rfl
      ⟨by
        unfold c2RedU3Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), by
        dsimp only [c2RedU3Block, c2RedU3Trace, List.take, evalSLBlock4S, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set, r0]; rw [hs31, hk31, hs32, hd32, hk32]⟩
      ⟨by
        unfold c2RedU3Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), by
        dsimp only [c2RedU3Block, c2RedU3Trace, List.drop, evalSLBlock4S, execMini4S, evalBinOp4,
          evalImmOp4, SRegs.get, SRegs.set, r1A]
        rw [i64_bv (-1) => 0xffffffff#32, hs33, hd33, hk33, hu3, hd34, hn5, hc12]⟩
  have hb3 := slBlock4S_exec c2_red_certs.2.2.2.2.2.1 hload hp3.1 hp3.2
  rw [show slBlockEndPc 0x08c2 c2RedU3Block = 0x08e6 from rfl] at hb3
  bind_add s41 k41 hs41 hk41 := T.hi.l4, c12
  bind_add s42 d42 hs42 hd42 := s41, n5; bind_eq k42 hk42 := k41 + d42
  bind_add s43 d43 hs43 hd43 := s42, m4; bind_eq k43 hk43 := k42 + d43
  bind_add u4 d44 hu4 hd44 := s43, m6; bind_eq c13 hc13 := k43 + d44
  bind_eq n6 hn6 := m6 ^^^ 0xffffffff#32
  let r2A : SRegs := ⟨m7, sp1, s42, T.hi.l5, k42, m5, m6, s0, u3, m3, a1, a2, n5, d42,
    m4, T.hi.l6, T.hi.l7⟩
  let r2  : SRegs := ⟨m7, sp1, u4, T.hi.l5, c13, m5, m6, s0, u3, m3, a1, a2, n6, d44,
    m4, T.hi.l6, T.hi.l7⟩
  have hp4 : SLBlock4PreS 2 c2RedU4Block r1 im₀ [] ∧
      evalSLBlock4S c2RedU4Block r1 im₀ [] = (r2, im₀, [], c2RedU4Trace) :=
    sl_step_split2 (n := 5) (r1 := r2A) (im1 := im₀) rfl rfl
      ⟨by
        unfold c2RedU4Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), by
        dsimp only [c2RedU4Block, c2RedU4Trace, List.take, evalSLBlock4S, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set, r1]; rw [hs41, hk41, hs42, hd42, hk42]⟩
      ⟨by
        unfold c2RedU4Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), by
        dsimp only [c2RedU4Block, c2RedU4Trace, List.drop, evalSLBlock4S, execMini4S, evalBinOp4,
          evalImmOp4, SRegs.get, SRegs.set, r2A]
        rw [i64_bv (-1) => 0xffffffff#32, hs43, hd43, hk43, hu4, hd44, hn6, hc13]⟩
  have hb4 := slBlock4S_exec c2_red_certs.2.2.2.2.2.2.1 hload hp4.1 hp4.2
  rw [show slBlockEndPc 0x08e6 c2RedU4Block = 0x090a from rfl] at hb4
  bind_add s51 k51 hs51 hk51 := T.hi.l5, c13
  bind_add s52 d52 hs52 hd52 := s51, n6; bind_eq k52 hk52 := k51 + d52
  bind_add s53 d53 hs53 hd53 := s52, m5; bind_eq k53 hk53 := k52 + d53
  bind_add u5 d54 hu5 hd54 := s53, m7; bind_eq c14 hc14 := k53 + d54
  bind_eq n7 hn7 := m7 ^^^ 0xffffffff#32
  let r3A : SRegs := ⟨m7, sp1, u4, s52, k52, m5, m6, s0, u3, m3, a1, a2, n6, d52,
    m4, T.hi.l6, T.hi.l7⟩
  let r3  : SRegs := ⟨m7, sp1, u4, u5, c14, m5, m6, s0, u3, m3, a1, a2, n7, d54,
    m4, T.hi.l6, T.hi.l7⟩
  have hp5 : SLBlock4PreS 2 c2RedU5Block r2 im₀ [] ∧
      evalSLBlock4S c2RedU5Block r2 im₀ [] = (r3, im₀, [], c2RedU5Trace) :=
    sl_step_split2 (n := 5) (r1 := r3A) (im1 := im₀) rfl rfl
      ⟨by
        unfold c2RedU5Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), by
        dsimp only [c2RedU5Block, c2RedU5Trace, List.take, evalSLBlock4S, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set, r2]; rw [hs51, hk51, hs52, hd52, hk52]⟩
      ⟨by
        unfold c2RedU5Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), by
        dsimp only [c2RedU5Block, c2RedU5Trace, List.drop, evalSLBlock4S, execMini4S, evalBinOp4,
          evalImmOp4, SRegs.get, SRegs.set, r3A]
        rw [i64_bv (-1) => 0xffffffff#32, hs53, hd53, hk53, hu5, hd54, hn7, hc14]⟩
  have hb5 := slBlock4S_exec c2_red_certs.2.2.2.2.2.2.2.1 hload hp5.1 hp5.2
  rw [show slBlockEndPc 0x090a c2RedU5Block = 0x092e from rfl] at hb5
  bind_add s61 k61 hs61 hk61 := T.hi.l6, c14
  bind_add s62 d62 hs62 hd62 := s61, n7; bind_eq k62 hk62 := k61 + d62
  bind_add u6 d63 hu6 hd63 := s62, m6; bind_eq c15 hc15 := k62 + d63
  bind_add s71 k71 hs71 hk71 := T.hi.l7, c15
  bind_add u7p d72 hu7p hd72 := s71, m7
  bind_eq bor hbor := if u7p.ult 1#32 then 1#32 else 0#32
  bind_eq c16p hc16p := k71 + d72
  bind_eq u7 hu7 := u7p + 0xffffffff#32
  let r4A : SRegs := ⟨m7, sp1, u4, u5, k62, m5, m6, s0, u3, m3, a1, a2, n7, d62, m4, s62, T.hi.l7⟩
  let r4B : SRegs := ⟨m7, sp1, u4, u5, c15, m5, m6, s0, u3, m3, a1, a2, n7, d63, m4, u6, T.hi.l7⟩
  let r4  : SRegs := ⟨m7, sp1, u4, u5, c16p, m5, m6, s0, u3, m3, a1, a2, n7, d72, c16p - bor,
    u6, u7⟩
  have hp67 : SLBlock4PreS 2 c2RedU67Block r3 im₀ [] ∧
      evalSLBlock4S c2RedU67Block r3 im₀ [] = (r4, im₀, [], c2RedU67Trace) :=
    sl_step_split3 (n := 5) (m := 3) (r1 := r4A) (r2 := r4B) (im1 := im₀) (im2 := im₀) rfl rfl
      ⟨by
        unfold c2RedU67Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), by
        dsimp only [c2RedU67Block, c2RedU67Trace, List.take, evalSLBlock4S, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set, r3]; rw [hs61, hk61, hs62, hd62, hk62]⟩
      ⟨by
        unfold c2RedU67Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), by
        dsimp only [c2RedU67Block, c2RedU67Trace, List.drop, List.take, evalSLBlock4S, execMini4S,
          evalBinOp4, SRegs.get, SRegs.set, r4A]; rw [hu6, hd63, hc15]⟩
      ⟨by
        unfold c2RedU67Block
        dsimp only [List.take, List.drop, SLBlock4PreS]
        repeat' (first | refine ⟨trivial, ?_⟩ | exact trivial), by
        dsimp only [c2RedU67Block, c2RedU67Trace, List.drop, evalSLBlock4S, execMini4S, evalBinOp4,
          evalImmOp4, SRegs.get, SRegs.set, r4B]
        rw [i64_bv 1 => 1#32, i64_bv (-1) => 0xffffffff#32, hs71, hk71, hu7p, hd72, hbor,
          hc16p, hu7]⟩
  have hb67 := slBlock4S_exec c2_red_certs.2.2.2.2.2.2.2.2.1 hload hp67.1 hp67.2
  rw [show slBlockEndPc 0x092e c2RedU67Block = 0x0960 from rfl] at hb67
  refine (((hb3.1.trans hb4.1).trans hb5.1).trans hb67.1).conseq (fun _ _ h => h)
    fun c' im' ⟨hc', him'⟩ => ?_
  exact ⟨r4, u3, u4, u5, u6, u7p, u7, c12, c13, c14, c15, c16p, bor, n5, n6, n7,
    hc', him', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hn5 ▸ bv32_not_toNat m5, hn6 ▸ bv32_not_toNat m6, hn7 ▸ bv32_not_toNat m7,
    acc4C_eq hs31 hk31 hs32 hd32 hk32 hs33 hd33 hk33 hu3 hd34 hc12,
    acc4C_eq hs41 hk41 hs42 hd42 hk42 hs43 hd43 hk43 hu4 hd44 hc13,
    acc4C_eq hs51 hk51 hs52 hd52 hk52 hs53 hd53 hk53 hu5 hd54 hc14,
    acc3C_eq hs61 hk61 hs62 hd62 hk62 hu6 hd63 hc15,
    acc2C_eq hs71 hk71 hu7p hd72 hc16p,
    by rw [← hu7, ← hbor]; exact bv32_seqz_dec u7p⟩

/-- Stage 3 (`0x0960 -> ret`): restores `ra, a0, sp`, writes lazy-folded `out` to `outPtr`, returns.
-/
private theorem c2RedFold_exec {r₀ : SRegs} {im₀ : Imem} {sp0 sp1 ra0 outPtr c8 : BitVec 32}
    {u : Fe8}
    (hload : coreImemLoaded 2 im₀) (hsp1Eq : sp1 = sp0 - 48#32)
    (hspOk : isCoreStackAddr 2 sp1 ∧ sp1.toNat + 48 ≤ 0x1000)
    (hout : isCoreStackAddr 2 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hc8 : c8.toNat ≤ 1) (hsp : r₀.sp = sp1)
    (ha1 : r₀.a1 = u.l0) (ha2 : r₀.a2 = u.l1) (hs0 : r₀.s0 = u.l2) (hs1 : r₀.s1 = u.l3)
    (hgp : r₀.gp = u.l4) (htp : r₀.tp = u.l5) (hx26 : r₀.x26 = u.l6) (hx27 : r₀.x27 = u.l7)
    (ha5 : r₀.a5 = c8)
    (hRaS : im₀.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = ra0)
    (hA0S : im₀.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = outPtr) :
    CoreObsIoExec 2 ((c2RedFold1Trace sp1 outPtr ++ c2RedFold2Trace outPtr) ++ [(0x09bc#32, none,
      .pure)])
      (fun c im => c = r₀.toCore (BitVec.ofNat 32 0x0960) ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra0 &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .ra = ra0 ∧ c'.regs.get .sp = sp0 ∧
        (imemReadFe8 im' outPtr).val = (u.val + c8.toNat * p256Delta) % 2 ^ 256 ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  rcases r₀ with ⟨ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, x26, x27⟩
  dsimp only at hsp ha1 ha2 hs0 hs1 hgp htp hx26 hx27 ha5
  subst sp a1 a2 s0 s1 gp tp x26 x27 a5
  let r0 : SRegs := ⟨ra, sp1, u.l4, u.l5, t0, t1, t2, u.l2, u.l3, a0, u.l0, u.l1, a3, a4,
    c8, u.l6, u.l7⟩
  have hspFit := hspOk.2; have houtFit := hout.2; have houtAl := hout.1.2.2
  have hSpIdx := fun k (hk : k < 12) => sp_idx_k hspOk k hk
  have hSpDiv := fun k (hk : k < 12) => sp_div_k hspOk k hk
  have hOutIdx : ∀ k < 8, (outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
      BitVec.ofNat 10 (outPtr.toNat / 4 + k) := fun k hk => by
    rw [sgFg_idx_eq houtAl (by omega), bv32_add_const_toNat (by omega)]; congr 1; omega
  have hOutIdx0 : outPtr.extractLsb' 2 10 = BitVec.ofNat 10 (outPtr.toNat / 4) := by
    simpa only [Nat.mul_zero, BitVec.add_zero, Nat.add_zero] using hOutIdx 0 (by decide)
  have hspBack : sp1 + 48#32 = sp0 := hsp1Eq ▸ BitVec.sub_add_cancel sp0 48#32
  have hRaR : im₀.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 8)) = ra0 :=
    hSpDiv 8 (by decide) ▸ hRaS
  have hA0R : im₀.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + 9)) = outPtr :=
    hSpDiv 9 (by decide) ▸ hA0S
  bind_add o0 c0 ho0 hc0 := u.l0, c8
  bind_add o1 c1 ho1 hc1 := u.l1, c0
  bind_add o2 c2 ho2 hc2 := u.l2, c1
  bind_eq d3 hd3 := c8 - c2
  bind_sub o3 b3 ho3 hb3 := u.l3, d3
  bind_sub o4 b4 ho4 hb4 := u.l4, b3
  bind_sub o5 b5 ho5 hb5 := u.l5, b4
  bind_eq d6 hd6 := b5 + c8
  bind_sub o6 b6 ho6 hb6 := u.l6, d6
  bind_eq d7 hd7 := c8 - b6
  bind_eq o7 ho7 := u.l7 + d7
  let imA := (im₀.writeWord (BitVec.ofNat 10 (outPtr.toNat / 4)) o0).writeWord
    (BitVec.ofNat 10 (outPtr.toNat / 4 + 1)) o1
  let im1 := (imA.writeWord (BitVec.ofNat 10 (outPtr.toNat / 4 + 2)) o2).writeWord
    (BitVec.ofNat 10 (outPtr.toNat / 4 + 3)) o3
  let r1A : SRegs := ⟨ra0, sp0, u.l4, u.l5, t0, t1, t2, u.l2, u.l3, outPtr, o0, o1, a3, c1,
    c8, u.l6, u.l7⟩
  let r1  : SRegs := ⟨ra0, sp0, u.l4, u.l5, t0, t1, t2, o2, o3, outPtr, o0, o1, b3, d3,
    c8, u.l6, u.l7⟩
  have hp1 : SLBlock4PreS 2 c2RedFold1Block r0 im₀ [] ∧
      evalSLBlock4S c2RedFold1Block r0 im₀ [] = (r1, im1, [], c2RedFold1Trace sp1 outPtr) :=
    sl_step_split2 (n := 9) rfl rfl
      ⟨by dsimp only [c2RedFold1Block, List.take, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4,
            evalImmOp4, SRegs.get, SRegs.set, r0]
          rw [i64_bv 0 => 0#32, i64_bv 4 => 4#32, i64_bv 32 => 32#32, i64_bv 36 => 36#32,
            BitVec.add_zero, hSpIdx 9 (by decide), hA0R]
          exact ⟨isLocalWordAddr_off hspOk.1.2 (k := 8) (by omega),
            isLocalWordAddr_off hspOk.1.2 (k := 9) (by omega), trivial, trivial, trivial, hout.1,
            trivial, trivial, isCoreStackAddr_off hout.1 (k := 1) (by omega), trivial⟩,
       by dsimp only [c2RedFold1Block, c2RedFold1Trace, List.take, evalSLBlock4S, execMini4S,
            evalBinOp4, evalImmOp4, SRegs.get, SRegs.set, r0]
          rw [i64_bv 0 => 0#32, i64_bv 4 => 4#32, i64_bv 32 => 32#32, i64_bv 36 => 36#32,
            i64_bv 48 => 48#32, BitVec.add_zero, hSpIdx 8 (by decide), hSpIdx 9 (by decide),
            hRaR, hA0R, hspBack, hOutIdx0, hOutIdx 1 (by decide), ho0, hc0, ho1, hc1]⟩
      ⟨by dsimp only [c2RedFold1Block, List.drop, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4,
            SRegs.get, SRegs.set, r1A]
          rw [i64_bv 8 => 8#32, i64_bv 12 => 12#32]
          exact ⟨trivial, trivial, isCoreStackAddr_off hout.1 (k := 2) (by omega),
            trivial, trivial, trivial, isCoreStackAddr_off hout.1 (k := 3) (by omega), trivial⟩,
       by dsimp only [c2RedFold1Block, c2RedFold1Trace, List.drop, evalSLBlock4S, execMini4S,
            evalBinOp4, SRegs.get, SRegs.set, r1A]
          rw [i64_bv 8 => 8#32, i64_bv 12 => 12#32, hOutIdx 2 (by decide), hOutIdx 3 (by decide),
            ho2, hc2, hd3, hb3, ho3]⟩
  have hb1 := slBlock4S_exec c2_red_certs.2.2.2.2.2.2.2.2.2.1 hload hp1.1 hp1.2
  rw [show slBlockEndPc 0x0960 c2RedFold1Block = 0x098c from rfl] at hb1
  let imB := (im1.writeWord (BitVec.ofNat 10 (outPtr.toNat / 4 + 4)) o4).writeWord
    (BitVec.ofNat 10 (outPtr.toNat / 4 + 5)) o5
  let im2 := (imB.writeWord (BitVec.ofNat 10 (outPtr.toNat / 4 + 6)) o6).writeWord
    (BitVec.ofNat 10 (outPtr.toNat / 4 + 7)) o7
  let r2A : SRegs := ⟨ra0, sp0, u.l4, u.l5, t0, t1, t2, o2, o3, outPtr, o0, o1, b5, o5,
    c8, u.l6, u.l7⟩
  let r2  : SRegs := ⟨ra0, sp0, u.l4, u.l5, t0, t1, t2, o2, o3, outPtr, o0, o1, b6, o6,
    d7, u.l6, o7⟩
  have hp2 : SLBlock4PreS 2 c2RedFold2Block r1 im1 [] ∧
      evalSLBlock4S c2RedFold2Block r1 im1 [] = (r2, im2, [], c2RedFold2Trace outPtr) :=
    sl_step_split2 (n := 6) rfl rfl
      ⟨by dsimp only [c2RedFold2Block, List.take, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4,
            SRegs.get, SRegs.set, r1]
          rw [i64_bv 16 => 16#32, i64_bv 20 => 20#32]
          exact ⟨trivial, trivial, isCoreStackAddr_off hout.1 (k := 4) (by omega),
            trivial, trivial, isCoreStackAddr_off hout.1 (k := 5) (by omega), trivial⟩,
       by dsimp only [c2RedFold2Block, c2RedFold2Trace, List.take, evalSLBlock4S, execMini4S,
            evalBinOp4, SRegs.get, SRegs.set, r1]
          rw [i64_bv 16 => 16#32, i64_bv 20 => 20#32, hOutIdx 4 (by decide), hOutIdx 5 (by decide),
            ho4, hb4, ho5, hb5]⟩
      ⟨by dsimp only [c2RedFold2Block, List.drop, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4,
            SRegs.get, SRegs.set, r2A]
          rw [i64_bv 24 => 24#32, i64_bv 28 => 28#32]
          exact ⟨trivial, trivial, trivial, isCoreStackAddr_off hout.1 (k := 6) (by omega),
            trivial, trivial, isCoreStackAddr_off hout.1 (k := 7) (by omega), trivial⟩,
       by dsimp only [c2RedFold2Block, c2RedFold2Trace, List.drop, evalSLBlock4S, execMini4S,
            evalBinOp4, SRegs.get, SRegs.set, r2A]
          rw [i64_bv 24 => 24#32, i64_bv 28 => 28#32, hOutIdx 6 (by decide), hOutIdx 7 (by decide),
            hd6, ho6, hb6, hd7, ho7]⟩
  have hb2 := slBlock4S_exec c2_red_certs.2.2.2.2.2.2.2.2.2.2.1 hb1.2 hp2.1 hp2.2
  rw [show slBlockEndPc 0x098c c2RedFold2Block = 0x09bc from rfl] at hb2
  have hRet := retS_exec (cid := 2) (pc := 0x09bc) (sz := 4)
    c2_red_certs.2.2.2.2.2.2.2.2.2.2.2 r2 im2 hb2.2
  refine ((hb1.1.trans hb2.1).trans hRet).conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
  rw [hc', him', c2_readFe8_write8 houtFit houtAl]
  exact ⟨hb2.2, rfl, rfl, rfl, rfl, rfl, rfl,
    c2LazyFold_arith hc8 ho0 hc0 ho1 hc1 ho2 hc2 hd3 hb3 ho3 ho4 hb4 ho5 hb5 hd6 ho6 hb6 hd7 ho7,
    c2_agreeOutside_write8 (by omega) o0 o1 o2 o3 o4 o5 o6 o7⟩

/-! ## 5. End-to-End Core 2 `fe_sqr` Theorem (`feSqr_c2_exec`) -/

/-- Complete certified execution of Core 2 inline `fe_sqr` (`0x038c .. 0x09bc`). -/
theorem feSqr_c2_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 outPtr inPtr ra : BitVec 32}
    (hload : coreImemLoaded 2 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x038c#32)
    (hspReg : c₀.regs.get .sp = sp0) (ha0 : c₀.regs.get .a0 = outPtr)
    (ha1 : c₀.regs.get .a1 = inPtr) (hra : c₀.regs.get .ra = ra)
    (hspGe : 48 ≤ sp0.toNat) (hspLe : sp0.toNat ≤ 0x1000)
    (hsp1 : isCoreStackAddr 2 (sp0 - 48#32))
    (hout : isCoreStackAddr 2 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hinLoc : isLocalWordAddr inPtr ∧ inPtr.toNat + 32 ≤ 0x1000) :
    let x := imemReadFe8 im₀ inPtr
    CoreObsIoExec 2 (feSqrC2Trace sp0 outPtr inPtr)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .ra = ra ∧ c'.regs.get .sp = sp0 ∧
        (imemReadFe8 im' outPtr).val = montRed8LazyVal (x.val * x.val) ∧
        (imemReadFe8 im' outPtr).val % p256 = montMul x.val x.val ∧
        (∀ w : Nat, w < 1024 →
          (w < (sp0 - 48#32).toNat / 4 ∨ (sp0 - 48#32).toNat / 4 + 12 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) := by
  dsimp only
  obtain ⟨sp1, hsp1Eq⟩ : ∃ v, v = sp0 - 48#32 := ⟨_, rfl⟩
  rw [← hsp1Eq] at hsp1 ⊢
  have hsp1ToNat : sp1.toNat = sp0.toNat - 48 := by
    rw [hsp1Eq, BitVec.toNat_sub, show (48#32 : BitVec 32).toNat = 48 from rfl]; omega
  have hspOk : isCoreStackAddr 2 sp1 ∧ sp1.toNat + 48 ≤ 0x1000 := ⟨hsp1, by omega⟩
  let x := imemReadFe8 im₀ inPtr
  obtain ⟨T, hTeq⟩ : ∃ v, v = combaSqr16 x := ⟨_, rfl⟩
  have ⟨hTval, hTle⟩ : T.val = x.val * x.val ∧ T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) :=
    hTeq ▸ combaSqr16_val x
  have hS1 := feSqrC2_comba_exec hload hnt hnp hpc hspReg ha0 ha1 hra hspGe hspLe
    (hsp1Eq ▸ hsp1) hinLoc
  dsimp only at hS1
  rw [← hsp1Eq, ← hTeq] at hS1
  have hRed : CoreObsIoExec 2 (c2SqrRedTrace sp1 outPtr)
      (fun c' im' =>
        ∃ r' : SRegs, c' = r'.toCore (BitVec.ofNat 32 0x07ac) ∧ coreImemLoaded 2 im' ∧
          r'.sp = sp1 ∧
          r'.a1 = T.hi.l0 ∧ r'.a2 = T.hi.l1 ∧ r'.s0 = T.hi.l2 ∧ r'.s1 = T.hi.l3 ∧
          r'.gp = T.hi.l4 ∧ r'.tp = T.hi.l5 ∧ r'.x26 = T.hi.l6 ∧ r'.x27 = T.hi.l7 ∧
          imemReadFe8 im' sp1 = T.lo ∧
          im'.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = ra ∧
          im'.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = outPtr ∧
          imemAgreeOutside im₀ im' (sp1.toNat / 4) (sp1.toNat / 4 + 12))
      (fun c' im' =>
        coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .ra = ra ∧ c'.regs.get .sp = sp0 ∧
        (imemReadFe8 im' outPtr).val = montRed8LazyVal (x.val * x.val) ∧
        (imemReadFe8 im' outPtr).val % p256 = montMul x.val x.val ∧
        (∀ w : Nat, w < 1024 →
          (w < sp1.toNat / 4 ∨ sp1.toNat / 4 + 12 ≤ w) →
          (w < outPtr.toNat / 4 ∨ outPtr.toNat / 4 + 8 ≤ w) →
          im'.readWord (BitVec.ofNat 10 w) = im₀.readWord (BitVec.ofNat 10 w))) :=
    coreObsIoExec_pointwise fun _ im1 h1 => by
      rcases h1 with ⟨r1, rfl, hL1, hsp1R, ha1R, ha2R, hs0R, hs1R, hgpR, htpR, hx26R, hx27R,
        hlo1, hRa1, hA01, hAgr1⟩
      refine (c2RedLo_exec hL1 hspOk hsp1R hlo1 hRa1 hA01).trans
        (coreObsIoExec_pointwise fun _ im2 h2 => by
          rcases h2 with ⟨r2, m3, m4, m5, m6, m7, c4, c5, c6, c7, c8in, n1, rfl, hL2, hsp2,
            ha1_2, ha2_2, hs0_2, hs1_2, hgp_2, htp_2, hx26_2, hx27_2, ht1_2, ha0_2, ha5_2,
            ht2_2, hra_2, ht0_2, ha4_2, hm3_2, hm4_2, hm5_2, hRa2, hA02, hAgr2,
            hL3, hL4, hL5, hL6, hL7, hn1⟩
          refine (c2RedMid_exec hL2 hspOk hsp2 (ha1_2.trans ha1R) (ha2_2.trans ha2R)
            (hs0_2.trans hs0R) ht1_2 ha0_2 ha5_2 ht2_2 hra_2 ht0_2 ha4_2
            hm3_2 hm4_2 hm5_2).trans (coreObsIoExec_pointwise fun _ im3 h3 => by
              rcases h3 with ⟨r3, u0, u1, u2, c9, c10, c11, n2, n3, n4, rfl, rfl, hsp3,
                ha1_3, ha2_3, hs0_3, hs1_3, hgp_3, htp_3, hx26_3, hx27_3, ha0_3, ha5_3,
                ht1_3, ht2_3, hra_3, ht0_3, ha3_3, hn2, hn3, hn4, hL8, hL9, hL10⟩
              refine (c2RedHi_exec hL2 hsp3 (hs1_3.trans (hs1_2.trans hs1R))
                (hgp_3.trans (hgp_2.trans hgpR)) (htp_3.trans (htp_2.trans htpR))
                (hx26_3.trans (hx26_2.trans hx26R)) (hx27_3.trans (hx27_2.trans hx27R))
                ha0_3 ha5_3 ht1_3 ht2_3 hra_3 ht0_3 ha3_3).trans
                (coreObsIoExec_pointwise fun _ im4 h4 => by
                  rcases h4 with ⟨r4, u3, u4, u5, u6, u7p, u7, c12, c13, c14, c15, c16p, bor,
                    n5, n6, n7, rfl, rfl, hsp4, ha1_4, ha2_4, hs0_4, hs1_4, hgp_4, htp_4,
                    hx26_4, hx27_4, ha5_4, hn5, hn6, hn7, hL11, hL12, hL13, hL14, hL15, hu7⟩
                  have ⟨hpos, hc8le, hid⟩ := c2MontRed8_arith hL3 hL4 hL5 hL6 hL7 hn1 hn2 hn3 hn4
                    hn5 hn6 hn7 hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15 hu7 hTle
                  have hc8n := bv32_sub_toNat_le hpos
                  let uFe : Fe8 := ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
                  let mFe : Fe8 := ⟨T.lo.l0, T.lo.l1, T.lo.l2, m3, m4, m5, m6, m7⟩
                  refine (c2RedFold_exec (u := uFe) hL2 hsp1Eq hspOk hout (hc8n.symm ▸ hc8le) hsp4
                    (ha1_4.trans ha1_3) (ha2_4.trans ha2_3) (hs0_4.trans hs0_3)
                    hs1_4 hgp_4 htp_4 hx26_4 hx27_4 ha5_4 hRa2 hA02).conseq
                    (fun _ _ h => h) fun c' im' h5 => by
                      rcases h5 with ⟨hL', hnt', hnp', hpc', ha0', hra', hsp', houtVal, hAgrOut⟩
                      rw [hc8n] at houtVal
                      have hAgr12 := imemAgreeOutside_trans hAgr1
                        (imemAgreeOutside_mono hAgr2 (Nat.le_refl _)
                          (Nat.add_le_add_left (by decide) _))
                      exact ⟨hL', hnt', hnp', hpc', ha0', hra', hsp',
                        hTval ▸ montRed8LazyVal_eq mFe.val_lt uFe.val_lt hid houtVal,
                        c2MontRed8_mod_eq (x := x) (T := T) (u := uFe)
                          (out := imemReadFe8 im' outPtr) (M := mFe.val)
                          (c8 := c16p.toNat - bor.toNat)
                          hTval hTle mFe.val_lt hc8le hid houtVal,
                        fun w hw1024 hwSp hwOut =>
                          (hAgrOut w hw1024 hwOut).trans (hAgr12 w hw1024 hwSp)⟩)))
  have htr : c2SqrCombaTrace sp0 inPtr ++ c2SqrRedTrace sp1 outPtr =
      feSqrC2Trace sp0 outPtr inPtr := by rw [feSqrC2Trace, ← hsp1Eq]
  rw [← htr]; exact hS1.trans hRed

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
