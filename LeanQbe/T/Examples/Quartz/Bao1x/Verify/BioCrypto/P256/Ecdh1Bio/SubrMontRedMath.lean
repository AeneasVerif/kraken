/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrFeMulPass
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# 1-Core P-256 ECDH: Montgomery Reduction Carry Math & ALU Evaluators

Public carry/reduction arithmetic (`montRedFifo_arith`), per-block ALU evaluators
(`montLo_m4/m6/m7_eval`, `montHi4/3/6_eval`, `montTail_eval`), public `(pcs, obs)` trace
builders, and the generic `ecdhRun_aluBlock_at` stepper for `.Lmont_red8_fifo_lazy`
(`0x518..0x6e4`), `fe_mul` (`0x3c2`), and `to_mont` (`0x3b8`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. 32-Bit Carry Arithmetic & Montgomery Reduction Identity -/

theorem bv32_add_sltu_left (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (cond ((a + b).ult a) 1#32 0#32).toNat = a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_add]
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · have hlt : ((a + b).ult a) = false := by
      simp only [BitVec.ult, BitVec.toNat_add, decide_eq_false_iff_not]
      omega
    rw [hlt]
    simp only [Bool.cond_false, BitVec.toNat_ofNat]
    omega
  · have hlt : ((a + b).ult a) = true := by
      simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
      omega
    rw [hlt]
    simp only [Bool.cond_true, BitVec.toNat_ofNat]
    omega

theorem bv32_add_sltu_right (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (cond ((a + b).ult b) 1#32 0#32).toNat = a.toNat + b.toNat := by
  have h := bv32_add_sltu_left b a
  rw [BitVec.add_comm] at h
  omega

theorem bv32_sub_not_sltu (a b : BitVec 32) :
    (a - b).toNat + b.toNat + 2 ^ 32 * ((cond (a.ult b) 1#32 0#32) ^^^ 1#32).toNat =
      a.toNat + 2 ^ 32 := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · have hlt : a.ult b = true := by simp only [BitVec.ult, decide_eq_true_eq]; exact h
    rw [hlt]
    have h0 : ((1#32 : BitVec 32) ^^^ 1#32).toNat = 0 := by decide
    rw [Bool.cond_true, h0]
    omega
  · have hlt : a.ult b = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; exact h
    rw [hlt]
    have h1 : ((0#32 : BitVec 32) ^^^ 1#32).toNat = 1 := by decide
    rw [Bool.cond_false, h1]
    omega

theorem bv32_not_toNat (x : BitVec 32) :
    (x ^^^ (-1#32)).toNat + x.toNat + 1 = 2 ^ 32 := by
  have hx := x.isLt
  have h : x ^^^ (-1#32) = ~~~x := by
    have h1 : (-1#32 : BitVec 32) = BitVec.allOnes 32 := by decide
    rw [h1, BitVec.xor_allOnes]
  rw [h, BitVec.toNat_not]
  omega

theorem bv32_seqz_sub1 (x : BitVec 32) :
    (x + (-1#32)).toNat + 1 = x.toNat + 2 ^ 32 * (cond (x.ult 1#32) 1#32 0#32).toNat := by
  have hx := x.isLt
  by_cases h : x.toNat = 0
  · have h0 : x = 0#32 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst h0
    decide
  · have hlt : x.ult 1#32 = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
      omega
    rw [hlt, Bool.cond_false, BitVec.toNat_add]
    simp only [BitVec.toNat_neg, BitVec.toNat_ofNat]
    omega

private theorem p256_add_224_1' : p256 + 2 ^ 224 + 1 = 2 ^ 256 + 2 ^ 192 + 2 ^ 96 := by
  unfold p256
  decide

theorem montRedFifo_arith {T : Fe16}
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
      T.hi.l0.toNat + c8in.toNat + n1.toNat + m5.toNat + T.lo.l2.toNat + T.lo.l0.toNat)
    (hL9 : u1.toNat + 2 ^ 32 * c10.toNat =
      T.hi.l1.toNat + c9.toNat + n2.toNat + m6.toNat + m3.toNat + T.lo.l1.toNat)
    (hL10 : u2.toNat + 2 ^ 32 * c11.toNat =
      T.hi.l2.toNat + c10.toNat + n3.toNat + m7.toNat + m4.toNat + T.lo.l2.toNat)
    (hL11 : u3.toNat + 2 ^ 32 * c12.toNat =
      T.hi.l3.toNat + c11.toNat + n4.toNat + m5.toNat + m3.toNat)
    (hL12 : u4.toNat + 2 ^ 32 * c13.toNat =
      T.hi.l4.toNat + c12.toNat + n5.toNat + m6.toNat + m4.toNat)
    (hL13 : u5.toNat + 2 ^ 32 * c14.toNat =
      T.hi.l5.toNat + c13.toNat + n6.toNat + m7.toNat + m5.toNat)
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
      simpa only [Nat.mul_add, Nat.mul_one] using congrArg (mFe.val * ·) p256_add_224_1'
    have hme : mFe.val = T.lo.l0.toNat + 2 ^ 32 * T.lo.l1.toNat + 2 ^ 64 * T.lo.l2.toNat +
        2 ^ 96 * m3.toNat + 2 ^ 128 * m4.toNat + 2 ^ 160 * m5.toNat +
        2 ^ 192 * m6.toNat + 2 ^ 224 * m7.toNat := rfl
    have hTe : T.val = T.lo.val + 2 ^ 256 * T.hi.val := rfl
    clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15
      hu7 hTle hhiA hhiB
    omega
  have hmlt := mFe.val_lt
  have hplt : p256 < 2 ^ 256 := by unfold p256; decide
  have hmpLt : mFe.val * p256 ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsumLt : T.val + mFe.val * p256 < 2 * 2 ^ 512 := by omega
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15
    hu7 hTle hmpLt hmlt hplt
  have hUlt := uFe.val_lt
  have hpos : bor.toNat ≤ c16p.toNat := by
    by_cases hlt : c16p.toNat < bor.toNat
    · have : 2 ^ 512 * (c16p.toNat + 1) ≤ 2 ^ 512 * bor.toNat := Nat.mul_le_mul_left _ hlt
      omega
    · omega
  exact ⟨hpos, by omega, by
    change T.val + mFe.val * p256 = 2 ^ 256 * (uFe.val + (c16p.toNat - bor.toNat) * 2 ^ 256)
    omega⟩

theorem montRed_lazyFold_mod {a b out uFe mFe : Fe8} {k : Nat}
    (hk : k ≤ 1) (hout : out.val = (uFe.val + k * p256Delta) % 2 ^ 256)
    (hred : a.val * b.val + mFe.val * p256 = 2 ^ 256 * (uFe.val + k * 2 ^ 256)) :
    out.val % p256 = montMul a.val b.val := by
  have hfold : out.val % p256 = (uFe.val + k * 2 ^ 256) % p256 := by
    have hdelta : p256 + p256Delta = 2 ^ 256 := by unfold p256 p256Delta; decide
    have hult := uFe.val_lt
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hult] at hout
      rw [hout, Nat.zero_mul, Nat.add_zero]
    · by_cases hlt : uFe.val + 1 * p256Delta < 2 ^ 256
      · rw [hout, Nat.mod_eq_of_lt hlt]
        have h1 : uFe.val + 1 * 2 ^ 256 = (uFe.val + 1 * p256Delta) + 1 * p256 := by
          rw [← hdelta]; omega
        rw [h1, Nat.add_mul_mod_self_right]
      · exfalso
        have haLt := a.val_lt
        have hbLt := b.val_lt
        have hmLt := mFe.val_lt
        have hab : a.val * b.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hmp : mFe.val * p256 ≤ (2 ^ 256 - 1) * p256 := Nat.mul_le_mul_right _ (by omega)
        have hsum : 2 ^ 256 * (uFe.val + 1 * 2 ^ 256) < 2 ^ 256 * (2 ^ 256 + p256) := by
          have h1 : (2 ^ 256 - 1) * (2 ^ 256 - 1) + (2 ^ 256 - 1) * p256 <
              2 ^ 256 * (2 ^ 256 + p256) := by
            have hB : 1 < (2 ^ 256 : Nat) := by omega
            generalize (2 ^ 256 : Nat) = B at hB ⊢
            rw [← Nat.mul_add]
            exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
              (Nat.mul_le_mul_right _ (by omega))
          exact Nat.lt_of_le_of_lt (by rw [← hred]; exact Nat.add_le_add hab hmp) h1
        have hup : uFe.val + 1 * 2 ^ 256 < 2 ^ 256 + p256 := Nat.lt_of_mul_lt_mul_left hsum
        omega
  rw [hfold]
  have hmod2 : (2 ^ 256 * (uFe.val + k * 2 ^ 256)) % p256 = (a.val * b.val) % p256 := by
    rw [← hred, Nat.add_mul_mod_self_right]
  have hinv : (2 ^ 256 * p256RInv) % p256 = 1 := by decide
  unfold montMul FiatCrypto.P256.P256AddSubMath.p256MontMul
  have h1 : ((2 ^ 256 * (uFe.val + k * 2 ^ 256)) * p256RInv) % p256 =
      ((a.val * b.val) * p256RInv) % p256 := by
    rw [Nat.mul_mod, hmod2, ← Nat.mul_mod]
  have h2 : (2 ^ 256 * (uFe.val + k * 2 ^ 256)) * p256RInv =
      (uFe.val + k * 2 ^ 256) * (2 ^ 256 * p256RInv) := by grind
  rw [h2, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod] at h1
  exact h1

/-! ## 2. Exact ALU Block Evaluators for `.Lmont_red8_fifo_lazy` -/

theorem montLo_m4_eval (rf : RegFile 32) (rDst rSrc : Reg)
    (h1 : rDst ≠ .x0) (h2 : rDst ≠ .a4) (h3 : rDst ≠ .t0) (h4 : rDst ≠ rSrc)
    (h5 : rSrc ≠ .a4) (h6 : rSrc ≠ .t0) (y : BitVec 32)
    (hd : rf.get rDst = rf.get rSrc + y) :
    let ops : List (Nat × Operation) :=
      [(4, .SLTU .a4 rDst rSrc), (4, .ADD rDst rDst .t0),
       (4, .SLTU .t0 rDst .t0), (4, .ADD .t0 .t0 .a4)]
    let rf' := evalAluOps rf ops
    (rf'.get rDst).toNat + 2 ^ 32 * (rf'.get .t0).toNat =
      y.toNat + (rf.get rSrc).toNat + (rf.get .t0).toNat ∧
    (∀ r, r ≠ rDst → r ≠ .a4 → r ≠ .t0 → rf'.get r = rf.get r) := by
  dsimp only [evalAluOps, evalAluOp32]
  let c1 : BitVec 32 := cond ((rf.get rSrc + y).ult (rf.get rSrc)) 1#32 0#32
  let s1 : BitVec 32 := rf.get rSrc + y
  let s2 : BitVec 32 := s1 + rf.get .t0
  let c2 : BitVec 32 := cond (s2.ult (rf.get .t0)) 1#32 0#32
  let r1 := rf.set .a4 c1
  let r2 := r1.set rDst s2
  let r3 := r2.set .t0 c2
  let r4 := r3.set .t0 (c2 + c1)
  have hr1 : rf.set .a4 (cond ((rf.get rDst).ult (rf.get rSrc)) 1#32 0#32) = r1 := by
    dsimp only [r1, c1]; rw [hd]
  rw [hr1]
  have he1 : r1.set rDst (r1.get rDst + r1.get .t0) = r2 := by
    dsimp only [r2, r1, s2, s1]
    rw [RegFile.get_set_of_ne _ h2.symm, RegFile.get_set_of_ne _ (by decide), hd]
  have he2 : r2.set .t0 (cond ((r2.get rDst).ult (r2.get .t0)) 1#32 0#32) = r3 := by
    dsimp only [r3, r2, r1, c2]
    rw [RegFile.get_set_same _ h1, RegFile.get_set_of_ne _ h3,
      RegFile.get_set_of_ne _ (by decide)]
  have he3 : r3.set .t0 (r3.get .t0 + r3.get .a4) = r4 := by
    dsimp only [r4, r3, r2, r1]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ h2, RegFile.get_set_same _ (by decide)]
  rw [he1, he2, he3]
  have _ := And.intro h4 (And.intro h5 h6)
  refine ⟨?_, fun r hr1' hr2' hr3' => ?_⟩
  · have hd' : r4.get rDst = s2 := by
      dsimp only [r4, r3, r2]
      rw [RegFile.get_set_of_ne _ h3.symm, RegFile.get_set_of_ne _ h3.symm,
        RegFile.get_set_same _ h1]
    have ht' : r4.get .t0 = c2 + c1 := RegFile.get_set_same _ (by decide) _
    rw [hd', ht']
    have hA := bv32_add_sltu_left (rf.get rSrc) y
    have hB := bv32_add_sltu_right s1 (rf.get .t0)
    have hc1 : c1.toNat ≤ 1 := by
      dsimp only [c1]; cases ((rf.get rSrc + y).ult (rf.get rSrc)) <;> decide
    have hc2 : c2.toNat ≤ 1 := by dsimp only [c2]; cases (s2.ult (rf.get .t0)) <;> decide
    have hadd : (c2 + c1).toNat = c2.toNat + c1.toNat := by rw [BitVec.toNat_add]; omega
    rw [hadd]
    dsimp only [s1, s2, c1, c2] at *
    omega
  · dsimp only [r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ hr3'.symm, RegFile.get_set_of_ne _ hr3'.symm,
      RegFile.get_set_of_ne _ hr1'.symm, RegFile.get_set_of_ne _ hr2'.symm]

theorem montLo_m6_eval (rf : RegFile 32) (y : BitVec 32)
    (ha1 : rf.get .a1 = rf.get .tp + y) :
    let ops : List (Nat × Operation) :=
      [(4, .SLTU .a4 .a1 .tp), (4, .ADD .a1 .a1 .s0), (4, .SLTU .a5 .a1 .s0),
       (2, .ADD .a4 .a4 .a5), (2, .ADD .a1 .a1 .t0), (4, .SLTU .t0 .a1 .t0),
       (4, .ADD .t0 .t0 .a4)]
    let rf' := evalAluOps rf ops
    (rf'.get .a1).toNat + 2 ^ 32 * (rf'.get .t0).toNat =
      y.toNat + (rf.get .tp).toNat + (rf.get .s0).toNat + (rf.get .t0).toNat ∧
    (∀ r, r ≠ .a1 → r ≠ .a4 → r ≠ .a5 → r ≠ .t0 → rf'.get r = rf.get r) := by
  dsimp only [evalAluOps, evalAluOp32]
  let tpv := rf.get .tp
  let s0v := rf.get .s0
  let t0v := rf.get .t0
  let s1 := tpv + y
  let c1 := cond (s1.ult tpv) 1#32 0#32
  let s2 := s1 + s0v
  let c2 := cond (s2.ult s0v) 1#32 0#32
  let s3 := s2 + t0v
  let c3 := cond (s3.ult t0v) 1#32 0#32
  let f7 :=
    ((((((rf.set .a4 c1).set .a1 s2).set .a5 c2).set .a4 (c1 + c2)).set .a1 s3).set .t0 c3).set .t0
    (c3 + (c1 + c2))
  have hstep :
      ((((((rf.set .a4 (cond ((rf.get .a1).ult (rf.get .tp)) 1#32 0#32))
        |> fun r => r.set .a1 (r.get .a1 + r.get .s0))
        |> fun r => r.set .a5 (cond ((r.get .a1).ult (r.get .s0)) 1#32 0#32))
        |> fun r => r.set .a4 (r.get .a4 + r.get .a5))
        |> fun r => r.set .a1 (r.get .a1 + r.get .t0))
        |> fun r => r.set .t0 (cond ((r.get .a1).ult (r.get .t0)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4) = f7 := by
    dsimp only [f7, s1, s2, s3, c1, c2, c3, tpv, s0v, t0v]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, ha1]
  change ((((rf.set .a4 (cond ((rf.get .a1).ult (rf.get .tp)) 1#32 0#32))
        |> fun r => r.set .a1 (r.get .a1 + r.get .s0))
        |> fun r => r.set .a5 (cond ((r.get .a1).ult (r.get .s0)) 1#32 0#32))
        |> fun r => r.set .a4 (r.get .a4 + r.get .a5)
        |> fun r => r.set .a1 (r.get .a1 + r.get .t0)
        |> fun r => r.set .t0 (cond ((r.get .a1).ult (r.get .t0)) 1#32 0#32)
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4)) |> fun rf' => _
  rw [hstep]
  dsimp only
  have h1 := bv32_add_sltu_left tpv y
  have h2 := bv32_add_sltu_right s1 s0v
  have h3 := bv32_add_sltu_right s2 t0v
  have hc1 : c1.toNat ≤ 1 := by dsimp only [c1]; cases (s1.ult tpv) <;> decide
  have hc2 : c2.toNat ≤ 1 := by dsimp only [c2]; cases (s2.ult s0v) <;> decide
  have hc3 : c3.toNat ≤ 1 := by dsimp only [c3]; cases (s3.ult t0v) <;> decide
  refine ⟨?_, fun r hr1 hr4 hr5 hrT => ?_⟩
  · have ha1' : f7.get .a1 = s3 := by
      dsimp only [f7]
      simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]
    have ht0' : f7.get .t0 = c3 + (c1 + c2) := RegFile.get_set_same _ (by decide) _
    rw [ha1', ht0']
    have hcs : (c3 + (c1 + c2)).toNat = c3.toNat + c1.toNat + c2.toNat := by
      simp only [BitVec.toNat_add]; omega
    rw [hcs]
    dsimp only [s1, s2, s3, c1, c2, c3, tpv, s0v, t0v] at *
    omega
  · dsimp only [f7]
    simp only [RegFile.get_set_of_ne _ hr1.symm, RegFile.get_set_of_ne _ hr4.symm,
      RegFile.get_set_of_ne _ hr5.symm, RegFile.get_set_of_ne _ hrT.symm]

theorem montLo_m7_eval (rf : RegFile 32) :
    let ops1 : List (Nat × Operation) :=
      [(2, .ADDI .x0 .x0 (.int64 0)), (4, .SUB .a2 .a3 .s0), (4, .SLTU .a5 .a3 .s0),
       (4, .XORI .a5 .a5 (.int64 1)), (4, .ADD .a2 .a2 .x26), (4, .SLTU .a4 .a2 .x26),
       (2, .ADD .a5 .a5 .a4)]
    let ops2 : List (Nat × Operation) :=
      [(2, .ADD .a2 .a2 .s1), (4, .SLTU .a4 .a2 .s1), (2, .ADD .a5 .a5 .a4),
       (2, .ADD .a2 .a2 .t0), (4, .SLTU .t0 .a2 .t0), (4, .ADD .t0 .t0 .a5),
       (4, .XORI .a5 .s1 (.int64 (-1)))]
    let rf' := evalAluOps (evalAluOps rf ops1) ops2
    (rf'.get .a2).toNat + (rf.get .s0).toNat + 2 ^ 32 * (rf'.get .t0).toNat =
      (rf.get .a3).toNat + 2 ^ 32 + (rf.get .x26).toNat + (rf.get .s1).toNat +
        (rf.get .t0).toNat ∧
    (rf'.get .a5).toNat + (rf.get .s1).toNat + 1 = 2 ^ 32 ∧
    (∀ r, r ≠ .a2 → r ≠ .a4 → r ≠ .a5 → r ≠ .t0 → rf'.get r = rf.get r) := by
  dsimp only [evalAluOps, evalAluOp32]
  let a3v := rf.get .a3
  let s0v := rf.get .s0
  let s1v := rf.get .s1
  let x26v := rf.get .x26
  let t0v := rf.get .t0
  let d0 := a3v - s0v
  let c0 := (cond (a3v.ult s0v) 1#32 0#32) ^^^ 1#32
  let d1 := d0 + x26v
  let c1 := cond (d1.ult x26v) 1#32 0#32
  let d2 := d1 + s1v
  let c2 := cond (d2.ult s1v) 1#32 0#32
  let d3 := d2 + t0v
  let c3 := cond (d3.ult t0v) 1#32 0#32
  let f6 := (((((rf.set .a2 d0).set .a5 (cond (a3v.ult s0v) 1#32 0#32)).set .a5 c0).set .a2
      d1).set .a4 c1).set .a5 (c0 + c1)
  let f13 := ((((((f6.set .a2 d2).set .a4 c2).set .a5 (c0 + c1 + c2)).set .a2 d3).set .t0 c3).set
      .t0 (c3 + (c0 + c1 + c2))).set .a5 (s1v ^^^ (-1#32))
  have hstep1 :
      ((((((rf.set .x0 (rf.get .x0 + BitVec.setWidth 32 (0 : Int64).toBitVec))
        |> fun r => r.set .a2 (r.get .a3 - r.get .s0))
        |> fun r => r.set .a5 (cond ((r.get .a3).ult (r.get .s0)) 1#32 0#32))
        |> fun r => r.set .a5 (r.get .a5 ^^^ BitVec.setWidth 32 (1 : Int64).toBitVec))
        |> fun r => r.set .a2 (r.get .a2 + r.get .x26))
        |> fun r => r.set .a4 (cond ((r.get .a2).ult (r.get .x26)) 1#32 0#32))
        |> fun r => r.set .a5 (r.get .a5 + r.get .a4) = f6 := by
    have h1 : BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 := by decide
    dsimp only [f6, d0, d1, c0, c1, a3v, s0v, x26v]
    rw [RegFile.set_x0, h1]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hstep2 :
      ((((((f6.set .a2 (f6.get .a2 + f6.get .s1))
        |> fun r => r.set .a4 (cond ((r.get .a2).ult (r.get .s1)) 1#32 0#32))
        |> fun r => r.set .a5 (r.get .a5 + r.get .a4))
        |> fun r => r.set .a2 (r.get .a2 + r.get .t0))
        |> fun r => r.set .t0 (cond ((r.get .a2).ult (r.get .t0)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a5))
        |> fun r => r.set .a5 (r.get .s1 ^^^ BitVec.setWidth 32 (-1 : Int64).toBitVec) = f13 := by
    have hn1 : BitVec.setWidth 32 (-1 : Int64).toBitVec = -1#32 := by decide
    have hf6a2 : f6.get .a2 = d1 := by
      dsimp only [f6]
      simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]
    have hf6a5 : f6.get .a5 = c0 + c1 := RegFile.get_set_same _ (by decide) _
    have hf6s1 : f6.get .s1 = s1v := by
      dsimp only [f6]
      simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rfl
    have hf6t0 : f6.get .t0 = t0v := by
      dsimp only [f6]
      simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rfl
    dsimp only [f13, d2, d3, c2, c3]
    rw [hn1]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, hf6a2, hf6a5, hf6s1, hf6t0]
  have hrfEq :
      (((((((((((((rf.set .x0 (rf.get .x0 + BitVec.setWidth 32 (0 : Int64).toBitVec))
        |> fun r => r.set .a2 (r.get .a3 - r.get .s0))
        |> fun r => r.set .a5 (cond ((r.get .a3).ult (r.get .s0)) 1#32 0#32))
        |> fun r => r.set .a5 (r.get .a5 ^^^ BitVec.setWidth 32 (1 : Int64).toBitVec))
        |> fun r => r.set .a2 (r.get .a2 + r.get .x26))
        |> fun r => r.set .a4 (cond ((r.get .a2).ult (r.get .x26)) 1#32 0#32))
        |> fun r => r.set .a5 (r.get .a5 + r.get .a4))
        |> fun r => r.set .a2 (r.get .a2 + r.get .s1))
        |> fun r => r.set .a4 (cond ((r.get .a2).ult (r.get .s1)) 1#32 0#32))
        |> fun r => r.set .a5 (r.get .a5 + r.get .a4))
        |> fun r => r.set .a2 (r.get .a2 + r.get .t0))
        |> fun r => r.set .t0 (cond ((r.get .a2).ult (r.get .t0)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a5))
        |> fun r => r.set .a5 (r.get .s1 ^^^ BitVec.setWidth 32 (-1 : Int64).toBitVec) = f13 := by
    dsimp only at hstep1 hstep2 ⊢
    rw [hstep1]
    exact hstep2
  rw [hrfEq]
  have h0 := bv32_sub_not_sltu a3v s0v
  have h1 := bv32_add_sltu_right d0 x26v
  have h2 := bv32_add_sltu_right d1 s1v
  have h3 := bv32_add_sltu_right d2 t0v
  have hc0 : c0.toNat ≤ 1 := by dsimp only [c0]; cases (a3v.ult s0v) <;> decide
  have hc1 : c1.toNat ≤ 1 := by dsimp only [c1]; cases (d1.ult x26v) <;> decide
  have hc2 : c2.toNat ≤ 1 := by dsimp only [c2]; cases (d2.ult s1v) <;> decide
  have hc3 : c3.toNat ≤ 1 := by dsimp only [c3]; cases (d3.ult t0v) <;> decide
  refine ⟨?_, ?_, fun r hr2 hr4 hr5 hrT => ?_⟩
  · have ha2' : f13.get .a2 = d3 := by
      dsimp only [f13]
      simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]
    have ht0' : f13.get .t0 = c3 + (c0 + c1 + c2) := by
      dsimp only [f13]
      simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]
    rw [ha2', ht0']
    have hcs : (c3 + (c0 + c1 + c2)).toNat = c3.toNat + c0.toNat + c1.toNat + c2.toNat := by
      simp only [BitVec.toNat_add]; omega
    rw [hcs]
    dsimp only [d0, d1, d2, d3, c0, c1, c2, c3, a3v, s0v, s1v, x26v, t0v] at *
    omega
  · have ha5' : f13.get .a5 = s1v ^^^ (-1#32) := RegFile.get_set_same _ (by decide) _
    rw [ha5']
    exact bv32_not_toNat s1v
  · dsimp only [f13, f6]
    simp only [RegFile.get_set_of_ne _ hr2.symm, RegFile.get_set_of_ne _ hr4.symm,
      RegFile.get_set_of_ne _ hr5.symm, RegFile.get_set_of_ne _ hrT.symm]

/-- Generic 4-term high-limb ALU block evaluator (H0, H1, H2). -/
theorem montHi4_eval (rf : RegFile 32) (rA rB rDst : Reg)
    (hDst : rDst ≠ .x0 ∧ rDst ≠ .a3 ∧ rDst ≠ .a4 ∧ rDst ≠ .a5 ∧ rDst ≠ .t0)
    (hA : rA ≠ .a3 ∧ rA ≠ .a4 ∧ rA ≠ .a5 ∧ rA ≠ .t0)
    (hB : rB ≠ .a3 ∧ rB ≠ .a4 ∧ rB ≠ .a5 ∧ rB ≠ .t0 ∧ rB ≠ rDst)
    (y : BitVec 32) (ha3 : rf.get .a3 = rf.get .t0 + y) :
    let ops1 : List (Nat × Operation) :=
      [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
       (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA),
       (2, .ADD .t0 .t0 .a4)]
    let ops2 : List (Nat × Operation) :=
      [(2, .ADD .a3 .a3 rB), (4, .SLTU .a4 .a3 rB), (2, .ADD .t0 .t0 .a4),
       (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3), (4, .ADD .t0 .t0 .a4),
       (4, .XORI .a5 rB (.int64 (-1)))]
    let rf' := evalAluOps (evalAluOps rf ops1) ops2
    (rf'.get rDst).toNat + 2 ^ 32 * (rf'.get .t0).toNat =
      y.toNat + (rf.get .t0).toNat + (rf.get .a5).toNat + (rf.get rA).toNat +
        (rf.get rB).toNat + (rf.get rDst).toNat ∧
    (rf'.get .a5).toNat + (rf.get rB).toNat + 1 = 2 ^ 32 ∧
    (∀ r, r ≠ rDst → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t0 → rf'.get r = rf.get r) := by
  dsimp only [evalAluOps, evalAluOp32]
  let t0v := rf.get .t0
  let a5v := rf.get .a5
  let rAv := rf.get rA
  let rBv := rf.get rB
  let rDv := rf.get rDst
  let s0 := t0v + y
  let c0 := cond (s0.ult t0v) 1#32 0#32
  let s1 := s0 + a5v
  let c1 := cond (s1.ult a5v) 1#32 0#32
  let s2 := s1 + rAv
  let c2 := cond (s2.ult rAv) 1#32 0#32
  let s3 := s2 + rBv
  let c3 := cond (s3.ult rBv) 1#32 0#32
  let s4 := rDv + s3
  let c4 := cond (s4.ult s3) 1#32 0#32
  let f7 := ((((((rf.set .t0 c0).set .a3 s1).set .a4 c1).set .t0 (c0 + c1)).set .a3 s2).set .a4
      c2).set .t0 (c0 + c1 + c2)
  let f14 := ((((((f7.set .a3 s3).set .a4 c3).set .t0 (c0 + c1 + c2 + c3)).set rDst s4).set .a4
      c4).set .t0 (c0 + c1 + c2 + c3 + c4)).set .a5 (rBv ^^^ (-1#32))
  have hstep1 :
      ((((((rf.set .t0 (cond ((rf.get .a3).ult (rf.get .t0)) 1#32 0#32))
        |> fun r => r.set .a3 (r.get .a3 + r.get .a5))
        |> fun r => r.set .a4 (cond ((r.get .a3).ult (r.get .a5)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4))
        |> fun r => r.set .a3 (r.get .a3 + r.get rA))
        |> fun r => r.set .a4 (cond ((r.get .a3).ult (r.get rA)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4) = f7 := by
    dsimp only [f7, s0, s1, s2, c0, c1, c2, t0v, a5v, rAv]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      ha3, hA.1.symm, hA.2.1.symm, hA.2.2.2.symm]
  have hstep2 :
      ((((((f7.set .a3 (f7.get .a3 + f7.get rB))
        |> fun r => r.set .a4 (cond ((r.get .a3).ult (r.get rB)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4))
        |> fun r => r.set rDst (r.get rDst + r.get .a3))
        |> fun r => r.set .a4 (cond ((r.get rDst).ult (r.get .a3)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4))
        |> fun r => r.set .a5 (r.get rB ^^^ BitVec.setWidth 32 (-1 : Int64).toBitVec) = f14 := by
    have hnot : BitVec.setWidth 32 (-1 : Int64).toBitVec = -1#32 := by decide
    have hf7a3 : f7.get .a3 = s2 := by
      dsimp only [f7]
      simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]
    have hf7t0 : f7.get .t0 = c0 + c1 + c2 := RegFile.get_set_same _ (by decide) _
    have hf7rB : f7.get rB = rBv := by
      dsimp only [f7]
      simp only [RegFile.get_set_of_ne, ne_eq, hB.1.symm, hB.2.1.symm, hB.2.2.2.1.symm,
        not_false_eq_true]
      rfl
    have hf7rD : f7.get rDst = rDv := by
      dsimp only [f7]
      simp only [RegFile.get_set_of_ne, ne_eq, hDst.2.1.symm, hDst.2.2.1.symm, hDst.2.2.2.2.symm,
        not_false_eq_true]
      rfl
    dsimp only [f14, s3, s4, c3, c4]
    rw [hnot]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      hDst.1, hB.1.symm, hB.2.1.symm, hB.2.2.2.1.symm, hB.2.2.2.2.symm,
      hDst.2.1.symm, hDst.2.2.1.symm, hDst.2.2.2.2.symm, hDst.2.1, hDst.2.2.2.2,
      hf7a3, hf7t0, hf7rB, hf7rD]
  have hrfEq :
      (((((((((((((rf.set .t0 (cond ((rf.get .a3).ult (rf.get .t0)) 1#32 0#32))
        |> fun r => r.set .a3 (r.get .a3 + r.get .a5))
        |> fun r => r.set .a4 (cond ((r.get .a3).ult (r.get .a5)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4))
        |> fun r => r.set .a3 (r.get .a3 + r.get rA))
        |> fun r => r.set .a4 (cond ((r.get .a3).ult (r.get rA)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4))
        |> fun r => r.set .a3 (r.get .a3 + r.get rB))
        |> fun r => r.set .a4 (cond ((r.get .a3).ult (r.get rB)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4))
        |> fun r => r.set rDst (r.get rDst + r.get .a3))
        |> fun r => r.set .a4 (cond ((r.get rDst).ult (r.get .a3)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4))
        |> fun r => r.set .a5 (r.get rB ^^^ BitVec.setWidth 32 (-1 : Int64).toBitVec) = f14 := by
    dsimp only at hstep1 hstep2 ⊢
    rw [hstep1]
    exact hstep2
  rw [hrfEq]
  have h0 := bv32_add_sltu_left t0v y
  have h1 := bv32_add_sltu_right s0 a5v
  have h2 := bv32_add_sltu_right s1 rAv
  have h3 := bv32_add_sltu_right s2 rBv
  have h4 := bv32_add_sltu_right rDv s3
  have hc0 : c0.toNat ≤ 1 := by dsimp only [c0]; cases (s0.ult t0v) <;> decide
  have hc1 : c1.toNat ≤ 1 := by dsimp only [c1]; cases (s1.ult a5v) <;> decide
  have hc2 : c2.toNat ≤ 1 := by dsimp only [c2]; cases (s2.ult rAv) <;> decide
  have hc3 : c3.toNat ≤ 1 := by dsimp only [c3]; cases (s3.ult rBv) <;> decide
  have hc4 : c4.toNat ≤ 1 := by dsimp only [c4]; cases (s4.ult s3) <;> decide
  refine ⟨?_, ?_, fun r hrD hr3 hr4 hr5 hrT => ?_⟩
  · have hD : f14.get rDst = s4 := by
      dsimp only [f14]
      rw [RegFile.get_set_of_ne _ hDst.2.2.2.1.symm, RegFile.get_set_of_ne _ hDst.2.2.2.2.symm,
        RegFile.get_set_of_ne _ hDst.2.2.1.symm, RegFile.get_set_same _ hDst.1]
    have hT : f14.get .t0 = c0 + c1 + c2 + c3 + c4 := by
      dsimp only [f14]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
    rw [hD, hT]
    have hcs : (c0 + c1 + c2 + c3 + c4).toNat =
        c0.toNat + c1.toNat + c2.toNat + c3.toNat + c4.toNat := by
      simp only [BitVec.toNat_add]; omega
    rw [hcs]
    dsimp only [s0, s1, s2, s3, s4, c0, c1, c2, c3, c4, t0v, a5v, rAv, rBv, rDv] at *
    omega
  · have h5 : f14.get .a5 = rBv ^^^ (-1#32) := RegFile.get_set_same _ (by decide) _
    rw [h5]
    exact bv32_not_toNat rBv
  · dsimp only [f14, f7]
    simp only [RegFile.get_set_of_ne _ hrD.symm, RegFile.get_set_of_ne _ hr3.symm,
      RegFile.get_set_of_ne _ hr4.symm, RegFile.get_set_of_ne _ hr5.symm,
      RegFile.get_set_of_ne _ hrT.symm]

/-- Generic 3-term high-limb ALU block evaluator (H3, H4, H5). -/
theorem montHi3_eval (rf : RegFile 32) (rA rDst : Reg)
    (hDst : rDst ≠ .x0 ∧ rDst ≠ .a3 ∧ rDst ≠ .a4 ∧ rDst ≠ .a5 ∧ rDst ≠ .t0)
    (hA : rA ≠ .a3 ∧ rA ≠ .a4 ∧ rA ≠ .a5 ∧ rA ≠ .t0 ∧ rA ≠ rDst)
    (y : BitVec 32) (ha3 : rf.get .a3 = rf.get .t0 + y) :
    let ops1 : List (Nat × Operation) :=
      [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
       (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA)]
    let ops2 : List (Nat × Operation) :=
      [(2, .ADD .t0 .t0 .a4), (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3),
       (4, .ADD .t0 .t0 .a4), (4, .XORI .a5 rA (.int64 (-1)))]
    let rf' := evalAluOps (evalAluOps rf ops1) ops2
    (rf'.get rDst).toNat + 2 ^ 32 * (rf'.get .t0).toNat =
      y.toNat + (rf.get .t0).toNat + (rf.get .a5).toNat + (rf.get rA).toNat +
        (rf.get rDst).toNat ∧
    (rf'.get .a5).toNat + (rf.get rA).toNat + 1 = 2 ^ 32 ∧
    (∀ r, r ≠ rDst → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t0 → rf'.get r = rf.get r) := by
  dsimp only [evalAluOps, evalAluOp32]
  let t0v := rf.get .t0
  let a5v := rf.get .a5
  let rAv := rf.get rA
  let rDv := rf.get rDst
  let s0 := t0v + y
  let c0 := cond (s0.ult t0v) 1#32 0#32
  let s1 := s0 + a5v
  let c1 := cond (s1.ult a5v) 1#32 0#32
  let s2 := s1 + rAv
  let c2 := cond (s2.ult rAv) 1#32 0#32
  let s3 := rDv + s2
  let c3 := cond (s3.ult s2) 1#32 0#32
  let f11 := ((((((((((rf.set .t0 c0).set .a3 s1).set .a4 c1).set .t0 (c0 + c1)).set .a3 s2).set .a4
      c2).set .t0 (c0 + c1 + c2)).set rDst s3).set .a4 c3).set .t0 (c0 + c1 + c2 + c3)).set .a5
      (rAv ^^^ (-1#32))
  have hstep :
      ((((((((((rf.set .t0 (cond ((rf.get .a3).ult (rf.get .t0)) 1#32 0#32))
        |> fun r => r.set .a3 (r.get .a3 + r.get .a5))
        |> fun r => r.set .a4 (cond ((r.get .a3).ult (r.get .a5)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4))
        |> fun r => r.set .a3 (r.get .a3 + r.get rA))
        |> fun r => r.set .a4 (cond ((r.get .a3).ult (r.get rA)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4))
        |> fun r => r.set rDst (r.get rDst + r.get .a3))
        |> fun r => r.set .a4 (cond ((r.get rDst).ult (r.get .a3)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4))
        |> fun r => r.set .a5 (r.get rA ^^^ BitVec.setWidth 32 (-1 : Int64).toBitVec) = f11 := by
    have hnot : BitVec.setWidth 32 (-1 : Int64).toBitVec = -1#32 := by decide
    dsimp only [f11, s0, s1, s2, s3, c0, c1, c2, c3, t0v, a5v, rAv, rDv]
    rw [hnot]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      ha3, hDst.1, hA.1.symm, hA.2.1.symm, hA.2.2.2.1.symm, hA.2.2.2.2.symm,
      hDst.2.1.symm, hDst.2.2.1.symm, hDst.2.2.2.2.symm, hDst.2.1, hDst.2.2.2.2]
  change ((((rf.set .t0 (cond ((rf.get .a3).ult (rf.get .t0)) 1#32 0#32))
        |> fun r => r.set .a3 (r.get .a3 + r.get .a5))
        |> fun r => r.set .a4 (cond ((r.get .a3).ult (r.get .a5)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4)
        |> fun r => r.set .a3 (r.get .a3 + r.get rA)
        |> fun r => r.set .a4 (cond ((r.get .a3).ult (r.get rA)) 1#32 0#32)
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4)
        |> fun r => r.set rDst (r.get rDst + r.get .a3)
        |> fun r => r.set .a4 (cond ((r.get rDst).ult (r.get .a3)) 1#32 0#32)
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4)
        |> fun r => r.set .a5 (r.get rA ^^^ BitVec.setWidth 32 (-1 : Int64).toBitVec)) |> fun rf' =>
          _
  rw [hstep]
  dsimp only
  have h0 := bv32_add_sltu_left t0v y
  have h1 := bv32_add_sltu_right s0 a5v
  have h2 := bv32_add_sltu_right s1 rAv
  have h3 := bv32_add_sltu_right rDv s2
  have hc0 : c0.toNat ≤ 1 := by dsimp only [c0]; cases (s0.ult t0v) <;> decide
  have hc1 : c1.toNat ≤ 1 := by dsimp only [c1]; cases (s1.ult a5v) <;> decide
  have hc2 : c2.toNat ≤ 1 := by dsimp only [c2]; cases (s2.ult rAv) <;> decide
  have hc3 : c3.toNat ≤ 1 := by dsimp only [c3]; cases (s3.ult s2) <;> decide
  refine ⟨?_, ?_, fun r hrD hr3 hr4 hr5 hrT => ?_⟩
  · have hD : f11.get rDst = s3 := by
      dsimp only [f11]
      rw [RegFile.get_set_of_ne _ hDst.2.2.2.1.symm, RegFile.get_set_of_ne _ hDst.2.2.2.2.symm,
        RegFile.get_set_of_ne _ hDst.2.2.1.symm, RegFile.get_set_same _ hDst.1]
    have hT : f11.get .t0 = c0 + c1 + c2 + c3 := by
      dsimp only [f11]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
    rw [hD, hT]
    have hcs : (c0 + c1 + c2 + c3).toNat = c0.toNat + c1.toNat + c2.toNat + c3.toNat := by
      simp only [BitVec.toNat_add]; omega
    rw [hcs]
    dsimp only [s0, s1, s2, s3, c0, c1, c2, c3, t0v, a5v, rAv, rDv] at *
    omega
  · have h5 : f11.get .a5 = rAv ^^^ (-1#32) := RegFile.get_set_same _ (by decide) _
    rw [h5]
    exact bv32_not_toNat rAv
  · dsimp only [f11]
    simp only [RegFile.get_set_of_ne _ hrD.symm, RegFile.get_set_of_ne _ hr3.symm,
      RegFile.get_set_of_ne _ hr4.symm, RegFile.get_set_of_ne _ hr5.symm,
      RegFile.get_set_of_ne _ hrT.symm]

theorem montHi6_eval (rf : RegFile 32) (y : BitVec 32)
    (ha3 : rf.get .a3 = rf.get .t0 + y) :
    let ops : List (Nat × Operation) :=
      [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
       (2, .ADD .t0 .t0 .a4), (2, .ADD .a1 .a1 .a3), (4, .SLTU .a4 .a1 .a3),
       (4, .ADD .t0 .t0 .a4)]
    let rf' := evalAluOps rf ops
    (rf'.get .a1).toNat + 2 ^ 32 * (rf'.get .t0).toNat =
      y.toNat + (rf.get .t0).toNat + (rf.get .a5).toNat + (rf.get .a1).toNat ∧
    (∀ r, r ≠ .a1 → r ≠ .a3 → r ≠ .a4 → r ≠ .t0 → rf'.get r = rf.get r) := by
  dsimp only [evalAluOps, evalAluOp32]
  let t0v := rf.get .t0
  let a5v := rf.get .a5
  let a1v := rf.get .a1
  let s0 := t0v + y
  let c0 := cond (s0.ult t0v) 1#32 0#32
  let s1 := s0 + a5v
  let c1 := cond (s1.ult a5v) 1#32 0#32
  let s2 := a1v + s1
  let c2 := cond (s2.ult s1) 1#32 0#32
  let f7 :=
    ((((((rf.set .t0 c0).set .a3 s1).set .a4 c1).set .t0 (c0 + c1)).set .a1 s2).set .a4 c2).set .t0
    (c0 + c1 + c2)
  have hstep :
      ((((((rf.set .t0 (cond ((rf.get .a3).ult (rf.get .t0)) 1#32 0#32))
        |> fun r => r.set .a3 (r.get .a3 + r.get .a5))
        |> fun r => r.set .a4 (cond ((r.get .a3).ult (r.get .a5)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4))
        |> fun r => r.set .a1 (r.get .a1 + r.get .a3))
        |> fun r => r.set .a4 (cond ((r.get .a1).ult (r.get .a3)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4) = f7 := by
    dsimp only [f7, s0, s1, s2, c0, c1, c2, t0v, a5v, a1v]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, ha3]
  change ((((rf.set .t0 (cond ((rf.get .a3).ult (rf.get .t0)) 1#32 0#32))
        |> fun r => r.set .a3 (r.get .a3 + r.get .a5))
        |> fun r => r.set .a4 (cond ((r.get .a3).ult (r.get .a5)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4)
        |> fun r => r.set .a1 (r.get .a1 + r.get .a3)
        |> fun r => r.set .a4 (cond ((r.get .a1).ult (r.get .a3)) 1#32 0#32)
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4)) |> fun rf' => _
  rw [hstep]
  dsimp only
  have h0 := bv32_add_sltu_left t0v y
  have h1 := bv32_add_sltu_right s0 a5v
  have h2 := bv32_add_sltu_right a1v s1
  have hc0 : c0.toNat ≤ 1 := by dsimp only [c0]; cases (s0.ult t0v) <;> decide
  have hc1 : c1.toNat ≤ 1 := by dsimp only [c1]; cases (s1.ult a5v) <;> decide
  have hc2 : c2.toNat ≤ 1 := by dsimp only [c2]; cases (s2.ult s1) <;> decide
  refine ⟨?_, fun r hr1 hr3 hr4 hrT => ?_⟩
  · have ha1' : f7.get .a1 = s2 := by
      dsimp only [f7]
      simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]
    have ht0' : f7.get .t0 = c0 + c1 + c2 := RegFile.get_set_same _ (by decide) _
    rw [ha1', ht0']
    have hcs : (c0 + c1 + c2).toNat = c0.toNat + c1.toNat + c2.toNat := by
      simp only [BitVec.toNat_add]; omega
    rw [hcs]
    dsimp only [s0, s1, s2, c0, c1, c2, t0v, a5v, a1v] at *
    omega
  · dsimp only [f7]
    simp only [RegFile.get_set_of_ne _ hr1.symm, RegFile.get_set_of_ne _ hr3.symm,
      RegFile.get_set_of_ne _ hr4.symm, RegFile.get_set_of_ne _ hrT.symm]

theorem montTail_eval (rf : RegFile 32) :
    let ops : List (Nat × Operation) :=
      [(4, .ADD .a3 .t2 .t0), (4, .SLTU .t0 .a3 .t0), (4, .ADD .a2 .a2 .a3),
       (4, .SLTU .a4 .a2 .a3), (4, .SLTIU .a5 .a2 (.int64 1)), (2, .ADD .t0 .t0 .a4),
       (2, .ADDI .a2 .a2 (.int64 (-1))), (4, .SUB .a5 .t0 .a5)]
    let rf' := evalAluOps rf ops
    ∃ u7p c16p bor : BitVec 32,
      u7p.toNat + 2 ^ 32 * c16p.toNat =
        (rf.get .t2).toNat + (rf.get .t0).toNat + (rf.get .a2).toNat ∧
      (rf'.get .a2).toNat + 1 = u7p.toNat + 2 ^ 32 * bor.toNat ∧
      rf'.get .a5 = c16p - bor ∧ c16p.toNat ≤ 2 ∧ bor.toNat ≤ 1 ∧
      (∀ r, r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t0 → rf'.get r = rf.get r) := by
  dsimp only [evalAluOps, evalAluOp32]
  let t2v := rf.get .t2
  let t0v := rf.get .t0
  let a2v := rf.get .a2
  let s0 := t2v + t0v
  let c0 := cond (s0.ult t0v) 1#32 0#32
  let u7p := a2v + s0
  let c1 := cond (u7p.ult s0) 1#32 0#32
  let bor := cond (u7p.ult 1#32) 1#32 0#32
  let c16p := c0 + c1
  let f8 := (((((((rf.set .a3 s0).set .t0 c0).set .a2 u7p).set .a4 c1).set .a5 bor).set .t0
      c16p).set .a2 (u7p + (-1#32))).set .a5 (c16p - bor)
  have hstep :
      (((((((rf.set .a3 (rf.get .t2 + rf.get .t0))
        |> fun r => r.set .t0 (cond ((r.get .a3).ult (r.get .t0)) 1#32 0#32))
        |> fun r => r.set .a2 (r.get .a2 + r.get .a3))
        |> fun r => r.set .a4 (cond ((r.get .a2).ult (r.get .a3)) 1#32 0#32))
        |> fun r =>
          r.set .a5 (cond ((r.get .a2).ult (BitVec.setWidth 32 (1 : Int64).toBitVec)) 1#32 0#32))
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4))
        |> fun r => r.set .a2 (r.get .a2 + BitVec.setWidth 32 (-1 : Int64).toBitVec))
        |> fun r => r.set .a5 (r.get .t0 - r.get .a5) = f8 := by
    have h1 : BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 := by decide
    have hn1 : BitVec.setWidth 32 (-1 : Int64).toBitVec = -1#32 := by decide
    dsimp only [f8, s0, c0, u7p, c1, bor, c16p, t2v, t0v, a2v]
    rw [h1, hn1]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  change ((((rf.set .a3 (rf.get .t2 + rf.get .t0))
        |> fun r => r.set .t0 (cond ((r.get .a3).ult (r.get .t0)) 1#32 0#32))
        |> fun r => r.set .a2 (r.get .a2 + r.get .a3))
        |> fun r => r.set .a4 (cond ((r.get .a2).ult (r.get .a3)) 1#32 0#32)
        |> fun r =>
          r.set .a5 (cond ((r.get .a2).ult (BitVec.setWidth 32 (1 : Int64).toBitVec)) 1#32 0#32)
        |> fun r => r.set .t0 (r.get .t0 + r.get .a4)
        |> fun r => r.set .a2 (r.get .a2 + BitVec.setWidth 32 (-1 : Int64).toBitVec)
        |> fun r => r.set .a5 (r.get .t0 - r.get .a5)) |> fun rf' => _
  rw [hstep]
  dsimp only
  have h0 := bv32_add_sltu_right t2v t0v
  have h1 := bv32_add_sltu_right a2v s0
  have h2 := bv32_seqz_sub1 u7p
  have hc0 : c0.toNat ≤ 1 := by dsimp only [c0]; cases (s0.ult t0v) <;> decide
  have hc1 : c1.toNat ≤ 1 := by dsimp only [c1]; cases (u7p.ult s0) <;> decide
  have hbor : bor.toNat ≤ 1 := by dsimp only [bor]; cases (u7p.ult 1#32) <;> decide
  have hc16 : c16p.toNat = c0.toNat + c1.toNat := by dsimp only [c16p]; rw [BitVec.toNat_add]; omega
  refine ⟨u7p, c16p, bor, ?_, ?_, ?_, by omega, hbor, fun r hr2 hr3 hr4 hr5 hrT => ?_⟩
  · rw [hc16]
    dsimp only [s0, u7p, c0, c1, t2v, t0v, a2v] at *
    omega
  · have ha2' : f8.get .a2 = u7p + (-1#32) := by
      dsimp only [f8]
      simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]
    rw [ha2']
    exact h2
  · exact RegFile.get_set_same _ (by decide) _
  · dsimp only [f8]
    simp only [RegFile.get_set_of_ne _ hr2.symm, RegFile.get_set_of_ne _ hr3.symm,
      RegFile.get_set_of_ne _ hr4.symm, RegFile.get_set_of_ne _ hr5.symm,
      RegFile.get_set_of_ne _ hrT.symm]

/-! ## 3. Public Trace Builders & `ecdhRun_aluBlock_at` -/

noncomputable def montRedLoPcsObs : List (BitVec 32) × List BioObsStep :=
  let pcs : List (BitVec 32) :=
    [0x518#32, 0x51a#32, 0x51c#32, 0x51e#32, 0x520#32, 0x524#32, 0x528#32,
     0x52c#32, 0x530#32, 0x534#32, 0x538#32, 0x53c#32, 0x540#32, 0x544#32, 0x548#32, 0x54c#32,
     0x550#32, 0x554#32, 0x558#32, 0x55c#32, 0x560#32, 0x562#32, 0x564#32, 0x568#32,
     0x56c#32, 0x56e#32, 0x570#32, 0x574#32, 0x578#32, 0x57c#32, 0x580#32, 0x584#32,
     0x586#32, 0x588#32, 0x58c#32, 0x58e#32, 0x590#32, 0x594#32, 0x598#32]
  (pcs, pcs.map mkStepObs)

noncomputable def montHi4PcsObs (base : BitVec 32) : List (BitVec 32) × List BioObsStep :=
  let pcs : List (BitVec 32) :=
    [base, base + 4#32, base + 8#32, base + 12#32, base + 16#32, base + 18#32,
     base + 20#32, base + 24#32, base + 26#32, base + 28#32, base + 32#32,
     base + 34#32, base + 36#32, base + 40#32, base + 44#32]
  (pcs, pcs.map mkStepObs)

noncomputable def montHi3PcsObs (base : BitVec 32) : List (BitVec 32) × List BioObsStep :=
  let pcs : List (BitVec 32) :=
    [base, base + 4#32, base + 8#32, base + 12#32, base + 16#32, base + 18#32,
     base + 20#32, base + 24#32, base + 26#32, base + 28#32, base + 32#32, base + 36#32]
  (pcs, pcs.map mkStepObs)

noncomputable def montRedHiPcsObs : List (BitVec 32) × List BioObsStep :=
  let (p0, o0) := montHi4PcsObs 0x59c#32
  let (p1, o1) := montHi4PcsObs 0x5cc#32
  let (p2, o2) := montHi4PcsObs 0x5fc#32
  let (p3, o3) := montHi3PcsObs 0x62c#32
  let (p4, o4) := montHi3PcsObs 0x654#32
  let (p5, o5) := montHi3PcsObs 0x67c#32
  let p6 : List (BitVec 32) :=
    [0x6a4#32, 0x6a8#32, 0x6ac#32, 0x6b0#32, 0x6b4#32, 0x6b6#32, 0x6b8#32, 0x6bc#32]
  (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6,
   o0 ++ o1 ++ o2 ++ o3 ++ o4 ++ o5 ++ p6.map mkStepObs)

noncomputable def montTailLeak (sp0 : BitVec 32) : LeakTrace 32 :=
  aluBlockLeak 0#32 0x6c0
    [(4, .ADD .a3 .t2 .t0), (4, .SLTU .t0 .a3 .t0), (4, .ADD .a2 .a2 .a3),
     (4, .SLTU .a4 .a2 .a3), (4, .SLTIU .a5 .a2 (.int64 1)), (2, .ADD .t0 .t0 .a4),
     (2, .ADDI .a2 .a2 (.int64 (-1))), (4, .SUB .a5 .t0 .a5)] ++
  [.fetch 0x6dc#32 4, .load (sp0 - 16#32) .W32,
   .fetch 0x6e0#32 2, .load (sp0 - 12#32) .W32,
   .fetch 0x6e2#32 2, .fetch 0x6e4#32 4, .jump]

noncomputable def montRedFifoPcsObs (sp0 outPtr ra : BitVec 32) :
    List (BitVec 32) × List BioObsStep :=
  let (plo, olo) := montRedLoPcsObs
  let (phi, ohi) := montRedHiPcsObs
  let tl := montTailLeak sp0
  let fl := lazyFoldAddLeak 0x88c#32 outPtr ra
  (plo ++ phi ++ fetchPcsOfLeak tl ++ fetchPcsOfLeak fl,
   olo ++ ohi ++ obsTraceOfLeak tl ++ obsTraceOfLeak fl)

noncomputable def feMulPcsObs (sp0 outPtr aPtr bPtr ra : BitVec 32) :
    List (BitVec 32) × List BioObsStep :=
  let (pp, op) := feMulProdPcsObs sp0 aPtr bPtr
  let (pr, or_) := montRedFifoPcsObs sp0 outPtr ra
  (pp ++ pr, op ++ or_)

noncomputable def toMontPcsObs (sp0 ptr ra : BitVec 32) :
    List (BitVec 32) × List BioObsStep :=
  let (pm, om) := feMulPcsObs sp0 ptr ptr 0x0c10#32 ra
  ([0x3b8#32, 0x3ba#32, 0x3be#32] ++ pm,
   [mkStepObs 0x3b8#32, mkStepObs 0x3ba#32, mkStepObs 0x3be#32] ++ om)

theorem ecdhRun_aluBlock_at {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {off byteLen : Nat} (ops : List (Nat × Operation))
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 off)
    (hvalid : fastValidEcdhPc (BitVec.ofNat 32 off) = true)
    (hnextValid : fastValidEcdhPc (BitVec.ofNat 32 (off + byteLen)) = true)
    (hpure : (fetchPcsOfLeak (aluBlockLeak 0#32 off ops)).all fastPureEcdhPc = true)
    (hlen : blockByteSize ops = byteLen) (hfit : off + byteLen ≤ 3054)
    (hslice : (bioSliceHws p256_ecdh_1core off (off + byteLen)).length * 2 = byteLen)
    (hdec : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core off (off + byteLen)) 0 ops.length =
      some ops) :
    let l := aluBlockLeak 0#32 off ops
    EcdhRun c₀ sh₀ ks₀ (fetchPcsOfLeak l) (obsTraceOfLeak l) fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 (off + byteLen) ∧
      ks₁.data.dmem = ks₀.data.dmem ∧
      ks₁.data.regs = evalAluOps ks₀.data.regs ops ∧
      sh₁.fifos = sh₀.fifos := by
  have hoffMod : (BitVec.ofNat 32 off).toNat = off := by
    simp only [BitVec.toNat_ofNat]; omega
  have hpcC : c₀.pc = BitVec.ofNat 32 off :=
    EcdhRun.pc_eq_of_rel hrel₀ (by rw [hpc, hoffMod])
  have hoffEven : off % 2 = 0 := by
    have hv := isValidEcdhPc_of_fast hvalid
    unfold isValidEcdhPc at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, hoffMod] at hv
    exact beq_iff_eq.mp hv.1.1
  have hEv : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 (off + byteLen) ∧
        st.ms.data.dmem = ks₀.data.dmem ∧
        st.ms.data.regs = evalAluOps ks₀.data.regs ops) ∧
        st.leak = [] ++ aluBlockLeak 0#32 off ops) ⟨ks₀, []⟩ := by
    rcases ks₀ with ⟨d0, pc0⟩
    dsimp only at hpc
    subst hpc
    refine ecdh_aluBlock_step (byteLen := byteLen) ops hoffEven hfit hslice hdec ?_
    exact .done _ ⟨⟨by rw [hlen], rfl, rfl⟩, rfl⟩
  have hOk : EcdhPureLeakOk (aluBlockLeak 0#32 off ops) := ecdhPureLeakOk_aluBlock hpure
  exact (EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 (off + byteLen) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = evalAluOps ks₀.data.regs ops)
    hrel₀ hdom₀ him₀ (isValidEcdhPc_of_fast (by rw [hpcC]; exact hvalid)) hEv hOk
    fun ks h => isValidEcdhPc_of_fast (by
      have hp : ks.pc.toBitVec.setWidth 32 = BitVec.ofNat 32 (off + byteLen) := by
        rw [h.1]; unfold pcAt BitVec.zeroExtend; rw [BitVec.zero_add]
        apply BitVec.eq_of_toNat_eq
        simp only [Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      simpa only [hp] using hnextValid)).conseq
    fun _ _ ⟨⟨hp, hd, hr⟩, hf⟩ => ⟨hp, hd, hr, hf⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
