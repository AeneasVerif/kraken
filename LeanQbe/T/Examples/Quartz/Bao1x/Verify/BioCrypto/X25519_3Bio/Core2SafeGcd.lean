/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SgUpdateDeMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core0Subroutines
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core2Freeze
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

/-!
# Core 2 SafeGCD Subroutine `sg_update_de` (`X25519_3Bio.Core2SafeGcd`)

Zero-Kraken-TCB `CoreExec` specification for Core 2's single-pass `b30`-centered Bernstein-Yang
`(d, e)` linear update `sg_update_de` (`0x09c4`), preserving `SgUpdateDeMath.sgDeBound`
(`< 7 * 2^253`) and exact modular congruence modulo `p25519`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## 1. Private Helpers & Signed-by-Unsigned MAC Arithmetic -/

private theorem c2_coreExec_of_sl_eq (pc n : Nat) (ops : List (Nat × MiniOp3 × Nat))
    (hdec : c2Img.decodeSLBlock pc n = some ops)
    {c : BioCoreState} {im : Imem} {inVals : List (BitVec 32)}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre3 c2Img 2 ops c im inVals) :
    let (c', im', _, evs) := evalSLBlock3 2 ops c im inVals
    CoreExec c2Img 2 evs c im c' im' ∧ c2Img.Loaded im' ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hs : (c2Img.decodeSLBlock pc n).isSome = true := by rw [hdec]; rfl
  have hg : (c2Img.decodeSLBlock pc n).get hs = ops := by simp [hdec]
  have h := coreExec_of_sl c2Img 2 pc n hload hnt hnp hpc hs (by rw [hg]; exact hpre)
  rw [hg] at h
  exact h

private theorem coreExec_castEvs {ci : CoreImg} {cid : CoreId}
    {e1 e2 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (h : CoreExec ci cid e1 c0 im0 c1 im1) (heq : e1 = e2) :
    CoreExec ci cid e2 c0 im0 c1 im1 :=
  heq ▸ h

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind

private theorem bv32_sub_one_eq_ofNat {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
  rw [show n + (2 ^ 32 - 1) = (n - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_bne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.ofNat 32 n != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at this; omega

private theorem bv32_srli31_toNat (x : BitVec 32) :
    (x.ushiftRight 31).toNat = x.toNat / 2 ^ 31 := by
  simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_strip_top_toNat (x : BitVec 32) :
    ((x <<< 1).ushiftRight 1).toNat = x.toNat % 2 ^ 31 := by
  have hx := x.isLt
  have h1 : (x <<< 1).toNat = (x.toNat * 2) % 2 ^ 32 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h2 : ((x <<< 1).ushiftRight 1).toNat = (x <<< 1).toNat / 2 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [h2, h1]; omega

private theorem bv32_srai31_toInt (x : BitVec 32) :
    (x.sshiftRight 31).toInt = if x.toInt < 0 then -1 else 0 := by
  have hlo := x.le_toInt; have hhi := x.toInt_lt
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  split <;> omega

private theorem bv32_toInt_eq_toNat_add_srai31 (x : BitVec 32) :
    x.toInt = (x.toNat : Int) + 2 ^ 32 * (x.sshiftRight 31).toInt := by
  rw [bv32_srai31_toInt, BitVec.toInt_eq_toNat_cond]
  have hx := x.isLt; split <;> split <;> omega

private theorem ite_bv1_toNat (c : Bool) :
    (if c then (1#32 : BitVec 32) else 0#32).toNat = if c then 1 else 0 := by
  cases c <;> rfl

private theorem bv32_add_carry_nat (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult b then 1 else 0) = a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · have hadd : (a + b).toNat = a.toNat + b.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
    have hult : (a + b).ult b = false := by
      simp only [BitVec.ult, hadd, decide_eq_false_iff_not]
      omega
    simp only [hult, Bool.false_eq_true, ↓reduceIte, hadd]
    omega
  · have hadd : (a + b).toNat = a.toNat + b.toNat - 2 ^ 32 := by
      rw [BitVec.toNat_add]
      omega
    have hult : (a + b).ult b = true := by
      simp only [BitVec.ult, hadd, decide_eq_true_eq]
      omega
    simp only [hult, ↓reduceIte, hadd]
    omega

private theorem int_mul_nonneg_bound {a b A B : Int}
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : 0 ≤ b) (hb2 : b ≤ B) (hA : 0 ≤ A) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h1 := Int.mul_le_mul_of_nonneg_right ha2 hb1
  have h2 := Int.mul_le_mul_of_nonneg_left hb2 hA
  have h3 := Int.mul_le_mul_of_nonneg_right ha1 hb1
  have h4 := Int.mul_le_mul_of_nonneg_left hb2 (show (0 : Int) ≤ A by omega)
  rw [Int.neg_mul] at h3
  exact ⟨by omega, by omega⟩

private theorem int_mul_sym_bound {a b A B : Int}
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -B ≤ b) (hb2 : b ≤ B) (hA : 0 ≤ A) (_hB : 0 ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  by_cases hb : 0 ≤ b
  · exact int_mul_nonneg_bound ha1 ha2 hb hb2 hA
  · have h := int_mul_nonneg_bound (a := -a) (b := -b) (A := A) (B := B)
      (by omega) (by omega) (by omega) (by omega) hA
    rw [Int.neg_mul_neg] at h
    exact h

private theorem bv32_mul_mulhsu_eq (s u : BitVec 32) :
    ((s * u).toNat : Int) + 2 ^ 32 * (Kraken.RISCV.rvMulhsu s u).toInt = s.toInt *
      (u.toNat : Int) := by
  have hs := s.le_toInt; have hs2 := s.toInt_lt; have hu := u.isLt
  have hlo : ((s * u).toNat : Int) = (s.toInt * (u.toNat : Int)) % (2 ^ 32 : Int) := by
    have hms : (s.toNat : Int) % (2 ^ 32 : Int) = s.toInt % (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hmul : ((s * u).toNat : Int) = ((s.toNat : Int) * (u.toNat : Int)) % (2 ^ 32 : Int) := by
      simp [BitVec.toNat_mul, Int.natCast_emod, Int.natCast_mul]
    rw [hmul, Int.mul_emod, hms, ← Int.mul_emod]
  have hhi : (Kraken.RISCV.rvMulhsu s u).toInt = (s.toInt * (u.toNat : Int)) / (2 ^ 32 : Int) := by
    have ⟨hprod_lo', hprod_hi'⟩ := int_mul_nonneg_bound (a := s.toInt) (b := (u.toNat : Int))
      (A := 2 ^ 31) (B := 2 ^ 32 - 1) (by omega) (by omega) (by omega) (by omega) (by decide)
    have hprod_lo : (-2 ^ 63 : Int) ≤ s.toInt * (u.toNat : Int) := by omega
    have hprod_hi : s.toInt * (u.toNat : Int) < 2 ^ 63 := by omega
    simp only [Kraken.RISCV.rvMulhsu]
    have hse : (s.signExtend 64).toInt = s.toInt := BitVec.toInt_signExtend_of_le (by omega)
    have hze : (u.zeroExtend 64).toInt = (u.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]
      split <;> omega
    have hpm : (s.signExtend (32 + 32) * u.zeroExtend (32 + 32)).toInt =
        s.toInt * (u.toNat : Int) := by
      rw [BitVec.toInt_mul, hse, hze, Int.bmod_eq_of_le (by omega) (by omega)]
    let P := s.signExtend (32 + 32) * u.zeroExtend (32 + 32)
    have hPNat : (P.extractLsb' 32 32).toNat = P.toNat / 2 ^ 32 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      have := P.isLt; exact Nat.mod_eq_of_lt (by omega)
    have hPI : P.toInt = s.toInt * (u.toNat : Int) := hpm
    rw [BitVec.toInt_eq_toNat_cond, hPNat]
    rw [BitVec.toInt_eq_toNat_cond] at hPI
    have hPLt := P.isLt
    split at hPI <;> split <;> omega
  rw [hlo, hhi]; omega

private theorem bv32_mul_mulh_eq (s t : BitVec 32) :
    ((s * t).toNat : Int) + 2 ^ 32 * (Kraken.RISCV.rvMulh s t).toInt = s.toInt * t.toInt := by
  have hs := s.le_toInt; have hs2 := s.toInt_lt; have ht := t.le_toInt; have ht2 := t.toInt_lt
  have hlo : ((s * t).toNat : Int) = (s.toInt * t.toInt) % (2 ^ 32 : Int) := by
    have hms : (s.toNat : Int) % (2 ^ 32 : Int) = s.toInt % (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hmt : (t.toNat : Int) % (2 ^ 32 : Int) = t.toInt % (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hmul : ((s * t).toNat : Int) = ((s.toNat : Int) * (t.toNat : Int)) % (2 ^ 32 : Int) := by
      simp [BitVec.toNat_mul, Int.natCast_emod, Int.natCast_mul]
    rw [hmul, Int.mul_emod, hms, hmt, ← Int.mul_emod]
  have hhi : (Kraken.RISCV.rvMulh s t).toInt = (s.toInt * t.toInt) / (2 ^ 32 : Int) := by
    have ⟨hprod_lo', hprod_hi'⟩ := int_mul_sym_bound (a := s.toInt) (b := t.toInt)
      (A := 2 ^ 31) (B :=
        2 ^ 31) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
    have hprod_lo : (-2 ^ 63 : Int) ≤ s.toInt * t.toInt := by omega
    have hprod_hi : s.toInt * t.toInt < 2 ^ 63 := by omega
    simp only [Kraken.RISCV.rvMulh]
    have hse1 : (s.signExtend 64).toInt = s.toInt := BitVec.toInt_signExtend_of_le (by omega)
    have hse2 : (t.signExtend 64).toInt = t.toInt := BitVec.toInt_signExtend_of_le (by omega)
    have hpm : (s.signExtend (32 + 32) * t.signExtend (32 + 32)).toInt = s.toInt * t.toInt := by
      rw [BitVec.toInt_mul, hse1, hse2, Int.bmod_eq_of_le (by omega) (by omega)]
    let P := s.signExtend (32 + 32) * t.signExtend (32 + 32)
    have hPNat : (P.extractLsb' 32 32).toNat = P.toNat / 2 ^ 32 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      have := P.isLt; exact Nat.mod_eq_of_lt (by omega)
    have hPI : P.toInt = s.toInt * t.toInt := hpm
    rw [BitVec.toInt_eq_toNat_cond, hPNat]
    rw [BitVec.toInt_eq_toNat_cond] at hPI
    have hPLt := P.isLt
    split at hPI <;> split <;> omega
  rw [hlo, hhi]; omega

private theorem readWords_writeWordsList (im : Imem) (base : BitVec 32) (ws : List (BitVec 32))
    (hHi : base.toNat + 4 * ws.length ≤ 0x1000) (hAl : base.toNat % 4 = 0) :
    readWords (writeWordsList im base ws) base ws.length = ws ∧
    imemAgreeOutside im (writeWordsList im base ws) (base.toNat / 4) (base.toNat / 4 +
      ws.length) := by
  induction ws generalizing im base with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons w rest ih =>
    simp only [List.length_cons] at hHi ⊢
    let im1 := im.writeWord (base.extractLsb' 2 10) w
    have h4 : (base + 4#32).toNat = base.toNat + 4 := addr_add_toNat (by omega)
    have ⟨hR, hA⟩ := ih im1 (base + 4#32) (by rw [h4]; omega) (by rw [h4]; omega)
    have hHead : (writeWordsList im1 (base + 4#32) rest).readWord (base.extractLsb' 2 10) = w := by
      have hOut : (base.extractLsb' 2 10).toNat < (base + 4#32).toNat / 4 ∨
          (base + 4#32).toNat / 4 + rest.length ≤ (base.extractLsb' 2 10).toNat :=
        Or.inl (by rw [addr_wordIdx_toNat (by omega), h4]; omega)
      rw [hA (base.extractLsb' 2 10) hOut]
      exact WordMem.readWord_writeWord_same im _ w
    constructor
    · change (writeWordsList im1 (base + 4#32) rest).readWord (base.extractLsb' 2 10) ::
          readWords (writeWordsList im1 (base + 4#32) rest) (base + 4#32) rest.length = w :: rest
      rw [hHead, hR]
    · intro idx hOut
      have hOut' : idx.toNat < (base + 4#32).toNat / 4 ∨
          (base + 4#32).toNat / 4 + rest.length ≤ idx.toNat := by
        rw [h4]
        omega
      change (writeWordsList im1 (base + 4#32) rest).readWord idx = im.readWord idx
      rw [hA idx hOut']
      apply WordMem.readWord_writeWord_ne
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [addr_wordIdx_toNat (by omega)] at h1
      omega

private theorem readWords_congr {im1 im2 : Imem} {base : BitVec 32} {n : Nat}
    (hHi : base.toNat + 4 * n ≤ 0x1000) (hAl : base.toNat % 4 = 0)
    (hEq : ∀ idx : BitVec 10, base.toNat / 4 ≤ idx.toNat → idx.toNat < base.toNat / 4 + n →
      im1.readWord idx = im2.readWord idx) :
    readWords im1 base n = readWords im2 base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readWords]
    have h0 : im1.readWord (base.extractLsb' 2 10) = im2.readWord (base.extractLsb' 2 10) :=
      hEq _ (by rw [addr_wordIdx_toNat (by omega)]; omega)
        (by rw [addr_wordIdx_toNat (by omega)]; omega)
    have h4 : (base + 4#32).toNat = base.toNat + 4 := addr_add_toNat (by omega)
    rw [h0, ih (by rw [h4]; omega) (by rw [h4]; omega) (fun idx h1 h2 =>
      hEq idx (by rw [h4] at h1; omega) (by rw [h4] at h2; omega))]

private theorem sg_de_mac_arith (u v d e c : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hc : c.toInt.natAbs ≤ 2 ^ 30) :
    let p0 := u * d
    let h0 := Kraken.RISCV.rvMulhsu u d
    let p1 := v * e
    let h1 := Kraken.RISCV.rvMulhsu v e
    let s1 := p0 + p1
    let k1 : BitVec 32 := if s1.ult p1 then 1#32 else 0#32
    let s := s1 + c
    let k2 : BitVec 32 := if s.ult c then 1#32 else 0#32
    let cOut := c.sshiftRight 31 + (h0 + h1) + k1 + k2
    cOut.toInt.natAbs ≤ 2 ^ 30 ∧
    u.toInt * (d.toNat : Int) + v.toInt * (e.toNat : Int) + c.toInt =
      (s.toNat : Int) + 2 ^ 32 * cOut.toInt := by
  have hm0 := bv32_mul_mulhsu_eq u d
  have hm1 := bv32_mul_mulhsu_eq v e
  have hcs := bv32_toInt_eq_toNat_add_srai31 c
  have h1a := bv32_add_carry_nat (u * d) (v * e)
  have h1b := bv32_add_carry_nat (u * d + v * e) c
  have hAbsU : (u.toInt * (d.toNat : Int)).natAbs ≤ u.toInt.natAbs * (2 ^ 32 - 1) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt d.isLt)
  have hAbsV : (v.toInt * (e.toNat : Int)).natAbs ≤ v.toInt.natAbs * (2 ^ 32 - 1) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt e.isLt)
  have hSumB : (u.toInt * (d.toNat : Int) + v.toInt * (e.toNat : Int) + c.toInt).natAbs ≤
      2 ^ 62 := by
    have h1 : (u.toInt.natAbs + v.toInt.natAbs) * (2 ^ 32 - 1) ≤ 2 ^ 30 * (2 ^ 32 - 1) :=
      Nat.mul_le_mul_right _ huv
    have h2 : u.toInt.natAbs * (2 ^ 32 - 1) + v.toInt.natAbs * (2 ^ 32 - 1) =
        (u.toInt.natAbs + v.toInt.natAbs) * (2 ^ 32 - 1) := (Nat.add_mul _ _ _).symm
    omega
  have hk1 : (if (u * d + v * e).ult (v * e) then (1#32 : BitVec 32) else 0#32).toInt =
      if (u * d + v * e).ult (v * e) then 1 else 0 := by split <;> rfl
  have hk2 : (if (u * d + v * e + c).ult c then (1#32 : BitVec 32) else 0#32).toInt =
      if (u * d + v * e + c).ult c then 1 else 0 := by split <;> rfl
  let hSum : Int := (c.sshiftRight 31).toInt + (Kraken.RISCV.rvMulhsu u d).toInt +
    (Kraken.RISCV.rvMulhsu v e).toInt +
    (if (u * d + v * e).ult (v * e) then (1#32 : BitVec 32) else 0#32).toInt +
    (if (u * d + v * e + c).ult c then (1#32 : BitVec 32) else 0#32).toInt
  have hExact : u.toInt * (d.toNat : Int) + v.toInt * (e.toNat : Int) + c.toInt =
      ((u * d + v * e + c).toNat : Int) + 2 ^ 32 * hSum := by
    clear hAbsU hAbsV hSumB huv hc
    dsimp only [hSum]
    rw [hk1, hk2]
    by_cases hc1 : (u * d + v * e).ult (v * e) = true <;>
      by_cases hc2 : (u * d + v * e + c).ult c = true <;>
      simp only [hc1, hc2, ↓reduceIte, Bool.false_eq_true] at h1a h1b ⊢ <;>
      omega
  have hSumFit : hSum.natAbs ≤ 2 ^ 30 := by
    have hsLt := (u * d + v * e + c).isLt
    have hSlo : -(2 ^ 62 : Int) ≤ u.toInt * (d.toNat : Int) + v.toInt * (e.toNat : Int) +
      c.toInt := by
      omega
    have hShi : u.toInt * (d.toNat : Int) + v.toInt * (e.toNat : Int) + c.toInt ≤ 2 ^ 62 := by
      omega
    have h1 : -(2 ^ 30 : Int) ≤ hSum := by omega
    have h2 : hSum ≤ 2 ^ 30 := by omega
    omega
  have hModEq :
      (c.sshiftRight 31 + (Kraken.RISCV.rvMulhsu u d + Kraken.RISCV.rvMulhsu v e) +
        (if (u * d + v * e).ult (v * e) then 1#32 else 0#32) +
        (if (u * d + v * e + c).ult c then 1#32 else 0#32)).toInt = hSum := by
    have hbmL : ∀ x y : Int, (x.bmod (2 ^ 32) + y).bmod (2 ^ 32) = (x + y).bmod (2 ^ 32) := by
      intro x y
      simp only [Int.bmod]
      omega
    have hbmR : ∀ x y : Int, (x + y.bmod (2 ^ 32)).bmod (2 ^ 32) = (x + y).bmod (2 ^ 32) := by
      intro x y
      simp only [Int.bmod]
      omega
    have hb1 : ∀ (a b c d e : BitVec 32),
        (a + (b + c) + d + e).toInt =
          (a.toInt + b.toInt + c.toInt + d.toInt + e.toInt).bmod (2 ^ 32) := by
      intro a b c d e
      rw [BitVec.toInt_add, BitVec.toInt_add, BitVec.toInt_add, BitVec.toInt_add,
        hbmL, hbmR, ← Int.add_assoc, Int.add_assoc _ d.toInt e.toInt, hbmL, ← Int.add_assoc]
    rw [hb1 (c.sshiftRight 31) (Kraken.RISCV.rvMulhsu u d) (Kraken.RISCV.rvMulhsu v e)
      (if (u * d + v * e).ult (v * e) then 1#32 else 0#32)
      (if (u * d + v * e + c).ult c then 1#32 else 0#32)]
    change hSum.bmod (2 ^ 32) = hSum
    exact Int.bmod_eq_of_le (by omega) (by omega)
  dsimp only
  rw [hModEq]
  exact ⟨hSumFit, hExact⟩

/-! ## 2. Decode Certificates & Loop Executors -/

private noncomputable def deProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x09c4, .imm .addi .x5 .x0 0, 2), (0x09c6, .imm .addi .x6 .x0 8, 2),
   (0x09c8, .bin .add .x7 .x0 .x10, 2), (0x09ca, .nop, 2)]

private noncomputable def deMacAOps : List (Nat × MiniOp3 × Nat) :=
  [(0x09cc, .lw .x13 .x11 0, 2), (0x09ce, .lw .x14 .x12 0, 2),
   (0x09d0, .bin .mul .x15 .x8 .x13, 4), (0x09d4, .bin .mulhsu .x3 .x8 .x13, 4),
   (0x09d8, .bin .mul .x13 .x9 .x14, 4), (0x09dc, .bin .mulhsu .x4 .x9 .x14, 4),
   (0x09e0, .bin .add .x15 .x15 .x13, 2), (0x09e2, .imm .addi .x11 .x11 4, 2)]

private noncomputable def deMacBOps : List (Nat × MiniOp3 × Nat) :=
  [(0x09e4, .bin .sltu .x13 .x15 .x13, 4), (0x09e8, .bin .add .x15 .x15 .x5, 2),
   (0x09ea, .imm .addi .x12 .x12 4, 2), (0x09ec, .bin .sltu .x14 .x15 .x5, 4),
   (0x09f0, .imm .srai .x5 .x5 31, 4), (0x09f4, .bin .add .x3 .x3 .x4, 2),
   (0x09f6, .bin .add .x5 .x5 .x3, 2), (0x09f8, .bin .add .x5 .x5 .x13, 2),
   (0x09fa, .bin .add .x5 .x5 .x14, 2), (0x09fc, .sw .x15 .x7 0, 4),
   (0x0a00, .imm .addi .x7 .x7 4, 2), (0x0a02, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def deCtrAOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0a08, .imm .srli .x13 .x15 31, 4), (0x0a0c, .imm .slli .x5 .x5 1, 2),
   (0x0a0e, .bin .or .x5 .x5 .x13, 4), (0x0a12, .imm .slli .x13 .x15 1, 4),
   (0x0a16, .imm .srli .x13 .x13 31, 2), (0x0a18, .imm .xori .x13 .x13 1, 4),
   (0x0a1c, .bin .sub .x5 .x5 .x13, 4)]

private noncomputable def deCtrBOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0a20, .imm .slli .x15 .x15 1, 2), (0x0a22, .imm .srli .x15 .x15 1, 2),
   (0x0a24, .imm .slli .x13 .x13 31, 2), (0x0a26, .bin .or .x15 .x15 .x13, 2),
   (0x0a28, .sw .x15 .x10 28, 2), (0x0a2a, .imm .addi .x13 .x0 19, 2),
   (0x0a2c, .bin .mul .x14 .x5 .x13, 4), (0x0a30, .bin .mulh .x15 .x5 .x13, 4),
   (0x0a34, .imm .srai .x3 .x15 31, 4), (0x0a38, .bin .add .x11 .x0 .x10, 2),
   (0x0a3a, .imm .addi .x5 .x0 0, 2), (0x0a3c, .imm .addi .x12 .x0 8, 2), (0x0a3e, .nop, 2)]

private noncomputable def deAddBodyOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0a40, .lw .x13 .x11 0, 2), (0x0a42, .bin .add .x13 .x13 .x14, 2),
   (0x0a44, .bin .sltu .x4 .x13 .x14, 4), (0x0a48, .bin .add .x13 .x13 .x5, 2),
   (0x0a4a, .sw .x13 .x11 0, 2), (0x0a4c, .bin .sltu .x6 .x13 .x5, 4),
   (0x0a50, .bin .add .x5 .x4 .x6, 4), (0x0a54, .bin .add .x14 .x0 .x15, 2),
   (0x0a56, .bin .add .x15 .x0 .x3, 2), (0x0a58, .imm .addi .x11 .x11 4, 2),
   (0x0a5a, .imm .addi .x12 .x12 (-1), 2)]

private theorem dePro_chk : c2Img.decodeSLBlock 0x09c4 4 = some deProOps := by decide
private theorem deMacA_chk : c2Img.decodeSLBlock 0x09cc 8 = some deMacAOps := by decide
private theorem deMacB_chk : c2Img.decodeSLBlock 0x09e4 12 = some deMacBOps := by decide
private theorem deMacBr_chk : c2Img.checkBranchAt 0x0a04 1 .x6 .x0 (-56) 4 = true := by decide
private theorem deCtrA_chk : c2Img.decodeSLBlock 0x0a08 7 = some deCtrAOps := by decide
private theorem deCtrB_chk : c2Img.decodeSLBlock 0x0a20 13 = some deCtrBOps := by decide
private theorem deAddBody_chk : c2Img.decodeSLBlock 0x0a40 11 = some deAddBodyOps := by decide
private theorem deAddBr_chk : c2Img.checkBranchAt 0x0a5c 1 .x12 .x0 (-28) 2 = true := by decide
private theorem deRet_chk : c2Img.checkRetAt 0x0a5e = true := by decide

@[expose] public section

def deMacStepEvs : List (BitVec 32 × CommEvent) :=
  c2LocEvs [0x09cc, 0x09ce, 0x09d0, 0x09d4, 0x09d8, 0x09dc, 0x09e0, 0x09e2, 0x09e4, 0x09e8,
    0x09ea, 0x09ec, 0x09f0, 0x09f4, 0x09f6, 0x09f8, 0x09fa, 0x09fc, 0x0a00, 0x0a02, 0x0a04]

def deMacLoopEvs : Nat → List (BitVec 32 × CommEvent)
  | 0 => []
  | k + 1 => deMacStepEvs ++ deMacLoopEvs k

def deAddStepEvs : List (BitVec 32 × CommEvent) :=
  c2LocEvs [0x0a40, 0x0a42, 0x0a44, 0x0a48, 0x0a4a, 0x0a4c, 0x0a50, 0x0a54, 0x0a56, 0x0a58,
    0x0a5a, 0x0a5c]

def deAddLoopEvs : Nat → List (BitVec 32 × CommEvent)
  | 0 => []
  | k + 1 => deAddStepEvs ++ deAddLoopEvs k

def c2SgUpdateDeEvs : List (BitVec 32 × CommEvent) :=
  c2LocEvs [0x09c4, 0x09c6, 0x09c8, 0x09ca] ++ deMacLoopEvs 8 ++
  c2LocEvs [0x0a08, 0x0a0c, 0x0a0e, 0x0a12, 0x0a16, 0x0a18, 0x0a1c, 0x0a20, 0x0a22, 0x0a24,
    0x0a26, 0x0a28, 0x0a2a, 0x0a2c, 0x0a30, 0x0a34, 0x0a38, 0x0a3a, 0x0a3c, 0x0a3e] ++
  deAddLoopEvs 8 ++ c2LocEvs [0x0a5e]

end

private theorem de_mac_loop_exec {ra sp u v out0 x26 x27 : BitVec 32}
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    ∀ (n : Nat) (_hn : 1 ≤ n) (_hnLt : n < 2 ^ 32)
      (im : Imem) (dPtr ePtr dst c x3 x4 x13 x14 x15 : BitVec 32)
      (_hload : c2Img.Loaded im)
      (_hdHi : dPtr.toNat + 4 * n ≤ 0x1000) (_hdAl : dPtr.toNat % 4 = 0)
      (_heHi : ePtr.toNat + 4 * n ≤ 0x1000) (_heAl : ePtr.toNat % 4 = 0)
      (_hoLo : 0x0F3C ≤ dst.toNat) (_hoHi : dst.toNat + 4 * n ≤ 0x1000) (_hoAl : dst.toNat % 4 = 0)
      (_hDisjD : dst.toNat + 4 * n ≤ dPtr.toNat ∨ dPtr.toNat + 4 * n ≤ dst.toNat)
      (_hDisjE : dst.toNat + 4 * n ≤ ePtr.toNat ∨ ePtr.toNat + 4 * n ≤ dst.toNat)
      (_hc : c.toInt.natAbs ≤ 2 ^ 30),
    ∃ (ws : List (BitVec 32)) (cOut wLast x3' x4' x13' x14' : BitVec 32),
      ws.length = n ∧
      CoreExec c2Img 2 (deMacLoopEvs n)
        ⟨0x09cc#32, ⟨ra, sp, x3, x4, c, BitVec.ofNat 32 n, dst, u, v, out0, dPtr, ePtr,
          x13, x14, x15⟩, x26, x27, false, none⟩ im
        ⟨0x0a08#32, ⟨ra, sp, x3', x4', cOut, 0#32, dst + BitVec.ofNat 32 (4 * n), u, v, out0,
          dPtr + BitVec.ofNat 32 (4 * n), ePtr + BitVec.ofNat 32 (4 * n),
          x13', x14', wLast⟩, x26, x27, false, none⟩
        (writeWordsList im dst ws) ∧
      c2Img.Loaded (writeWordsList im dst ws) ∧
      cOut.toInt.natAbs ≤ 2 ^ 30 ∧
      ws.getLastD 0#32 = wLast ∧
      u.toInt * (limbs32Val (readWords im dPtr n) : Int) +
        v.toInt * (limbs32Val (readWords im ePtr n) : Int) + c.toInt =
        (limbs32Val ws : Int) + 2 ^ (32 * n) * cOut.toInt := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    intro _ hnLt im dPtr ePtr dst c x3 x4 x13 x14 x15 hload hdHi hdAl heHi heAl hoLo hoHi hoAl
      hDisjD hDisjE hc
    have hLocD : isLocalWordAddr (dPtr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hdAl⟩
    have hLocE : isLocalWordAddr (ePtr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, heAl⟩
    have hStkO : c2Img.isStackAddr (dst + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by dsimp [c2Img]; omega, by omega, hoAl⟩
    obtain ⟨heA, _, _, _⟩ := c2_coreExec_of_sl_eq 0x09cc 8 deMacAOps deMacA_chk
      (c := ⟨0x09cc#32, ⟨ra, sp, x3, x4, c, BitVec.ofNat 32 (k + 1), dst, u, v, out0, dPtr, ePtr,
        x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
      (by dsimp only [deMacAOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
            evalBinOp, BioRegs.set, BioRegs.get]
          exact ⟨hLocD, hLocE, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [deMacAOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
      BioRegs.set, BioRegs.get] at heA
    simp only [
      show (0x09cc#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 =
        0x09e4#32 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, BitVec.add_zero] at heA
    let dw := im.readWord (dPtr.extractLsb' 2 10)
    let ew := im.readWord (ePtr.extractLsb' 2 10)
    let p0 := u * dw
    let h0 := Kraken.RISCV.rvMulhsu u dw
    let p1 := v * ew
    let h1 := Kraken.RISCV.rvMulhsu v ew
    let s1 := p0 + p1
    obtain ⟨heB, hld1, _, _⟩ := c2_coreExec_of_sl_eq 0x09e4 12 deMacBOps deMacB_chk
      (c := ⟨0x09e4#32, ⟨ra, sp, h0, h1, c, BitVec.ofNat 32 (k + 1), dst, u, v, out0,
        dPtr + 4#32, ePtr, p1, ew, s1⟩, x26, x27, false, none⟩)
      (im := im) (inVals := []) hload rfl rfl rfl
      (by dsimp only [deMacBOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
            evalBinOp, evalImmOp3, BioRegs.set, BioRegs.get]
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            hStkO, trivial, trivial, trivial⟩)
    dsimp only [deMacBOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
      BioRegs.set, BioRegs.get] at heB hld1
    simp only [
      show (0x09e4#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 +
        2#32 + 4#32 + 2#32 + 2#32 = 0x0a04#32 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      show (31 : Int64).toBitVec.toNat = 31 from rfl,
      BitVec.add_zero, bv32_sub_one_eq_ofNat (Nat.succ_pos k) hnLt] at heB hld1
    let k1 : BitVec 32 := if s1.ult p1 then 1#32 else 0#32
    let sw := s1 + c
    let k2 : BitVec 32 := if sw.ult c then 1#32 else 0#32
    let c1 := c.sshiftRight 31 + (h0 + h1) + k1 + k2
    have ⟨hc1B, hStepEq⟩ := sg_de_mac_arith u v dw ew c huv hc
    let im1 := im.writeWord (dst.extractLsb' 2 10) sw
    have hBr := coreExec_branch_tgt c2Img 2 (c := ⟨0x0a04#32,
      ⟨ra, sp, h0 + h1, h1, c1, BitVec.ofNat 32 k, dst + 4#32, u, v, out0,
        dPtr + 4#32, ePtr + 4#32, k1, k2, sw⟩, x26, x27, false, none⟩) (im := im1)
      0x0a04 1 .x6 .x0 (-56) 4 0x09cc#32 0x0a08#32 deMacBr_chk (by decide) (by decide)
      hld1 rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases k with
    | zero =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨[sw], c1, sw, h0 + h1, h1, k1, k2, rfl,
        coreExec_castEvs ((heA.trans heB).trans hBr) ?_, hld1, hc1B, rfl, ?_⟩
      · simp only [deMacLoopEvs, deMacStepEvs, c2LocEvs, List.map, List.append_nil,
          List.cons_append, List.nil_append]
      · simp only [readWords, limbs32Val, Nat.mul_zero, Nat.add_zero]
        exact hStepEq
    | succ k' =>
      simp only [bv32_ofNat_bne_zero (Nat.succ_pos k') (by omega), ↓reduceIte] at hBr
      have hd4 : (dPtr + 4#32).toNat = dPtr.toNat + 4 := addr_add_toNat (by omega)
      have he4 : (ePtr + 4#32).toNat = ePtr.toNat + 4 := addr_add_toNat (by omega)
      have ho4 : (dst + 4#32).toNat = dst.toNat + 4 := addr_add_toNat (by omega)
      have hDD' : (dst + 4#32).toNat + 4 * (k' + 1) ≤ (dPtr + 4#32).toNat ∨
          (dPtr + 4#32).toNat + 4 * (k' + 1) ≤ (dst + 4#32).toNat := by
        rcases hDisjD with hL | hR
        · exact Or.inl (by rw [hd4, ho4]; omega)
        · exact Or.inr (by rw [hd4, ho4]; omega)
      have hDE' : (dst + 4#32).toNat + 4 * (k' + 1) ≤ (ePtr + 4#32).toNat ∨
          (ePtr + 4#32).toNat + 4 * (k' + 1) ≤ (dst + 4#32).toNat := by
        rcases hDisjE with hL | hR
        · exact Or.inl (by rw [he4, ho4]; omega)
        · exact Or.inr (by rw [he4, ho4]; omega)
      obtain ⟨wsRest, cOut, wLast, x3', x4', x13', x14', hLenR, heRest, hld2, hcOutB, hLast,
        hTailEq⟩ := ih (Nat.succ_pos k') (by omega) im1 (dPtr + 4#32) (ePtr + 4#32) (dst + 4#32)
        c1 (h0 + h1) h1 k1 k2 sw hld1 (by rw [hd4]; omega) (by rw [hd4]; omega)
        (by rw [he4]; omega) (by rw [he4]; omega) (by rw [ho4]; omega) (by rw [ho4]; omega)
        (by rw [ho4]; omega) hDD' hDE' hc1B
      have hRwD : readWords im1 (dPtr + 4#32) (k' + 1) = readWords im (dPtr + 4#32) (k' + 1) := by
        apply readWords_congr (by rw [hd4]; omega) (by rw [hd4]; omega)
        intro idx h1 h2
        apply WordMem.readWord_writeWord_ne
        intro heq
        have hEq := congrArg BitVec.toNat heq
        rw [addr_wordIdx_toNat (by omega)] at hEq
        rw [hd4] at h1 h2
        rcases hDisjD with hL | hR <;> omega
      have hRwE : readWords im1 (ePtr + 4#32) (k' + 1) = readWords im (ePtr + 4#32) (k' + 1) := by
        apply readWords_congr (by rw [he4]; omega) (by rw [he4]; omega)
        intro idx h1 h2
        apply WordMem.readWord_writeWord_ne
        intro heq
        have hEq := congrArg BitVec.toNat heq
        rw [addr_wordIdx_toNat (by omega)] at hEq
        rw [he4] at h1 h2
        rcases hDisjE with hL | hR <;> omega
      rw [hRwD, hRwE] at hTailEq
      have hPtrAdd : ∀ (p : BitVec 32), p + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) =
          p + BitVec.ofNat 32 (4 * (k' + 1 + 1)) := by
        intro p
        rw [bv32_add_assoc_const]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hPtrAdd dst, hPtrAdd dPtr, hPtrAdd ePtr] at heRest
      refine ⟨sw :: wsRest, cOut, wLast, x3', x4', x13', x14', by simp [hLenR],
        coreExec_castEvs (((heA.trans heB).trans hBr).trans heRest) ?_, hld2, hcOutB,
        by
          cases wsRest with
          | nil => simp at hLenR
          | cons _ _ => exact hLast, ?_⟩
      · simp only [deMacLoopEvs, deMacStepEvs, c2LocEvs, List.map, List.cons_append,
          List.nil_append]
      · change u.toInt * (limbs32Val (dw :: readWords im (dPtr + 4#32) (k' + 1)) : Int) +
            v.toInt * (limbs32Val (ew :: readWords im (ePtr + 4#32) (k' + 1)) : Int) + c.toInt = _
        simp only [limbs32Val, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
          show ((2 : Nat) : Int) = 2 from rfl]
        have hPow : (2 : Int) ^ (32 * (k' + 1 + 1)) = 2 ^ 32 * 2 ^ (32 * (k' + 1)) := by
          rw [← Int.pow_add]; congr 1; omega
        rw [hPow]
        have hM := congrArg (2 ^ 32 * ·) hTailEq
        simp only [Int.mul_add, ← Int.mul_assoc] at hM
        have h1 : u.toInt * ((dw.toNat : Int) + 2 ^ 32 * (limbs32Val (readWords im (dPtr +
          4#32) (k' + 1)) : Int)) +
            v.toInt * ((ew.toNat : Int) + 2 ^ 32 * (limbs32Val (readWords im (ePtr + 4#32) (k' +
              1)) : Int)) +
            c.toInt =
            (u.toInt * (dw.toNat : Int) + v.toInt * (ew.toNat : Int) + c.toInt) +
            2 ^ 32 * (u.toInt * (limbs32Val (readWords im (dPtr + 4#32) (k' + 1)) : Int) +
              v.toInt * (limbs32Val (readWords im (ePtr + 4#32) (k' + 1)) : Int)) := by grind
        rw [h1, hStepEq]
        have hSwEq : ((u * dw + v * ew + c).toNat : Int) = (sw.toNat : Int) := rfl
        have hC1Eq : (c.sshiftRight 31 + (Kraken.RISCV.rvMulhsu u dw + Kraken.RISCV.rvMulhsu v ew) +
            (if (u * dw + v * ew).ult (v * ew) then 1#32 else 0#32) +
            (if (u * dw + v * ew + c).ult c then 1#32 else 0#32)).toInt = c1.toInt := rfl
        rw [hSwEq, hC1Eq, Int.mul_assoc (2 ^ 32 : Int)]
        rw [Int.mul_assoc (2 ^ 32 : Int)] at hM
        omega

private def addVecCarry (cin : BitVec 32) : List (BitVec 32) → List (BitVec 32) →
    List (BitVec 32) × BitVec 32
  | [], _ => ([], cin)
  | _, [] => ([], cin)
  | a :: as, b :: bs =>
    let s1 := a + b
    let k1 : BitVec 32 := if s1.ult b then 1#32 else 0#32
    let s2 := s1 + cin
    let k2 : BitVec 32 := if s2.ult cin then 1#32 else 0#32
    let (out, cout) := addVecCarry (k1 + k2) as bs
    (s2 :: out, cout)

private theorem addVecCarry_length (cin : BitVec 32) (as bs : List (BitVec 32))
    (h : as.length = bs.length) : (addVecCarry cin as bs).1.length = as.length := by
  induction as generalizing cin bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil => cases h
    | cons b bs => simp only [addVecCarry, List.length_cons, ih _ _ (Nat.succ.inj h)]

private theorem addVecCarry_val (cin : BitVec 32) (hcin : cin.toNat ≤ 1)
    (as bs : List (BitVec 32)) (h : as.length = bs.length) :
    let r := addVecCarry cin as bs
    limbs32Val r.1 + 2 ^ (32 * as.length) * r.2.toNat =
      limbs32Val as + limbs32Val bs + cin.toNat := by
  induction as generalizing cin bs with
  | nil =>
    cases bs with
    | nil => simp [addVecCarry, limbs32Val]
    | cons _ _ => cases h
  | cons a as ih =>
    cases bs with
    | nil => cases h
    | cons b bs =>
      have h1 := bv32_add_carry_nat a b
      have h2 := bv32_add_carry_nat (a + b) cin
      let k1 : BitVec 32 := if (a + b).ult b then 1#32 else 0#32
      let k2 : BitVec 32 := if (a + b + cin).ult cin then 1#32 else 0#32
      have hk1 : k1.toNat = if (a + b).ult b then 1 else 0 := ite_bv1_toNat _
      have hk2 : k2.toNat = if (a + b + cin).ult cin then 1 else 0 := ite_bv1_toNat _
      have hkSum : (k1 + k2).toNat = k1.toNat + k2.toNat ∧ (k1 + k2).toNat ≤ 1 := by
        have ha := a.isLt; have hb := b.isLt
        have hTot : (a + b + cin).toNat + 2 ^ 32 * (k1.toNat + k2.toNat) =
            a.toNat + b.toNat + cin.toNat := by omega
        have hle1 : k1.toNat + k2.toNat ≤ 1 := by omega
        have hadd : (k1 + k2).toNat = k1.toNat + k2.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        exact ⟨hadd, by omega⟩
      have hTail := ih (k1 + k2) hkSum.2 bs (Nat.succ.inj h)
      simp only [addVecCarry, limbs32Val, List.length_cons] at hTail ⊢
      rcases hRec : addVecCarry (k1 + k2) as bs with ⟨o, cout⟩
      rw [hRec] at hTail
      dsimp only at hTail ⊢
      have hPow : 2 ^ (32 * (as.length + 1)) = 2 ^ 32 * 2 ^ (32 * as.length) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [hPow, Nat.mul_assoc]
      have hM : 2 ^ 32 * limbs32Val o + 2 ^ 32 * (2 ^ (32 * as.length) * cout.toNat) =
          2 ^ 32 * (limbs32Val as + limbs32Val bs) + 2 ^ 32 * (k1 + k2).toNat := by
        rw [← Nat.mul_add, ← Nat.mul_add, hTail]
      rw [Nat.mul_add] at hM
      omega

private def shiftAddend (a4 a5 gp : BitVec 32) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => a4 :: shiftAddend a5 gp gp n

private theorem shiftAddend_length (a4 a5 gp : BitVec 32) (n : Nat) :
    (shiftAddend a4 a5 gp n).length = n := by
  induction n generalizing a4 a5 with
  | zero => rfl
  | succ k ih => simp [shiftAddend, ih]

private theorem de_add_loop_exec {ra sp gp x7 x8 x9 a0 x26 x27 : BitVec 32} :
    ∀ (n : Nat) (_hn : 1 ≤ n) (_hnLt : n < 2 ^ 32)
      (im : Imem) (ptr cin a4 a5 x4 x6 x13 : BitVec 32)
      (_hload : c2Img.Loaded im)
      (_hLo : 0x0F3C ≤ ptr.toNat) (_hHi : ptr.toNat + 4 * n ≤ 0x1000) (_hAl : ptr.toNat % 4 = 0),
    let r := addVecCarry cin (readWords im ptr n) (shiftAddend a4 a5 gp n)
    ∃ cOut a4' a5' x4' x6' x13',
      CoreExec c2Img 2 (deAddLoopEvs n)
        ⟨0x0a40#32, ⟨ra, sp, gp, x4, cin, x6, x7, x8, x9, a0, ptr, BitVec.ofNat 32 n,
          x13, a4, a5⟩, x26, x27, false, none⟩ im
        ⟨0x0a5e#32, ⟨ra, sp, gp, x4', cOut, x6', x7, x8, x9, a0, ptr + BitVec.ofNat 32 (4 * n),
          0#32, x13', a4', a5'⟩, x26, x27, false, none⟩
        (writeWordsList im ptr r.1) ∧ c2Img.Loaded (writeWordsList im ptr r.1) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    intro _ hnLt im ptr cin a4 a5 x4 x6 x13 hload hLo hHi hAl
    have hLoc : isLocalWordAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by omega, hAl⟩
    have hStk : c2Img.isStackAddr (ptr + (0 : Int64).toBitVec.setWidth 32) := by
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact ⟨by dsimp [c2Img]; omega, by omega, hAl⟩
    obtain ⟨heB, hld1, _, _⟩ := c2_coreExec_of_sl_eq 0x0a40 11 deAddBodyOps deAddBody_chk
      (c := ⟨0x0a40#32, ⟨ra, sp, gp, x4, cin, x6, x7, x8, x9, a0, ptr, BitVec.ofNat 32 (k + 1),
        x13, a4, a5⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
      (by dsimp only [deAddBodyOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
            evalBinOp, evalImmOp3, BioRegs.set, BioRegs.get]
          exact ⟨hLoc, trivial, trivial, trivial, hStk, trivial, trivial, trivial, trivial, trivial,
            trivial, trivial⟩)
    dsimp only [deAddBodyOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
      BioRegs.set, BioRegs.get] at heB hld1
    simp only [
      show (0x0a40#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 +
        2#32 + 2#32 + 2#32 = 0x0a5c#32 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      BitVec.add_zero, BitVec.zero_add,
      bv32_sub_one_eq_ofNat (Nat.succ_pos k) hnLt] at heB hld1
    let w := im.readWord (ptr.extractLsb' 2 10)
    let s1 := w + a4
    let k1 : BitVec 32 := if s1.ult a4 then 1#32 else 0#32
    let s2 := s1 + cin
    let k2 : BitVec 32 := if s2.ult cin then 1#32 else 0#32
    let im1 := im.writeWord (ptr.extractLsb' 2 10) s2
    have hBr := coreExec_branch_tgt c2Img 2 (c := ⟨0x0a5c#32,
      ⟨ra, sp, gp, k1, k1 + k2, k2, x7, x8, x9, a0, ptr + 4#32, BitVec.ofNat 32 k,
        s2, a5, gp⟩, x26, x27, false, none⟩) (im := im1)
      0x0a5c 1 .x12 .x0 (-28) 2 0x0a40#32 0x0a5e#32 deAddBr_chk (by decide) (by decide)
      hld1 rfl rfl rfl
    simp only [branchTaken, getSReg, BioRegs.get] at hBr
    cases k with
    | zero =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨k1 + k2, a5, gp, k1, k2, s2, coreExec_castEvs (heB.trans hBr) ?_, hld1⟩
      simp only [deAddLoopEvs, deAddStepEvs, c2LocEvs, List.map, List.append_nil,
        List.cons_append, List.nil_append]
    | succ k' =>
      simp only [bv32_ofNat_bne_zero (Nat.succ_pos k') (by omega), ↓reduceIte] at hBr
      have h4 : (ptr + 4#32).toNat = ptr.toNat + 4 := addr_add_toNat (by omega)
      obtain ⟨cOut, a4', a5', x4', x6', x13', heRest, hld2⟩ :=
        ih (Nat.succ_pos k') (by omega) im1 (ptr + 4#32) (k1 + k2) a5 gp k1 k2 s2 hld1
          (by rw [h4]; omega) (by rw [h4]; omega) (by rw [h4]; omega)
      have hRwEq : readWords im1 (ptr + 4#32) (k' + 1) = readWords im (ptr + 4#32) (k' + 1) := by
        apply readWords_congr (by rw [h4]; omega) (by rw [h4]; omega)
        intro idx h1 h2
        apply WordMem.readWord_writeWord_ne
        intro heq
        have hEq := congrArg BitVec.toNat heq
        rw [addr_wordIdx_toNat (by omega)] at hEq
        rw [h4] at h1
        omega
      rw [hRwEq] at heRest hld2
      have hPtrEq : ptr + 4#32 + BitVec.ofNat 32 (4 * (k' + 1)) =
          ptr + BitVec.ofNat 32 (4 * (k' + 1 + 1)) := by
        rw [bv32_add_assoc_const]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hPtrEq] at heRest
      refine ⟨cOut, a4', a5', x4', x6', x13', coreExec_castEvs ((heB.trans hBr).trans heRest) ?_,
        hld2⟩
      simp only [deAddLoopEvs, deAddStepEvs, c2LocEvs, List.map, List.cons_append,
        List.nil_append]

/-! ## 3. Centering & Two's-Complement `19 * q` Arithmetic Helpers -/

private theorem shiftAddend8_mod256 (q : BitVec 32) :
    let a4 := q * 19#32
    let a5 := Kraken.RISCV.rvMulh q 19#32
    let gp := a5.sshiftRight 31
    (limbs32Val (shiftAddend a4 a5 gp 8) : Int) = (19 * q.toInt) % (2 ^ 256 : Int) := by
  have hm := bv32_mul_mulh_eq q 19#32
  have h19 : (19#32 : BitVec 32).toInt = 19 := rfl
  rw [h19] at hm
  let a4 := q * 19#32
  let a5 := Kraken.RISCV.rvMulh q 19#32
  let gp := a5.sshiftRight 31
  have hqLo := q.le_toInt
  have hqHi := q.toInt_lt
  have ha4Lt := a4.isLt
  have ha5B : -10 ≤ a5.toInt ∧ a5.toInt < 10 := by
    dsimp only [a5, a4] at ha4Lt ⊢
    omega
  have hVal : (limbs32Val (shiftAddend a4 a5 gp 8) : Int) =
      (a4.toNat : Int) + 2 ^ 32 * (a5.toNat : Int) +
      2 ^ 64 * (gp.toNat : Int) *
        (1 + 2 ^ 32 * (1 + 2 ^ 32 * (1 + 2 ^ 32 * (1 + 2 ^ 32 * (1 + 2 ^ 32))))) := by
    simp only [shiftAddend, limbs32Val, Nat.mul_zero, Nat.add_zero,
      Int.natCast_add, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
    grind
  dsimp only
  change (limbs32Val (shiftAddend a4 a5 gp 8) : Int) = (19 * q.toInt) % (2 ^ 256 : Int)
  rw [hVal]
  by_cases hneg : a5.toInt < 0
  · have hgp : gp = 0xffffffff#32 := by
      dsimp only [gp]
      apply BitVec.eq_of_toInt_eq
      simp only [bv32_srai31_toInt, hneg, ↓reduceIte]
      rfl
    have hgpN : (gp.toNat : Int) = 2 ^ 32 - 1 := by
      rw [hgp]
      rfl
    have ha5N : (a5.toNat : Int) = a5.toInt + 2 ^ 32 := by
      rw [BitVec.toInt_eq_toNat_cond] at hneg ⊢
      have := a5.isLt
      split at hneg <;> omega
    have hGeom : (2 ^ 64 : Int) * (2 ^ 32 - 1) *
        (1 + 2 ^ 32 * (1 + 2 ^ 32 * (1 + 2 ^ 32 * (1 + 2 ^ 32 * (1 + 2 ^ 32))))) =
        2 ^ 256 - 2 ^ 64 := by decide
    rw [hgpN, hGeom, ha5N]
    have hEq : (a4.toNat : Int) + 2 ^ 32 * (a5.toInt + 2 ^ 32) + (2 ^ 256 - 2 ^ 64) =
        19 * q.toInt + 2 ^ 256 := by
      dsimp only [a4, a5]
      have h64 : (2 ^ 32 : Int) * 2 ^ 32 = 2 ^ 64 := by decide
      grind
    rw [hEq]
    have hRng : 0 ≤ 19 * q.toInt + 2 ^ 256 ∧ 19 * q.toInt + 2 ^ 256 < 2 ^ 256 := by
      have : (2 ^ 64 : Int) < 2 ^ 256 := by decide
      omega
    rw [← Int.add_emod_right _ (2 ^ 256), Int.emod_eq_of_lt hRng.1 hRng.2]
  · have hgp : gp = 0#32 := by
      dsimp only [gp]
      apply BitVec.eq_of_toInt_eq
      simp only [bv32_srai31_toInt, hneg, ↓reduceIte]
      rfl
    have hgpN : (gp.toNat : Int) = 0 := by
      rw [hgp]
      rfl
    have ha5N : (a5.toNat : Int) = a5.toInt := by
      rw [BitVec.toInt_eq_toNat_cond] at hneg ⊢
      have := a5.isLt
      split at hneg <;> omega
    rw [hgpN, Int.mul_zero, Int.zero_mul, Int.add_zero, ha5N]
    have hEq : (a4.toNat : Int) + 2 ^ 32 * a5.toInt = 19 * q.toInt := by
      dsimp only [a4, a5]
      grind
    rw [hEq]
    have hRng : 0 ≤ 19 * q.toInt ∧ 19 * q.toInt < 2 ^ 256 := by
      have : (2 ^ 64 : Int) < 2 ^ 256 := by decide
      omega
    exact (Int.emod_eq_of_lt hRng.1 hRng.2).symm

private theorem de_center_arith {u v c8 w7 : BitVec 32} {dN eN : Nat}
    {y0 y1 y2 y3 y4 y5 y6 : BitVec 32}
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hBd : sgDeBound dN) (hBe : sgDeBound eN)
    (hMacS : u.toInt * (dN : Int) + v.toInt * (eN : Int) =
      (limbs32Val [y0, y1, y2, y3, y4, y5, y6, w7] : Int) + 2 ^ 256 * c8.toInt) :
    let addPbv : BitVec 32 := ((w7 <<< 1).ushiftRight 31) ^^^ 1#32
    let qbv : BitVec 32 := ((c8 <<< 1) ||| w7.ushiftRight 31) - addPbv
    let w7' : BitVec 32 := ((w7 <<< 1).ushiftRight 1) ||| (addPbv <<< 31)
    let (a', q) := sgUpdateDeCenter u.toInt v.toInt dN eN
    (limbs32Val [y0, y1, y2, y3, y4, y5, y6, w7'] : Int) = a' ∧ qbv.toInt = q := by
  dsimp only
  let S : Int := u.toInt * (dN : Int) + v.toInt * (eN : Int)
  let addPbv : BitVec 32 := ((w7 <<< 1).ushiftRight 31) ^^^ 1#32
  let b31 : BitVec 32 := w7.ushiftRight 31
  let q0bv : BitVec 32 := (c8 <<< 1) ||| b31
  let qbv : BitVec 32 := q0bv - addPbv
  let w7' : BitVec 32 := ((w7 <<< 1).ushiftRight 1) ||| (addPbv <<< 31)
  have hSBnd : S.natAbs < (7 * 2 ^ 27) * 2 ^ 256 := by
    unfold sgDeBound at hBd hBe
    have h1 := Nat.mul_le_mul_left u.toInt.natAbs (Nat.le_sub_one_of_lt hBd)
    have h2 := Nat.mul_le_mul_left v.toInt.natAbs (Nat.le_sub_one_of_lt hBe)
    have h3 := Nat.mul_le_mul_right (7 * 2 ^ 253 - 1) huv
    have h4 := Int.natAbs_mul u.toInt (dN : Int)
    have h5 := Int.natAbs_mul v.toInt (eN : Int)
    rw [Int.natAbs_natCast] at h4 h5
    have h6 : 2 ^ 30 * (7 * 2 ^ 253) = (7 * 2 ^ 27) * 2 ^ 256 := by
      have h30 : 2 ^ 30 = 2 ^ 27 * 2 ^ 3 := by decide
      have h256 : 2 ^ 3 * 2 ^ 253 = 2 ^ 256 := by rw [← Nat.pow_add]
      rw [h30, Nat.mul_left_comm (2 ^ 27 * 2 ^ 3), Nat.mul_assoc (2 ^ 27), h256, ← Nat.mul_assoc]
    have h7 : (u.toInt.natAbs + v.toInt.natAbs) * (7 * 2 ^ 253 - 1) =
        u.toInt.natAbs * (7 * 2 ^ 253 - 1) + v.toInt.natAbs * (7 * 2 ^ 253 - 1) :=
      Nat.add_mul _ _ _
    have h8 : 0 < 2 ^ 30 := by decide
    have h9 : 2 ^ 30 * (7 * 2 ^ 253 - 1) < 2 ^ 30 * (7 * 2 ^ 253) := by
      have : 0 < 2 ^ 253 := Nat.pow_pos (by decide)
      exact Nat.mul_lt_mul_of_pos_left (by omega) h8
    have hTri : S.natAbs ≤ (u.toInt * (dN : Int)).natAbs + (v.toInt * (eN : Int)).natAbs :=
      Int.natAbs_add_le _ _
    omega
  let lo7 : Nat := y0.toNat + 2 ^ 32 * (y1.toNat + 2 ^ 32 * (y2.toNat + 2 ^ 32 *
    (y3.toNat + 2 ^ 32 * (y4.toNat + 2 ^ 32 * (y5.toNat + 2 ^ 32 * y6.toNat)))))
  have hLo7Lt : lo7 < 2 ^ 224 := by
    have hStep : ∀ {a b B : Nat}, a < 2 ^ 32 → b < B → a + 2 ^ 32 * b < 2 ^ 32 * B := by omega
    have h6 := hStep y5.isLt y6.isLt; have h5 := hStep y4.isLt h6; have h4 := hStep y3.isLt h5
    have h3 := hStep y2.isLt h4; have h2 := hStep y1.isLt h3; have h1 := hStep y0.isLt h2
    simpa only [lo7, ← Nat.pow_add] using h1
  have hFlat : ∀ (x : BitVec 32), limbs32Val [y0, y1, y2, y3, y4, y5, y6, x] =
      lo7 + 2 ^ 224 * x.toNat := by
    intro x
    simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
    have hMul : ∀ (c a b : Nat), c * (a + b) = c * a + c * b := Nat.mul_add
    simp only [lo7, hMul, ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.pow_add]
  have hWs1Lt : limbs32Val [y0, y1, y2, y3, y4, y5, y6, w7] < 2 ^ 256 := by
    rw [hFlat w7]
    have hw7 := w7.isLt
    have h256 : 2 ^ 224 * 2 ^ 32 = 2 ^ 256 := by simp only [← Nat.pow_add]
    have h1 : 2 ^ 224 * w7.toNat + 2 ^ 224 ≤ 2 ^ 224 * 2 ^ 32 := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hc8Fit : -7 * 2 ^ 27 - 1 ≤ c8.toInt ∧ c8.toInt < 7 * 2 ^ 27 := by
    have hS1 : -((7 * 2 ^ 27 : Int) * 2 ^ 256) < S ∧ S < (7 * 2 ^ 27 : Int) * 2 ^ 256 := by omega
    have hPos : (0 : Int) < 2 ^ 256 := Int.pow_pos (by decide)
    have hLt : (limbs32Val [y0, y1, y2, y3, y4, y5, y6, w7] : Int) < 2 ^ 256 :=
      Int.ofNat_lt.mpr hWs1Lt
    constructor
    · by_cases h : -7 * 2 ^ 27 - 1 ≤ c8.toInt
      · exact h
      · exfalso
        have h1 : 2 ^ 256 * c8.toInt ≤ (-7 * 2 ^ 27 - 2) * 2 ^ 256 := by
          rw [Int.mul_comm (2 ^ 256)]
          exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h2 : (-7 * 2 ^ 27 - 2) * 2 ^ 256 + 2 ^ 256 ≤ -(7 * 2 ^ 27) * 2 ^ 256 := by
          have := Int.mul_le_mul_of_nonneg_right
            (show (-7 * 2 ^ 27 - 1 : Int) ≤ -(7 * 2 ^ 27) by omega) (by omega : (0 : Int) ≤ 2 ^ 256)
          omega
        omega
    · by_cases h : c8.toInt < 7 * 2 ^ 27
      · exact h
      · exfalso
        have h1 : (7 * 2 ^ 27 : Int) * 2 ^ 256 ≤ 2 ^ 256 * c8.toInt := by
          rw [Int.mul_comm (2 ^ 256)]
          exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
  have hQ0Int : q0bv.toInt = 2 * c8.toInt + (w7.toNat / 2 ^ 31 : Nat) := by
    have hb31 : b31.toNat = w7.toNat / 2 ^ 31 := bv32_srli31_toNat w7
    have hb31Lt : b31.toNat < 2 := by rw [hb31]; have := w7.isLt; omega
    have hc8Shl : (c8 <<< 1).toInt = 2 * c8.toInt := by
      have h : c8 <<< 1 = c8 + c8 := by grind
      rw [h, BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]; omega
    have hOr : ((c8 <<< 1) ||| b31) = (c8 <<< 1) + b31 := by
      have hbCase : b31 = 0#32 ∨ b31 = 1#32 := by
        rcases (by omega : b31.toNat = 0 ∨ b31.toNat = 1) with h0 | h1
        · exact Or.inl (BitVec.eq_of_toNat_eq h0)
        · exact Or.inr (BitVec.eq_of_toNat_eq h1)
      rcases hbCase with h0 | h1
      · rw [h0]
        simp
      · rw [h1]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_or, BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
        have hEven : (c8 <<< 1).toNat % 2 = 0 := by
          simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        have hLt := (c8 <<< 1).isLt
        rw [Nat.mod_eq_of_lt (by omega)]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_or, show (c8 <<< 1).toNat = 2 * ((c8 <<< 1).toNat / 2) by omega]
        cases i with
        | zero => simp
        | succ k =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have hdiv1 : (2 * ((c8 <<< 1).toNat / 2) + 1) / 2 = (c8 <<< 1).toNat / 2 := by omega
          have hdiv2 : (2 * ((c8 <<< 1).toNat / 2)) / 2 = (c8 <<< 1).toNat / 2 := by omega
          rw [hdiv1, hdiv2]
          simp
    have hb31Int : b31.toInt = (b31.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    dsimp only [q0bv]
    rw [hOr, BitVec.toInt_add, hc8Shl, hb31Int, hb31, Int.bmod_eq_of_le (by omega) (by omega)]
  have hAddPNat : addPbv.toNat = 1 - (w7.toNat % 2 ^ 31) / 2 ^ 30 := by
    have hw7 := w7.isLt
    have hb30 : ((w7 <<< 1).ushiftRight 31).toNat = (w7.toNat % 2 ^ 31) / 2 ^ 30 := by
      have h1 : (w7 <<< 1).toNat = (w7.toNat * 2) % 2 ^ 32 := by
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have h2 : ((w7 <<< 1).ushiftRight 31).toNat = (w7 <<< 1).toNat / 2 ^ 31 := by
        simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
      rw [h2, h1]
      omega
    dsimp only [addPbv]
    rw [BitVec.toNat_xor, hb30, show (1#32 : BitVec 32).toNat = 1 from rfl]
    rcases (by omega : (w7.toNat % 2 ^ 31) / 2 ^ 30 = 0 ∨ (w7.toNat % 2 ^ 31) / 2 ^ 30 = 1)
      with h0 | h1
    · simp [h0]
    · simp [h1]
  have hW7'Nat : w7'.toNat = w7.toNat % 2 ^ 31 + addPbv.toNat * 2 ^ 31 := by
    have hlo := bv32_strip_top_toNat w7
    have hApLt : addPbv.toNat < 2 := by rw [hAddPNat]; omega
    have hApCase : addPbv = 0#32 ∨ addPbv = 1#32 := by
      rcases (by omega : addPbv.toNat = 0 ∨ addPbv.toNat = 1) with h0 | h1
      · exact Or.inl (BitVec.eq_of_toNat_eq h0)
      · exact Or.inr (BitVec.eq_of_toNat_eq h1)
    dsimp only [w7']
    rcases hApCase with h0 | h1
    · rw [h0, show (0#32 : BitVec 32) <<< 31 = 0#32 from rfl, BitVec.or_zero,
        show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero, hlo]
    · rw [h1, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.one_mul]
      rw [BitVec.toNat_or, show ((1#32 : BitVec 32) <<< 31).toNat = 2 ^ 31 from by decide, hlo]
      have hMod : w7.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hi : i < 31
      · have hne : decide (31 = i) = false := decide_eq_false (by omega)
        have hpow : 2 ^ 31 = (2 * 2 ^ (30 - i)) * 2 ^ i := by
          rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']
          congr 1
          omega
        simp only [hne, Bool.or_false, Nat.testBit, Nat.shiftRight_eq_div_pow]
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        simp only [Nat.and_comm 1, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
      · by_cases heq : i = 31
        · subst heq
          have hdiv : (w7.toNat % 2 ^ 31 + 2 ^ 31) / 2 ^ 31 = 1 := by omega
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        · have hne : decide (31 = i) = false := decide_eq_false (by omega)
          have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          have hlt2 : w7.toNat % 2 ^ 31 + 2 ^ 31 < 2 ^ i := by omega
          simp only [hne, Bool.or_false, Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (by omega : w7.toNat % 2 ^ 31 < 2 ^ i), Nat.div_eq_of_lt hlt2]
  unfold sgUpdateDeCenter
  dsimp only
  have h255 : (2 ^ 224 : Int) * 2 ^ 31 = 2 ^ 255 := by decide
  have h254 : (2 ^ 224 : Int) * 2 ^ 30 = 2 ^ 254 := by decide
  have hSDecomp : S = ((lo7 + 2 ^ 224 * (w7.toNat % 2 ^ 31) : Nat) : Int) +
      2 ^ 255 * (2 * c8.toInt + (w7.toNat / 2 ^ 31 : Nat)) := by
    change u.toInt * (dN : Int) + v.toInt * (eN : Int) = _
    rw [hMacS, hFlat w7]
    have hw7Split : w7.toNat = w7.toNat % 2 ^ 31 + 2 ^ 31 * (w7.toNat / 2 ^ 31) := by omega
    rw [hw7Split]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) =
      2 from rfl]
    have h256 : (2 ^ 256 : Int) = 2 ^ 255 * 2 := by decide
    grind
  have hRemLt : (lo7 + 2 ^ 224 * (w7.toNat % 2 ^ 31) : Nat) < 2 ^ 255 := by
    have h1 : 2 ^ 224 * (w7.toNat % 2 ^ 31) + 2 ^ 224 ≤ 2 ^ 224 * 2 ^ 31 := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    have h255N : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by rw [← Nat.pow_add]
    omega
  have hRemLtI : ((lo7 + 2 ^ 224 * (w7.toNat % 2 ^ 31) : Nat) : Int) < 2 ^ 255 := by
    exact_mod_cast hRemLt
  have hModS : S % (2 ^ 255 : Int) = ((lo7 + 2 ^ 224 * (w7.toNat % 2 ^ 31) : Nat) : Int) := by
    rw [hSDecomp, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hRemLtI]
  have hDivS : S / (2 ^ 255 : Int) = 2 * c8.toInt + (w7.toNat / 2 ^ 31 : Nat) := by
    rw [hSDecomp, Int.add_mul_ediv_left _ _ (by decide : (2 ^ 255 : Int) ≠ 0),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hRemLtI, Int.zero_add]
  have hB30 : (S % (2 ^ 255 : Int)) / (2 ^ 254 : Int) =
      (((w7.toNat % 2 ^ 31) / 2 ^ 30 : Nat) : Int) := by
    rw [hModS]
    have hW : w7.toNat % 2 ^ 31 =
        (w7.toNat % 2 ^ 31) % 2 ^ 30 + 2 ^ 30 * ((w7.toNat % 2 ^ 31) / 2 ^ 30) := by omega
    have hLowLt : lo7 + 2 ^ 224 * ((w7.toNat % 2 ^ 31) % 2 ^ 30) < 2 ^ 254 := by
      have h1 : 2 ^ 224 * ((w7.toNat % 2 ^ 31) % 2 ^ 30) + 2 ^ 224 ≤ 2 ^ 224 * 2 ^ 30 := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (by omega)
      have h254N : 2 ^ 224 * 2 ^ 30 = 2 ^ 254 := by rw [← Nat.pow_add]
      omega
    have hLowLtI : ((lo7 + 2 ^ 224 * ((w7.toNat % 2 ^ 31) % 2 ^ 30) : Nat) : Int) < 2 ^ 254 := by
      exact_mod_cast hLowLt
    have hSplit : ((lo7 + 2 ^ 224 * (w7.toNat % 2 ^ 31) : Nat) : Int) =
        ((lo7 + 2 ^ 224 * ((w7.toNat % 2 ^ 31) % 2 ^ 30) : Nat) : Int) +
        2 ^ 254 * (((w7.toNat % 2 ^ 31) / 2 ^ 30 : Nat) : Int) := by
      have hNat : lo7 + 2 ^ 224 * (w7.toNat % 2 ^ 31) =
          (lo7 + 2 ^ 224 * ((w7.toNat % 2 ^ 31) % 2 ^ 30)) +
          2 ^ 224 * 2 ^ 30 * ((w7.toNat % 2 ^ 31) / 2 ^ 30) := by
        conv => lhs; rw [hW]
        rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc]
      rw [hNat]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
        show ((2 : Nat) : Int) = 2 from rfl, h254]
    rw [hSplit, Int.add_mul_ediv_left _ _ (by decide : (2 ^ 254 : Int) ≠ 0),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hLowLtI, Int.zero_add]
  have hAddPEq : (addPbv.toNat : Int) = 1 - (S % (2 ^ 255 : Int)) / (2 ^ 254 : Int) := by
    rw [hB30, hAddPNat]
    have : (w7.toNat % 2 ^ 31) / 2 ^ 30 ≤ 1 := by omega
    omega
  have hAddPInt : addPbv.toInt = (addPbv.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have : addPbv.toNat < 2 := by rw [hAddPNat]; omega
    split <;> omega
  constructor
  · change (limbs32Val [y0, y1, y2, y3, y4, y5, y6, w7'] : Int) =
      S % (2 ^ 255 : Int) + (1 - S % (2 ^ 255 : Int) / (2 ^ 254 : Int)) * 2 ^ 255
    rw [hFlat w7', hW7'Nat, ← hAddPEq, hModS]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl]
    grind
  · change qbv.toInt = S / (2 ^ 255 : Int) - (1 - S % (2 ^ 255 : Int) / (2 ^ 254 : Int))
    dsimp only [qbv]
    rw [BitVec.toInt_sub, hQ0Int, hAddPInt, hDivS, hAddPEq,
      Int.bmod_eq_of_le (by omega) (by omega)]

private theorem limbs32Val_lt_pow (xs : List (BitVec 32)) :
    limbs32Val xs < 2 ^ (32 * xs.length) := by
  induction xs with
  | nil => simp [limbs32Val]
  | cons x rest ih =>
    simp only [limbs32Val, List.length_cons]
    have hP : 2 ^ (32 * (rest.length + 1)) = 2 ^ 32 * 2 ^ (32 * rest.length) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hP]
    have hx := x.isLt
    have h1 : 2 ^ 32 * limbs32Val rest + 2 ^ 32 ≤ 2 ^ 32 * 2 ^ (32 * rest.length) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ ih
    omega

public section

/-- Core 2 `sg_update_de` (`0x09c4`): single-pass `b30`-centered Bernstein-Yang `(d, e)` update
into `out` (disjoint from `dPtr`, `ePtr`), matching `SgUpdateDeMath.sgUpdateDe` and preserving
`sgDeBound` (`< 7 * 2^253`). -/
theorem c2_sg_update_de_spec {c : BioCoreState} {im : Imem} {out dPtr ePtr u v : BitVec 32}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x09c4#32)
    (ha0 : c.regs.X10 = out) (ha1 : c.regs.X11 = dPtr) (ha2 : c.regs.X12 = ePtr)
    (hs0 : c.regs.X8 = u) (hs1 : c.regs.X9 = v)
    (hoLo : 0x0F3C ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hdHi : dPtr.toNat + 32 ≤ 0x1000) (hdAl : dPtr.toNat % 4 = 0)
    (heHi : ePtr.toNat + 32 ≤ 0x1000) (heAl : ePtr.toNat % 4 = 0)
    (hDisjD : out.toNat + 32 ≤ dPtr.toNat ∨ dPtr.toNat + 32 ≤ out.toNat)
    (hDisjE : out.toNat + 32 ≤ ePtr.toNat ∨ ePtr.toNat + 32 ≤ out.toNat)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hBd : sgDeBound (limbs32Val (readWords im dPtr 8)))
    (hBe : sgDeBound (limbs32Val (readWords im ePtr 8))) :
    ∃ c' im',
      CoreExec c2Img 2 c2SgUpdateDeEvs c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.regs.X10 = out ∧ c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside im im' (out.toNat / 4) (out.toNat / 4 + 8) ∧
      (limbs32Val (readWords im' out 8) : Int) =
        sgUpdateDe u.toInt v.toInt (limbs32Val (readWords im dPtr 8))
          (limbs32Val (readWords im ePtr 8)) ∧
      sgDeBound (limbs32Val (readWords im' out 8)) ∧
      ((limbs32Val (readWords im' out 8) : Int) % (p25519 : Int)) =
        (u.toInt * (limbs32Val (readWords im dPtr 8) : Int) +
         v.toInt * (limbs32Val (readWords im ePtr 8) : Int)) % (p25519 : Int) := by
  rcases c with ⟨cpc, ⟨ra, sp, x3, x4, x5, x6, x7, cs0, cs1, ca0, ca1, ca2, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc ha0 ha1 ha2 hs0 hs1 ⊢
  rcases hnt with rfl; rcases hnp with rfl; rcases hpc with rfl
  rcases ha0.symm with rfl; rcases ha1.symm with rfl; rcases ha2.symm with rfl
  rcases hs0.symm with rfl; rcases hs1.symm with rfl
  obtain ⟨heP, _, _, _⟩ := c2_coreExec_of_sl_eq 0x09c4 4 deProOps dePro_chk
    (c := ⟨0x09c4#32, ⟨ra, sp, x3, x4, x5, x6, x7, u, v, out, dPtr, ePtr, x13, x14, x15⟩,
      x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [deProOps, SLBlockPre3, MiniPre3, execMini3]; trivial)
  dsimp only [deProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP
  simp only [show (0x09c4#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x09cc#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 from rfl, BitVec.zero_add] at heP
  obtain ⟨ws1, c8, w7, x3a, x4a, x13a, x14a, hLen1, heMac, hld1, hc8B, hw7Eq, hMacEq⟩ :=
    de_mac_loop_exec huv 8 (by decide) (by decide) im dPtr ePtr out 0#32 x3 x4 x13 x14 x15
      hload hdHi hdAl heHi heAl hoLo hoHi hoAl hDisjD hDisjE (by decide)
  let im1 := writeWordsList im out ws1
  have ⟨hRw1, hAg1⟩ := readWords_writeWordsList im out ws1 (by rw [hLen1]; exact hoHi) hoAl
  rw [hLen1] at hRw1 hAg1
  obtain ⟨heCA, _, _, _⟩ := c2_coreExec_of_sl_eq 0x0a08 7 deCtrAOps deCtrA_chk
    (c := ⟨0x0a08#32, ⟨ra, sp, x3a, x4a, c8, 0#32, out + BitVec.ofNat 32 (4 * 8), u, v, out,
      dPtr + BitVec.ofNat 32 (4 * 8), ePtr + BitVec.ofNat 32 (4 * 8), x13a, x14a, w7⟩,
      x26, x27, false, none⟩) (im := im1) (inVals := []) hld1 rfl rfl rfl
    (by dsimp only [deCtrAOps, SLBlockPre3, MiniPre3, execMini3]; trivial)
  dsimp only [deCtrAOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heCA
  simp only [
    show (0x0a08#32 : BitVec 32) + 4#32 + 2#32 + 4#32 + 4#32 + 2#32 + 4#32 + 4#32 = 0x0a20#32
      from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl] at heCA
  let addPbv : BitVec 32 := ((w7 <<< 1).ushiftRight 31) ^^^ 1#32
  let qbv : BitVec 32 := ((c8 <<< 1) ||| w7.ushiftRight 31) - addPbv
  have hStkO28 : c2Img.isStackAddr (out + (28 : Int64).toBitVec.setWidth 32) := by
    simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl]
    have h28 : (out + 28#32).toNat = out.toNat + 28 := addr_add_toNat (by omega)
    exact ⟨by dsimp [c2Img]; omega, by omega, by omega⟩
  obtain ⟨heCB, hld2, _, _⟩ := c2_coreExec_of_sl_eq 0x0a20 13 deCtrBOps deCtrB_chk
    (c := ⟨0x0a20#32, ⟨ra, sp, x3a, x4a, qbv, 0#32, out + BitVec.ofNat 32 (4 * 8), u, v, out,
      dPtr + BitVec.ofNat 32 (4 * 8), ePtr + BitVec.ofNat 32 (4 * 8), addPbv, x14a, w7⟩,
      x26, x27, false, none⟩) (im := im1) (inVals := []) hld1 rfl rfl rfl
    (by dsimp only [deCtrBOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, evalImmOp3, BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, trivial, trivial, hStkO28, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [deCtrBOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heCB hld2
  simp only [
    show (0x0a20#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 +
      4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0a40#32 from rfl,
    show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl, BitVec.zero_add] at heCB hld2
  let w7' : BitVec 32 := ((w7 <<< 1).ushiftRight 1) ||| (addPbv <<< 31)
  let a4v : BitVec 32 := qbv * 19#32
  let a5v : BitVec 32 := Kraken.RISCV.rvMulh qbv 19#32
  let gpv : BitVec 32 := a5v.sshiftRight 31
  let im2 := im1.writeWord ((out + 28#32).extractLsb' 2 10) w7'
  obtain ⟨cOut, a4', a5', x4', x6', x13', heAdd, hld3⟩ :=
    de_add_loop_exec (ra := ra) (sp := sp) (gp := gpv) (x7 := out + BitVec.ofNat 32 (4 * 8))
      (x8 := u) (x9 := v) (a0 := out) (x26 := x26) (x27 := x27)
      8 (by decide) (by decide) im2 out 0#32 a4v a5v x4a 0#32 19#32
      hld2 hoLo hoHi hoAl
  let rAdd := addVecCarry 0#32 (readWords im2 out 8) (shiftAddend a4v a5v gpv 8)
  let im3 := writeWordsList im2 out rAdd.1
  have heR := coreExec_ret_at c2Img 2 (c := ⟨0x0a5e#32,
    ⟨ra, sp, gpv, x4', cOut, x6', out + BitVec.ofNat 32 (4 * 8), u, v, out,
      out + BitVec.ofNat 32 (4 * 8), 0#32, x13', a4', a5'⟩, x26, x27, false, none⟩)
    0x0a5e deRet_chk hld3 rfl rfl rfl
  have hLen3 : rAdd.1.length = 8 := by
    rw [addVecCarry_length _ _ _ (by rw [readWords_length, shiftAddend_length]), readWords_length]
  have ⟨hRw3, hAg3⟩ := readWords_writeWordsList im2 out rAdd.1 (by rw [hLen3]; exact hoHi) hoAl
  rw [hLen3] at hRw3 hAg3
  have hFrame : imemAgreeOutside im im3 (out.toNat / 4) (out.toNat / 4 + 8) := by
    intro idx hOut
    rw [hAg3 idx hOut]
    dsimp only [im2]
    rw [WordMem.readWord_writeWord_ne _ (by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      have h28 : (out + 28#32).toNat = out.toNat + 28 := addr_add_toNat (by omega)
      rw [addr_wordIdx_toNat (by omega), h28] at h1
      omega)]
    exact hAg1 idx hOut
  rcases hWs1 : ws1 with _ | ⟨y0,
    _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [hWs1] at hLen1
  · simp [hWs1] at hLen1
  · simp [hWs1] at hLen1
  · simp [hWs1] at hLen1
  · simp [hWs1] at hLen1
  · simp [hWs1] at hLen1
  · simp [hWs1] at hLen1
  · simp [hWs1] at hLen1
  · have hy7 : y7 = w7 := by simpa [hWs1] using hw7Eq
    subst y7
    have hIm2Words : readWords im2 out 8 = [y0, y1, y2, y3, y4, y5, y6, w7'] := by
      have hReadA : ∀ (m : Imem),
          readWords m out 8 =
            [m.readWord (out.extractLsb' 2 10), m.readWord ((out + 4#32).extractLsb' 2 10),
             m.readWord ((out + 8#32).extractLsb' 2 10), m.readWord ((out +
               12#32).extractLsb' 2 10),
             m.readWord ((out + 16#32).extractLsb' 2 10), m.readWord ((out +
               20#32).extractLsb' 2 10),
             m.readWord ((out + 24#32).extractLsb' 2 10),
             m.readWord ((out + 28#32).extractLsb' 2 10)] := by
        intro m
        simp only [readWords, bv32_add_assoc_const]
        rfl
      have hNe28 : ∀ (k : BitVec 32), (k.toNat ≤ 24 ∧ k.toNat % 4 = 0) →
          im2.readWord ((out + k).extractLsb' 2 10) = im1.readWord ((out + k).extractLsb' 2 10) :=
            by
        intro k ⟨hk, hm⟩
        apply WordMem.readWord_writeWord_ne
        intro heq
        have h1 := congrArg BitVec.toNat heq
        have hA : (out + 28#32).toNat = out.toNat + 28 := addr_add_toNat (by omega)
        have hB : (out + k).toNat = out.toNat + k.toNat := by simp only [BitVec.toNat_add]; omega
        rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), hA, hB] at h1
        omega
      rw [hReadA im1, hWs1] at hRw1
      simp only [List.cons.injEq] at hRw1
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, _⟩ := hRw1
      rw [hReadA im2]
      have hNe0 := hNe28 0#32 (by decide)
      rw [BitVec.add_zero] at hNe0
      simp (disch := decide) only [im2, WordMem.readWord_writeWord_same, hNe0, hNe28,
        h0, h1, h2, h3, h4, h5, h6]
    have hMacS : u.toInt * (limbs32Val (readWords im dPtr 8) : Int) +
        v.toInt * (limbs32Val (readWords im ePtr 8) : Int) =
        (limbs32Val [y0, y1, y2, y3, y4, y5, y6, w7] : Int) + 2 ^ 256 * c8.toInt := by
      rw [← hWs1]
      simpa only [show (0#32 : BitVec 32).toInt = 0 from rfl, Int.add_zero] using hMacEq
    have hCtrEq := de_center_arith huv hBd hBe hMacS
    have hAddVal := addVecCarry_val 0#32 (by decide) (readWords im2 out 8)
      (shiftAddend a4v a5v gpv 8) (by rw [readWords_length, shiftAddend_length])
    rw [readWords_length, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at hAddVal
    have hAddMod : (limbs32Val (readWords im3 out 8) : Int) =
        ((limbs32Val (readWords im2 out 8) : Int) +
          (limbs32Val (shiftAddend a4v a5v gpv 8) : Int)) % (2 ^ 256 : Int) := by
      rw [hRw3]
      have hLt3 : limbs32Val rAdd.1 < 2 ^ 256 := by simpa [hLen3] using limbs32Val_lt_pow rAdd.1
      have hLt3I : (limbs32Val rAdd.1 : Int) < 2 ^ 256 := by exact_mod_cast hLt3
      have hEqI : (limbs32Val rAdd.1 : Int) + 2 ^ 256 * (rAdd.2.toNat : Int) =
          (limbs32Val (readWords im2 out 8) : Int) +
          (limbs32Val (shiftAddend a4v a5v gpv 8) : Int) := by exact_mod_cast hAddVal
      rw [← hEqI, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) hLt3I]
    have hShift := shiftAddend8_mod256 qbv
    have hTwos := sgUpdateDe_twos_comp_256 u.toInt v.toInt (limbs32Val (readWords im dPtr 8))
      (limbs32Val (readWords im ePtr 8)) hBd hBe huv
    have hBndOut := sgUpdateDe_no_overflow_and_preserves_bound u.toInt v.toInt
      (limbs32Val (readWords im dPtr 8)) (limbs32Val (readWords im ePtr 8)) hBd hBe huv
    have hModP := sgUpdateDe_mod_p25519 u.toInt v.toInt (limbs32Val (readWords im dPtr 8))
      (limbs32Val (readWords im ePtr 8))
    have hOutEq : (limbs32Val (readWords im3 out 8) : Int) =
        sgUpdateDe u.toInt v.toInt (limbs32Val (readWords im dPtr 8))
          (limbs32Val (readWords im ePtr 8)) := by
      rw [hAddMod, hShift, hIm2Words, hCtrEq.1, hCtrEq.2]
      exact hTwos
    have hOutBnd : sgDeBound (limbs32Val (readWords im3 out 8)) := by
      have : limbs32Val (readWords im3 out 8) =
          (sgUpdateDe u.toInt v.toInt (limbs32Val (readWords im dPtr 8))
            (limbs32Val (readWords im ePtr 8))).toNat := by omega
      rw [this]
      exact hBndOut.2.2
    have hOutMod : (limbs32Val (readWords im3 out 8) : Int) % (p25519 : Int) =
        (u.toInt * (limbs32Val (readWords im dPtr 8) : Int) +
         v.toInt * (limbs32Val (readWords im ePtr 8) : Int)) % (p25519 : Int) := by
      rw [hOutEq]
      exact hModP
    refine ⟨_, im3,
      coreExec_castEvs (((((heP.trans heMac).trans heCA).trans heCB).trans heAdd).trans heR) ?_,
      hld3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hFrame, hOutEq, hOutBnd, hOutMod⟩
    simp only [c2SgUpdateDeEvs, c2LocEvs, List.map, List.cons_append, List.nil_append,
      List.append_assoc]
  · simp [hWs1] at hLen1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
