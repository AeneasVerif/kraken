/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3ModN
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.WnafInvMath

/-!
# Core 3 SafeGCD Subroutines Part A (`P256.Verify4Bio.Core3InvSubrsA`)

Exact `CoreIoExec 3` proofs of Core 3's SafeGCD subroutines (`p256_verify_mega_c3.S`):
1. Signed multi-limb integer helpers (`words32Int`, `bv32_mulhsu_exact`, `bv32_mulh_exact`,
   `bv32_lincomb_step_hsu`, `bv32_lincomb_step_mulh`).
2. `divsteps_30_vt` (`0x598..0x608`): exact 30-step variable-time transition matrix `(u, v, q, r)`
   refining 30 steps of `divstepVtOne` (= `divstep2Spec`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_getElem imemAgreeOutside readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

private theorem mp0 {cid c im p} : MegaBlockPre cid [] c im p = True := rfl
private theorem mpC {cid pc op sz r c im p} :
    MegaBlockPre cid ((pc, op, sz) :: r) c im p =
      (MegaMiniPre cid op c p ∧
       let q := execMegaMini op sz c im p
       MegaBlockPre cid r q.1 q.2.1 q.2.2.1) := rfl
private theorem mpN {cid c p} : MegaMiniPre cid .nop c p = True := rfl
private theorem mpB {cid b d r1 r2 c p} : MegaMiniPre cid (.bin b d r1 r2) c p = True := rfl
private theorem mpI {cid i d r1 v c p} : MegaMiniPre cid (.imm i d r1 v) c p = True := rfl
private theorem ev0 {c im p} : evalMegaBlock [] c im p = (c, im, p, []) := rfl
private theorem evC {pc op sz r c im p} :
    evalMegaBlock ((pc, op, sz) :: r) c im p =
      let q := execMegaMini op sz c im p
      let t := evalMegaBlock r q.1 q.2.1 q.2.2.1
      (t.1, t.2.1, t.2.2.1, (w32 pc, q.2.2.2) :: t.2.2.2) := rfl
private theorem exN {sz c im p} :
    execMegaMini .nop sz c im p = ({ c with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exB {b d r1 r2 sz c im p} :
    execMegaMini (.bin b d r1 r2) sz c im p =
      ({ setSReg c d (evalMegaBinOp b (getSReg c r1) (getSReg c r2))
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exI {i d r1 v sz c im p} :
    execMegaMini (.imm i d r1 v) sz c im p =
      ({ setSReg c d (evalMegaImmOp c.pc i (getSReg c r1) v)
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem ebA {a b} : evalMegaBinOp .add a b = a + b := rfl
private theorem ebS {a b} : evalMegaBinOp .sub a b = a - b := rfl
private theorem eiA {pc a v} : evalMegaImmOp pc .addi a v = a + v.toBitVec.setWidth 32 := rfl
private theorem eiAn {pc a v} :
    evalMegaImmOp pc .andi a v = (a &&& v.toBitVec.setWidth 32) := rfl
private theorem eiSl {pc a v} : evalMegaImmOp pc .slli a v = a <<< v.toBitVec.toNat := rfl
private theorem eiSr {pc a v} :
    evalMegaImmOp pc .srli a v = a.ushiftRight v.toBitVec.toNat := rfl


/-! ## 1. Signed Multi-Limb & 32-bit `mulh`/`mulhsu` Arithmetic Primitives -/

private theorem c3ia_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem int_natAbs_mul_le {a b : Int} {A B : Nat}
    (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ B) : (a * b).natAbs ≤ A * B := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul ha hb

/-- Signed little-endian interpretation of a list of 32-bit words (top limb signed, rest unsigned).
-/
def words32Int : L32 → Int
  | [] => 0
  | [w] => w.toInt
  | w :: w2 :: tl => (w.toNat : Int) + 2 ^ 32 * words32Int (w2 :: tl)

theorem words32Int_singleton (w : W32) : words32Int [w] = w.toInt := rfl

theorem words32Int_cons_ne_nil (w : W32) {tl : L32} (hne : tl ≠ []) :
    words32Int (w :: tl) = (w.toNat : Int) + 2 ^ 32 * words32Int tl := by
  cases tl with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

theorem bv32_toInt_eq (x : W32) :
    x.toInt = if x.toNat < 2 ^ 31 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 32 := by
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> lia

theorem bv32_toInt_bounds (x : W32) : -(2 ^ 31 : Int) ≤ x.toInt ∧ x.toInt < 2 ^ 31 := by
  have h1 := bv32_toInt_eq x
  have h2 := x.isLt
  split at h1 <;> lia

theorem bv32_toInt_ofInt {z : Int} (hlo : -(2 ^ 31 : Int) ≤ z) (hhi : z < 2 ^ 31) :
    (BitVec.ofInt 32 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by lia) (by lia)

theorem bv32_toInt_ofInt_eq {x : W32} {z : Int} (h : x.toInt = z) : x = BitVec.ofInt 32 z := by
  subst h
  apply BitVec.eq_of_toInt_eq
  have hb := bv32_toInt_bounds x
  exact (bv32_toInt_ofInt hb.1 hb.2).symm

theorem bv32_add_toInt {x y : W32}
    (hlo : -(2 ^ 31 : Int) ≤ x.toInt + y.toInt) (hhi : x.toInt + y.toInt < 2 ^ 31) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le (by lia) (by lia)

theorem bv32_sub_toInt {x y : W32}
    (hlo : -(2 ^ 31 : Int) ≤ x.toInt - y.toInt) (hhi : x.toInt - y.toInt < 2 ^ 31) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]
  exact Int.bmod_eq_of_le (by lia) (by lia)

theorem bv32_shl1_toInt {x : W32}
    (hlo : -(2 ^ 30 : Int) ≤ x.toInt) (hhi : x.toInt < 2 ^ 30) :
    (x <<< 1).toInt = 2 * x.toInt := by
  have h : x <<< 1 = x + x := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_add]
    lia
  rw [h, bv32_add_toInt (by lia) (by lia)]
  lia

theorem bv32_sshiftRight_31 (x : W32) :
    (x.sshiftRight 31).toInt = if x.toInt < 0 then -1 else 0 := by
  have hmsb : x.msb = decide (x.toInt < 0) := by
    rw [BitVec.msb_eq_toInt]
  have hsr : x.sshiftRight 31 = if x.msb then 0xffffffff#32 else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight]
    by_cases h0 : i = 0
    · subst h0
      simp only [BitVec.msb_eq_getLsbD_last, show 32 - 1 = 31 from rfl,
        show (31 + 0 < 32) = True from by decide, ↓reduceIte]
      cases hx : x.getLsbD 31 <;> decide
    · have hge : ¬ (31 + i < 32) := by lia
      simp only [hge, ↓reduceIte]
      have hff : (0xffffffff#32 : W32).getLsbD i = true := by revert i hi; decide
      cases hx : x.msb <;> simp [hff, show ¬ 32 ≤ i by lia]
  rw [hsr, hmsb]
  by_cases h : x.toInt < 0 <;> simp [h] <;> decide

theorem bv32_mulhsu_exact (s u : W32) :
    ((s * u).toNat : Int) + (rvMulhsu s u).toInt * 2 ^ 32 = s.toInt * (u.toNat : Int) := by
  unfold rvMulhsu
  have hs := bv32_toInt_bounds s
  have hu := u.isLt
  have hu64 : (u.zeroExtend 64).toInt = (u.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have htn : (u.zeroExtend 64).toNat = u.toNat := by
      simp [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by lia : u.toNat < 2 ^ 64)]
    rw [htn]
    split <;> lia
  have hprod : (s.signExtend 64 * u.zeroExtend 64).toInt = s.toInt * (u.toNat : Int) := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide), hu64]
    have hab := int_natAbs_mul_le (a := s.toInt) (b := (u.toNat : Int))
      (A := 2 ^ 31) (B := 2 ^ 32 - 1) (by lia) (by lia)
    exact Int.bmod_eq_of_le (by lia) (by lia)
  have hlo : ((s.signExtend 64 * u.zeroExtend 64).extractLsb' 0 32) = s * u := by
    apply BitVec.eq_of_toNat_eq
    have hse : (s.signExtend 64).toNat % 2 ^ 32 = s.toNat := by
      have h1 : (s.signExtend 64).extractLsb' 0 32 = s := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [BitVec.getLsbD_signExtend, hi]
        lia
      simpa [BitVec.extractLsb'] using congrArg BitVec.toNat h1
    have hze : (u.zeroExtend 64).toNat = u.toNat := by
      simp [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by lia : u.toNat < 2 ^ 64)]
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.shiftRight_zero, hze]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mul_mod, hse, Nat.mod_eq_of_lt hu]
  let P := s.signExtend 64 * u.zeroExtend 64
  have hP := BitVec.toInt_eq_toNat_cond P
  have hPn : P.toNat = (P.extractLsb' 0 32).toNat + (P.extractLsb' 32 32).toNat * 2 ^ 32 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have hPlt := P.isLt
    have hdiv : P.toNat / 2 ^ 32 < 2 ^ 32 := by lia
    rw [Nat.mod_eq_of_lt hdiv]
    lia
  have hhi : (P.extractLsb' 32 32).toInt = P.toInt / 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_cond (P.extractLsb' 32 32), hP]
    have hloLt := (P.extractLsb' 0 32).isLt
    have hhiLt := (P.extractLsb' 32 32).isLt
    split <;> split <;> lia
  have hmod : (P.extractLsb' 0 32).toNat = (P.toInt % 2 ^ 32).toNat := by
    rw [hP]
    have hloLt := (P.extractLsb' 0 32).isLt
    split <;> lia
  have hediv := Int.mul_ediv_add_emod P.toInt (2 ^ 32)
  rw [← hlo, hhi]
  have hPmod : ((P.extractLsb' 0 32).toNat : Int) = P.toInt % 2 ^ 32 := by
    rw [hmod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  rw [hPmod, ← hprod]
  change P.toInt % 2 ^ 32 + P.toInt / 2 ^ 32 * 2 ^ 32 = P.toInt
  lia

theorem bv32_mulh_exact (s t : W32) :
    ((s * t).toNat : Int) + (rvMulh s t).toInt * 2 ^ 32 = s.toInt * t.toInt := by
  unfold rvMulh
  have hs := bv32_toInt_bounds s
  have ht := bv32_toInt_bounds t
  have hprod : (s.signExtend 64 * t.signExtend 64).toInt = s.toInt * t.toInt := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_signExtend_of_le (by decide)]
    have hab := int_natAbs_mul_le (a := s.toInt) (b := t.toInt)
      (A := 2 ^ 31) (B := 2 ^ 31) (by lia) (by lia)
    exact Int.bmod_eq_of_le (by lia) (by lia)
  have hlo : ((s.signExtend 64 * t.signExtend 64).extractLsb' 0 32) = s * t := by
    apply BitVec.eq_of_toNat_eq
    have hse : ∀ x : W32, (x.signExtend 64).toNat % 2 ^ 32 = x.toNat := fun x => by
      have h1 : (x.signExtend 64).extractLsb' 0 32 = x := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [BitVec.getLsbD_signExtend, hi]
        lia
      simpa [BitVec.extractLsb'] using congrArg BitVec.toNat h1
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.shiftRight_zero]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mul_mod, hse s, hse t]
  let P := s.signExtend 64 * t.signExtend 64
  have hP := BitVec.toInt_eq_toNat_cond P
  have hPn : P.toNat = (P.extractLsb' 0 32).toNat + (P.extractLsb' 32 32).toNat * 2 ^ 32 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have hPlt := P.isLt
    have hdiv : P.toNat / 2 ^ 32 < 2 ^ 32 := by lia
    rw [Nat.mod_eq_of_lt hdiv]
    lia
  have hhi : (P.extractLsb' 32 32).toInt = P.toInt / 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_cond (P.extractLsb' 32 32), hP]
    have hloLt := (P.extractLsb' 0 32).isLt
    have hhiLt := (P.extractLsb' 32 32).isLt
    split <;> split <;> lia
  have hmod : (P.extractLsb' 0 32).toNat = (P.toInt % 2 ^ 32).toNat := by
    rw [hP]
    have hloLt := (P.extractLsb' 0 32).isLt
    split <;> lia
  have hediv := Int.mul_ediv_add_emod P.toInt (2 ^ 32)
  rw [← hlo, hhi]
  have hPmod : ((P.extractLsb' 0 32).toNat : Int) = P.toInt % 2 ^ 32 := by
    rw [hmod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  rw [hPmod, ← hprod]
  change P.toInt % 2 ^ 32 + P.toInt / 2 ^ 32 * 2 ^ 32 = P.toInt
  lia

/-- Shared signed linear-combination step (unsigned limbs `a, b`):
`(out : Int) + t'.toInt * 2^32 = s0.toInt * a + s1.toInt * b + t.toInt` and `t'.toInt.natAbs ≤
  2^30`. -/
theorem bv32_lincomb_step_hsu (s0 s1 a b t : W32)
    (hs : s0.toInt.natAbs + s1.toInt.natAbs ≤ 2 ^ 30) (ht : t.toInt.natAbs ≤ 2 ^ 30) :
    let p0 := s0 * a
    let h0 := rvMulhsu s0 a
    let p1 := s1 * b
    let h1 := rvMulhsu s1 b
    let s12 := p0 + p1
    let c1 : W32 := if s12.ult p1 then 1#32 else 0#32
    let out := s12 + t
    let c2 : W32 := if out.ult t then 1#32 else 0#32
    let t' := t.sshiftRight 31 + (h0 + h1) + c1 + c2
    (out.toNat : Int) + t'.toInt * 2 ^ 32 =
      s0.toInt * (a.toNat : Int) + s1.toInt * (b.toNat : Int) + t.toInt ∧
    t'.toInt.natAbs ≤ 2 ^ 30 := by
  dsimp only
  have hm0 := bv32_mulhsu_exact s0 a
  have hm1 := bv32_mulhsu_exact s1 b
  have ha1 := bv32_add_carry (s0 * a) (s1 * b)
  have ha2 := bv32_add_carry (s0 * a + s1 * b) t
  have hsr := bv32_sshiftRight_31 t
  have htEq := bv32_toInt_eq t
  have haLt := a.isLt
  have hbLt := b.isLt
  have htLt := t.isLt
  have hp0Lt := (s0 * a).isLt
  have hp1Lt := (s1 * b).isLt
  have hs12Lt := (s0 * a + s1 * b).isLt
  have houtLt := (s0 * a + s1 * b + t).isLt
  let c1 : W32 := if (s0 * a + s1 * b).ult (s1 * b) then 1#32 else 0#32
  let c2 : W32 := if (s0 * a + s1 * b + t).ult t then 1#32 else 0#32
  have hc1B : c1.toInt = (c1.toNat : Int) ∧ (c1.toNat : Int) ≤ 1 := by
    dsimp only [c1]
    split <;> decide
  have hc2B : c2.toInt = (c2.toNat : Int) ∧ (c2.toNat : Int) ≤ 1 := by
    dsimp only [c2]
    split <;> decide
  have hm0B := int_natAbs_mul_le (a := s0.toInt) (b := (a.toNat : Int))
    (A := s0.toInt.natAbs) (B := 2 ^ 32 - 1) (Nat.le_refl _) (by lia)
  have hm1B := int_natAbs_mul_le (a := s1.toInt) (b := (b.toNat : Int))
    (A := s1.toInt.natAbs) (B := 2 ^ 32 - 1) (Nat.le_refl _) (by lia)
  have h2 : (s0.toInt * (a.toNat : Int) + s1.toInt * (b.toNat : Int)).natAbs ≤
      2 ^ 30 * (2 ^ 32 - 1) := by
    have hmul : s0.toInt.natAbs * (2 ^ 32 - 1) + s1.toInt.natAbs * (2 ^ 32 - 1) ≤
        2 ^ 30 * (2 ^ 32 - 1) := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ hs
    lia
  have hadd1 := bv32_add_toInt (x := rvMulhsu s0 a) (y := rvMulhsu s1 b) (by lia) (by lia)
  have hadd2 := bv32_add_toInt (x := t.sshiftRight 31) (y := rvMulhsu s0 a + rvMulhsu s1 b)
    (by rw [hsr, hadd1]; split <;> lia) (by rw [hsr, hadd1]; split <;> lia)
  have hadd3 := bv32_add_toInt (x := t.sshiftRight 31 + (rvMulhsu s0 a + rvMulhsu s1 b)) (y := c1)
    (by rw [hadd2, hsr, hadd1, hc1B.1]; split <;> lia)
    (by rw [hadd2, hsr, hadd1, hc1B.1]; split <;> lia)
  have hadd4 := bv32_add_toInt (x := t.sshiftRight 31 + (rvMulhsu s0 a + rvMulhsu s1 b) + c1) (y :=
    c2)
    (by rw [hadd3, hadd2, hsr, hadd1, hc1B.1, hc2B.1]; split <;> lia)
    (by rw [hadd3, hadd2, hsr, hadd1, hc1B.1, hc2B.1]; split <;> lia)
  have ht'Eq : (t.sshiftRight 31 + (rvMulhsu s0 a + rvMulhsu s1 b) + c1 + c2).toInt =
      (if t.toInt < 0 then -1 else 0) + (rvMulhsu s0 a).toInt + (rvMulhsu s1 b).toInt +
      (c1.toNat : Int) + (c2.toNat : Int) := by
    rw [hadd4, hadd3, hadd2, hsr, hadd1, hc1B.1, hc2B.1]
    lia
  have htNat : (t.toNat : Int) + (if t.toInt < 0 then -1 else 0) * 2 ^ 32 = t.toInt := by
    split at htEq <;> split <;> lia
  have hc1n : c1.toNat = if (s0 * a + s1 * b).ult (s1 * b) then 1 else 0 := by
    dsimp only [c1]; split <;> rfl
  have hc2n : c2.toNat = if (s0 * a + s1 * b + t).ult t then 1 else 0 := by
    dsimp only [c2]; split <;> rfl
  have ha1' : ((s0 * a + s1 * b).toNat : Int) + (c1.toNat : Int) * 2 ^ 32 =
      ((s0 * a).toNat : Int) + ((s1 * b).toNat : Int) := by
    rw [hc1n]; lia
  have ha2' : ((s0 * a + s1 * b + t).toNat : Int) + (c2.toNat : Int) * 2 ^ 32 =
      ((s0 * a + s1 * b).toNat : Int) + (t.toNat : Int) := by
    rw [hc2n]; lia
  have hexact : ((s0 * a + s1 * b + t).toNat : Int) +
      (t.sshiftRight 31 + (rvMulhsu s0 a + rvMulhsu s1 b) + c1 + c2).toInt * 2 ^ 32 =
      s0.toInt * a.toNat + s1.toInt * b.toNat + t.toInt := by
    rw [ht'Eq]
    grobner
  refine ⟨hexact, ?_⟩
  let S := s0.toInt * (a.toNat : Int) + s1.toInt * (b.toNat : Int)
  change S.natAbs ≤ 2 ^ 30 * (2 ^ 32 - 1) at h2
  change ((s0 * a + s1 * b + t).toNat : Int) + _ * 2 ^ 32 = S + t.toInt at hexact
  change (t.sshiftRight 31 + (rvMulhsu s0 a + rvMulhsu s1 b) + c1 + c2).toInt.natAbs ≤ 2 ^ 30
  omega

/-- Signed top-limb linear-combination step (`mulh` instead of `mulhsu`):
`(out : Int) + t'.toInt * 2^32 = s0.toInt * a.toInt + s1.toInt * b.toInt + t.toInt`. -/
theorem bv32_lincomb_step_mulh (s0 s1 a b t : W32)
    (hs : s0.toInt.natAbs + s1.toInt.natAbs ≤ 2 ^ 30) (_ht : t.toInt.natAbs ≤ 2 ^ 30) :
    let p0 := s0 * a
    let h0 := rvMulh s0 a
    let p1 := s1 * b
    let h1 := rvMulh s1 b
    let s12 := p0 + p1
    let c1 : W32 := if s12.ult p1 then 1#32 else 0#32
    let out := s12 + t
    let c2 : W32 := if out.ult t then 1#32 else 0#32
    let t' := t.sshiftRight 31 + (h0 + h1) + c1 + c2
    (out.toNat : Int) + t'.toInt * 2 ^ 32 =
      s0.toInt * a.toInt + s1.toInt * b.toInt + t.toInt ∧
    t'.toInt.natAbs ≤ 2 ^ 30 := by
  dsimp only
  have hm0 := bv32_mulh_exact s0 a
  have hm1 := bv32_mulh_exact s1 b
  have ha1 := bv32_add_carry (s0 * a) (s1 * b)
  have ha2 := bv32_add_carry (s0 * a + s1 * b) t
  have hsr := bv32_sshiftRight_31 t
  have htEq := bv32_toInt_eq t
  have haB := bv32_toInt_bounds a
  have hbB := bv32_toInt_bounds b
  have hp0Lt := (s0 * a).isLt
  have hp1Lt := (s1 * b).isLt
  have houtLt := (s0 * a + s1 * b + t).isLt
  let c1 : W32 := if (s0 * a + s1 * b).ult (s1 * b) then 1#32 else 0#32
  let c2 : W32 := if (s0 * a + s1 * b + t).ult t then 1#32 else 0#32
  have hc1B : c1.toInt = (c1.toNat : Int) ∧ (c1.toNat : Int) ≤ 1 := by
    dsimp only [c1]
    split <;> decide
  have hc2B : c2.toInt = (c2.toNat : Int) ∧ (c2.toNat : Int) ≤ 1 := by
    dsimp only [c2]
    split <;> decide
  have hm0B := int_natAbs_mul_le (a := s0.toInt) (b := a.toInt)
    (A := s0.toInt.natAbs) (B := 2 ^ 31) (Nat.le_refl _) (by lia)
  have hm1B := int_natAbs_mul_le (a := s1.toInt) (b := b.toInt)
    (A := s1.toInt.natAbs) (B := 2 ^ 31) (Nat.le_refl _) (by lia)
  have hprodB : (s0.toInt * a.toInt + s1.toInt * b.toInt).natAbs ≤ 2 ^ 30 * 2 ^ 31 := by
    have hmul : s0.toInt.natAbs * 2 ^ 31 + s1.toInt.natAbs * 2 ^ 31 ≤ 2 ^ 30 * 2 ^ 31 := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ hs
    lia
  have hadd1 := bv32_add_toInt (x := rvMulh s0 a) (y := rvMulh s1 b) (by lia) (by lia)
  have hadd2 := bv32_add_toInt (x := t.sshiftRight 31) (y := rvMulh s0 a + rvMulh s1 b)
    (by rw [hsr, hadd1]; split <;> lia) (by rw [hsr, hadd1]; split <;> lia)
  have hadd3 := bv32_add_toInt (x := t.sshiftRight 31 + (rvMulh s0 a + rvMulh s1 b)) (y := c1)
    (by rw [hadd2, hsr, hadd1, hc1B.1]; split <;> lia)
    (by rw [hadd2, hsr, hadd1, hc1B.1]; split <;> lia)
  have hadd4 := bv32_add_toInt (x := t.sshiftRight 31 + (rvMulh s0 a + rvMulh s1 b) + c1) (y := c2)
    (by rw [hadd3, hadd2, hsr, hadd1, hc1B.1, hc2B.1]; split <;> lia)
    (by rw [hadd3, hadd2, hsr, hadd1, hc1B.1, hc2B.1]; split <;> lia)
  have ht'Eq : (t.sshiftRight 31 + (rvMulh s0 a + rvMulh s1 b) + c1 + c2).toInt =
      (if t.toInt < 0 then -1 else 0) + (rvMulh s0 a).toInt + (rvMulh s1 b).toInt +
      (c1.toNat : Int) + (c2.toNat : Int) := by
    rw [hadd4, hadd3, hadd2, hsr, hadd1, hc1B.1, hc2B.1]
    lia
  have htNat : (t.toNat : Int) + (if t.toInt < 0 then -1 else 0) * 2 ^ 32 = t.toInt := by
    split at htEq <;> split <;> lia
  have hc1n : c1.toNat = if (s0 * a + s1 * b).ult (s1 * b) then 1 else 0 := by
    dsimp only [c1]; split <;> rfl
  have hc2n : c2.toNat = if (s0 * a + s1 * b + t).ult t then 1 else 0 := by
    dsimp only [c2]; split <;> rfl
  have ha1' : ((s0 * a + s1 * b).toNat : Int) + (c1.toNat : Int) * 2 ^ 32 =
      ((s0 * a).toNat : Int) + ((s1 * b).toNat : Int) := by
    rw [hc1n]; lia
  have ha2' : ((s0 * a + s1 * b + t).toNat : Int) + (c2.toNat : Int) * 2 ^ 32 =
      ((s0 * a + s1 * b).toNat : Int) + (t.toNat : Int) := by
    rw [hc2n]; lia
  have hexact : ((s0 * a + s1 * b + t).toNat : Int) +
      (t.sshiftRight 31 + (rvMulh s0 a + rvMulh s1 b) + c1 + c2).toInt * 2 ^ 32 =
      s0.toInt * a.toInt + s1.toInt * b.toInt + t.toInt := by
    rw [ht'Eq]
    grobner
  refine ⟨hexact, ?_⟩
  let S := s0.toInt * a.toInt + s1.toInt * b.toInt
  change S.natAbs ≤ 2 ^ 30 * 2 ^ 31 at hprodB
  change ((s0 * a + s1 * b + t).toNat : Int) + _ * 2 ^ 32 = S + t.toInt at hexact
  change (t.sshiftRight 31 + (rvMulh s0 a + rvMulh s1 b) + c1 + c2).toInt.natAbs ≤ 2 ^ 30
  lia

/-! ## 2. `divsteps_30_vt` (`0x598..0x608`): Exact 30-Step Transition Matrix -/

structure DivstepMatState where
  eta : Int
  f : Int
  g : Int
  u : Int
  v : Int
  q : Int
  r : Int

def divstepMatOne (st : DivstepMatState) : DivstepMatState :=
  if st.g % 2 = 1 then
    if st.eta < 0 then
      { eta := -st.eta - 2, f := st.g, g := (st.g - st.f) / 2,
        u := 2 * st.q, v := 2 * st.r, q := st.q - st.u, r := st.r - st.v }
    else
      { eta := st.eta - 1, f := st.f, g := (st.g + st.f) / 2,
        u := 2 * st.u, v := 2 * st.v, q := st.q + st.u, r := st.r + st.v }
  else
    { eta := st.eta - 1, f := st.f, g := st.g / 2,
      u := 2 * st.u, v := 2 * st.v, q := st.q, r := st.r }

def divstepMatRun : Nat → DivstepMatState → DivstepMatState
  | 0, st => st
  | k + 1, st => divstepMatRun k (divstepMatOne st)

theorem divstepMatOne_inv (st : DivstepMatState) (f0 g0 : Int) (j : Nat)
    (hfOdd : st.f % 2 = 1)
    (hlinF : st.u * f0 + st.v * g0 = 2 ^ j * st.f)
    (hlinG : st.q * f0 + st.r * g0 = 2 ^ j * st.g)
    (huv : st.u.natAbs + st.v.natAbs ≤ 2 ^ j)
    (hqr : st.q.natAbs + st.r.natAbs ≤ 2 ^ j) :
    let st' := divstepMatOne st
    (st'.eta, st'.f, st'.g) = divstepVtOne st.eta st.f st.g ∧
    st'.f % 2 = 1 ∧
    st'.u * f0 + st'.v * g0 = 2 ^ (j + 1) * st'.f ∧
    st'.q * f0 + st'.r * g0 = 2 ^ (j + 1) * st'.g ∧
    st'.u.natAbs + st'.v.natAbs ≤ 2 ^ (j + 1) ∧
    st'.q.natAbs + st'.r.natAbs ≤ 2 ^ (j + 1) ∧
    st'.eta.natAbs ≤ st.eta.natAbs + 2 := by
  dsimp only [divstepMatOne, divstepVtOne]
  have hpow : (2 : Int) ^ (j + 1) = 2 * 2 ^ j := by rw [Int.pow_succ, Int.mul_comm]
  have hpowN : (2 : Nat) ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  by_cases hg : st.g % 2 = 1
  · by_cases he : st.eta < 0
    · simp only [hg, he, ↓reduceIte]
      have hdiv : 2 * ((st.g - st.f) / 2) = st.g - st.f := by lia
      refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, by lia⟩
      · rw [hpow]
        grobner
      · rw [hpow]
        grobner
      · rw [hpowN]
        lia
      · rw [hpowN]
        lia
    · simp only [hg, he, ↓reduceIte]
      have hdiv : 2 * ((st.g + st.f) / 2) = st.g + st.f := by lia
      refine ⟨trivial, hfOdd, ?_, ?_, ?_, ?_, by lia⟩
      · rw [hpow]
        grobner
      · rw [hpow]
        grobner
      · rw [hpowN]
        lia
      · rw [hpowN]
        lia
  · simp only [hg, ↓reduceIte]
    have hdiv : 2 * (st.g / 2) = st.g := by lia
    refine ⟨trivial, hfOdd, ?_, ?_, ?_, ?_, by lia⟩
    · rw [hpow]
      grobner
    · rw [hpow]
      grobner
    · rw [hpowN]
      lia
    · rw [hpowN]
      lia

private theorem bv32_not_sub1_toInt {x : W32}
    (hlo : -(2 ^ 30 : Int) ≤ x.toInt) (hhi : x.toInt < 2 ^ 30) :
    ((x ^^^ (-1 : Int64).toBitVec.setWidth 32) + (-1 : Int64).toBitVec.setWidth 32).toInt =
      -x.toInt - 2 := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [hm1]
  have hnot : (x ^^^ 0xffffffff#32).toInt = -x.toInt - 1 := by
    have h1 : x ^^^ 0xffffffff#32 = ~~~x := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hff : (0xffffffff#32 : W32)[i] = true := by revert i hi; decide
      simp [hff, hi]
    rw [h1, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_not]
    have hx := x.isLt
    split <;> split <;> lia
  have hm1i : (0xffffffff#32 : W32).toInt = -1 := by decide
  rw [bv32_add_toInt (by rw [hnot, hm1i]; lia) (by rw [hnot, hm1i]; lia), hnot, hm1i]
  lia

private theorem bv32_mod_pow_step (fW gW : W32) (f g : Int) (m : Nat) (hm : m + 1 ≤ 32)
    (hfOdd : f % 2 = 1)
    (hfM : (fW.toNat : Int) % 2 ^ (m + 1) = f % 2 ^ (m + 1))
    (hgM : (gW.toNat : Int) % 2 ^ (m + 1) = g % 2 ^ (m + 1)) :
    (gW &&& 1#32 = 0#32 ↔ g % 2 = 0) ∧
    (g % 2 = 0 → ((gW.ushiftRight 1).toNat : Int) % 2 ^ m = (g / 2) % 2 ^ m) ∧
    (g % 2 = 1 → (((gW + fW).ushiftRight 1).toNat : Int) % 2 ^ m = ((g + f) / 2) % 2 ^ m) ∧
    (g % 2 = 1 → (((gW - fW).ushiftRight 1).toNat : Int) % 2 ^ m = ((g - f) / 2) % 2 ^ m) := by
  have hp2 : (2 : Int) ^ (m + 1) = 2 * 2 ^ m := by rw [Int.pow_succ, Int.mul_comm]
  have hp2pos : (0 : Int) < 2 ^ m := Int.pow_pos (by decide)
  have hp32 : (2 : Int) ^ (m + 1) ∣ 2 ^ 32 := by exact_mod_cast Nat.pow_dvd_pow 2 hm
  have hMod32 : ∀ a : Nat, ((a % 2 ^ 32 : Nat) : Int) % 2 ^ (m + 1) = (a : Int) % 2 ^ (m + 1) := by
    intro a
    rw [Int.natCast_emod]
    exact Int.emod_emod_of_dvd _ hp32
  have hDiv2 : ∀ (w : W32) (z : Int), z % 2 = 0 → (w.toNat : Int) % 2 ^ (m + 1) = z % 2 ^ (m + 1) →
      ((w.ushiftRight 1).toNat : Int) % 2 ^ m = (z / 2) % 2 ^ m := by
    intro w z hz hEq
    rw [show w.ushiftRight 1 = w >>> 1 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,
      Nat.pow_one]
    have h1 : ((w.toNat / 2 : Nat) : Int) = (w.toNat : Int) / 2 := rfl
    rw [h1]
    have h2 : (2 : Int) * ((w.toNat : Int) / 2 % 2 ^ m) = (w.toNat : Int) % (2 * 2 ^ m) := by
      have hwEven : (w.toNat : Int) % 2 = 0 := by
        have := congrArg (· % 2) hEq
        rw [hp2, Int.emod_emod_of_dvd _ (Int.dvd_mul_right 2 _),
          Int.emod_emod_of_dvd _ (Int.dvd_mul_right 2 _)] at this
        lia
      have he1 := Int.mul_ediv_add_emod ((w.toNat : Int) / 2) (2 ^ m)
      have he2 := Int.mul_ediv_add_emod (w.toNat : Int) (2 * 2 ^ m)
      have hdiv2 : 2 * ((w.toNat : Int) / 2) = w.toNat := by lia
      have hq : (w.toNat : Int) / 2 / 2 ^ m = (w.toNat : Int) / (2 * 2 ^ m) := by
        rw [Int.ediv_ediv_of_nonneg (by decide)]
      grobner
    have h3 : (2 : Int) * ((z / 2) % 2 ^ m) = z % (2 * 2 ^ m) := by
      have he1 := Int.mul_ediv_add_emod (z / 2) (2 ^ m)
      have he2 := Int.mul_ediv_add_emod z (2 * 2 ^ m)
      have hdiv2 : 2 * (z / 2) = z := by lia
      have hq : z / 2 / 2 ^ m = z / (2 * 2 ^ m) := by
        rw [Int.ediv_ediv_of_nonneg (by decide)]
      grobner
    rw [hp2] at hEq
    lia
  refine ⟨?_, fun hg0 => hDiv2 gW g hg0 hgM, fun hg1 => ?_, fun hg1 => ?_⟩
  · have hg2 : (gW.toNat : Int) % 2 = g % 2 := by
      have := congrArg (· % 2) hgM
      rw [hp2, Int.emod_emod_of_dvd _ (Int.dvd_mul_right 2 _),
        Int.emod_emod_of_dvd _ (Int.dvd_mul_right 2 _)] at this
      exact this
    constructor
    · intro h0
      have ht := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (1 : Nat) % 2 ^ 32 = 1 from rfl,
        Nat.and_one_is_mod] at ht
      lia
    · intro hg0
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (1 : Nat) % 2 ^ 32 = 1 from rfl,
        Nat.and_one_is_mod]
      lia
  · apply hDiv2 (gW + fW) (g + f) (by lia)
    rw [BitVec.toNat_add, hMod32, Int.natCast_add, Int.add_emod, hgM, hfM, ← Int.add_emod]
  · apply hDiv2 (gW - fW) (g - f) (by lia)
    have hsub : ((gW - fW).toNat : Int) % 2 ^ (m + 1) =
        ((gW.toNat : Int) - (fW.toNat : Int)) % 2 ^ (m + 1) := by
      rw [BitVec.toNat_sub]
      have hlt : fW.toNat < 2 ^ 32 := fW.isLt
      have h1 : (((2 ^ 32 - fW.toNat + gW.toNat) % 2 ^ 32 : Nat) : Int) % 2 ^ (m + 1) =
          (((2 ^ 32 - fW.toNat + gW.toNat : Nat) : Int)) % 2 ^ (m + 1) := hMod32 _
      rw [h1]
      have h2 : ((2 ^ 32 - fW.toNat + gW.toNat : Nat) : Int) =
          (gW.toNat : Int) - fW.toNat + 2 ^ 32 := by lia
      rw [h2, Int.add_emod, Int.emod_eq_zero_of_dvd hp32, Int.add_zero, Int.emod_emod]
    rw [hsub, Int.sub_emod, hgM, hfM, ← Int.sub_emod]

private noncomputable def c3DivInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x598, .imm .addi .x8 .x0 1, 2), (0x59a, .imm .addi .x9 .x0 0, 2),
   (0x59c, .imm .addi .x5 .x0 0, 2), (0x59e, .imm .addi .x6 .x0 1, 2),
   (0x5a0, .imm .addi .x7 .x0 30, 2), (0x5a2, .nop, 2)]
private noncomputable def c3DivChkOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5a4, .imm .andi .x13 .x12 1, 4)]
private noncomputable def c3DivOddPosOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5ae, .bin .add .x12 .x12 .x11, 2), (0x5b0, .imm .srli .x12 .x12 1, 2),
   (0x5b2, .bin .add .x5 .x5 .x8, 2), (0x5b4, .bin .add .x6 .x6 .x9, 2),
   (0x5b6, .imm .slli .x8 .x8 1, 2), (0x5b8, .imm .slli .x9 .x9 1, 2)]
private noncomputable def c3DivDecA0_1 : List (Nat × MegaMiniOp × Nat) :=
  [(0x5ba, .imm .addi .x10 .x10 (-1), 2)]
private noncomputable def c3DivDecT2_1 : List (Nat × MegaMiniOp × Nat) :=
  [(0x5bc, .imm .addi .x7 .x7 (-1), 2)]
private noncomputable def c3DivEvenOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5c4, .imm .srli .x12 .x12 1, 2), (0x5c6, .imm .slli .x8 .x8 1, 2),
   (0x5c8, .imm .slli .x9 .x9 1, 2)]
private noncomputable def c3DivDecA0_2 : List (Nat × MegaMiniOp × Nat) :=
  [(0x5ca, .imm .addi .x10 .x10 (-1), 2)]
private noncomputable def c3DivDecT2_2 : List (Nat × MegaMiniOp × Nat) :=
  [(0x5cc, .imm .addi .x7 .x7 (-1), 2)]
private noncomputable def c3DivEvenChkOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5d2, .imm .andi .x13 .x12 1, 4)]
private noncomputable def c3DivNotA0 : List (Nat × MegaMiniOp × Nat) :=
  [(0x5e0, .imm .xori .x10 .x10 (-1), 4)]
private noncomputable def c3DivDecA0_3 : List (Nat × MegaMiniOp × Nat) :=
  [(0x5e4, .imm .addi .x10 .x10 (-1), 2)]
private noncomputable def c3DivSwapOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5e6, .bin .add .x14 .x0 .x12, 2), (0x5e8, .bin .sub .x12 .x12 .x11, 2),
   (0x5ea, .bin .add .x11 .x0 .x14, 2), (0x5ec, .imm .srli .x12 .x12 1, 2),
   (0x5ee, .bin .sub .x14 .x5 .x8, 4), (0x5f2, .imm .slli .x8 .x5 1, 4),
   (0x5f6, .bin .add .x5 .x0 .x14, 2), (0x5f8, .bin .sub .x15 .x6 .x9, 4),
   (0x5fc, .imm .slli .x9 .x6 1, 4), (0x600, .bin .add .x6 .x0 .x15, 2)]
private noncomputable def c3DivDecT2_3 : List (Nat × MegaMiniOp × Nat) :=
  [(0x602, .imm .addi .x7 .x7 (-1), 2)]

private theorem cert_c3DivInit : decodeMegaBlock 3 0x598 6 = some c3DivInitOps := by decide
private theorem cert_c3DivChk : decodeMegaBlock 3 0x5a4 1 = some c3DivChkOps := by decide
private theorem cert_c3DivBrEven : checkBranchAt 3 0x5a8 0 .x13 .x0 28 2 = true := by decide
private theorem cert_c3DivBrNeg : checkBranchAt 3 0x5aa 2 .x10 .x0 54 4 = true := by decide
private theorem cert_c3DivOddPos : decodeMegaBlock 3 0x5ae 6 = some c3DivOddPosOps := by decide
private theorem cert_c3DivDecA0_1 : decodeMegaBlock 3 0x5ba 1 = some c3DivDecA0_1 := by decide
private theorem cert_c3DivDecT2_1 : decodeMegaBlock 3 0x5bc 1 = some c3DivDecT2_1 := by decide
private theorem cert_c3DivBr1 : checkBranchAt 3 0x5be 1 .x7 .x0 (-26) 4 = true := by decide
private theorem cert_c3DivRet1 : checkJalrAt 3 0x5c2 .x1 = true := by decide
private theorem cert_c3DivEven : decodeMegaBlock 3 0x5c4 3 = some c3DivEvenOps := by decide
private theorem cert_c3DivDecA0_2 : decodeMegaBlock 3 0x5ca 1 = some c3DivDecA0_2 := by decide
private theorem cert_c3DivDecT2_2 : decodeMegaBlock 3 0x5cc 1 = some c3DivDecT2_2 := by decide
private theorem cert_c3DivBr2Done : checkBranchAt 3 0x5ce 0 .x7 .x0 16 4 = true := by decide
private theorem cert_c3DivEvenChk : decodeMegaBlock 3 0x5d2 1 = some c3DivEvenChkOps := by decide
private theorem cert_c3DivBr2Even : checkBranchAt 3 0x5d6 0 .x13 .x0 (-18) 2 = true := by decide
private theorem cert_c3DivBr2Neg : checkBranchAt 3 0x5d8 2 .x10 .x0 8 4 = true := by decide
private theorem cert_c3DivJ2Pos : checkJalAt 3 0x5dc .x0 (-46) 2 = true := by decide
private theorem cert_c3DivRet2 : checkJalrAt 3 0x5de .x1 = true := by decide
private theorem cert_c3DivNotA0 : decodeMegaBlock 3 0x5e0 1 = some c3DivNotA0 := by decide
private theorem cert_c3DivDecA0_3 : decodeMegaBlock 3 0x5e4 1 = some c3DivDecA0_3 := by decide
private theorem cert_c3DivSwap : decodeMegaBlock 3 0x5e6 10 = some c3DivSwapOps := by decide
private theorem cert_c3DivDecT2_3 : decodeMegaBlock 3 0x602 1 = some c3DivDecT2_3 := by decide
private theorem cert_c3DivBr3 : checkBranchAt 3 0x604 1 .x7 .x0 (-96) 4 = true := by decide
private theorem cert_c3DivRet3 : checkJalrAt 3 0x608 .x1 = true := by decide

private theorem c3_div_step_dec (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat)
    (hdec : decodeMegaBlock cid pc 1 = some [(pc, .imm .addi rd rd (-1), sz)])
    (hw : isWritableSReg rd = true) (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded cid im0) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec cid tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.pc = w32 pc + w32 sz ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 rd = getSReg c0 rd + (-1 : Int64).toBitVec.setWidth 32 ∧
      ∀ r, r ≠ rd → getSReg c1 r = getSReg c0 r := by
  let ops : List (Nat × MegaMiniOp × Nat) := [(pc, .imm .addi rd rd (-1), sz)]
  let r := evalMegaBlock ops c0 im0 []
  have hblk := coreIoExec_of_megaBlock cid 1 pc ops hdec c0 im0 [] hpc hnt hnp hld (by trivial)
  refine ⟨r.2.2.2, r.1, rfl, hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩),
    by change c0.pc + w32 sz = w32 pc + w32 sz; rw [hpc],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp,
    by change getSReg { setSReg c0 rd (getSReg c0 rd + (-1 : Int64).toBitVec.setWidth 32)
         with pc := c0.pc + w32 sz } rd = _
       rw [getSReg_with_pc, getSReg_setSReg_same _ hw],
    fun reg hne => by
      change getSReg { setSReg c0 rd _ with pc := _ } reg = getSReg c0 reg
      rw [getSReg_with_pc, getSReg_setSReg_ne _ hne.symm]⟩

private theorem c3_div_step_not (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = 0x5e0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.pc = 0x5e4#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x10 = getSReg c0 .x10 ^^^ (-1 : Int64).toBitVec.setWidth 32 ∧
      ∀ r, r ≠ .x10 → getSReg c1 r = getSReg c0 r := by
  have hw10 : isWritableSReg .x10 = true := by decide
  let r := evalMegaBlock c3DivNotA0 c0 im0 []
  have hblk := coreIoExec_of_megaBlock 3 1 0x5e0 c3DivNotA0 cert_c3DivNotA0 c0 im0 []
    hpc hnt hnp hld (by trivial)
  refine ⟨r.2.2.2, r.1, rfl, hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩),
    by rw [evalMegaBlock_pc, hpc]; decide,
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp,
    by change getSReg { setSReg c0 .x10 (getSReg c0 .x10 ^^^ (-1 : Int64).toBitVec.setWidth 32)
         with pc := c0.pc + 4#32 } .x10 = _
       rw [getSReg_with_pc, getSReg_setSReg_same _ hw10],
    fun reg hne => by
      change getSReg { setSReg c0 .x10 _ with pc := _ } reg = getSReg c0 reg
      rw [getSReg_with_pc, getSReg_setSReg_ne _ hne.symm]⟩

private theorem bv32_add_neg1_toInt {x : W32}
    (hlo : -(2 ^ 31 : Int) + 1 ≤ x.toInt) :
    (x + (-1 : Int64).toBitVec.setWidth 32).toInt = x.toInt - 1 := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hm1i : (0xffffffff#32 : W32).toInt = -1 := by decide
  have hx := bv32_toInt_bounds x
  rw [hm1, bv32_add_toInt (by rw [hm1i]; lia) (by rw [hm1i]; lia), hm1i]
  lia

private theorem bv32_dec_nat (k : Nat) :
    w32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 k := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [hm1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

private theorem bv32_shl1_i64 (x : W32) : x <<< (1 : Int64).toBitVec.toNat = x <<< 1 := rfl
private theorem bv32_shr1_i64 (x : W32) :
    x.ushiftRight (1 : Int64).toBitVec.toNat = x.ushiftRight 1 := rfl

private theorem c3_div_mod_shrink {w : W32} {z : Int} {m : Nat}
    (h : (w.toNat : Int) % 2 ^ (m + 1) = z % 2 ^ (m + 1)) :
    (w.toNat : Int) % 2 ^ m = z % 2 ^ m := by
  have hdvd : (2 : Int) ^ m ∣ 2 ^ (m + 1) := by
    rw [Int.pow_succ]
    exact Int.dvd_mul_right _ _
  have := congrArg (· % 2 ^ m) h
  rwa [Int.emod_emod_of_dvd _ hdvd, Int.emod_emod_of_dvd _ hdvd] at this

private abbrev DivLoopEntry (c : CSt) (st : DivstepMatState) : Prop :=
  c.pc = 0x5a4#32 ∨ (c.pc = 0x5c4#32 ∧ st.g % 2 = 0) ∨
  (c.pc = 0x5ae#32 ∧ st.g % 2 = 1 ∧ ¬ st.eta < 0) ∨
  (c.pc = 0x5e0#32 ∧ st.g % 2 = 1 ∧ st.eta < 0)

private theorem c3_div_step_odd_pos (m : Nat) (hm : m ≤ 29)
    (c0 : CSt) (im0 : Imem) (ra : W32) (st : DivstepMatState)
    (hraEv : ra &&& ~~~1#32 = ra) (hpc : c0.pc = 0x5ae#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 3 im0)
    (h1 : getSReg c0 .x1 = ra) (h7 : getSReg c0 .x7 = w32 (m + 1))
    (h10 : (getSReg c0 .x10).toInt = st.eta) (_hetaB : st.eta.natAbs ≤ 2 ^ 20)
    (hfOdd : st.f % 2 = 1) (hg1 : st.g % 2 = 1) (hne : ¬ st.eta < 0)
    (h11M : ((getSReg c0 .x11).toNat : Int) % 2 ^ (m + 1) = st.f % 2 ^ (m + 1))
    (h12M : ((getSReg c0 .x12).toNat : Int) % 2 ^ (m + 1) = st.g % 2 ^ (m + 1))
    (h8 : (getSReg c0 .x8).toInt = st.u) (h9 : (getSReg c0 .x9).toInt = st.v)
    (h5 : (getSReg c0 .x5).toInt = st.q) (h6 : (getSReg c0 .x6).toInt = st.r)
    (huv : st.u.natAbs + st.v.natAbs ≤ 2 ^ 29) (hqr : st.q.natAbs + st.r.natAbs ≤ 2 ^ 29) :
    let st' := divstepMatOne st
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧ getSReg c1 .x7 = w32 m ∧
      (getSReg c1 .x10).toInt = st'.eta ∧
      (getSReg c1 .x8).toInt = st'.u ∧ (getSReg c1 .x9).toInt = st'.v ∧
      (getSReg c1 .x5).toInt = st'.q ∧ (getSReg c1 .x6).toInt = st'.r ∧
      ((getSReg c1 .x11).toNat : Int) % 2 ^ m = st'.f % 2 ^ m ∧
      ((getSReg c1 .x12).toNat : Int) % 2 ^ m = st'.g % 2 ^ m ∧
      (if m = 0 then c1.pc = ra else DivLoopEntry c1 st') := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hmod := bv32_mod_pow_step (getSReg c0 .x11) (getSReg c0 .x12) st.f st.g m (by lia)
    hfOdd h11M h12M
  let r1 := evalMegaBlock c3DivOddPosOps c0 im0 []
  have hblk1 := coreIoExec_of_megaBlock 3 6 0x5ae c3DivOddPosOps cert_c3DivOddPos c0 im0 []
    hpc hnt hnp hld (by simp [c3DivOddPosOps, mpC, mp0, mpB, mpI])
  dsimp only at hblk1
  have hpc1 : r1.1.pc = 0x5ba#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt1 : r1.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp1 : r1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  obtain ⟨trD1, cD1, hcmD1, hexD1, hpcD1, hntD1, hnpD1, h10D1, hfrD1⟩ :=
    c3_div_step_dec 3 0x5ba .x10 2 cert_c3DivDecA0_1 hw10 r1.1 im0 hpc1 hnt1 hnp1 hld
  obtain ⟨trD2, cD2, hcmD2, hexD2, hpcD2, hntD2, hnpD2, h7D2, hfrD2⟩ :=
    c3_div_step_dec 3 0x5bc .x7 2 cert_c3DivDecT2_1 hw7 cD1 im0 (by rw [hpcD1]; decide) hntD1 hnpD1
      hld
  have hpcD2' : cD2.pc = 0x5be#32 := by rw [hpcD2]; decide
  have hregR1 : getSReg r1.1 .x1 = ra ∧ getSReg r1.1 .x2 = getSReg c0 .x2 ∧
      getSReg r1.1 .x7 = w32 (m + 1) ∧ getSReg r1.1 .x10 = getSReg c0 .x10 ∧
      getSReg r1.1 .x11 = getSReg c0 .x11 ∧
      getSReg r1.1 .x12 = (getSReg c0 .x12 + getSReg c0 .x11).ushiftRight 1 ∧
      getSReg r1.1 .x5 = getSReg c0 .x5 + getSReg c0 .x8 ∧
      getSReg r1.1 .x6 = getSReg c0 .x6 + getSReg c0 .x9 ∧
      getSReg r1.1 .x8 = getSReg c0 .x8 <<< 1 ∧ getSReg r1.1 .x9 = getSReg c0 .x9 <<< 1 := by
    simp only [r1, c3DivOddPosOps, evC, ev0, exB, exI, ebA, eiSl,
        eiSr, getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
        getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw12,
        reduceCtorEq, ↓reduceIte, h1, h7, bv32_shl1_i64, bv32_shr1_i64, and_self]
  have hstEq : divstepMatOne st =
      { eta := st.eta - 1, f := st.f, g := (st.g + st.f) / 2,
        u := 2 * st.u, v := 2 * st.v, q := st.q + st.u, r := st.r + st.v } := by
    unfold divstepMatOne
    rw [ite_eq_left hg1, ite_eq_right hne]
  have h7Fin : getSReg cD2 .x7 = w32 m := by
    rw [h7D2, hfrD1 .x7 (by decide), hregR1.2.2.1, bv32_dec_nat]
  have h10Fin : (getSReg cD2 .x10).toInt = (divstepMatOne st).eta := by
    rw [hfrD2 .x10 (by decide), h10D1, hregR1.2.2.2.1, bv32_add_neg1_toInt (by lia), h10, hstEq]
  have h8Fin : (getSReg cD2 .x8).toInt = (divstepMatOne st).u := by
    rw [hfrD2 .x8 (by decide), hfrD1 .x8 (by decide), hregR1.2.2.2.2.2.2.2.2.1,
      bv32_shl1_toInt (by lia) (by lia), h8, hstEq]
  have h9Fin : (getSReg cD2 .x9).toInt = (divstepMatOne st).v := by
    rw [hfrD2 .x9 (by decide), hfrD1 .x9 (by decide), hregR1.2.2.2.2.2.2.2.2.2,
      bv32_shl1_toInt (by lia) (by lia), h9, hstEq]
  have h5Fin : (getSReg cD2 .x5).toInt = (divstepMatOne st).q := by
    rw [hfrD2 .x5 (by decide), hfrD1 .x5 (by decide), hregR1.2.2.2.2.2.2.1,
      bv32_add_toInt (by lia) (by lia), h5, h8, hstEq]
  have h6Fin : (getSReg cD2 .x6).toInt = (divstepMatOne st).r := by
    rw [hfrD2 .x6 (by decide), hfrD1 .x6 (by decide), hregR1.2.2.2.2.2.2.2.1,
      bv32_add_toInt (by lia) (by lia), h6, h9, hstEq]
  have h1Fin : getSReg cD2 .x1 = ra :=
    by rw [hfrD2 .x1 (by decide), hfrD1 .x1 (by decide), hregR1.1]
  have h2Fin : getSReg cD2 .x2 = getSReg c0 .x2 := by
    rw [hfrD2 .x2 (by decide), hfrD1 .x2 (by decide), hregR1.2.1]
  have h11FinM : ((getSReg cD2 .x11).toNat : Int) % 2 ^ m = (divstepMatOne st).f % 2 ^ m := by
    rw [hfrD2 .x11 (by decide), hfrD1 .x11 (by decide), hregR1.2.2.2.2.1, hstEq]
    exact c3_div_mod_shrink h11M
  have h12FinM : ((getSReg cD2 .x12).toNat : Int) % 2 ^ m = (divstepMatOne st).g % 2 ^ m := by
    rw [hfrD2 .x12 (by decide), hfrD1 .x12 (by decide), hregR1.2.2.2.2.2.1, hstEq]
    exact hmod.2.2.1 hg1
  have hbr := coreIoExec_branch_tgt 3 0x5be 1 .x7 .x0 (-26) 4 0x5a4#32 0x5c2#32 cert_c3DivBr1
    (by decide) (by decide) (by decide) cD2 im0 hpcD2' hntD2 hnpD2 hld
  by_cases hm0 : m = 0
  · subst hm0
    have hcF : branchCond 1 (getSReg cD2 .x7) (getSReg cD2 .x0) = false := by
      rw [h7Fin, c3ia_getSReg_x0]; rfl
    have hbr' : CoreIoExec 3 [(0x5be#32, .pure)] (fun c im => c = cD2 ∧ im = im0)
        (fun c im => c = { cD2 with pc := 0x5c2#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
    have hret := coreIoExec_jalr 3 0x5c2 .x1 cert_c3DivRet1 { cD2 with pc := 0x5c2#32 } im0
      rfl hntD2 hnpD2 hld (by rw [getSReg_with_pc, h1Fin]; exact hraEv)
    have hret' : CoreIoExec 3 [(0x5c2#32, .pure)] (fun c im => c = { cD2 with pc := 0x5c2#32 } ∧
      im = im0)
        (fun c im => c = { cD2 with pc := ra } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [getSReg_with_pc, h1Fin] using hret
    refine ⟨_, { cD2 with pc := ra }, ?_,
      ((((hblk1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hexD1).trans
        hexD2).trans (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hret',
      hntD2, hnpD2, by rw [getSReg_with_pc]; exact h1Fin, by rw [getSReg_with_pc]; exact h2Fin,
      by rw [getSReg_with_pc]; exact h7Fin, by rw [getSReg_with_pc]; exact h10Fin,
      by rw [getSReg_with_pc]; exact h8Fin, by rw [getSReg_with_pc]; exact h9Fin,
      by rw [getSReg_with_pc]; exact h5Fin, by rw [getSReg_with_pc]; exact h6Fin,
      by rw [getSReg_with_pc]; exact h11FinM, by rw [getSReg_with_pc]; exact h12FinM, rfl⟩
    simp only [commProj_append,
      show commProj (evalMegaBlock c3DivOddPosOps c0 im0 []).2.2.2 = [] from rfl, hcmD1, hcmD2,
      show commProj [(0x5be#32, .pure)] = [] from rfl,
      show commProj [(0x5c2#32, .pure)] = [] from rfl, List.nil_append]
  · have hcT : branchCond 1 (getSReg cD2 .x7) (getSReg cD2 .x0) = true := by
      rw [h7Fin, c3ia_getSReg_x0]
      simp only [branchCond, bne_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      simp [BitVec.toNat_ofNat] at this
      lia
    have hbr' : CoreIoExec 3 [(0x5be#32, .pure)] (fun c im => c = cD2 ∧ im = im0)
        (fun c im => c = { cD2 with pc := 0x5a4#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
    refine ⟨_, { cD2 with pc := 0x5a4#32 }, ?_,
      (((hblk1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hexD1).trans
        hexD2).trans hbr',
      hntD2, hnpD2, by rw [getSReg_with_pc]; exact h1Fin, by rw [getSReg_with_pc]; exact h2Fin,
      by rw [getSReg_with_pc]; exact h7Fin, by rw [getSReg_with_pc]; exact h10Fin,
      by rw [getSReg_with_pc]; exact h8Fin, by rw [getSReg_with_pc]; exact h9Fin,
      by rw [getSReg_with_pc]; exact h5Fin, by rw [getSReg_with_pc]; exact h6Fin,
      by rw [getSReg_with_pc]; exact h11FinM, by rw [getSReg_with_pc]; exact h12FinM,
      by rw [ite_eq_right hm0]; exact Or.inl rfl⟩
    simp only [commProj_append,
      show commProj (evalMegaBlock c3DivOddPosOps c0 im0 []).2.2.2 = [] from rfl, hcmD1, hcmD2,
      show commProj [(0x5be#32, .pure)] = [] from rfl, List.nil_append]

private theorem c3_div_step_odd_neg (m : Nat) (hm : m ≤ 29)
    (c0 : CSt) (im0 : Imem) (ra : W32) (st : DivstepMatState)
    (hraEv : ra &&& ~~~1#32 = ra) (hpc : c0.pc = 0x5e0#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 3 im0)
    (h1 : getSReg c0 .x1 = ra) (h7 : getSReg c0 .x7 = w32 (m + 1))
    (h10 : (getSReg c0 .x10).toInt = st.eta) (hetaB : st.eta.natAbs ≤ 2 ^ 20)
    (hfOdd : st.f % 2 = 1) (hg1 : st.g % 2 = 1) (hlt : st.eta < 0)
    (h11M : ((getSReg c0 .x11).toNat : Int) % 2 ^ (m + 1) = st.f % 2 ^ (m + 1))
    (h12M : ((getSReg c0 .x12).toNat : Int) % 2 ^ (m + 1) = st.g % 2 ^ (m + 1))
    (h8 : (getSReg c0 .x8).toInt = st.u) (h9 : (getSReg c0 .x9).toInt = st.v)
    (h5 : (getSReg c0 .x5).toInt = st.q) (h6 : (getSReg c0 .x6).toInt = st.r)
    (huv : st.u.natAbs + st.v.natAbs ≤ 2 ^ 29) (hqr : st.q.natAbs + st.r.natAbs ≤ 2 ^ 29) :
    let st' := divstepMatOne st
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧ getSReg c1 .x7 = w32 m ∧
      (getSReg c1 .x10).toInt = st'.eta ∧
      (getSReg c1 .x8).toInt = st'.u ∧ (getSReg c1 .x9).toInt = st'.v ∧
      (getSReg c1 .x5).toInt = st'.q ∧ (getSReg c1 .x6).toInt = st'.r ∧
      ((getSReg c1 .x11).toNat : Int) % 2 ^ m = st'.f % 2 ^ m ∧
      ((getSReg c1 .x12).toNat : Int) % 2 ^ m = st'.g % 2 ^ m ∧
      (if m = 0 then c1.pc = ra else DivLoopEntry c1 st') := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hmod := bv32_mod_pow_step (getSReg c0 .x11) (getSReg c0 .x12) st.f st.g m (by lia)
    hfOdd h11M h12M
  obtain ⟨trN, cN, hcmN, hexN, hpcN, hntN, hnpN, h10N, hfrN⟩ :=
    c3_div_step_not c0 im0 hpc hnt hnp hld
  obtain ⟨trDA, cDA, hcmDA, hexDA, hpcDA, hntDA, hnpDA, h10DA, hfrDA⟩ :=
    c3_div_step_dec 3 0x5e4 .x10 2 cert_c3DivDecA0_3 hw10 cN im0 hpcN hntN hnpN hld
  have hpcDA' : cDA.pc = 0x5e6#32 := by rw [hpcDA]; decide
  let rSw := evalMegaBlock c3DivSwapOps cDA im0 []
  have hblkSw := coreIoExec_of_megaBlock 3 10 0x5e6 c3DivSwapOps cert_c3DivSwap cDA im0 []
    hpcDA' hntDA hnpDA hld (by simp [c3DivSwapOps, mpC, mp0, mpB, mpI])
  dsimp only at hblkSw
  have hpcSw : rSw.1.pc = 0x602#32 := by rw [evalMegaBlock_pc, hpcDA']; decide
  have hntSw : rSw.1.trapped = false := (evalMegaBlock_trapped ..).trans hntDA
  have hnpSw : rSw.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpDA
  obtain ⟨trDT, cDT, hcmDT, hexDT, hpcDT, hntDT, hnpDT, h7DT, hfrDT⟩ :=
    c3_div_step_dec 3 0x602 .x7 2 cert_c3DivDecT2_3 hw7 rSw.1 im0 hpcSw hntSw hnpSw hld
  have hpcDT' : cDT.pc = 0x604#32 := by rw [hpcDT]; decide
  have hgetDA : ∀ reg, reg ≠ .x10 → getSReg cDA reg = getSReg c0 reg := fun reg hne => by
    rw [hfrDA reg hne, hfrN reg hne]
  have hregSw : getSReg rSw.1 .x1 = ra ∧ getSReg rSw.1 .x2 = getSReg c0 .x2 ∧
      getSReg rSw.1 .x7 = w32 (m + 1) ∧ getSReg rSw.1 .x10 = getSReg cDA .x10 ∧
      getSReg rSw.1 .x11 = getSReg c0 .x12 ∧
      getSReg rSw.1 .x12 = (getSReg c0 .x12 - getSReg c0 .x11).ushiftRight 1 ∧
      getSReg rSw.1 .x8 = getSReg c0 .x5 <<< 1 ∧ getSReg rSw.1 .x9 = getSReg c0 .x6 <<< 1 ∧
      getSReg rSw.1 .x5 = getSReg c0 .x5 - getSReg c0 .x8 ∧
      getSReg rSw.1 .x6 = getSReg c0 .x6 - getSReg c0 .x9 := by
    simp only [rSw, c3DivSwapOps, evC, ev0, exB, exI, ebA, ebS, eiSl,
        eiSr, getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
        getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, c3ia_getSReg_x0, BitVec.zero_add, bv32_shl1_i64,
        bv32_shr1_i64, hgetDA .x1 (by decide), hgetDA .x2 (by decide),
        hgetDA .x7 (by decide), hgetDA .x11 (by decide), hgetDA .x12 (by decide),
        hgetDA .x8 (by decide), hgetDA .x9 (by decide), hgetDA .x5 (by decide),
        hgetDA .x6 (by decide), h1, h7, and_self]
  have hstEq : divstepMatOne st =
      { eta := -st.eta - 2, f := st.g, g := (st.g - st.f) / 2,
        u := 2 * st.q, v := 2 * st.r, q := st.q - st.u, r := st.r - st.v } := by
    unfold divstepMatOne
    rw [ite_eq_left hg1, ite_eq_left hlt]
  have h7Fin : getSReg cDT .x7 = w32 m := by rw [h7DT, hregSw.2.2.1, bv32_dec_nat]
  have h10Fin : (getSReg cDT .x10).toInt = (divstepMatOne st).eta := by
    rw [hfrDT .x10 (by decide), hregSw.2.2.2.1, h10DA, h10N,
      bv32_not_sub1_toInt (by lia) (by lia), h10, hstEq]
  have h8Fin : (getSReg cDT .x8).toInt = (divstepMatOne st).u := by
    rw [hfrDT .x8 (by decide), hregSw.2.2.2.2.2.2.1, bv32_shl1_toInt (by lia) (by lia), h5,
      hstEq]
  have h9Fin : (getSReg cDT .x9).toInt = (divstepMatOne st).v := by
    rw [hfrDT .x9 (by decide), hregSw.2.2.2.2.2.2.2.1, bv32_shl1_toInt (by lia) (by lia), h6,
      hstEq]
  have h5Fin : (getSReg cDT .x5).toInt = (divstepMatOne st).q := by
    rw [hfrDT .x5 (by decide), hregSw.2.2.2.2.2.2.2.2.1, bv32_sub_toInt (by lia) (by lia), h5,
      h8, hstEq]
  have h6Fin : (getSReg cDT .x6).toInt = (divstepMatOne st).r := by
    rw [hfrDT .x6 (by decide), hregSw.2.2.2.2.2.2.2.2.2, bv32_sub_toInt (by lia) (by lia), h6,
      h9, hstEq]
  have h1Fin : getSReg cDT .x1 = ra := by rw [hfrDT .x1 (by decide), hregSw.1]
  have h2Fin : getSReg cDT .x2 = getSReg c0 .x2 := by rw [hfrDT .x2 (by decide), hregSw.2.1]
  have h11FinM : ((getSReg cDT .x11).toNat : Int) % 2 ^ m = (divstepMatOne st).f % 2 ^ m := by
    rw [hfrDT .x11 (by decide), hregSw.2.2.2.2.1, hstEq]
    exact c3_div_mod_shrink h12M
  have h12FinM : ((getSReg cDT .x12).toNat : Int) % 2 ^ m = (divstepMatOne st).g % 2 ^ m := by
    rw [hfrDT .x12 (by decide), hregSw.2.2.2.2.2.1, hstEq]
    exact hmod.2.2.2 hg1
  have hbr := coreIoExec_branch_tgt 3 0x604 1 .x7 .x0 (-96) 4 0x5a4#32 0x608#32 cert_c3DivBr3
    (by decide) (by decide) (by decide) cDT im0 hpcDT' hntDT hnpDT hld
  by_cases hm0 : m = 0
  · subst hm0
    have hcF : branchCond 1 (getSReg cDT .x7) (getSReg cDT .x0) = false := by
      rw [h7Fin, c3ia_getSReg_x0]; rfl
    have hbr' : CoreIoExec 3 [(0x604#32, .pure)] (fun c im => c = cDT ∧ im = im0)
        (fun c im => c = { cDT with pc := 0x608#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
    have hret := coreIoExec_jalr 3 0x608 .x1 cert_c3DivRet3 { cDT with pc := 0x608#32 } im0
      rfl hntDT hnpDT hld (by rw [getSReg_with_pc, h1Fin]; exact hraEv)
    have hret' : CoreIoExec 3 [(0x608#32, .pure)] (fun c im => c = { cDT with pc := 0x608#32 } ∧
      im = im0)
        (fun c im => c = { cDT with pc := ra } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [getSReg_with_pc, h1Fin] using hret
    refine ⟨_, { cDT with pc := ra }, ?_,
      (((((hexN.trans hexDA).trans (hblkSw.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
        h.2.1⟩))).trans
        hexDT).trans (hbr'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hret'),
      hntDT, hnpDT, by rw [getSReg_with_pc]; exact h1Fin, by rw [getSReg_with_pc]; exact h2Fin,
      by rw [getSReg_with_pc]; exact h7Fin, by rw [getSReg_with_pc]; exact h10Fin,
      by rw [getSReg_with_pc]; exact h8Fin, by rw [getSReg_with_pc]; exact h9Fin,
      by rw [getSReg_with_pc]; exact h5Fin, by rw [getSReg_with_pc]; exact h6Fin,
      by rw [getSReg_with_pc]; exact h11FinM, by rw [getSReg_with_pc]; exact h12FinM, rfl⟩
    simp only [commProj_append, hcmN, hcmDA,
      show commProj (evalMegaBlock c3DivSwapOps cDA im0 []).2.2.2 = [] from rfl, hcmDT,
      show commProj [(0x604#32, .pure)] = [] from rfl,
      show commProj [(0x608#32, .pure)] = [] from rfl, List.nil_append]
  · have hcT : branchCond 1 (getSReg cDT .x7) (getSReg cDT .x0) = true := by
      rw [h7Fin, c3ia_getSReg_x0]
      simp only [branchCond, bne_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      simp [BitVec.toNat_ofNat] at this
      lia
    have hbr' : CoreIoExec 3 [(0x604#32, .pure)] (fun c im => c = cDT ∧ im = im0)
        (fun c im => c = { cDT with pc := 0x5a4#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
    refine ⟨_, { cDT with pc := 0x5a4#32 }, ?_,
      ((((hexN.trans hexDA).trans (hblkSw.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
        h.2.1⟩))).trans
        hexDT).trans hbr'),
      hntDT, hnpDT, by rw [getSReg_with_pc]; exact h1Fin, by rw [getSReg_with_pc]; exact h2Fin,
      by rw [getSReg_with_pc]; exact h7Fin, by rw [getSReg_with_pc]; exact h10Fin,
      by rw [getSReg_with_pc]; exact h8Fin, by rw [getSReg_with_pc]; exact h9Fin,
      by rw [getSReg_with_pc]; exact h5Fin, by rw [getSReg_with_pc]; exact h6Fin,
      by rw [getSReg_with_pc]; exact h11FinM, by rw [getSReg_with_pc]; exact h12FinM,
      by rw [ite_eq_right hm0]; exact Or.inl rfl⟩
    simp only [commProj_append, hcmN, hcmDA,
      show commProj (evalMegaBlock c3DivSwapOps cDA im0 []).2.2.2 = [] from rfl, hcmDT,
      show commProj [(0x604#32, .pure)] = [] from rfl, List.nil_append]

private theorem c3_div_step_even (m : Nat) (hm : m ≤ 29)
    (c0 : CSt) (im0 : Imem) (ra : W32) (st : DivstepMatState)
    (hraEv : ra &&& ~~~1#32 = ra) (hpc : c0.pc = 0x5c4#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 3 im0)
    (h1 : getSReg c0 .x1 = ra) (h7 : getSReg c0 .x7 = w32 (m + 1))
    (h10 : (getSReg c0 .x10).toInt = st.eta) (hetaB : st.eta.natAbs ≤ 2 ^ 20)
    (hfOdd : st.f % 2 = 1) (hg0 : st.g % 2 = 0)
    (h11M : ((getSReg c0 .x11).toNat : Int) % 2 ^ (m + 1) = st.f % 2 ^ (m + 1))
    (h12M : ((getSReg c0 .x12).toNat : Int) % 2 ^ (m + 1) = st.g % 2 ^ (m + 1))
    (h8 : (getSReg c0 .x8).toInt = st.u) (h9 : (getSReg c0 .x9).toInt = st.v)
    (h5 : (getSReg c0 .x5).toInt = st.q) (h6 : (getSReg c0 .x6).toInt = st.r)
    (huv : st.u.natAbs + st.v.natAbs ≤ 2 ^ 29) :
    let st' := divstepMatOne st
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧ getSReg c1 .x7 = w32 m ∧
      (getSReg c1 .x10).toInt = st'.eta ∧
      (getSReg c1 .x8).toInt = st'.u ∧ (getSReg c1 .x9).toInt = st'.v ∧
      (getSReg c1 .x5).toInt = st'.q ∧ (getSReg c1 .x6).toInt = st'.r ∧
      ((getSReg c1 .x11).toNat : Int) % 2 ^ m = st'.f % 2 ^ m ∧
      ((getSReg c1 .x12).toNat : Int) % 2 ^ m = st'.g % 2 ^ m ∧
      (if m = 0 then c1.pc = ra else DivLoopEntry c1 st') := by
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hmod := bv32_mod_pow_step (getSReg c0 .x11) (getSReg c0 .x12) st.f st.g m (by lia)
    hfOdd h11M h12M
  let rE := evalMegaBlock c3DivEvenOps c0 im0 []
  have hblkE := coreIoExec_of_megaBlock 3 3 0x5c4 c3DivEvenOps cert_c3DivEven c0 im0 []
    hpc hnt hnp hld (by simp [c3DivEvenOps, mpC, mp0, mpI])
  dsimp only at hblkE
  have hpcE : rE.1.pc = 0x5ca#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  obtain ⟨trD1, cD1, hcmD1, hexD1, hpcD1, hntD1, hnpD1, h10D1, hfrD1⟩ :=
    c3_div_step_dec 3 0x5ca .x10 2 cert_c3DivDecA0_2 hw10 rE.1 im0 hpcE hntE hnpE hld
  obtain ⟨trD2, cD2, hcmD2, hexD2, hpcD2, hntD2, hnpD2, h7D2, hfrD2⟩ :=
    c3_div_step_dec 3 0x5cc .x7 2 cert_c3DivDecT2_2 hw7 cD1 im0 (by rw [hpcD1]; decide) hntD1 hnpD1
      hld
  have hpcD2' : cD2.pc = 0x5ce#32 := by rw [hpcD2]; decide
  have hregE : getSReg rE.1 .x1 = ra ∧ getSReg rE.1 .x2 = getSReg c0 .x2 ∧
      getSReg rE.1 .x7 = w32 (m + 1) ∧ getSReg rE.1 .x10 = getSReg c0 .x10 ∧
      getSReg rE.1 .x11 = getSReg c0 .x11 ∧ getSReg rE.1 .x12 = (getSReg c0 .x12).ushiftRight 1 ∧
      getSReg rE.1 .x8 = getSReg c0 .x8 <<< 1 ∧ getSReg rE.1 .x9 = getSReg c0 .x9 <<< 1 ∧
      getSReg rE.1 .x5 = getSReg c0 .x5 ∧ getSReg rE.1 .x6 = getSReg c0 .x6 := by
    simp only [rE, c3DivEvenOps, evC, ev0, exI, eiSl, eiSr, getSReg_with_pc,
        getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw12,
        reduceCtorEq, ↓reduceIte, h1, h7, bv32_shl1_i64, bv32_shr1_i64, and_self]
  have hstEq : divstepMatOne st =
      { eta := st.eta - 1, f := st.f, g := st.g / 2,
        u := 2 * st.u, v := 2 * st.v, q := st.q, r := st.r } := by
    unfold divstepMatOne
    rw [ite_eq_right (by lia)]
  have h7Fin : getSReg cD2 .x7 = w32 m := by
    rw [h7D2, hfrD1 .x7 (by decide), hregE.2.2.1, bv32_dec_nat]
  have h10Fin : (getSReg cD2 .x10).toInt = (divstepMatOne st).eta := by
    rw [hfrD2 .x10 (by decide), h10D1, hregE.2.2.2.1, bv32_add_neg1_toInt (by lia), h10, hstEq]
  have h8Fin : (getSReg cD2 .x8).toInt = (divstepMatOne st).u := by
    rw [hfrD2 .x8 (by decide), hfrD1 .x8 (by decide), hregE.2.2.2.2.2.2.1,
      bv32_shl1_toInt (by lia) (by lia), h8, hstEq]
  have h9Fin : (getSReg cD2 .x9).toInt = (divstepMatOne st).v := by
    rw [hfrD2 .x9 (by decide), hfrD1 .x9 (by decide), hregE.2.2.2.2.2.2.2.1,
      bv32_shl1_toInt (by lia) (by lia), h9, hstEq]
  have h5Fin : (getSReg cD2 .x5).toInt = (divstepMatOne st).q := by
    rw [hfrD2 .x5 (by decide), hfrD1 .x5 (by decide), hregE.2.2.2.2.2.2.2.2.1, h5, hstEq]
  have h6Fin : (getSReg cD2 .x6).toInt = (divstepMatOne st).r := by
    rw [hfrD2 .x6 (by decide), hfrD1 .x6 (by decide), hregE.2.2.2.2.2.2.2.2.2, h6, hstEq]
  have h1Fin : getSReg cD2 .x1 = ra := by rw [hfrD2 .x1 (by decide), hfrD1 .x1 (by decide), hregE.1]
  have h2Fin : getSReg cD2 .x2 = getSReg c0 .x2 := by
    rw [hfrD2 .x2 (by decide), hfrD1 .x2 (by decide), hregE.2.1]
  have h11FinM : ((getSReg cD2 .x11).toNat : Int) % 2 ^ m = (divstepMatOne st).f % 2 ^ m := by
    rw [hfrD2 .x11 (by decide), hfrD1 .x11 (by decide), hregE.2.2.2.2.1, hstEq]
    exact c3_div_mod_shrink h11M
  have h12FinM : ((getSReg cD2 .x12).toNat : Int) % 2 ^ m = (divstepMatOne st).g % 2 ^ m := by
    rw [hfrD2 .x12 (by decide), hfrD1 .x12 (by decide), hregE.2.2.2.2.2.1, hstEq]
    exact hmod.2.1 hg0
  have hbrD := coreIoExec_branch_tgt 3 0x5ce 0 .x7 .x0 16 4 0x5de#32 0x5d2#32 cert_c3DivBr2Done
    (by decide) (by decide) (by decide) cD2 im0 hpcD2' hntD2 hnpD2 hld
  cases m with
  | zero =>
    have hcT : branchCond 0 (getSReg cD2 .x7) (getSReg cD2 .x0) = true := by
      rw [h7Fin, c3ia_getSReg_x0]; rfl
    have hbrD' : CoreIoExec 3 [(0x5ce#32, .pure)] (fun c im => c = cD2 ∧ im = im0)
        (fun c im => c = { cD2 with pc := 0x5de#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrD
    have hret := coreIoExec_jalr 3 0x5de .x1 cert_c3DivRet2 { cD2 with pc := 0x5de#32 } im0
      rfl hntD2 hnpD2 hld (by rw [getSReg_with_pc, h1Fin]; exact hraEv)
    have hret' : CoreIoExec 3 [(0x5de#32, .pure)] (fun c im => c = { cD2 with pc := 0x5de#32 } ∧
      im = im0)
        (fun c im => c = { cD2 with pc := ra } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [getSReg_with_pc, h1Fin] using hret
    refine ⟨_, { cD2 with pc := ra }, ?_,
      ((((hblkE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hexD1).trans
        hexD2).trans (hbrD'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hret',
      hntD2, hnpD2, by rw [getSReg_with_pc]; exact h1Fin, by rw [getSReg_with_pc]; exact h2Fin,
      by rw [getSReg_with_pc]; exact h7Fin, by rw [getSReg_with_pc]; exact h10Fin,
      by rw [getSReg_with_pc]; exact h8Fin, by rw [getSReg_with_pc]; exact h9Fin,
      by rw [getSReg_with_pc]; exact h5Fin, by rw [getSReg_with_pc]; exact h6Fin,
      by rw [getSReg_with_pc]; exact h11FinM, by rw [getSReg_with_pc]; exact h12FinM, rfl⟩
    simp only [commProj_append,
      show commProj (evalMegaBlock c3DivEvenOps c0 im0 []).2.2.2 = [] from rfl, hcmD1, hcmD2,
      show commProj [(0x5ce#32, .pure)] = [] from rfl,
      show commProj [(0x5de#32, .pure)] = [] from rfl, List.nil_append]
  | succ m' =>
    have hcF : branchCond 0 (getSReg cD2 .x7) (getSReg cD2 .x0) = false := by
      rw [h7Fin, c3ia_getSReg_x0]
      simp only [branchCond, beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      simp [BitVec.toNat_ofNat] at this
      lia
    have hbrD' : CoreIoExec 3 [(0x5ce#32, .pure)] (fun c im => c = cD2 ∧ im = im0)
        (fun c im => c = { cD2 with pc := 0x5d2#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrD
    let rC2 := evalMegaBlock c3DivEvenChkOps { cD2 with pc := 0x5d2#32 } im0 []
    have hblkC2 := coreIoExec_of_megaBlock 3 1 0x5d2 c3DivEvenChkOps cert_c3DivEvenChk
      { cD2 with pc := 0x5d2#32 } im0 [] rfl hntD2 hnpD2 hld
      (by simp [c3DivEvenChkOps, mpC, mp0, mpI])
    dsimp only at hblkC2
    have hpcC2 : rC2.1.pc = 0x5d6#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
    have hntC2 : rC2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntD2
    have hnpC2 : rC2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpD2
    have hgetC2 : ∀ reg, reg ≠ .x13 → getSReg rC2.1 reg = getSReg cD2 reg := fun reg hne => by
      simp only [rC2, c3DivEvenChkOps, evC, ev0, exI, getSReg_with_pc,
          getSReg_setSReg_ne _ hne.symm]
    have h13C2 : getSReg rC2.1 .x13 = getSReg cD2 .x12 &&& 1#32 := by
      simp only [rC2, c3DivEvenChkOps, evC, ev0, exI, eiAn, getSReg_with_pc,
          getSReg_setSReg_same _ hw13, i64w (1 : Int64) 1#32]
    have hfOdd' : (divstepMatOne st).f % 2 = 1 := by rw [hstEq]; exact hfOdd
    have hmodN := bv32_mod_pow_step (getSReg cD2 .x11) (getSReg cD2 .x12)
      (divstepMatOne st).f (divstepMatOne st).g m' (by lia) hfOdd' h11FinM h12FinM
    have hbr2E := coreIoExec_branch_tgt 3 0x5d6 0 .x13 .x0 (-18) 2 0x5c4#32 0x5d8#32
      cert_c3DivBr2Even (by decide) (by decide) (by decide) rC2.1 im0 hpcC2 hntC2 hnpC2 hld
    have hPreC2 : CoreIoExec 3 _ (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = rC2.1 ∧ im = im0) :=
      ((((hblkE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hexD1).trans
        hexD2).trans (hbrD'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkC2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))
    have hFinishC2 : ∀ (pcN : W32) (trTail : IoTr),
        commProj trTail = [] →
        CoreIoExec 3 trTail (fun c im => c = rC2.1 ∧ im = im0)
          (fun c im => c = { rC2.1 with pc := pcN } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) →
        DivLoopEntry { rC2.1 with pc := pcN } (divstepMatOne st) →
        ∃ tr c1,
          commProj tr = [] ∧
          CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
            (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 3 im) ∧
          c1.trapped = false ∧ c1.pendingWb = none ∧
          getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧ getSReg c1 .x7 = w32 (m' + 1) ∧
          (getSReg c1 .x10).toInt = (divstepMatOne st).eta ∧
          (getSReg c1 .x8).toInt = (divstepMatOne st).u ∧
          (getSReg c1 .x9).toInt = (divstepMatOne st).v ∧
          (getSReg c1 .x5).toInt = (divstepMatOne st).q ∧
          (getSReg c1 .x6).toInt = (divstepMatOne st).r ∧
          ((getSReg c1 .x11).toNat : Int) % 2 ^ (m' + 1) = (divstepMatOne st).f % 2 ^ (m' + 1) ∧
          ((getSReg c1 .x12).toNat : Int) % 2 ^ (m' + 1) = (divstepMatOne st).g % 2 ^ (m' + 1) ∧
          (if m' + 1 = 0 then c1.pc = ra else DivLoopEntry c1 (divstepMatOne st)) := by
      intro pcN trTail hcmT hexT hEnt
      refine ⟨_, { rC2.1 with pc := pcN }, ?_, hPreC2.trans hexT, hntC2, hnpC2,
        by rw [getSReg_with_pc, hgetC2 .x1 (by decide)]; exact h1Fin,
        by rw [getSReg_with_pc, hgetC2 .x2 (by decide)]; exact h2Fin,
        by rw [getSReg_with_pc, hgetC2 .x7 (by decide)]; exact h7Fin,
        by rw [getSReg_with_pc, hgetC2 .x10 (by decide)]; exact h10Fin,
        by rw [getSReg_with_pc, hgetC2 .x8 (by decide)]; exact h8Fin,
        by rw [getSReg_with_pc, hgetC2 .x9 (by decide)]; exact h9Fin,
        by rw [getSReg_with_pc, hgetC2 .x5 (by decide)]; exact h5Fin,
        by rw [getSReg_with_pc, hgetC2 .x6 (by decide)]; exact h6Fin,
        by rw [getSReg_with_pc, hgetC2 .x11 (by decide)]; exact h11FinM,
        by rw [getSReg_with_pc, hgetC2 .x12 (by decide)]; exact h12FinM,
        by rw [ite_eq_right (by lia)]; exact hEnt⟩
      simp only [commProj_append,
        show commProj (evalMegaBlock c3DivEvenOps c0 im0 []).2.2.2 = [] from rfl, hcmD1, hcmD2,
        show commProj [(0x5ce#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock c3DivEvenChkOps { cD2 with pc := 0x5d2#32 } im0 []).2.2.2 =
          [] from rfl, hcmT, List.nil_append]
    by_cases hgN0 : (divstepMatOne st).g % 2 = 0
    · have hcT : branchCond 0 (getSReg rC2.1 .x13) (getSReg rC2.1 .x0) = true := by
        rw [h13C2, hmodN.1.mpr hgN0, c3ia_getSReg_x0]; rfl
      have hbr2E' : CoreIoExec 3 [(0x5d6#32, .pure)] (fun c im => c = rC2.1 ∧ im = im0)
          (fun c im => c = { rC2.1 with pc := 0x5c4#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr2E
      exact hFinishC2 0x5c4#32 _ rfl hbr2E' (Or.inr (Or.inl ⟨rfl, hgN0⟩))
    · have hgN1 : (divstepMatOne st).g % 2 = 1 := by lia
      have hcF : branchCond 0 (getSReg rC2.1 .x13) (getSReg rC2.1 .x0) = false := by
        rw [h13C2, c3ia_getSReg_x0]
        simp only [branchCond, beq_eq_false_iff_ne]
        intro h0
        exact hgN0 (hmodN.1.mp h0)
      have hbr2E' : CoreIoExec 3 [(0x5d6#32, .pure)] (fun c im => c = rC2.1 ∧ im = im0)
          (fun c im => c = { rC2.1 with pc := 0x5d8#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr2E
      have hbr2N := coreIoExec_branch_tgt 3 0x5d8 2 .x10 .x0 8 4 0x5e0#32 0x5dc#32
        cert_c3DivBr2Neg (by decide) (by decide) (by decide) { rC2.1 with pc := 0x5d8#32 } im0
        rfl hntC2 hnpC2 hld
      by_cases heN : (divstepMatOne st).eta < 0
      · have hcNT : branchCond 2 (getSReg { rC2.1 with pc := 0x5d8#32 } .x10)
            (getSReg { rC2.1 with pc := 0x5d8#32 } .x0) = true := by
          rw [getSReg_with_pc, hgetC2 .x10 (by decide), c3ia_getSReg_x0]
          simp only [branchCond, BitVec.slt, BitVec.toInt_zero, h10Fin, decide_eq_true_eq]
          exact heN
        have hbr2N' : CoreIoExec 3 [(0x5d8#32, .pure)]
            (fun c im => c = { rC2.1 with pc := 0x5d8#32 } ∧ im = im0)
            (fun c im => c = { rC2.1 with pc := 0x5e0#32 } ∧ im = im0 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcNT] using hbr2N
        exact hFinishC2 0x5e0#32 _ (by simp only [commProj_append,
          show commProj [(0x5d6#32, .pure)] = [] from rfl,
          show commProj [(0x5d8#32, .pure)] = [] from rfl, List.nil_append])
          ((hbr2E'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbr2N')
          (Or.inr (Or.inr (Or.inr ⟨rfl, hgN1, heN⟩)))
      · have hcNF : branchCond 2 (getSReg { rC2.1 with pc := 0x5d8#32 } .x10)
            (getSReg { rC2.1 with pc := 0x5d8#32 } .x0) = false := by
          rw [getSReg_with_pc, hgetC2 .x10 (by decide), c3ia_getSReg_x0]
          simp only [branchCond, BitVec.slt, BitVec.toInt_zero, h10Fin, decide_eq_false_iff_not]
          exact heN
        have hbr2N' : CoreIoExec 3 [(0x5d8#32, .pure)]
            (fun c im => c = { rC2.1 with pc := 0x5d8#32 } ∧ im = im0)
            (fun c im => c = { rC2.1 with pc := 0x5dc#32 } ∧ im = im0 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcNF] using hbr2N
        have hjP := coreIoExec_jal_tgt 3 0x5dc .x0 (-46) 2 0x5ae#32 0x5de#32 cert_c3DivJ2Pos
          (by decide) (by decide) (by decide) { rC2.1 with pc := 0x5dc#32 } im0 rfl hntC2 hnpC2 hld
        exact hFinishC2 0x5ae#32 _ (by simp only [commProj_append,
          show commProj [(0x5d6#32, .pure)] = [] from rfl,
          show commProj [(0x5d8#32, .pure)] = [] from rfl,
          show commProj [(0x5dc#32, .pure)] = [] from rfl, List.nil_append])
          (((hbr2E'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
            (hbr2N'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hjP)
          (Or.inr (Or.inr (Or.inl ⟨rfl, hgN1, heN⟩)))

private theorem c3_div_step_one (m : Nat) (hm : m ≤ 29)
    (c0 : CSt) (im0 : Imem) (ra : W32) (st : DivstepMatState)
    (hraEv : ra &&& ~~~1#32 = ra) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (h1 : getSReg c0 .x1 = ra) (h7 : getSReg c0 .x7 = w32 (m + 1))
    (h10 : (getSReg c0 .x10).toInt = st.eta) (hetaB : st.eta.natAbs ≤ 2 ^ 20)
    (hfOdd : st.f % 2 = 1)
    (h11M : ((getSReg c0 .x11).toNat : Int) % 2 ^ (m + 1) = st.f % 2 ^ (m + 1))
    (h12M : ((getSReg c0 .x12).toNat : Int) % 2 ^ (m + 1) = st.g % 2 ^ (m + 1))
    (h8 : (getSReg c0 .x8).toInt = st.u) (h9 : (getSReg c0 .x9).toInt = st.v)
    (h5 : (getSReg c0 .x5).toInt = st.q) (h6 : (getSReg c0 .x6).toInt = st.r)
    (huv : st.u.natAbs + st.v.natAbs ≤ 2 ^ 29) (hqr : st.q.natAbs + st.r.natAbs ≤ 2 ^ 29)
    (hpc : DivLoopEntry c0 st) :
    let st' := divstepMatOne st
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = getSReg c0 .x2 ∧ getSReg c1 .x7 = w32 m ∧
      (getSReg c1 .x10).toInt = st'.eta ∧
      (getSReg c1 .x8).toInt = st'.u ∧ (getSReg c1 .x9).toInt = st'.v ∧
      (getSReg c1 .x5).toInt = st'.q ∧ (getSReg c1 .x6).toInt = st'.r ∧
      ((getSReg c1 .x11).toNat : Int) % 2 ^ m = st'.f % 2 ^ m ∧
      ((getSReg c1 .x12).toNat : Int) % 2 ^ m = st'.g % 2 ^ m ∧
      (if m = 0 then c1.pc = ra else DivLoopEntry c1 st') := by
  have hw13 : isWritableSReg .x13 = true := by decide
  rcases hpc with hpcA4 | ⟨hpcC4, hg0⟩ | ⟨hpcAE, hg1, hne⟩ | ⟨hpcE0, hg1, hlt⟩
  · have hmod := bv32_mod_pow_step (getSReg c0 .x11) (getSReg c0 .x12) st.f st.g m (by lia)
      hfOdd h11M h12M
    let rChk := evalMegaBlock c3DivChkOps c0 im0 []
    have hblkChk := coreIoExec_of_megaBlock 3 1 0x5a4 c3DivChkOps cert_c3DivChk c0 im0 []
      hpcA4 hnt hnp hld (by simp [c3DivChkOps, mpC, mp0, mpI])
    dsimp only at hblkChk
    have hpcChk : rChk.1.pc = 0x5a8#32 := by rw [evalMegaBlock_pc, hpcA4]; decide
    have hntChk : rChk.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpChk : rChk.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have hgetChk : ∀ reg, reg ≠ .x13 → getSReg rChk.1 reg = getSReg c0 reg := fun reg hne => by
      simp only [rChk, c3DivChkOps, evC, ev0, exI, getSReg_with_pc,
          getSReg_setSReg_ne _ hne.symm]
    have h13Chk : getSReg rChk.1 .x13 = getSReg c0 .x12 &&& 1#32 := by
      simp only [rChk, c3DivChkOps, evC, ev0, exI, eiAn, getSReg_with_pc,
          getSReg_setSReg_same _ hw13, i64w (1 : Int64) 1#32]
    have hbrE := coreIoExec_branch_tgt 3 0x5a8 0 .x13 .x0 28 2 0x5c4#32 0x5aa#32
      cert_c3DivBrEven (by decide) (by decide) (by decide) rChk.1 im0 hpcChk hntChk hnpChk hld
    by_cases hg0 : st.g % 2 = 0
    · have hcT : branchCond 0 (getSReg rChk.1 .x13) (getSReg rChk.1 .x0) = true := by
        rw [h13Chk, hmod.1.mpr hg0, c3ia_getSReg_x0]; rfl
      have hbrE' : CoreIoExec 3 [(0x5a8#32, .pure)] (fun c im => c = rChk.1 ∧ im = im0)
          (fun c im => c = { rChk.1 with pc := 0x5c4#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbrE
      obtain ⟨trE, c1, hcmE, hexE, hnt1, hnp1, h1_1, h2_1, hrest⟩ :=
        c3_div_step_even m hm { rChk.1 with pc := 0x5c4#32 } im0 ra st hraEv rfl hntChk hnpChk hld
          (by rw [getSReg_with_pc, hgetChk .x1 (by decide)]; exact h1)
          (by rw [getSReg_with_pc, hgetChk .x7 (by decide)]; exact h7)
          (by rw [getSReg_with_pc, hgetChk .x10 (by decide)]; exact h10) hetaB hfOdd hg0
          (by rw [getSReg_with_pc, hgetChk .x11 (by decide)]; exact h11M)
          (by rw [getSReg_with_pc, hgetChk .x12 (by decide)]; exact h12M)
          (by rw [getSReg_with_pc, hgetChk .x8 (by decide)]; exact h8)
          (by rw [getSReg_with_pc, hgetChk .x9 (by decide)]; exact h9)
          (by rw [getSReg_with_pc, hgetChk .x5 (by decide)]; exact h5)
          (by rw [getSReg_with_pc, hgetChk .x6 (by decide)]; exact h6) huv
      exact ⟨_, c1,
        by simp only [commProj_append,
          show commProj (evalMegaBlock c3DivChkOps c0 im0 []).2.2.2 = [] from rfl,
          show commProj [(0x5a8#32, .pure)] = [] from rfl, hcmE, List.nil_append],
        ((hblkChk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hbrE'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexE,
        hnt1, hnp1, h1_1, h2_1.trans (by rw [getSReg_with_pc, hgetChk .x2 (by decide)]), hrest⟩
    · have hg1 : st.g % 2 = 1 := by lia
      have hcF : branchCond 0 (getSReg rChk.1 .x13) (getSReg rChk.1 .x0) = false := by
        rw [h13Chk, c3ia_getSReg_x0]
        simp only [branchCond, beq_eq_false_iff_ne]
        intro h0
        exact hg0 (hmod.1.mp h0)
      have hbrE' : CoreIoExec 3 [(0x5a8#32, .pure)] (fun c im => c = rChk.1 ∧ im = im0)
          (fun c im => c = { rChk.1 with pc := 0x5aa#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbrE
      have hbrN := coreIoExec_branch_tgt 3 0x5aa 2 .x10 .x0 54 4 0x5e0#32 0x5ae#32
        cert_c3DivBrNeg (by decide) (by decide) (by decide) { rChk.1 with pc := 0x5aa#32 } im0
        rfl hntChk hnpChk hld
      by_cases he : st.eta < 0
      · have hcNT : branchCond 2 (getSReg { rChk.1 with pc := 0x5aa#32 } .x10)
            (getSReg { rChk.1 with pc := 0x5aa#32 } .x0) = true := by
          rw [getSReg_with_pc, hgetChk .x10 (by decide), c3ia_getSReg_x0]
          simp only [branchCond, BitVec.slt, BitVec.toInt_zero, h10, decide_eq_true_eq]
          exact he
        have hbrN' : CoreIoExec 3 [(0x5aa#32, .pure)]
            (fun c im => c = { rChk.1 with pc := 0x5aa#32 } ∧ im = im0)
            (fun c im => c = { rChk.1 with pc := 0x5e0#32 } ∧ im = im0 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcNT] using hbrN
        obtain ⟨trO, c1, hcmO, hexO, hnt1, hnp1, h1_1, h2_1, hrest⟩ :=
          c3_div_step_odd_neg m hm { rChk.1 with pc :=
            0x5e0#32 } im0 ra st hraEv rfl hntChk hnpChk hld
            (by rw [getSReg_with_pc, hgetChk .x1 (by decide)]; exact h1)
            (by rw [getSReg_with_pc, hgetChk .x7 (by decide)]; exact h7)
            (by rw [getSReg_with_pc, hgetChk .x10 (by decide)]; exact h10) hetaB hfOdd hg1 he
            (by rw [getSReg_with_pc, hgetChk .x11 (by decide)]; exact h11M)
            (by rw [getSReg_with_pc, hgetChk .x12 (by decide)]; exact h12M)
            (by rw [getSReg_with_pc, hgetChk .x8 (by decide)]; exact h8)
            (by rw [getSReg_with_pc, hgetChk .x9 (by decide)]; exact h9)
            (by rw [getSReg_with_pc, hgetChk .x5 (by decide)]; exact h5)
            (by rw [getSReg_with_pc, hgetChk .x6 (by decide)]; exact h6) huv hqr
        exact ⟨_, c1,
          by simp only [commProj_append,
            show commProj (evalMegaBlock c3DivChkOps c0 im0 []).2.2.2 = [] from rfl,
            show commProj [(0x5a8#32, .pure)] = [] from rfl,
            show commProj [(0x5aa#32, .pure)] = [] from rfl, hcmO, List.nil_append],
          (((hblkChk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
            (hbrE'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
            (hbrN'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexO,
          hnt1, hnp1, h1_1, h2_1.trans (by rw [getSReg_with_pc, hgetChk .x2 (by decide)]), hrest⟩
      · have hcNF : branchCond 2 (getSReg { rChk.1 with pc := 0x5aa#32 } .x10)
            (getSReg { rChk.1 with pc := 0x5aa#32 } .x0) = false := by
          rw [getSReg_with_pc, hgetChk .x10 (by decide), c3ia_getSReg_x0]
          simp only [branchCond, BitVec.slt, BitVec.toInt_zero, h10, decide_eq_false_iff_not]
          exact he
        have hbrN' : CoreIoExec 3 [(0x5aa#32, .pure)]
            (fun c im => c = { rChk.1 with pc := 0x5aa#32 } ∧ im = im0)
            (fun c im => c = { rChk.1 with pc := 0x5ae#32 } ∧ im = im0 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcNF] using hbrN
        obtain ⟨trO, c1, hcmO, hexO, hnt1, hnp1, h1_1, h2_1, hrest⟩ :=
          c3_div_step_odd_pos m hm { rChk.1 with pc :=
            0x5ae#32 } im0 ra st hraEv rfl hntChk hnpChk hld
            (by rw [getSReg_with_pc, hgetChk .x1 (by decide)]; exact h1)
            (by rw [getSReg_with_pc, hgetChk .x7 (by decide)]; exact h7)
            (by rw [getSReg_with_pc, hgetChk .x10 (by decide)]; exact h10) hetaB hfOdd hg1 he
            (by rw [getSReg_with_pc, hgetChk .x11 (by decide)]; exact h11M)
            (by rw [getSReg_with_pc, hgetChk .x12 (by decide)]; exact h12M)
            (by rw [getSReg_with_pc, hgetChk .x8 (by decide)]; exact h8)
            (by rw [getSReg_with_pc, hgetChk .x9 (by decide)]; exact h9)
            (by rw [getSReg_with_pc, hgetChk .x5 (by decide)]; exact h5)
            (by rw [getSReg_with_pc, hgetChk .x6 (by decide)]; exact h6) huv hqr
        exact ⟨_, c1,
          by simp only [commProj_append,
            show commProj (evalMegaBlock c3DivChkOps c0 im0 []).2.2.2 = [] from rfl,
            show commProj [(0x5a8#32, .pure)] = [] from rfl,
            show commProj [(0x5aa#32, .pure)] = [] from rfl, hcmO, List.nil_append],
          (((hblkChk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
            (hbrE'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
            (hbrN'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexO,
          hnt1, hnp1, h1_1, h2_1.trans (by rw [getSReg_with_pc, hgetChk .x2 (by decide)]), hrest⟩
  · exact c3_div_step_even m hm c0 im0 ra st hraEv hpcC4 hnt hnp hld h1 h7 h10 hetaB hfOdd hg0
      h11M h12M h8 h9 h5 h6 huv
  · exact c3_div_step_odd_pos m hm c0 im0 ra st hraEv hpcAE hnt hnp hld h1 h7 h10 hetaB hfOdd hg1
      hne h11M h12M h8 h9 h5 h6 huv hqr
  · exact c3_div_step_odd_neg m hm c0 im0 ra st hraEv hpcE0 hnt hnp hld h1 h7 h10 hetaB hfOdd hg1
      hlt h11M h12M h8 h9 h5 h6 huv hqr

private theorem c3_divsteps_loop_exec (rem : Nat) (hrem1 : 1 ≤ rem) (hrem30 : rem ≤ 30) :
    ∀ (c0 : CSt) (im0 : Imem) (ra : W32) (st : DivstepMatState) (f0 g0 : Int),
      ra &&& ~~~1#32 = ra → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 3 im0 →
      getSReg c0 .x1 = ra → getSReg c0 .x7 = w32 rem →
      (getSReg c0 .x10).toInt = st.eta → st.eta.natAbs + 2 * rem ≤ 2 ^ 20 →
      st.f % 2 = 1 →
      ((getSReg c0 .x11).toNat : Int) % 2 ^ rem = st.f % 2 ^ rem →
      ((getSReg c0 .x12).toNat : Int) % 2 ^ rem = st.g % 2 ^ rem →
      (getSReg c0 .x8).toInt = st.u → (getSReg c0 .x9).toInt = st.v →
      (getSReg c0 .x5).toInt = st.q → (getSReg c0 .x6).toInt = st.r →
      st.u * f0 + st.v * g0 = 2 ^ (30 - rem) * st.f →
      st.q * f0 + st.r * g0 = 2 ^ (30 - rem) * st.g →
      st.u.natAbs + st.v.natAbs ≤ 2 ^ (30 - rem) →
      st.q.natAbs + st.r.natAbs ≤ 2 ^ (30 - rem) →
      DivLoopEntry c0 st →
      let stEnd := divstepMatRun rem st
      ∃ tr c1,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
        (getSReg c1 .x10).toInt = stEnd.eta ∧
        (getSReg c1 .x8).toInt = stEnd.u ∧ (getSReg c1 .x9).toInt = stEnd.v ∧
        (getSReg c1 .x5).toInt = stEnd.q ∧ (getSReg c1 .x6).toInt = stEnd.r ∧
        getSReg c1 .x2 = getSReg c0 .x2 := by
  induction rem with
  | zero => lia
  | succ m ih =>
    intro c0 im0 ra st f0 g0 hraEv hnt hnp hld h1 h7 h10 hetaB hfOdd h11M h12M h8 h9 h5 h6
      hlinF hlinG huv hqr hpc
    have hpowLe : (2 : Nat) ^ (30 - (m + 1)) ≤ 2 ^ 29 :=
      Nat.pow_le_pow_right (by decide) (by lia)
    have hst1 := divstepMatOne_inv st f0 g0 (30 - (m + 1)) hfOdd hlinF hlinG huv hqr
    have h30eq : 30 - (m + 1) + 1 = 30 - m := by lia
    obtain ⟨tr1, c1, hcm1, hex1, hnt1, hnp1, h1_1, h2_1, h7_1, h10_1, h8_1, h9_1, h5_1, h6_1,
      h11M1, h12M1, hpc1⟩ :=
      c3_div_step_one m (by lia) c0 im0 ra st hraEv hnt hnp hld h1 h7 h10 (by lia)
        hfOdd h11M h12M h8 h9 h5 h6 (Nat.le_trans huv hpowLe) (Nat.le_trans hqr hpowLe) hpc
    cases m with
    | zero =>
      exact ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, h10_1, h8_1, h9_1, h5_1, h6_1, h2_1⟩
    | succ m' =>
      rw [ite_eq_right (by lia)] at hpc1
      obtain ⟨trR, cEnd, hcmR, hexR, hpcE, hntE, hnpE, h10E, h8E, h9E, h5E, h6E, h2E⟩ :=
        ih (by lia) (by lia) c1 im0 ra (divstepMatOne st) f0 g0 hraEv hnt1 hnp1 hld
          h1_1 h7_1 h10_1 (by lia) hst1.2.1 h11M1 h12M1 h8_1 h9_1 h5_1 h6_1
          (h30eq ▸ hst1.2.2.1) (h30eq ▸ hst1.2.2.2.1) (h30eq ▸ hst1.2.2.2.2.1)
          (h30eq ▸ hst1.2.2.2.2.2.1) hpc1
      exact ⟨_, cEnd, by rw [commProj_append, hcm1, hcmR]; rfl,
        (hex1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hexR,
        hpcE, hntE, hnpE, h10E, h8E, h9E, h5E, h6E, h2E.trans h2_1⟩

theorem c3_divsteps_30_vt_exec (c0 : CSt) (im0 : Imem) (ra : W32) (eta f g : Int)
    (hraEv : ra &&& ~~~1#32 = ra) (hpc : c0.pc = 0x598#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 3 im0)
    (h1 : getSReg c0 .x1 = ra) (h10 : (getSReg c0 .x10).toInt = eta)
    (hetaB : eta.natAbs ≤ 2 ^ 19) (hfOdd : f % 2 = 1)
    (h11M : ((getSReg c0 .x11).toNat : Int) % 2 ^ 30 = f % 2 ^ 30)
    (h12M : ((getSReg c0 .x12).toNat : Int) % 2 ^ 30 = g % 2 ^ 30) :
    let stEnd := divstepMatRun 30 { eta := eta, f := f, g := g, u := 1, v := 0, q := 0, r := 1 }
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      (getSReg c1 .x10).toInt = stEnd.eta ∧
      (getSReg c1 .x8).toInt = stEnd.u ∧ (getSReg c1 .x9).toInt = stEnd.v ∧
      (getSReg c1 .x5).toInt = stEnd.q ∧ (getSReg c1 .x6).toInt = stEnd.r ∧
      getSReg c1 .x2 = getSReg c0 .x2 := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  let rI := evalMegaBlock c3DivInitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 3 6 0x598 c3DivInitOps cert_c3DivInit c0 im0 []
    hpc hnt hnp hld (by simp [c3DivInitOps, mpC, mp0, mpI, mpN])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x5a4#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregI : getSReg rI.1 .x1 = ra ∧ getSReg rI.1 .x2 = getSReg c0 .x2 ∧
      getSReg rI.1 .x7 = w32 30 ∧ getSReg rI.1 .x10 = getSReg c0 .x10 ∧
      getSReg rI.1 .x11 = getSReg c0 .x11 ∧ getSReg rI.1 .x12 = getSReg c0 .x12 ∧
      getSReg rI.1 .x8 = 1#32 ∧ getSReg rI.1 .x9 = 0#32 ∧
      getSReg rI.1 .x5 = 0#32 ∧ getSReg rI.1 .x6 = 1#32 := by
    simp only [rI, c3DivInitOps, evC, ev0, exI, exN, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw7,
        getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte,
        c3ia_getSReg_x0, BitVec.zero_add, h1, i64w (1 : Int64) 1#32, i64w (0 : Int64) 0#32,
        i64w (30 : Int64) 30#32, and_self]
  obtain ⟨trL, c1, hcmL, hexL, hpc1, hnt1, hnp1, h10_1, h8_1, h9_1, h5_1, h6_1, h2_1⟩ :=
    c3_divsteps_loop_exec 30 (by decide) (by decide) rI.1 im0 ra
      { eta := eta, f := f, g := g, u := 1, v := 0, q := 0, r := 1 } f g hraEv hntI hnpI hld
      hregI.1 hregI.2.2.1 (by rw [hregI.2.2.2.1]; exact h10) (by dsimp only; lia) hfOdd
      (by rw [hregI.2.2.2.2.1]; exact h11M) (by rw [hregI.2.2.2.2.2.1]; exact h12M)
      (by rw [hregI.2.2.2.2.2.2.1]; rfl) (by rw [hregI.2.2.2.2.2.2.2.1]; rfl)
      (by rw [hregI.2.2.2.2.2.2.2.2.1]; rfl) (by rw [hregI.2.2.2.2.2.2.2.2.2]; rfl)
      (by dsimp only; lia) (by dsimp only; lia) (by dsimp only; decide) (by dsimp only; decide)
      (Or.inl hpcI)
  refine ⟨_, c1,
    by rw [commProj_append, show commProj (evalMegaBlock c3DivInitOps c0 im0 []).2.2.2 =
      [] from rfl,
      hcmL]; rfl,
    (hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hexL,
    hpc1, hnt1, hnp1, h10_1, h8_1, h9_1, h5_1, h6_1, h2_1.trans hregI.2.1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
