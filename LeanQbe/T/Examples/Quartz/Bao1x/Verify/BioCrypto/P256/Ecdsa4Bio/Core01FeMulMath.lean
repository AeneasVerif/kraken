/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.SharedField
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256FieldMath

/-!
# Core 0 & Core 1 `fe_mul` (`FE_MUL_E10_COMPACT`) Word-Level Algebra (`Ecdsa4Bio.Core01FeMulMath`)

Pure BitVec-32 word-level specification and algebraic soundness proof for the 2-pass 4×8 Comba +
4-limb Montgomery reduction (`FE_MUL_E10_COMPACT`, `FE_MUL_C1C_4X_CR`) shared byte-for-byte
(up to private FIFO register `x16` vs `x17`) by `p256_4core_c0` and `p256_4core_c1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. BitVec-32 Arithmetic Helpers -/

/-- Exact RV32M `MULHU` semantics on 32-bit operands: `(a * b) >>> 32`. -/
def rvMulhu32 (a b : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 ((a.toNat * b.toNat) / 2 ^ 32)

theorem rvMulhu32_eq_mulhu (a b : BitVec 32) :
    ((a.zeroExtend 64 * b.zeroExtend 64) >>> 32).setWidth 32 = rvMulhu32 a b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  have hp : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  simp only [rvMulhu32, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt
      (by omega : a.toNat * b.toNat < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]

theorem bv32_mul_mulhu (a b : BitVec 32) :
    (a * b).toNat + 2 ^ 32 * (rvMulhu32 a b).toNat = a.toNat * b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hp : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  simp only [rvMulhu32, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat / 2 ^ 32 < 2 ^ 32)]
  omega

theorem bv32_add_carry (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult b then 1#32 else 0#32).toNat =
      a.toNat + b.toNat := by
  have h := (u32_add_carry_spec b a).1
  rw [BitVec.add_comm] at h
  omega

theorem bv32_add_carry_left (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult a then 1#32 else 0#32).toNat =
      a.toNat + b.toNat := by
  rw [BitVec.add_comm a b, Nat.add_comm a.toNat b.toNat]
  exact bv32_add_carry b a

theorem bv32_sub_borrow (a b : BitVec 32) :
    ((a - b).toNat : Int) - 2 ^ 32 * (if a.ult b then 1#32 else 0#32).toNat =
      (a.toNat : Int) - b.toNat := by
  have h := (u32_sub_borrow_spec a b).1
  omega

theorem bv32_not_toNat (a : BitVec 32) : (~~~a).toNat = 2 ^ 32 - 1 - a.toNat :=
  BitVec.toNat_not

private theorem bv32_ite01_le (b : Bool) : (if b then 1#32 else 0#32).toNat ≤ 1 := by
  cases b <;> decide

private theorem bv32_small_add {x y : BitVec 32} (hx : x.toNat ≤ 16) (hy : y.toNat ≤ 16) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

private theorem rvMulhu_lt (a b : BitVec 32) : (rvMulhu32 a b).toNat ≤ 2 ^ 32 - 2 := by
  have ha := a.isLt
  have hb := b.isLt
  have hp : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hm := bv32_mul_mulhu a b
  omega

private theorem bv32_mul_add_carry (a b c : BitVec 32) :
    (a * b + c).toNat +
      2 ^ 32 * (rvMulhu32 a b + if (a * b + c).ult c then 1#32 else 0#32).toNat =
      a.toNat * b.toNat + c.toNat := by
  have := bv32_mul_mulhu a b
  have := bv32_add_carry (a * b) c
  have := rvMulhu_lt a b
  have := bv32_ite01_le ((a * b + c).ult c)
  have h1 : (rvMulhu32 a b + if (a * b + c).ult c then 1#32 else 0#32).toNat =
      (rvMulhu32 a b).toNat + (if (a * b + c).ult c then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [h1]
  omega

private theorem bv32_mul_add2_carry (a b x y : BitVec 32) :
    (a * b + x + y).toNat +
      2 ^ 32 * ((rvMulhu32 a b + if (a * b + x).ult (a * b) then 1#32 else 0#32) +
        if (a * b + x + y).ult y then 1#32 else 0#32).toNat =
      (x.toNat + y.toNat) + a.toNat * b.toNat := by
  have hm := bv32_mul_mulhu a b
  have ha := bv32_add_carry_left (a * b) x
  have hb := bv32_add_carry (a * b + x) y
  have haL := a.isLt
  have hbL := b.isLt
  have hxL := x.isLt
  have hyL := y.isLt
  have hp : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h1 : (rvMulhu32 a b + if (a * b + x).ult (a * b) then 1#32 else 0#32).toNat =
      (rvMulhu32 a b).toNat + (if (a * b + x).ult (a * b) then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((rvMulhu32 a b + if (a * b + x).ult (a * b) then 1#32 else 0#32) +
      if (a * b + x + y).ult y then 1#32 else 0#32).toNat =
      (rvMulhu32 a b).toNat + (if (a * b + x).ult (a * b) then 1#32 else 0#32).toNat +
        (if (a * b + x + y).ult y then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h2]
  omega

/-! ## 2. `C1M2_WMAC`, `C1M2_STEP`, and 4×8 Pass Multiply -/

/-- Exact 1-limb window MAC (`C1M2_WMAC`): `(w_dst', c_out)` for `ai * bj + w_dst + c_in`. -/
def c1m2Wmac (ai bj wDst cIn : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo := ai * bj
  let hi := rvMulhu32 ai bj
  let a3 := lo + cIn
  let w' := wDst + a3
  let a5 : BitVec 32 := if a3.ult cIn then 1#32 else 0#32
  let c2 : BitVec 32 := if w'.ult a3 then 1#32 else 0#32
  (w', (hi + a5) + c2)

theorem c1m2Wmac_spec (ai bj wDst cIn : BitVec 32) :
    (c1m2Wmac ai bj wDst cIn).1.toNat + 2 ^ 32 * (c1m2Wmac ai bj wDst cIn).2.toNat =
      ai.toNat * bj.toNat + wDst.toNat + cIn.toNat := by
  dsimp only [c1m2Wmac]
  have hm := bv32_mul_mulhu ai bj
  have ha := bv32_add_carry (ai * bj) cIn
  have hb := bv32_add_carry wDst (ai * bj + cIn)
  have hai := ai.isLt
  have hbj := bj.isLt
  have hw := wDst.isLt
  have hc := cIn.isLt
  have hp : ai.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h1 : (rvMulhu32 ai bj + if (ai * bj + cIn).ult cIn then 1#32 else 0#32).toNat =
      (rvMulhu32 ai bj).toNat + (if (ai * bj + cIn).ult cIn then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((rvMulhu32 ai bj + if (ai * bj + cIn).ult cIn then 1#32 else 0#32) +
      if (wDst + (ai * bj + cIn)).ult (ai * bj + cIn) then 1#32 else 0#32).toNat =
      (rvMulhu32 ai bj).toNat + (if (ai * bj + cIn).ult cIn then 1#32 else 0#32).toNat +
        (if (wDst + (ai * bj + cIn)).ult (ai * bj + cIn) then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h2]
  omega

/-- Exact `j = 0` step of `.Lc1m2_pass` (`0x01e8..0x0232`). -/
def c1m2Step0 (a0 a1 a2 a3 b0 w0 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let lo0 := a0 * b0
  let hi0 := rvMulhu32 a0 b0
  let s0 := lo0 + w0
  let c0a : BitVec 32 := if s0.ult lo0 then 1#32 else 0#32
  let c0 := hi0 + c0a
  let t1a := a1 * b0
  let h1 := rvMulhu32 a1 b0
  let t1 := t1a + c0
  let c1a : BitVec 32 := if t1.ult c0 then 1#32 else 0#32
  let t2a := a2 * b0
  let h2 := rvMulhu32 a2 b0
  let c1 := h1 + c1a
  let t2 := t2a + c1
  let c2a : BitVec 32 := if t2.ult c1 then 1#32 else 0#32
  let x26a := a3 * b0
  let h3 := rvMulhu32 a3 b0
  let c2 := h2 + c2a
  let x26 := x26a + c2
  let c3a : BitVec 32 := if x26.ult c2 then 1#32 else 0#32
  let t0 := h3 + c3a
  (s0, t1, t2, x26, t0)

private theorem eval4_carry_chain {B s0 c0 w0 m0 t1 c1 m1 t2 c2 m2 t3 t0 m3 : Nat}
    (e0 : s0 + B * c0 = w0 + m0)
    (e1 : t1 + B * c1 = m1 + c0)
    (e2 : t2 + B * c2 = m2 + c1)
    (e3 : t3 + B * t0 = m3 + c2) :
    s0 + B * (t1 + B * (t2 + B * (t3 + B * t0))) =
      w0 + (m0 + B * (m1 + B * (m2 + B * m3))) := by
  grind

theorem c1m2Step0_spec (a0 a1 a2 a3 b0 w0 : BitVec 32) :
    let (s0, t1, t2, x26, t0) := c1m2Step0 a0 a1 a2 a3 b0 w0
    evalWords32 [s0, t1, t2, x26, t0] =
      w0.toNat + evalWords32 [a0, a1, a2, a3] * b0.toNat := by
  dsimp only [c1m2Step0, evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
  have e0 : (a0 * b0 + w0).toNat +
      2 ^ 32 * (rvMulhu32 a0 b0 + if (a0 * b0 + w0).ult (a0 * b0) then 1#32 else 0#32).toNat =
      w0.toNat + a0.toNat * b0.toNat := by
    have := bv32_mul_mulhu a0 b0
    have := bv32_add_carry_left (a0 * b0) w0
    have := rvMulhu_lt a0 b0
    have := bv32_ite01_le ((a0 * b0 + w0).ult (a0 * b0))
    have h1 : (rvMulhu32 a0 b0 + if (a0 * b0 + w0).ult (a0 * b0) then 1#32 else 0#32).toNat =
        (rvMulhu32 a0 b0).toNat + (if (a0 * b0 + w0).ult (a0 * b0) then 1#32 else 0#32).toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    omega
  generalize rvMulhu32 a0 b0 + (if (a0 * b0 + w0).ult (a0 * b0) then 1#32 else 0#32) = c0 at e0 ⊢
  have e1 := bv32_mul_add_carry a1 b0 c0
  generalize rvMulhu32 a1 b0 + (if (a1 * b0 + c0).ult c0 then 1#32 else 0#32) = c1 at e1 ⊢
  have e2 := bv32_mul_add_carry a2 b0 c1
  generalize rvMulhu32 a2 b0 + (if (a2 * b0 + c1).ult c1 then 1#32 else 0#32) = c2 at e2 ⊢
  have e3 := bv32_mul_add_carry a3 b0 c2
  rw [eval4_carry_chain e0 e1 e2 e3]
  simp only [Nat.add_mul, Nat.mul_assoc]

/-- Exact `C1M2_STEP` (`j = 1..7`): consumes `fifoIn` and `(w0, w1, w2, w3)`, emits `fifoOut`
and rotated `(w1', w2', w3', w0')`. -/
def c1m2Step (a0 a1 a2 a3 bj fifoIn w0 w1 w2 w3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let lo0 := a0 * bj
  let hi0 := rvMulhu32 a0 bj
  let a4a := lo0 + fifoIn
  let a5 : BitVec 32 := if a4a.ult lo0 then 1#32 else 0#32
  let out := a4a + w0
  let a3c : BitVec 32 := if out.ult w0 then 1#32 else 0#32
  let c0 := (hi0 + a5) + a3c
  let (w1', c1) := c1m2Wmac a1 bj w1 c0
  let (w2', c2) := c1m2Wmac a2 bj w2 c1
  let (w3', w0') := c1m2Wmac a3 bj w3 c2
  (out, w1', w2', w3', w0')

theorem c1m2Step_spec (a0 a1 a2 a3 bj fifoIn w0 w1 w2 w3 : BitVec 32) :
    let (out, w1', w2', w3', w0') := c1m2Step a0 a1 a2 a3 bj fifoIn w0 w1 w2 w3
    evalWords32 [out, w1', w2', w3', w0'] =
      fifoIn.toNat + evalWords32 [w0, w1, w2, w3] +
        evalWords32 [a0, a1, a2, a3] * bj.toNat := by
  dsimp only [c1m2Step, evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
  have e0 := bv32_mul_add2_carry a0 bj fifoIn w0
  generalize ((rvMulhu32 a0 bj + if (a0 * bj + fifoIn).ult (a0 * bj) then 1#32 else 0#32) +
      if (a0 * bj + fifoIn + w0).ult w0 then 1#32 else 0#32) = c0 at e0 ⊢
  have e1 := c1m2Wmac_spec a1 bj w1 c0
  rcases h1 : c1m2Wmac a1 bj w1 c0 with ⟨w1', c1⟩
  rw [h1] at e1
  have e2 := c1m2Wmac_spec a2 bj w2 c1
  rcases h2 : c1m2Wmac a2 bj w2 c1 with ⟨w2', c2⟩
  rw [h2] at e2
  have e3 := c1m2Wmac_spec a3 bj w3 c2
  rcases h3 : c1m2Wmac a3 bj w3 c2 with ⟨w3', w0'⟩
  rw [h3] at e3
  dsimp only at e1 e2 e3
  rw [eval4_carry_chain e0 e1 e2 e3]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; ac_rfl

/-- Recursive helper for `c1m2PassMul` (`j = 1..7`): linear term size, zero `Prod`-projection
blowup. -/
def c1m2PassGo (a0 a1 a2 a3 : BitVec 32) :
    List (BitVec 32) → List (BitVec 32) → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      List (BitVec 32) × List (BitVec 32)
  | bj :: bs, wj :: ws, r0, r1, r2, r3 =>
    let p := c1m2Step a0 a1 a2 a3 bj wj r0 r1 r2 r3
    let q := c1m2PassGo a0 a1 a2 a3 bs ws p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    (p.1 :: q.1, q.2)
  | _, _, r0, r1, r2, r3 => ([], [r0, r1, r2, r3])

/-- Exact 4×8 pass multiply: given 4 limbs `(a0..a3)`, 8 limbs `bs`, and 8 initial FIFO words
`ws`, produces the 8 output FIFO words `s0..s7` and the 4 register limbs `(t0, t1, t2, x26)`. -/
def c1m2PassMul (a0 a1 a2 a3 : BitVec 32) (bs ws : List (BitVec 32)) :
    List (BitVec 32) × List (BitVec 32) :=
  let p0 := c1m2Step0 a0 a1 a2 a3 (bs.getD 0 0#32) (ws.getD 0 0#32)
  let q := c1m2PassGo a0 a1 a2 a3 (bs.drop 1) (ws.drop 1) p0.2.1 p0.2.2.1 p0.2.2.2.1 p0.2.2.2.2
  (p0.1 :: q.1, q.2)

private theorem passStep_comb {B A s c c' w b W R : Nat}
    (h : s + B * c' = w + c + A * b) :
    s + B * (W + c' + A * R) = (w + B * W) + c + A * (b + B * R) := by
  grind

private theorem c1m2PassGo_spec (a0 a1 a2 a3 : BitVec 32) (bs ws : List (BitVec 32))
    (hlen : ws.length = bs.length) (r0 r1 r2 r3 : BitVec 32) :
    let (ss, cs) := c1m2PassGo a0 a1 a2 a3 bs ws r0 r1 r2 r3
    ss.length = bs.length ∧ cs.length = 4 ∧
    evalWords32 ss + (2 ^ 32) ^ bs.length * evalWords32 cs =
      evalWords32 ws + evalWords32 [r0, r1, r2, r3] +
        evalWords32 [a0, a1, a2, a3] * evalWords32 bs := by
  induction bs generalizing ws r0 r1 r2 r3 with
  | nil =>
    cases ws with
    | nil =>
      refine ⟨rfl, rfl, by simp [evalWords32_nil]⟩
    | cons _ _ => simp at hlen
  | cons bj bs' ih =>
    cases ws with
    | nil => simp at hlen
    | cons wj ws' =>
      have hst := c1m2Step_spec a0 a1 a2 a3 bj wj r0 r1 r2 r3
      rcases hp : c1m2Step a0 a1 a2 a3 bj wj r0 r1 r2 r3 with ⟨sj, r1', r2', r3', r0'⟩
      rw [hp] at hst
      dsimp only at hst
      have hrec := ih ws' (by simpa using hlen) r1' r2' r3' r0'
      rcases hq : c1m2PassGo a0 a1 a2 a3 bs' ws' r1' r2' r3' r0' with ⟨ss', cs'⟩
      rw [hq] at hrec
      dsimp only [c1m2PassGo] at hrec ⊢
      rw [hp, hq]
      dsimp only
      refine ⟨by simpa using hrec.1, hrec.2.1, ?_⟩
      rw [evalWords32_cons, List.length_cons, Nat.pow_succ (2 ^ 32) bs'.length,
        Nat.mul_comm ((2 ^ 32) ^ bs'.length) (2 ^ 32), Nat.mul_assoc, Nat.add_assoc,
        ← Nat.mul_add, hrec.2.2, evalWords32_cons, evalWords32_cons]
      exact passStep_comb hst

theorem c1m2PassMul_spec (a0 a1 a2 a3 : BitVec 32) {bs ws : List (BitVec 32)}
    (hb : bs.length = 8) (hw : ws.length = 8) :
    let (ss, cs) := c1m2PassMul a0 a1 a2 a3 bs ws
    ss.length = 8 ∧ cs.length = 4 ∧
    evalWords32 ss + 2 ^ 256 * evalWords32 cs =
      evalWords32 ws + evalWords32 [a0, a1, a2, a3] * evalWords32 bs := by
  cases bs with
  | nil => simp at hb
  | cons b0 bs' =>
    cases ws with
    | nil => simp at hw
    | cons w0 ws' =>
      have hbs' : bs'.length = 7 := by simpa using hb
      have hws' : ws'.length = 7 := by simpa using hw
      have hst0 := c1m2Step0_spec a0 a1 a2 a3 b0 w0
      rcases hp0 : c1m2Step0 a0 a1 a2 a3 b0 w0 with ⟨s0, r0, r1, r2, r3⟩
      rw [hp0] at hst0
      dsimp only at hst0
      have hgo := c1m2PassGo_spec a0 a1 a2 a3 bs' ws' (by omega) r0 r1 r2 r3
      rcases hq : c1m2PassGo a0 a1 a2 a3 bs' ws' r0 r1 r2 r3 with ⟨ss', cs'⟩
      rw [hq] at hgo
      dsimp only [c1m2PassMul, List.getD, List.getElem?_cons_zero, Option.getD,
        List.drop] at hgo ⊢
      rw [hp0]
      dsimp only
      rw [hq]
      dsimp only
      refine ⟨by simpa [hbs'] using hgo.1, hgo.2.1, ?_⟩
      have h256 : (2 ^ 256 : Nat) = 2 ^ 32 * (2 ^ 32) ^ bs'.length := by rw [hbs']
      rw [evalWords32_cons, h256, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, hgo.2.2,
        evalWords32_cons, evalWords32_cons]
      rw [evalWords32_cons] at hst0
      have hst0' : s0.toNat + 2 ^ 32 * evalWords32 [r0, r1, r2, r3] =
          w0.toNat + 0 + evalWords32 [a0, a1, a2, a3] * b0.toNat := by
        rw [Nat.add_zero]
        exact hst0
      have hcomb := passStep_comb (W := evalWords32 ws') (R := evalWords32 bs') hst0'
      rw [Nat.add_zero] at hcomb
      exact hcomb

/-! ## 3. Compact 4-Limb P-256 Montgomery Reduction (`montRed4Words`) -/

def mr4Add2 (x y cIn : BitVec 32) : BitVec 32 × BitVec 32 :=
  let a3a := x + y
  let a4 : BitVec 32 := if a3a.ult x then 1#32 else 0#32
  let a3 := a3a + cIn
  let cOut : BitVec 32 := (if a3.ult cIn then 1#32 else 0#32) + a4
  (a3, cOut)

def mr4Add3 (x y z cIn : BitVec 32) : BitVec 32 × BitVec 32 :=
  let a3a := x + y
  let a4a : BitVec 32 := if a3a.ult x then 1#32 else 0#32
  let a3b := a3a + z
  let a5 : BitVec 32 := if a3b.ult z then 1#32 else 0#32
  let a4 := a4a + a5
  let a3 := a3b + cIn
  let cOut : BitVec 32 := (if a3.ult cIn then 1#32 else 0#32) + a4
  (a3, cOut)

def mr4L7 (s7 s0 s1 ra6 w8 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let d0 := s7 - s0
  let a5a : BitVec 32 := (if s7.ult s0 then 1#32 else 0#32) ^^^ 1#32
  let d1 := d0 + s1
  let a4 : BitVec 32 := if d1.ult s1 then 1#32 else 0#32
  let a5 := a5a + a4
  let w3 := d1 + ra6
  let c0 : BitVec 32 := if w3.ult ra6 then 1#32 else 0#32
  (w3, (c0 + a5) + w8)

def mr4Not4 (t ra nTerm x y : BitVec 32) : BitVec 32 × BitVec 32 :=
  let t1 := t + ra
  let r1 : BitVec 32 := if t1.ult ra then 1#32 else 0#32
  let nt := ~~~nTerm
  let t2 := t1 + nt
  let a4a : BitVec 32 := if t2.ult nt then 1#32 else 0#32
  let r2 := r1 + a4a
  let t3 := t2 + x
  let a4b : BitVec 32 := if t3.ult x then 1#32 else 0#32
  let r3 := r2 + a4b
  let t4 := t3 + y
  let a4c : BitVec 32 := if t4.ult y then 1#32 else 0#32
  (t4, r3 + a4c)

def mr4Not3 (t ra nTerm x : BitVec 32) : BitVec 32 × BitVec 32 :=
  let t1 := t + ra
  let r1 : BitVec 32 := if t1.ult ra then 1#32 else 0#32
  let nt := ~~~nTerm
  let t2 := t1 + nt
  let a4a : BitVec 32 := if t2.ult nt then 1#32 else 0#32
  let r2 := r1 + a4a
  let t3 := t2 + x
  let a4b : BitVec 32 := if t3.ult x then 1#32 else 0#32
  (t3, r2 + a4b)

def mr4L11 (x26 ra10 q3 : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let x1 := x26 + ra10
  let r1 : BitVec 32 := if x1.ult ra10 then 1#32 else 0#32
  let x2 := x1 + q3
  let a4 : BitVec 32 := if x2.ult q3 then 1#32 else 0#32
  let a5 : BitVec 32 := if x2.ult 1#32 then 1#32 else 0#32
  let r2 := r1 + a4
  (x2 + (-1#32), r2, a5)

private theorem mr4Add2_spec (x y cIn : BitVec 32) :
    let (w, cOut) := mr4Add2 x y cIn
    (w.toNat : Int) + 2 ^ 32 * cOut.toNat = x.toNat + y.toNat + cIn.toNat := by
  dsimp only [mr4Add2]
  have := bv32_add_carry_left x y
  have := bv32_add_carry (x + y) cIn
  have := bv32_ite01_le ((x + y).ult x)
  have := bv32_ite01_le ((x + y + cIn).ult cIn)
  have h := bv32_small_add (x := if (x + y + cIn).ult cIn then 1#32 else 0#32)
    (y := if (x + y).ult x then 1#32 else 0#32) (by omega) (by omega)
  rw [h]
  omega

private theorem mr4Add3_spec (x y z cIn : BitVec 32) :
    let (w, cOut) := mr4Add3 x y z cIn
    (w.toNat : Int) + 2 ^ 32 * cOut.toNat = x.toNat + y.toNat + z.toNat + cIn.toNat := by
  dsimp only [mr4Add3]
  have := bv32_add_carry_left x y
  have := bv32_add_carry (x + y) z
  have := bv32_add_carry (x + y + z) cIn
  have := bv32_ite01_le ((x + y).ult x)
  have := bv32_ite01_le ((x + y + z).ult z)
  have := bv32_ite01_le ((x + y + z + cIn).ult cIn)
  have h4 := bv32_small_add (x := if (x + y).ult x then 1#32 else 0#32)
    (y := if (x + y + z).ult z then 1#32 else 0#32) (by omega) (by omega)
  have h5 := bv32_small_add (x := if (x + y + z + cIn).ult cIn then 1#32 else 0#32)
    (y := (if (x + y).ult x then 1#32 else 0#32) + if (x + y + z).ult z then 1#32 else 0#32)
    (by omega) (by omega)
  rw [h5, h4]
  omega

private theorem mr4L7_spec (s7 s0 s1 ra6 w8 : BitVec 32) (hw8 : w8.toNat ≤ 1) :
    let (w3, ra7) := mr4L7 s7 s0 s1 ra6 w8
    (w3.toNat : Int) + 2 ^ 32 * ra7.toNat =
      s7.toNat - s0.toNat + s1.toNat + ra6.toNat + 2 ^ 32 * (w8.toNat + 1) := by
  dsimp only [mr4L7]
  have := bv32_sub_borrow s7 s0
  have := bv32_add_carry (s7 - s0) s1
  have := bv32_add_carry (s7 - s0 + s1) ra6
  have hxor : ((if s7.ult s0 then 1#32 else 0#32) ^^^ 1#32).toNat =
      1 - (if s7.ult s0 then 1#32 else 0#32).toNat := by cases s7.ult s0 <;> decide
  have := bv32_ite01_le (s7.ult s0)
  have := bv32_ite01_le ((s7 - s0 + s1).ult s1)
  have := bv32_ite01_le ((s7 - s0 + s1 + ra6).ult ra6)
  have h5 := bv32_small_add (x := (if s7.ult s0 then 1#32 else 0#32) ^^^ 1#32)
    (y := if (s7 - s0 + s1).ult s1 then 1#32 else 0#32) (by omega) (by omega)
  have h6 := bv32_small_add (x := if (s7 - s0 + s1 + ra6).ult ra6 then 1#32 else 0#32)
    (y := ((if s7.ult s0 then 1#32 else 0#32) ^^^ 1#32) +
      if (s7 - s0 + s1).ult s1 then 1#32 else 0#32) (by omega) (by omega)
  have h7 := bv32_small_add
    (x := (if (s7 - s0 + s1 + ra6).ult ra6 then 1#32 else 0#32) +
      (((if s7.ult s0 then 1#32 else 0#32) ^^^ 1#32) +
        if (s7 - s0 + s1).ult s1 then 1#32 else 0#32))
    (y := w8) (by omega) (by omega)
  rw [h7, h6, h5, hxor]
  omega

private theorem mr4Not4_spec (t ra nTerm x y : BitVec 32) :
    let (w, cOut) := mr4Not4 t ra nTerm x y
    (w.toNat : Int) + 2 ^ 32 * cOut.toNat =
      t.toNat + ra.toNat + (2 ^ 32 - 1 - nTerm.toNat) + x.toNat + y.toNat := by
  dsimp only [mr4Not4]
  have := bv32_add_carry t ra
  have := bv32_add_carry (t + ra) (~~~nTerm)
  have := bv32_add_carry (t + ra + ~~~nTerm) x
  have := bv32_add_carry (t + ra + ~~~nTerm + x) y
  have := bv32_not_toNat nTerm
  have := bv32_ite01_le ((t + ra).ult ra)
  have := bv32_ite01_le ((t + ra + ~~~nTerm).ult (~~~nTerm))
  have := bv32_ite01_le ((t + ra + ~~~nTerm + x).ult x)
  have := bv32_ite01_le ((t + ra + ~~~nTerm + x + y).ult y)
  have s12 := bv32_small_add (x := if (t + ra).ult ra then 1#32 else 0#32)
    (y := if (t + ra + ~~~nTerm).ult (~~~nTerm) then 1#32 else 0#32) (by omega) (by omega)
  have s123 := bv32_small_add
    (x := (if (t + ra).ult ra then 1#32 else 0#32) +
      if (t + ra + ~~~nTerm).ult (~~~nTerm) then 1#32 else 0#32)
    (y := if (t + ra + ~~~nTerm + x).ult x then 1#32 else 0#32) (by omega) (by omega)
  have s1234 := bv32_small_add
    (x := ((if (t + ra).ult ra then 1#32 else 0#32) +
      if (t + ra + ~~~nTerm).ult (~~~nTerm) then 1#32 else 0#32) +
      if (t + ra + ~~~nTerm + x).ult x then 1#32 else 0#32)
    (y := if (t + ra + ~~~nTerm + x + y).ult y then 1#32 else 0#32) (by omega) (by omega)
  rw [s1234, s123, s12]
  omega

private theorem mr4Not3_spec (t ra nTerm x : BitVec 32) :
    let (w, cOut) := mr4Not3 t ra nTerm x
    (w.toNat : Int) + 2 ^ 32 * cOut.toNat =
      t.toNat + ra.toNat + (2 ^ 32 - 1 - nTerm.toNat) + x.toNat := by
  dsimp only [mr4Not3]
  have := bv32_add_carry t ra
  have := bv32_add_carry (t + ra) (~~~nTerm)
  have := bv32_add_carry (t + ra + ~~~nTerm) x
  have := bv32_not_toNat nTerm
  have := bv32_ite01_le ((t + ra).ult ra)
  have := bv32_ite01_le ((t + ra + ~~~nTerm).ult (~~~nTerm))
  have := bv32_ite01_le ((t + ra + ~~~nTerm + x).ult x)
  have s12 := bv32_small_add (x := if (t + ra).ult ra then 1#32 else 0#32)
    (y := if (t + ra + ~~~nTerm).ult (~~~nTerm) then 1#32 else 0#32) (by omega) (by omega)
  have s123 := bv32_small_add
    (x := (if (t + ra).ult ra then 1#32 else 0#32) +
      if (t + ra + ~~~nTerm).ult (~~~nTerm) then 1#32 else 0#32)
    (y := if (t + ra + ~~~nTerm + x).ult x then 1#32 else 0#32) (by omega) (by omega)
  rw [s123, s12]
  omega

private theorem mr4L11_spec (x26 ra10 q3 : BitVec 32) :
    let (w7, r11, b11) := mr4L11 x26 ra10 q3
    ((w7.toNat : Int) + 2 ^ 32 * r11.toNat - 2 ^ 32 * b11.toNat =
      x26.toNat + ra10.toNat + q3.toNat - 1) ∧
    r11.toNat ≤ 2 ∧ b11.toNat ≤ 1 := by
  dsimp only [mr4L11]
  have := bv32_add_carry x26 ra10
  have := bv32_add_carry (x26 + ra10) q3
  have := bv32_ite01_le ((x26 + ra10).ult ra10)
  have := bv32_ite01_le ((x26 + ra10 + q3).ult q3)
  have c3 := bv32_ite01_le ((x26 + ra10 + q3).ult 1#32)
  have hr := bv32_small_add (x := if (x26 + ra10).ult ra10 then 1#32 else 0#32)
    (y := if (x26 + ra10 + q3).ult q3 then 1#32 else 0#32) (by omega) (by omega)
  have hdec := bv32_sub_borrow (x26 + ra10 + q3) 1#32
  rw [BitVec.sub_eq_add_neg] at hdec
  have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
  exact ⟨by rw [hr]; omega, by omega, c3⟩

/-- Exact word-level 4-limb Montgomery reduction (`0x03e8..0x04f0`). -/
def montRed4Words (s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8 : BitVec 32) :
    List (BitVec 32) × BitVec 32 :=
  let q3 := s0 + s3
  let ra3 : BitVec 32 := if q3.ult s0 then 1#32 else 0#32
  match mr4Add2 s1 s4 ra3 with
  | (w0, ra4) =>
  match mr4Add2 s2 s5 ra4 with
  | (w1, ra5) =>
  match mr4Add3 q3 s6 s0 ra5 with
  | (w2, ra6) =>
  match mr4L7 s7 s0 s1 ra6 w8 with
  | (w3, ra7) =>
  match mr4Not4 t0 ra7 s1 s2 s0 with
  | (w4, ra8) =>
  match mr4Not4 t1 ra8 s2 q3 s1 with
  | (w5, ra9) =>
  match mr4Not3 t2 ra9 q3 s2 with
  | (w6, ra10) =>
  match mr4L11 x26 ra10 q3 with
  | (w7, r11, b11) =>
  ([w0, w1, w2, w3, w4, w5, w6, w7], r11 - b11)

private theorem montRed4_int_tele {B s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8
    q3 ra3 w0 ra4 w1 ra5 w2 ra6 w3 ra7 w4 ra8 w5 ra9 w6 ra10 w7 r11 b11 : Int}
    (hL3 : q3 + B * ra3 = s0 + s3)
    (hL4 : w0 + B * ra4 = s1 + s4 + ra3)
    (hL5 : w1 + B * ra5 = s2 + s5 + ra4)
    (hL6 : w2 + B * ra6 = q3 + s6 + s0 + ra5)
    (hL7 : w3 + B * ra7 = s7 - s0 + s1 + ra6 + B * (w8 + 1))
    (hL8 : w4 + B * ra8 = t0 + ra7 + (B - 1 - s1) + s2 + s0)
    (hL9 : w5 + B * ra9 = t1 + ra8 + (B - 1 - s2) + q3 + s1)
    (hL10 : w6 + B * ra10 = t2 + ra9 + (B - 1 - q3) + s2)
    (hL11 : w7 + B * r11 - B * b11 = x26 + ra10 + q3 - 1) :
    B ^ 4 * ((w0 + B * (w1 + B * (w2 + B * (w3 + B * (w4 + B * (w5 + B * (w6 + B * w7))))))) +
      B ^ 8 * (r11 - b11)) =
      (s0 + B * (s1 + B * (s2 + B * (s3 + B * (s4 + B * (s5 + B * (s6 + B * s7))))))) +
      B ^ 8 * ((t0 + B * (t1 + B * (t2 + B * x26))) + w8) +
      (s0 + B * (s1 + B * (s2 + B * q3))) * (B ^ 8 - B ^ 7 + B ^ 6 + B ^ 3 - 1) := by
  rw [show s3 = q3 + B * ra3 - s0 by omega,
    show w0 = s1 + s4 + ra3 - B * ra4 by omega,
    show w1 = s2 + s5 + ra4 - B * ra5 by omega,
    show w2 = q3 + s6 + s0 + ra5 - B * ra6 by omega,
    show w3 = s7 - s0 + s1 + ra6 + B * (w8 + 1) - B * ra7 by omega,
    show w4 = t0 + ra7 + (B - 1 - s1) + s2 + s0 - B * ra8 by omega,
    show w5 = t1 + ra8 + (B - 1 - s2) + q3 + s1 - B * ra9 by omega,
    show w6 = t2 + ra9 + (B - 1 - q3) + s2 - B * ra10 by omega,
    show w7 = x26 + ra10 + q3 - 1 - B * r11 + B * b11 by omega]
  clear hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11
  grobner

/-- Exact algebraic specification of `montRed4Words` matching `P256FieldMath.montRed4`. -/
theorem montRed4Words_spec (s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8 : BitVec 32)
    (hw8 : w8.toNat ≤ 1) :
    let (ws, w8') := montRed4Words s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8
    let inp := evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7] +
      2 ^ 256 * (evalWords32 [t0, t1, t2, x26] + w8.toNat)
    ws.length = 8 ∧
    evalWords32 ws + 2 ^ 256 * w8'.toNat = montRed4 inp := by
  dsimp only [montRed4Words]
  refine ⟨rfl, ?_⟩
  have hL3 : ((s0 + s3).toNat : Int) + 2 ^ 32 * (if (s0 + s3).ult s0 then 1#32 else 0#32).toNat =
      (s0.toNat : Int) + s3.toNat := by exact_mod_cast bv32_add_carry_left s0 s3
  generalize (s0 + s3) = q3 at hL3 ⊢
  generalize (if q3.ult s0 then 1#32 else 0#32) = ra3 at hL3 ⊢
  have hL4 := mr4Add2_spec s1 s4 ra3
  generalize mr4Add2 s1 s4 ra3 = p4 at hL4 ⊢
  rcases p4 with ⟨w0, ra4⟩
  have hL5 := mr4Add2_spec s2 s5 ra4
  generalize mr4Add2 s2 s5 ra4 = p5 at hL5 ⊢
  rcases p5 with ⟨w1, ra5⟩
  have hL6 := mr4Add3_spec q3 s6 s0 ra5
  generalize mr4Add3 q3 s6 s0 ra5 = p6 at hL6 ⊢
  rcases p6 with ⟨w2, ra6⟩
  have hL7 := mr4L7_spec s7 s0 s1 ra6 w8 hw8
  generalize mr4L7 s7 s0 s1 ra6 w8 = p7 at hL7 ⊢
  rcases p7 with ⟨w3, ra7⟩
  have hL8 := mr4Not4_spec t0 ra7 s1 s2 s0
  generalize mr4Not4 t0 ra7 s1 s2 s0 = p8 at hL8 ⊢
  rcases p8 with ⟨w4, ra8⟩
  have hL9 := mr4Not4_spec t1 ra8 s2 q3 s1
  generalize mr4Not4 t1 ra8 s2 q3 s1 = p9 at hL9 ⊢
  rcases p9 with ⟨w5, ra9⟩
  have hL10 := mr4Not3_spec t2 ra9 q3 s2
  generalize mr4Not3 t2 ra9 q3 s2 = p10 at hL10 ⊢
  rcases p10 with ⟨w6, ra10⟩
  have hL11 := mr4L11_spec x26 ra10 q3
  generalize mr4L11 x26 ra10 q3 = p11 at hL11 ⊢
  rcases p11 with ⟨w7, r11, b11⟩
  rcases hL11 with ⟨hL11, hr11_le, hb11_le⟩
  dsimp only at hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hr11_le hb11_le ⊢
  let q : Nat := s0.toNat + 2 ^ 32 * (s1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * q3.toNat))
  have hqEq : montQ4 (evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7] +
      2 ^ 256 * (evalWords32 [t0, t1, t2, x26] + w8.toNat)) = q := by
    have hs0 := s0.isLt
    have hs1 := s1.isLt
    have hs2 := s2.isLt
    have hs3 := s3.isLt
    have hq3 := q3.isLt
    unfold montQ4
    have hmod128 : (evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7] +
        2 ^ 256 * (evalWords32 [t0, t1, t2, x26] + w8.toNat)) % 2 ^ 128 =
        s0.toNat + 2 ^ 32 * (s1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * s3.toNat)) := by
      have hlo : s0.toNat + 2 ^ 32 * (s1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * s3.toNat)) <
          2 ^ 128 := by
            clear hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hw8
            omega
      have hmul : evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7] +
          2 ^ 256 * (evalWords32 [t0, t1, t2, x26] + w8.toNat) =
          (s0.toNat + 2 ^ 32 * (s1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * s3.toNat))) +
          2 ^ 128 * (s4.toNat + 2 ^ 32 * (s5.toNat + 2 ^ 32 * (s6.toNat + 2 ^ 32 * (s7.toNat +
            2 ^ 32 * (t0.toNat + 2 ^ 32 * (t1.toNat + 2 ^ 32 * (t2.toNat + 2 ^ 32 * x26.toNat)) +
              w8.toNat))))) := by
        simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
        have h128 : (2 ^ 128 : Nat) = 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)) := by decide
        have h256 : (2 ^ 256 : Nat) =
            2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)))))) := by
          decide
        rw [h128, h256]
        simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
      rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
    rw [hmod128]
    have hqLt : q < 2 ^ 128 := by
      clear hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hr11_le hb11_le hmod128 hw8
      dsimp only [q]
      omega
    have hL3n : q3.toNat + 2 ^ 32 * ra3.toNat = s0.toNat + s3.toNat := by
      clear hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hr11_le hb11_le hmod128 hqLt hw8
      omega
    have hcong : (s0.toNat + 2 ^ 32 * (s1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * s3.toNat))) *
        (1 + 2 ^ 96) =
        q + 2 ^ 128 * (ra3.toNat + s1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * s3.toNat)) := by
      clear hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hr11_le hb11_le hmod128 hqLt hw8
      dsimp only [q]
      omega
    rw [hcong, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqLt]
  have hTele := montRed4_int_tele (B := 2 ^ 32) hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11
  clear hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11
  have hpForm : (p256 : Int) =
      (2 ^ 32 : Int) ^ 8 - (2 ^ 32 : Int) ^ 7 + (2 ^ 32 : Int) ^ 6 + (2 ^ 32 : Int) ^ 3 - 1 := by
    decide
  have hTele' : (2 ^ 128 : Int) * ((evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] : Int) +
      2 ^ 256 * ((r11.toNat : Int) - (b11.toNat : Int))) =
      ((evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7] +
        2 ^ 256 * (evalWords32 [t0, t1, t2, x26] + w8.toNat) + q * p256 : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl]
    rw [hpForm]
    simpa only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero, Int.natCast_add,
      Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl, q,
      show ((2 ^ 32 : Int) ^ 4) = 2 ^ 128 by decide,
      show ((2 ^ 32 : Int) ^ 8) = 2 ^ 256 by decide] using hTele
  have hr11_ge : b11.toNat ≤ r11.toNat := by
    have hw_lt : evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] < 2 ^ 256 := evalWords32_8_lt rfl
    have hnn : (0 : Int) ≤ (2 ^ 128 : Int) *
        ((evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] : Int) +
          2 ^ 256 * ((r11.toNat : Int) - (b11.toNat : Int))) := by
      rw [hTele']
      exact Int.natCast_nonneg _
    have hnn2 : (0 : Int) ≤ (evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] : Int) +
        2 ^ 256 * ((r11.toNat : Int) - (b11.toNat : Int)) :=
      Classical.byContradiction fun hlt => by
        have hneg : (2 ^ 128 : Int) *
            ((evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] : Int) +
              2 ^ 256 * ((r11.toNat : Int) - (b11.toNat : Int))) < 0 :=
          Int.mul_neg_of_pos_of_neg (by decide) (by omega)
        omega
    have hltI : (evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] : Int) < 2 ^ 256 := by
      exact_mod_cast hw_lt
    clear hTele hTele' hqEq hnn
    exact Classical.byContradiction fun hbad => by
      have hle1 : (r11.toNat : Int) - (b11.toNat : Int) ≤ -1 := by omega
      have hmul : (2 ^ 256 : Int) * ((r11.toNat : Int) - (b11.toNat : Int)) ≤ -(2 ^ 256 : Int) :=
        Int.mul_le_mul_of_nonneg_left hle1 (by decide)
      omega
  have hw8'_nat : (r11 - b11).toNat = r11.toNat - b11.toNat := by
    rw [BitVec.toNat_sub]
    have h1 : (2 ^ 32 - b11.toNat + r11.toNat) = (r11.toNat - b11.toNat) + 2 ^ 32 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  unfold montRed4
  rw [hqEq]
  have hNat : 2 ^ 128 * (evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] +
      2 ^ 256 * (r11 - b11).toNat) =
      evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7] +
      2 ^ 256 * (evalWords32 [t0, t1, t2, x26] + w8.toNat) + q * p256 := by
    rw [hw8'_nat]
    rw [← Int.ofNat_sub hr11_ge] at hTele'
    exact_mod_cast hTele'
  rw [← hNat, Nat.mul_div_right _ (by decide)]

/-! ## 4. Complete 2-Pass `feMulWords` Matching `P256FieldMath.feLazyMul` -/

/-- Exact 8-word output of `fe_mul` (`FE_MUL_E10_COMPACT`) on `as_, bs : List (BitVec 32)`. -/
def feMulWords (as_ bs : List (BitVec 32)) : List (BitVec 32) :=
  match c1m2PassMul
    (as_.getD 0 0#32) (as_.getD 1 0#32) (as_.getD 2 0#32) (as_.getD 3 0#32)
    bs (List.replicate 8 0#32) with
  | (s1, c1) =>
  match montRed4Words
    (s1.getD 0 0#32) (s1.getD 1 0#32) (s1.getD 2 0#32) (s1.getD 3 0#32)
    (s1.getD 4 0#32) (s1.getD 5 0#32) (s1.getD 6 0#32) (s1.getD 7 0#32)
    (c1.getD 0 0#32) (c1.getD 1 0#32) (c1.getD 2 0#32) (c1.getD 3 0#32) 0#32 with
  | (w1, w8_1) =>
  match c1m2PassMul
    (as_.getD 4 0#32) (as_.getD 5 0#32) (as_.getD 6 0#32) (as_.getD 7 0#32)
    bs w1 with
  | (s2, c2) =>
  match montRed4Words
    (s2.getD 0 0#32) (s2.getD 1 0#32) (s2.getD 2 0#32) (s2.getD 3 0#32)
    (s2.getD 4 0#32) (s2.getD 5 0#32) (s2.getD 6 0#32) (s2.getD 7 0#32)
    (c2.getD 0 0#32) (c2.getD 1 0#32) (c2.getD 2 0#32) (c2.getD 3 0#32) w8_1 with
  | (u2, c8) =>
  lazyFoldAddWords
    (u2.getD 0 0#32) (u2.getD 1 0#32) (u2.getD 2 0#32) (u2.getD 3 0#32)
    (u2.getD 4 0#32) (u2.getD 5 0#32) (u2.getD 6 0#32) (u2.getD 7 0#32) c8

theorem evalWords32_feMulWords {as_ bs : List (BitVec 32)}
    (ha : as_.length = 8) (hb : bs.length = 8) :
    (feMulWords as_ bs).length = 8 ∧
    evalWords32 (feMulWords as_ bs) = feLazyMul (evalWords32 as_) (evalWords32 bs) ∧
    evalWords32 (feMulWords as_ bs) < 2 ^ 256 ∧
    evalWords32 (feMulWords as_ bs) % p256 = montMul (evalWords32 as_) (evalWords32 bs) := by
  have haLt : evalWords32 as_ < 2 ^ 256 := evalWords32_8_lt ha
  have hbLt : evalWords32 bs < 2 ^ 256 := evalWords32_8_lt hb
  match as_, ha with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    dsimp only [feMulWords, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD]
    have haLo : evalWords32 [a0, a1, a2, a3] =
        evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] % 2 ^ 128 := by
      have := a0.isLt
      have := a1.isLt
      have := a2.isLt
      have := a3.isLt
      simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
      omega
    have haHi : evalWords32 [a4, a5, a6, a7] =
        evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] / 2 ^ 128 := by
      have := a0.isLt
      have := a1.isLt
      have := a2.isLt
      have := a3.isLt
      simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
      omega
    have hP1 := c1m2PassMul_spec a0 a1 a2 a3 hb (show (List.replicate 8 0#32).length = 8 from rfl)
    generalize c1m2PassMul a0 a1 a2 a3 bs (List.replicate 8 0#32) = p1 at hP1 ⊢
    rcases p1 with ⟨s1, c1⟩
    rcases hP1 with ⟨hs1L, hc1L, hP1E⟩
    have hZ8 : evalWords32 (List.replicate 8 0#32) = 0 := by decide
    rw [hZ8, Nat.zero_add, haLo] at hP1E
    match s1, hs1L, c1, hc1L with
    | [s10, s11, s12, s13, s14, s15, s16, s17], _, [c10, c11, c12, c13], _ =>
      dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      have hR1 := montRed4Words_spec s10 s11 s12 s13 s14 s15 s16 s17 c10 c11 c12 c13 0#32 (by
        decide)
      generalize montRed4Words s10 s11 s12 s13 s14 s15 s16 s17 c10 c11 c12 c13 0#32 = r1 at hR1 ⊢
      rcases r1 with ⟨w1, w8_1⟩
      rcases hR1 with ⟨hw1L, hR1E⟩
      simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at hR1E
      rw [hP1E] at hR1E
      change evalWords32 w1 + 2 ^ 256 * w8_1.toNat =
        feLazyMulPass1 (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) (evalWords32 bs) at hR1E
      have ⟨_, hW1Lt⟩ := feLazyMulPass1_le_max
        (a := evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) hbLt
      have hw8_1_le : w8_1.toNat ≤ 1 := by omega
      have hP2 := c1m2PassMul_spec a4 a5 a6 a7 hb hw1L
      generalize c1m2PassMul a4 a5 a6 a7 bs w1 = p2 at hP2 ⊢
      rcases p2 with ⟨s2, c2⟩
      rcases hP2 with ⟨hs2L, hc2L, hP2E⟩
      rw [haHi] at hP2E
      match s2, hs2L, c2, hc2L with
      | [s20, s21, s22, s23, s24, s25, s26, s27], _, [c20, c21, c22, c23], _ =>
        dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        have hR2 := montRed4Words_spec s20 s21 s22 s23 s24 s25 s26 s27 c20 c21 c22 c23 w8_1 hw8_1_le
        generalize montRed4Words s20 s21 s22 s23 s24 s25 s26 s27 c20 c21 c22 c23 w8_1 = r2 at hR2 ⊢
        rcases r2 with ⟨u2, c8⟩
        rcases hR2 with ⟨hu2L, hR2E⟩
        have hInp2 : evalWords32 [s20, s21, s22, s23, s24, s25, s26, s27] +
            2 ^ 256 * (evalWords32 [c20, c21, c22, c23] + w8_1.toNat) =
            feLazyMulPass1 (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) (evalWords32 bs) +
            (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] / 2 ^ 128) * evalWords32 bs := by
          rw [← hR1E, Nat.mul_add, ← Nat.add_assoc, hP2E]
          omega
        rw [hInp2] at hR2E
        change evalWords32 u2 + 2 ^ 256 * c8.toNat =
          feLazyMulPass2 (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) (evalWords32 bs) at hR2E
        have ⟨_, hP2Max⟩ := feLazyMulPass2_le_max haLt hbLt
        have hc8_le : c8.toNat ≤ 1 := by omega
        match u2, hu2L with
        | [u0, u1, u2, u3, u4, u5, u6, u7], _ =>
          dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
          have hFold := evalWords32_lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 c8 (by omega)
          have hFeq : evalWords32 (lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 c8) =
              feLazyMul (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) (evalWords32 bs) := by
            unfold feLazyMul
            dsimp only
            have huLt : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] < 2 ^ 256 :=
              evalWords32_8_lt rfl
            have hdiv : feLazyMulPass2 (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7])
                (evalWords32 bs) / 2 ^ 256 = c8.toNat := by omega
            have hmod : feLazyMulPass2 (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7])
                (evalWords32 bs) % 2 ^ 256 = evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] := by
              omega
            rw [hdiv, hmod, hFold]
            have hlt : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + c8.toNat * p256Delta <
                2 ^ 256 := by
              have hd : p256Delta = 2 ^ 256 - p256 := rfl
              have hp : p256 < 2 ^ 256 := by decide
              rcases (by omega : c8.toNat = 0 ∨ c8.toNat = 1) with hc0 | hc1
              · rw [hc0, Nat.zero_mul, Nat.add_zero]
                exact huLt
              · rw [hc1, Nat.one_mul, hd]
                have := hP2Max.1
                omega
            exact Nat.mod_eq_of_lt hlt
          have hModSpec := feLazyMul_spec haLt hbLt
          refine ⟨rfl, hFeq, evalWords32_8_lt rfl, hFeq ▸ hModSpec.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
