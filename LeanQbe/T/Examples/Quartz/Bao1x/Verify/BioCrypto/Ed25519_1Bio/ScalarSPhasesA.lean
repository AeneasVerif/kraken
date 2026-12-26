/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.ScalarSBase
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Assembly-Level Functional & CT Verification of `ed25519_4core_scalar_s` (`Ed25519_1Bio.ScalarS`)

Full zero-Kraken-TCB verification directly on the **exact linked bytes** of
`ImageDataEd25519.ed25519_4core_scalar_s`:
- For ANY 8-word inputs `(r, h, a)` with `limbs32Val r + limbs32Val h * limbs32Val a < 2^508`
  (covering all Ed25519 signing inputs `r < 2^256, h < edL, a < 2^255`), running
  `ed25519_4core_scalar_s` on `BioIsa.stepCore` executes **1,518 exact steps** along the
  secret-independent fixed PC trace `scalarS_pcs`, pushes exact `(r + h * a) % edL`
  (`Ed25519.edScalarMulAddBytes`) to FIFO2, pushes the 30-bit cycle delta to FIFO3, traps at
  `0xea0`, and preserves `.text`/`.rodata` & shared frame.
- **Top-level ZERO-Kraken headlines:**
  1. `ed25519_4core_scalar_s_bioCoreExec`
  2. `ed25519_4core_scalar_s_uniform_pc_ct`
  3. `ed25519_4core_scalar_s_bioSystemSteps`
  4. `ed25519_4core_scalar_s_qPicoRv32`
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val words32ToBytes)

@[expose] public section

/-! ## 1. Pure `Nat` / `Int` Multi-Limb Chain Helpers -/

private theorem mac_chain_step {B out w' r w H y : Nat}
    (h : out + B * w' = r + w + H * y)
    {outR wR rR yR : Nat}
    (hr : outR + B * wR = rR + w' + H * yR) :
    (out + B * outR) + B * (B * wR) = (r + B * rR) + w + H * (y + B * yR) := by
  have h1 := congrArg (B * ·) hr
  simp only [Nat.mul_add] at h1
  have h2 : B * (H * yR) = H * (B * yR) := by ac_rfl
  rw [h2] at h1
  rw [Nat.mul_add H y (B * yR)]
  omega

private theorem limbs4_mac_chain {B H w0 w1 w2 w3 w4 o0 o1 o2 o3 r0 r1 r2 r3 y0 y1 y2 y3 : Nat}
    (h0 : o0 + B * w1 = r0 + w0 + H * y0)
    (h1 : o1 + B * w2 = r1 + w1 + H * y1)
    (h2 : o2 + B * w3 = r2 + w2 + H * y2)
    (h3 : o3 + B * w4 = r3 + w3 + H * y3) :
    (o0 + B * (o1 + B * (o2 + B * (o3 + B * 0)))) + B ^ 4 * w4 =
      (r0 + B * (r1 + B * (r2 + B * (r3 + B * 0)))) + w0 +
      H * (y0 + B * (y1 + B * (y2 + B * (y3 + B * 0)))) := by
  have s3 : (o3 + B * 0) + B * w4 = (r3 + B * 0) + w3 + H * (y3 + B * 0) := by
    simp only [Nat.mul_zero, Nat.add_zero]; exact h3
  have s2 := mac_chain_step h2 s3
  have s1 := mac_chain_step h1 s2
  have s0 := mac_chain_step h0 s1
  have hp : B * (B * (B * (B * w4))) = B ^ 4 * w4 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  rw [← hp]; exact s0

theorem limbs4_p1_chain {B H w0 w1 w2 w3 w4 o0 o1 o2 o3 y0 y1 y2 y3 : Nat}
    (h0 : o0 + B * w1 = w0 + H * y0)
    (h1 : o1 + B * w2 = w1 + H * y1)
    (h2 : o2 + B * w3 = w2 + H * y2)
    (h3 : o3 + B * w4 = w3 + H * y3) :
    (o0 + B * (o1 + B * (o2 + B * (o3 + B * 0)))) + B ^ 4 * w4 =
      w0 + H * (y0 + B * (y1 + B * (y2 + B * (y3 + B * 0)))) := by
  have z := limbs4_mac_chain (B := B) (r0 := 0) (r1 := 0) (r2 := 0) (r3 := 0)
    (by simpa [Nat.zero_add] using h0) (by simpa [Nat.zero_add] using h1)
    (by simpa [Nat.zero_add] using h2) (by simpa [Nat.zero_add] using h3)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at z
  exact z

theorem bv32_sub2_borrow (x y b : BitVec 32) (hb : b = 0#32 ∨ b = 1#32) :
    let b1 : BitVec 32 := if x < y then 1#32 else 0#32
    let d1 := x - y
    let b2 : BitVec 32 := if d1 < b then 1#32 else 0#32
    let bout := b1 + b2
    (bout = 0#32 ∨ bout = 1#32) ∧
    (d1 - b).toNat + y.toNat + b.toNat = x.toNat + bout.toNat * 2 ^ 32 := by
  dsimp only
  have h1 := bv32_sub_borrow x y; have h2 := bv32_sub_borrow (x - y) b
  have hx := x.isLt; have hy := y.isLt
  rcases hb with rfl | rfl
  · by_cases c1 : x < y <;> by_cases c2 : x - y < 0#32
    all_goals
      simp only [c1, c2, ↓reduceIte, BitVec.toNat_ofNat,
        show (0#32 + 0#32 : BitVec 32).toNat = 0 from rfl,
        show (0#32 + 1#32 : BitVec 32).toNat = 1 from rfl,
        show (1#32 + 0#32 : BitVec 32).toNat = 1 from rfl,
        show (1#32 + 1#32 : BitVec 32).toNat = 2 from rfl] at h1 h2 ⊢
      simp only [BitVec.lt_def, BitVec.toNat_ofNat] at c1 c2
      first
      | exact ⟨Or.inl rfl, by omega⟩
      | exact ⟨Or.inr rfl, by omega⟩
      | omega
  · by_cases c1 : x < y <;> by_cases c2 : x - y < 1#32
    all_goals
      simp only [c1, c2, ↓reduceIte, BitVec.toNat_ofNat,
        show (0#32 + 0#32 : BitVec 32).toNat = 0 from rfl,
        show (0#32 + 1#32 : BitVec 32).toNat = 1 from rfl,
        show (1#32 + 0#32 : BitVec 32).toNat = 1 from rfl,
        show (1#32 + 1#32 : BitVec 32).toNat = 2 from rfl] at h1 h2 ⊢
      simp only [BitVec.lt_def, BitVec.toNat_ofNat] at c1 c2
      first
      | exact ⟨Or.inl rfl, by omega⟩
      | exact ⟨Or.inr rfl, by omega⟩
      | omega

private theorem limbs4_sub_chain {B x0 x1 x2 x3 y0 y1 y2 y3 d0 d1 d2 d3 b0 b1 b2 b3 : Nat}
    (h0 : d0 + y0 = x0 + b0 * B)
    (h1 : d1 + y1 + b0 = x1 + b1 * B)
    (h2 : d2 + y2 + b1 = x2 + b2 * B)
    (h3 : d3 + y3 + b2 = x3 + b3 * B) :
    (d0 + B * (d1 + B * (d2 + B * (d3 + B * 0)))) +
    (y0 + B * (y1 + B * (y2 + B * (y3 + B * 0)))) =
    (x0 + B * (x1 + B * (x2 + B * (x3 + B * 0)))) + b3 * B ^ 4 := by
  have step : ∀ {d y x bi bo dr yr xr br : Nat},
      d + y + bi = x + bo * B → dr + yr + bo = xr + br →
      (d + B * dr) + (y + B * yr) + bi = (x + B * xr) + B * br := by
    intro d y x bi bo dr yr xr br ha hb
    have h1 := congrArg (B * ·) hb
    simp only [Nat.mul_add] at h1
    rw [Nat.mul_comm bo B] at ha
    omega
  have s3 : (d3 + B * 0) + (y3 + B * 0) + b2 = (x3 + B * 0) + B * b3 := by
    simp only [Nat.mul_zero, Nat.add_zero]; rw [Nat.mul_comm B b3]; exact h3
  have s2 := step h2 s3
  have s1 := step h1 s2
  have h0' : d0 + y0 + 0 = x0 + b0 * B := by rw [Nat.add_zero]; exact h0
  have s0 := step h0' s1
  simp only [Nat.add_zero] at s0
  have hp : B * (B * (B * (B * b3))) = b3 * B ^ 4 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  rw [← hp]; exact s0

private theorem int_signed_step {B : Int} {r c1 a b s c0 rr cr ar br sr : Int}
    (h : r + B * c1 = a + b - s + c0)
    (hr : rr + B * cr = ar + br - sr + c1) :
    (r + B * rr) + B * (B * cr) = (a + B * ar) + (b + B * br) - (s + B * sr) + c0 := by
  have h1 := congrArg (B * ·) hr
  simp only [Int.mul_add, Int.mul_sub] at h1
  omega

theorem limbs8_signed_chain {B : Int}
    {r0 r1 r2 r3 r4 r5 r6 r7 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 s0 s1 s2 s3 s4
     c0 c1 c2 c3 c4 c5 c6 c7 c8 : Int}
    (h0 : r0 + B * c1 = a0 + b0 - s0 + c0)
    (h1 : r1 + B * c2 = a1 + b1 - s1 + c1)
    (h2 : r2 + B * c3 = a2 + b2 - s2 + c2)
    (h3 : r3 + B * c4 = a3 + b3 - s3 + c3)
    (h4 : r4 + B * c5 = a4 + 0 - s4 + c4)
    (h5 : r5 + B * c6 = a5 + 0 - 0 + c5)
    (h6 : r6 + B * c7 = a6 + 0 - 0 + c6)
    (h7 : r7 + B * c8 = a7 + 0 - 0 + c7) :
    (r0 + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * (r7 + B * 0)))))))) +
      B ^ 8 * c8 =
    (a0 + B * (a1 + B * (a2 + B * (a3 + B * (a4 + B * (a5 + B * (a6 + B * (a7 + B * 0)))))))) +
    (b0 + B * (b1 + B * (b2 + B * (b3 + B * 0)))) -
    (s0 + B * (s1 + B * (s2 + B * (s3 + B * (s4 + B * 0))))) + c0 := by
  have q7 : (r7 + B * 0) + B * c8 = (a7 + B * 0) + (0 + B * 0) - (0 + B * 0) + c7 := by
    simp only [Int.mul_zero, Int.add_zero]; simpa only [Int.add_zero] using h7
  have q6 := int_signed_step h6 q7
  have q5 := int_signed_step h5 q6
  have q4 := int_signed_step h4 q5
  have q3 := int_signed_step h3 q4
  have q2 := int_signed_step h2 q3
  have q1 := int_signed_step h1 q2
  have q0 := int_signed_step h0 q1
  have hp : B * (B * (B * (B * (B * (B * (B * (B * c8))))))) = B ^ 8 * c8 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
  rw [← hp]
  simp only [Int.add_zero, Int.mul_zero] at q0 ⊢
  exact q0

theorem bv32_signed_carry_step_0sub (a sub c : BitVec 32)
    (hc : c = 0#32 ∨ c = 1#32 ∨ c = BitVec.ofInt 32 (-1) ∨ c = BitVec.ofInt 32 (-2)) :
    let tp := if a < sub then 1#32 else 0#32
    let sgn := BitVec.sshiftRight c 31
    let res := (a - sub) + c
    let t2 := if res < c then 1#32 else 0#32
    let c' := (sgn + t2) - tp
    (c' = 0#32 ∨ c' = 1#32 ∨ c' = BitVec.ofInt 32 (-1) ∨ c' = BitVec.ofInt 32 (-2)) ∧
    (res.toNat : Int) + 2 ^ 32 * c'.toInt = (a.toNat : Int) + 0 - (sub.toNat : Int) + c.toInt := by
  have h := bv32_signed_carry_step a 0#32 sub c hc
  dsimp only at h ⊢
  have hlt0 : ¬(a < 0#32) := by simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  simp only [BitVec.add_zero, hlt0, ↓reduceIte, show (0#32 : BitVec 32).toNat = 0 from rfl,
    Int.ofNat_zero] at h
  exact h

theorem bv32_signed_carry_step_00 (a c : BitVec 32)
    (hc : c = 0#32 ∨ c = 1#32 ∨ c = BitVec.ofInt 32 (-1) ∨ c = BitVec.ofInt 32 (-2)) :
    let sgn := BitVec.sshiftRight c 31
    let res := a + c
    let t2 := if res < c then 1#32 else 0#32
    let c' := sgn + t2
    (c' = 0#32 ∨ c' = 1#32 ∨ c' = BitVec.ofInt 32 (-1) ∨ c' = BitVec.ofInt 32 (-2)) ∧
    (res.toNat : Int) + 2 ^ 32 * c'.toInt = (a.toNat : Int) + 0 - 0 + c.toInt := by
  have h := bv32_signed_carry_step_0sub a 0#32 c hc
  dsimp only at h ⊢
  have hlt0 : ¬(a < 0#32) := by simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  simp only [hlt0, ↓reduceIte, BitVec.sub_zero, show (0#32 : BitVec 32).toNat = 0 from rfl,
    Int.ofNat_zero] at h
  exact h

private theorem nat_mul_pow2_or_eq_add_30 (a b : Nat) (hb : b < 2 ^ 30) :
    (a * 2 ^ 30) ||| b = a * 2 ^ 30 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.mul_comm a (2 ^ 30), Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul]
  by_cases hi : i < 30
  · simp [hi, show ¬(30 ≤ i) by omega]
  · have hf : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, show 30 ≤ i by omega, hf]

theorem clk_delta_30bit (cid : CoreId) (c0 c1 : BitVec 30) :
    let w0 : BitVec 32 := BitVec.ofNat 2 cid.val ++ c0
    let w1 : BitVec 32 := BitVec.ofNat 2 cid.val ++ c1
    ((w1 - w0) <<< 2) >>> 2 = (0#2 : BitVec 2) ++ (c1 - c0) := by
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hc0 := c0.isLt; have hc1 := c1.isLt
  have hid : (BitVec.ofNat 2 cid.val).toNat < 4 := (BitVec.ofNat 2 cid.val).isLt
  have hcat0 : (BitVec.ofNat 2 cid.val ++ c0).toNat =
      (BitVec.ofNat 2 cid.val).toNat * 2 ^ 30 + c0.toNat := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]
    exact nat_mul_pow2_or_eq_add_30 _ _ hc0
  have hcat1 : (BitVec.ofNat 2 cid.val ++ c1).toNat =
      (BitVec.ofNat 2 cid.val).toNat * 2 ^ 30 + c1.toNat := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]
    exact nat_mul_pow2_or_eq_add_30 _ _ hc1
  have hcatR : ((0#2 : BitVec 2) ++ (c1 - c0)).toNat = (c1 - c0).toNat := by
    simp [BitVec.toNat_append]
  rw [hcatR]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_sub,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hcat0, hcat1]
  have hdiff : ((2 ^ 32 - ((BitVec.ofNat 2 cid.val).toNat * 2 ^ 30 + c0.toNat) +
      ((BitVec.ofNat 2 cid.val).toNat * 2 ^ 30 + c1.toNat)) % 2 ^ 32) % 2 ^ 30 =
      (2 ^ 30 - c0.toNat + c1.toNat) % 2 ^ 30 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 30 ∣ 2 ^ 32)]
    have hEq : 2 ^ 32 - ((BitVec.ofNat 2 cid.val).toNat * 2 ^ 30 + c0.toNat) +
        ((BitVec.ofNat 2 cid.val).toNat * 2 ^ 30 + c1.toNat) =
        (2 ^ 30 - c0.toNat + c1.toNat) + 3 * 2 ^ 30 := by omega
    rw [hEq, Nat.add_mul_mod_self_right]
  have hsh : ∀ n : Nat, (n * 4 % 2 ^ 32) / 4 = n % 2 ^ 30 := by
    intro n
    have hdiv := Nat.div_add_mod n (2 ^ 30)
    have hlt := Nat.mod_lt n (by decide : 0 < 2 ^ 30)
    have : n * 4 = (n % 2 ^ 30) * 4 + (n / 2 ^ 30) * 2 ^ 32 := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [show 2 ^ 2 = 4 from rfl, hsh, hdiff]

private theorem limbs8_shr252_exact
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : BitVec 32)
    (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 32)
    (ht15 : t15.toNat < 2 ^ 28)
    (hq0 : q0.toNat = t7.toNat / 2 ^ 28 + (t8.toNat % 2 ^ 28) * 16)
    (hq1 : q1.toNat = t8.toNat / 2 ^ 28 + (t9.toNat % 2 ^ 28) * 16)
    (hq2 : q2.toNat = t9.toNat / 2 ^ 28 + (t10.toNat % 2 ^ 28) * 16)
    (hq3 : q3.toNat = t10.toNat / 2 ^ 28 + (t11.toNat % 2 ^ 28) * 16)
    (hq4 : q4.toNat = t11.toNat / 2 ^ 28 + (t12.toNat % 2 ^ 28) * 16)
    (hq5 : q5.toNat = t12.toNat / 2 ^ 28 + (t13.toNat % 2 ^ 28) * 16)
    (hq6 : q6.toNat = t13.toNat / 2 ^ 28 + (t14.toNat % 2 ^ 28) * 16)
    (hq7 : q7.toNat = t14.toNat / 2 ^ 28 + (t15.toNat % 2 ^ 28) * 16) :
    limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7] =
      limbs32Val [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15] / 2 ^ 252 :=
        by
  have hlo := limbs32Val_lt [t0, t1, t2, t3, t4, t5, t6]
  simp only [List.length_cons, List.length_nil] at hlo
  have hsplit : limbs32Val [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15] =
      limbs32Val [t0, t1, t2, t3, t4, t5, t6] +
      2 ^ 224 * limbs32Val [t7, t8, t9, t10, t11, t12, t13, t14, t15] := by
    have :=
      limbs32Val_append [t0, t1, t2, t3, t4, t5, t6] [t7, t8, t9, t10, t11, t12, t13, t14, t15]
    simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] using this
  have hhi : limbs32Val [t7, t8, t9, t10, t11, t12, t13, t14, t15] =
      t7.toNat % 2 ^ 28 + 2 ^ 28 * limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7] := by
    have step : ∀ (a b : Nat) (x : BitVec 32) (qr : Nat),
        x.toNat / 2 ^ 28 + 16 * qr = b →
        a = x.toNat % 2 ^ 28 + 2 ^ 28 * (x.toNat / 2 ^ 28 + 16 * qr) →
        a = x.toNat + 2 ^ 32 * qr := by
      intro a b x qr _ ha
      have hdm := Nat.div_add_mod x.toNat (2 ^ 28)
      rw [Nat.mul_add] at ha
      have : 2 ^ 28 * (16 * qr) = 2 ^ 32 * qr := by omega
      omega
    have h15m : t15.toNat % 2 ^ 28 = t15.toNat := Nat.mod_eq_of_lt ht15
    have hdm : ∀ x : BitVec 32, x.toNat = x.toNat % 2 ^ 28 + 2 ^ 28 * (x.toNat / 2 ^ 28) :=
      fun x => by
      have := Nat.div_add_mod x.toNat (2 ^ 28); omega
    have mstep : ∀ (x : BitVec 32) (q qr tr : Nat),
        tr = tr % 2 ^ 28 + 2 ^ 28 * qr →
        q = x.toNat / 2 ^ 28 + (tr % 2 ^ 28) * 16 →
        x.toNat + 2 ^ 32 * tr = x.toNat % 2 ^ 28 + 2 ^ 28 * (q + 2 ^ 32 * qr) := by
      intro x q qr tr htr hq
      have hx := hdm x
      have h1 : 2 ^ 28 * (tr % 2 ^ 28 * 16) = 2 ^ 32 * (tr % 2 ^ 28) := by
        rw [show (2 ^ 32 : Nat) = 2 ^ 28 * 16 by decide]; ac_rfl
      have h2 : 2 ^ 28 * (2 ^ 32 * qr) = 2 ^ 32 * (2 ^ 28 * qr) := by ac_rfl
      rw [hq, Nat.mul_add, Nat.mul_add, h1, h2]
      rw [htr, Nat.mul_add] at *
      omega
    have hmod28 : ∀ x y : Nat, (x + 2 ^ 32 * y) % 2 ^ 28 = x % 2 ^ 28 := fun x y => by
      rw [show (2 ^ 32 : Nat) = 2 ^ 28 * 16 by decide, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    dsimp only [limbs32Val]
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [h15m] at hq7
    have e7 : t14.toNat + 2 ^ 32 * t15.toNat = t14.toNat % 2 ^ 28 + 2 ^ 28 * q7.toNat := by
      have := hdm t14; omega
    have e6 := mstep t13 q6.toNat q7.toNat (t14.toNat + 2 ^ 32 * t15.toNat)
      (by rw [hmod28]; exact e7) (by rw [hmod28]; exact hq6)
    have e5 := mstep t12 q5.toNat _ _ (by rw [hmod28]; exact e6) (by rw [hmod28]; exact hq5)
    have e4 := mstep t11 q4.toNat _ _ (by rw [hmod28]; exact e5) (by rw [hmod28]; exact hq4)
    have e3 := mstep t10 q3.toNat _ _ (by rw [hmod28]; exact e4) (by rw [hmod28]; exact hq3)
    have e2 := mstep t9 q2.toNat _ _ (by rw [hmod28]; exact e3) (by rw [hmod28]; exact hq2)
    have e1 := mstep t8 q1.toNat _ _ (by rw [hmod28]; exact e2) (by rw [hmod28]; exact hq1)
    have e0 := mstep t7 q0.toNat _ _ (by rw [hmod28]; exact e1) (by rw [hmod28]; exact hq0)
    exact e0
  rw [hsplit, hhi, Nat.mul_add]
  have hpow : 2 ^ 224 * (2 ^ 28 * limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7]) =
      2 ^ 252 * limbs32Val [q0, q1, q2, q3, q4, q5, q6, q7] := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]
  rw [← Nat.add_assoc, hpow]
  have hrem : limbs32Val [t0, t1, t2, t3, t4, t5, t6] + 2 ^ 224 * (t7.toNat % 2 ^ 28) < 2 ^ 252 :=
    by
    have h7lt : t7.toNat % 2 ^ 28 < 2 ^ 28 := Nat.mod_lt _ (by decide)
    have : 2 ^ 224 * (t7.toNat % 2 ^ 28) + 2 ^ 224 ≤ 2 ^ 224 * 2 ^ 28 := by
      have := Nat.mul_le_mul_left (2 ^ 224) (Nat.succ_le_of_lt h7lt)
      rw [Nat.mul_succ] at this; exact this
    have : 2 ^ 224 * 2 ^ 28 = 2 ^ 252 := by rw [← Nat.pow_add]
    omega
  rw [Nat.add_comm _ (2 ^ 252 * _), Nat.mul_add_div (Nat.pow_pos (by decide) : 0 < 2 ^ 252),
    Nat.div_eq_of_lt hrem, Nat.add_zero]

/-! ## 2. Fast `FastState` Simp Lemmas & Straight-Line Phase Lemmas on `execOpsPure` -/

theorem getR_setR_ite (fs : FastState) (r1 r2 : SReg) (v : BitVec 32) :
    (fs.setR r1 v).getR r2 = if r1 = r2 then (if r1 = .x0 then 0#32 else v) else fs.getR r2 := by
  cases r1 <;> cases r2 <;> rfl

theorem getR_x0 (fs : FastState) : fs.getR .x0 = 0#32 := rfl

theorem mem_writeMem_ite (fs : FastState) (a a' : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).mem a' = if a' = a then v else fs.mem a' := by
  by_cases h : a' = a
  · subst h; simp [mem_writeMem_same]
  · simp [mem_writeMem_ne _ _ _ _ h, h]

theorem scalarS_imgBytes_le : ed25519_4core_scalar_s.imageBytes ≤ 3824 := by decide

theorem stack_addr_eq (k : Nat) (_hk : k < 68) :
    (0x00000ef0#32 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 = BitVec.ofNat 10 (956 + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
  omega

theorem stack_addr_ok (k : Nat) (hk : k < 68) :
    ed25519_4core_scalar_s.imageBytes ≤ (0x00000ef0#32 + BitVec.ofNat 32 (4 * k)).toNat ∧
    (0x00000ef0#32 + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 ∧
    (0x00000ef0#32 + BitVec.ofNat 32 (4 * k)).extractLsb' 0 2 = 0#2 := by
  have hImg := scalarS_imgBytes_le
  have hAdd : (0x00000ef0#32 + BitVec.ofNat 32 (4 * k)).toNat = 3824 + 4 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 3824 + 4 * k < 2 ^ 32)]
  refine ⟨by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, hAdd]
  omega

/-- One 6-op `initTripleOps` step: pops one word each from FIFO0/1/2 into `sp+4*idx, sp+160+4*idx,
sp+192+4*idx`. -/
private theorem execOpsPure_initTriple (idx : Nat) (hidx : idx < 8) (fs : FastState)
    (hsp : fs.getR .x2 = 0x00000ef0#32)
    (w0 w1 w2 : BitVec 32) (r0 r1 r2 : List (BitVec 32))
    (hf0 : fs.f0.entries = w0 :: r0)
    (hf1 : fs.f1.entries = w1 :: r1)
    (hf2 : fs.f2.entries = w2 :: r2) :
    let fs' := execOpsPure (initTripleOps idx) fs
    opsReady ed25519_4core_scalar_s.imageBytes (initTripleOps idx) fs ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.f0.entries = r0 ∧ fs'.f1.entries = r1 ∧ fs'.f2.entries = r2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, fs'.mem a =
      if a = BitVec.ofNat 10 (1004 + idx) then w2
      else if a = BitVec.ofNat 10 (996 + idx) then w1
      else if a = BitVec.ofNat 10 (956 + idx) then w0
      else fs.mem a) := by
  have ha0 := stack_addr_eq idx (by omega)
  have ha1 : (0x00000ef0#32 + BitVec.ofNat 32 (160 + 4 * idx)).extractLsb' 2 10 =
      BitVec.ofNat 10 (996 + idx) := by
    simpa only [show 160 + 4 * idx = 4 * (40 + idx) by omega,
      show 956 + (40 + idx) = 996 + idx by omega] using stack_addr_eq (40 + idx) (by omega)
  have ha2 : (0x00000ef0#32 + BitVec.ofNat 32 (192 + 4 * idx)).extractLsb' 2 10 =
      BitVec.ofNat 10 (1004 + idx) := by
    simpa only [show 192 + 4 * idx = 4 * (48 + idx) by omega,
      show 956 + (48 + idx) = 1004 + idx by omega] using stack_addr_eq (48 + idx) (by omega)
  have hok0 := stack_addr_ok idx (by omega)
  have hok1 : ed25519_4core_scalar_s.imageBytes ≤
    (0x00000ef0#32 + BitVec.ofNat 32 (160 + 4 * idx)).toNat ∧
      (0x00000ef0#32 + BitVec.ofNat 32 (160 + 4 * idx)).toNat < 0x1000 ∧
      (0x00000ef0#32 + BitVec.ofNat 32 (160 + 4 * idx)).extractLsb' 0 2 = 0#2 := by
    simpa only [show 160 + 4 * idx =
      4 * (40 + idx) by omega] using stack_addr_ok (40 + idx) (by omega)
  have hok2 : ed25519_4core_scalar_s.imageBytes ≤
    (0x00000ef0#32 + BitVec.ofNat 32 (192 + 4 * idx)).toNat ∧
      (0x00000ef0#32 + BitVec.ofNat 32 (192 + 4 * idx)).toNat < 0x1000 ∧
      (0x00000ef0#32 + BitVec.ofNat 32 (192 + 4 * idx)).extractLsb' 0 2 = 0#2 := by
    simpa only [show 192 + 4 * idx =
      4 * (48 + idx) by omega] using stack_addr_ok (48 + idx) (by omega)
  have hStepF : ∀ (fid : Fin 4) (off : BitVec 32) (w : BitVec 32) (rt : List (BitVec 32))
    (s : FastState),
      s.getR .x2 = 0x00000ef0#32 → (s.getFifo fid).entries = w :: rt →
      ed25519_4core_scalar_s.imageBytes ≤ (0x00000ef0#32 + off).toNat ∧
      (0x00000ef0#32 + off).toNat < 0x1000 ∧ (0x00000ef0#32 + off).extractLsb' 0 2 = 0#2 →
      let s' := execOpsPure [.fifoPop .x14 fid, .sw .x14 .x2 off] s
      opsReady ed25519_4core_scalar_s.imageBytes [.fifoPop .x14 fid, .sw .x14 .x2 off] s ∧
      s'.getR .x2 = 0x00000ef0#32 ∧
      (s'.getFifo fid).entries = rt ∧
      (∀ fid' : Fin 4, fid' ≠ fid → s'.getFifo fid' = s.getFifo fid') ∧
      (∀ a : BitVec 10,
        s'.mem a = if a = (0x00000ef0#32 + off).extractLsb' 2 10 then w else s.mem a) := by
    intro fid off w rt s hspS hfS hokS
    dsimp only [execOpsPure, execOpPure, opsReady, fastOpReady, BioFifo.pop, BioFifo.readable]
    rw [hfS]
    simp only [List.isEmpty_cons, Bool.not_false, getR_writeMem, getR_setR_ite, reduceCtorEq,
      ↓reduceIte, getR_setFifo, hspS, mem_writeMem_ite, mem_setR, mem_setFifo]
    refine ⟨⟨trivial, hokS, trivial⟩, trivial, ?_, ?_, fun _ => trivial⟩
    · rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp [FastState.getFifo, FastState.setFifo, f0_writeMem, f1_writeMem, f2_writeMem,
          f3_writeMem,
          f0_setR, f1_setR, f2_setR, f3_setR]
    · intro fid' hne
      rcases fid with ⟨n, hn⟩; rcases fid' with ⟨m, hm⟩
      match n, hn, m, hm with
      | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hne
      | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
        simp [FastState.getFifo, FastState.setFifo, f0_writeMem, f1_writeMem, f2_writeMem,
          f3_writeMem,
          f0_setR, f1_setR, f2_setR, f3_setR]
  have hsplit : initTripleOps idx =
      [.fifoPop .x14 0, .sw .x14 .x2 (BitVec.ofNat 32 (4 * idx))] ++
      [.fifoPop .x14 1, .sw .x14 .x2 (BitVec.ofNat 32 (160 + 4 * idx))] ++
      [.fifoPop .x14 2, .sw .x14 .x2 (BitVec.ofNat 32 (192 + 4 * idx))] := rfl
  rw [hsplit]
  rw [execOpsPure_append, execOpsPure_append, opsReady_append, opsReady_append]
  let t1 := execOpsPure [.fifoPop .x14 0, .sw .x14 .x2 (BitVec.ofNat 32 (4 * idx))] fs
  let t2 := execOpsPure [.fifoPop .x14 1, .sw .x14 .x2 (BitVec.ofNat 32 (160 + 4 * idx))] t1
  let t3 := execOpsPure [.fifoPop .x14 2, .sw .x14 .x2 (BitVec.ofNat 32 (192 + 4 * idx))] t2
  have ⟨hr1, hsp1, hf1e, hf1o, hm1⟩ := hStepF 0 _ w0 r0 fs hsp hf0 hok0
  have ⟨hr2, hsp2, hf2e, hf2o, hm2⟩ :=
    hStepF 1 _ w1 r1 t1 hsp1 (by rw [hf1o 1 (by decide)]; exact hf1) hok1
  have ⟨hr3, hsp3, hf3e, hf3o, hm3⟩ :=
    hStepF 2 _ w2 r2 t2 hsp2 (by rw [hf2o 2 (by decide), hf1o 2 (by decide)]; exact hf2) hok2
  rw [ha0] at hm1; rw [ha1] at hm2; rw [ha2] at hm3
  refine ⟨⟨⟨hr1, hr2⟩, hr3⟩, hsp3, ?_, ?_, hf3e, ?_, fun a => ?_⟩
  · change (t3.getFifo 0).entries = r0; rw [hf3o 0 (by decide), hf2o 0 (by decide)]; exact hf1e
  · change (t3.getFifo 1).entries = r1; rw [hf3o 1 (by decide)]; exact hf2e
  · change t3.getFifo 3 = fs.getFifo 3
    rw [hf3o 3 (by decide), hf2o 3 (by decide), hf1o 3 (by decide)]
  · change t3.mem a = _; rw [hm3 a, hm2 a, hm1 a]

/-- 4 consecutive `initTripleOps` ops (0..3 or 4..7). -/
def initHalfOps (base : Nat) : List FastOp :=
  initTripleOps base ++ initTripleOps (base + 1) ++
    initTripleOps (base + 2) ++ initTripleOps (base + 3)

/-- 4 consecutive `initTripleOps` steps (0..3 or 4..7) via functional memory update. -/
private theorem execOpsPure_initHalf (base : Nat) (hb : base = 0 ∨ base = 4) (fs : FastState)
    (hsp : fs.getR .x2 = 0x00000ef0#32)
    (r0 r1 r2 r3 h0 h1 h2 h3 a0 a1 a2 a3 : BitVec 32)
    (rTail hTail aTail : List (BitVec 32))
    (hf0 : fs.f0.entries = r0 :: r1 :: r2 :: r3 :: rTail)
    (hf1 : fs.f1.entries = h0 :: h1 :: h2 :: h3 :: hTail)
    (hf2 : fs.f2.entries = a0 :: a1 :: a2 :: a3 :: aTail) :
    let fs' := execOpsPure (initHalfOps base) fs
    opsReady ed25519_4core_scalar_s.imageBytes (initHalfOps base) fs ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.f0.entries = rTail ∧ fs'.f1.entries = hTail ∧ fs'.f2.entries = aTail ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, fs'.mem a =
      if a = BitVec.ofNat 10 (1004 + (base + 3)) then a3 else if a =
        BitVec.ofNat 10 (996 + (base + 3)) then h3 else if a =
        BitVec.ofNat 10 (956 + (base + 3)) then r3 else
      if a = BitVec.ofNat 10 (1004 + (base + 2)) then a2 else if a =
        BitVec.ofNat 10 (996 + (base + 2)) then h2 else if a =
        BitVec.ofNat 10 (956 + (base + 2)) then r2 else
      if a = BitVec.ofNat 10 (1004 + (base + 1)) then a1 else if a =
        BitVec.ofNat 10 (996 + (base + 1)) then h1 else if a =
        BitVec.ofNat 10 (956 + (base + 1)) then r1 else
      if a = BitVec.ofNat 10 (1004 + base) then a0 else if a =
        BitVec.ofNat 10 (996 + base) then h0 else if a = BitVec.ofNat 10 (956 + base) then r0 else
      fs.mem a) := by
  dsimp only [initHalfOps]
  rw [opsReady_append, opsReady_append, opsReady_append]
  simp only [execOpsPure_append]
  have hbLe : base ≤ 4 := by rcases hb with rfl | rfl <;> decide
  have ⟨hr1, hsp1, hf10, hf11, hf12, hf13, hm1⟩ :=
    execOpsPure_initTriple base (by omega) fs hsp r0 h0 a0 _ _ _ hf0 hf1 hf2
  obtain ⟨s1, hs1⟩ : ∃ s, s = execOpsPure (initTripleOps base) fs := ⟨_, rfl⟩
  rw [← hs1] at hsp1 hf10 hf11 hf12 hf13 hm1 ⊢
  have ⟨hr2, hsp2, hf20, hf21, hf22, hf23, hm2⟩ :=
    execOpsPure_initTriple (base + 1) (by omega) s1 hsp1 r1 h1 a1 _ _ _ hf10 hf11 hf12
  obtain ⟨s2, hs2⟩ : ∃ s, s = execOpsPure (initTripleOps (base + 1)) s1 := ⟨_, rfl⟩
  rw [← hs2] at hsp2 hf20 hf21 hf22 hf23 hm2 ⊢
  have ⟨hr3, hsp3, hf30, hf31, hf32, hf33, hm3⟩ :=
    execOpsPure_initTriple (base + 2) (by omega) s2 hsp2 r2 h2 a2 _ _ _ hf20 hf21 hf22
  obtain ⟨s3, hs3⟩ : ∃ s, s = execOpsPure (initTripleOps (base + 2)) s2 := ⟨_, rfl⟩
  rw [← hs3] at hsp3 hf30 hf31 hf32 hf33 hm3 ⊢
  have ⟨hr4, hsp4, hf40, hf41, hf42, hf43, hm4⟩ :=
    execOpsPure_initTriple (base + 3) (by omega) s3 hsp3 r3 h3 a3 _ _ _ hf30 hf31 hf32
  obtain ⟨s4, hs4⟩ : ∃ s, s = execOpsPure (initTripleOps (base + 3)) s3 := ⟨_, rfl⟩
  rw [← hs4] at hsp4 hf40 hf41 hf42 hf43 hm4 ⊢
  refine ⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩, hsp4, hf40, hf41, hf42,
    hf43.trans (hf33.trans (hf23.trans hf13)), fun a => ?_⟩
  rw [hm4 a, hm3 a, hm2 a, hm1 a]

/-- Phase 0 (`initPureOps`): adjusts `sp = 0xef0` and pops 8 words each from FIFO0/1/2 into stack.
-/
theorem execOpsPure_initPure (fs : FastState)
    (hsp : fs.getR .x2 = 0x00001000#32)
    (r h a : List (BitVec 32)) (rTail hTail aTail : List (BitVec 32))
    (hrL : r.length = 8) (hhL : h.length = 8) (haL : a.length = 8)
    (hf0 : fs.f0.entries = r ++ rTail)
    (hf1 : fs.f1.entries = h ++ hTail)
    (hf2 : fs.f2.entries = a ++ aTail) :
    let fs' := execOpsPure initPureOps fs
    opsReady ed25519_4core_scalar_s.imageBytes initPureOps fs ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.f0.entries = rTail ∧ fs'.f1.entries = hTail ∧ fs'.f2.entries = aTail ∧ fs'.f3 = fs.f3 ∧
    (∀ i : Nat, i < 8 → fs'.mem (BitVec.ofNat 10 (956 + i)) = r.getD i 0#32) ∧
    (∀ i : Nat, i < 8 → fs'.mem (BitVec.ofNat 10 (996 + i)) = h.getD i 0#32) ∧
    (∀ i : Nat, i < 8 → fs'.mem (BitVec.ofNat 10 (1004 + i)) = a.getD i 0#32) ∧
    (∀ addr : BitVec 10, addr.toNat < 956 → fs'.mem addr = fs.mem addr) := by
  rcases r with _ | ⟨r0,
    _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hrL
  rcases h with _ | ⟨h0,
    _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hhL
  rcases a with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at haL
  simp only [List.cons_append, List.nil_append] at hf0 hf1 hf2
  have hsplit : initPureOps = ([.addi .x2 .x2 0xfffffef0#32] ++ initHalfOps 0) ++ initHalfOps 4 :=
    by
    simp [initPureOps, initHalfOps, List.append_assoc]
  rw [hsplit, opsReady_append, opsReady_append]
  simp only [execOpsPure_append]
  obtain ⟨s0, hs0⟩ : ∃ s, s = execOpsPure [.addi .x2 .x2 0xfffffef0#32] fs := ⟨_, rfl⟩
  have h0R : opsReady ed25519_4core_scalar_s.imageBytes [.addi .x2 .x2 0xfffffef0#32] fs :=
    ⟨trivial, trivial⟩
  have h0sp : s0.getR .x2 = 0x00000ef0#32 := by
    rw [hs0]; change (fs.setR .x2 (fs.getR .x2 + 0xfffffef0#32)).getR .x2 = _
    rw [getR_setR_same _ .x2 _ (by decide), hsp]; rfl
  have h0m : s0.mem = fs.mem := by rw [hs0]; exact mem_setR _ _ _
  have h0f0 : s0.f0.entries = r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: r6 :: r7 :: rTail := by
    rw [hs0, show (execOpsPure [.addi .x2 .x2 0xfffffef0#32] fs).f0 = fs.f0 from f0_setR _ _ _, hf0]
  have h0f1 : s0.f1.entries = h0 :: h1 :: h2 :: h3 :: h4 :: h5 :: h6 :: h7 :: hTail := by
    rw [hs0, show (execOpsPure [.addi .x2 .x2 0xfffffef0#32] fs).f1 = fs.f1 from f1_setR _ _ _, hf1]
  have h0f2 : s0.f2.entries = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: aTail := by
    rw [hs0, show (execOpsPure [.addi .x2 .x2 0xfffffef0#32] fs).f2 = fs.f2 from f2_setR _ _ _, hf2]
  have h0f3 : s0.f3 = fs.f3 := by rw [hs0]; exact f3_setR _ _ _
  rw [← hs0]
  have ⟨hr1, hsp1, hf10, hf11, hf12, hf13, hm1⟩ :=
    execOpsPure_initHalf 0
    (.inl rfl) s0 h0sp r0 r1 r2 r3 h0 h1 h2 h3 a0 a1 a2 a3 _ _ _ h0f0 h0f1 h0f2
  obtain ⟨q1, hq1⟩ : ∃ s, s = execOpsPure (initHalfOps 0) s0 := ⟨_, rfl⟩
  rw [← hq1] at hsp1 hf10 hf11 hf12 hf13 hm1 ⊢
  have ⟨hr2, hsp2, hf20, hf21, hf22, hf23, hm2⟩ :=
    execOpsPure_initHalf 4
    (.inr rfl) q1 hsp1 r4 r5 r6 r7 h4 h5 h6 h7 a4 a5 a6 a7 _ _ _ hf10 hf11 hf12
  obtain ⟨q2, hq2⟩ : ∃ s, s = execOpsPure (initHalfOps 4) q1 := ⟨_, rfl⟩
  rw [← hq2] at hsp2 hf20 hf21 hf22 hf23 hm2 ⊢
  refine ⟨⟨⟨h0R, hr1⟩, hr2⟩, hsp2, hf20, hf21, hf22, hf23.trans (hf13.trans h0f3), ?_, ?_, ?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hm2, hm1]; rfl)
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hm2, hm1]; rfl)
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hm2, hm1]; rfl)
  · intro addr hlt
    have hne : ∀ k : Nat, 956 ≤ k → k < 1024 → addr ≠ BitVec.ofNat 10 k := fun k h1 h2 he => by
      subst he; simp only [BitVec.toNat_ofNat] at hlt; omega
    rw [hm2 addr, hm1 addr, h0m]
    simp only [
      hne (1004 + (4 + 3)) (by decide) (by decide), hne (996 + (4 + 3)) (by decide) (by decide),
        hne (956 + (4 + 3)) (by decide) (by decide),
      hne (1004 + (4 + 2)) (by decide) (by decide), hne (996 + (4 + 2)) (by decide) (by decide),
        hne (956 + (4 + 2)) (by decide) (by decide),
      hne (1004 + (4 + 1)) (by decide) (by decide), hne (996 + (4 + 1)) (by decide) (by decide),
        hne (956 + (4 + 1)) (by decide) (by decide),
      hne (1004 + 4) (by decide) (by decide), hne (996 + 4) (by decide) (by decide),
        hne (956 + 4) (by decide) (by decide),
      hne (1004 + (0 + 3)) (by decide) (by decide), hne (996 + (0 + 3)) (by decide) (by decide),
        hne (956 + (0 + 3)) (by decide) (by decide),
      hne (1004 + (0 + 2)) (by decide) (by decide), hne (996 + (0 + 2)) (by decide) (by decide),
        hne (956 + (0 + 2)) (by decide) (by decide),
      hne (1004 + (0 + 1)) (by decide) (by decide), hne (996 + (0 + 1)) (by decide) (by decide),
        hne (956 + (0 + 1)) (by decide) (by decide),
      hne (1004 + 0) (by decide) (by decide), hne (996 + 0) (by decide) (by decide),
        hne (956 + 0) (by decide) (by decide),
      ↓reduceIte]

/-- 4-step `P2_STEP` loop body (`p2Loop4Ops`, 140 pure ops): processes 4 consecutive words at `(a0,
a2)`. -/
theorem execOpsPure_p2Loop4 (fs : FastState) (dstW srcW : Nat)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * srcW))
    (hdstLo : 956 ≤ dstW) (hdstHi : dstW + 4 ≤ 1024)
    (hsrcHi : srcW + 4 ≤ 1024) (hdisj : dstW + 4 ≤ srcW ∨ srcW + 4 ≤ dstW) :
    let fs' := execOpsPure p2Loop4Ops fs
    let out4 := [fs'.mem (BitVec.ofNat 10 dstW), fs'.mem (BitVec.ofNat 10 (dstW + 1)),
                 fs'.mem (BitVec.ofNat 10 (dstW + 2)), fs'.mem (BitVec.ofNat 10 (dstW + 3))]
    let in4  := [fs.mem (BitVec.ofNat 10 dstW), fs.mem (BitVec.ofNat 10 (dstW + 1)),
                 fs.mem (BitVec.ofNat 10 (dstW + 2)), fs.mem (BitVec.ofNat 10 (dstW + 3))]
    let y4   := [fs.mem (BitVec.ofNat 10 srcW), fs.mem (BitVec.ofNat 10 (srcW + 1)),
                 fs.mem (BitVec.ofNat 10 (srcW + 2)), fs.mem (BitVec.ofNat 10 (srcW + 3))]
    opsReady ed25519_4core_scalar_s.imageBytes p2Loop4Ops fs ∧
    limbs32Val out4 + 2 ^ 128 * limbs32Val [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7,
      fs'.getR .x26] =
      limbs32Val in4 + limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] * limbs32Val y4 ∧
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
    fs'.getR .x3 = fs.getR .x3 ∧ fs'.getR .x4 = fs.getR .x4 ∧ fs'.getR .x10 = fs.getR .x10 ∧
    fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 4 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  have hImg := scalarS_imgBytes_le
  have haddr : ∀ (w k : Nat), w + k < 1024 →
      (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
        BitVec.ofNat 10 (w + k) ∧
      (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 (4 * k)).toNat = 4 * (w + k) ∧
      (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 (4 * k)).extractLsb' 0 2 = 0#2 := by
    intro w k hwk
    have hto : (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 (4 * k)).toNat = 4 * (w + k) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 4 * w < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 4 * w + 4 * k < 2 ^ 32)]
      omega
    refine ⟨?_, hto, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hto,
        show 2 ^ 2 = 4 from rfl, show 4 * (w + k) / 4 = w + k by omega,
        Nat.mod_eq_of_lt (by omega : w + k < 2 ^ 10)]
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, hto]; omega
  dsimp only [p2Loop4Ops]
  simp only [execOpsPure_append, opsReady_append]
  let s1 := execOpsPure (p2StepOps 0#32 .x5 .x6 .x7 .x26) fs
  let s2 := execOpsPure (p2StepOps 4#32 .x6 .x7 .x26 .x5) s1
  let s3 := execOpsPure (p2StepOps 8#32 .x7 .x26 .x5 .x6) s2
  let s4 := execOpsPure (p2StepOps 12#32 .x26 .x5 .x6 .x7) s3
  have hd0 := haddr dstW 0 (by omega); have hs0 := haddr srcW 0 (by omega)
  have hd1 := haddr dstW 1 (by omega); have hs1 := haddr srcW 1 (by omega)
  have hd2 := haddr dstW 2 (by omega); have hs2 := haddr srcW 2 (by omega)
  have hd3 := haddr dstW 3 (by omega); have hs3 := haddr srcW 3 (by omega)
  have ⟨hr1, heq1, h1x2, h1x8, h1x9, h1x3, h1x4, h1x10, h1x11, h1x12, h1f0, h1f1, h1f2, h1f3,
    h1m⟩ :=
    execOpsPure_p2Step 0#32 .x5 .x6 .x7 .x26 fs (.inl rfl)
      (by rw [ha0, show (0#32 : BitVec 32) = BitVec.ofNat 32 (4 * 0) from rfl, hd0.2.1]; omega)
      (by rw [ha0, show (0#32 : BitVec 32) = BitVec.ofNat 32 (4 * 0) from rfl, hd0.2.1]; omega)
      (by rw [ha0, show (0#32 : BitVec 32) = BitVec.ofNat 32 (4 * 0) from rfl]; exact hd0.2.2)
      (by rw [ha2, show (0#32 : BitVec 32) = BitVec.ofNat 32 (4 * 0) from rfl, hs0.2.1]; omega)
      (by rw [ha2, show (0#32 : BitVec 32) = BitVec.ofNat 32 (4 * 0) from rfl]; exact hs0.2.2)
  have ⟨hr2, heq2, h2x2, h2x8, h2x9, h2x3, h2x4, h2x10, h2x11, h2x12, h2f0, h2f1, h2f2, h2f3,
    h2m⟩ :=
    execOpsPure_p2Step 4#32 .x6 .x7 .x26 .x5 s1 (.inr (.inl rfl))
      (by rw [h1x10, ha0, show (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) from rfl,
        hd1.2.1]; omega)
      (by rw [h1x10, ha0, show (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) from rfl,
        hd1.2.1]; omega)
      (by rw [h1x10, ha0,
        show (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) from rfl]; exact hd1.2.2)
      (by rw [h1x12, ha2, show (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) from rfl,
        hs1.2.1]; omega)
      (by rw [h1x12, ha2,
        show (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) from rfl]; exact hs1.2.2)
  have ⟨hr3, heq3, h3x2, h3x8, h3x9, h3x3, h3x4, h3x10, h3x11, h3x12, h3f0, h3f1, h3f2, h3f3,
    h3m⟩ :=
    execOpsPure_p2Step 8#32 .x7 .x26 .x5 .x6 s2 (.inr (.inr (.inl rfl)))
      (by rw [h2x10, h1x10, ha0, show (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) from rfl,
        hd2.2.1]; omega)
      (by rw [h2x10, h1x10, ha0, show (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) from rfl,
        hd2.2.1]; omega)
      (by rw [h2x10, h1x10, ha0,
        show (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) from rfl]; exact hd2.2.2)
      (by rw [h2x12, h1x12, ha2, show (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) from rfl,
        hs2.2.1]; omega)
      (by rw [h2x12, h1x12, ha2,
        show (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) from rfl]; exact hs2.2.2)
  have ⟨hr4, heq4, h4x2, h4x8, h4x9, h4x3, h4x4, h4x10, h4x11, h4x12, h4f0, h4f1, h4f2, h4f3,
    h4m⟩ :=
    execOpsPure_p2Step 12#32 .x26 .x5 .x6 .x7 s3 (.inr (.inr (.inr rfl)))
      (by rw [h3x10, h2x10, h1x10, ha0, show (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) from rfl,
        hd3.2.1]; omega)
      (by rw [h3x10, h2x10, h1x10, ha0, show (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) from rfl,
        hd3.2.1]; omega)
      (by rw [h3x10, h2x10, h1x10, ha0,
        show (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) from rfl]; exact hd3.2.2)
      (by rw [h3x12, h2x12, h1x12, ha2, show (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) from rfl,
        hs3.2.1]; omega)
      (by rw [h3x12, h2x12, h1x12, ha2,
        show (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) from rfl]; exact hs3.2.2)
  have hne : ∀ (a b : Nat), a < 1024 → b < 1024 → a ≠ b → BitVec.ofNat 10 a ≠ BitVec.ofNat 10 b :=
    by
    intro a b ha hb hab he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this
    omega
  have he1 : (fs.getR .x10 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 dstW := by
    rw [ha0]; simpa only [Nat.add_zero] using hd0.1
  have he2 : (s1.getR .x10 + 4#32).extractLsb' 2 10 = BitVec.ofNat 10 (dstW + 1) := by
    rw [h1x10, ha0]; exact hd1.1
  have he3 : (s2.getR .x10 + 8#32).extractLsb' 2 10 = BitVec.ofNat 10 (dstW + 2) := by
    rw [h2x10, h1x10, ha0]; exact hd2.1
  have he4 : (s3.getR .x10 + 12#32).extractLsb' 2 10 = BitVec.ofNat 10 (dstW + 3) := by
    rw [h3x10, h2x10, h1x10, ha0]; exact hd3.1
  have hs_e1 : (fs.getR .x12 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 srcW := by
    rw [ha2]; simpa only [Nat.add_zero] using hs0.1
  have hs_e2 : (s1.getR .x12 + 4#32).extractLsb' 2 10 = BitVec.ofNat 10 (srcW + 1) := by
    rw [h1x12, ha2]; exact hs1.1
  have hs_e3 : (s2.getR .x12 + 8#32).extractLsb' 2 10 = BitVec.ofNat 10 (srcW + 2) := by
    rw [h2x12, h1x12, ha2]; exact hs2.1
  have hs_e4 : (s3.getR .x12 + 12#32).extractLsb' 2 10 = BitVec.ofNat 10 (srcW + 3) := by
    rw [h3x12, h2x12, h1x12, ha2]; exact hs3.1
  refine ⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩, ?_,
    h4x2.trans (h3x2.trans (h2x2.trans h1x2)), h4x8.trans (h3x8.trans (h2x8.trans h1x8)),
    h4x9.trans (h3x9.trans (h2x9.trans h1x9)), h4x3.trans (h3x3.trans (h2x3.trans h1x3)),
    h4x4.trans (h3x4.trans (h2x4.trans h1x4)), h4x10.trans (h3x10.trans (h2x10.trans h1x10)),
    h4x11.trans (h3x11.trans (h2x11.trans h1x11)), h4x12.trans (h3x12.trans (h2x12.trans h1x12)),
    h4f0.trans (h3f0.trans (h2f0.trans h1f0)), h4f1.trans (h3f1.trans (h2f1.trans h1f1)),
    h4f2.trans (h3f2.trans (h2f2.trans h1f2)), h4f3.trans (h3f3.trans (h2f3.trans h1f3)),
    fun a ha => ?_⟩
  · change (s1.mem _).toNat + 2 ^ 32 * limbs32Val [s1.getR .x6, s1.getR .x7, s1.getR .x26,
      s1.getR .x5] = _ at heq1
    change (s2.mem _).toNat + 2 ^ 32 * limbs32Val [s2.getR .x7, s2.getR .x26, s2.getR .x5,
      s2.getR .x6] = _ at heq2
    change (s3.mem _).toNat + 2 ^ 32 * limbs32Val [s3.getR .x26, s3.getR .x5, s3.getR .x6,
      s3.getR .x7] = _ at heq3
    change (s4.mem _).toNat + 2 ^ 32 * limbs32Val [s4.getR .x5, s4.getR .x6, s4.getR .x7,
      s4.getR .x26] = _ at heq4
    rw [he1, hs_e1] at heq1
    rw [he2, hs_e2, h1x8, h1x9, h1x3, h1x4,
      h1m _ (by rw [he1]; exact hne _ _ (by omega) (by omega) (by omega)),
      h1m _ (by rw [he1]; exact hne _ _ (by omega) (by omega) (by omega))] at heq2
    rw [he3, hs_e3, h2x8, h1x8, h2x9, h1x9, h2x3, h1x3, h2x4, h1x4,
      h2m _ (by rw [he2]; exact hne _ _ (by omega) (by omega) (by omega)),
      h1m _ (by rw [he1]; exact hne _ _ (by omega) (by omega) (by omega)),
      h2m _ (by rw [he2]; exact hne _ _ (by omega) (by omega) (by omega)),
      h1m _ (by rw [he1]; exact hne _ _ (by omega) (by omega) (by omega))] at heq3
    rw [he4, hs_e4, h3x8, h2x8, h1x8, h3x9, h2x9, h1x9, h3x3, h2x3, h1x3, h3x4, h2x4, h1x4,
      h3m _ (by rw [he3]; exact hne _ _ (by omega) (by omega) (by omega)),
      h2m _ (by rw [he2]; exact hne _ _ (by omega) (by omega) (by omega)),
      h1m _ (by rw [he1]; exact hne _ _ (by omega) (by omega) (by omega)),
      h3m _ (by rw [he3]; exact hne _ _ (by omega) (by omega) (by omega)),
      h2m _ (by rw [he2]; exact hne _ _ (by omega) (by omega) (by omega)),
      h1m _ (by rw [he1]; exact hne _ _ (by omega) (by omega) (by omega))] at heq4
    have ho0 : s4.mem (BitVec.ofNat 10 dstW) = s1.mem (BitVec.ofNat 10 dstW) := by
      rw [h4m _ (by rw [he4]; exact hne _ _ (by omega) (by omega) (by omega)),
        h3m _ (by rw [he3]; exact hne _ _ (by omega) (by omega) (by omega)),
        h2m _ (by rw [he2]; exact hne _ _ (by omega) (by omega) (by omega))]
    have ho1 : s4.mem (BitVec.ofNat 10 (dstW + 1)) = s2.mem (BitVec.ofNat 10 (dstW + 1)) := by
      rw [h4m _ (by rw [he4]; exact hne _ _ (by omega) (by omega) (by omega)),
        h3m _ (by rw [he3]; exact hne _ _ (by omega) (by omega) (by omega))]
    have ho2 : s4.mem (BitVec.ofNat 10 (dstW + 2)) = s3.mem (BitVec.ofNat 10 (dstW + 2)) := by
      rw [h4m _ (by rw [he4]; exact hne _ _ (by omega) (by omega) (by omega))]
    change limbs32Val [s4.mem (BitVec.ofNat 10 dstW), s4.mem (BitVec.ofNat 10 (dstW + 1)),
      s4.mem (BitVec.ofNat 10 (dstW + 2)), s4.mem (BitVec.ofNat 10 (dstW + 3))] +
      2 ^ 128 * limbs32Val [s4.getR .x5, s4.getR .x6, s4.getR .x7, s4.getR .x26] = _
    rw [ho0, ho1, ho2]
    dsimp only [limbs32Val]
    exact limbs4_mac_chain (B := 2 ^ 32) heq1 heq2 heq3 heq4
  · have hneA : ∀ k : Nat, k < 4 → a ≠ BitVec.ofNat 10 (dstW + k) := fun k hk he => by
      subst he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 2 ^ 10)] at ha
      omega
    rw [h4m a (by rw [he4]; exact hneA 3 (by decide)),
      h3m a (by rw [he3]; exact hneA 2 (by decide)),
      h2m a (by rw [he2]; exact hneA 1 (by decide)),
      h1m a (by rw [he1]; exact hneA 0 (by decide))]

/-- 4-step `P1_STEP` loop body (`p1Loop4Ops`, 124 pure ops): overwrites 4 consecutive words at `a0`.
-/
theorem execOpsPure_p1Loop4 (fs : FastState) (dstW srcW : Nat)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * srcW))
    (hdstLo : 956 ≤ dstW) (hdstHi : dstW + 4 ≤ 1024)
    (hsrcHi : srcW + 4 ≤ 1024) (hdisj : dstW + 4 ≤ srcW ∨ srcW + 4 ≤ dstW) :
    let fs' := execOpsPure p1Loop4Ops fs
    let out4 := [fs'.mem (BitVec.ofNat 10 dstW), fs'.mem (BitVec.ofNat 10 (dstW + 1)),
                 fs'.mem (BitVec.ofNat 10 (dstW + 2)), fs'.mem (BitVec.ofNat 10 (dstW + 3))]
    let y4   := [fs.mem (BitVec.ofNat 10 srcW), fs.mem (BitVec.ofNat 10 (srcW + 1)),
                 fs.mem (BitVec.ofNat 10 (srcW + 2)), fs.mem (BitVec.ofNat 10 (srcW + 3))]
    opsReady ed25519_4core_scalar_s.imageBytes p1Loop4Ops fs ∧
    limbs32Val out4 + 2 ^ 128 * limbs32Val [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7,
      fs'.getR .x26] =
      limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] * limbs32Val y4 ∧
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
    fs'.getR .x3 = fs.getR .x3 ∧ fs'.getR .x4 = fs.getR .x4 ∧ fs'.getR .x10 = fs.getR .x10 ∧
    fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 4 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  have hImg := scalarS_imgBytes_le
  have haddr : ∀ (w k : Nat), w + k < 1024 →
      (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
        BitVec.ofNat 10 (w + k) ∧
      (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 (4 * k)).toNat = 4 * (w + k) ∧
      (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 (4 * k)).extractLsb' 0 2 = 0#2 := by
    intro w k hwk
    have hto : (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 (4 * k)).toNat = 4 * (w + k) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 4 * w < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 4 * w + 4 * k < 2 ^ 32)]
      omega
    refine ⟨?_, hto, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hto,
        show 2 ^ 2 = 4 from rfl, show 4 * (w + k) / 4 = w + k by omega,
        Nat.mod_eq_of_lt (by omega : w + k < 2 ^ 10)]
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, hto]; omega
  dsimp only [p1Loop4Ops]
  simp only [execOpsPure_append, opsReady_append]
  let s1 := execOpsPure (p1StepOps 0#32 .x5 .x6 .x7 .x26) fs
  let s2 := execOpsPure (p1StepOps 4#32 .x6 .x7 .x26 .x5) s1
  let s3 := execOpsPure (p1StepOps 8#32 .x7 .x26 .x5 .x6) s2
  let s4 := execOpsPure (p1StepOps 12#32 .x26 .x5 .x6 .x7) s3
  have hd0 := haddr dstW 0 (by omega); have hs0 := haddr srcW 0 (by omega)
  have hd1 := haddr dstW 1 (by omega); have hs1 := haddr srcW 1 (by omega)
  have hd2 := haddr dstW 2 (by omega); have hs2 := haddr srcW 2 (by omega)
  have hd3 := haddr dstW 3 (by omega); have hs3 := haddr srcW 3 (by omega)
  have ⟨hr1, heq1, h1x2, h1x8, h1x9, h1x3, h1x4, h1x10, h1x11, h1x12, h1f0, h1f1, h1f2, h1f3,
    h1m⟩ :=
    execOpsPure_p1Step 0#32 .x5 .x6 .x7 .x26 fs (.inl rfl)
      (by rw [ha0, show (0#32 : BitVec 32) = BitVec.ofNat 32 (4 * 0) from rfl, hd0.2.1]; omega)
      (by rw [ha0, show (0#32 : BitVec 32) = BitVec.ofNat 32 (4 * 0) from rfl, hd0.2.1]; omega)
      (by rw [ha0, show (0#32 : BitVec 32) = BitVec.ofNat 32 (4 * 0) from rfl]; exact hd0.2.2)
      (by rw [ha2, show (0#32 : BitVec 32) = BitVec.ofNat 32 (4 * 0) from rfl, hs0.2.1]; omega)
      (by rw [ha2, show (0#32 : BitVec 32) = BitVec.ofNat 32 (4 * 0) from rfl]; exact hs0.2.2)
  have ⟨hr2, heq2, h2x2, h2x8, h2x9, h2x3, h2x4, h2x10, h2x11, h2x12, h2f0, h2f1, h2f2, h2f3,
    h2m⟩ :=
    execOpsPure_p1Step 4#32 .x6 .x7 .x26 .x5 s1 (.inr (.inl rfl))
      (by rw [h1x10, ha0, show (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) from rfl,
        hd1.2.1]; omega)
      (by rw [h1x10, ha0, show (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) from rfl,
        hd1.2.1]; omega)
      (by rw [h1x10, ha0,
        show (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) from rfl]; exact hd1.2.2)
      (by rw [h1x12, ha2, show (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) from rfl,
        hs1.2.1]; omega)
      (by rw [h1x12, ha2,
        show (4#32 : BitVec 32) = BitVec.ofNat 32 (4 * 1) from rfl]; exact hs1.2.2)
  have ⟨hr3, heq3, h3x2, h3x8, h3x9, h3x3, h3x4, h3x10, h3x11, h3x12, h3f0, h3f1, h3f2, h3f3,
    h3m⟩ :=
    execOpsPure_p1Step 8#32 .x7 .x26 .x5 .x6 s2 (.inr (.inr (.inl rfl)))
      (by rw [h2x10, h1x10, ha0, show (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) from rfl,
        hd2.2.1]; omega)
      (by rw [h2x10, h1x10, ha0, show (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) from rfl,
        hd2.2.1]; omega)
      (by rw [h2x10, h1x10, ha0,
        show (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) from rfl]; exact hd2.2.2)
      (by rw [h2x12, h1x12, ha2, show (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) from rfl,
        hs2.2.1]; omega)
      (by rw [h2x12, h1x12, ha2,
        show (8#32 : BitVec 32) = BitVec.ofNat 32 (4 * 2) from rfl]; exact hs2.2.2)
  have ⟨hr4, heq4, h4x2, h4x8, h4x9, h4x3, h4x4, h4x10, h4x11, h4x12, h4f0, h4f1, h4f2, h4f3,
    h4m⟩ :=
    execOpsPure_p1Step 12#32 .x26 .x5 .x6 .x7 s3 (.inr (.inr (.inr rfl)))
      (by rw [h3x10, h2x10, h1x10, ha0, show (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) from rfl,
        hd3.2.1]; omega)
      (by rw [h3x10, h2x10, h1x10, ha0, show (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) from rfl,
        hd3.2.1]; omega)
      (by rw [h3x10, h2x10, h1x10, ha0,
        show (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) from rfl]; exact hd3.2.2)
      (by rw [h3x12, h2x12, h1x12, ha2, show (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) from rfl,
        hs3.2.1]; omega)
      (by rw [h3x12, h2x12, h1x12, ha2,
        show (12#32 : BitVec 32) = BitVec.ofNat 32 (4 * 3) from rfl]; exact hs3.2.2)
  have hne : ∀ (a b : Nat), a < 1024 → b < 1024 → a ≠ b → BitVec.ofNat 10 a ≠ BitVec.ofNat 10 b :=
    by
    intro a b ha hb hab he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this
    omega
  have he1 : (fs.getR .x10 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 dstW := by
    rw [ha0]; simpa only [Nat.add_zero] using hd0.1
  have he2 : (s1.getR .x10 + 4#32).extractLsb' 2 10 = BitVec.ofNat 10 (dstW + 1) := by
    rw [h1x10, ha0]; exact hd1.1
  have he3 : (s2.getR .x10 + 8#32).extractLsb' 2 10 = BitVec.ofNat 10 (dstW + 2) := by
    rw [h2x10, h1x10, ha0]; exact hd2.1
  have he4 : (s3.getR .x10 + 12#32).extractLsb' 2 10 = BitVec.ofNat 10 (dstW + 3) := by
    rw [h3x10, h2x10, h1x10, ha0]; exact hd3.1
  have hs_e1 : (fs.getR .x12 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 srcW := by
    rw [ha2]; simpa only [Nat.add_zero] using hs0.1
  have hs_e2 : (s1.getR .x12 + 4#32).extractLsb' 2 10 = BitVec.ofNat 10 (srcW + 1) := by
    rw [h1x12, ha2]; exact hs1.1
  have hs_e3 : (s2.getR .x12 + 8#32).extractLsb' 2 10 = BitVec.ofNat 10 (srcW + 2) := by
    rw [h2x12, h1x12, ha2]; exact hs2.1
  have hs_e4 : (s3.getR .x12 + 12#32).extractLsb' 2 10 = BitVec.ofNat 10 (srcW + 3) := by
    rw [h3x12, h2x12, h1x12, ha2]; exact hs3.1
  refine ⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩, ?_,
    h4x2.trans (h3x2.trans (h2x2.trans h1x2)), h4x8.trans (h3x8.trans (h2x8.trans h1x8)),
    h4x9.trans (h3x9.trans (h2x9.trans h1x9)), h4x3.trans (h3x3.trans (h2x3.trans h1x3)),
    h4x4.trans (h3x4.trans (h2x4.trans h1x4)), h4x10.trans (h3x10.trans (h2x10.trans h1x10)),
    h4x11.trans (h3x11.trans (h2x11.trans h1x11)), h4x12.trans (h3x12.trans (h2x12.trans h1x12)),
    h4f0.trans (h3f0.trans (h2f0.trans h1f0)), h4f1.trans (h3f1.trans (h2f1.trans h1f1)),
    h4f2.trans (h3f2.trans (h2f2.trans h1f2)), h4f3.trans (h3f3.trans (h2f3.trans h1f3)),
    fun a ha => ?_⟩
  · change (s1.mem _).toNat + 2 ^ 32 * limbs32Val [s1.getR .x6, s1.getR .x7, s1.getR .x26,
      s1.getR .x5] = _ at heq1
    change (s2.mem _).toNat + 2 ^ 32 * limbs32Val [s2.getR .x7, s2.getR .x26, s2.getR .x5,
      s2.getR .x6] = _ at heq2
    change (s3.mem _).toNat + 2 ^ 32 * limbs32Val [s3.getR .x26, s3.getR .x5, s3.getR .x6,
      s3.getR .x7] = _ at heq3
    change (s4.mem _).toNat + 2 ^ 32 * limbs32Val [s4.getR .x5, s4.getR .x6, s4.getR .x7,
      s4.getR .x26] = _ at heq4
    rw [he1, hs_e1] at heq1
    rw [he2, hs_e2, h1x8, h1x9, h1x3, h1x4,
      h1m _ (by rw [he1]; exact hne _ _ (by omega) (by omega) (by omega))] at heq2
    rw [he3, hs_e3, h2x8, h1x8, h2x9, h1x9, h2x3, h1x3, h2x4, h1x4,
      h2m _ (by rw [he2]; exact hne _ _ (by omega) (by omega) (by omega)),
      h1m _ (by rw [he1]; exact hne _ _ (by omega) (by omega) (by omega))] at heq3
    rw [he4, hs_e4, h3x8, h2x8, h1x8, h3x9, h2x9, h1x9, h3x3, h2x3, h1x3, h3x4, h2x4, h1x4,
      h3m _ (by rw [he3]; exact hne _ _ (by omega) (by omega) (by omega)),
      h2m _ (by rw [he2]; exact hne _ _ (by omega) (by omega) (by omega)),
      h1m _ (by rw [he1]; exact hne _ _ (by omega) (by omega) (by omega))] at heq4
    have ho0 : s4.mem (BitVec.ofNat 10 dstW) = s1.mem (BitVec.ofNat 10 dstW) := by
      rw [h4m _ (by rw [he4]; exact hne _ _ (by omega) (by omega) (by omega)),
        h3m _ (by rw [he3]; exact hne _ _ (by omega) (by omega) (by omega)),
        h2m _ (by rw [he2]; exact hne _ _ (by omega) (by omega) (by omega))]
    have ho1 : s4.mem (BitVec.ofNat 10 (dstW + 1)) = s2.mem (BitVec.ofNat 10 (dstW + 1)) := by
      rw [h4m _ (by rw [he4]; exact hne _ _ (by omega) (by omega) (by omega)),
        h3m _ (by rw [he3]; exact hne _ _ (by omega) (by omega) (by omega))]
    have ho2 : s4.mem (BitVec.ofNat 10 (dstW + 2)) = s3.mem (BitVec.ofNat 10 (dstW + 2)) := by
      rw [h4m _ (by rw [he4]; exact hne _ _ (by omega) (by omega) (by omega))]
    change limbs32Val [s4.mem (BitVec.ofNat 10 dstW), s4.mem (BitVec.ofNat 10 (dstW + 1)),
      s4.mem (BitVec.ofNat 10 (dstW + 2)), s4.mem (BitVec.ofNat 10 (dstW + 3))] +
      2 ^ 128 * limbs32Val [s4.getR .x5, s4.getR .x6, s4.getR .x7, s4.getR .x26] = _
    rw [ho0, ho1, ho2]
    dsimp only [limbs32Val]
    exact limbs4_p1_chain (B := 2 ^ 32) heq1 heq2 heq3 heq4
  · have hneA : ∀ k : Nat, k < 4 → a ≠ BitVec.ofNat 10 (dstW + k) := fun k hk he => by
      subst he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 2 ^ 10)] at ha
      omega
    rw [h4m a (by rw [he4]; exact hneA 3 (by decide)),
      h3m a (by rw [he3]; exact hneA 2 (by decide)),
      h2m a (by rw [he2]; exact hneA 1 (by decide)),
      h1m a (by rw [he1]; exact hneA 0 (by decide))]

/-- Phase 2 (`p2Q1Ops`): computes `q1 = T >> 252` into `160..191(sp)` (words `996..1003`). -/
theorem execOpsPure_p2Q1 (fs : FastState) (hsp : fs.getR .x2 = 0x00000ef0#32)
    (hT : limbs32Val ((List.range 12).map (fun i => fs.mem (BitVec.ofNat 10 (956 + i))) ++
        [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26]) < 2 ^ 508) :
    let fs' := execOpsPure p2Q1Ops fs
    opsReady ed25519_4core_scalar_s.imageBytes p2Q1Ops fs ∧
    limbs32Val ((List.range 8).map fun i => fs'.mem (BitVec.ofNat 10 (996 + i))) =
      limbs32Val ((List.range 12).map (fun i => fs.mem (BitVec.ofNat 10 (956 + i))) ++
        [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26]) / 2 ^ 252 ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a.toNat < 996 ∨ 1004 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  -- 5-op `q1MemStepOps` and 4-op `q1RegStepOps` local helpers
  have hMemStep : ∀ (idx : Nat) (s : FastState), idx < 4 → s.getR .x2 = 0x00000ef0#32 →
      let s' := execOpsPure (q1MemStepOps idx) s
      opsReady ed25519_4core_scalar_s.imageBytes (q1MemStepOps idx) s ∧
      s'.mem (BitVec.ofNat 10 (996 + idx)) =
        (s.mem (BitVec.ofNat 10 (964 + idx)) <<< 4) ||| s.getR .x8 ∧
      s'.getR .x8 = s.mem (BitVec.ofNat 10 (964 + idx)) >>> 28 ∧
      (∀ r : SReg, r ≠ .x8 → r ≠ .x13 → r ≠ .x14 → s'.getR r = s.getR r) ∧
      (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (996 + idx) → s'.mem a = s.mem a) ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
    intro idx s hidx hsp'
    have h1 := stack_addr_eq (8 + idx) (by omega)
    have h2 := stack_addr_eq (40 + idx) (by omega)
    have hok1 := stack_addr_ok (8 + idx) (by omega)
    have hok2 := stack_addr_ok (40 + idx) (by omega)
    dsimp only [q1MemStepOps, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [show 32 + 4 * idx = 4 * (8 + idx) by omega,
      show 160 + 4 * idx = 4 * (40 + idx) by omega,
      getR_setR_same _ .x8 _ (by decide), getR_setR_same _ .x13 _ (by decide),
      getR_setR_same _ .x14 _ (by decide), getR_writeMem,
      getR_setR_ne _ .x13 .x8 _ (by decide), getR_setR_ne _ .x14 .x8 _ (by decide),
      getR_setR_ne _ .x13 .x2 _ (by decide), getR_setR_ne _ .x14 .x2 _ (by decide),
      getR_setR_ne _ .x14 .x13 _ (by decide),
      hsp', h1, h2, show 956 + (8 + idx) = 964 + idx by omega,
      show 956 + (40 + idx) = 996 + idx by omega,
      mem_setR, mem_writeMem_same, f0_setR, f1_setR, f2_setR, f3_setR,
      f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem]
    refine ⟨⟨⟨hok1.2.1, hok1.2.2⟩, trivial, trivial, hok2, trivial, trivial⟩,
      trivial, trivial, ?_, ?_, trivial, trivial, trivial, trivial⟩
    · intro r h8 h13 h14
      simp only [getR_setR_ne _ .x8 r _ h8.symm, getR_writeMem,
        getR_setR_ne _ .x14 r _ h14.symm, getR_setR_ne _ .x13 r _ h13.symm]
    · intro a ha; rw [mem_writeMem_ne _ _ _ _ ha]; simp only [mem_setR]
  have hRegStep : ∀ (k : Nat) (reg : SReg) (s : FastState), k < 4 →
      reg ≠ .x8 → reg ≠ .x14 → s.getR .x2 = 0x00000ef0#32 →
      let s' := execOpsPure (q1RegStepOps (176 + 4 * k) reg) s
      opsReady ed25519_4core_scalar_s.imageBytes (q1RegStepOps (176 + 4 * k) reg) s ∧
      s'.mem (BitVec.ofNat 10 (1000 + k)) = (s.getR reg <<< 4) ||| s.getR .x8 ∧
      s'.getR .x8 = s.getR reg >>> 28 ∧
      (∀ r : SReg, r ≠ .x8 → r ≠ .x14 → s'.getR r = s.getR r) ∧
      (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (1000 + k) → s'.mem a = s.mem a) ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
    intro k reg s hk h8 h14 hsp'
    have h2 := stack_addr_eq (44 + k) (by omega)
    have hok2 := stack_addr_ok (44 + k) (by omega)
    dsimp only [q1RegStepOps, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [show 176 + 4 * k = 4 * (44 + k) by omega,
      getR_setR_same _ .x8 _ (by decide), getR_setR_same _ .x14 _ (by decide), getR_writeMem,
      getR_setR_ne _ .x14 .x8 _ (by decide), getR_setR_ne _ .x14 .x2 _ (by decide),
      getR_setR_ne _ .x14 reg _ h14.symm, hsp', h2, show 956 + (44 + k) = 1000 + k by omega,
      mem_setR, mem_writeMem_same, f0_setR, f1_setR, f2_setR, f3_setR,
      f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem]
    refine ⟨⟨trivial, trivial, hok2, trivial, trivial⟩, trivial, trivial, ?_, ?_,
      trivial, trivial, trivial, trivial⟩
    · intro r hr8 hr14
      simp only [getR_setR_ne _ .x8 r _ hr8.symm, getR_writeMem, getR_setR_ne _ .x14 r _ hr14.symm]
    · intro a ha; rw [mem_writeMem_ne _ _ _ _ ha]; simp only [mem_setR]
  dsimp only [p2Q1Ops]
  simp only [execOpsPure_append, opsReady_append]
  let s0 := execOpsPure [.lw .x15 .x2 28#32, .srli .x8 .x15 28] fs
  let s1 := execOpsPure (q1MemStepOps 0) s0
  let s2 := execOpsPure (q1MemStepOps 1) s1
  let s3 := execOpsPure (q1MemStepOps 2) s2
  let s4 := execOpsPure (q1MemStepOps 3) s3
  let s5 := execOpsPure (q1RegStepOps 176 .x5) s4
  let s6 := execOpsPure (q1RegStepOps 180 .x6) s5
  let s7 := execOpsPure (q1RegStepOps 184 .x7) s6
  let s8 := execOpsPure [.slli .x14 .x26 4, .or_ .x14 .x14 .x8, .sw .x14 .x2 188#32] s7
  have h0R : opsReady ed25519_4core_scalar_s.imageBytes [.lw .x15 .x2 28#32,
    .srli .x8 .x15 28] fs := by
    simp only [opsReady, fastOpReady, hsp]; decide
  have h0_x8 : s0.getR .x8 = fs.mem (BitVec.ofNat 10 963) >>> 28 := by
    dsimp only [s0, execOpsPure, execOpPure]
    rw [getR_setR_same _ .x8 _ (by decide), getR_setR_same _ .x15 _ (by decide), hsp]; rfl
  have h0_keep : ∀ r, r ≠ .x8 → r ≠ .x15 → s0.getR r = fs.getR r := fun r h8 h15 => by
    dsimp only [s0, execOpsPure, execOpPure]
    rw [getR_setR_ne _ .x8 r _ h8.symm, getR_setR_ne _ .x15 r _ h15.symm]
  have h0_mem : s0.mem = fs.mem := by
    dsimp only [s0, execOpsPure, execOpPure]; rw [mem_setR, mem_setR]
  have ⟨hr1, hm1s, h1x8, hk1, hm1o, h1f0, h1f1, h1f2, h1f3⟩ :=
    hMemStep 0 s0 (by decide) ((h0_keep .x2 (by decide) (by decide)).trans hsp)
  have h1sp : s1.getR .x2 = 0x00000ef0#32 :=
    (hk1 .x2 (by decide) (by decide)
    (by decide)).trans ((h0_keep .x2 (by decide) (by decide)).trans hsp)
  have ⟨hr2, hm2s, h2x8, hk2, hm2o, h2f0, h2f1, h2f2, h2f3⟩ := hMemStep 1 s1 (by decide) h1sp
  have h2sp : s2.getR .x2 = 0x00000ef0#32 :=
    (hk2 .x2 (by decide) (by decide) (by decide)).trans h1sp
  have ⟨hr3, hm3s, h3x8, hk3, hm3o, h3f0, h3f1, h3f2, h3f3⟩ := hMemStep 2 s2 (by decide) h2sp
  have h3sp : s3.getR .x2 = 0x00000ef0#32 :=
    (hk3 .x2 (by decide) (by decide) (by decide)).trans h2sp
  have ⟨hr4, hm4s, h4x8, hk4, hm4o, h4f0, h4f1, h4f2, h4f3⟩ := hMemStep 3 s3 (by decide) h3sp
  have h4sp : s4.getR .x2 = 0x00000ef0#32 :=
    (hk4 .x2 (by decide) (by decide) (by decide)).trans h3sp
  have ⟨hr5, hm5s, h5x8, hk5, hm5o, h5f0, h5f1, h5f2, h5f3⟩ :=
    hRegStep 0 .x5 s4 (by decide) (by decide) (by decide) h4sp
  have h5sp : s5.getR .x2 = 0x00000ef0#32 := (hk5 .x2 (by decide) (by decide)).trans h4sp
  have ⟨hr6, hm6s, h6x8, hk6, hm6o, h6f0, h6f1, h6f2, h6f3⟩ :=
    hRegStep 1 .x6 s5 (by decide) (by decide) (by decide) h5sp
  have h6sp : s6.getR .x2 = 0x00000ef0#32 := (hk6 .x2 (by decide) (by decide)).trans h5sp
  have ⟨hr7, hm7s, h7x8, hk7, hm7o, h7f0, h7f1, h7f2, h7f3⟩ :=
    hRegStep 2 .x7 s6 (by decide) (by decide) (by decide) h6sp
  have h7sp : s7.getR .x2 = 0x00000ef0#32 := (hk7 .x2 (by decide) (by decide)).trans h6sp
  have hLast3 : ∀ s : FastState, s.getR .x2 = 0x00000ef0#32 →
      let s' := execOpsPure [.slli .x14 .x26 4, .or_ .x14 .x14 .x8, .sw .x14 .x2 188#32] s
      opsReady ed25519_4core_scalar_s.imageBytes [.slli .x14 .x26 4, .or_ .x14 .x14 .x8,
        .sw .x14 .x2 188#32] s ∧
      s'.getR .x2 = 0x00000ef0#32 ∧
      s'.mem (BitVec.ofNat 10 1003) = (s.getR .x26 <<< 4) ||| s.getR .x8 ∧
      (∀ a, a ≠ BitVec.ofNat 10 1003 → s'.mem a = s.mem a) ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
    intro s hs2
    dsimp only [execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_writeMem, getR_setR_same _ .x14 _ (by decide),
      getR_setR_ne _ .x14 .x2 _ (by decide), getR_setR_ne _ .x14 .x8 _ (by decide), hs2,
      show (0x00000ef0#32 + 188#32).extractLsb' 2 10 = BitVec.ofNat 10 1003 from rfl,
      mem_writeMem_same, f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem,
      f0_setR, f1_setR, f2_setR, f3_setR]
    refine ⟨⟨trivial, trivial, by decide, trivial⟩, trivial, trivial, fun a ha => ?_,
      trivial, trivial, trivial, trivial⟩
    rw [mem_writeMem_ne _ _ _ _ ha, mem_setR, mem_setR]
  have ⟨h8R, h8sp, h8ms, h8mo, h8f0_, h8f1_, h8f2_, h8f3_⟩ := hLast3 s7 h7sp
  have h8f0 : s8.f0 = fs.f0 :=
    h8f0_.trans (h7f0.trans (h6f0.trans (h5f0.trans (h4f0.trans (h3f0.trans (h2f0.trans
      (h1f0.trans ((f0_setR _ _ _).trans (f0_setR _ _ _)))))))))
  have h8f1 : s8.f1 = fs.f1 :=
    h8f1_.trans (h7f1.trans (h6f1.trans (h5f1.trans (h4f1.trans (h3f1.trans (h2f1.trans
      (h1f1.trans ((f1_setR _ _ _).trans (f1_setR _ _ _)))))))))
  have h8f2 : s8.f2 = fs.f2 :=
    h8f2_.trans (h7f2.trans (h6f2.trans (h5f2.trans (h4f2.trans (h3f2.trans (h2f2.trans
      (h1f2.trans ((f2_setR _ _ _).trans (f2_setR _ _ _)))))))))
  have h8f3 : s8.f3 = fs.f3 :=
    h8f3_.trans (h7f3.trans (h6f3.trans (h5f3.trans (h4f3.trans (h3f3.trans (h2f3.trans
      (h1f3.trans ((f3_setR _ _ _).trans (f3_setR _ _ _)))))))))
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0R, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩, h8R⟩, ?_, h8sp,
    h8f0, h8f1, h8f2, h8f3, fun a ha => ?_⟩
  · -- Collect the 8 output words & apply `limbs8_shr252_exact`
    have hq0 : s8.mem (BitVec.ofNat 10 996) =
      (fs.mem (BitVec.ofNat 10 964) <<< 4) ||| (fs.mem (BitVec.ofNat 10 963) >>> 28) := by
      rw [h8mo _ (by decide), hm7o _ (by decide), hm6o _ (by decide), hm5o _ (by decide),
        hm4o _ (by decide), hm3o _ (by decide), hm2o _ (by decide), hm1s, h0_mem, h0_x8]
    have hq1 : s8.mem (BitVec.ofNat 10 997) =
      (fs.mem (BitVec.ofNat 10 965) <<< 4) ||| (fs.mem (BitVec.ofNat 10 964) >>> 28) := by
      rw [h8mo _ (by decide), hm7o _ (by decide), hm6o _ (by decide), hm5o _ (by decide),
        hm4o _ (by decide), hm3o _ (by decide), hm2s, hm1o _ (by decide), h1x8, h0_mem]
    have hq2 : s8.mem (BitVec.ofNat 10 998) =
      (fs.mem (BitVec.ofNat 10 966) <<< 4) ||| (fs.mem (BitVec.ofNat 10 965) >>> 28) := by
      rw [h8mo _ (by decide), hm7o _ (by decide), hm6o _ (by decide), hm5o _ (by decide),
        hm4o _ (by decide), hm3s, hm2o _ (by decide), hm1o _ (by decide), h2x8, hm1o _ (by decide),
          h0_mem]
    have hq3 : s8.mem (BitVec.ofNat 10 999) =
      (fs.mem (BitVec.ofNat 10 967) <<< 4) ||| (fs.mem (BitVec.ofNat 10 966) >>> 28) := by
      rw [h8mo _ (by decide), hm7o _ (by decide), hm6o _ (by decide), hm5o _ (by decide),
        hm4s, hm3o _ (by decide), hm2o _ (by decide), hm1o _ (by decide), h3x8,
        hm2o _ (by decide), hm1o _ (by decide), h0_mem]
    have h4x5 : s4.getR .x5 = fs.getR .x5 :=
      (hk4 .x5 (by decide) (by decide)
        (by decide)).trans ((hk3 .x5 (by decide) (by decide) (by decide)).trans
      ((hk2 .x5 (by decide) (by decide)
        (by decide)).trans ((hk1 .x5 (by decide) (by decide) (by decide)).trans
      (h0_keep .x5 (by decide) (by decide)))))
    have h5x6 : s5.getR .x6 = fs.getR .x6 :=
      (hk5 .x6 (by decide) (by decide)).trans ((hk4 .x6 (by decide) (by decide) (by decide)).trans
      ((hk3 .x6 (by decide) (by decide)
        (by decide)).trans ((hk2 .x6 (by decide) (by decide) (by decide)).trans
      ((hk1 .x6 (by decide) (by decide) (by decide)).trans (h0_keep .x6 (by decide) (by decide))))))
    have h6x7 : s6.getR .x7 = fs.getR .x7 :=
      (hk6 .x7 (by decide) (by decide)).trans ((hk5 .x7 (by decide) (by decide)).trans
      ((hk4 .x7 (by decide) (by decide)
        (by decide)).trans ((hk3 .x7 (by decide) (by decide) (by decide)).trans
      ((hk2 .x7 (by decide) (by decide)
        (by decide)).trans ((hk1 .x7 (by decide) (by decide) (by decide)).trans
      (h0_keep .x7 (by decide) (by decide)))))))
    have h7x26 : s7.getR .x26 = fs.getR .x26 :=
      (hk7 .x26 (by decide) (by decide)).trans ((hk6 .x26 (by decide) (by decide)).trans
      ((hk5 .x26 (by decide)
        (by decide)).trans ((hk4 .x26 (by decide) (by decide) (by decide)).trans
      ((hk3 .x26 (by decide) (by decide)
        (by decide)).trans ((hk2 .x26 (by decide) (by decide) (by decide)).trans
      ((hk1 .x26 (by decide) (by decide) (by decide)).trans (h0_keep .x26 (by decide)
        (by decide))))))))
    have hq4 : s8.mem (BitVec.ofNat 10 1000) =
      (fs.getR .x5 <<< 4) ||| (fs.mem (BitVec.ofNat 10 967) >>> 28) := by
      rw [h8mo _ (by decide), hm7o _ (by decide), hm6o _ (by decide), hm5s, h4x5, h4x8,
        hm3o _ (by decide), hm2o _ (by decide), hm1o _ (by decide), h0_mem]
    have hq5 : s8.mem (BitVec.ofNat 10 1001) = (fs.getR .x6 <<< 4) ||| (fs.getR .x5 >>> 28) := by
      rw [h8mo _ (by decide), hm7o _ (by decide), hm6s, h5x6, h5x8, h4x5]
    have hq6 : s8.mem (BitVec.ofNat 10 1002) = (fs.getR .x7 <<< 4) ||| (fs.getR .x6 >>> 28) := by
      rw [h8mo _ (by decide), hm7s, h6x7, h6x8, h5x6]
    have hq7 : s8.mem (BitVec.ofNat 10 1003) = (fs.getR .x26 <<< 4) ||| (fs.getR .x7 >>> 28) := by
      rw [h8ms, h7x26, h7x8, h6x7]
    have ht15 : (fs.getR .x26).toNat < 2 ^ 28 := by
      have hsp15 := limbs32Val_append
        ((List.range 12).map (fun i =>
          fs.mem (BitVec.ofNat 10 (956 + i))) ++ [fs.getR .x5, fs.getR .x6, fs.getR .x7])
        [fs.getR .x26]
      have hlen15 : ((List.range 12).map (fun i => fs.mem (BitVec.ofNat 10 (956 + i))) ++
          [fs.getR .x5, fs.getR .x6, fs.getR .x7]).length = 15 := by simp
      have hassoc : ((List.range 12).map (fun i => fs.mem (BitVec.ofNat 10 (956 + i))) ++
          [fs.getR .x5, fs.getR .x6, fs.getR .x7]) ++ [fs.getR .x26] =
          (List.range 12).map (fun i => fs.mem (BitVec.ofNat 10 (956 + i))) ++
          [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26] := by simp
      rw [hassoc, hlen15] at hsp15
      dsimp only [limbs32Val] at hsp15
      have h28 : 2 ^ (32 * 15) * 2 ^ 28 = 2 ^ 508 := by
        have hsum : 32 * 15 + 28 = 508 := rfl
        rw [← hsum, Nat.pow_add]
      have hle : 2 ^ (32 * 15) * (fs.getR .x26).toNat < 2 ^ (32 * 15) * 2 ^ 28 := by
        have h1 : 2 ^ (32 * 15) * (fs.getR .x26).toNat ≤
            limbs32Val ((List.range 12).map (fun i => fs.mem (BitVec.ofNat 10 (956 + i))) ++
              [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26]) := by
          rw [hsp15]; exact Nat.le_add_left _ _
        rw [h28]; exact Nat.lt_of_le_of_lt h1 hT
      exact Nat.lt_of_mul_lt_mul_left hle
    change limbs32Val [s8.mem (BitVec.ofNat 10 996), s8.mem (BitVec.ofNat 10 997),
      s8.mem (BitVec.ofNat 10 998), s8.mem (BitVec.ofNat 10 999),
      s8.mem (BitVec.ofNat 10 1000), s8.mem (BitVec.ofNat 10 1001),
      s8.mem (BitVec.ofNat 10 1002), s8.mem (BitVec.ofNat 10 1003)] = _
    exact limbs8_shr252_exact
      (fs.mem (BitVec.ofNat 10 956)) (fs.mem (BitVec.ofNat 10 957))
      (fs.mem (BitVec.ofNat 10 958)) (fs.mem (BitVec.ofNat 10 959))
      (fs.mem (BitVec.ofNat 10 960)) (fs.mem (BitVec.ofNat 10 961))
      (fs.mem (BitVec.ofNat 10 962)) (fs.mem (BitVec.ofNat 10 963))
      (fs.mem (BitVec.ofNat 10 964)) (fs.mem (BitVec.ofNat 10 965))
      (fs.mem (BitVec.ofNat 10 966)) (fs.mem (BitVec.ofNat 10 967))
      (fs.getR .x5) (fs.getR .x6) (fs.getR .x7) (fs.getR .x26)
      _ _ _ _ _ _ _ _ ht15
      (by rw [hq0]; exact bv32_shl4_or_shr28 _ _) (by rw [hq1]; exact bv32_shl4_or_shr28 _ _)
      (by rw [hq2]; exact bv32_shl4_or_shr28 _ _) (by rw [hq3]; exact bv32_shl4_or_shr28 _ _)
      (by rw [hq4]; exact bv32_shl4_or_shr28 _ _) (by rw [hq5]; exact bv32_shl4_or_shr28 _ _)
      (by rw [hq6]; exact bv32_shl4_or_shr28 _ _) (by rw [hq7]; exact bv32_shl4_or_shr28 _ _)
  · have hne : ∀ k : Nat, k < 8 → a ≠ BitVec.ofNat 10 (996 + k) := fun k hk he => by
      subst he; simp only [BitVec.toNat_ofNat] at ha; omega
    rw [h8mo a (hne 7 (by decide)), hm7o a (hne 6 (by decide)), hm6o a (hne 5 (by decide)),
      hm5o a (hne 4 (by decide)), hm4o a (hne 3 (by decide)), hm3o a (hne 2 (by decide)),
      hm2o a (hne 1 (by decide)), hm1o a (hne 0 (by decide)), h0_mem]

/-! ## 3. Phases 1/3 Setup, Sparse Barrett Quotient (`qLo`/`qHi`), `q*L`, `T-P`, Epilogue -/

theorem execOpsPure_p1aSet (fs : FastState) (hsp : fs.getR .x2 = 0x00000ef0#32) :
    let fs' := execOpsPure p1aSetOps fs
    opsReady ed25519_4core_scalar_s.imageBytes p1aSetOps fs ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.getR .x8 = fs.mem (BitVec.ofNat 10 996) ∧ fs'.getR .x9 = fs.mem (BitVec.ofNat 10 997) ∧
    fs'.getR .x3 = fs.mem (BitVec.ofNat 10 998) ∧ fs'.getR .x4 = fs.mem (BitVec.ofNat 10 999) ∧
    fs'.getR .x5 = 0#32 ∧ fs'.getR .x6 = 0#32 ∧ fs'.getR .x7 = 0#32 ∧ fs'.getR .x26 = 0#32 ∧
    fs'.getR .x10 = 0x00000ef0#32 ∧ fs'.getR .x12 = 0x00000fb0#32 ∧ fs'.getR .x11 = 0x00000fd0#32 ∧
    fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  dsimp only [p1aSetOps, execOpsPure, execOpPure, opsReady, fastOpReady]
  simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, getR_x0, hsp, mem_setR,
    f0_setR, f1_setR, f2_setR, f3_setR]
  refine ⟨by decide, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    trivial, trivial, trivial, trivial, trivial⟩

theorem execOpsPure_p1bSet (fs : FastState)
    (hsp : fs.getR .x2 = 0x00000ef0#32) (ha0 : fs.getR .x10 = 0x00000f10#32) :
    let fs' := execOpsPure p1bSetOps fs
    opsReady ed25519_4core_scalar_s.imageBytes p1bSetOps fs ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.getR .x8 = fs.mem (BitVec.ofNat 10 1000) ∧ fs'.getR .x9 = fs.mem (BitVec.ofNat 10 1001) ∧
    fs'.getR .x3 = fs.mem (BitVec.ofNat 10 1002) ∧ fs'.getR .x4 = fs.mem (BitVec.ofNat 10 1003) ∧
    fs'.getR .x5 = 0#32 ∧ fs'.getR .x6 = 0#32 ∧ fs'.getR .x7 = 0#32 ∧ fs'.getR .x26 = 0#32 ∧
    fs'.getR .x10 = 0x00000f00#32 ∧ fs'.getR .x12 = 0x00000fb0#32 ∧ fs'.getR .x11 = 0x00000fd0#32 ∧
    fs'.mem (BitVec.ofNat 10 964) = fs.getR .x5 ∧ fs'.mem (BitVec.ofNat 10 965) = fs.getR .x6 ∧
    fs'.mem (BitVec.ofNat 10 966) = fs.getR .x7 ∧ fs'.mem (BitVec.ofNat 10 967) = fs.getR .x26 ∧
    (∀ a : BitVec 10, a.toNat < 964 ∨ 968 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hspSplit : p1bSetOps =
      [.sw .x5 .x10 0#32, .sw .x6 .x10 4#32, .sw .x7 .x10 8#32, .sw .x26 .x10 12#32] ++
      [.lw .x8 .x2 176#32, .lw .x9 .x2 180#32, .lw .x3 .x2 184#32, .lw .x4 .x2 188#32,
       .addi .x5 .x0 0#32, .addi .x6 .x0 0#32, .addi .x7 .x0 0#32, .addi .x26 .x0 0#32,
       .addi .x10 .x2 16#32, .addi .x12 .x2 192#32, .addi .x11 .x12 32#32] := rfl
  rw [hspSplit, execOpsPure_append, opsReady_append]
  have hSw : ∀ s : FastState, s.getR .x10 = 0x00000f10#32 →
      let s' :=
        execOpsPure [.sw .x5 .x10 0#32, .sw .x6 .x10 4#32, .sw .x7 .x10 8#32, .sw .x26 .x10 12#32] s
      opsReady ed25519_4core_scalar_s.imageBytes
        [.sw .x5 .x10 0#32, .sw .x6 .x10 4#32, .sw .x7 .x10 8#32, .sw .x26 .x10 12#32] s ∧
      (∀ r, s'.getR r = s.getR r) ∧
      s'.mem (BitVec.ofNat 10 964) = s.getR .x5 ∧ s'.mem (BitVec.ofNat 10 965) = s.getR .x6 ∧
      s'.mem (BitVec.ofNat 10 966) = s.getR .x7 ∧ s'.mem (BitVec.ofNat 10 967) = s.getR .x26 ∧
      (∀ a : BitVec 10, a.toNat < 964 ∨ 968 ≤ a.toNat → s'.mem a = s.mem a) ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
    intro s hsa
    dsimp only [execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_writeMem, hsa, mem_writeMem_ite,
      show (0x00000f10#32 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 964 from rfl,
      show (0x00000f10#32 + 4#32).extractLsb' 2 10 = BitVec.ofNat 10 965 from rfl,
      show (0x00000f10#32 + 8#32).extractLsb' 2 10 = BitVec.ofNat 10 966 from rfl,
      show (0x00000f10#32 + 12#32).extractLsb' 2 10 = BitVec.ofNat 10 967 from rfl,
      f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem]
    refine ⟨by decide, fun _ => trivial, rfl, rfl, rfl, rfl, fun a ha => ?_,
      trivial, trivial, trivial, trivial⟩
    have hne : ∀ k : Nat, 964 ≤ k → k < 968 → a ≠ BitVec.ofNat 10 k := fun k h1 h2 he => by
      subst he; simp only [BitVec.toNat_ofNat] at ha; omega
    simp only [hne 967 (by decide) (by decide), hne 966 (by decide) (by decide),
      hne 965 (by decide) (by decide), hne 964 (by decide) (by decide), ↓reduceIte]
  have hLd : ∀ s : FastState, s.getR .x2 = 0x00000ef0#32 →
      let s' := execOpsPure
        [.lw .x8 .x2 176#32, .lw .x9 .x2 180#32, .lw .x3 .x2 184#32, .lw .x4 .x2 188#32,
         .addi .x5 .x0 0#32, .addi .x6 .x0 0#32, .addi .x7 .x0 0#32, .addi .x26 .x0 0#32,
         .addi .x10 .x2 16#32, .addi .x12 .x2 192#32, .addi .x11 .x12 32#32] s
      opsReady ed25519_4core_scalar_s.imageBytes
        [.lw .x8 .x2 176#32, .lw .x9 .x2 180#32, .lw .x3 .x2 184#32, .lw .x4 .x2 188#32,
         .addi .x5 .x0 0#32, .addi .x6 .x0 0#32, .addi .x7 .x0 0#32, .addi .x26 .x0 0#32,
         .addi .x10 .x2 16#32, .addi .x12 .x2 192#32, .addi .x11 .x12 32#32] s ∧
      s'.getR .x2 = 0x00000ef0#32 ∧
      s'.getR .x8 = s.mem (BitVec.ofNat 10 1000) ∧ s'.getR .x9 = s.mem (BitVec.ofNat 10 1001) ∧
      s'.getR .x3 = s.mem (BitVec.ofNat 10 1002) ∧ s'.getR .x4 = s.mem (BitVec.ofNat 10 1003) ∧
      s'.getR .x5 = 0#32 ∧ s'.getR .x6 = 0#32 ∧ s'.getR .x7 = 0#32 ∧ s'.getR .x26 = 0#32 ∧
      s'.getR .x10 = 0x00000f00#32 ∧ s'.getR .x12 = 0x00000fb0#32 ∧ s'.getR .x11 = 0x00000fd0#32 ∧
      s'.mem = s.mem ∧ s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
    intro s hspS
    dsimp only [execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, getR_x0, hspS, mem_setR,
      f0_setR, f1_setR, f2_setR, f3_setR]
    refine ⟨by decide, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      trivial, trivial, trivial, trivial, trivial⟩
  let sm :=
    execOpsPure [.sw .x5 .x10 0#32, .sw .x6 .x10 4#32, .sw .x7 .x10 8#32, .sw .x26 .x10 12#32] fs
  have ⟨hr1, hk1, hm4, hm5, hm6, hm7, hmo, hf10, hf11, hf12, hf13⟩ := hSw fs ha0
  have ⟨hr2, h2sp, h2x8, h2x9, h2x3, h2x4, h2x5, h2x6, h2x7, h2x26, h2x10, h2x12, h2x11,
    hm2, hf20, hf21, hf22, hf23⟩ := hLd sm ((hk1 .x2).trans hsp)
  refine ⟨⟨hr1, hr2⟩, h2sp,
    h2x8.trans (hmo _ (by decide)), h2x9.trans (hmo _ (by decide)),
    h2x3.trans (hmo _ (by decide)), h2x4.trans (hmo _ (by decide)),
    h2x5, h2x6, h2x7, h2x26, h2x10, h2x12, h2x11,
    (congrFun hm2 _).trans hm4, (congrFun hm2 _).trans hm5,
    (congrFun hm2 _).trans hm6, (congrFun hm2 _).trans hm7,
    fun a ha => (congrFun hm2 a).trans (hmo a ha),
    hf20.trans hf10, hf21.trans hf11, hf22.trans hf12, hf23.trans hf13⟩

theorem execOpsPure_p3Set (fs : FastState) (hsp : fs.getR .x2 = 0x00000ef0#32) :
    let fs' := execOpsPure p3SetOps fs
    opsReady ed25519_4core_scalar_s.imageBytes p3SetOps fs ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.getR .x8 = fs.mem (BitVec.ofNat 10 945) ∧ fs'.getR .x9 = fs.mem (BitVec.ofNat 10 946) ∧
    fs'.getR .x3 = fs.mem (BitVec.ofNat 10 947) ∧ fs'.getR .x4 = fs.mem (BitVec.ofNat 10 948) ∧
    fs'.getR .x5 = 0#32 ∧ fs'.getR .x6 = 0#32 ∧ fs'.getR .x7 = 0#32 ∧ fs'.getR .x26 = 0#32 ∧
    fs'.getR .x10 = 0x00000f30#32 ∧ fs'.getR .x12 = 0x00000f90#32 ∧ fs'.getR .x11 = 0x00000fb0#32 ∧
    fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  dsimp only [p3SetOps, execOpsPure, execOpPure, opsReady, fastOpReady]
  simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, getR_x0, hsp, mem_setR,
    f0_setR, f1_setR, f2_setR, f3_setR]
  refine ⟨by decide, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    trivial, trivial, trivial, trivial, trivial⟩

theorem execOpsPure_p3Store (fs : FastState) (ha0 : fs.getR .x10 = 0x00000f50#32) :
    let fs' := execOpsPure p3StoreOps fs
    opsReady ed25519_4core_scalar_s.imageBytes p3StoreOps fs ∧
    (∀ r, fs'.getR r = fs.getR r) ∧
    fs'.mem (BitVec.ofNat 10 980) = fs.getR .x5 ∧ fs'.mem (BitVec.ofNat 10 981) = fs.getR .x6 ∧
    fs'.mem (BitVec.ofNat 10 982) = fs.getR .x7 ∧ fs'.mem (BitVec.ofNat 10 983) = fs.getR .x26 ∧
    (∀ a : BitVec 10, a.toNat < 980 ∨ 984 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  dsimp only [p3StoreOps, execOpsPure, execOpPure, opsReady, fastOpReady]
  simp only [getR_writeMem, ha0, mem_writeMem_ite,
    show (0x00000f50#32 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 980 from rfl,
    show (0x00000f50#32 + 4#32).extractLsb' 2 10 = BitVec.ofNat 10 981 from rfl,
    show (0x00000f50#32 + 8#32).extractLsb' 2 10 = BitVec.ofNat 10 982 from rfl,
    show (0x00000f50#32 + 12#32).extractLsb' 2 10 = BitVec.ofNat 10 983 from rfl,
    f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem]
  refine ⟨by decide, fun _ => trivial, rfl, rfl, rfl, rfl, fun a ha => ?_,
    trivial, trivial, trivial, trivial⟩
  have hne : ∀ k : Nat, 980 ≤ k → k < 984 → a ≠ BitVec.ofNat 10 k := fun k h1 h2 he => by
    subst he; simp only [BitVec.toNat_ofNat] at ha; omega
  simp only [hne 983 (by decide) (by decide), hne 982 (by decide) (by decide),
    hne 981 (by decide) (by decide), hne 980 (by decide) (by decide), ↓reduceIte]

/-- Phase 3b-low (`qLoOps`): computes exact 1-bit borrow `t0 ∈ {0, 1}` of
`M[4..7] - (q1[0..3] << 1)` and leaves `a4 = q1[3]`. -/
theorem execOpsPure_qLo (fs : FastState) (hsp : fs.getR .x2 = 0x00000ef0#32) :
    let fs' := execOpsPure qLoOps fs
    let m47 := [fs.mem (BitVec.ofNat 10 976), fs.mem (BitVec.ofNat 10 977),
                fs.mem (BitVec.ofNat 10 978), fs.mem (BitVec.ofNat 10 979)]
    let q03 := [fs.mem (BitVec.ofNat 10 996), fs.mem (BitVec.ofNat 10 997),
                fs.mem (BitVec.ofNat 10 998), fs.mem (BitVec.ofNat 10 999)]
    opsReady ed25519_4core_scalar_s.imageBytes qLoOps fs ∧
    (fs'.getR .x5 = 0#32 ∨ fs'.getR .x5 = 1#32) ∧
    (∃ rem : Nat, rem < 2 ^ 128 ∧
      rem + (limbs32Val q03 * 2) % 2 ^ 128 = limbs32Val m47 + (fs'.getR .x5).toNat * 2 ^ 128) ∧
    fs'.getR .x14 = fs.mem (BitVec.ofNat 10 999) ∧
    fs'.getR .x2 = 0x00000ef0#32 ∧
    fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hStep : ∀ (idx : Nat) (s : FastState), idx = 1 ∨ idx = 2 ∨ idx = 3 →
      s.getR .x2 = 0x00000ef0#32 → (s.getR .x5 = 0#32 ∨ s.getR .x5 = 1#32) →
      let s' := execOpsPure (qLoStepOps idx) s
      let sub := (s.mem (BitVec.ofNat 10 (996 + idx)) <<< 1) ||| (s.getR .x14 >>> 31)
      let x := s.mem (BitVec.ofNat 10 (976 + idx))
      opsReady ed25519_4core_scalar_s.imageBytes (qLoStepOps idx) s ∧
      (s'.getR .x5 = 0#32 ∨ s'.getR .x5 = 1#32) ∧
      ((x - sub - s.getR .x5).toNat + sub.toNat + (s.getR .x5).toNat =
        x.toNat + (s'.getR .x5).toNat * 2 ^ 32) ∧
      s'.getR .x14 = s.mem (BitVec.ofNat 10 (996 + idx)) ∧
      s'.getR .x2 = 0x00000ef0#32 ∧
      s'.mem = s.mem ∧ s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
    intro idx s hidx hspS hb
    have hIdxLt : idx < 4 := by rcases hidx with rfl | rfl | rfl <;> decide
    have haM : (0x00000ef0#32 + BitVec.ofNat 32 (80 + 4 * idx)).extractLsb' 2 10 =
        BitVec.ofNat 10 (976 + idx) := by
      simpa only [show 80 + 4 * idx = 4 * (20 + idx) by omega,
        show 956 + (20 + idx) = 976 + idx by omega] using stack_addr_eq (20 + idx) (by omega)
    have haQ : (0x00000ef0#32 + BitVec.ofNat 32 (160 + 4 * idx)).extractLsb' 2 10 =
        BitVec.ofNat 10 (996 + idx) := by
      simpa only [show 160 + 4 * idx = 4 * (40 + idx) by omega,
        show 956 + (40 + idx) = 996 + idx by omega] using stack_addr_eq (40 + idx) (by omega)
    have hokM : (0x00000ef0#32 + BitVec.ofNat 32 (80 + 4 * idx)).toNat < 0x1000 ∧
        (0x00000ef0#32 + BitVec.ofNat 32 (80 + 4 * idx)).extractLsb' 0 2 = 0#2 := by
      have h := stack_addr_ok (20 + idx) (by omega)
      simpa only [show 4 * (20 + idx) = 80 + 4 * idx by omega] using And.intro h.2.1 h.2.2
    have hokQ : (0x00000ef0#32 + BitVec.ofNat 32 (160 + 4 * idx)).toNat < 0x1000 ∧
        (0x00000ef0#32 + BitVec.ofNat 32 (160 + 4 * idx)).extractLsb' 0 2 = 0#2 := by
      have h := stack_addr_ok (40 + idx) (by omega)
      simpa only [show 4 * (40 + idx) = 160 + 4 * idx by omega] using And.intro h.2.1 h.2.2
    dsimp only [qLoStepOps, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, hspS, haM, haQ, BitVec.add_zero,
      mem_setR, f0_setR, f1_setR, f2_setR, f3_setR]
    refine ⟨⟨hokM, hokQ, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩,
      (bv32_sub2_borrow _ _ _ hb).1, (bv32_sub2_borrow _ _ _ hb).2,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [qLoOps]
  rw [execOpsPure_append, execOpsPure_append, execOpsPure_append,
    opsReady_append, opsReady_append, opsReady_append]
  let s0 :=
    execOpsPure [.lw .x13 .x2 80#32, .lw .x14 .x2 160#32, .slli .x15 .x14 1, .sltu .x5 .x13 .x15] fs
  let s1 := execOpsPure (qLoStepOps 1) s0
  let s2 := execOpsPure (qLoStepOps 2) s1
  let s3 := execOpsPure (qLoStepOps 3) s2
  have h0P : opsReady ed25519_4core_scalar_s.imageBytes
      [.lw .x13 .x2 80#32, .lw .x14 .x2 160#32, .slli .x15 .x14 1, .sltu .x5 .x13 .x15] fs ∧
      (s0.getR .x5 = 0#32 ∨ s0.getR .x5 = 1#32) ∧
      ((fs.mem (BitVec.ofNat 10 976) - (fs.mem (BitVec.ofNat 10 996) <<< 1)).toNat +
        (fs.mem (BitVec.ofNat 10 996) <<< 1).toNat =
        (fs.mem (BitVec.ofNat 10 976)).toNat + (s0.getR .x5).toNat * 2 ^ 32) ∧
      s0.getR .x14 = fs.mem (BitVec.ofNat 10 996) ∧ s0.getR .x2 = 0x00000ef0#32 ∧
      s0.mem = fs.mem ∧ s0.f0 = fs.f0 ∧ s0.f1 = fs.f1 ∧ s0.f2 = fs.f2 ∧ s0.f3 = fs.f3 := by
    dsimp only [s0, execOpsPure, execOpPure, opsReady, fastOpReady]
    simp only [getR_setR_ite, reduceCtorEq, ↓reduceIte, hsp,
      show (0x00000ef0#32 + 80#32).extractLsb' 2 10 = BitVec.ofNat 10 976 from rfl,
      show (0x00000ef0#32 + 160#32).extractLsb' 2 10 = BitVec.ofNat 10 996 from rfl,
      mem_setR, f0_setR, f1_setR, f2_setR, f3_setR]
    refine ⟨by decide, by split <;>
      simp, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    have h := bv32_sub_borrow (fs.mem (BitVec.ofNat 10 976)) (fs.mem (BitVec.ofNat 10 996) <<< 1)
    by_cases c : fs.mem (BitVec.ofNat 10 976) < fs.mem (BitVec.ofNat 10 996) <<< 1
    · simp only [c, ↓reduceIte, BitVec.toNat_ofNat] at h ⊢; omega
    · simp only [c, ↓reduceIte, BitVec.toNat_ofNat] at h ⊢; omega
  have ⟨hr0, hb0, heq0, h014, h0sp, h0m, h0f0, h0f1, h0f2, h0f3⟩ := h0P
  have ⟨hr1, hb1, heq1, h114, h1sp, h1m, h1f0, h1f1, h1f2, h1f3⟩ := hStep 1 s0 (.inl rfl) h0sp hb0
  have ⟨hr2, hb2, heq2, h214, h2sp, h2m, h2f0, h2f1, h2f2, h2f3⟩ :=
    hStep 2 s1 (.inr (.inl rfl)) h1sp hb1
  have ⟨hr3, hb3, heq3, h314, h3sp, h3m, h3f0, h3f1, h3f2, h3f3⟩ :=
    hStep 3 s2 (.inr (.inr rfl)) h2sp hb2
  refine ⟨⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩, hb3, ?_, h314.trans (by rw [h2m, h1m, h0m]), h3sp,
    h3m.trans (h2m.trans (h1m.trans h0m)),
    h3f0.trans (h2f0.trans (h1f0.trans h0f0)), h3f1.trans (h2f1.trans (h1f1.trans h0f1)),
    h3f2.trans (h2f2.trans (h1f2.trans h0f2)), h3f3.trans (h2f3.trans (h1f3.trans h0f3))⟩
  -- Assemble the 4-limb borrow chain on M[4..7] - (q1[0..3] << 1)
  change _ + _ + (s0.getR .x5).toNat = _ + (s1.getR .x5).toNat * 2 ^ 32 at heq1
  change _ + _ + (s1.getR .x5).toNat = _ + (s2.getR .x5).toNat * 2 ^ 32 at heq2
  change _ + _ + (s2.getR .x5).toNat = _ + (s3.getR .x5).toNat * 2 ^ 32 at heq3
  rw [h0m, h014] at heq1
  rw [h1m, h0m, h114, h0m] at heq2
  rw [h2m, h1m, h0m, h214, h1m, h0m] at heq3
  let q0 := fs.mem (BitVec.ofNat 10 996); let q1 := fs.mem (BitVec.ofNat 10 997)
  let q2 := fs.mem (BitVec.ofNat 10 998); let q3 := fs.mem (BitVec.ofNat 10 999)
  let sub0 := q0 <<< 1; let sub1 := (q1 <<< 1) ||| (q0 >>> 31)
  let sub2 := (q2 <<< 1) ||| (q1 >>> 31); let sub3 := (q3 <<< 1) ||| (q2 >>> 31)
  have hch := limbs4_sub_chain (B := 2 ^ 32) heq0 heq1 heq2 heq3
  have hsubEq : limbs32Val [sub0, sub1, sub2, sub3] =
      (limbs32Val [q0, q1, q2, q3] * 2) % 2 ^ 128 := by
    have hs0 : sub0.toNat = (q0.toNat % 2 ^ 31) * 2 := by
      have h := bv32_shl1_or_shr31 0#32 q0
      have hz : ((q0 <<< 1) ||| (0#32 >>> 31)) = sub0 := by
        simp [sub0, show (0#32 : BitVec 32) >>> 31 = 0#32 from rfl]
      rw [hz, show (0#32 : BitVec 32).toNat / 2 ^ 31 = 0 from rfl, Nat.zero_add] at h
      exact h
    have hs1 := bv32_shl1_or_shr31 q0 q1
    have hs2 := bv32_shl1_or_shr31 q1 q2
    have hs3 := bv32_shl1_or_shr31 q2 q3
    have hlt := limbs32Val_lt [sub0, sub1, sub2, sub3]
    simp only [List.length_cons, List.length_nil] at hlt
    have hdm : ∀ x : BitVec 32, x.toNat = x.toNat % 2 ^ 31 + 2 ^ 31 * (x.toNat / 2 ^ 31) :=
      fun x => by
      have := Nat.div_add_mod x.toNat (2 ^ 31); omega
    have hfull : limbs32Val [q0, q1, q2, q3] * 2 =
        limbs32Val [sub0, sub1, sub2, sub3] + (q3.toNat / 2 ^ 31) * 2 ^ 128 := by
      dsimp only [limbs32Val]
      have d0 := hdm q0; have d1 := hdm q1; have d2 := hdm q2; have d3 := hdm q3
      change _ =
        sub0.toNat +
        2 ^ 32 * (sub1.toNat + 2 ^ 32 * (sub2.toNat + 2 ^ 32 * (sub3.toNat + 2 ^ 32 * 0))) + _
      rw [hs0, hs1, hs2, hs3]
      simp only [Nat.mul_zero, Nat.add_zero]
      -- Linear identity over q_i % 2^31 and q_i / 2^31
      have hmul : ∀ a b : Nat, (a + 2 ^ 31 * b) * 2 = a * 2 + 2 ^ 32 * b := fun a b => by omega
      have hlin : ∀ (a0 b0 a1 b1 a2 b2 a3 b3 : Nat),
          ((a0 + 2 ^ 31 * b0) + 2 ^ 32 * ((a1 + 2 ^ 31 * b1) + 2 ^ 32 *
            ((a2 + 2 ^ 31 * b2) + 2 ^ 32 * (a3 + 2 ^ 31 * b3)))) * 2 =
          (a0 * 2 + 2 ^ 32 * ((b0 + a1 * 2) + 2 ^ 32 * ((b1 + a2 * 2) + 2 ^ 32 * (b2 + a3 * 2)))) +
          b3 * 2 ^ 128 := fun a0 b0 a1 b1 a2 b2 a3 b3 => by
        simp only [Nat.add_mul, Nat.mul_add]
        have p0 : 2 ^ 31 * b0 * 2 = 2 ^ 32 * b0 := by omega
        have p1 : 2 ^ 32 * (2 ^ 31 * b1) * 2 = 2 ^ 32 * (2 ^ 32 * b1) := by
          rw [show (2 ^ 32 : Nat) = 2 ^ 31 * 2 by decide]; ac_rfl
        have p2 : 2 ^ 32 * (2 ^ 32 * (2 ^ 31 * b2)) * 2 = 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * b2)) := by
          rw [show (2 ^ 32 : Nat) = 2 ^ 31 * 2 by decide]; ac_rfl
        have p3 : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 31 * b3))) * 2 = b3 * 2 ^ 128 := by
          have : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 31 * 2))) = 2 ^ 128 := by
            rw [← Nat.pow_succ 2 31, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
          rw [← this]; ac_rfl
        have m1 : 2 ^ 32 * a1 * 2 = 2 ^ 32 * (a1 * 2) := by ac_rfl
        have m2 : 2 ^ 32 * (2 ^ 32 * a2) * 2 = 2 ^ 32 * (2 ^ 32 * (a2 * 2)) := by ac_rfl
        have m3 : 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * a3)) * 2 = 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (a3 * 2))) :=
          by ac_rfl
        rw [p0, p1, p2, p3, m1, m2, m3]; ac_rfl
      have hres :=
        hlin (q0.toNat % 2 ^ 31) (q0.toNat / 2 ^ 31) (q1.toNat % 2 ^ 31) (q1.toNat / 2 ^ 31)
        (q2.toNat % 2 ^ 31) (q2.toNat / 2 ^ 31) (q3.toNat % 2 ^ 31) (q3.toNat / 2 ^ 31)
      rw [← d0, ← d1, ← d2, ← d3] at hres
      exact hres
    rw [hfull, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  refine ⟨limbs32Val [fs.mem (BitVec.ofNat 10 976) - sub0,
      fs.mem (BitVec.ofNat 10 977) - sub1 - s0.getR .x5,
      fs.mem (BitVec.ofNat 10 978) - sub2 - s1.getR .x5,
      fs.mem (BitVec.ofNat 10 979) - sub3 - s2.getR .x5],
    by have := limbs32Val_lt [fs.mem (BitVec.ofNat 10 976) - sub0,
        fs.mem (BitVec.ofNat 10 977) - sub1 - s0.getR .x5,
        fs.mem (BitVec.ofNat 10 978) - sub2 - s1.getR .x5,
        fs.mem (BitVec.ofNat 10 979) - sub3 - s2.getR .x5]
       simpa only [List.length_cons, List.length_nil] using this, ?_⟩
  rw [← hsubEq]
  dsimp only [limbs32Val]
  exact hch


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
