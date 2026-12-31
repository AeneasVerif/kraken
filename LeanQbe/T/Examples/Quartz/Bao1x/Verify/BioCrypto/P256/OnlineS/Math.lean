/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Limb-Level Arithmetic Bridge for `p256_1core_online_s` (`OnlineS.Math`)

Pure mathematical theorems (zero Kraken TCB types, `<= std3`) connecting the exact 32-bit
operations of `p256_1core_online_s.S` to `P256FieldMath.onlineSBarrett` and NIST P-256 ECDSA
Phase-B `s = k⁻¹ · (z + r · d) mod n256`:
1. 4-limb sliding-window MAC (`p1_4x` / `p2_4x`) and 8×8 multiply-accumulate (`mul_8x8_mac`).
2. Sparse Barrett Steps 1–4: 16-mul `M = H[4..7] · muNLo4`, 12-column signed 64-bit accumulator
   computing exact `q = onlineSBarrettQ T` (with `c₁₁ = 0` for `T < n256 · 2^256`),
   `P_lo[0..8] ≡ q · n256Lo4 (mod 2^288)`, and fused 9-limb remainder `rem = T - q · n256`.
3. Branchless 9-limb conditional subtraction (`csub_N_9`) matching `P256FieldMath.csubN`,
   two-pass reduction to `T % n256`, and ECDSA Phase-B composition
   `k⁻¹ · ((z + r · d) mod n256) mod n256 = k⁻¹ · (z + r · d) mod n256`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Positional `evalWords32` Helpers & Constant Word Equalities -/

/-- Exact 4-limb value of `const_N_lo4` (`[0xfc632551, 0xf3b9cac2, 0xa7179e84, 0xbce6faad]`). -/
theorem evalWords32_constNLo4 :
    evalWords32 [0xfc632551#32, 0xf3b9cac2#32, 0xa7179e84#32, 0xbce6faad#32] = n256Lo4 := by
  decide

/-- Exact 4-limb value of `const_muN_lo4` (`[0xeedf9bfe, 0x012ffd85, 0xdf1a6c21, 0x43190552]`). -/
theorem evalWords32_constMuNLo4 :
    evalWords32 [0xeedf9bfe#32, 0x012ffd85#32, 0xdf1a6c21#32, 0x43190552#32] = muNLo4 := by
  decide

/-- Exact `n256` sparse decomposition `2^256 - 2^224 + 2^192 - 2^128 + n256Lo4`. -/
theorem n256_sparse_formula :
    (n256 : Int) = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 - 2 ^ 128 + (n256Lo4 : Int) := by
  decide

/-- Exact `n256` 8-limb decomposition matching `csub_N_9`. -/
theorem n256_8limbs_formula :
    n256 = evalWords32
      [0xfc632551#32, 0xf3b9cac2#32, 0xa7179e84#32, 0xbce6faad#32,
       0xffffffff#32, 0xffffffff#32, 0x00000000#32, 0xffffffff#32] := by
  decide

theorem evalWords32_split4 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] =
      evalWords32 [w0, w1, w2, w3] + 2 ^ 128 * evalWords32 [w4, w5, w6, w7] := by
  simpa using evalWords32_append [w0, w1, w2, w3] [w4, w5, w6, w7]

theorem evalWords32_4_lt (w0 w1 w2 w3 : BitVec 32) :
    evalWords32 [w0, w1, w2, w3] < 2 ^ 128 := by
  simpa using evalWords32_lt_pow [w0, w1, w2, w3]

theorem evalWords32_8_div_pow128 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] / 2 ^ 128 =
      evalWords32 [w4, w5, w6, w7] := by
  rw [evalWords32_split4]
  have hlo := evalWords32_4_lt w0 w1 w2 w3
  omega

theorem evalWords32_16_div_pow256 (lo hi : List (BitVec 32))
    (hlo : lo.length = 8) :
    evalWords32 (lo ++ hi) / 2 ^ 256 = evalWords32 hi := by
  rw [evalWords32_append, hlo]
  have hlt := evalWords32_8_lt hlo
  omega

/-! ## 2. 4-Limb Sliding-Window MAC (`p1_4x` / `p2_4x`) & 8×8 `mul_8x8_mac` Algebra -/

/-- One `P1_STEP` algebraic identity: combining 1 `WMAC0_R` + 3 `WMAC_R` equations. -/
theorem p1_step_alg {a0 a1 a2 a3 x w0 w1 w2 w3 o w1' w2' w3' w4' c1 c2 c3 : BitVec 32}
    (h0 : o.toNat + 2 ^ 32 * c1.toNat = w0.toNat + a0.toNat * x.toNat)
    (h1 : w1'.toNat + 2 ^ 32 * c2.toNat = w1.toNat + a1.toNat * x.toNat + c1.toNat)
    (h2 : w2'.toNat + 2 ^ 32 * c3.toNat = w2.toNat + a2.toNat * x.toNat + c2.toNat)
    (h3 : w3'.toNat + 2 ^ 32 * w4'.toNat = w3.toNat + a3.toNat * x.toNat + c3.toNat) :
    o.toNat + 2 ^ 32 * evalWords32 [w1', w2', w3', w4'] =
      evalWords32 [w0, w1, w2, w3] + evalWords32 [a0, a1, a2, a3] * x.toNat := by
  simp only [evalWords32_cons, evalWords32_nil]
  grind

/-- One `P2_STEP` algebraic identity: combining 4 `WMAC_R` equations with initial carry `t`. -/
theorem p2_step_alg {a0 a1 a2 a3 x t w0 w1 w2 w3 o w1' w2' w3' w4' c1 c2 c3 : BitVec 32}
    (h0 : o.toNat + 2 ^ 32 * c1.toNat = w0.toNat + a0.toNat * x.toNat + t.toNat)
    (h1 : w1'.toNat + 2 ^ 32 * c2.toNat = w1.toNat + a1.toNat * x.toNat + c1.toNat)
    (h2 : w2'.toNat + 2 ^ 32 * c3.toNat = w2.toNat + a2.toNat * x.toNat + c2.toNat)
    (h3 : w3'.toNat + 2 ^ 32 * w4'.toNat = w3.toNat + a3.toNat * x.toNat + c3.toNat) :
    o.toNat + 2 ^ 32 * evalWords32 [w1', w2', w3', w4'] =
      evalWords32 [w0, w1, w2, w3] + t.toNat + evalWords32 [a0, a1, a2, a3] * x.toNat := by
  simp only [evalWords32_cons, evalWords32_nil]
  grind

/-- Four chained `P1_STEP`s (`p1_4x`): `eval(o[0..3]) + 2^128 * eval(w') = eval(w) + A * B`. -/
theorem p1_4x_alg {A : Nat} {b0 b1 b2 b3 o0 o1 o2 o3 : BitVec 32}
    {W0 W1 W2 W3 W4 : Nat}
    (h0 : o0.toNat + 2 ^ 32 * W1 = W0 + A * b0.toNat)
    (h1 : o1.toNat + 2 ^ 32 * W2 = W1 + A * b1.toNat)
    (h2 : o2.toNat + 2 ^ 32 * W3 = W2 + A * b2.toNat)
    (h3 : o3.toNat + 2 ^ 32 * W4 = W3 + A * b3.toNat) :
    evalWords32 [o0, o1, o2, o3] + 2 ^ 128 * W4 =
      W0 + A * evalWords32 [b0, b1, b2, b3] := by
  simp only [evalWords32_cons, evalWords32_nil]
  grind

/-- Four chained `P2_STEP`s (`p2_4x`):
`eval(o[0..3]) + 2^128 * eval(w') = eval(w) + eval(t[0..3]) + A * B`. -/
theorem p2_4x_alg {A : Nat} {b0 b1 b2 b3 t0 t1 t2 t3 o0 o1 o2 o3 : BitVec 32}
    {W0 W1 W2 W3 W4 : Nat}
    (h0 : o0.toNat + 2 ^ 32 * W1 = W0 + t0.toNat + A * b0.toNat)
    (h1 : o1.toNat + 2 ^ 32 * W2 = W1 + t1.toNat + A * b1.toNat)
    (h2 : o2.toNat + 2 ^ 32 * W3 = W2 + t2.toNat + A * b2.toNat)
    (h3 : o3.toNat + 2 ^ 32 * W4 = W3 + t3.toNat + A * b3.toNat) :
    evalWords32 [o0, o1, o2, o3] + 2 ^ 128 * W4 =
      W0 + evalWords32 [t0, t1, t2, t3] + A * evalWords32 [b0, b1, b2, b3] := by
  simp only [evalWords32_cons, evalWords32_nil]
  grind

/-- Full `mul_8x8_mac` composition of Pass 1 (two `p1_4x` or `p2_4x` calls) and Pass 2 (two
`p2_4x` calls): `eval(T[0..15]) = Z + eval(a[0..7]) * eval(b[0..7])`. -/
theorem mul_8x8_mac_alg {alo ahi blo bhi z0 z1 p1_0 p1_1 p1_2 t1 t2 t3 : Nat}
    (hp1a : p1_0 + 2 ^ 128 * (p1_1 + 2 ^ 128 * p1_2) =
      (z0 + 2 ^ 128 * z1) + alo * (blo + 2 ^ 128 * bhi))
    (hp2 : t1 + 2 ^ 128 * (t2 + 2 ^ 128 * t3) =
      (p1_1 + 2 ^ 128 * p1_2) + ahi * (blo + 2 ^ 128 * bhi)) :
    p1_0 + 2 ^ 128 * (t1 + 2 ^ 128 * (t2 + 2 ^ 128 * t3)) =
      (z0 + 2 ^ 128 * z1) + (alo + 2 ^ 128 * ahi) * (blo + 2 ^ 128 * bhi) := by
  grind

/-! ## 3. Sparse Barrett Step 2 (`q = onlineSBarrettQ T`) & Step 3 (`P_lo mod 2^288`) -/

/-- For `T < n256 * 2^256`, the sparse Barrett numerator `S < 2^384`, so `onlineSBarrettQ T < 2^256`
and the 12-column signed accumulator has final carry `c₁₁ = 0`. -/
theorem onlineSBarrett_S_lt {T : Nat} (hT : T < n256 * 2 ^ 256) :
    let H := T / 2 ^ 256
    let M := (H / 2 ^ 128) * muNLo4
    H * (2 ^ 128 + 2 ^ 96 - 2 ^ 32 - 1) + M < 2 ^ 384 := by
  dsimp only
  have hH : T / 2 ^ 256 < n256 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 256)).mpr hT
  have hHhi : T / 2 ^ 256 / 2 ^ 128 ≤ (n256 - 1) / 2 ^ 128 := Nat.div_le_div_right (by omega)
  have h1 : (T / 2 ^ 256) * (2 ^ 128 + 2 ^ 96 - 2 ^ 32 - 1) ≤
      (n256 - 1) * (2 ^ 128 + 2 ^ 96 - 2 ^ 32 - 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (T / 2 ^ 256 / 2 ^ 128) * muNLo4 ≤ ((n256 - 1) / 2 ^ 128) * muNLo4 :=
    Nat.mul_le_mul_right _ hHhi
  have h384 : (2 ^ 384 : Nat) = 2 ^ 128 * 2 ^ 256 := by rw [← Nat.pow_add]
  have hmax : (n256 - 1) * (2 ^ 128 + 2 ^ 96 - 2 ^ 32 - 1) +
      ((n256 - 1) / 2 ^ 128) * muNLo4 < 2 ^ 128 * 2 ^ 256 := by decide
  rw [h384]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add h1 h2) hmax

private theorem int_eq_sub {a b c : Int} (h : a + b = c) : a = c - b := by omega

private theorem step4_tel (B cin u0 u1 u2 u3 c0 c1 c2 c3 t0 t1 t2 t3 : Int)
    (h0 : u0 + B * c0 = cin + t0) (h1 : u1 + B * c1 = c0 + t1)
    (h2 : u2 + B * c2 = c1 + t2) (h3 : u3 + B * c3 = c2 + t3) :
    u0 + B * (u1 + B * (u2 + B * u3)) + B ^ 4 * c3 =
      cin + (t0 + B * (t1 + B * (t2 + B * t3))) := by
  rw [int_eq_sub h0, int_eq_sub h1, int_eq_sub h2, int_eq_sub h3]
  clear h0 h1 h2 h3
  grobner

private theorem barrett_step2_poly (B : Int)
    (h0 h1 h2 h3 h4 h5 h6 h7 m0 m1 m2 m3 m4 m5 m6 m7
     u0 u1 u2 u3 q0 q1 q2 q3 q4 q5 q6 q7
     c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Int)
    (hk0  : u0 + B * c0  = m0 - h0)
    (hk1  : u1 + B * c1  = c0 + m1 - h1 - h0)
    (hk2  : u2 + B * c2  = c1 + m2 - h2 - h1)
    (hk3  : u3 + B * c3  = c2 + m3 - h3 - h2 + h0)
    (hk4  : q0 + B * c4  = c3 + m4 + h0 + h1 - h4 - h3)
    (hk5  : q1 + B * c5  = c4 + m5 + h1 + h2 - h5 - h4)
    (hk6  : q2 + B * c6  = c5 + m6 + h2 + h3 - h6 - h5)
    (hk7  : q3 + B * c7  = c6 + m7 + h3 + h4 - h7 - h6)
    (hk8  : q4 + B * c8  = c7 + h4 + h5 - h7)
    (hk9  : q5 + B * c9  = c8 + h5 + h6)
    (hk10 : q6 + B * c10 = c9 + h6 + h7)
    (hk11 : q7 + B * c11 = c10 + h7) :
    (u0 + B * (u1 + B * (u2 + B * u3))) +
      B ^ 4 * (q0 + B * (q1 + B * (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7))))))) +
      B ^ 12 * c11 =
      (h0 + B * (h1 + B * (h2 + B * (h3 + B * (h4 + B * (h5 + B * (h6 + B * h7))))))) *
        (B ^ 4 + B ^ 3 - B - 1) +
      (m0 + B * (m1 + B * (m2 + B * (m3 + B * (m4 + B * (m5 + B * (m6 + B * m7))))))) := by
  have g0 := step4_tel B 0 u0 u1 u2 u3 c0 c1 c2 c3
    (m0 - h0) (m1 - h1 - h0) (m2 - h2 - h1) (m3 - h3 - h2 + h0)
    (by omega) (by omega) (by omega) (by omega)
  have g1 := step4_tel B c3 q0 q1 q2 q3 c4 c5 c6 c7
    (m4 + h0 + h1 - h4 - h3) (m5 + h1 + h2 - h5 - h4)
    (m6 + h2 + h3 - h6 - h5) (m7 + h3 + h4 - h7 - h6)
    (by omega) (by omega) (by omega) (by omega)
  have g2 := step4_tel B c7 q4 q5 q6 q7 c8 c9 c10 c11
    (h4 + h5 - h7) (h5 + h6) (h6 + h7) h7
    (by omega) (by omega) (by omega) (by omega)
  have hQsplit : q0 + B * (q1 + B * (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7)))))) =
      (q0 + B * (q1 + B * (q2 + B * q3))) + B ^ 4 * (q4 + B * (q5 + B * (q6 + B * q7))) := by
    clear hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10 hk11 g0 g1 g2
    grobner
  have hL : (u0 + B * (u1 + B * (u2 + B * u3))) +
      B ^ 4 * (q0 + B * (q1 + B * (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7))))))) +
      B ^ 12 * c11 =
      ((u0 + B * (u1 + B * (u2 + B * u3))) + B ^ 4 * c3) +
      B ^ 4 * ((q0 + B * (q1 + B * (q2 + B * q3))) + B ^ 4 * c7 - c3) +
      B ^ 8 * ((q4 + B * (q5 + B * (q6 + B * q7))) + B ^ 4 * c11 - c7) := by
    rw [hQsplit]
    generalize u0 + B * (u1 + B * (u2 + B * u3)) = U
    generalize q0 + B * (q1 + B * (q2 + B * q3)) = Q0
    generalize q4 + B * (q5 + B * (q6 + B * q7)) = Q1
    clear hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10 hk11 g0 g1 g2 hQsplit
    grobner
  rw [hL, g0, g1, g2]
  clear hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10 hk11 g0 g1 g2 hQsplit hL
  have e0 : 0 + (m0 - h0 + B * (m1 - h1 - h0 + B * (m2 - h2 - h1 + B * (m3 - h3 - h2 + h0)))) =
      (m0 + B * (m1 + B * (m2 + B * m3))) +
      (-h0 + B * (-h1 - h0 + B * (-h2 - h1 + B * (-h3 - h2 + h0)))) := by grind
  have e1 : c3 + (m4 + h0 + h1 - h4 - h3 + B * (m5 + h1 + h2 - h5 - h4 +
      B * (m6 + h2 + h3 - h6 - h5 + B * (m7 + h3 + h4 - h7 - h6)))) - c3 =
      (m4 + B * (m5 + B * (m6 + B * m7))) +
      (h0 + h1 - h4 - h3 + B * (h1 + h2 - h5 - h4 +
        B * (h2 + h3 - h6 - h5 + B * (h3 + h4 - h7 - h6)))) := by
    grind
  have e2 : c7 + (h4 + h5 - h7 + B * (h5 + h6 + B * (h6 + h7 + B * h7))) - c7 =
      (h4 + h5 - h7 + B * (h5 + h6 + B * (h6 + h7 + B * h7))) := by grind
  have hHsplit : h0 + B * (h1 + B * (h2 + B * (h3 + B * (h4 + B * (h5 + B * (h6 + B * h7)))))) =
      (h0 + B * (h1 + B * (h2 + B * h3))) + B ^ 4 * (h4 + B * (h5 + B * (h6 + B * h7))) := by
    clear e0 e1 e2; grind
  have hMsplit : m0 + B * (m1 + B * (m2 + B * (m3 + B * (m4 + B * (m5 + B * (m6 + B * m7)))))) =
      (m0 + B * (m1 + B * (m2 + B * m3))) + B ^ 4 * (m4 + B * (m5 + B * (m6 + B * m7))) := by
    clear e0 e1 e2 hHsplit; grind
  rw [e0, e1, e2, hHsplit, hMsplit]
  clear e0 e1 e2 hHsplit hMsplit
  generalize m0 + B * (m1 + B * (m2 + B * m3)) = M0
  generalize m4 + B * (m5 + B * (m6 + B * m7)) = M1
  have hHlo : (-h0 + B * (-h1 - h0 + B * (-h2 - h1 + B * (-h3 - h2 + h0)))) +
      B ^ 4 * (h0 + h1 - h3 + B * (h1 + h2 + B * (h2 + h3 + B * h3))) =
      (h0 + B * (h1 + B * (h2 + B * h3))) * (B ^ 4 + B ^ 3 - B - 1) := by grind
  have hHhi : B ^ 4 * (-h4 + B * (-h5 - h4 + B * (-h6 - h5 + B * (h4 - h7 - h6)))) +
      B ^ 8 * (h4 + h5 - h7 + B * (h5 + h6 + B * (h6 + h7 + B * h7))) =
      B ^ 4 * (h4 + B * (h5 + B * (h6 + B * h7))) * (B ^ 4 + B ^ 3 - B - 1) := by
    have h4eq : (-h4 + B * (-h5 - h4 + B * (-h6 - h5 + B * (h4 - h7 - h6)))) +
        B ^ 4 * (h4 + h5 - h7 + B * (h5 + h6 + B * (h6 + h7 + B * h7))) =
        (h4 + B * (h5 + B * (h6 + B * h7))) * (B ^ 4 + B ^ 3 - B - 1) := by
      clear hHlo; grind
    calc B ^ 4 * (-h4 + B * (-h5 - h4 + B * (-h6 - h5 + B * (h4 - h7 - h6)))) +
          B ^ 8 * (h4 + h5 - h7 + B * (h5 + h6 + B * (h6 + h7 + B * h7)))
        = B ^ 4 * ((-h4 + B * (-h5 - h4 + B * (-h6 - h5 + B * (h4 - h7 - h6)))) +
            B ^ 4 * (h4 + h5 - h7 + B * (h5 + h6 + B * (h6 + h7 + B * h7)))) := by
          clear hHlo h4eq; grobner
      _ = B ^ 4 * ((h4 + B * (h5 + B * (h6 + B * h7))) * (B ^ 4 + B ^ 3 - B - 1)) := by rw [h4eq]
      _ = B ^ 4 * (h4 + B * (h5 + B * (h6 + B * h7))) * (B ^ 4 + B ^ 3 - B - 1) := by
          clear hHlo h4eq; grobner
  have hMid : h0 + h1 - h4 - h3 +
      B * (h1 + h2 - h5 - h4 + B * (h2 + h3 - h6 - h5 + B * (h3 + h4 - h7 - h6))) =
      (h0 + h1 - h3 + B * (h1 + h2 + B * (h2 + h3 + B * h3))) +
      (-h4 + B * (-h5 - h4 + B * (-h6 - h5 + B * (h4 - h7 - h6)))) := by
    clear hHlo hHhi; grind
  rw [hMid]
  clear hMid
  grind

/-- Exact 12-column Barrett quotient identity (`barrett_mod_n` Step 2):
given the 12 column equations `u_k + 2^32 * c_k = c_{k-1} + term_k` (`k = 0..11`), the stored
words `q[0..7] = u[4..11]` satisfy `evalWords32 q = onlineSBarrettQ T` whenever
`T < n256 * 2^256`. -/
theorem barrett_step2_q_alg {T : Nat} (hT : T < n256 * 2 ^ 256)
    {h0 h1 h2 h3 h4 h5 h6 h7 m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 32}
    {u0 u1 u2 u3 q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 32}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Int}
    (hH : evalWords32 [h0, h1, h2, h3, h4, h5, h6, h7] = T / 2 ^ 256)
    (hM : evalWords32 [m0, m1, m2, m3, m4, m5, m6, m7] = (T / 2 ^ 256 / 2 ^ 128) * muNLo4)
    (hk0  : (u0.toNat : Int) + 2 ^ 32 * c0  = (m0.toNat : Int) - h0.toNat)
    (hk1  : (u1.toNat : Int) + 2 ^ 32 * c1  = c0 + m1.toNat - h1.toNat - h0.toNat)
    (hk2  : (u2.toNat : Int) + 2 ^ 32 * c2  = c1 + m2.toNat - h2.toNat - h1.toNat)
    (hk3  : (u3.toNat : Int) + 2 ^ 32 * c3  = c2 + m3.toNat - h3.toNat - h2.toNat + h0.toNat)
    (hk4 : (q0.toNat : Int) + 2 ^ 32 * c4 =
      c3 + m4.toNat + h0.toNat + h1.toNat - h4.toNat - h3.toNat)
    (hk5 : (q1.toNat : Int) + 2 ^ 32 * c5 =
      c4 + m5.toNat + h1.toNat + h2.toNat - h5.toNat - h4.toNat)
    (hk6 : (q2.toNat : Int) + 2 ^ 32 * c6 =
      c5 + m6.toNat + h2.toNat + h3.toNat - h6.toNat - h5.toNat)
    (hk7 : (q3.toNat : Int) + 2 ^ 32 * c7 =
      c6 + m7.toNat + h3.toNat + h4.toNat - h7.toNat - h6.toNat)
    (hk8  : (q4.toNat : Int) + 2 ^ 32 * c8  = c7 + h4.toNat + h5.toNat - h7.toNat)
    (hk9  : (q5.toNat : Int) + 2 ^ 32 * c9  = c8 + h5.toNat + h6.toNat)
    (hk10 : (q6.toNat : Int) + 2 ^ 32 * c10 = c9 + h6.toNat + h7.toNat)
    (hk11 : (q7.toNat : Int) + 2 ^ 32 * c11 = c10 + h7.toNat) :
    evalWords32 [q0, q1, q2, q3, q4, q5, q6, q7] = onlineSBarrettQ T := by
  have hSlt := onlineSBarrett_S_lt hT
  have hUlo : evalWords32 [u0, u1, u2, u3] < 2 ^ 128 := evalWords32_4_lt u0 u1 u2 u3
  have hQlt : evalWords32 [q0, q1, q2, q3, q4, q5, q6, q7] < 2 ^ 256 :=
    evalWords32_8_lt rfl
  have hPoly := barrett_step2_poly (2 ^ 32 : Int)
    h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat h5.toNat h6.toNat h7.toNat
    m0.toNat m1.toNat m2.toNat m3.toNat m4.toNat m5.toNat m6.toNat m7.toNat
    u0.toNat u1.toNat u2.toNat u3.toNat
    q0.toNat q1.toNat q2.toNat q3.toNat q4.toNat q5.toNat q6.toNat q7.toNat
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
    hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10 hk11
  have hSum : (evalWords32 [u0, u1, u2, u3] : Int) +
      2 ^ 128 * (evalWords32 [q0, q1, q2, q3, q4, q5, q6, q7] : Int) +
      2 ^ 384 * c11 =
      ((T / 2 ^ 256) * (2 ^ 128 + 2 ^ 96 - 2 ^ 32 - 1) +
        (T / 2 ^ 256 / 2 ^ 128) * muNLo4 : Nat) := by
    have hHz : (evalWords32 [h0, h1, h2, h3, h4, h5, h6, h7] : Int) = (T / 2 ^ 256 : Nat) :=
      congrArg Int.ofNat hH
    have hMz : (evalWords32 [m0, m1, m2, m3, m4, m5, m6, m7] : Int) =
        ((T / 2 ^ 256 / 2 ^ 128) * muNLo4 : Nat) := congrArg Int.ofNat hM
    have hCoeff : ((2 ^ 128 + 2 ^ 96 - 2 ^ 32 - 1 : Nat) : Int) =
        (2 ^ 32 : Int) ^ 4 + (2 ^ 32 : Int) ^ 3 - (2 ^ 32 : Int) - 1 := by decide
    have hP4 : (2 ^ 32 : Int) ^ 4 = (2 ^ 128 : Int) := by decide
    have hP12 : (2 ^ 32 : Int) ^ 12 = (2 ^ 384 : Int) := by
      rw [← Int.pow_mul]
    simp only [Int.natCast_add, Int.natCast_mul, ← hHz, ← hMz, hCoeff]
    simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
      Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    simpa [hP4, hP12] using hPoly
  clear hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10 hk11 hPoly hH hM hT
  have h256_128 : (2 ^ 384 : Int) = 2 ^ 128 * 2 ^ 256 := by
    rw [← Int.pow_add]
  have hc11 : c11 = 0 := by
    have hlo0 : (0 : Int) ≤ evalWords32 [u0, u1, u2, u3] +
        2 ^ 128 * evalWords32 [q0, q1, q2, q3, q4, q5, q6, q7] := by omega
    have hhi0 : (evalWords32 [u0, u1, u2, u3] : Int) +
        2 ^ 128 * (evalWords32 [q0, q1, q2, q3, q4, q5, q6, q7] : Int) < 2 ^ 384 := by
      rw [h256_128]
      have h1 : evalWords32 [u0, u1, u2, u3] < 2 ^ 128 := hUlo
      have h2 : evalWords32 [q0, q1, q2, q3, q4, q5, q6, q7] < 2 ^ 256 := hQlt
      omega
    have hS0 : (0 : Int) ≤ ((T / 2 ^ 256) * (2 ^ 128 + 2 ^ 96 - 2 ^ 32 - 1) +
        (T / 2 ^ 256 / 2 ^ 128) * muNLo4 : Nat) := Int.natCast_nonneg _
    have hS1 : (((T / 2 ^ 256) * (2 ^ 128 + 2 ^ 96 - 2 ^ 32 - 1) +
        (T / 2 ^ 256 / 2 ^ 128) * muNLo4 : Nat) : Int) < 2 ^ 384 :=
      Int.ofNat_lt.mpr hSlt
    generalize (evalWords32 [u0, u1, u2, u3] : Int) +
        2 ^ 128 * (evalWords32 [q0, q1, q2, q3, q4, q5, q6, q7] : Int) = A at hSum hlo0 hhi0
    generalize (((T / 2 ^ 256) * (2 ^ 128 + 2 ^ 96 - 2 ^ 32 - 1) +
        (T / 2 ^ 256 / 2 ^ 128) * muNLo4 : Nat) : Int) = S at hSum hS0 hS1
    generalize (2 ^ 384 : Int) = M at hSum hhi0 hS1
    by_cases hpos : 0 < c11
    · have : M ≤ M * c11 := by
        calc M = M * 1 := (Int.mul_one M).symm
          _ ≤ M * c11 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · by_cases hneg : c11 < 0
      · have : M * c11 ≤ -M := by
          calc M * c11 ≤ M * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            _ = -M := by omega
        omega
      · omega
  rw [hc11, Int.mul_zero, Int.add_zero] at hSum
  have hNat : evalWords32 [u0, u1, u2, u3] +
      2 ^ 128 * evalWords32 [q0, q1, q2, q3, q4, q5, q6, q7] =
      (T / 2 ^ 256) * (2 ^ 128 + 2 ^ 96 - 2 ^ 32 - 1) + (T / 2 ^ 256 / 2 ^ 128) * muNLo4 := by
    exact Int.ofNat.inj (by simpa using hSum)
  unfold onlineSBarrettQ
  dsimp only
  omega

private theorem barrett_step3_poly (B : Int)
    (n0 n1 n2 n3 q0 q1 q2 q3 q4 q5 q6 q7 p0 p1 p2 p3 p4 p5 p6 p7 p8
     w0 w1 w2 w3 w1_4 w2_4 w3_4 w4_4 w2_5 w3_5 w4_5 w3_6 w4_6 k5 k6 k8 : Int)
    (hp03 : (p0 + B * (p1 + B * (p2 + B * p3))) +
      B ^ 4 * (w0 + B * (w1 + B * (w2 + B * w3))) =
      (n0 + B * (n1 + B * (n2 + B * n3))) * (q0 + B * (q1 + B * (q2 + B * q3))))
    (hj4 : p4 + B * (w1_4 + B * (w2_4 + B * (w3_4 + B * w4_4))) =
      (w0 + B * (w1 + B * (w2 + B * w3))) + (n0 + B * (n1 + B * (n2 + B * n3))) * q4)
    (hj5 : p5 + B * (w2_5 + B * (w3_5 + B * (w4_5 + B * k5))) =
      (w1_4 + B * (w2_4 + B * (w3_4 + B * w4_4))) + (n0 + B * (n1 + B * (n2 + B * n3))) * q5)
    (hj6 : p6 + B * (w3_6 + B * (w4_6 + B * k6)) =
      (w2_5 + B * (w3_5 + B * w4_5)) + (n0 + B * (n1 + B * n2)) * q6)
    (hj7 : p7 + B * (p8 + B * k8) =
      (w3_6 + B * w4_6) + (n0 + B * n1) * q7) :
    (p0 + B * (p1 + B * (p2 + B * (p3 + B * (p4 + B * (p5 + B * (p6 + B * (p7 + B * p8)))))))) +
      B ^ 9 * (k5 + k6 + k8 + (n3 * q6 + n2 * q7 + B * (n3 * q7))) =
      (q0 + B * (q1 + B * (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7))))))) *
      (n0 + B * (n1 + B * (n2 + B * n3))) := by
  have h03 : p0 + B * (p1 + B * (p2 + B * p3)) =
      (n0 + B * (n1 + B * (n2 + B * n3))) * (q0 + B * (q1 + B * (q2 + B * q3))) -
      B ^ 4 * (w0 + B * (w1 + B * (w2 + B * w3))) := int_eq_sub hp03
  have h45 : p4 + B * (p5 + B * (w2_5 + B * (w3_5 + B * (w4_5 + B * k5)))) =
      (w0 + B * (w1 + B * (w2 + B * w3))) +
      (n0 + B * (n1 + B * (n2 + B * n3))) * (q4 + B * q5) := by
    rw [int_eq_sub hj4, int_eq_sub hj5]; clear hp03 h03 hj4 hj5 hj6 hj7; grind
  have h67 : p6 + B * (p7 + B * (p8 + B * (k6 + k8))) =
      (w2_5 + B * (w3_5 + B * w4_5)) + (n0 + B * (n1 + B * n2)) * q6 +
      B * ((n0 + B * n1) * q7) := by
    rw [int_eq_sub hj6, int_eq_sub hj7]; clear hp03 h03 hj4 hj5 hj6 hj7 h45; grind
  clear hj4 hj5 hj6 hj7
  have hN : n0 + B * (n1 + B * (n2 + B * n3)) = (n0 + B * (n1 + B * n2)) + B ^ 3 * n3 := by
    clear hp03 h03 h45 h67; grind
  have hN2 : n0 + B * (n1 + B * (n2 + B * n3)) = (n0 + B * n1) + B ^ 2 * (n2 + B * n3) := by
    clear hp03 h03 h45 h67 hN; grind
  have hL : (p0 + B * (p1 + B * (p2 + B * (p3 + B * (p4 + B * (p5 +
      B * (p6 + B * (p7 + B * p8)))))))) +
      B ^ 9 * (k5 + k6 + k8 + (n3 * q6 + n2 * q7 + B * (n3 * q7))) =
      (p0 + B * (p1 + B * (p2 + B * p3))) +
      B ^ 4 * (p4 + B * (p5 + B * (w2_5 + B * (w3_5 + B * (w4_5 + B * k5))))) +
      B ^ 6 * ((p6 + B * (p7 + B * (p8 + B * (k6 + k8)))) - (w2_5 + B * (w3_5 + B * w4_5))) +
      B ^ 9 * (n3 * q6 + n2 * q7 + B * (n3 * q7)) := by
    clear hp03 h03 h45 h67 hN hN2
    have hPsp : p0 + B * (p1 + B * (p2 + B * (p3 + B * (p4 + B * (p5 +
        B * (p6 + B * (p7 + B * p8))))))) =
        (p0 + B * (p1 + B * (p2 + B * p3))) +
        B ^ 4 * (p4 + B * (p5 + B * (p6 + B * (p7 + B * p8)))) := by grobner
    rw [hPsp]
    clear hPsp
    generalize p0 + B * (p1 + B * (p2 + B * p3)) = P03
    generalize n3 * q6 + n2 * q7 + B * (n3 * q7) = Tail
    grobner
  rw [hL, h03, h45, h67]
  clear hp03 h03 h45 h67 hL
  have hQsplit : q0 + B * (q1 + B * (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7)))))) =
      (q0 + B * (q1 + B * (q2 + B * q3))) + B ^ 4 * (q4 + B * q5) +
      B ^ 6 * q6 + B ^ 7 * q7 := by clear hN hN2; grind
  rw [hQsplit]
  clear hQsplit
  generalize q0 + B * (q1 + B * (q2 + B * q3)) = Q03
  generalize w0 + B * (w1 + B * (w2 + B * w3)) = W03
  generalize w2_5 + B * (w3_5 + B * w4_5) = W25
  clear hN hN2
  grobner

/-- Exact modular identity for `barrett_mod_n` Step 3 (`P_lo[0..8] ≡ q * n256Lo4 (mod 2^288)`):
combines `p1_4x` (`j = 0..3`), `P1_STEP` (`j = 4`), and the 3 truncated high-limb steps
(`j = 5, 6, 7`). -/
theorem barrett_step3_plo_alg {n0 n1 n2 n3 q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 32}
    {p0 p1 p2 p3 p4 p5 p6 p7 p8 : BitVec 32}
    {w0 w1 w2 w3 w1_4 w2_4 w3_4 w4_4 w2_5 w3_5 w4_5 w3_6 w4_6 : BitVec 32}
    {c5a c5b c5c c6a c6b c7a : BitVec 32}
    (hp03 : evalWords32 [p0, p1, p2, p3] + 2 ^ 128 * evalWords32 [w0, w1, w2, w3] =
      evalWords32 [n0, n1, n2, n3] * evalWords32 [q0, q1, q2, q3])
    (hj4 : p4.toNat + 2 ^ 32 * evalWords32 [w1_4, w2_4, w3_4, w4_4] =
      evalWords32 [w0, w1, w2, w3] + evalWords32 [n0, n1, n2, n3] * q4.toNat)
    (hj5a : p5.toNat + 2 ^ 32 * c5a.toNat = w1_4.toNat + n0.toNat * q5.toNat)
    (hj5b : w2_5.toNat + 2 ^ 32 * c5b.toNat = w2_4.toNat + n1.toNat * q5.toNat + c5a.toNat)
    (hj5c : w3_5.toNat + 2 ^ 32 * c5c.toNat = w3_4.toNat + n2.toNat * q5.toNat + c5b.toNat)
    (hj5d : w4_5 = w4_4 + n3 * q5 + c5c)
    (hj6a : p6.toNat + 2 ^ 32 * c6a.toNat = w2_5.toNat + n0.toNat * q6.toNat)
    (hj6b : w3_6.toNat + 2 ^ 32 * c6b.toNat = w3_5.toNat + n1.toNat * q6.toNat + c6a.toNat)
    (hj6c : w4_6 = w4_5 + n2 * q6 + c6b)
    (hj7a : p7.toNat + 2 ^ 32 * c7a.toNat = w3_6.toNat + n0.toNat * q7.toNat)
    (hj7b : p8 = w4_6 + n1 * q7 + c7a) :
    evalWords32 [p0, p1, p2, p3, p4, p5, p6, p7, p8] =
      (evalWords32 [q0, q1, q2, q3, q4, q5, q6, q7] * evalWords32 [n0, n1, n2, n3]) % 2 ^ 288 := by
  have hlt : evalWords32 [p0, p1, p2, p3, p4, p5, p6, p7, p8] < 2 ^ 288 := by
    simpa using evalWords32_lt_pow [p0, p1, p2, p3, p4, p5, p6, p7, p8]
  have hw5 : w4_5.toNat % 2 ^ 32 = (w4_4.toNat + n3.toNat * q5.toNat + c5c.toNat) % 2 ^ 32 := by
    rw [hj5d, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul]
    omega
  have hw6 : w4_6.toNat % 2 ^ 32 = (w4_5.toNat + n2.toNat * q6.toNat + c6b.toNat) % 2 ^ 32 := by
    rw [hj6c, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul]
    omega
  have hp8 : p8.toNat % 2 ^ 32 = (w4_6.toNat + n1.toNat * q7.toNat + c7a.toNat) % 2 ^ 32 := by
    rw [hj7b, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul]
    omega
  have hd5 : ∃ k5, w4_5.toNat + 2 ^ 32 * k5 = w4_4.toNat + n3.toNat * q5.toNat + c5c.toNat :=
    ⟨(w4_4.toNat + n3.toNat * q5.toNat + c5c.toNat) / 2 ^ 32, by
      have := w4_5.isLt; omega⟩
  have hd6 : ∃ k6, w4_6.toNat + 2 ^ 32 * k6 = w4_5.toNat + n2.toNat * q6.toNat + c6b.toNat :=
    ⟨(w4_5.toNat + n2.toNat * q6.toNat + c6b.toNat) / 2 ^ 32, by
      have := w4_6.isLt; omega⟩
  have hd8 : ∃ k8, p8.toNat + 2 ^ 32 * k8 = w4_6.toNat + n1.toNat * q7.toNat + c7a.toNat :=
    ⟨(w4_6.toNat + n1.toNat * q7.toNat + c7a.toNat) / 2 ^ 32, by
      have := p8.isLt; omega⟩
  rcases hd5 with ⟨k5, hk5⟩
  rcases hd6 with ⟨k6, hk6⟩
  rcases hd8 with ⟨k8, hk8⟩
  have hj5 : p5.toNat + 2 ^ 32 * (w2_5.toNat +
      2 ^ 32 * (w3_5.toNat + 2 ^ 32 * (w4_5.toNat + 2 ^ 32 * k5))) =
      (w1_4.toNat + 2 ^ 32 * (w2_4.toNat + 2 ^ 32 * (w3_4.toNat + 2 ^ 32 * w4_4.toNat))) +
      (n0.toNat + 2 ^ 32 * (n1.toNat + 2 ^ 32 * (n2.toNat + 2 ^ 32 * n3.toNat))) * q5.toNat := by
    grind
  have hj6 : p6.toNat + 2 ^ 32 * (w3_6.toNat + 2 ^ 32 * (w4_6.toNat + 2 ^ 32 * k6)) =
      (w2_5.toNat + 2 ^ 32 * (w3_5.toNat + 2 ^ 32 * w4_5.toNat)) +
      (n0.toNat + 2 ^ 32 * (n1.toNat + 2 ^ 32 * n2.toNat)) * q6.toNat := by
    grind
  have hj7 : p7.toNat + 2 ^ 32 * (p8.toNat + 2 ^ 32 * k8) =
      (w3_6.toNat + 2 ^ 32 * w4_6.toNat) + (n0.toNat + 2 ^ 32 * n1.toNat) * q7.toNat := by
    grind
  have hP4 : (2 ^ 32 : Int) ^ 4 = (2 ^ 128 : Int) := by decide
  have hP9 : (2 ^ 32 : Int) ^ 9 = (2 ^ 288 : Int) := by rw [← Int.pow_mul]
  simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero] at hp03 hj4
  have hCast : ∀ a b : Nat, a = b → (a : Int) = (b : Int) := fun _ _ h => congrArg Int.ofNat h
  have hPoly := barrett_step3_poly (2 ^ 32 : Int)
    n0.toNat n1.toNat n2.toNat n3.toNat
    q0.toNat q1.toNat q2.toNat q3.toNat q4.toNat q5.toNat q6.toNat q7.toNat
    p0.toNat p1.toNat p2.toNat p3.toNat p4.toNat p5.toNat p6.toNat p7.toNat p8.toNat
    w0.toNat w1.toNat w2.toNat w3.toNat w1_4.toNat w2_4.toNat w3_4.toNat w4_4.toNat
    w2_5.toNat w3_5.toNat w4_5.toNat w3_6.toNat w4_6.toNat k5 k6 k8
    (by rw [hP4]; simpa [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] using hCast _ _ hp03)
    (by simpa [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] using hCast _ _ hj4)
    (by simpa [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] using hCast _ _ hj5)
    (by simpa [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] using hCast _ _ hj6)
    (by simpa [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] using hCast _ _ hj7)
  rw [hP9] at hPoly
  have hCong : evalWords32 [p0, p1, p2, p3, p4, p5, p6, p7, p8] +
      2 ^ 288 * (k5 + k6 + k8 + (n3.toNat * q6.toNat + n2.toNat * q7.toNat +
        2 ^ 32 * (n3.toNat * q7.toNat))) =
      evalWords32 [q0, q1, q2, q3, q4, q5, q6, q7] * evalWords32 [n0, n1, n2, n3] := by
    apply Int.ofNat.inj
    simpa [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
      Int.natCast_add, Int.natCast_mul, Int.natCast_pow] using hPoly
  rw [← hCong, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ## 4. Sparse Barrett Step 4 (`rem = T - q * n256`) & Step 5 (`csub_N_9`) -/

private theorem barrett_step4_poly (B : Int)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 p0 p1 p2 p3 p4 p5 p6 p7 p8
     q0 q1 q2 q3 q4 q5 q6 q7 r0 r1 r2 r3 r4 r5 r6 r7 r8
     b0 b1 b2 b3 c4 c5 c6 c7 c8 tHi pHi : Int)
    (hr0 : r0 + p0 = t0 + B * b0)
    (hr1 : r1 + p1 + b0 = t1 + B * b1)
    (hr2 : r2 + p2 + b1 = t2 + B * b2)
    (hr3 : r3 + p3 + b2 = t3 + B * b3)
    (hr4 : r4 + B * c4 = -b3 + t4 - p4 + q0)
    (hr5 : r5 + B * c5 = c4 + t5 - p5 + q1)
    (hr6 : r6 + B * c6 = c5 + t6 - p6 + q2 - q0)
    (hr7 : r7 + B * c7 = c6 + t7 - p7 + q3 - q1 + q0)
    (hr8 : r8 + B * c8 = c7 + t8 - p8 + q4 - q2 + q1 - q0) :
    (r0 + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * (r7 + B * r8)))))))) -
      (((t0 + B * (t1 + B * (t2 + B * (t3 + B * (t4 + B * (t5 + B * (t6 + B * (t7 + B * t8)))))))) +
          B ^ 9 * tHi) -
        ((q0 + B * (q1 + B * (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7))))))) *
            (B ^ 8 - B ^ 7 + B ^ 6 - B ^ 4) +
          ((p0 + B * (p1 + B * (p2 + B * (p3 + B * (p4 + B * (p5 +
            B * (p6 + B * (p7 + B * p8)))))))) +
            B ^ 9 * pHi))) =
      B ^ 9 * (-c8 - tHi + pHi -
        (q5 + B * (q6 + B * q7)) +
        (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7)))) -
        (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7))))) +
        (q1 + B * (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7))))))) := by
  have g0 := step4_tel B 0 r0 r1 r2 r3 (-b0) (-b1) (-b2) (-b3)
    (t0 - p0) (t1 - p1) (t2 - p2) (t3 - p3)
    (by clear hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8; grobner)
    (by clear hr0 hr2 hr3 hr4 hr5 hr6 hr7 hr8; grobner)
    (by clear hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8; grobner)
    (by clear hr0 hr1 hr2 hr4 hr5 hr6 hr7 hr8; grobner)
  have g1 := step4_tel B (-b3) r4 r5 r6 r7 c4 c5 c6 c7
    (t4 - p4 + q0) (t5 - p5 + q1) (t6 - p6 + q2 - q0) (t7 - p7 + q3 - q1 + q0)
    (by omega) (by omega) (by omega) (by omega)
  have hRsp : r0 + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 +
      B * (r6 + B * (r7 + B * r8))))))) =
      (r0 + B * (r1 + B * (r2 + B * r3))) + B ^ 4 * (r4 + B * (r5 + B * (r6 + B * r7))) +
      B ^ 8 * r8 := by
    clear hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 g0 g1
    grobner
  have hL : (r0 + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 +
      B * (r6 + B * (r7 + B * r8)))))))) =
      ((r0 + B * (r1 + B * (r2 + B * r3))) + B ^ 4 * (-b3)) +
      B ^ 4 * ((r4 + B * (r5 + B * (r6 + B * r7))) + B ^ 4 * c7 - (-b3)) +
      B ^ 8 * (r8 + B * c8 - c7) - B ^ 9 * c8 := by
    rw [hRsp]
    clear hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 g0 g1 hRsp
    generalize r0 + B * (r1 + B * (r2 + B * r3)) = R0
    generalize r4 + B * (r5 + B * (r6 + B * r7)) = R1
    grobner
  rw [hL, g0, g1, hr8]
  clear hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 g0 g1 hRsp hL
  have e0 : 0 + (t0 - p0 + B * (t1 - p1 + B * (t2 - p2 + B * (t3 - p3)))) =
      (t0 + B * (t1 + B * (t2 + B * t3))) - (p0 + B * (p1 + B * (p2 + B * p3))) := by grind
  have e1 : -b3 + (t4 - p4 + q0 + B * (t5 - p5 + q1 +
      B * (t6 - p6 + q2 - q0 + B * (t7 - p7 + q3 - q1 + q0)))) - (-b3) =
      (t4 + B * (t5 + B * (t6 + B * t7))) - (p4 + B * (p5 + B * (p6 + B * p7))) +
      (q0 + B * (q1 + B * (q2 - q0 + B * (q3 - q1 + q0)))) := by clear e0; grind
  have hTsp : t0 + B * (t1 + B * (t2 + B * (t3 + B * (t4 + B * (t5 +
      B * (t6 + B * (t7 + B * t8))))))) =
      (t0 + B * (t1 + B * (t2 + B * t3))) +
        B ^ 4 * (t4 + B * (t5 + B * (t6 + B * t7))) + B ^ 8 * t8 := by
    clear e0 e1; grind
  have hPsp : p0 + B * (p1 + B * (p2 + B * (p3 + B * (p4 + B * (p5 +
      B * (p6 + B * (p7 + B * p8))))))) =
      (p0 + B * (p1 + B * (p2 + B * p3))) +
        B ^ 4 * (p4 + B * (p5 + B * (p6 + B * p7))) + B ^ 8 * p8 := by
    clear e0 e1 hTsp; grind
  rw [e0, e1, hTsp, hPsp]
  clear e0 e1 hTsp hPsp
  generalize t0 + B * (t1 + B * (t2 + B * t3)) = T0
  generalize t4 + B * (t5 + B * (t6 + B * t7)) = T1
  generalize p0 + B * (p1 + B * (p2 + B * p3)) = P0
  generalize p4 + B * (p5 + B * (p6 + B * p7)) = P1
  have hQsp : q0 + B * (q1 + B * (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7)))))) =
      (q0 + B * (q1 + B * (q2 + B * (q3 + B * q4)))) + B ^ 5 * (q5 + B * (q6 + B * q7)) := by
    grind
  have hQmain : B ^ 4 * (q0 + B * (q1 + B * (q2 - q0 + B * (q3 - q1 + q0)))) +
      B ^ 8 * (q4 - q2 + q1 - q0) +
      (q0 + B * (q1 + B * (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7))))))) *
        (B ^ 8 - B ^ 7 + B ^ 6 - B ^ 4) =
      B ^ 9 * (-(q5 + B * (q6 + B * q7)) +
        (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7)))) -
        (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7))))) +
        (q1 + B * (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7))))))) := by
    rw [hQsp]
    clear hQsp
    generalize q5 + B * (q6 + B * q7) = Qhi
    have hq1 : q1 + B * (q2 + B * (q3 + B * (q4 + B * Qhi))) =
        q1 + B * q2 + B ^ 2 * q3 + B ^ 3 * q4 + B ^ 4 * Qhi := by grobner
    have hq2 : q2 + B * (q3 + B * (q4 + B * Qhi)) =
        q2 + B * q3 + B ^ 2 * q4 + B ^ 3 * Qhi := by clear hq1; grobner
    have hq3 : q3 + B * (q4 + B * Qhi) = q3 + B * q4 + B ^ 2 * Qhi := by
      clear hq1 hq2; grobner
    have hq0 : q0 + B * (q1 + B * (q2 + B * (q3 + B * q4))) =
        q0 + B * q1 + B ^ 2 * q2 + B ^ 3 * q3 + B ^ 4 * q4 := by
      clear hq1 hq2 hq3; grobner
    rw [hq1, hq2, hq3, hq0]
    clear hq1 hq2 hq3 hq0
    grobner
  clear hQsp
  grind

/-- Exact 9-limb fused remainder identity (`barrett_mod_n` Step 4):
`rem[0..8] = (T - q * n256) mod 2^288 = T - q * n256` whenever `T < 2^512` and
`q = onlineSBarrettQ T`. -/
theorem barrett_step4_rem_alg {T : Nat} (hT : T < 2 ^ 512)
    {t0 t1 t2 t3 t4 t5 t6 t7 t8 p0 p1 p2 p3 p4 p5 p6 p7 p8 : BitVec 32}
    {q0 q1 q2 q3 q4 q5 q6 q7 r0 r1 r2 r3 r4 r5 r6 r7 r8 : BitVec 32}
    {b0 b1 b2 b3 : BitVec 32} {c4 c5 c6 c7 c8 : Int}
    (hTlo : evalWords32 [t0, t1, t2, t3, t4, t5, t6, t7, t8] = T % 2 ^ 288)
    (hQ : evalWords32 [q0, q1, q2, q3, q4, q5, q6, q7] = onlineSBarrettQ T)
    (hPlo : evalWords32 [p0, p1, p2, p3, p4, p5, p6, p7, p8] =
      (onlineSBarrettQ T * n256Lo4) % 2 ^ 288)
    (hr0 : r0.toNat + p0.toNat = t0.toNat + 2 ^ 32 * b0.toNat)
    (hr1 : r1.toNat + p1.toNat + b0.toNat = t1.toNat + 2 ^ 32 * b1.toNat)
    (hr2 : r2.toNat + p2.toNat + b1.toNat = t2.toNat + 2 ^ 32 * b2.toNat)
    (hr3 : r3.toNat + p3.toNat + b2.toNat = t3.toNat + 2 ^ 32 * b3.toNat)
    (hr4 : (r4.toNat : Int) + 2 ^ 32 * c4 = -(b3.toNat : Int) + t4.toNat - p4.toNat + q0.toNat)
    (hr5 : (r5.toNat : Int) + 2 ^ 32 * c5 = c4 + t5.toNat - p5.toNat + q1.toNat)
    (hr6 : (r6.toNat : Int) + 2 ^ 32 * c6 = c5 + t6.toNat - p6.toNat + q2.toNat - q0.toNat)
    (hr7 : (r7.toNat : Int) + 2 ^ 32 * c7 =
      c6 + t7.toNat - p7.toNat + q3.toNat - q1.toNat + q0.toNat)
    (hr8 : (r8.toNat : Int) + 2 ^ 32 * c8 =
      c7 + t8.toNat - p8.toNat + q4.toNat - q2.toNat + q1.toNat - q0.toNat) :
    evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7, r8] = T - onlineSBarrettQ T * n256 := by
  have ⟨hlo, _, hlt3, h3n⟩ := onlineSBarrett_bounds hT
  have hlt288 : T - onlineSBarrettQ T * n256 < 2 ^ 288 := Nat.lt_trans hlt3 h3n
  have hRlt : evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7, r8] < 2 ^ 288 := by
    simpa using evalWords32_lt_pow [r0, r1, r2, r3, r4, r5, r6, r7, r8]
  let q := onlineSBarrettQ T
  have hRmod : ((evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7, r8] : Int) -
      ((T : Int) - (q : Int) * (n256 : Int))) % (2 ^ 288 : Int) = 0 := by
    have hTdiv : (T : Int) = (evalWords32 [t0, t1, t2, t3, t4, t5, t6, t7, t8] : Int) +
        (2 ^ 288 : Int) * (T / 2 ^ 288 : Nat) := by
      rw [hTlo]; omega
    have hPdiv : (q : Int) * (n256Lo4 : Int) =
        (evalWords32 [p0, p1, p2, p3, p4, p5, p6, p7, p8] : Int) +
        (2 ^ 288 : Int) * (q * n256Lo4 / 2 ^ 288 : Nat) := by
      have hdm : q * n256Lo4 = q * n256Lo4 % 2 ^ 288 + 2 ^ 288 * (q * n256Lo4 / 2 ^ 288) :=
        (Nat.mod_add_div (q * n256Lo4) (2 ^ 288)).symm
      rw [hPlo]
      simpa [Int.natCast_add, Int.natCast_mul] using congrArg Int.ofNat hdm
    have hQeq : (q : Int) = (evalWords32 [q0, q1, q2, q3, q4, q5, q6, q7] : Int) := by
      rw [hQ]
    have hPoly := barrett_step4_poly (2 ^ 32 : Int)
      t0.toNat t1.toNat t2.toNat t3.toNat t4.toNat t5.toNat t6.toNat t7.toNat t8.toNat
      p0.toNat p1.toNat p2.toNat p3.toNat p4.toNat p5.toNat p6.toNat p7.toNat p8.toNat
      q0.toNat q1.toNat q2.toNat q3.toNat q4.toNat q5.toNat q6.toNat q7.toNat
      r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat r5.toNat r6.toNat r7.toNat r8.toNat
      b0.toNat b1.toNat b2.toNat b3.toNat c4 c5 c6 c7 c8
      (T / 2 ^ 288 : Nat) (q * n256Lo4 / 2 ^ 288 : Nat)
      (by omega) (by omega) (by omega) (by omega) hr4 hr5 hr6 hr7 hr8
    have hP9 : (2 ^ 32 : Int) ^ 9 = (2 ^ 288 : Int) := by rw [← Int.pow_mul]
    have hNsp : (2 ^ 256 - 2 ^ 224 + 2 ^ 192 - 2 ^ 128 : Int) =
        (2 ^ 32 : Int) ^ 8 - (2 ^ 32 : Int) ^ 7 + (2 ^ 32 : Int) ^ 6 - (2 ^ 32 : Int) ^ 4 := by
      simp only [← Int.pow_mul]
    have hDiff : ∃ K : Int,
        (evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7, r8] : Int) -
          ((T : Int) - (q : Int) * (n256 : Int)) = (2 ^ 288 : Int) * K := by
      rw [hTdiv, n256_sparse_formula]
      have hMul : (q : Int) * (2 ^ 256 - 2 ^ 224 + 2 ^ 192 - 2 ^ 128 + (n256Lo4 : Int)) =
          (q : Int) * (2 ^ 256 - 2 ^ 224 + 2 ^ 192 - 2 ^ 128) + (q : Int) * (n256Lo4 : Int) := by
        grind
      rw [hMul, hPdiv, hQeq, hNsp]
      rw [hP9] at hPoly
      exact ⟨_, by
        simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
          Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
        exact hPoly⟩
    rcases hDiff with ⟨K, hK⟩
    rw [hK, Int.mul_emod_right]
  clear hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hTlo hQ hPlo hT hlt3 h3n
  have hSubZ : ((T - q * n256 : Nat) : Int) = (T : Int) - (q : Int) * (n256 : Int) := by
    rw [Int.ofNat_sub hlo, Int.natCast_mul]
  have hRmod' : ((evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7, r8] : Int) -
      ((T - q * n256 : Nat) : Int)) % (2 ^ 288 : Int) = 0 := by
    rwa [hSubZ]
  have hModEq : evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7, r8] % 2 ^ 288 =
      (T - q * n256) % 2 ^ 288 := by
    apply Int.ofNat.inj
    change ((evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7, r8] % 2 ^ 288 : Nat) : Int) =
      (((T - q * n256) % 2 ^ 288 : Nat) : Int)
    rw [Int.natCast_emod, Int.natCast_emod]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hRmod'
  rw [Nat.mod_eq_of_lt hRlt, Nat.mod_eq_of_lt hlt288] at hModEq
  exact hModEq

/-- Exact 32-bit borrow-propagating subtraction (`CSUB_N_MEM` / `CSUB_N_FF`):
`d + y + bin = x + 2^32 * bout` with `bout ≤ 1`. -/
theorem u32_sbb_borrow_spec (x y bin : BitVec 32) (hbin : bin.toNat ≤ 1) :
    let b1 : BitVec 32 := if x.ult y then 1#32 else 0#32
    let d1 := x - y
    let b2 : BitVec 32 := if d1.ult bin then 1#32 else 0#32
    let d := d1 - bin
    let bout := b1 + b2
    d.toNat + y.toNat + bin.toNat = x.toNat + 2 ^ 32 * bout.toNat ∧ bout.toNat ≤ 1 := by
  have ⟨h1, hb1⟩ := u32_sub_borrow_spec x y
  have ⟨h2, hb2⟩ := u32_sub_borrow_spec (x - y) bin
  dsimp only at h1 h2 hb1 hb2 ⊢
  have hx := x.isLt; have hy := y.isLt; have hd1 := (x - y).isLt; have hd := (x - y - bin).isLt
  have hsum : (if x.ult y then 1#32 else 0#32).toNat +
      (if (x - y).ult bin then 1#32 else 0#32).toNat ≤ 1 := by omega
  have hbout : ((if x.ult y then 1#32 else 0#32) +
      (if (x - y).ult bin then 1#32 else 0#32)).toNat =
      (if x.ult y then 1#32 else 0#32).toNat +
      (if (x - y).ult bin then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add]; omega
  rw [hbout]
  omega

/-- Branchless constant-time masked select (`xor/and/xor`): `s ^^^ ((t ^^^ s) &&& m)` picks `t`
when `m = -1#32` and `s` when `m = 0#32`. -/
theorem ct_csel_spec (s t : BitVec 32) (cond : Bool) :
    let m : BitVec 32 := if cond then 0xffffffff#32 else 0#32
    s ^^^ ((t ^^^ s) &&& m) = if cond then t else s := by
  cases cond
  · simp
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    have hall : (0xffffffff#32 : BitVec 32).getLsbD i = true := by
      have : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := rfl
      rw [this, BitVec.getLsbD_allOnes, decide_eq_true hi]
    rw [hall, Bool.and_true]
    cases s.getLsbD i <;> cases t.getLsbD i <;> rfl

/-- Exact `csub_N_9` mask characterization: for `a5 < 2^31` and `bor ∈ {0, 1}`,
`~~~((a5 - bor).sshiftRight 31)` is `0xffffffff` iff `bor ≤ a5` (no overall borrow) and `0` iff
`a5 < bor`. -/
theorem csub_N_9_mask_spec (a5 bor : BitVec 32) (ha5 : a5.toNat < 2 ^ 31) (hbor : bor.toNat ≤ 1) :
    ~~~((a5 - bor).sshiftRight 31) = if bor.toNat ≤ a5.toNat then 0xffffffff#32 else 0#32 := by
  by_cases h : bor.toNat ≤ a5.toNat
  · simp only [h, ↓reduceIte]
    have hdiff : (a5 - bor).toNat = a5.toNat - bor.toNat := by
      rw [BitVec.toNat_sub]; omega
    have hsr0 : (a5 - bor).sshiftRight 31 = 0#32 := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      have hti : (a5 - bor).toInt = ((a5 - bor).toNat : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      rw [hti, hdiff]
      have h0 : (0#32 : BitVec 32).toInt = 0 := rfl
      rw [h0]
      omega
    rw [hsr0]
    decide
  · simp only [h, ↓reduceIte]
    have ha0 : a5.toNat = 0 := by omega
    have hb1 : bor.toNat = 1 := by omega
    have ha5_eq : a5 = 0#32 := BitVec.eq_of_toNat_eq ha0
    have hbor_eq : bor = 1#32 := BitVec.eq_of_toNat_eq hb1
    rw [ha5_eq, hbor_eq]
    decide

/-- **Headline (`csub_N_9` Algebraic Correctness):**
For any 9-limb value `R = evalWords32 [r0..r7, a5]` with `a5.toNat < 2^31`, the 9-limb constant-time
conditional subtraction `csub_N_9` computes `csubN R`. -/
theorem csub_N_9_alg {r0 r1 r2 r3 r4 r5 r6 r7 a5 : BitVec 32}
    {d0 d1 d2 d3 d4 d5 d6 d7 bor : BitVec 32}
    (ha5 : a5.toNat < 2 ^ 31) (hbor : bor.toNat ≤ 1)
    (hd : evalWords32 [d0, d1, d2, d3, d4, d5, d6, d7] + n256 =
      evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7] + 2 ^ 256 * bor.toNat) :
    let d8 := a5 - bor
    let m := ~~~(d8.sshiftRight 31)
    let sel := fun s t => s ^^^ ((t ^^^ s) &&& m)
    evalWords32 [sel r0 d0, sel r1 d1, sel r2 d2, sel r3 d3,
      sel r4 d4, sel r5 d5, sel r6 d6, sel r7 d7, sel a5 d8] =
      csubN (evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7, a5]) := by
  dsimp only
  have hm := csub_N_9_mask_spec a5 bor ha5 hbor
  have hloR : evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7] < 2 ^ 256 :=
    evalWords32_8_lt rfl
  have hloD : evalWords32 [d0, d1, d2, d3, d4, d5, d6, d7] < 2 ^ 256 :=
    evalWords32_8_lt rfl
  have hR9 : evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7, a5] =
      evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7] + 2 ^ 256 * a5.toNat := by
    simpa [evalWords32_cons, evalWords32_nil] using
      evalWords32_append [r0, r1, r2, r3, r4, r5, r6, r7] [a5]
  have hD9 : evalWords32 [d0, d1, d2, d3, d4, d5, d6, d7, a5 - bor] =
      evalWords32 [d0, d1, d2, d3, d4, d5, d6, d7] + 2 ^ 256 * (a5 - bor).toNat := by
    simpa [evalWords32_cons, evalWords32_nil] using
      evalWords32_append [d0, d1, d2, d3, d4, d5, d6, d7] [a5 - bor]
  have hCond : (bor.toNat ≤ a5.toNat) ↔
      n256 ≤ evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7, a5] := by
    have hn := n256_lt_pow256
    rw [hR9]
    omega
  rw [hm]
  by_cases hge : bor.toNat ≤ a5.toNat
  · simp only [hge, ↓reduceIte]
    have hsel : ∀ s t : BitVec 32, s ^^^ ((t ^^^ s) &&& 0xffffffff#32) = t := fun s t => by
      simpa using ct_csel_spec s t true
    simp only [hsel, hD9]
    have hgeN : n256 ≤ evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7, a5] := hCond.mp hge
    have hd8 : (a5 - bor).toNat = a5.toNat - bor.toNat := by rw [BitVec.toNat_sub]; omega
    unfold csubN
    rw [ite_eq_left hgeN, hR9, hd8]
    omega
  · simp only [hge, ↓reduceIte]
    have hsel : ∀ s t : BitVec 32, s ^^^ ((t ^^^ s) &&& 0#32) = s := fun s t => by simp
    simp only [hsel]
    have hltN : ¬ n256 ≤ evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7, a5] := fun h =>
      hge (hCond.mpr h)
    unfold csubN
    rw [ite_eq_right hltN]

/-! ## 5. End-to-End ECDSA Phase-B Scalar-`s` Algebraic Correctness -/

/-- Input product bound for Pass 1 (`z + r * d < n256 * 2^256`) and Pass 2
(`k_inv * U < n256 * 2^256`), guaranteeing both `< 2^512` and `onlineSBarrettQ T < 2^256`. -/
theorem ecdsa_onlineS_bounds {r d z kInv : Nat}
    (hr : r < n256) (hd : d < n256) (hz : z < 2 ^ 256) (hk : kInv < n256) :
    let T1 := z + r * d
    let U := T1 % n256
    let T2 := kInv * U
    T1 < n256 * 2 ^ 256 ∧ T1 < 2 ^ 512 ∧
    T2 < n256 * 2 ^ 256 ∧ T2 < 2 ^ 512 := by
  dsimp only
  have hn := n256_lt_pow256
  have h1 : r * d ≤ (n256 - 1) * (n256 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hU : (z + r * d) % n256 < n256 := Nat.mod_lt _ n256_pos
  have h2 : kInv * ((z + r * d) % n256) ≤ (n256 - 1) * (n256 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmax1 : (2 ^ 256 - 1) + (n256 - 1) * (n256 - 1) < n256 * 2 ^ 256 := by decide
  have h512 : (2 ^ 512 : Nat) = 2 ^ 256 * 2 ^ 256 := by rw [← Nat.pow_add]
  have hmax2 : n256 * 2 ^ 256 < 2 ^ 256 * 2 ^ 256 :=
    Nat.mul_lt_mul_of_pos_right hn (Nat.two_pow_pos 256)
  have hT1 : z + r * d < n256 * 2 ^ 256 := by omega
  have hT2 : kInv * ((z + r * d) % n256) < n256 * 2 ^ 256 := by omega
  exact ⟨hT1, h512 ▸ Nat.lt_trans hT1 hmax2, hT2, h512 ▸ Nat.lt_trans hT2 hmax2⟩

/-- **End-to-End ECDSA Phase-B Functional Correctness (`p256_1core_online_s`):**
Two sparse Barrett reductions on `T1 = z + r * d` and `T2 = k_inv * U` compute exact canonical
`s = k_inv * (z + r * d) mod n256 < n256`, satisfying `(k * s) % n256 = (z + r * d) % n256`
whenever `(k * k_inv) % n256 = 1`. -/
theorem ecdsa_onlineS_spec {r d z kInv : Nat}
    (hr : r < n256) (hd : d < n256) (hz : z < 2 ^ 256) (hk : kInv < n256) :
    let U := onlineSBarrett (z + r * d)
    let s := onlineSBarrett (kInv * U)
    s = (kInv * (z + r * d)) % n256 ∧ s < n256 ∧
    (∀ k : Nat, (k * kInv) % n256 = 1 → (k * s) % n256 = (z + r * d) % n256) := by
  dsimp only
  have ⟨_, hT1, _, hT2⟩ := ecdsa_onlineS_bounds hr hd hz hk
  have ⟨hU, _⟩ := onlineSBarrett_correct hT1
  rw [hU]
  have ⟨hs, hslt⟩ := onlineSBarrett_correct hT2
  have hsEq : (kInv * ((z + r * d) % n256)) % n256 = (kInv * (z + r * d)) % n256 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  refine ⟨hs.trans hsEq, hslt, fun k hinv => ?_⟩
  rw [hs.trans hsEq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
    Nat.mul_mod (k * kInv), hinv, Nat.one_mul, Nat.mod_mod]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
