/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FieldMath
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldSqrHelpers

/-!
# Shared Pure-BitVec Multiplication, Squaring, Split-Mul, Freeze & SafeGCD Limb0 (`FieldMath2`)

Zero-Kraken-TCB public pure-`BitVec 32` reference evaluators & exact arithmetic theorems for:
- `win4Mul16` (`fe_mul` on all 4 cores, via `FeMulWin4Math.feMulWin4Prod_correct`)
- `mul3Rows11` & `mulLo2Merge16` (`(3, 3, 2)` split multiplication on C0, C2, C3)
- `combaSqr16` (`fe_sqr` on all 4 cores, via `X25519_1Bio.FieldSqrHelpers`)
- `feFreeze8` (`fe_freeze` on C0)
- `cswap8` & `sgLimb0` (constant-time swap & parallel 65-cyc SafeGCD limb-0 on C1 & C2)
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (bv32_add_carry_eq bv32_sub_borrow_eq limbs32Val_append sqr_cmac_arith sqr_cmac_first_arith
   sqr_cmac_noc2_arith sqr_cmac_c1z_arith sqr_fin_odd_arith sqr_fin_even_arith sqr_comba_recombine)

@[expose] public section

/-! ## 1. 4-Limb Sliding-Window `win4Mul16` (All 4 Cores `fe_mul`) -/

def bv32WmacPP (ai bj wdst cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo0 := ai * bj
  let hi0 := bv32Mulhu ai bj
  let a3 := lo0 + cin
  let c1 : BitVec 32 := if a3.ult cin then 1#32 else 0#32
  let w' := wdst + a3
  let c2 : BitVec 32 := if w'.ult a3 then 1#32 else 0#32
  (w', hi0 + c1 + c2)

theorem bv32WmacPP_toNat (ai bj wdst cin : BitVec 32) :
    let (lo, cout) := bv32WmacPP ai bj wdst cin
    lo.toNat = (wmacPP ai.toNat bj.toNat wdst.toNat cin.toNat).1 ∧
    cout.toNat = (wmacPP ai.toNat bj.toNat wdst.toNat cin.toNat).2 := by
  have hm := bv32Mulhu_exact ai bj
  have h1 := bv32_add_carry_eq (ai * bj) cin
  have h2 := bv32_add_carry_eq wdst (ai * bj + cin)
  have hw := wmacPP_exact ai.toNat bj.toNat wdst.toNat cin.toNat ai.isLt bj.isLt wdst.isLt cin.isLt
  dsimp only [bv32WmacPP, wmacPP] at hw ⊢
  have hlo0 : (ai * bj).toNat = (ai.toNat * bj.toNat) % 2 ^ 32 := by simp [BitVec.toNat_mul]
  have hhi0 : (bv32Mulhu ai bj).toNat = (ai.toNat * bj.toNat) / 2 ^ 32 := by omega
  have ha3 : (ai * bj + cin).toNat = ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32 := by
    simp [BitVec.toNat_add, hlo0]
  have hc1 : ((ai * bj + cin).ult cin) =
      decide (((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32 < cin.toNat) := by
    simp [BitVec.ult, ha3]
  have hw' : (wdst + (ai * bj + cin)).toNat =
      (wdst.toNat + ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32) % 2 ^ 32 := by
    simp [BitVec.toNat_add, ha3]
  have hc2 : ((wdst + (ai * bj + cin)).ult (ai * bj + cin)) =
      decide ((wdst.toNat + ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32) % 2 ^ 32 <
        ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32) := by
    simp [BitVec.ult, hw', ha3]
  refine ⟨hw', ?_⟩
  have hb1 : (if (ai * bj + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
      if ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32 < cin.toNat then 1 else 0 := by
    rw [hc1]
    split <;> simp_all
  have hb2 : (if (wdst + (ai * bj + cin)).ult (ai * bj +
    cin) then (1#32 : BitVec 32) else 0#32).toNat =
      if (wdst.toNat + ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32) % 2 ^ 32 <
        ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32 then 1 else 0 := by
    rw [hc2]
    split <;> simp_all
  rw [BitVec.toNat_add, BitVec.toNat_add, hhi0, hb1, hb2]
  have hlt := hw.2.1
  omega

theorem bv32WmacPP_exact (ai bj wdst cin : BitVec 32) :
    let (lo, cout) := bv32WmacPP ai bj wdst cin
    lo.toNat + 2 ^ 32 * cout.toNat = ai.toNat * bj.toNat + wdst.toNat + cin.toNat := by
  have ⟨h1, h2⟩ := bv32WmacPP_toNat ai bj wdst cin
  have hw := wmacPP_exact ai.toNat bj.toNat wdst.toNat cin.toNat ai.isLt bj.isLt wdst.isLt cin.isLt
  dsimp only [bv32WmacPP] at h1 h2 ⊢
  dsimp only at hw
  rw [h1, h2]
  exact hw.2.2

def bv32Win4Step (a0 a1 a2 a3 bj prev w0 w1 w2 w3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let (out, c0) := bv32WmacPP a0 bj prev w0
  let (u0, c1) := bv32WmacPP a1 bj w1 c0
  let (u1, c2) := bv32WmacPP a2 bj w2 c1
  let (u2, u3) := bv32WmacPP a3 bj w3 c2
  (out, u0, u1, u2, u3)

def bv32Win4Pass (a0 a1 a2 a3 : BitVec 32) :
    List (BitVec 32) → List (BitVec 32) →
    BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → List (BitVec 32)
  | [], _, w0, w1, w2, w3 => [w0, w1, w2, w3]
  | bj :: bs, prevs, w0, w1, w2, w3 =>
    let prev := prevs.headD 0#32
    let (out, u0, u1, u2, u3) := bv32Win4Step a0 a1 a2 a3 bj prev w0 w1 w2 w3
    out :: bv32Win4Pass a0 a1 a2 a3 bs prevs.tail u0 u1 u2 u3

/-- Exact BitVec model of `fe_mul` (`MUL_WIN4_B`, `MUL_WIN4_SH_PP`, `MUL_WIN4_B_FAST_J0_P2`). -/
def win4Mul16 (a b : List (BitVec 32)) : List (BitVec 32) :=
  match a with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let p1 := bv32Win4Pass a0 a1 a2 a3 b (List.replicate 8 0#32) 0#32 0#32 0#32 0#32
    let p2 := bv32Win4Pass a4 a5 a6 a7 b (p1.drop 4) 0#32 0#32 0#32 0#32
    p1.take 4 ++ p2
  | _ => []

private theorem evalLimbs32_map_toNat (xs : List (BitVec 32)) :
    evalLimbs32 (xs.map BitVec.toNat) = limbs32Val xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [evalLimbs32, limbs32Val, ih]

private theorem bv32Win4Pass_map_toNat (a0 a1 a2 a3 : BitVec 32) (bs prevs : List (BitVec 32))
    (w0 w1 w2 w3 : BitVec 32) :
    (bv32Win4Pass a0 a1 a2 a3 bs prevs w0 w1 w2 w3).map BitVec.toNat =
      win4Pass a0.toNat a1.toNat a2.toNat a3.toNat (bs.map BitVec.toNat) (prevs.map BitVec.toNat)
        w0.toNat w1.toNat w2.toNat w3.toNat := by
  induction bs generalizing prevs w0 w1 w2 w3 with
  | nil => rfl
  | cons bj bs ih =>
    have hprev : (prevs.headD 0#32).toNat = (prevs.map BitVec.toNat).headD 0 := by
      cases prevs <;> rfl
    have htail : prevs.tail.map BitVec.toNat = (prevs.map BitVec.toNat).tail := by
      cases prevs <;> rfl
    simp only [bv32Win4Pass, win4Pass, bv32Win4Step, win4Step, List.map_cons]
    have h0 := bv32WmacPP_toNat a0 bj (prevs.headD 0#32) w0
    rcases hp0 : bv32WmacPP a0 bj (prevs.headD 0#32) w0 with ⟨out, c0⟩
    rw [hp0] at h0
    have h1 := bv32WmacPP_toNat a1 bj w1 c0
    rcases hp1 : bv32WmacPP a1 bj w1 c0 with ⟨u0, c1⟩
    rw [hp1] at h1
    have h2 := bv32WmacPP_toNat a2 bj w2 c1
    rcases hp2 : bv32WmacPP a2 bj w2 c1 with ⟨u1, c2⟩
    rw [hp2] at h2
    have h3 := bv32WmacPP_toNat a3 bj w3 c2
    rcases hp3 : bv32WmacPP a3 bj w3 c2 with ⟨u2, u3⟩
    rw [hp3] at h3
    dsimp only at h0 h1 h2 h3 ⊢
    rw [← hprev, h0.1]
    congr 1
    rw [ih, htail, h1.1, h2.1, h3.1, h3.2, h2.2, h1.2, h0.2]

theorem win4Mul16_exact {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (win4Mul16 a b).length = 16 ∧
    limbs32Val (win4Mul16 a b) = limbs32Val a * limbs32Val b := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  have hm := feMulWin4Prod_correct ([a0, a1, a2, a3, a4, a5, a6, a7].map BitVec.toNat)
    (b.map BitVec.toNat) (by simp) (by simp [hb])
    (fun x hx => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      exact w.isLt)
    (fun x hx => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      exact w.isLt)
  have heq : (win4Mul16 [a0, a1, a2, a3, a4, a5, a6, a7] b).map BitVec.toNat =
      feMulWin4Prod ([a0, a1, a2, a3, a4, a5, a6, a7].map BitVec.toNat) (b.map BitVec.toNat) := by
    unfold win4Mul16 feMulWin4Prod
    simp only [List.map_append, List.map_take, List.map_drop, bv32Win4Pass_map_toNat]
    rfl
  refine ⟨by rw [← List.length_map BitVec.toNat, heq]; exact hm.1, ?_⟩
  rw [← evalLimbs32_map_toNat, heq, hm.2.2, evalLimbs32_map_toNat, evalLimbs32_map_toNat]

theorem feMul8_mod {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (reduce512_8 (win4Mul16 a b)).length = 8 ∧
    limbs32Val (reduce512_8 (win4Mul16 a b)) % p25519 =
      (limbs32Val a * limbs32Val b) % p25519 := by
  have ⟨hl, hv⟩ := win4Mul16_exact ha hb
  have ⟨hrl, hrv⟩ := reduce512_8_mod hl
  exact ⟨hrl, hrv.trans (by rw [hv])⟩

/-! ## 2. `(3, 3, 2)` Split Multiplication (`mul3Rows11` + `mulLo2Merge16`) -/

def bv32W3Step (b0 b1 b2 xk w0 w1 w2 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let (out, c0) := bv32WmacPP b0 xk 0#32 w0
  let (u0, c1) := bv32WmacPP b1 xk w1 c0
  let (u1, u2) := bv32WmacPP b2 xk w2 c1
  (out, u0, u1, u2)

def mul3RowsAux (b0 b1 b2 : BitVec 32) :
    List (BitVec 32) → BitVec 32 → BitVec 32 → BitVec 32 → List (BitVec 32)
  | [], w0, w1, w2 => [w0, w1, w2]
  | xk :: xs, w0, w1, w2 =>
    let (out, u0, u1, u2) := bv32W3Step b0 b1 b2 xk w0 w1 w2
    out :: mul3RowsAux b0 b1 b2 xs u0 u1 u2

/-- Exact BitVec model of `fe_mul_3rows_push` on C0 and C2 (streams 11 words). -/
def mul3Rows11 (x : List (BitVec 32)) (b0 b1 b2 : BitVec 32) : List (BitVec 32) :=
  mul3RowsAux b0 b1 b2 x 0#32 0#32 0#32

private theorem mul3RowsAux_exact (b0 b1 b2 : BitVec 32) (xs : List (BitVec 32))
    (w0 w1 w2 : BitVec 32) :
    (mul3RowsAux b0 b1 b2 xs w0 w1 w2).length = xs.length + 3 ∧
    limbs32Val (mul3RowsAux b0 b1 b2 xs w0 w1 w2) =
      limbs32Val [b0, b1, b2] * limbs32Val xs + limbs32Val [w0, w1, w2] := by
  induction xs generalizing w0 w1 w2 with
  | nil => simp [mul3RowsAux, limbs32Val]
  | cons xk rest ih =>
    simp only [mul3RowsAux, bv32W3Step]
    have h0 := bv32WmacPP_exact b0 xk 0#32 w0
    rcases hp0 : bv32WmacPP b0 xk 0#32 w0 with ⟨out, c0⟩
    rw [hp0] at h0
    have h1 := bv32WmacPP_exact b1 xk w1 c0
    rcases hp1 : bv32WmacPP b1 xk w1 c0 with ⟨u0, c1⟩
    rw [hp1] at h1
    have h2 := bv32WmacPP_exact b2 xk w2 c1
    rcases hp2 : bv32WmacPP b2 xk w2 c1 with ⟨u1, u2⟩
    rw [hp2] at h2
    have hrec := ih u0 u1 u2
    refine ⟨by simp [hrec.1], ?_⟩
    simp only [limbs32Val, hrec.2]
    dsimp only at h0 h1 h2
    have hz : (0#32 : BitVec 32).toNat = 0 := rfl
    rw [hz] at h0
    grind

theorem mul3Rows11_exact {x : List (BitVec 32)} (hx : x.length = 8) (b0 b1 b2 : BitVec 32) :
    (mul3Rows11 x b0 b1 b2).length = 11 ∧
    limbs32Val (mul3Rows11 x b0 b1 b2) = limbs32Val x * limbs32Val [b0, b1, b2] := by
  have h := mul3RowsAux_exact b0 b1 b2 x 0#32 0#32 0#32
  refine ⟨by simpa [mul3Rows11, hx] using h.1, ?_⟩
  simpa [mul3Rows11, limbs32Val, Nat.mul_comm] using h.2

def bv32W2Step (t0 t1 xk w0 w1 : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let (out, c0) := bv32WmacPP t0 xk 0#32 w0
  let (u0, u1) := bv32WmacPP t1 xk w1 c0
  (out, u0, u1)

def mul2RowsAux (t0 t1 : BitVec 32) :
    List (BitVec 32) → BitVec 32 → BitVec 32 → List (BitVec 32)
  | [], w0, w1 => [w0, w1]
  | xk :: xs, w0, w1 =>
    let (out, u0, u1) := bv32W2Step t0 t1 xk w0 w1
    out :: mul2RowsAux t0 t1 xs u0 u1

private theorem mul2RowsAux_exact (t0 t1 : BitVec 32) (xs : List (BitVec 32)) (w0 w1 : BitVec 32) :
    (mul2RowsAux t0 t1 xs w0 w1).length = xs.length + 2 ∧
    limbs32Val (mul2RowsAux t0 t1 xs w0 w1) =
      limbs32Val [t0, t1] * limbs32Val xs + limbs32Val [w0, w1] := by
  induction xs generalizing w0 w1 with
  | nil => simp [mul2RowsAux, limbs32Val]
  | cons xk rest ih =>
    simp only [mul2RowsAux, bv32W2Step]
    have h0 := bv32WmacPP_exact t0 xk 0#32 w0
    rcases hp0 : bv32WmacPP t0 xk 0#32 w0 with ⟨out, c0⟩
    rw [hp0] at h0
    have h1 := bv32WmacPP_exact t1 xk w1 c0
    rcases hp1 : bv32WmacPP t1 xk w1 c0 with ⟨u0, u1⟩
    rw [hp1] at h1
    have hrec := ih u0 u1
    refine ⟨by simp [hrec.1], ?_⟩
    simp only [limbs32Val, hrec.2]
    dsimp only at h0 h1
    have hz : (0#32 : BitVec 32).toNat = 0 := rfl
    rw [hz] at h0
    grind

def mergeAdd3 (a b c cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s1 := a + b
  let k1 : BitVec 32 := if s1.ult b then 1#32 else 0#32
  let s2 := s1 + c
  let k2 : BitVec 32 := if s2.ult c then 1#32 else 0#32
  let s3 := s2 + cin
  let k3 : BitVec 32 := if s3.ult cin then 1#32 else 0#32
  (s3, k3 + (k1 + k2))

private theorem mergeAdd3_exact (a b c cin : BitVec 32) :
    (mergeAdd3 a b c cin).2.toNat ≤ 3 ∧
    (mergeAdd3 a b c cin).1.toNat + 2 ^ 32 * (mergeAdd3 a b c cin).2.toNat =
      a.toNat + b.toNat + c.toNat + cin.toNat := by
  dsimp only [mergeAdd3]
  have h1 := bv32_add_carry_eq a b
  have h2 := bv32_add_carry_eq (a + b) c
  have h3 := bv32_add_carry_eq (a + b + c) cin
  have hb1 : (if (a + b).ult b then (1#32 : BitVec 32) else 0#32).toNat =
      if (a + b).ult b then 1 else 0 := by split <;> rfl
  have hb2 : (if (a + b + c).ult c then (1#32 : BitVec 32) else 0#32).toNat =
      if (a + b + c).ult c then 1 else 0 := by split <;> rfl
  have hb3 : (if (a + b + c + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
      if (a + b + c + cin).ult cin then 1 else 0 := by split <;> rfl
  have hsum : ((if (a + b + c + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
      ((if (a + b).ult b then 1#32 else 0#32) +
        if (a + b + c).ult c then 1#32 else 0#32)).toNat =
      (if (a + b).ult b then 1 else 0) + (if (a + b + c).ult c then 1 else 0) +
        (if (a + b + c + cin).ult cin then 1 else 0) := by
    simp only [BitVec.toNat_add, hb1, hb2, hb3]
    split <;> split <;> split <;> omega
  refine ⟨by rw [hsum]; split <;> split <;> split <;> omega, ?_⟩
  rw [hsum]
  omega

/-- Exact 16-limb 3-way merge of `lo2` (10 limbs at offset 0), `rMid` (11 limbs at offset 2),
and `rHi` (11 limbs at offset 5), matching C3's `fe_mul_lo2_3way`. -/
def mulLo2Merge16 (x : List (BitVec 32)) (t0 t1 : BitVec 32)
    (rMid rHi : List (BitVec 32)) : List (BitVec 32) :=
  let lo := mul2RowsAux t0 t1 x 0#32 0#32
  match lo, rMid, rHi with
  | [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9],
    [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10],
    [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] =>
    let (s2, c2) := mergeAdd3 l2 m0 0#32 0#32
    let (s3, c3) := mergeAdd3 l3 m1 0#32 c2
    let (s4, c4) := mergeAdd3 l4 m2 0#32 c3
    let (s5, c5) := mergeAdd3 l5 m3 h0 c4
    let (s6, c6) := mergeAdd3 l6 m4 h1 c5
    let (s7, c7) := mergeAdd3 l7 m5 h2 c6
    let (s8, c8) := mergeAdd3 l8 m6 h3 c7
    let (s9, c9) := mergeAdd3 l9 m7 h4 c8
    let (s10, c10) := mergeAdd3 0#32 m8 h5 c9
    let (s11, c11) := mergeAdd3 0#32 m9 h6 c10
    let (s12, c12) := mergeAdd3 0#32 m10 h7 c11
    let (s13, c13) := mergeAdd3 0#32 0#32 h8 c12
    let (s14, c14) := mergeAdd3 0#32 0#32 h9 c13
    let s15 := h10 + c14
    [l0, l1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]
  | _, _, _ => []

private theorem mul_split_8 (X t0 t1 t2 t3 t4 t5 t6 t7 : Nat) :
    X * (t0 + 2 ^ 32 * (t1 + 2 ^ 32 * (t2 + 2 ^ 32 * (t3 + 2 ^ 32 *
      (t4 + 2 ^ 32 * (t5 + 2 ^ 32 * (t6 + 2 ^ 32 * t7))))))) =
    (t0 + 2 ^ 32 * t1) * X +
    2 ^ 64 * (X * (t2 + 2 ^ 32 * (t3 + 2 ^ 32 * t4))) +
    2 ^ 160 * (X * (t5 + 2 ^ 32 * (t6 + 2 ^ 32 * t7))) := by
  grind

private theorem merge_c3 {s c a b d cin R L M H : Nat}
    (he : s + 2 ^ 32 * c = a + b + d + cin)
    (hr : R = c + L + M + H) :
    s + 2 ^ 32 * R = cin + (a + 2 ^ 32 * L) + (b + 2 ^ 32 * M) + (d + 2 ^ 32 * H) := by omega

private theorem merge_c3_fin {l0 l1 R L M H : Nat}
    (hr : R = L + M + H) :
    l0 + 2 ^ 32 * (l1 + 2 ^ 32 * R) =
      (l0 + 2 ^ 32 * (l1 + 2 ^ 32 * L)) + 2 ^ 64 * M + 2 ^ 64 * H := by omega

theorem mulLo2Merge16_exact {x t : List (BitVec 32)} (hx : x.length = 8) (ht : t.length = 8) :
    match t with
    | [t0, t1, t2, t3, t4, t5, t6, t7] =>
      let res := mulLo2Merge16 x t0 t1 (mul3Rows11 x t2 t3 t4) (mul3Rows11 x t5 t6 t7)
      res.length = 16 ∧ limbs32Val res = limbs32Val x * limbs32Val t
    | _ => True := by
  rcases t with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ht
  dsimp only
  have hlo := mul2RowsAux_exact t0 t1 x 0#32 0#32
  have hmid := mul3Rows11_exact hx t2 t3 t4
  have hhi := mul3Rows11_exact hx t5 t6 t7
  rcases hloEq : mul2RowsAux t0 t1 x 0#32 0#32 with
    _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, _ | ⟨l5, _ | ⟨l6, _ | ⟨l7, _ | ⟨l8, _ | ⟨l9,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try (rw [hloEq] at hlo; simp [hx] at hlo; done))
  rw [hloEq] at hlo
  rcases hmidEq : mul3Rows11 x t2 t3 t4 with
    _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | ⟨m7, _ | ⟨m8, _ | ⟨m9,
      _ | ⟨m10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try (rw [hmidEq] at hmid; simp at hmid; done))
  rw [hmidEq] at hmid
  rcases hhiEq : mul3Rows11 x t5 t6 t7 with
    _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | ⟨h8, _ | ⟨h9,
      _ | ⟨h10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try (rw [hhiEq] at hhi; simp at hhi; done))
  rw [hhiEq] at hhi
  have g2 := mergeAdd3_exact l2 m0 0#32 0#32
  rcases hm2 : mergeAdd3 l2 m0 0#32 0#32 with ⟨s2, c2⟩; rw [hm2] at g2
  have g3 := mergeAdd3_exact l3 m1 0#32 c2
  rcases hm3 : mergeAdd3 l3 m1 0#32 c2 with ⟨s3, c3⟩; rw [hm3] at g3
  have g4 := mergeAdd3_exact l4 m2 0#32 c3
  rcases hm4 : mergeAdd3 l4 m2 0#32 c3 with ⟨s4, c4⟩; rw [hm4] at g4
  have g5 := mergeAdd3_exact l5 m3 h0 c4
  rcases hm5 : mergeAdd3 l5 m3 h0 c4 with ⟨s5, c5⟩; rw [hm5] at g5
  have g6 := mergeAdd3_exact l6 m4 h1 c5
  rcases hm6 : mergeAdd3 l6 m4 h1 c5 with ⟨s6, c6⟩; rw [hm6] at g6
  have g7 := mergeAdd3_exact l7 m5 h2 c6
  rcases hm7 : mergeAdd3 l7 m5 h2 c6 with ⟨s7, c7⟩; rw [hm7] at g7
  have g8 := mergeAdd3_exact l8 m6 h3 c7
  rcases hm8 : mergeAdd3 l8 m6 h3 c7 with ⟨s8, c8⟩; rw [hm8] at g8
  have g9 := mergeAdd3_exact l9 m7 h4 c8
  rcases hm9 : mergeAdd3 l9 m7 h4 c8 with ⟨s9, c9⟩; rw [hm9] at g9
  have g10 := mergeAdd3_exact 0#32 m8 h5 c9
  rcases hm10 : mergeAdd3 0#32 m8 h5 c9 with ⟨s10, c10⟩; rw [hm10] at g10
  have g11 := mergeAdd3_exact 0#32 m9 h6 c10
  rcases hm11 : mergeAdd3 0#32 m9 h6 c10 with ⟨s11, c11⟩; rw [hm11] at g11
  have g12 := mergeAdd3_exact 0#32 m10 h7 c11
  rcases hm12 : mergeAdd3 0#32 m10 h7 c11 with ⟨s12, c12⟩; rw [hm12] at g12
  have g13 := mergeAdd3_exact 0#32 0#32 h8 c12
  rcases hm13 : mergeAdd3 0#32 0#32 h8 c12 with ⟨s13, c13⟩; rw [hm13] at g13
  have g14 := mergeAdd3_exact 0#32 0#32 h9 c13
  rcases hm14 : mergeAdd3 0#32 0#32 h9 c13 with ⟨s14, c14⟩; rw [hm14] at g14
  have hresEq : mulLo2Merge16 x t0 t1 [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
      [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] =
      [l0, l1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, h10 + c14] := by
    unfold mulLo2Merge16
    simp only [hloEq, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14]
  rw [hresEq]
  have hprodLt : limbs32Val x * limbs32Val [t0, t1, t2, t3, t4, t5, t6, t7] < 2 ^ 512 := by
    have hxLt := X25519_1Bio.limbs32Val_lt_pow x
    have htLt := X25519_1Bio.limbs32Val_lt_pow [t0, t1, t2, t3, t4, t5, t6, t7]
    rw [hx] at hxLt
    simp only [List.length_cons, List.length_nil] at htLt
    have := Nat.mul_le_mul (Nat.le_sub_one_of_lt hxLt) (Nat.le_sub_one_of_lt htLt)
    exact Nat.lt_of_le_of_lt this (by decide)
  have hdecomp : limbs32Val x * limbs32Val [t0, t1, t2, t3, t4, t5, t6, t7] =
      limbs32Val [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9] +
      2 ^ 64 * limbs32Val [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10] +
      2 ^ 160 * limbs32Val [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] := by
    rw [hlo.2, hmid.2, hhi.2]
    simp only [limbs32Val, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
    exact mul_split_8 (limbs32Val x) t0.toNat t1.toNat t2.toNat t3.toNat t4.toNat t5.toNat t6.toNat
      t7.toNat
  have hz : (0#32 : BitVec 32).toNat = 0 := rfl
  have f15 : h10.toNat + c14.toNat = c14.toNat + 0 + 0 + h10.toNat := by
    exact (Nat.add_comm _ _).trans (by simp)
  have f14 := merge_c3 g14.2 f15
  have f13 := merge_c3 g13.2 f14
  have f12 := merge_c3 g12.2 f13
  have f11 := merge_c3 g11.2 f12
  have f10 := merge_c3 g10.2 f11
  have f9 := merge_c3 g9.2 f10
  have f8 := merge_c3 g8.2 f9
  have f7 := merge_c3 g7.2 f8
  have f6 := merge_c3 g6.2 f7
  have f5 := merge_c3 g5.2 f6
  have f4 := merge_c3 g4.2 f5
  have f3 := merge_c3 g3.2 f4
  have f2 := merge_c3 g2.2 f3
  rw [hz, Nat.zero_add] at f2
  have hsumRaw := merge_c3_fin (l0 := l0.toNat) (l1 := l1.toNat) f2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hsumRaw
  have hsumEq : limbs32Val [l0, l1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14] +
      2 ^ 480 * (h10.toNat + c14.toNat) =
      limbs32Val [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9] +
      2 ^ 64 * limbs32Val [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10] +
      2 ^ 160 * limbs32Val [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] := by
    have hL : limbs32Val [l0, l1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14] +
        2 ^ 480 * (h10.toNat + c14.toNat) =
        l0.toNat + 2 ^ 32 * (l1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * (s3.toNat + 2 ^ 32 *
        (s4.toNat + 2 ^ 32 * (s5.toNat + 2 ^ 32 * (s6.toNat + 2 ^ 32 * (s7.toNat + 2 ^ 32 *
        (s8.toNat + 2 ^ 32 * (s9.toNat + 2 ^ 32 * (s10.toNat + 2 ^ 32 * (s11.toNat + 2 ^ 32 *
        (s12.toNat + 2 ^ 32 * (s13.toNat + 2 ^ 32 * (s14.toNat + 2 ^ 32 *
        (h10.toNat + c14.toNat))))))))))))))) := by
      simp only [limbs32Val, Nat.mul_zero, Nat.add_zero, Nat.mul_add, ← Nat.mul_assoc]
      simp only [Nat.add_assoc]
    have hR : (l0.toNat + 2 ^ 32 * (l1.toNat + 2 ^ 32 * (l2.toNat + 2 ^ 32 * (l3.toNat + 2 ^ 32 *
        (l4.toNat + 2 ^ 32 * (l5.toNat + 2 ^ 32 * (l6.toNat + 2 ^ 32 * (l7.toNat + 2 ^ 32 *
        (l8.toNat + 2 ^ 32 * l9.toNat))))))))) +
        2 ^ 64 * (m0.toNat + 2 ^ 32 * (m1.toNat + 2 ^ 32 * (m2.toNat + 2 ^ 32 * (m3.toNat + 2 ^ 32 *
        (m4.toNat + 2 ^ 32 * (m5.toNat + 2 ^ 32 * (m6.toNat + 2 ^ 32 * (m7.toNat + 2 ^ 32 *
        (m8.toNat + 2 ^ 32 * (m9.toNat + 2 ^ 32 * m10.toNat)))))))))) +
        2 ^ 64 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (h0.toNat + 2 ^ 32 * (h1.toNat + 2 ^ 32 *
        (h2.toNat + 2 ^ 32 * (h3.toNat + 2 ^ 32 * (h4.toNat + 2 ^ 32 * (h5.toNat + 2 ^ 32 *
        (h6.toNat + 2 ^ 32 * (h7.toNat + 2 ^ 32 * (h8.toNat + 2 ^ 32 * (h9.toNat + 2 ^ 32 *
        h10.toNat))))))))))))) =
        limbs32Val [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9] +
        2 ^ 64 * limbs32Val [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10] +
        2 ^ 160 * limbs32Val [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] := by
      simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
      rw [← Nat.mul_assoc (2 ^ 64), ← Nat.mul_assoc (2 ^ 64 * 2 ^ 32),
        ← Nat.mul_assoc (2 ^ 64 * 2 ^ 32 * 2 ^ 32)]
    exact hL.trans (hsumRaw.trans hR)
  have h15noWrap : h10.toNat + c14.toNat < 2 ^ 32 := by
    have : 2 ^ 480 * (h10.toNat + c14.toNat) < 2 ^ 512 := by
      rw [← hdecomp] at hsumEq
      exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (hsumEq.symm ▸ hprodLt)
    exact Nat.lt_of_mul_lt_mul_left (a := 2 ^ 480) this
  have h15 : (h10 + c14).toNat = h10.toNat + c14.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt h15noWrap]
  refine ⟨rfl, ?_⟩
  rw [hdecomp, ← hsumEq, ← h15]
  simp only [limbs32Val, Nat.mul_zero, Nat.add_zero, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

/-! ## 3. Canonical Field Reduction `feFreeze8` (C0 `fe_freeze`) & `cswap8` -/

def freezePass1 (xs : List (BitVec 32)) (cin : BitVec 32) : List (BitVec 32) × BitVec 32 :=
  match xs with
  | [] => ([], cin)
  | x :: rest =>
    let s := x + cin
    let c' : BitVec 32 := if s.ult cin then 1#32 else 0#32
    let (rs, cout) := freezePass1 rest c'
    (s :: rs, cout)

private theorem freezePass1_exact (xs : List (BitVec 32)) (cin : BitVec 32) :
    let (rs, cout) := freezePass1 xs cin
    rs.length = xs.length ∧ (xs ≠ [] → cout.toNat ≤ 1) ∧
    limbs32Val rs + 2 ^ (32 * xs.length) * cout.toNat = limbs32Val xs + cin.toNat := by
  induction xs generalizing cin with
  | nil => simp [freezePass1, limbs32Val]
  | cons x rest ih =>
    simp only [freezePass1]
    have h1 := bv32_add_carry_eq x cin
    have hc' : (if (x + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
        if (x + cin).ult cin then 1 else 0 := by split <;> rfl
    have hrec := ih (if (x + cin).ult cin then 1#32 else 0#32)
    rcases hfp : freezePass1 rest (if (x + cin).ult cin then 1#32 else 0#32) with ⟨rs, cout⟩
    rw [hfp] at hrec
    refine ⟨by simp [hrec.1], fun _ => ?_, ?_⟩
    · cases rest with
      | nil =>
        simp only [freezePass1, Prod.mk.injEq] at hfp
        rw [← hfp.2, hc']
        split <;> omega
      | cons _ _ => exact hrec.2.1 (by simp)
    · simp only [limbs32Val, List.length_cons]
      rw [show 32 * (rest.length + 1) = 32 + 32 * rest.length by omega, Nat.pow_add, Nat.mul_assoc]
      have := hrec.2.2
      rw [hc'] at this
      grind

/-- Exact BitVec model of C0's `fe_freeze`. -/
def feFreeze8 (a : List (BitVec 32)) : List (BitVec 32) :=
  match a with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let top := a7.ushiftRight 31
    let hi7 := (a7 <<< 1).ushiftRight 1
    let (p1lo, c1) := freezePass1 [a0, a1, a2, a3, a4, a5, a6] (top * 19#32)
    let p1 := p1lo ++ [hi7 + c1]
    let (p2raw, _) := freezePass1 p1 19#32
    let last := p2raw.getD 7 0#32
    let mask := last.sshiftRight 31
    let p2 := p2raw.take 7 ++ [(last <<< 1).ushiftRight 1]
    List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& mask)) p1 p2
  | _ => []

private theorem bv32_srai31_mask (x : BitVec 32) :
    x.sshiftRight 31 = if x.toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 := by
  have hx := x.isLt
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond, Int.shiftRight_eq_div_pow]
  split
  · have hlt : x.toNat < 2 ^ 31 := by omega
    simp only [hlt, ↓reduceIte, show (0#32 : BitVec 32).toInt = 0 from rfl]
    omega
  · have hge : ¬(x.toNat < 2 ^ 31) := by omega
    simp only [hge, ↓reduceIte, show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl]
    omega

private theorem zipWith_cmov_eq (xs ys : List (BitVec 32)) (hlen : xs.length = ys.length)
    (m : BitVec 32) (hm : m = 0#32 ∨ m = 0xffffffff#32) :
    List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& m)) xs ys =
      if m = 0#32 then xs else ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hhd : x ^^^ ((y ^^^ x) &&& m) = if m = 0#32 then x else y := by
        rcases hm with rfl | rfl <;> grind
      have htl := ih ys (by simpa using hlen)
      simp only [List.zipWith_cons_cons, hhd, htl]
      rcases hm with rfl | rfl <;> simp

theorem feFreeze8_exact {a : List (BitVec 32)} (ha : a.length = 8) :
    (feFreeze8 a).length = 8 ∧
    limbs32Val (feFreeze8 a) = limbs32Val a % p25519 := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  unfold feFreeze8
  dsimp only
  have ha7 := a7.isLt
  have htop : (a7.ushiftRight 31).toNat = a7.toNat / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hhi : ((a7 <<< 1).ushiftRight 1).toNat = a7.toNat % 2 ^ 31 := by
    have h1 : (a7 <<< 1).toNat = (a7.toNat * 2) % 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h2 : ((a7 <<< 1).ushiftRight 1).toNat = (a7 <<< 1).toNat / 2 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h2, h1]
    omega
  have hmul19 : (a7.ushiftRight 31 * 19#32).toNat = 19 * (a7.toNat / 2 ^ 31) := by
    rw [BitVec.toNat_mul, htop, show (19#32 : BitVec 32).toNat = 19 from rfl]
    omega
  have hp1 := freezePass1_exact [a0, a1, a2, a3, a4, a5, a6] (a7.ushiftRight 31 * 19#32)
  rcases hfp1 : freezePass1 [a0, a1, a2, a3, a4, a5, a6] (a7.ushiftRight 31 * 19#32) with ⟨p1lo, c1⟩
  rw [hfp1] at hp1
  dsimp only at hp1
  have hp1loLen : p1lo.length = 7 := by simpa using hp1.1
  have hc1 : c1.toNat ≤ 1 := hp1.2.1 (by simp)
  have h7p1 : (((a7 <<< 1).ushiftRight 1) + c1).toNat = a7.toNat % 2 ^ 31 + c1.toNat := by
    rw [BitVec.toNat_add, hhi]
    omega
  let p1 := p1lo ++ [(a7 <<< 1).ushiftRight 1 + c1]
  have hp1Len : p1.length = 8 := by simp [p1, hp1loLen]
  have hp1Val : limbs32Val p1 + p25519 * (a7.toNat / 2 ^ 31) =
      limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] := by
    have haSplit : limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] =
        limbs32Val [a0, a1, a2, a3, a4, a5, a6] + 2 ^ 224 * a7.toNat := by
      simp [limbs32Val]
      omega
    have hp1Split : limbs32Val p1 = limbs32Val p1lo + 2 ^ 224 * (((a7 <<< 1).ushiftRight 1) +
      c1).toNat := by
      rw [limbs32Val_append, hp1loLen]
      simp [limbs32Val]
    rw [hp1Split, haSplit, h7p1]
    have hloEq := hp1.2.2
    simp only [List.length_cons, List.length_nil] at hloEq
    rw [hmul19] at hloEq
    unfold p25519
    omega
  have hp1Bound : limbs32Val p1 < 2 ^ 255 + 2 ^ 224 := by
    have hloLt := X25519_1Bio.limbs32Val_lt_pow p1lo
    rw [hp1loLen] at hloLt
    have hp1Split : limbs32Val p1 = limbs32Val p1lo + 2 ^ 224 * (((a7 <<< 1).ushiftRight 1) +
      c1).toNat := by
      rw [limbs32Val_append, hp1loLen]
      simp [limbs32Val]
    rw [hp1Split, h7p1]
    omega
  have hp2 := freezePass1_exact p1 19#32
  rcases hfp2 : freezePass1 p1 19#32 with ⟨p2raw, c2⟩
  rw [hfp2] at hp2
  dsimp only at hp2
  have hp2RawLen : p2raw.length = 8 := by rw [hp2.1, hp1Len]
  have hc2zero : c2.toNat = 0 := by
    have h2eq := hp2.2.2
    rw [hp1Len, show (19#32 : BitVec 32).toNat = 19 from rfl] at h2eq
    change limbs32Val p2raw + 2 ^ 256 * c2.toNat = limbs32Val p1 + 19 at h2eq
    omega
  have hp2RawVal : limbs32Val p2raw = limbs32Val p1 + 19 := by
    have h2eq := hp2.2.2
    rw [hp1Len, hc2zero, show (19#32 : BitVec 32).toNat = 19 from rfl] at h2eq
    omega
  have hp2Split : p2raw = p2raw.take 7 ++ [p2raw.getD 7 0#32] := by
    rcases p2raw with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try cases hp2RawLen
    rfl
  let last := p2raw.getD 7 0#32
  have hp2RawSplit : limbs32Val p2raw = limbs32Val (p2raw.take 7) + 2 ^ 224 * last.toNat := by
    conv => lhs; rw [hp2Split]
    rw [limbs32Val_append, List.length_take, hp2RawLen]
    simp [limbs32Val, last]
  have hlastLt : (p2raw.take 7).length = 7 := by simp [hp2RawLen]
  have htakeLt : limbs32Val (p2raw.take 7) < 2 ^ 224 := by
    simpa [hlastLt] using X25519_1Bio.limbs32Val_lt_pow (p2raw.take 7)
  have hlastStrip : ((last <<< 1).ushiftRight 1).toNat = last.toNat % 2 ^ 31 := by
    have h1 : (last <<< 1).toNat = (last.toNat * 2) % 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h2 : ((last <<< 1).ushiftRight 1).toNat = (last <<< 1).toNat / 2 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h2, h1]
    have := last.isLt
    omega
  let p2 := p2raw.take 7 ++ [(last <<< 1).ushiftRight 1]
  have hp2Len : p2.length = 8 := by simp [p2, hlastLt]
  have hp2Val : limbs32Val p2 = limbs32Val (p2raw.take 7) + 2 ^ 224 * (last.toNat % 2 ^ 31) := by
    rw [limbs32Val_append, hlastLt]
    simp only [limbs32Val, Nat.mul_zero, Nat.add_zero, hlastStrip]
  have hmaskEq := bv32_srai31_mask last
  have hmaskOr : last.sshiftRight 31 = 0#32 ∨ last.sshiftRight 31 = 0xffffffff#32 := by
    rw [hmaskEq]
    split <;> simp
  have hzip := zipWith_cmov_eq p1 p2 (hp1Len.trans hp2Len.symm) (last.sshiftRight 31) hmaskOr
  change (List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& last.sshiftRight 31)) p1 p2).length = 8 ∧
    limbs32Val (List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& last.sshiftRight 31)) p1 p2) =
      limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] % p25519
  rw [hzip, hmaskEq]
  have hp1Mod : limbs32Val p1 % p25519 = limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] % p25519 := by
    rw [← hp1Val, Nat.add_mul_mod_self_left]
  by_cases hlt : last.toNat < 2 ^ 31
  · simp only [hlt, ↓reduceIte]
    have hp1LtP : limbs32Val p1 < p25519 := by
      unfold p25519
      omega
    exact ⟨hp1Len, (Nat.mod_eq_of_lt hp1LtP).symm.trans hp1Mod⟩
  · have hne : ¬((0xffffffff#32 : BitVec 32) = 0#32) := by decide
    simp only [hlt, ↓reduceIte, hne]
    have hp2Eq : limbs32Val p2 + p25519 = limbs32Val p1 := by
      have := last.isLt
      unfold p25519
      omega
    have hp2LtP : limbs32Val p2 < p25519 := by
      unfold p25519
      omega
    refine ⟨hp2Len, ?_⟩
    rw [← hp1Mod, ← hp2Eq, Nat.add_mod_right, Nat.mod_eq_of_lt hp2LtP]

/-- Constant-time 8-word conditional swap helper. -/
def cswap8 (mask : BitVec 32) (a b : List (BitVec 32)) : List (BitVec 32) :=
  List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& mask)) a b

theorem cswap8_eq {a b : List (BitVec 32)} (h : a.length = b.length) {mask : BitVec 32}
    (hm : mask = 0#32 ∨ mask = 0xffffffff#32) :
    cswap8 mask a b = if mask = 0#32 then a else b :=
  zipWith_cmov_eq a b h mask hm

/-! ## 4. 16-Column Rotating Comba Squaring `combaSqr16` (All 4 Cores `fe_sqr`) -/

def sqrCmac (x y c0 c1 c2 : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let lo := x * y
  let hi := bv32Mulhu x y
  let c0' := c0 + lo
  let s0 : BitVec 32 := if c0'.ult lo then 1#32 else 0#32
  let c1a := c1 + hi
  let s1 : BitVec 32 := if c1a.ult hi then 1#32 else 0#32
  let c1' := c1a + s0
  let s2 : BitVec 32 := if c1'.ult s0 then 1#32 else 0#32
  (c0', c1', c2 + s1 + s2)

def sqrCmacFirst (x y c0 c1 : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let lo := x * y
  let hi := bv32Mulhu x y
  let c0' := c0 + lo
  let s0 : BitVec 32 := if c0'.ult lo then 1#32 else 0#32
  let c1a := c1 + hi
  let s1 : BitVec 32 := if c1a.ult hi then 1#32 else 0#32
  let c1' := c1a + s0
  let s2 : BitVec 32 := if c1'.ult s0 then 1#32 else 0#32
  (c0', c1', s1 + s2)

def sqrCmacNoC2 (x y c0 c1 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo := x * y
  let hi := bv32Mulhu x y
  let c0' := c0 + lo
  let s0 : BitVec 32 := if c0'.ult lo then 1#32 else 0#32
  (c0', c1 + hi + s0)

def sqrCmacC1z (x y c0 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo := x * y
  let hi := bv32Mulhu x y
  let c0' := c0 + lo
  let s0 : BitVec 32 := if c0'.ult lo then 1#32 else 0#32
  (c0', hi + s0)

def sqrFinOdd (c0 dbl sqC : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let dbl' := c0.ushiftRight 31
  let c0d := (c0 <<< 1) + dbl
  let out := c0d + sqC
  let sqC' : BitVec 32 := if out.ult sqC then 1#32 else 0#32
  (out, dbl', sqC')

def sqrFinEven (ai c0 dbl sqC : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let pLo := ai * ai
  let pHi := bv32Mulhu ai ai
  let dbl' := c0.ushiftRight 31
  let c0d := (c0 <<< 1) + dbl
  let s1 := pLo + sqC
  let ca : BitVec 32 := if s1.ult sqC then 1#32 else 0#32
  let out := s1 + c0d
  let cb : BitVec 32 := if out.ult c0d then 1#32 else 0#32
  (out, dbl', pHi + ca + cb)

/-- Exact BitVec model of 16-column rotating Comba `fe_sqr` across all 4 cores. -/
def combaSqr16 (a : List (BitVec 32)) : List (BitVec 32) :=
  match a with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let (r1, d1, sq1) := sqrFinOdd (a0 * a1) 0#32 (bv32Mulhu a0 a0)
    let (c2_0, c2_1) := sqrCmacNoC2 a0 a2 (bv32Mulhu a0 a1) 0#32
    let (r2, d2, sq2) := sqrFinEven a1 c2_0 d1 sq1
    let (c3a_0, c3a_1) := sqrCmacC1z a0 a3 c2_1
    let (c3_0, c3_1, c3_2) := sqrCmacFirst a1 a2 c3a_0 c3a_1
    let (r3, d3, sq3) := sqrFinOdd c3_0 d2 sq2
    let (c4a_0, c4a_1, c4a_2) := sqrCmacFirst a0 a4 c3_1 c3_2
    let (c4_0, c4_1, c4_2) := sqrCmac a1 a3 c4a_0 c4a_1 c4a_2
    let (r4, d4, sq4) := sqrFinEven a2 c4_0 d3 sq3
    let (c5a_0, c5a_1, c5a_2) := sqrCmacFirst a0 a5 c4_1 c4_2
    let (c5b_0, c5b_1, c5b_2) := sqrCmac a1 a4 c5a_0 c5a_1 c5a_2
    let (c5_0, c5_1, c5_2) := sqrCmac a2 a3 c5b_0 c5b_1 c5b_2
    let (r5, d5, sq5) := sqrFinOdd c5_0 d4 sq4
    let (c6a_0, c6a_1, c6a_2) := sqrCmacFirst a0 a6 c5_1 c5_2
    let (c6b_0, c6b_1, c6b_2) := sqrCmac a1 a5 c6a_0 c6a_1 c6a_2
    let (c6_0, c6_1, c6_2) := sqrCmac a2 a4 c6b_0 c6b_1 c6b_2
    let (r6, d6, sq6) := sqrFinEven a3 c6_0 d5 sq5
    let (c7a_0, c7a_1, c7a_2) := sqrCmacFirst a0 a7 c6_1 c6_2
    let (c7b_0, c7b_1, c7b_2) := sqrCmac a1 a6 c7a_0 c7a_1 c7a_2
    let (c7c_0, c7c_1, c7c_2) := sqrCmac a2 a5 c7b_0 c7b_1 c7b_2
    let (c7_0, c7_1, c7_2) := sqrCmac a3 a4 c7c_0 c7c_1 c7c_2
    let (r7, d7, sq7) := sqrFinOdd c7_0 d6 sq6
    let (c8a_0, c8a_1, c8a_2) := sqrCmacFirst a1 a7 c7_1 c7_2
    let (c8b_0, c8b_1, c8b_2) := sqrCmac a2 a6 c8a_0 c8a_1 c8a_2
    let (c8_0, c8_1, c8_2) := sqrCmac a3 a5 c8b_0 c8b_1 c8b_2
    let (r8, d8, sq8) := sqrFinEven a4 c8_0 d7 sq7
    let (c9a_0, c9a_1, c9a_2) := sqrCmacFirst a2 a7 c8_1 c8_2
    let (c9b_0, c9b_1, c9b_2) := sqrCmac a3 a6 c9a_0 c9a_1 c9a_2
    let (c9_0, c9_1, c9_2) := sqrCmac a4 a5 c9b_0 c9b_1 c9b_2
    let (r9, d9, sq9) := sqrFinOdd c9_0 d8 sq8
    let (c10a_0, c10a_1, c10a_2) := sqrCmacFirst a3 a7 c9_1 c9_2
    let (c10_0, c10_1, c10_2) := sqrCmac a4 a6 c10a_0 c10a_1 c10a_2
    let (r10, d10, sq10) := sqrFinEven a5 c10_0 d9 sq9
    let (c11a_0, c11a_1, c11a_2) := sqrCmacFirst a4 a7 c10_1 c10_2
    let (c11_0, c11_1, c11_2) := sqrCmac a5 a6 c11a_0 c11a_1 c11a_2
    let (r11, d11, sq11) := sqrFinOdd c11_0 d10 sq10
    let (c12_0, c12_1) := sqrCmacNoC2 a5 a7 c11_1 c11_2
    let (r12, d12, sq12) := sqrFinEven a6 c12_0 d11 sq11
    let (c13_0, c13_1) := sqrCmacC1z a6 a7 c12_1
    let (r13, d13, sq13) := sqrFinOdd c13_0 d12 sq12
    let (r14, d14, sq14) := sqrFinEven a7 c13_1 d13 sq13
    [a0 * a0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, sq14 + d14]
  | _ => []

private theorem sqrCmac_spec (x y c0 c1 c2 : BitVec 32) (h : c2.toNat + 2 < 2 ^ 32) :
    let t := sqrCmac x y c0 c1 c2
    t.2.2.toNat ≤ c2.toNat + 2 ∧
    t.1.toNat + 2 ^ 32 * t.2.1.toNat + 2 ^ 64 * t.2.2.toNat =
      c0.toNat + 2 ^ 32 * c1.toNat + 2 ^ 64 * c2.toNat + x.toNat * y.toNat :=
  sqr_cmac_arith x y c0 c1 c2 h

private theorem sqrCmacFirst_spec (x y c0 c1 : BitVec 32) :
    let t := sqrCmacFirst x y c0 c1
    t.2.2.toNat ≤ 2 ∧
    t.1.toNat + 2 ^ 32 * t.2.1.toNat + 2 ^ 64 * t.2.2.toNat =
      c0.toNat + 2 ^ 32 * c1.toNat + x.toNat * y.toNat :=
  sqr_cmac_first_arith x y c0 c1

private theorem sqrCmacNoC2_spec (x y c0 c1 : BitVec 32)
    (h : c0.toNat + 2 ^ 32 * c1.toNat + x.toNat * y.toNat < 2 ^ 64) :
    let t := sqrCmacNoC2 x y c0 c1
    t.1.toNat + 2 ^ 32 * t.2.toNat = c0.toNat + 2 ^ 32 * c1.toNat + x.toNat * y.toNat :=
  sqr_cmac_noc2_arith x y c0 c1 h

private theorem sqrCmacC1z_spec (x y c0 : BitVec 32) :
    let t := sqrCmacC1z x y c0
    t.1.toNat + 2 ^ 32 * t.2.toNat = c0.toNat + x.toNat * y.toNat :=
  sqr_cmac_c1z_arith x y c0

private theorem sqrFinOdd_spec (c0 dbl sqC : BitVec 32) (hdbl : dbl.toNat ≤ 1) :
    let t := sqrFinOdd c0 dbl sqC
    t.2.1.toNat ≤ 1 ∧ t.2.2.toNat ≤ 1 ∧
    t.1.toNat + 2 ^ 32 * (t.2.1.toNat + t.2.2.toNat) = 2 * c0.toNat + dbl.toNat + sqC.toNat :=
  sqr_fin_odd_arith c0 dbl sqC hdbl

private theorem sqrFinEven_spec (ai c0 dbl sqC : BitVec 32)
    (hdbl : dbl.toNat ≤ 1) (hsq : sqC.toNat ≤ 1) :
    let t := sqrFinEven ai c0 dbl sqC
    t.2.1.toNat ≤ 1 ∧
    t.1.toNat + 2 ^ 32 * (t.2.1.toNat + t.2.2.toNat) =
      ai.toNat * ai.toNat + 2 * c0.toNat + dbl.toNat + sqC.toNat :=
  sqr_fin_even_arith ai c0 dbl sqC hdbl hsq

private theorem comba_e_even1 {r d sq c1 c0 a p d0 sq0 cin0 : Nat}
    (hfin : r + 2 ^ 32 * (d + sq) = a + 2 * c0 + d0 + sq0)
    (hcm : c0 + 2 ^ 32 * c1 = cin0 + p) :
    r + 2 ^ 32 * (d + sq + 2 * c1) = a + 2 * p + (d0 + sq0) + 2 * cin0 := by omega

private theorem comba_e_odd2 {r d sq c0 c1 c2 a0 a1 p1 p2 d0 sq0 cin0 : Nat}
    (hfin : r + 2 ^ 32 * (d + sq) = 2 * c0 + d0 + sq0)
    (h1 : a0 + 2 ^ 32 * a1 = cin0 + p1)
    (h2 : c0 + 2 ^ 32 * c1 + 2 ^ 64 * c2 = a0 + 2 ^ 32 * a1 + p2) :
    r + 2 ^ 32 * (d + sq + 2 * (c1 + 2 ^ 32 * c2)) =
      2 * (p1 + p2) + (d0 + sq0) + 2 * cin0 := by omega

private theorem comba_e_odd2_3 {r d sq c0 c1 c2 a0 a1 a2 p1 p2 d0 sq0 cin0 : Nat}
    (hfin : r + 2 ^ 32 * (d + sq) = 2 * c0 + d0 + sq0)
    (h1 : a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 = cin0 + p1)
    (h2 : c0 + 2 ^ 32 * c1 + 2 ^ 64 * c2 = a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 + p2) :
    r + 2 ^ 32 * (d + sq + 2 * (c1 + 2 ^ 32 * c2)) =
      2 * (p1 + p2) + (d0 + sq0) + 2 * cin0 := by omega

private theorem comba_e_even2 {r d sq c0 c1 c2 a0 a1 a2 diag p1 p2 d0 sq0 cin0 : Nat}
    (hfin : r + 2 ^ 32 * (d + sq) = diag + 2 * c0 + d0 + sq0)
    (h1 : a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 = cin0 + p1)
    (h2 : c0 + 2 ^ 32 * c1 + 2 ^ 64 * c2 = a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 + p2) :
    r + 2 ^ 32 * (d + sq + 2 * (c1 + 2 ^ 32 * c2)) =
      diag + 2 * (p1 + p2) + (d0 + sq0) + 2 * cin0 := by omega

private theorem comba_e_odd3 {r d sq c0 c1 c2 a0 a1 a2 b0 b1 b2 p1 p2 p3 d0 sq0 cin0 : Nat}
    (hfin : r + 2 ^ 32 * (d + sq) = 2 * c0 + d0 + sq0)
    (h1 : a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 = cin0 + p1)
    (h2 : b0 + 2 ^ 32 * b1 + 2 ^ 64 * b2 = a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 + p2)
    (h3 : c0 + 2 ^ 32 * c1 + 2 ^ 64 * c2 = b0 + 2 ^ 32 * b1 + 2 ^ 64 * b2 + p3) :
    r + 2 ^ 32 * (d + sq + 2 * (c1 + 2 ^ 32 * c2)) =
      2 * (p1 + p2 + p3) + (d0 + sq0) + 2 * cin0 := by omega

private theorem comba_e_even3 {r d sq c0 c1 c2 a0 a1 a2 b0 b1 b2 diag p1 p2 p3 d0 sq0 cin0 : Nat}
    (hfin : r + 2 ^ 32 * (d + sq) = diag + 2 * c0 + d0 + sq0)
    (h1 : a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 = cin0 + p1)
    (h2 : b0 + 2 ^ 32 * b1 + 2 ^ 64 * b2 = a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 + p2)
    (h3 : c0 + 2 ^ 32 * c1 + 2 ^ 64 * c2 = b0 + 2 ^ 32 * b1 + 2 ^ 64 * b2 + p3) :
    r + 2 ^ 32 * (d + sq + 2 * (c1 + 2 ^ 32 * c2)) =
      diag + 2 * (p1 + p2 + p3) + (d0 + sq0) + 2 * cin0 := by omega

private theorem comba_e_odd4
    {r d sq c0 c1 c2 a0 a1 a2 b0 b1 b2 x0 x1 x2 p1 p2 p3 p4 d0 sq0 cin0 : Nat}
    (hfin : r + 2 ^ 32 * (d + sq) = 2 * c0 + d0 + sq0)
    (h1 : a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 = cin0 + p1)
    (h2 : b0 + 2 ^ 32 * b1 + 2 ^ 64 * b2 = a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 + p2)
    (h3 : x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 = b0 + 2 ^ 32 * b1 + 2 ^ 64 * b2 + p3)
    (h4 : c0 + 2 ^ 32 * c1 + 2 ^ 64 * c2 = x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + p4) :
    r + 2 ^ 32 * (d + sq + 2 * (c1 + 2 ^ 32 * c2)) =
      2 * (p1 + p2 + p3 + p4) + (d0 + sq0) + 2 * cin0 := by omega

private theorem le2_lt {x : Nat} (h : x ≤ 2) : x + 2 < 2 ^ 32 := by omega
private theorem le4_lt {x y : Nat} (h1 : x ≤ 2) (h2 : y ≤ x + 2) : y + 2 < 2 ^ 32 := by omega
private theorem le6_lt {x y z : Nat} (h1 : x ≤ 2) (h2 : y ≤ x + 2) (h3 : z ≤ y + 2) :
    z + 2 < 2 ^ 32 := by omega

private theorem comba_hb10 {a0 a1 a2 c9_1 c9_2 p1 p2 : Nat}
    (hs : a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 = c9_1 + 2 ^ 32 * c9_2 + p1 + p2)
    (hc9_1 : c9_1 < 2 ^ 32) (hc9_2 : c9_2 ≤ 6)
    (hp1 : p1 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1)) (hp2 : p2 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1)) :
    a1 + 2 ^ 32 * a2 < 2 * 2 ^ 32 + 5 := by omega

private theorem comba_hb11 {a0 a1 a2 c10_1 c10_2 p1 p2 : Nat}
    (hs : a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 = c10_1 + 2 ^ 32 * c10_2 + p1 + p2)
    (hc10 : c10_1 + 2 ^ 32 * c10_2 < 2 * 2 ^ 32 + 5)
    (hp1 : p1 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1)) (hp2 : p2 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1)) :
    a1 + 2 ^ 32 * a2 < 2 * 2 ^ 32 - 1 := by omega

private theorem comba_hc11 {x p : Nat} (hx : x < 2 * 2 ^ 32 - 1)
    (hp : p ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1)) : x + p < 2 ^ 64 := by omega

private theorem comba_e1 {r d sq h01 p01 prod01 h00 : Nat}
    (hf : r + 2 ^ 32 * (d + sq) = 2 * p01 + 0 + h00)
    (hm : p01 + 2 ^ 32 * h01 = prod01) :
    r + 2 ^ 32 * (d + sq + 2 * h01) = 2 * prod01 + h00 := by omega

private theorem comba_e13 {r d sq c1 c0 p d0 sq0 cin0 : Nat}
    (hf : r + 2 ^ 32 * (d + sq) = 2 * c0 + d0 + sq0)
    (hm : c0 + 2 ^ 32 * c1 = cin0 + p) :
    r + 2 ^ 32 * (d + sq + 2 * c1) = 2 * p + (d0 + sq0) + 2 * cin0 := by omega

private theorem mul_pow32_le_15 (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 x : Nat) :
    2 ^ 480 * x ≤
      r0 + 2 ^ 32 * (r1 + 2 ^ 32 * (r2 + 2 ^ 32 * (r3 + 2 ^ 32 * (r4 + 2 ^ 32 *
      (r5 + 2 ^ 32 * (r6 + 2 ^ 32 * (r7 + 2 ^ 32 * (r8 + 2 ^ 32 * (r9 + 2 ^ 32 *
      (r10 + 2 ^ 32 * (r11 + 2 ^ 32 * (r12 + 2 ^ 32 * (r13 + 2 ^ 32 *
      (r14 + 2 ^ 32 * x)))))))))))))) := by
  have h : ∀ (k a y : Nat), 2 ^ (32 * k) * x ≤ y → 2 ^ (32 * (k + 1)) * x ≤ a + 2 ^ 32 * y := by
    intro k a y hy
    rw [show 32 * (k + 1) = 32 + 32 * k by omega, Nat.pow_add, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hy) (Nat.le_add_left _ _)
  exact h 14 r0 _ (h 13 r1 _ (h 12 r2 _ (h 11 r3 _ (h 10 r4 _ (h 9 r5 _ (h 8 r6 _
    (h 7 r7 _ (h 6 r8 _ (h 5 r9 _ (h 4 r10 _ (h 3 r11 _ (h 2 r12 _ (h 1 r13 _
      (h 0 r14 x (by simp)))))))))))))))

private theorem comba_e14 {r d sq p c d0 sq0 : Nat}
    (hf : r + 2 ^ 32 * (d + sq) = p + 2 * c + d0 + sq0) :
    r + 2 ^ 32 * (d + sq) = p + (d0 + sq0) + 2 * c := by omega

theorem combaSqr16_exact {a : List (BitVec 32)} (ha : a.length = 8) :
    (combaSqr16 a).length = 16 ∧
    limbs32Val (combaSqr16 a) = limbs32Val a * limbs32Val a := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  have hprod : ∀ x y : BitVec 32, x.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    fun x y => Nat.mul_le_mul (Nat.le_sub_one_of_lt x.isLt) (Nat.le_sub_one_of_lt y.isLt)
  have hm00 := bv32Mulhu_exact a0 a0
  have hm01 := bv32Mulhu_exact a0 a1
  have hz0 : (0#32 : BitVec 32).toNat = 0 := rfl
  -- Col 1
  have hf1 := sqrFinOdd_spec (a0 * a1) 0#32 (bv32Mulhu a0 a0) (by decide)
  rcases h1 : sqrFinOdd (a0 * a1) 0#32 (bv32Mulhu a0 a0) with ⟨r1, d1, sq1⟩
  rw [h1] at hf1
  -- Col 2
  have h2m := sqrCmacNoC2_spec a0 a2 (bv32Mulhu a0 a1) 0#32 (by
    have := hprod a0 a2; have := (bv32Mulhu a0 a1).isLt; omega)
  rcases h2 : sqrCmacNoC2 a0 a2 (bv32Mulhu a0 a1) 0#32 with ⟨c2_0, c2_1⟩
  rw [h2] at h2m
  have hf2 := sqrFinEven_spec a1 c2_0 d1 sq1 hf1.1 hf1.2.1
  rcases h2f : sqrFinEven a1 c2_0 d1 sq1 with ⟨r2, d2, sq2⟩
  rw [h2f] at hf2
  -- Col 3
  have h3a := sqrCmacC1z_spec a0 a3 c2_1
  rcases h3aE : sqrCmacC1z a0 a3 c2_1 with ⟨c3a_0, c3a_1⟩
  rw [h3aE] at h3a
  have h3b := sqrCmacFirst_spec a1 a2 c3a_0 c3a_1
  rcases h3bE : sqrCmacFirst a1 a2 c3a_0 c3a_1 with ⟨c3_0, c3_1, c3_2⟩
  rw [h3bE] at h3b
  have hf3 := sqrFinOdd_spec c3_0 d2 sq2 hf2.1
  rcases h3f : sqrFinOdd c3_0 d2 sq2 with ⟨r3, d3, sq3⟩
  rw [h3f] at hf3
  -- Col 4
  have h4a := sqrCmacFirst_spec a0 a4 c3_1 c3_2
  rcases h4aE : sqrCmacFirst a0 a4 c3_1 c3_2 with ⟨c4a_0, c4a_1, c4a_2⟩
  rw [h4aE] at h4a
  have h4b := sqrCmac_spec a1 a3 c4a_0 c4a_1 c4a_2 (le2_lt h4a.1)
  rcases h4bE : sqrCmac a1 a3 c4a_0 c4a_1 c4a_2 with ⟨c4_0, c4_1, c4_2⟩
  rw [h4bE] at h4b
  have hf4 := sqrFinEven_spec a2 c4_0 d3 sq3 hf3.1 hf3.2.1
  rcases h4f : sqrFinEven a2 c4_0 d3 sq3 with ⟨r4, d4, sq4⟩
  rw [h4f] at hf4
  -- Col 5
  have h5a := sqrCmacFirst_spec a0 a5 c4_1 c4_2
  rcases h5aE : sqrCmacFirst a0 a5 c4_1 c4_2 with ⟨c5a_0, c5a_1, c5a_2⟩
  rw [h5aE] at h5a
  have h5b := sqrCmac_spec a1 a4 c5a_0 c5a_1 c5a_2 (le2_lt h5a.1)
  rcases h5bE : sqrCmac a1 a4 c5a_0 c5a_1 c5a_2 with ⟨c5b_0, c5b_1, c5b_2⟩
  rw [h5bE] at h5b
  have h5c := sqrCmac_spec a2 a3 c5b_0 c5b_1 c5b_2 (le4_lt h5a.1 h5b.1)
  rcases h5cE : sqrCmac a2 a3 c5b_0 c5b_1 c5b_2 with ⟨c5_0, c5_1, c5_2⟩
  rw [h5cE] at h5c
  have hf5 := sqrFinOdd_spec c5_0 d4 sq4 hf4.1
  rcases h5f : sqrFinOdd c5_0 d4 sq4 with ⟨r5, d5, sq5⟩
  rw [h5f] at hf5
  -- Col 6
  have h6a := sqrCmacFirst_spec a0 a6 c5_1 c5_2
  rcases h6aE : sqrCmacFirst a0 a6 c5_1 c5_2 with ⟨c6a_0, c6a_1, c6a_2⟩
  rw [h6aE] at h6a
  have h6b := sqrCmac_spec a1 a5 c6a_0 c6a_1 c6a_2 (le2_lt h6a.1)
  rcases h6bE : sqrCmac a1 a5 c6a_0 c6a_1 c6a_2 with ⟨c6b_0, c6b_1, c6b_2⟩
  rw [h6bE] at h6b
  have h6c := sqrCmac_spec a2 a4 c6b_0 c6b_1 c6b_2 (le4_lt h6a.1 h6b.1)
  rcases h6cE : sqrCmac a2 a4 c6b_0 c6b_1 c6b_2 with ⟨c6_0, c6_1, c6_2⟩
  rw [h6cE] at h6c
  have hf6 := sqrFinEven_spec a3 c6_0 d5 sq5 hf5.1 hf5.2.1
  rcases h6f : sqrFinEven a3 c6_0 d5 sq5 with ⟨r6, d6, sq6⟩
  rw [h6f] at hf6
  -- Col 7
  have h7a := sqrCmacFirst_spec a0 a7 c6_1 c6_2
  rcases h7aE : sqrCmacFirst a0 a7 c6_1 c6_2 with ⟨c7a_0, c7a_1, c7a_2⟩
  rw [h7aE] at h7a
  have h7b := sqrCmac_spec a1 a6 c7a_0 c7a_1 c7a_2 (le2_lt h7a.1)
  rcases h7bE : sqrCmac a1 a6 c7a_0 c7a_1 c7a_2 with ⟨c7b_0, c7b_1, c7b_2⟩
  rw [h7bE] at h7b
  have h7c := sqrCmac_spec a2 a5 c7b_0 c7b_1 c7b_2 (le4_lt h7a.1 h7b.1)
  rcases h7cE : sqrCmac a2 a5 c7b_0 c7b_1 c7b_2 with ⟨c7c_0, c7c_1, c7c_2⟩
  rw [h7cE] at h7c
  have h7d := sqrCmac_spec a3 a4 c7c_0 c7c_1 c7c_2 (le6_lt h7a.1 h7b.1 h7c.1)
  rcases h7dE : sqrCmac a3 a4 c7c_0 c7c_1 c7c_2 with ⟨c7_0, c7_1, c7_2⟩
  rw [h7dE] at h7d
  have hf7 := sqrFinOdd_spec c7_0 d6 sq6 hf6.1
  rcases h7f : sqrFinOdd c7_0 d6 sq6 with ⟨r7, d7, sq7⟩
  rw [h7f] at hf7
  -- Col 8
  have h8a := sqrCmacFirst_spec a1 a7 c7_1 c7_2
  rcases h8aE : sqrCmacFirst a1 a7 c7_1 c7_2 with ⟨c8a_0, c8a_1, c8a_2⟩
  rw [h8aE] at h8a
  have h8b := sqrCmac_spec a2 a6 c8a_0 c8a_1 c8a_2 (le2_lt h8a.1)
  rcases h8bE : sqrCmac a2 a6 c8a_0 c8a_1 c8a_2 with ⟨c8b_0, c8b_1, c8b_2⟩
  rw [h8bE] at h8b
  have h8c := sqrCmac_spec a3 a5 c8b_0 c8b_1 c8b_2 (le4_lt h8a.1 h8b.1)
  rcases h8cE : sqrCmac a3 a5 c8b_0 c8b_1 c8b_2 with ⟨c8_0, c8_1, c8_2⟩
  rw [h8cE] at h8c
  have hf8 := sqrFinEven_spec a4 c8_0 d7 sq7 hf7.1 hf7.2.1
  rcases h8f : sqrFinEven a4 c8_0 d7 sq7 with ⟨r8, d8, sq8⟩
  rw [h8f] at hf8
  -- Col 9
  have h9a := sqrCmacFirst_spec a2 a7 c8_1 c8_2
  rcases h9aE : sqrCmacFirst a2 a7 c8_1 c8_2 with ⟨c9a_0, c9a_1, c9a_2⟩
  rw [h9aE] at h9a
  have h9b := sqrCmac_spec a3 a6 c9a_0 c9a_1 c9a_2 (le2_lt h9a.1)
  rcases h9bE : sqrCmac a3 a6 c9a_0 c9a_1 c9a_2 with ⟨c9b_0, c9b_1, c9b_2⟩
  rw [h9bE] at h9b
  have h9c := sqrCmac_spec a4 a5 c9b_0 c9b_1 c9b_2 (le4_lt h9a.1 h9b.1)
  rcases h9cE : sqrCmac a4 a5 c9b_0 c9b_1 c9b_2 with ⟨c9_0, c9_1, c9_2⟩
  rw [h9cE] at h9c
  have hf9 := sqrFinOdd_spec c9_0 d8 sq8 hf8.1
  rcases h9f : sqrFinOdd c9_0 d8 sq8 with ⟨r9, d9, sq9⟩
  rw [h9f] at hf9
  -- Col 10
  have h10a := sqrCmacFirst_spec a3 a7 c9_1 c9_2
  rcases h10aE : sqrCmacFirst a3 a7 c9_1 c9_2 with ⟨c10a_0, c10a_1, c10a_2⟩
  rw [h10aE] at h10a
  have h10b := sqrCmac_spec a4 a6 c10a_0 c10a_1 c10a_2 (le2_lt h10a.1)
  rcases h10bE : sqrCmac a4 a6 c10a_0 c10a_1 c10a_2 with ⟨c10_0, c10_1, c10_2⟩
  rw [h10bE] at h10b
  have hf10 := sqrFinEven_spec a5 c10_0 d9 sq9 hf9.1 hf9.2.1
  rcases h10f : sqrFinEven a5 c10_0 d9 sq9 with ⟨r10, d10, sq10⟩
  rw [h10f] at hf10
  -- Col 11
  have h11a := sqrCmacFirst_spec a4 a7 c10_1 c10_2
  rcases h11aE : sqrCmacFirst a4 a7 c10_1 c10_2 with ⟨c11a_0, c11a_1, c11a_2⟩
  rw [h11aE] at h11a
  have h11b := sqrCmac_spec a5 a6 c11a_0 c11a_1 c11a_2 (le2_lt h11a.1)
  rcases h11bE : sqrCmac a5 a6 c11a_0 c11a_1 c11a_2 with ⟨c11_0, c11_1, c11_2⟩
  rw [h11bE] at h11b
  have hf11 := sqrFinOdd_spec c11_0 d10 sq10 hf10.1
  rcases h11f : sqrFinOdd c11_0 d10 sq10 with ⟨r11, d11, sq11⟩
  rw [h11f] at hf11
  -- Col 12 (isolated 1-step carry bound chain — zero context pollution!)
  have hc9_2 : c9_2.toNat ≤ 6 :=
    Nat.le_trans h9c.1 (Nat.add_le_add_right (Nat.le_trans h9b.1 (Nat.add_le_add_right h9a.1 2)) 2)
  have hb10 :=
    comba_hb10 (h10b.2.trans (by rw [h10a.2])) c9_1.isLt hc9_2 (hprod a3 a7) (hprod a4 a6)
  have hb11 := comba_hb11 (h11b.2.trans (by rw [h11a.2])) hb10 (hprod a4 a7) (hprod a5 a6)
  have h12m := sqrCmacNoC2_spec a5 a7 c11_1 c11_2 (comba_hc11 hb11 (hprod a5 a7))
  rcases h12E : sqrCmacNoC2 a5 a7 c11_1 c11_2 with ⟨c12_0, c12_1⟩
  rw [h12E] at h12m
  have hf12 := sqrFinEven_spec a6 c12_0 d11 sq11 hf11.1 hf11.2.1
  rcases h12f : sqrFinEven a6 c12_0 d11 sq11 with ⟨r12, d12, sq12⟩
  rw [h12f] at hf12
  -- Col 13, 14, 15
  have h13m := sqrCmacC1z_spec a6 a7 c12_1
  rcases h13E : sqrCmacC1z a6 a7 c12_1 with ⟨c13_0, c13_1⟩
  rw [h13E] at h13m
  have hf13 := sqrFinOdd_spec c13_0 d12 sq12 hf12.1
  rcases h13f : sqrFinOdd c13_0 d12 sq12 with ⟨r13, d13, sq13⟩
  rw [h13f] at hf13
  have hf14 := sqrFinEven_spec a7 c13_1 d13 sq13 hf13.1 hf13.2.1
  rcases h14f : sqrFinEven a7 c13_1 d13 sq13 with ⟨r14, d14, sq14⟩
  rw [h14f] at hf14
  have hcombaEq : combaSqr16 [a0, a1, a2, a3, a4, a5, a6, a7] =
      [a0 * a0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, sq14 + d14] := by
    unfold combaSqr16
    simp (config := { zeta := false }) only [h1, h2, h2f, h3aE, h3bE, h3f, h4aE, h4bE, h4f,
      h5aE, h5bE, h5cE, h5f, h6aE, h6bE, h6cE, h6f, h7aE, h7bE, h7cE, h7dE, h7f, h8aE, h8bE, h8cE,
      h8f, h9aE, h9bE, h9cE, h9f, h10aE, h10bE, h10f, h11aE, h11bE, h11f, h12E, h12f, h13E, h13f,
      h14f]
  rw [hcombaEq]
  -- Isolated column equations (zero context pollution)
  have e1 := comba_e1 (by simpa [hz0] using hf1.2.2) hm01
  have e2 := comba_e_even1 hf2.2 (by simpa [hz0] using h2m)
  have e3 := comba_e_odd2 hf3.2.2 h3a h3b.2
  have e4 := comba_e_even2 hf4.2 h4a.2 h4b.2
  have e5 := comba_e_odd3 hf5.2.2 h5a.2 h5b.2 h5c.2
  have e6 := comba_e_even3 hf6.2 h6a.2 h6b.2 h6c.2
  have e7 := comba_e_odd4 hf7.2.2 h7a.2 h7b.2 h7c.2 h7d.2
  have e8 := comba_e_even3 hf8.2 h8a.2 h8b.2 h8c.2
  have e9 := comba_e_odd3 hf9.2.2 h9a.2 h9b.2 h9c.2
  have e10 := comba_e_even2 hf10.2 h10a.2 h10b.2
  have e11 := comba_e_odd2_3 hf11.2.2 h11a.2 h11b.2
  have e12 := comba_e_even1 hf12.2 h12m
  have e13 := comba_e13 hf13.2.2 h13m
  have e14 := comba_e14 hf14.2
  have hrec := sqr_comba_recombine
    a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat a5.toNat a6.toNat a7.toNat
    (a0 * a0).toNat r1.toNat r2.toNat r3.toNat r4.toNat r5.toNat r6.toNat r7.toNat
    r8.toNat r9.toNat r10.toNat r11.toNat r12.toNat r13.toNat r14.toNat (d14.toNat + sq14.toNat)
    (bv32Mulhu a0 a0).toNat (d1.toNat + sq1.toNat) (d2.toNat + sq2.toNat) (d3.toNat + sq3.toNat)
    (d4.toNat + sq4.toNat) (d5.toNat + sq5.toNat) (d6.toNat + sq6.toNat) (d7.toNat + sq7.toNat)
    (d8.toNat + sq8.toNat) (d9.toNat + sq9.toNat) (d10.toNat + sq10.toNat) (d11.toNat + sq11.toNat)
    (d12.toNat + sq12.toNat) (d13.toNat + sq13.toNat)
    (bv32Mulhu a0 a1).toNat c2_1.toNat (c3_1.toNat + 2 ^ 32 * c3_2.toNat)
    (c4_1.toNat + 2 ^ 32 * c4_2.toNat) (c5_1.toNat + 2 ^ 32 * c5_2.toNat)
    (c6_1.toNat + 2 ^ 32 * c6_2.toNat) (c7_1.toNat + 2 ^ 32 * c7_2.toNat)
    (c8_1.toNat + 2 ^ 32 * c8_2.toNat) (c9_1.toNat + 2 ^ 32 * c9_2.toNat)
    (c10_1.toNat + 2 ^ 32 * c10_2.toNat) (c11_1.toNat + 2 ^ 32 * c11_2.toNat)
    c12_1.toNat c13_1.toNat
    hm00 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  have haLt : limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] < 2 ^ 256 := by
    simpa using X25519_1Bio.limbs32Val_lt_pow [a0, a1, a2, a3, a4, a5, a6, a7]
  have hsqLt : limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] *
      limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] < 2 ^ 480 * 2 ^ 32 := by
    have h1 : limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] *
        limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] < 2 ^ 256 * 2 ^ 256 :=
      Nat.mul_lt_mul_of_lt_of_lt haLt haLt
    rwa [← Nat.pow_add, show 256 + 256 = 480 + 32 from rfl, Nat.pow_add] at h1
  have h15lt : sq14.toNat + d14.toNat < 2 ^ 32 := by
    have hmul : 2 ^ 480 * (d14.toNat + sq14.toNat) < 2 ^ 480 * 2 ^ 32 := by
      have hge : 2 ^ 480 * (d14.toNat + sq14.toNat) ≤
          limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] *
          limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] := by
        simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
        dsimp only at hrec
        rw [← hrec]
        exact mul_pow32_le_15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      exact Nat.lt_of_le_of_lt hge hsqLt
    rw [Nat.add_comm]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h15 : (sq14 + d14).toNat = d14.toNat + sq14.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt h15lt, Nat.add_comm]
  refine ⟨rfl, ?_⟩
  simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
  rw [h15]
  exact hrec

theorem feSqr8_mod {a : List (BitVec 32)} (ha : a.length = 8) :
    (reduce512_8 (combaSqr16 a)).length = 8 ∧
    limbs32Val (reduce512_8 (combaSqr16 a)) % p25519 = (limbs32Val a * limbs32Val a) % p25519 := by
  have ⟨hl, hv⟩ := combaSqr16_exact ha
  have ⟨hrl, hrv⟩ := reduce512_8_mod hl
  exact ⟨hrl, hrv.trans (by rw [hv])⟩

/-! ## 5. Parallel 65-Cycle SafeGCD Limb-0 (`sgLimb0`, C1 & C2) -/

/-- Exact BitVec model of inline `sg_limb0` on C1 (`f_new[0]`) and C2 (`g_new[0]`). -/
def sgLimb0 (u v f0 f1 g0 g1 : BitVec 32) : BitVec 32 :=
  let a5a := u * f0
  let gpa := bv32Mulhsu u f0
  let a3a := v * g0
  let tpa := bv32Mulhsu v g0
  let a5b := a5a + a3a
  let gpb := gpa + tpa
  let c : BitVec 32 := if a5b.ult a3a then 1#32 else 0#32
  let lo := a5b.ushiftRight 30
  let gpc := gpb + c
  let hi := u * f1 + v * g1 + gpc
  (hi <<< 2) ||| lo

theorem bv32Mulhsu_exact (a b : BitVec 32) :
    ((a * b).toNat : Int) + 2 ^ 32 * (bv32Mulhsu a b).toInt = a.toInt * (b.toNat : Int) := by
  have ha := a.le_toInt
  have ha' := a.toInt_lt
  have hb := b.isLt
  have hmul : ((a.signExtend 64 * b.zeroExtend 64) : BitVec 64).toInt = a.toInt *
    (b.toNat : Int) := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
    have hz : (b.zeroExtend 64).toInt = (b.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
      split <;> omega
    rw [hz]
    have h1 : -(2 ^ 63 : Int) ≤ a.toInt * (b.toNat : Int) := by
      have h1a := Int.mul_le_mul_of_nonneg_right (by omega : -(2 ^ 31 : Int) ≤ a.toInt)
        (by omega : (0 : Int) ≤ (b.toNat : Int))
      have h1b := Int.mul_le_mul_of_nonneg_left (by omega : (b.toNat : Int) ≤ 2 ^ 32 - 1)
        (by decide : (0 : Int) ≤ (2 ^ 31 : Int))
      rw [Int.neg_mul] at h1a
      exact Int.le_trans (by omega : -(2 ^ 63 : Int) ≤ -((2 ^ 31 : Int) * (b.toNat : Int))) h1a
    have h2 : a.toInt * (b.toNat : Int) < (2 ^ 63 : Int) := by
      have h2a := Int.mul_le_mul_of_nonneg_right (by omega : a.toInt ≤ 2 ^ 31 - 1)
        (by omega : (0 : Int) ≤ (b.toNat : Int))
      have h2b := Int.mul_le_mul_of_nonneg_left (by omega : (b.toNat : Int) ≤ 2 ^ 32 - 1)
        (by decide : (0 : Int) ≤ (2 ^ 31 - 1 : Int))
      exact Int.lt_of_le_of_lt (Int.le_trans h2a h2b) (by decide)
    exact Int.bmod_eq_of_le h1 h2
  have hsplit : ∀ p : BitVec 64,
      ((p.toNat % 2 ^ 32 : Nat) : Int) + 2 ^ 32 * (p.extractLsb' 32 32).toInt = p.toInt := by
    intro p
    have hp := p.isLt
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : p.toNat / 2 ^ 32 < 2 ^ 32)]
    split <;> split <;> omega
  have hlo : (a * b).toNat = (a.signExtend 64 * b.zeroExtend 64).toNat % 2 ^ 32 := by
    have hse : (a.signExtend 64).toNat % 2 ^ 32 = a.toNat := by
      have h1 : (a.signExtend 64).setWidth 32 = a := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
        simp [hi, show i < 64 by omega]
      have h2 := congrArg BitVec.toNat h1
      simpa [BitVec.toNat_setWidth] using h2
    simp only [BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩,
      Nat.mul_mod (a.signExtend 64).toNat _ (2 ^ 32), hse,
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hb,
      Nat.mul_mod a.toNat b.toNat (2 ^ 32), Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt hb]
  unfold bv32Mulhsu
  rw [hlo, hsplit, hmul]

private theorem sgLimb0_hS {u v f0 f1 g0 g1 p1 p2 h1 h2 lo c : Int}
    (hm1 : p1 + 2 ^ 32 * h1 = u * f0) (hm2 : p2 + 2 ^ 32 * h2 = v * g0)
    (hc : p1 + p2 = lo + 2 ^ 32 * c) :
    u * (f0 + 2 ^ 32 * f1) + v * (g0 + 2 ^ 32 * g1) =
      lo + 2 ^ 32 * (u * f1 + v * g1 + h1 + h2 + c) := by grind

private theorem sgLimb0_div62 {lo H : Int} (hlo0 : 0 ≤ lo) (hloLt : lo < 2 ^ 32)
    (hmod : lo % (2 ^ 30 : Int) = 0) :
    (lo + 2 ^ 32 * H) % (2 ^ 62 : Int) =
      (2 ^ 30 : Int) * (lo / (2 ^ 30 : Int) + 4 * (H % (2 ^ 30 : Int))) := by
  have hlo : lo = 2 ^ 30 * (lo / 2 ^ 30) := by
    have := Int.mul_ediv_add_emod lo (2 ^ 30); omega
  have hH : H = 2 ^ 30 * (H / 2 ^ 30) + H % 2 ^ 30 := (Int.mul_ediv_add_emod H (2 ^ 30)).symm
  have hrew : lo + 2 ^ 32 * H =
      2 ^ 30 * (lo / 2 ^ 30 + 4 * (H % 2 ^ 30)) + 2 ^ 62 * (H / 2 ^ 30) := by
    conv => lhs; rw [hlo, hH]
    rw [Int.mul_add, ← Int.mul_assoc, show (2 ^ 32 : Int) * 2 ^ 30 = 2 ^ 62 by decide,
      show (2 ^ 32 : Int) = 2 ^ 30 * 4 by decide, Int.mul_assoc (2 ^ 30 : Int) 4,
      Int.add_comm (2 ^ 62 * _), ← Int.add_assoc, ← Int.mul_add]
  rw [hrew, Int.add_mul_emod_self_left]
  have h1 : 0 ≤ H % (2 ^ 30 : Int) := Int.emod_nonneg H (by decide)
  have h2 : H % (2 ^ 30 : Int) < 2 ^ 30 := Int.emod_lt_of_pos H (by decide)
  have h3 : 0 ≤ lo / (2 ^ 30 : Int) := Int.ediv_nonneg hlo0 (by decide)
  have h4 : lo / (2 ^ 30 : Int) < 4 := by
    have : 2 ^ 30 * (lo / 2 ^ 30) < 2 ^ 30 * 4 := by rw [← hlo]; exact hloLt
    exact Int.lt_of_mul_lt_mul_left this (by decide)
  have hb1 : 0 ≤ (2 ^ 30 : Int) * (lo / 2 ^ 30 + 4 * (H % 2 ^ 30)) :=
    Int.mul_nonneg (by decide) (by omega)
  have hb2 : (2 ^ 30 : Int) * (lo / 2 ^ 30 + 4 * (H % 2 ^ 30)) < 2 ^ 62 := by
    have : lo / (2 ^ 30 : Int) + 4 * (H % (2 ^ 30 : Int)) < 2 ^ 32 := by omega
    calc (2 ^ 30 : Int) * (lo / 2 ^ 30 + 4 * (H % 2 ^ 30))
        < 2 ^ 30 * 2 ^ 32 := Int.mul_lt_mul_of_pos_left this (by decide)
      _ = 2 ^ 62 := by decide
  exact Int.emod_eq_of_lt hb1 hb2

private theorem sgLimb0_mul_emod (q : Int) :
    ((2 ^ 30 : Int) * q) % (2 ^ 62 : Int) = (2 ^ 30 : Int) * (q % (2 ^ 32 : Int)) := by
  have hq : q = 2 ^ 32 * (q / 2 ^ 32) + q % 2 ^ 32 := (Int.mul_ediv_add_emod q (2 ^ 32)).symm
  have hrew : (2 ^ 30 : Int) * q = 2 ^ 30 * (q % 2 ^ 32) + 2 ^ 62 * (q / 2 ^ 32) := by
    conv => lhs; rw [hq]
    rw [Int.mul_add, ← Int.mul_assoc, show (2 ^ 30 : Int) * 2 ^ 32 = 2 ^ 62 by decide, Int.add_comm]
  rw [hrew, Int.add_mul_emod_self_left]
  have h1 : 0 ≤ q % (2 ^ 32 : Int) := Int.emod_nonneg q (by decide)
  have h2 : q % (2 ^ 32 : Int) < 2 ^ 32 := Int.emod_lt_of_pos q (by decide)
  have hb1 : 0 ≤ (2 ^ 30 : Int) * (q % 2 ^ 32) := Int.mul_nonneg (by decide) h1
  have hb2 : (2 ^ 30 : Int) * (q % 2 ^ 32) < 2 ^ 62 :=
    calc (2 ^ 30 : Int) * (q % 2 ^ 32)
        < 2 ^ 30 * 2 ^ 32 := Int.mul_lt_mul_of_pos_left h2 (by decide)
      _ = 2 ^ 62 := by decide
  exact Int.emod_eq_of_lt hb1 hb2

private theorem bv32_splice_lo4 (hi lo : BitVec 32) (hlo : lo.toNat < 4) :
    ((hi <<< 2) ||| lo).toNat = (hi.toNat % 2 ^ 30) * 4 + lo.toNat := by
  have hand : (hi <<< 2) &&& lo = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h2 : i < 2
    · simp [h2]
    · have hpow : 4 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ i); omega
      have hdiv0 : lo.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have h0 : lo.getLsbD i = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0]; rfl
      rw [h0]; simp
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have hhiLt := hi.isLt
  omega

/-- Exact mod-`2^32` correctness of `sgLimb0`: matches `((u*f + v*g) / 2^30) % 2^32` whenever
`f ≡ f0 + 2^32*f1 (mod 2^64)`, `g ≡ g0 + 2^32*g1 (mod 2^64)`, and `2^30 ∣ u*f + v*g`. -/
theorem sgLimb0_exact (u v f0 f1 g0 g1 : BitVec 32) (f g : Int)
    (hf : f % (2 ^ 62 : Int) = ((f0.toNat + 2 ^ 32 * f1.toNat : Nat) : Int) % (2 ^ 62 : Int))
    (hg : g % (2 ^ 62 : Int) = ((g0.toNat + 2 ^ 32 * g1.toNat : Nat) : Int) % (2 ^ 62 : Int))
    (hdvd : (2 ^ 30 : Int) ∣ (u.toInt * f + v.toInt * g)) :
    ((sgLimb0 u v f0 f1 g0 g1).toNat : Int) =
      ((u.toInt * f + v.toInt * g) / (2 ^ 30 : Int)) % (2 ^ 32 : Int) := by
  unfold sgLimb0
  dsimp only
  have hm1 := bv32Mulhsu_exact u f0
  have hm2 := bv32Mulhsu_exact v g0
  have hc := bv32_add_carry_eq (u * f0) (v * g0)
  have hloN : ((u * f0 + v * g0).ushiftRight 30).toNat = (u * f0 + v * g0).toNat / 2 ^ 30 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hloLt : ((u * f0 + v * g0).ushiftRight 30).toNat < 4 := by
    rw [hloN]; have := (u * f0 + v * g0).isLt; omega
  rw [bv32_splice_lo4 _ _ hloLt, hloN]
  have hmod62 : (u.toInt * f + v.toInt * g) % (2 ^ 62 : Int) =
      (u.toInt * (f0.toNat + 2 ^ 32 * f1.toNat : Int) +
        v.toInt * (g0.toNat + 2 ^ 32 * g1.toNat : Int)) % (2 ^ 62 : Int) := by
    rw [Int.add_emod, Int.mul_emod u.toInt f, hf, ← Int.mul_emod u.toInt,
      Int.mul_emod v.toInt g, hg, ← Int.mul_emod v.toInt, ← Int.add_emod]
    simp [Int.natCast_add, Int.natCast_mul]
  have hhiMod : ((u * f1 + v * g1 + (bv32Mulhsu u f0 + bv32Mulhsu v g0 +
      if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)).toNat : Int) % (2 ^ 30 : Int) =
      (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
        (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
        (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) % (2 ^ 30 : Int) := by
    have hbv : ∀ x : BitVec 32, (x.toNat : Int) % (2 ^ 30 : Int) = x.toInt % (2 ^ 30 : Int) := by
      intro x
      rw [BitVec.toInt_eq_toNat_cond]
      split
      · rfl
      · have : (x.toNat : Int) - (2 ^ 32 : Int) = (x.toNat : Int) + (2 ^ 30 : Int) * (-4) := by
          omega
        rw [show ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) from rfl, this, Int.add_mul_emod_self_left]
    have hmulMod : ∀ x y : BitVec 32,
        ((x * y).toNat : Int) % (2 ^ 30 : Int) = (x.toInt * (y.toNat : Int)) % (2 ^ 30 : Int) := by
      intro x y
      have h1 : ((x * y).toNat : Int) % (2 ^ 30 : Int) =
          ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 30 : Int) := by
        simp only [BitVec.toNat_mul, Int.natCast_emod]
        exact Int.emod_emod_of_dvd _ ⟨4, by decide⟩
      rw [h1, Int.natCast_mul, Int.mul_emod, hbv x, ← Int.mul_emod]
    have haddMod : ∀ x y : BitVec 32,
        ((x + y).toNat : Int) % (2 ^ 30 : Int) =
          ((x.toNat : Int) + (y.toNat : Int)) % (2 ^ 30 : Int) := by
      intro x y
      simp only [BitVec.toNat_add, Int.natCast_emod, Int.natCast_add]
      exact Int.emod_emod_of_dvd _ ⟨4, by decide⟩
    have hcMod : ((if (u * f0 + v * g0).ult (v *
      g0) then (1#32 : BitVec 32) else 0#32).toNat : Int) =
        if (u * f0 + v * g0).ult (v * g0) then 1 else 0 := by split <;> rfl
    have hstep1 := haddMod (u * f1 + v * g1) (bv32Mulhsu u f0 + bv32Mulhsu v g0 +
      if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)
    have hstep2 := haddMod (u * f1) (v * g1)
    have hstep3 := haddMod (bv32Mulhsu u f0 + bv32Mulhsu v g0)
      (if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)
    have hstep4 := haddMod (bv32Mulhsu u f0) (bv32Mulhsu v g0)
    have hm1' := hmulMod u f1
    have hm2' := hmulMod v g1
    have hbv1 := hbv (bv32Mulhsu u f0)
    have hbv2 := hbv (bv32Mulhsu v g0)
    have hpart1 : ((u * f1 + v * g1).toNat : Int) % (2 ^ 30 : Int) =
        (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int)) % (2 ^ 30 : Int) := by
      rw [hstep2, Int.add_emod, hm1', hm2', ← Int.add_emod]
    have hpart2 : ((bv32Mulhsu u f0 + bv32Mulhsu v g0).toNat : Int) % (2 ^ 30 : Int) =
        ((bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt) % (2 ^ 30 : Int) := by
      rw [hstep4, Int.add_emod, hbv1, hbv2, ← Int.add_emod]
    have hpart3 : ((bv32Mulhsu u f0 + bv32Mulhsu v g0 +
        if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32).toNat : Int) % (2 ^ 30 : Int) =
        ((bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
          (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) % (2 ^ 30 : Int) := by
      rw [hstep3, Int.add_emod, hpart2, hcMod, ← Int.add_emod]
    rw [hstep1, Int.add_emod, hpart1, hpart3, ← Int.add_emod]
    congr 1
    rw [← Int.add_assoc, ← Int.add_assoc]
  have hS : u.toInt * (f0.toNat + 2 ^ 32 * f1.toNat : Int) +
      v.toInt * (g0.toNat + 2 ^ 32 * g1.toNat : Int) =
      ((u * f0 + v * g0).toNat : Int) +
      2 ^ 32 * (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
        (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
        (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) := by
    have hcarry : ((u * f0).toNat : Int) + ((v * g0).toNat : Int) =
        ((u * f0 + v * g0).toNat : Int) +
          2 ^ 32 * (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int) := by
      have hc' := congrArg Int.ofNat hc.symm
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hc'
      by_cases hult : (u * f0 + v * g0).ult (v * g0) = true <;>
        simpa only [hult, ↓reduceIte, Bool.false_eq_true, Int.natCast_pow,
          show ((2 : Nat) : Int) = 2 from rfl, Int.natCast_one, Int.natCast_zero] using hc'
    exact sgLimb0_hS hm1 hm2 hcarry
  rcases hdvd with ⟨q, hq⟩
  have hdiv : (u.toInt * f + v.toInt * g) / (2 ^ 30 : Int) = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hdiv]
  have hqMod := sgLimb0_mul_emod q
  rw [hq, hqMod, hS] at hmod62
  have hmod30 : ((u * f0 + v * g0).toNat : Int) % (2 ^ 30 : Int) = 0 := by
    have h1 := congrArg (· % (2 ^ 30 : Int)) hmod62
    rw [Int.mul_emod_right, Int.emod_emod_of_dvd _ ⟨2 ^ 32, by decide⟩] at h1
    rw [Int.add_emod, show (2 ^ 32 : Int) = 2 ^ 30 * 4 by decide, Int.mul_assoc,
      Int.mul_emod_right, Int.add_zero, Int.emod_emod] at h1
    exact h1.symm
  have hhiQ : (((u * f1 + v * g1 + (bv32Mulhsu u f0 + bv32Mulhsu v g0 +
      if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)).toNat % 2 ^ 30 : Nat) : Int) =
      (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
        (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
        (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) % (2 ^ 30 : Int) := by
    simpa [Int.natCast_emod] using hhiMod
  have hdiv62 := sgLimb0_div62
    (lo := ((u * f0 + v * g0).toNat : Int))
    (H := u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
      (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
      (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int))
    (Int.natCast_nonneg _) (by exact_mod_cast (u * f0 + v * g0).isLt) hmod30
  rw [hdiv62] at hmod62
  have hcancel : q % (2 ^ 32 : Int) =
      ((u * f0 + v * g0).toNat : Int) / (2 ^ 30 : Int) +
        4 * ((u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
          (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
          (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) % (2 ^ 30 : Int)) :=
    Int.eq_of_mul_eq_mul_left (by decide : (2 ^ 30 : Int) ≠ 0) hmod62
  have hdivNat : ((u * f0 + v * g0).toNat : Int) / (2 ^ 30 : Int) =
      (((u * f0 + v * g0).toNat / 2 ^ 30 : Nat) : Int) := by
    rw [show (2 ^ 30 : Int) = ((2 ^ 30 : Nat) : Int) from rfl, Int.natCast_ediv]
  rw [hcancel, hdivNat, ← hhiQ]
  simp only [Int.natCast_add, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl]
  rw [Int.add_comm, Int.mul_comm]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
