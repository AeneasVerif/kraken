/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Common

/-!
# Core 2 Field Add/Sub/DblAdd/Fold Pure Arithmetic Specs (`Ed25519_3Bio.Core2MaddMath`)

Zero-Kraken-TCB pure `BitVec 32` specifications and exact `mod p25519` proofs for Core 2's
dedicated arithmetic kernels (`ed25519_3core_c2.S`):
- `pfAdd8Words` (`c2_add_prefold7` + W0 `X0 + Y0` + `c2_madd_fg` `D + C`)
- `pfSub8Words` (`c2_madd_fg` `D - C`)
- `pfDblAdd8Words` (W1->W2 fused `2*Z2 + G'`)
- `c2FoldZWords` (Phase 4 bit-255 fold of `Z`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (bv32_add_carry_eq bv32_sub_borrow_eq limbs32Val_append)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)
open LeanQbe.T.Examples.Crypto.Ed25519 (p25519)

@[expose] public section

/-! ## 1. Pure `BitVec 32` Kernel Definitions -/

/-- Exact pre-fold of top limbs `(a7, b7)` in `c2_add_prefold7`: returns `(t0 = 19*top, rem7)`. -/
def pfAddPre (a7 b7 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s7 := a7 + b7
  let c7 : BitVec 32 := if s7.ult b7 then 1#32 else 0#32
  let top := (c7 <<< 1) ||| s7.ushiftRight 31
  let rem7 := (s7 <<< 1).ushiftRight 1
  (top * 19#32, rem7)

/-- Single limb step of `pfAdd`: computes `(a + (b + cin), carry)`. -/
def pfAddStep (a b cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let bc := b + cin
  let c1 : BitVec 32 := if bc.ult cin then 1#32 else 0#32
  let s := a + bc
  let c2 : BitVec 32 := if s.ult bc then 1#32 else 0#32
  (s, c1 + c2)

/-- 7-limb carry propagation loop for `pfAdd`. -/
def pfAddLoop : List (BitVec 32) → List (BitVec 32) → BitVec 32 → List (BitVec 32) × BitVec 32
  | a :: as, b :: bs, cin =>
    let (s, c') := pfAddStep a b cin
    let (rest, cOut) := pfAddLoop as bs c'
    (s :: rest, cOut)
  | _, _, cin => ([], cin)

/-- Exact 8-limb pre-folded field addition `a + b (mod p25519)`. -/
def pfAdd8Words (a b : List (BitVec 32)) : List (BitVec 32) :=
  let (t0, rem7) := pfAddPre (a.getD 7 0#32) (b.getD 7 0#32)
  let (lo7, c7) := pfAddLoop (a.take 7) (b.take 7) t0
  lo7 ++ [rem7 + c7]

/-- Exact pre-fold of top limbs `(a7, b7)` for `a - b` in `c2_madd_fg`: returns `(bor0, base7)`. -/
def pfSubPre (a7 b7 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let b0 : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
  let d7 := a7 - b7
  let top := (b0 <<< 1) - d7.ushiftRight 31 + 1#32
  (top * 19#32, 0x80000000#32 ||| d7)

/-- Single limb step of `pfSub`: computes `((a - bor) - b, borrow)`. -/
def pfSubStep (a b bor : BitVec 32) : BitVec 32 × BitVec 32 :=
  let b1 : BitVec 32 := if a.ult bor then 1#32 else 0#32
  let t := a - bor
  let b2 : BitVec 32 := if t.ult b then 1#32 else 0#32
  (t - b, b2 + b1)

/-- 7-limb borrow propagation loop for `pfSub`. -/
def pfSubLoop : List (BitVec 32) → List (BitVec 32) → BitVec 32 → List (BitVec 32) × BitVec 32
  | a :: as, b :: bs, bor =>
    let (d, b') := pfSubStep a b bor
    let (rest, bOut) := pfSubLoop as bs b'
    (d :: rest, bOut)
  | _, _, bor => ([], bor)

/-- Exact 8-limb pre-folded field subtraction `a - b (mod p25519)`. -/
def pfSub8Words (a b : List (BitVec 32)) : List (BitVec 32) :=
  let (s0, t2) := pfSubPre (a.getD 7 0#32) (b.getD 7 0#32)
  let (lo7, b7) := pfSubLoop (a.take 7) (b.take 7) s0
  lo7 ++ [t2 - b7]

/-- Exact pre-fold of top limbs `(z7, g7)` for `2*z + g` in Core 2 W1->W2. -/
def pfDblAddPre (z7 g7 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let t0 := z7.ushiftRight 30
  let z' := (z7 <<< 2).ushiftRight 1
  let s1 := g7.ushiftRight 31
  let g' := (g7 <<< 1).ushiftRight 1
  let a5 := z' + g'
  let c := a5.ushiftRight 31
  let top := t0 + s1 + c
  (top * 19#32, (a5 <<< 1).ushiftRight 1)

/-- Single limb step of `pfDblAdd`: computes `((2*z) + cin + g, carry)`. -/
def pfDblAddStep (z g cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let dc := z.ushiftRight 31
  let s1 := (z <<< 1) + cin
  let c1 : BitVec 32 := if s1.ult cin then 1#32 else 0#32
  let s2 := s1 + g
  let c2 : BitVec 32 := if s2.ult g then 1#32 else 0#32
  (s2, c1 + dc + c2)

/-- 7-limb carry propagation loop for `pfDblAdd`. -/
def pfDblAddLoop : List (BitVec 32) → List (BitVec 32) → BitVec 32 → List (BitVec 32) × BitVec 32
  | z :: zs, g :: gs, cin =>
    let (s, c') := pfDblAddStep z g cin
    let (rest, cOut) := pfDblAddLoop zs gs c'
    (s :: rest, cOut)
  | _, _, cin => ([], cin)

/-- Exact 8-limb fused `2*z + g (mod p25519)` in Core 2 W1->W2. -/
def pfDblAdd8Words (z g : List (BitVec 32)) : List (BitVec 32) :=
  let (t0, rem7) := pfDblAddPre (z.getD 7 0#32) (g.getD 7 0#32)
  let (lo7, c7) := pfDblAddLoop (z.take 7) (g.take 7) t0
  lo7 ++ [rem7 + c7]

/-- Carry-propagate loop adding `cin` to a list of limbs (`.Lc2_sg_z`). -/
def addCarryLoop : List (BitVec 32) → BitVec 32 → List (BitVec 32) × BitVec 32
  | [], cin => ([], cin)
  | a :: rest, cin =>
    let s := a + cin
    let c' : BitVec 32 := if s.ult cin then 1#32 else 0#32
    let (ws, cOut) := addCarryLoop rest c'
    (s :: ws, cOut)

/-- Exact 8-limb Phase 4 Z-fold in Core 2 (`0x06ca..0x06f0`): folds bit 255 (`* 19`). -/
def c2FoldZWords (z : List (BitVec 32)) : List (BitVec 32) :=
  let z7 := z.getD 7 0#32
  let z7' := (z7 <<< 1).ushiftRight 1
  let c0 := (z7.sshiftRight 31) &&& 19#32
  (addCarryLoop (z.take 7 ++ [z7']) c0).1

/-- Exact pre-fold of top limb `a7` in Core 2's `fe_dbl`: returns `(t0 = 19*top2, rem7)`. -/
def feDblPre (a7 : BitVec 32) : BitVec 32 × BitVec 32 :=
  ((a7.ushiftRight 30) * 19#32, (a7 <<< 2).ushiftRight 1)

/-- Single limb step of `fe_dbl`: computes `((2*a) + cin, carry)`. -/
def feDblStep (a cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let dc := a.ushiftRight 31
  let s := (a <<< 1) + cin
  let c1 : BitVec 32 := if s.ult cin then 1#32 else 0#32
  (s, c1 + dc)

/-- 7-limb carry propagation loop for `fe_dbl`. -/
def feDblLoop : List (BitVec 32) → BitVec 32 → List (BitVec 32) × BitVec 32
  | a :: rest, cin =>
    let (s, c') := feDblStep a cin
    let (ws, cOut) := feDblLoop rest c'
    (s :: ws, cOut)
  | [], cin => ([], cin)

/-- Exact 8-limb pre-folded field doubling `2 * a (mod p25519)` in Core 2's `fe_dbl`. -/
def feDbl8Words (a : List (BitVec 32)) : List (BitVec 32) :=
  let (t0, rem7) := feDblPre (a.getD 7 0#32)
  let (lo7, c7) := feDblLoop (a.take 7) t0
  lo7 ++ [rem7 + c7]

end

/-! ## 2. Exact `mod p25519` Proofs -/

private theorem bv32_ushr_toNat (x : BitVec 32) (n : Nat) :
    (x.ushiftRight n).toNat = x.toNat / 2 ^ n := by
  change (x >>> n).toNat = x.toNat / 2 ^ n
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_clear31 (x : BitVec 32) :
    ((x <<< 1).ushiftRight 1).toNat = x.toNat % 2 ^ 31 := by
  rw [bv32_ushr_toNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  have hx := x.isLt
  have h1 : x.toNat = 2 ^ 31 * (x.toNat / 2 ^ 31) + x.toNat % 2 ^ 31 := (Nat.div_add_mod _ _).symm
  have h2 : x.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have h3 : x.toNat * 2 = (x.toNat / 2 ^ 31) * 2 ^ 32 + 2 * (x.toNat % 2 ^ 31) := by omega
  rw [h3, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide)]

private theorem bv32_dbl_lo31 (x : BitVec 32) :
    ((x <<< 2).ushiftRight 1).toNat = 2 * (x.toNat % 2 ^ 30) := by
  rw [bv32_ushr_toNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  have hx := x.isLt
  have h1 : x.toNat = 2 ^ 30 * (x.toNat / 2 ^ 30) + x.toNat % 2 ^ 30 := (Nat.div_add_mod _ _).symm
  have h2 : x.toNat % 2 ^ 30 < 2 ^ 30 := Nat.mod_lt _ (by decide)
  have h3 : x.toNat * 2 ^ 2 = (x.toNat / 2 ^ 30) * 2 ^ 32 + 4 * (x.toNat % 2 ^ 30) := by omega
  rw [h3, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem mod_p25519_fold255 (lo hi : Nat) :
    (lo + 2 ^ 255 * hi) % p25519 = (lo + 19 * hi) % p25519 := by
  have h255 : 2 ^ 255 = p25519 + 19 := by
    unfold p25519
    omega
  rw [h255, Nat.add_mul, ← Nat.add_assoc, Nat.add_right_comm lo, Nat.add_mul_mod_self_left]

private theorem pfAddPre_exact (a7 b7 : BitVec 32) :
    let (t0, rem7) := pfAddPre a7 b7
    t0.toNat = 19 * ((a7.toNat + b7.toNat) / 2 ^ 31) ∧ t0.toNat ≤ 57 ∧
    rem7.toNat = (a7.toNat + b7.toNat) % 2 ^ 31 ∧ rem7.toNat < 2 ^ 31 := by
  dsimp only [pfAddPre]
  have hc := bv32_add_carry_eq a7 b7
  have ha := a7.isLt
  have hb := b7.isLt
  have hs := (a7 + b7).isLt
  have hrem : (((a7 + b7) <<< 1).ushiftRight 1).toNat = (a7.toNat + b7.toNat) % 2 ^ 31 := by
    rw [bv32_clear31, BitVec.toNat_add]
    have h2 : 2 ^ 32 = 2 * 2 ^ 31 := by decide
    rw [h2, Nat.mod_mul_left_mod]
  have htop : (((if (a7 + b7).ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) |||
      (a7 + b7).ushiftRight 31).toNat = (a7.toNat + b7.toNat) / 2 ^ 31 := by
    rw [BitVec.toNat_or, bv32_ushr_toNat]
    have hlo : (a7 + b7).toNat / 2 ^ 31 < 2 := by omega
    by_cases h : (a7 + b7).ult b7 = true
    · simp only [h, ↓reduceIte] at hc ⊢
      have h1 : ((1#32 : BitVec 32) <<< 1).toNat = 2 := by decide
      rw [h1]
      rcases (by omega : (a7 + b7).toNat / 2 ^ 31 = 0 ∨ (a7 + b7).toNat / 2 ^ 31 = 1) with h0 | h1'
      · rw [h0]
        simp only [Nat.or_zero]
        omega
      · rw [h1']
        rw [show (2 ||| 1) = 3 by decide]
        omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      have h0 : ((0#32 : BitVec 32) <<< 1).toNat = 0 := by decide
      rw [h0, Nat.zero_or]
      omega
  have h19 : (19#32 : BitVec 32).toNat = 19 := rfl
  refine ⟨?_, ?_, hrem, by rw [hrem]; exact Nat.mod_lt _ (by decide)⟩
  · rw [BitVec.toNat_mul, htop, h19, Nat.mod_eq_of_lt (by omega)]
    exact Nat.mul_comm _ _
  · rw [BitVec.toNat_mul, htop, h19, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem pfAddStep_exact (a b cin : BitVec 32) (_hcin : cin.toNat ≤ 57) :
    let (s, cout) := pfAddStep a b cin
    cout.toNat ≤ 2 ∧ s.toNat + 2 ^ 32 * cout.toNat = a.toNat + b.toNat + cin.toNat := by
  dsimp only [pfAddStep]
  have hc1 := bv32_add_carry_eq b cin
  have hc2 := bv32_add_carry_eq a (b + cin)
  have ha := a.isLt
  have hb := b.isLt
  have hb1 : (if (b + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
      if (b + cin).ult cin then 1 else 0 := by split <;> rfl
  have hb2 : (if (a + (b + cin)).ult (b + cin) then (1#32 : BitVec 32) else 0#32).toNat =
      if (a + (b + cin)).ult (b + cin) then 1 else 0 := by split <;> rfl
  have hco : ((if (b + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
      (if (a + (b + cin)).ult (b + cin) then 1#32 else 0#32)).toNat =
      (if (b + cin).ult cin then 1 else 0) + (if (a + (b + cin)).ult (b + cin) then 1 else 0) := by
    rw [BitVec.toNat_add, hb1, hb2, Nat.mod_eq_of_lt (by split <;> split <;> omega)]
  have hle : (if (b + cin).ult cin then 1 else 0) +
    (if (a + (b + cin)).ult (b + cin) then 1 else 0) ≤ 2 := by
    split <;> split <;> omega
  omega

private theorem pfAddLoop_exact :
    ∀ (as bs : List (BitVec 32)) (cin : BitVec 32),
      as.length = bs.length → cin.toNat ≤ 57 →
      let (ws, cout) := pfAddLoop as bs cin
      ws.length = as.length ∧ (as ≠ [] → cout.toNat ≤ 2) ∧ (as = [] → cout = cin) ∧
      limbs32Val ws + 2 ^ (32 * as.length) * cout.toNat =
        limbs32Val as + limbs32Val bs + cin.toNat
  | [], [], cin, _, _ => ⟨rfl, fun h => absurd rfl h, fun _ => rfl, by simp [limbs32Val]⟩
  | _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | a :: as, b :: bs, cin, hlen, hcin => by
    dsimp only [pfAddLoop]
    have hst := pfAddStep_exact a b cin hcin
    rcases hs : pfAddStep a b cin with ⟨s, c'⟩
    rw [hs] at hst
    dsimp only at hst
    have hrec := pfAddLoop_exact as bs c' (by simpa using hlen) (by omega)
    rcases hl : pfAddLoop as bs c' with ⟨ws, cout⟩
    rw [hl] at hrec
    dsimp only at hrec
    refine ⟨by simp [hrec.1], ?_, fun h => by simp at h, ?_⟩
    · intro _
      cases as with
      | nil =>
        rw [hrec.2.2.1 rfl]
        exact hst.1
      | cons _ _ => exact hrec.2.1 (List.cons_ne_nil _ _)
    · simp only [limbs32Val, List.length_cons]
      have hpow : 2 ^ (32 * (as.length + 1)) = 2 ^ 32 * 2 ^ (32 * as.length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hpow]
      grind (ematch := 0)

@[expose] public section

theorem pfAdd8Words_spec (a b : List (BitVec 32)) (ha : a.length = 8) (hb : b.length = 8) :
    let out := pfAdd8Words a b
    out.length = 8 ∧
    limbs32Val out % p25519 = (limbs32Val a + limbs32Val b) % p25519 := by
  dsimp only [pfAdd8Words]
  have hpre := pfAddPre_exact (a.getD 7 0#32) (b.getD 7 0#32)
  rcases hp : pfAddPre (a.getD 7 0#32) (b.getD 7 0#32) with ⟨t0, rem7⟩
  rw [hp] at hpre
  dsimp only at hpre
  have hlp := pfAddLoop_exact (a.take 7) (b.take 7) t0 (by simp [ha, hb]) hpre.2.1
  rcases hl : pfAddLoop (a.take 7) (b.take 7) t0 with ⟨lo7, c7⟩
  rw [hl] at hlp
  dsimp only at hlp
  have hne : a.take 7 ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [ha] at this
  have hc7le : c7.toNat ≤ 2 := hlp.2.1 hne
  have hloLen : lo7.length = 7 := by
    rw [hlp.1]
    simp [ha]
  have haLen7 : (a.take 7).length = 7 := by simp [ha]
  have haSplit : limbs32Val a = limbs32Val (a.take 7) + 2 ^ 224 * (a.getD 7 0#32).toNat := by
    match a, ha with
    | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
      have h := limbs32Val_append [x0, x1, x2, x3, x4, x5, x6] [x7]
      simpa [limbs32Val] using h
  have hbSplit : limbs32Val b = limbs32Val (b.take 7) + 2 ^ 224 * (b.getD 7 0#32).toNat := by
    match b, hb with
    | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
      have h := limbs32Val_append [x0, x1, x2, x3, x4, x5, x6] [x7]
      simpa [limbs32Val] using h
  refine ⟨by simp [hloLen], ?_⟩
  rw [limbs32Val_append, hloLen,
    show limbs32Val [rem7 + c7] = (rem7 + c7).toNat by simp [limbs32Val],
    BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : rem7.toNat + c7.toNat < 2 ^ 32)]
  rw [haLen7] at hlp
  have hsum : limbs32Val lo7 + 2 ^ 224 * (rem7.toNat + c7.toNat) =
      limbs32Val (a.take 7) + limbs32Val (b.take 7) + 2 ^ 224 * rem7.toNat + t0.toNat := by
    have h224 : 2 ^ (32 * 7) = 2 ^ 224 := rfl
    have := hlp.2.2.2
    rw [h224] at this
    grind (ematch := 0)
  rw [hsum, hpre.1, hpre.2.2.1, haSplit, hbSplit]
  have hdiv := Nat.div_add_mod ((a.getD 7 0#32).toNat + (b.getD 7 0#32).toNat) (2 ^ 31)
  have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by decide
  let q := ((a.getD 7 0#32).toNat + (b.getD 7 0#32).toNat) / 2 ^ 31
  let r := ((a.getD 7 0#32).toNat + (b.getD 7 0#32).toNat) % 2 ^ 31
  have hR : limbs32Val (a.take 7) + 2 ^ 224 * (a.getD 7 0#32).toNat +
      (limbs32Val (b.take 7) + 2 ^ 224 * (b.getD 7 0#32).toNat) =
      (limbs32Val (a.take 7) + limbs32Val (b.take 7) + 2 ^ 224 * r) + 2 ^ 255 * q := by
    have : (a.getD 7 0#32).toNat + (b.getD 7 0#32).toNat = 2 ^ 31 * q + r := by omega
    grind (ematch := 0)
  rw [hR, mod_p25519_fold255]

end

private theorem pfSubPre_exact (a7 b7 : BitVec 32) :
    let (s0, t2) := pfSubPre a7 b7
    ∃ top : Nat, top ≤ 3 ∧ s0.toNat = 19 * top ∧ 2 ^ 31 ≤ t2.toNat ∧
      t2.toNat + b7.toNat = a7.toNat + 2 ^ 31 * top := by
  dsimp only [pfSubPre]
  have hsub := bv32_sub_borrow_eq a7 b7
  have ha := a7.isLt
  have hb := b7.isLt
  have hd := (a7 - b7).isLt
  have ht2 : (0x80000000#32 ||| (a7 - b7)).toNat =
      2 ^ 31 + (a7 - b7).toNat % 2 ^ 31 := by
    have hlo : (a7 - b7).toNat = 2 ^ 31 * ((a7 - b7).toNat / 2 ^ 31) + (a7 - b7).toNat % 2 ^ 31 :=
      (Nat.div_add_mod _ _).symm
    have hm : (a7 - b7).toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
    rw [BitVec.toNat_or, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 by decide]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hi : i < 31
    · have hne : 31 ≠ i := by omega
      simp only [decide_eq_false hne, Bool.false_or, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.one_and_eq_mod_two]
      have h1 : 2 ^ 31 = 2 ^ i * 2 ^ (31 - i) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have h2 : 2 ^ (31 - i) = 2 * 2 ^ (31 - i - 1) := by
        rw [← Nat.pow_succ']
        exact congrArg (2 ^ ·) (by omega)
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      have hd1 : (a7 - b7).toNat / 2 ^ i = 2 ^ (31 - i) * ((a7 - b7).toNat / 2 ^ 31) +
          ((a7 - b7).toNat % 2 ^ 31) / 2 ^ i := by
        have hlo' : (a7 - b7).toNat = 2 ^ i * (2 ^ (31 - i) * ((a7 - b7).toNat / 2 ^ 31)) +
            (a7 - b7).toNat % 2 ^ 31 := by
          rw [← Nat.mul_assoc, ← h1]
          exact hlo
        calc (a7 - b7).toNat / 2 ^ i
          _ = (2 ^ i * (2 ^ (31 - i) * ((a7 - b7).toNat / 2 ^ 31)) +
                (a7 - b7).toNat % 2 ^ 31) / 2 ^ i := congrArg (· / 2 ^ i) hlo'
          _ = 2 ^ (31 - i) * ((a7 - b7).toNat / 2 ^ 31) +
                ((a7 - b7).toNat % 2 ^ 31) / 2 ^ i := Nat.mul_add_div hpos _ _
      have hd2 : (2 ^ 31 + (a7 - b7).toNat % 2 ^ 31) / 2 ^ i =
          2 ^ (31 - i) + ((a7 - b7).toNat % 2 ^ 31) / 2 ^ i := by
        have hsum' : 2 ^ 31 + (a7 - b7).toNat % 2 ^ 31 =
            2 ^ i * 2 ^ (31 - i) + (a7 - b7).toNat % 2 ^ 31 := by rw [h1]
        rw [hsum', Nat.mul_add_div hpos]
      rw [hd1, hd2, h2]
      have hm1 : (2 * 2 ^ (31 - i - 1) * ((a7 - b7).toNat / 2 ^ 31) +
          (a7 - b7).toNat % 2 ^ 31 / 2 ^ i) % 2 = ((a7 - b7).toNat % 2 ^ 31 / 2 ^ i) % 2 := by
        rw [Nat.mul_assoc, Nat.mul_add_mod_self_left]
      have hm2 : (2 * 2 ^ (31 - i - 1) + (a7 - b7).toNat % 2 ^ 31 / 2 ^ i) % 2 =
          ((a7 - b7).toNat % 2 ^ 31 / 2 ^ i) % 2 := by
        rw [Nat.mul_add_mod_self_left]
      rw [hm1, hm2]
    · by_cases heq : i = 31
      · subst heq
        simp only [decide_true, Bool.true_or, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.one_and_eq_mod_two]
        rw [Nat.add_div_left _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hm]
        decide
      · have hne : 31 ≠ i := by omega
        have hlt1 : (a7 - b7).toNat < 2 ^ i := by
          have : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hlt2 : 2 ^ 31 + (a7 - b7).toNat % 2 ^ 31 < 2 ^ i := by
          have : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [decide_eq_false hne, Bool.false_or, Nat.testBit_lt_two_pow hlt1,
          Nat.testBit_lt_two_pow hlt2]
  have htopVal : ((if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) -
      (a7 - b7).ushiftRight 31 + 1#32 =
      BitVec.ofNat 32 (2 * (if a7.ult b7 then 1 else 0) + 1 - (a7 - b7).toNat / 2 ^ 31) := by
    have hsh : ((a7 - b7).ushiftRight 31) = BitVec.ofNat 32 ((a7 - b7).toNat / 2 ^ 31) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv32_ushr_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hsh]
    rcases (by omega : (a7 - b7).toNat / 2 ^ 31 = 0 ∨ (a7 - b7).toNat / 2 ^ 31 = 1) with h0 | h1
    · rw [h0]
      by_cases hu : a7.ult b7 = true <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] <;> decide
    · rw [h1]
      by_cases hu : a7.ult b7 = true <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] <;> decide
  refine ⟨2 * (if a7.ult b7 then 1 else 0) + 1 - (a7 - b7).toNat / 2 ^ 31, ?_, ?_, by omega, ?_⟩
  · split <;> omega
  · rw [htopVal, BitVec.toNat_mul, BitVec.toNat_ofNat, show (19#32 : BitVec 32).toNat = 19 from rfl]
    have hle : 2 * (if a7.ult b7 then 1 else 0) + 1 - (a7 - b7).toNat / 2 ^ 31 ≤ 3 := by
      split <;> omega
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  · rw [ht2]
    have hdiv := Nat.div_add_mod (a7 - b7).toNat (2 ^ 31)
    by_cases hu : a7.ult b7 = true
    · simp only [hu, ↓reduceIte] at hsub ⊢
      omega
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
      omega

private theorem pfSubStep_exact (a b bor : BitVec 32) (_hbor : bor.toNat ≤ 57) :
    let (d, bout) := pfSubStep a b bor
    bout.toNat ≤ 2 ∧ d.toNat + b.toNat + bor.toNat = a.toNat + 2 ^ 32 * bout.toNat := by
  dsimp only [pfSubStep]
  have h1 := bv32_sub_borrow_eq a bor
  have h2 := bv32_sub_borrow_eq (a - bor) b
  have hb1 : (if a.ult bor then (1#32 : BitVec 32) else 0#32).toNat =
      if a.ult bor then 1 else 0 := by split <;> rfl
  have hb2 : (if (a - bor).ult b then (1#32 : BitVec 32) else 0#32).toNat =
      if (a - bor).ult b then 1 else 0 := by split <;> rfl
  have hbo : ((if (a - bor).ult b then (1#32 : BitVec 32) else 0#32) +
      (if a.ult bor then 1#32 else 0#32)).toNat =
      (if (a - bor).ult b then 1 else 0) + (if a.ult bor then 1 else 0) := by
    rw [BitVec.toNat_add, hb2, hb1, Nat.mod_eq_of_lt (by split <;> split <;> omega)]
  have hle : (if (a - bor).ult b then 1 else 0) + (if a.ult bor then 1 else 0) ≤ 2 := by
    split <;> split <;> omega
  refine ⟨by omega, ?_⟩
  by_cases h1u : a.ult bor = true <;> by_cases h2u : (a - bor).ult b = true <;>
    simp only [h1u, h2u, Bool.false_eq_true, ↓reduceIte] at h1 h2 hbo ⊢ <;> omega

private theorem pfSubLoop_exact :
    ∀ (as bs : List (BitVec 32)) (bor : BitVec 32),
      as.length = bs.length → bor.toNat ≤ 57 →
      let (ws, bout) := pfSubLoop as bs bor
      ws.length = as.length ∧ (as ≠ [] → bout.toNat ≤ 2) ∧ (as = [] → bout = bor) ∧
      limbs32Val ws + limbs32Val bs + bor.toNat =
        limbs32Val as + 2 ^ (32 * as.length) * bout.toNat
  | [], [], bor, _, _ => ⟨rfl, fun h => absurd rfl h, fun _ => rfl, by simp [limbs32Val]⟩
  | _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | a :: as, b :: bs, bor, hlen, hbor => by
    dsimp only [pfSubLoop]
    have hst := pfSubStep_exact a b bor hbor
    rcases hs : pfSubStep a b bor with ⟨d, b'⟩
    rw [hs] at hst
    dsimp only at hst
    have hrec := pfSubLoop_exact as bs b' (by simpa using hlen) (by omega)
    rcases hl : pfSubLoop as bs b' with ⟨ws, bout⟩
    rw [hl] at hrec
    dsimp only at hrec
    refine ⟨by simp [hrec.1], ?_, fun h => by simp at h, ?_⟩
    · intro _
      cases as with
      | nil =>
        rw [hrec.2.2.1 rfl]
        exact hst.1
      | cons _ _ => exact hrec.2.1 (List.cons_ne_nil _ _)
    · simp only [limbs32Val, List.length_cons]
      have hpow : 2 ^ (32 * (as.length + 1)) = 2 ^ 32 * 2 ^ (32 * as.length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hpow]
      grind (ematch := 0)

@[expose] public section

theorem pfSub8Words_spec (a b : List (BitVec 32)) (ha : a.length = 8) (hb : b.length = 8) :
    let out := pfSub8Words a b
    out.length = 8 ∧
    (limbs32Val out + limbs32Val b) % p25519 = limbs32Val a % p25519 := by
  dsimp only [pfSub8Words]
  have hpre := pfSubPre_exact (a.getD 7 0#32) (b.getD 7 0#32)
  rcases hp : pfSubPre (a.getD 7 0#32) (b.getD 7 0#32) with ⟨s0, t2⟩
  rw [hp] at hpre
  dsimp only at hpre
  rcases hpre with ⟨top, htopLe, hs0, ht2ge, ht2eq⟩
  have hlp := pfSubLoop_exact (a.take 7) (b.take 7) s0 (by simp [ha, hb]) (by omega)
  rcases hl : pfSubLoop (a.take 7) (b.take 7) s0 with ⟨lo7, b7⟩
  rw [hl] at hlp
  dsimp only at hlp
  have hne : a.take 7 ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [ha] at this
  have hb7le : b7.toNat ≤ 2 := hlp.2.1 hne
  have hloLen : lo7.length = 7 := by
    rw [hlp.1]
    simp [ha]
  have haLen7 : (a.take 7).length = 7 := by simp [ha]
  have haSplit : limbs32Val a = limbs32Val (a.take 7) + 2 ^ 224 * (a.getD 7 0#32).toNat := by
    match a, ha with
    | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
      have h := limbs32Val_append [x0, x1, x2, x3, x4, x5, x6] [x7]
      simpa [limbs32Val] using h
  have hbSplit : limbs32Val b = limbs32Val (b.take 7) + 2 ^ 224 * (b.getD 7 0#32).toNat := by
    match b, hb with
    | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
      have h := limbs32Val_append [x0, x1, x2, x3, x4, x5, x6] [x7]
      simpa [limbs32Val] using h
  refine ⟨by simp [hloLen], ?_⟩
  have hsub7 : (t2 - b7).toNat = t2.toNat - b7.toNat := by
    have h := bv32_sub_borrow_eq t2 b7
    have hnf : t2.ult b7 = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]
      omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte] at h
    omega
  rw [limbs32Val_append, hloLen, show limbs32Val [t2 - b7] = (t2 - b7).toNat by simp [limbs32Val],
    hsub7, haSplit, hbSplit]
  rw [haLen7] at hlp
  have h224 : 2 ^ (32 * 7) = 2 ^ 224 := rfl
  have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by decide
  have hsum : limbs32Val lo7 + 2 ^ 224 * (t2.toNat - b7.toNat) +
      (limbs32Val (b.take 7) + 2 ^ 224 * (b.getD 7 0#32).toNat) + s0.toNat =
      (limbs32Val (a.take 7) + 2 ^ 224 * (a.getD 7 0#32).toNat) + 2 ^ 255 * top := by
    have h1 := hlp.2.2.2
    rw [h224] at h1
    have : 2 ^ 224 * (t2.toNat - b7.toNat) + 2 ^ 224 * b7.toNat = 2 ^ 224 * t2.toNat := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    grind (ematch := 0)
  have hmod1 : (limbs32Val lo7 + 2 ^ 224 * (t2.toNat - b7.toNat) +
      (limbs32Val (b.take 7) + 2 ^ 224 * (b.getD 7 0#32).toNat) + 19 * top) % p25519 =
      (limbs32Val (a.take 7) + 2 ^ 224 * (a.getD 7 0#32).toNat + 19 * top) % p25519 := by
    calc (limbs32Val lo7 + 2 ^ 224 * (t2.toNat - b7.toNat) +
          (limbs32Val (b.take 7) + 2 ^ 224 * (b.getD 7 0#32).toNat) + 19 * top) % p25519
      _ = (limbs32Val lo7 + 2 ^ 224 * (t2.toNat - b7.toNat) +
          (limbs32Val (b.take 7) + 2 ^ 224 * (b.getD 7 0#32).toNat) + s0.toNat) % p25519 := by
        rw [hs0]
      _ = ((limbs32Val (a.take 7) + 2 ^ 224 * (a.getD 7 0#32).toNat) + 2 ^ 255 * top) % p25519 := by
        rw [hsum]
      _ = (limbs32Val (a.take 7) + 2 ^ 224 * (a.getD 7 0#32).toNat + 19 * top) % p25519 :=
        mod_p25519_fold255 _ _
  have hcancel : ∀ x y k : Nat, (x + k) % p25519 = (y + k) % p25519 → x % p25519 = y % p25519 := by
    intro x y k h
    have hp : 0 < p25519 := by decide
    have hk : k % p25519 < p25519 := Nat.mod_lt k hp
    have h1 := congrArg (fun t => (t + (p25519 - k % p25519)) % p25519) h
    have hsimp : ∀ z : Nat, ((z + k) % p25519 + (p25519 - k % p25519)) % p25519 = z % p25519 := by
      intro z
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hdiv := Nat.div_add_mod k p25519
      have hk' : k + (p25519 - k % p25519) = p25519 * (k / p25519 + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hk', Nat.add_mul_mod_self_left]
    rwa [hsimp x, hsimp y] at h1
  exact hcancel _ _ (19 * top) hmod1

end

private theorem pfDblAddPre_exact (z7 g7 : BitVec 32) :
    let (t0, rem7) := pfDblAddPre z7 g7
    t0.toNat = 19 * ((2 * z7.toNat + g7.toNat) / 2 ^ 31) ∧ t0.toNat ≤ 95 ∧
    rem7.toNat = (2 * z7.toNat + g7.toNat) % 2 ^ 31 ∧ rem7.toNat < 2 ^ 31 := by
  dsimp only [pfDblAddPre]
  have hz := z7.isLt
  have hg := g7.isLt
  have hz' := bv32_dbl_lo31 z7
  have hg' := bv32_clear31 g7
  have ht0 := bv32_ushr_toNat z7 30
  have hs1 := bv32_ushr_toNat g7 31
  have hzlt : ((z7 <<< 2).ushiftRight 1).toNat < 2 ^ 31 := by
    rw [hz']
    have := Nat.mod_lt z7.toNat (by decide : 0 < 2 ^ 30)
    omega
  have hglt : ((g7 <<< 1).ushiftRight 1).toNat < 2 ^ 31 := by
    rw [hg']
    exact Nat.mod_lt _ (by decide)
  have ha5 : (((z7 <<< 2).ushiftRight 1) + ((g7 <<< 1).ushiftRight 1)).toNat =
      2 * (z7.toNat % 2 ^ 30) + g7.toNat % 2 ^ 31 := by
    rw [BitVec.toNat_add, hz', hg', Nat.mod_eq_of_lt (by omega)]
  have hc : ((((z7 <<< 2).ushiftRight 1) + ((g7 <<< 1).ushiftRight 1)).ushiftRight 31).toNat =
      (2 * (z7.toNat % 2 ^ 30) + g7.toNat % 2 ^ 31) / 2 ^ 31 := by
    rw [bv32_ushr_toNat, ha5]
  have hdivz := Nat.div_add_mod z7.toNat (2 ^ 30)
  have hdivg := Nat.div_add_mod g7.toNat (2 ^ 31)
  have htop : (z7.ushiftRight 30 + g7.ushiftRight 31 +
      (((z7 <<< 2).ushiftRight 1) + ((g7 <<< 1).ushiftRight 1)).ushiftRight 31).toNat =
      (2 * z7.toNat + g7.toNat) / 2 ^ 31 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, ht0, hs1, hc,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hrem :
    (((((z7 <<< 2).ushiftRight 1) + ((g7 <<< 1).ushiftRight 1)) <<< 1).ushiftRight 1).toNat =
      (2 * z7.toNat + g7.toNat) % 2 ^ 31 := by
    rw [bv32_clear31, ha5]
    omega
  have h19 : (19#32 : BitVec 32).toNat = 19 := rfl
  refine ⟨?_, ?_, hrem, by rw [hrem]; exact Nat.mod_lt _ (by decide)⟩
  · rw [BitVec.toNat_mul, htop, h19, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  · rw [BitVec.toNat_mul, htop, h19, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem pfDblAddStep_exact (z g cin : BitVec 32) (_hcin : cin.toNat ≤ 95) :
    let (s, cout) := pfDblAddStep z g cin
    cout.toNat ≤ 3 ∧ s.toNat + 2 ^ 32 * cout.toNat = 2 * z.toNat + g.toNat + cin.toNat := by
  dsimp only [pfDblAddStep]
  have hz := z.isLt
  have hg := g.isLt
  have hdc := bv32_ushr_toNat z 31
  have hz2 : (z <<< 1).toNat + 2 ^ 32 * (z.ushiftRight 31).toNat = 2 * z.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, hdc]
    have h1 := Nat.div_add_mod z.toNat (2 ^ 31)
    have h2 : z.toNat * 2 = (z.toNat / 2 ^ 31) * 2 ^ 32 + 2 * (z.toNat % 2 ^ 31) := by omega
    have h3 : z.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
    rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have hc1 := bv32_add_carry_eq (z <<< 1) cin
  have hc2 := bv32_add_carry_eq ((z <<< 1) + cin) g
  have hb1 : (if ((z <<< 1) + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
      if ((z <<< 1) + cin).ult cin then 1 else 0 := by split <;> rfl
  have hb2 : (if (((z <<< 1) + cin) + g).ult g then (1#32 : BitVec 32) else 0#32).toNat =
      if (((z <<< 1) + cin) + g).ult g then 1 else 0 := by split <;> rfl
  have hco : ((if ((z <<< 1) + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
      z.ushiftRight 31 + (if (((z <<< 1) + cin) + g).ult g then 1#32 else 0#32)).toNat =
      (if ((z <<< 1) + cin).ult cin then 1 else 0) + (z.ushiftRight 31).toNat +
        (if (((z <<< 1) + cin) + g).ult g then 1 else 0) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hb1, hb2]
    by_cases h1u : ((z <<< 1) + cin).ult cin = true <;>
    by_cases h2u : (((z <<< 1) + cin) + g).ult g = true <;>
      simp only [h1u, h2u, Bool.false_eq_true, ↓reduceIte] <;>
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hle : (if ((z <<< 1) + cin).ult cin then 1 else 0) + (z.ushiftRight 31).toNat +
      (if (((z <<< 1) + cin) + g).ult g then 1 else 0) ≤ 3 := by
    split <;> split <;> omega
  omega

private theorem pfDblAddLoop_exact :
    ∀ (zs gs : List (BitVec 32)) (cin : BitVec 32),
      zs.length = gs.length → cin.toNat ≤ 95 →
      let (ws, cout) := pfDblAddLoop zs gs cin
      ws.length = zs.length ∧ (zs ≠ [] → cout.toNat ≤ 3) ∧ (zs = [] → cout = cin) ∧
      limbs32Val ws + 2 ^ (32 * zs.length) * cout.toNat =
        2 * limbs32Val zs + limbs32Val gs + cin.toNat
  | [], [], cin, _, _ => ⟨rfl, fun h => absurd rfl h, fun _ => rfl, by simp [limbs32Val]⟩
  | _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | z :: zs, g :: gs, cin, hlen, hcin => by
    dsimp only [pfDblAddLoop]
    have hst := pfDblAddStep_exact z g cin hcin
    rcases hs : pfDblAddStep z g cin with ⟨s, c'⟩
    rw [hs] at hst
    dsimp only at hst
    have hrec := pfDblAddLoop_exact zs gs c' (by simpa using hlen) (by omega)
    rcases hl : pfDblAddLoop zs gs c' with ⟨ws, cout⟩
    rw [hl] at hrec
    dsimp only at hrec
    refine ⟨by simp [hrec.1], ?_, fun h => by simp at h, ?_⟩
    · intro _
      cases zs with
      | nil =>
        rw [hrec.2.2.1 rfl]
        exact hst.1
      | cons _ _ => exact hrec.2.1 (List.cons_ne_nil _ _)
    · simp only [limbs32Val, List.length_cons]
      have hpow : 2 ^ (32 * (zs.length + 1)) = 2 ^ 32 * 2 ^ (32 * zs.length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hpow]
      grind (ematch := 0)

@[expose] public section

theorem pfDblAdd8Words_spec (z g : List (BitVec 32)) (hz : z.length = 8) (hg : g.length = 8) :
    let out := pfDblAdd8Words z g
    out.length = 8 ∧
    limbs32Val out % p25519 = (2 * limbs32Val z + limbs32Val g) % p25519 := by
  dsimp only [pfDblAdd8Words]
  have hpre := pfDblAddPre_exact (z.getD 7 0#32) (g.getD 7 0#32)
  rcases hp : pfDblAddPre (z.getD 7 0#32) (g.getD 7 0#32) with ⟨t0, rem7⟩
  rw [hp] at hpre
  dsimp only at hpre
  have hlp := pfDblAddLoop_exact (z.take 7) (g.take 7) t0 (by simp [hz, hg]) hpre.2.1
  rcases hl : pfDblAddLoop (z.take 7) (g.take 7) t0 with ⟨lo7, c7⟩
  rw [hl] at hlp
  dsimp only at hlp
  have hne : z.take 7 ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hz] at this
  have hc7le : c7.toNat ≤ 3 := hlp.2.1 hne
  have hloLen : lo7.length = 7 := by
    rw [hlp.1]
    simp [hz]
  have hzLen7 : (z.take 7).length = 7 := by simp [hz]
  have hzSplit : limbs32Val z = limbs32Val (z.take 7) + 2 ^ 224 * (z.getD 7 0#32).toNat := by
    match z, hz with
    | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
      have h := limbs32Val_append [x0, x1, x2, x3, x4, x5, x6] [x7]
      simpa [limbs32Val] using h
  have hgSplit : limbs32Val g = limbs32Val (g.take 7) + 2 ^ 224 * (g.getD 7 0#32).toNat := by
    match g, hg with
    | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
      have h := limbs32Val_append [x0, x1, x2, x3, x4, x5, x6] [x7]
      simpa [limbs32Val] using h
  refine ⟨by simp [hloLen], ?_⟩
  rw [limbs32Val_append, hloLen,
    show limbs32Val [rem7 + c7] = (rem7 + c7).toNat by simp [limbs32Val],
    BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : rem7.toNat + c7.toNat < 2 ^ 32)]
  rw [hzLen7] at hlp
  have hsum : limbs32Val lo7 + 2 ^ 224 * (rem7.toNat + c7.toNat) =
      2 * limbs32Val (z.take 7) + limbs32Val (g.take 7) + 2 ^ 224 * rem7.toNat + t0.toNat := by
    have h224 : 2 ^ (32 * 7) = 2 ^ 224 := rfl
    have := hlp.2.2.2
    rw [h224] at this
    grind (ematch := 0)
  rw [hsum, hpre.1, hpre.2.2.1, hzSplit, hgSplit]
  have hdiv := Nat.div_add_mod (2 * (z.getD 7 0#32).toNat + (g.getD 7 0#32).toNat) (2 ^ 31)
  have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by decide
  let q := (2 * (z.getD 7 0#32).toNat + (g.getD 7 0#32).toNat) / 2 ^ 31
  let r := (2 * (z.getD 7 0#32).toNat + (g.getD 7 0#32).toNat) % 2 ^ 31
  have hR : 2 * (limbs32Val (z.take 7) + 2 ^ 224 * (z.getD 7 0#32).toNat) +
      (limbs32Val (g.take 7) + 2 ^ 224 * (g.getD 7 0#32).toNat) =
      (2 * limbs32Val (z.take 7) + limbs32Val (g.take 7) + 2 ^ 224 * r) + 2 ^ 255 * q := by
    have : 2 * (z.getD 7 0#32).toNat + (g.getD 7 0#32).toNat = 2 ^ 31 * q + r := by omega
    grind (ematch := 0)
  rw [hR, mod_p25519_fold255]

end

private theorem addCarryLoop_exact :
    ∀ (xs : List (BitVec 32)) (cin : BitVec 32),
      let (ws, cout) := addCarryLoop xs cin
      ws.length = xs.length ∧ (xs ≠ [] → cout.toNat ≤ 1) ∧
      limbs32Val ws + 2 ^ (32 * xs.length) * cout.toNat = limbs32Val xs + cin.toNat
  | [], cin => ⟨rfl, fun h => absurd rfl h, by simp [limbs32Val]⟩
  | a :: rest, cin => by
    dsimp only [addCarryLoop]
    have hc := bv32_add_carry_eq a cin
    have hb : (if (a + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
        if (a + cin).ult cin then 1 else 0 := by split <;> rfl
    have hrec := addCarryLoop_exact rest (if (a + cin).ult cin then 1#32 else 0#32)
    rcases hl : addCarryLoop rest (if (a + cin).ult cin then 1#32 else 0#32) with ⟨ws, cout⟩
    rw [hl] at hrec
    dsimp only at hrec
    refine ⟨by simp [hrec.1], ?_, ?_⟩
    · intro _
      cases rest with
      | nil =>
        dsimp only [addCarryLoop] at hl
        injection hl with _ hco
        subst hco
        rw [hb]
        split <;> omega
      | cons _ _ => exact hrec.2.1 (List.cons_ne_nil _ _)
    · simp only [limbs32Val, List.length_cons]
      have hpow : 2 ^ (32 * (rest.length + 1)) = 2 ^ 32 * 2 ^ (32 * rest.length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hb] at hrec
      rw [hpow]
      grind (ematch := 0)

@[expose] public section

theorem c2FoldZWords_spec (z : List (BitVec 32)) (hz : z.length = 8) :
    let out := c2FoldZWords z
    out.length = 8 ∧
    limbs32Val out < 2 ^ 255 + 19 ∧
    limbs32Val out % p25519 = limbs32Val z % p25519 := by
  dsimp only [c2FoldZWords]
  let z7 := z.getD 7 0#32
  let z7' := (z7 <<< 1).ushiftRight 1
  let c0 := (z7.sshiftRight 31) &&& 19#32
  have hc0 : c0.toNat = 19 * (z7.toNat / 2 ^ 31) := by
    dsimp only [c0]
    have hz7 := z7.isLt
    have htoInt : (z7.sshiftRight 31).toInt = z7.toInt / 2 ^ 31 := by
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      rfl
    by_cases h : z7.toNat < 2 ^ 31
    · have hs : z7.sshiftRight 31 = 0#32 := by
        apply BitVec.eq_of_toInt_eq
        rw [htoInt, BitVec.toInt]
        have h2 : 2 * z7.toNat < 2 ^ 32 := by omega
        simp only [h2, ↓reduceIte]
        have : (z7.toNat : Int) / 2 ^ 31 = 0 := by omega
        rw [this]
        decide
      rw [hs, BitVec.zero_and, Nat.div_eq_of_lt h]
      rfl
    · have hs : z7.sshiftRight 31 = 0xffffffff#32 := by
        apply BitVec.eq_of_toInt_eq
        rw [htoInt, BitVec.toInt]
        have h2 : ¬ (2 * z7.toNat < 2 ^ 32) := by omega
        simp only [h2, ↓reduceIte]
        have : ((z7.toNat : Int) - ((2 ^ 32 : Nat) : Int)) / 2 ^ 31 = -1 := by omega
        rw [this]
        decide
      rw [hs, show (0xffffffff#32 : BitVec 32) &&& 19#32 = 19#32 by decide,
        show z7.toNat / 2 ^ 31 = 1 by omega]; rfl
  have hz7' : z7'.toNat = z7.toNat % 2 ^ 31 := bv32_clear31 z7
  have hlen8 : (z.take 7 ++ [z7']).length = 8 := by simp [hz]
  have hlp := addCarryLoop_exact (z.take 7 ++ [z7']) c0
  rcases hl : addCarryLoop (z.take 7 ++ [z7']) c0 with ⟨ws, cout⟩
  rw [hl] at hlp
  dsimp only at hlp ⊢
  have hbaseLt : limbs32Val (z.take 7 ++ [z7']) < 2 ^ 255 := by
    rw [limbs32Val_append, show (z.take 7).length = 7 by simp [hz],
      show limbs32Val [z7'] = z7'.toNat by simp [limbs32Val], hz7']
    have hlo : limbs32Val (z.take 7) < 2 ^ 224 := by
      have := X25519_1Bio.limbs32Val_lt_pow (z.take 7)
      rwa [show (z.take 7).length = 7 by simp [hz]] at this
    have hrem : z7.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
    have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by decide
    have : 2 ^ 224 * (z7.toNat % 2 ^ 31) ≤ 2 ^ 224 * (2 ^ 31 - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_sub, Nat.mul_one, h255] at this
    omega
  have hc0le : c0.toNat ≤ 19 := by
    rw [hc0]
    have := z7.isLt
    omega
  have hcout0 : cout.toNat = 0 := by
    have h1 := hlp.2.2
    rw [hlen8] at h1
    have h256 : 2 ^ 255 + 19 < 2 ^ (32 * 8) := by decide
    omega
  have hval : limbs32Val ws = limbs32Val (z.take 7 ++ [z7']) + 19 * (z7.toNat / 2 ^ 31) := by
    have h1 := hlp.2.2
    rw [hlen8, hcout0, Nat.mul_zero, Nat.add_zero, hc0] at h1
    exact h1
  have hzSplit : limbs32Val z = limbs32Val (z.take 7) + 2 ^ 224 * z7.toNat := by
    dsimp only [z7]
    match z, hz with
    | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
      have h := limbs32Val_append [x0, x1, x2, x3, x4, x5, x6] [x7]
      simpa [limbs32Val] using h
  have hz7lt : z7.toNat < 2 ^ 32 := z7.isLt
  refine ⟨by rw [hlp.1, hlen8], by omega, ?_⟩
  rw [hval, limbs32Val_append, show (z.take 7).length = 7 by simp [hz],
    show limbs32Val [z7'] = z7'.toNat by simp [limbs32Val], hz7', hzSplit]
  have hdiv := Nat.div_add_mod z7.toNat (2 ^ 31)
  have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by decide
  have hR : limbs32Val (z.take 7) + 2 ^ 224 * z7.toNat =
      (limbs32Val (z.take 7) + 2 ^ 224 * (z7.toNat % 2 ^ 31)) + 2 ^ 255 * (z7.toNat / 2 ^ 31) := by
    grind (ematch := 0)
  rw [hR, mod_p25519_fold255]

end

private theorem feDblPre_exact (a7 : BitVec 32) :
    let (t0, rem7) := feDblPre a7
    t0.toNat = 19 * ((2 * a7.toNat) / 2 ^ 31) ∧ t0.toNat ≤ 57 ∧
    rem7.toNat = (2 * a7.toNat) % 2 ^ 31 ∧ rem7.toNat < 2 ^ 31 := by
  dsimp only [feDblPre]
  have ha := a7.isLt
  have ht0 := bv32_ushr_toNat a7 30
  have hrem := bv32_dbl_lo31 a7
  have hdiv := Nat.div_add_mod a7.toNat (2 ^ 30)
  have hm : a7.toNat % 2 ^ 30 < 2 ^ 30 := Nat.mod_lt _ (by decide)
  have hq : a7.toNat / 2 ^ 30 = (2 * a7.toNat) / 2 ^ 31 := by omega
  have hr : 2 * (a7.toNat % 2 ^ 30) = (2 * a7.toNat) % 2 ^ 31 := by omega
  have h19 : (19#32 : BitVec 32).toNat = 19 := rfl
  refine ⟨?_, ?_, by rw [hrem, hr], by rw [hrem]; omega⟩
  · rw [BitVec.toNat_mul, ht0, h19, Nat.mod_eq_of_lt (by omega), hq, Nat.mul_comm]
  · rw [BitVec.toNat_mul, ht0, h19, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem feDblStep_exact (a cin : BitVec 32) (_hcin : cin.toNat ≤ 57) :
    let (s, cout) := feDblStep a cin
    cout.toNat ≤ 2 ∧ s.toNat + 2 ^ 32 * cout.toNat = 2 * a.toNat + cin.toNat := by
  dsimp only [feDblStep]
  have ha := a.isLt
  have hdc := bv32_ushr_toNat a 31
  have ha2 : (a <<< 1).toNat + 2 ^ 32 * (a.ushiftRight 31).toNat = 2 * a.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, hdc]
    have h1 := Nat.div_add_mod a.toNat (2 ^ 31)
    have h2 : a.toNat * 2 = (a.toNat / 2 ^ 31) * 2 ^ 32 + 2 * (a.toNat % 2 ^ 31) := by omega
    have h3 : a.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
    rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have hc1 := bv32_add_carry_eq (a <<< 1) cin
  have hb1 : (if ((a <<< 1) + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
      if ((a <<< 1) + cin).ult cin then 1 else 0 := by split <;> rfl
  have hco : ((if ((a <<< 1) + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
      a.ushiftRight 31).toNat =
      (if ((a <<< 1) + cin).ult cin then 1 else 0) + (a.ushiftRight 31).toNat := by
    rw [BitVec.toNat_add, hb1]
    by_cases h1u : ((a <<< 1) + cin).ult cin = true <;>
      simp only [h1u, Bool.false_eq_true, ↓reduceIte] <;> rw [Nat.mod_eq_of_lt (by omega)]
  have hle : (if ((a <<< 1) + cin).ult cin then 1 else 0) + (a.ushiftRight 31).toNat ≤ 2 := by
    split <;> omega
  omega

private theorem feDblLoop_exact :
    ∀ (as : List (BitVec 32)) (cin : BitVec 32),
      cin.toNat ≤ 57 →
      let (ws, cout) := feDblLoop as cin
      ws.length = as.length ∧ (as ≠ [] → cout.toNat ≤ 2) ∧ (as = [] → cout = cin) ∧
      limbs32Val ws + 2 ^ (32 * as.length) * cout.toNat = 2 * limbs32Val as + cin.toNat
  | [], cin, _ => ⟨rfl, fun h => absurd rfl h, fun _ => rfl, by simp [limbs32Val]⟩
  | a :: rest, cin, hcin => by
    dsimp only [feDblLoop]
    have hst := feDblStep_exact a cin hcin
    rcases hs : feDblStep a cin with ⟨s, c'⟩
    rw [hs] at hst
    dsimp only at hst
    have hrec := feDblLoop_exact rest c' (by omega)
    rcases hl : feDblLoop rest c' with ⟨ws, cout⟩
    rw [hl] at hrec
    dsimp only at hrec
    refine ⟨by simp [hrec.1], ?_, fun h => by simp at h, ?_⟩
    · intro _
      cases rest with
      | nil =>
        rw [hrec.2.2.1 rfl]
        exact hst.1
      | cons _ _ => exact hrec.2.1 (List.cons_ne_nil _ _)
    · simp only [limbs32Val, List.length_cons]
      have hpow : 2 ^ (32 * (rest.length + 1)) = 2 ^ 32 * 2 ^ (32 * rest.length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hpow]
      grind (ematch := 0)

@[expose] public section

theorem feDbl8Words_spec (a : List (BitVec 32)) (ha : a.length = 8) :
    let out := feDbl8Words a
    out.length = 8 ∧
    limbs32Val out % p25519 = (2 * limbs32Val a) % p25519 := by
  dsimp only [feDbl8Words]
  have hpre := feDblPre_exact (a.getD 7 0#32)
  rcases hp : feDblPre (a.getD 7 0#32) with ⟨t0, rem7⟩
  rw [hp] at hpre
  dsimp only at hpre
  have hlp := feDblLoop_exact (a.take 7) t0 hpre.2.1
  rcases hl : feDblLoop (a.take 7) t0 with ⟨lo7, c7⟩
  rw [hl] at hlp
  dsimp only at hlp
  have hne : a.take 7 ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [ha] at this
  have hc7le : c7.toNat ≤ 2 := hlp.2.1 hne
  have hloLen : lo7.length = 7 := by
    rw [hlp.1]
    simp [ha]
  have haLen7 : (a.take 7).length = 7 := by simp [ha]
  have haSplit : limbs32Val a = limbs32Val (a.take 7) + 2 ^ 224 * (a.getD 7 0#32).toNat := by
    match a, ha with
    | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
      have h := limbs32Val_append [x0, x1, x2, x3, x4, x5, x6] [x7]
      simpa [limbs32Val] using h
  refine ⟨by simp [hloLen], ?_⟩
  rw [limbs32Val_append, hloLen,
    show limbs32Val [rem7 + c7] = (rem7 + c7).toNat by simp [limbs32Val],
    BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : rem7.toNat + c7.toNat < 2 ^ 32)]
  rw [haLen7] at hlp
  have hsum : limbs32Val lo7 + 2 ^ 224 * (rem7.toNat + c7.toNat) =
      2 * limbs32Val (a.take 7) + 2 ^ 224 * rem7.toNat + t0.toNat := by
    have h224 : 2 ^ (32 * 7) = 2 ^ 224 := rfl
    have := hlp.2.2.2
    rw [h224] at this
    grind (ematch := 0)
  rw [hsum, hpre.1, hpre.2.2.1, haSplit]
  have hdiv := Nat.div_add_mod (2 * (a.getD 7 0#32).toNat) (2 ^ 31)
  have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by decide
  let q := (2 * (a.getD 7 0#32).toNat) / 2 ^ 31
  let r := (2 * (a.getD 7 0#32).toNat) % 2 ^ 31
  have hR : 2 * (limbs32Val (a.take 7) + 2 ^ 224 * (a.getD 7 0#32).toNat) =
      (2 * limbs32Val (a.take 7) + 2 ^ 224 * r) + 2 ^ 255 * q := by
    have : 2 * (a.getD 7 0#32).toNat = 2 ^ 31 * q + r := by omega
    grind (ematch := 0)
  rw [hR, mod_p25519_fold255]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
