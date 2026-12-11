/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoSymV2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Spec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CodeProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SqProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519MulProof

/-!
# Phase-2B Tier 3A: Curve25519 Group Operations & Semantic `is_small_order`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveBase`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proofs directly over `Boot0Steps` on `bao1x-boot0.img`,
parameterized over `CurveBaseContracts` / `SmallOrderContracts` (instantiated with zero
assumptions in `Boot0Ed25519CurveClosed.lean`):

1. `bao1xBoot0_fe2625_reduce63_mod_p25519` (`0x6000_f326`, 178 insns): wide `< 2^63` reduction.
2. `bao1xBoot0_ed_as_projective_niels_correct` (`0x6001_1180`, 61 insns): `(Y+X, Y-X, Z, 2dT)`.
3. `bao1xBoot0_proj_double_correct` (`0x6001_0e04`, 120 insns): `square_internal` + `reduce63`.
4. `bao1xBoot0_ed_is_small_order_correct` (`0x6001_1ad8`, 113 insns): `a0 = 1#32 ↔ edIsSmallOrder`.
5. `bao1xBoot0_ed_add_niels_correct` (`0x6001_0c24`, 136 insns) &
   `bao1xBoot0_ed_sub_niels_correct` (`0x6001_16ee`, 135 insns): unified Edwards add / sub.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Entry PCs, Point Representations, Pure Curve25519 Algebra, & `.rodata` Bridges -/

@[expose] def PC_ED_ADD_NIELS      : BitVec 32 := 0x6001_0c24#32
@[expose] def PC_PROJ_DOUBLE       : BitVec 32 := 0x6001_0e04#32
@[expose] def PC_ED_AS_PROJ_NIELS  : BitVec 32 := 0x6001_1180#32
@[expose] def PC_ED_SUB_NIELS      : BitVec 32 := 0x6001_16ee#32
@[expose] def PC_ED_IS_SMALL_ORDER : BitVec 32 := 0x6001_1ad8#32

@[expose] def curveCalleeRegs : List Reg :=
  [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]

structure CurveCompletedPoint where
  X : Nat
  Y : Nat
  Z : Nat
  T : Nat

structure CurveProjNielsPoint where
  YpX : Nat
  YmX : Nat
  Z   : Nat
  T2d : Nat

@[expose] def CurveCompletedPoint.toProjective (C : CurveCompletedPoint) : ExtPoint :=
  ⟨feMul C.X C.T, feMul C.Y C.Z, feMul C.Z C.T, 0⟩

@[expose] def CurveCompletedPoint.toExtended (C : CurveCompletedPoint) : ExtPoint :=
  ⟨feMul C.X C.T, feMul C.Y C.Z, feMul C.Z C.T, feMul C.X C.Y⟩

@[expose] def extToProjNiels (Q : ExtPoint) : CurveProjNielsPoint :=
  ⟨feAdd Q.Y Q.X, feSub Q.Y Q.X, Q.Z % p25519, feMul ed2D Q.T⟩

@[expose] def edPointNeg (Q : ExtPoint) : ExtPoint :=
  ⟨feNeg Q.X, Q.Y % p25519, Q.Z % p25519, feNeg Q.T⟩

@[expose] def edPointSub (P Q : ExtPoint) : ExtPoint := edPointAdd P (edPointNeg Q)
@[expose] def Fe2625Bnd (B : Nat) (w : Nat → BitVec 32) : Prop := ∀ i < 10, (w i).toNat < B

/-- 4-byte alignment and strict non-wrapping (`base + 4*n < 2^32`), required by real
`bao1x-boot0.img` `memcpy`/`memset` whose `end = dst + 4*n` unsigned comparison wraps at `2^32`. -/
@[expose] def WordNoWrap (base : BitVec 32) (n : Nat) : Prop :=
  base.toNat % 4 = 0 ∧ base.toNat + 4 * n < 2 ^ 32

theorem WordNoWrap.toValid {base : BitVec 32} {n : Nat} {w : Nat → BitVec 32}
    (h : WordNoWrap base n) : (CryptoRegionV2.word base n w).Valid :=
  ⟨h.1, Nat.le_of_lt h.2⟩

@[expose] def ProjPointValid (p : BitVec 32) : Prop := WordNoWrap p 30
@[expose] def ExtPointValid (p : BitVec 32) : Prop := WordNoWrap p 40

@[expose] def ProjPointRegion (p : BitVec 32) (xW yW zW : Nat → BitVec 32) : Mem 32 → Prop :=
  (CryptoRegionV2.word p 10 xW).asSep ⋆ (CryptoRegionV2.word (p + 40#32) 10 yW).asSep ⋆
  (CryptoRegionV2.word (p + 80#32) 10 zW).asSep

@[expose] def ExtPointRegion (p : BitVec 32) (xW yW zW tW : Nat → BitVec 32) : Mem 32 → Prop :=
  (CryptoRegionV2.word p 10 xW).asSep ⋆ (CryptoRegionV2.word (p + 40#32) 10 yW).asSep ⋆
  (CryptoRegionV2.word (p + 80#32) 10 zW).asSep ⋆ (CryptoRegionV2.word (p + 120#32) 10 tW).asSep

@[expose] def feVal (w : Nat → BitVec 32) : Nat := fe2625Val (fun i => w i.val)

theorem word30_eq_projPointRegion (p : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word p 30 w).asSep =
      ProjPointRegion p w (fun i => w (10 + i)) (fun i => w (20 + i)) := by
  unfold ProjPointRegion
  rw [wordRegionV2_split_at p 10 20 w (by decide),
      wordRegionV2_split_at (p + BitVec.ofNat 32 (4 * 10)) 10 10 (fun i => w (10 + i)) (by decide)]
  have h1 : BitVec.ofNat 32 (4 * 10) = 40#32 := rfl
  have h2 : p + 40#32 + 40#32 = p + 80#32 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, show (fun i => w (10 + (10 + i))) = fun i => w (20 + i) from
      funext fun i => by congr 1; omega]; ac_rfl

theorem word40_eq_extPointRegion (p : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word p 40 w).asSep =
      ExtPointRegion p w (fun i => w (10 + i)) (fun i => w (20 + i)) (fun i => w (30 + i)) := by
  unfold ExtPointRegion
  rw [wordRegionV2_split_at p 10 30 w (by decide),
      wordRegionV2_split_at (p + BitVec.ofNat 32 (4 * 10)) 10 20 (fun i => w (10 + i)) (by decide),
      wordRegionV2_split_at (p + BitVec.ofNat 32 (4 * 10) + BitVec.ofNat 32 (4 * 10)) 10 10
        (fun i => w (10 + (10 + i))) (by decide)]
  have h1 : BitVec.ofNat 32 (4 * 10) = 40#32 := rfl
  have h2 : p + 40#32 + 40#32 = p + 80#32 := by rw [BitVec.add_assoc]; rfl
  have h3 : p + 80#32 + 40#32 = p + 120#32 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, h3, show (fun i => w (10 + (10 + i))) = fun i => w (20 + i) from
      funext fun i => by congr 1; omega,
      show (fun i => w (10 + (10 + (10 + i)))) = fun i => w (30 + i) from
      funext fun i => by congr 1; omega]; ac_rfl

private theorem p25519_pos : 0 < p25519 := by decide
private theorem pm1_sq_mod : ((p25519 - 1) * (p25519 - 1)) % p25519 = 1 := by decide
theorem feAdd_mod_p (a b : Nat) : feAdd a b % p25519 = feAdd a b :=
  Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)
theorem feSub_mod_p (a b : Nat) : feSub a b % p25519 = feSub a b :=
  Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)
theorem feMul_mod_p (a b : Nat) : feMul a b % p25519 = feMul a b :=
  Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)
theorem feSqr_mod_p (a : Nat) : feSqr a % p25519 = feSqr a :=
  Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)
private theorem mod_mul_r (a b p : Nat) : (a * (b % p)) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
private theorem mod_mul_l (a b p : Nat) : ((a % p) * b) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
private theorem mod_add_r (a b p : Nat) : (a + (b % p)) % p = (a + b) % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
private theorem mod_add_l (a b p : Nat) : ((a % p) + b) % p = (a + b) % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem feAdd_mod_congr {a a' b b' : Nat}
    (ha : a % p25519 = a' % p25519) (hb : b % p25519 = b' % p25519) : feAdd a b = feAdd a' b' := by
  unfold feAdd; rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

theorem feSub_mod_congr {a a' b b' : Nat}
    (ha : a % p25519 = a' % p25519) (hb : b % p25519 = b' % p25519) : feSub a b = feSub a' b' := by
  unfold feSub
  rw [Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt b p25519_pos)) a,
      Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt b' p25519_pos)) a',
      Nat.add_mod, ha, hb, ← Nat.add_mod]

theorem feMul_mod_congr {a a' b b' : Nat}
    (ha : a % p25519 = a' % p25519) (hb : b % p25519 = b' % p25519) : feMul a b = feMul a' b' := by
  unfold feMul; rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

theorem feSqr_mod_congr {a a' : Nat} (ha : a % p25519 = a' % p25519) :
    feSqr a = feSqr a' := feMul_mod_congr ha ha

private theorem feNeg_eq_mul_pm1 (x : Nat) : feNeg x = feMul (p25519 - 1) x := by
  unfold feNeg feSub feMul
  have hp := p25519_pos; have hxm := Nat.mod_lt x hp
  rw [Nat.zero_add, ← mod_mul_r (p25519 - 1) x p25519]
  cases h : x % p25519 with
  | zero => simp
  | succ k =>
    have hk : k + 1 < p25519 := h ▸ hxm
    have hEq : (p25519 - 1) * (k + 1) = k * p25519 + (p25519 - (k + 1)) := by
      have h1 : (p25519 - 1) * (k + 1) + (k + 1) = p25519 * (k + 1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hp]
      have h2 : k * p25519 + (p25519 - (k + 1)) + (k + 1) = p25519 * (k + 1) := by
        rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hk), Nat.mul_succ, Nat.mul_comm]
      exact Nat.add_right_cancel (h1.trans h2.symm)
    rw [hEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.sub_lt hp (Nat.succ_pos k))]

private theorem feMul_pm1_pm1 (x : Nat) :
    feMul (p25519 - 1) (feMul (p25519 - 1) x) = x % p25519 := by
  unfold feMul; rw [mod_mul_r, ← Nat.mul_assoc, ← mod_mul_l, pm1_sq_mod, Nat.one_mul]

private theorem feMul_pm1_cancel {x y : Nat} :
    feMul (p25519 - 1) x = feMul (p25519 - 1) y ↔ x % p25519 = y % p25519 :=
  ⟨fun h => by have h2 := congrArg (feMul (p25519 - 1)) h; rwa [feMul_pm1_pm1, feMul_pm1_pm1] at h2,
   fun h => feMul_mod_congr rfl h⟩

private theorem feSub_eq_neg_swap (a b : Nat) : feSub b a = feMul (p25519 - 1) (feSub a b) := by
  rw [← feNeg_eq_mul_pm1]; unfold feNeg feSub
  have hp := p25519_pos; have ham := Nat.mod_lt a hp; have hbm := Nat.mod_lt b hp
  rw [Nat.add_sub_assoc (Nat.le_of_lt ham) b, Nat.add_sub_assoc (Nat.le_of_lt hbm) a,
      ← mod_add_l b, ← mod_add_l a, ← Nat.add_sub_assoc (Nat.le_of_lt ham) (b % p25519),
      ← Nat.add_sub_assoc (Nat.le_of_lt hbm) (a % p25519), Nat.zero_add, Nat.mod_mod]
  generalize a % p25519 = x at ham ⊢; generalize b % p25519 = y at hbm ⊢
  generalize p25519 = p at hp ham hbm ⊢
  by_cases hlt : x ≤ y
  · by_cases heq : x = y
    · subst heq; rw [Nat.add_sub_cancel_left, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    · have h1 : (y + p - x) % p = y - x := by
        rw [show y + p - x = (y - x) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (x + p - y) % p = p - (y - x) := by
        rw [show x + p - y = p - (y - x) by omega, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, show p - (p - (y - x)) = y - x by omega, Nat.mod_eq_of_lt (by omega)]
  · have h1 : (y + p - x) % p = p - (x - y) := by
      rw [show y + p - x = p - (x - y) by omega, Nat.mod_eq_of_lt (by omega)]
    have h2 : (x + p - y) % p = x - y := by
      rw [show x + p - y = (x - y) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, Nat.mod_eq_of_lt (by omega)]

private theorem feAdd_neg_right (a b : Nat) : feAdd a (feNeg b) = feSub a b := by
  unfold feAdd feNeg feSub
  rw [Nat.zero_add, Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt b p25519_pos)) a, mod_add_r]

private theorem feSub_neg_right (a b : Nat) : feSub a (feNeg b) = feAdd a b := by
  rw [← feAdd_neg_right, feNeg_eq_mul_pm1, feNeg_eq_mul_pm1, feMul_pm1_pm1]
  unfold feAdd; rw [mod_add_r]

private theorem feMul_pm1_right (a b : Nat) :
    feMul a (feMul (p25519 - 1) b) = feMul (p25519 - 1) (feMul a b) := by
  unfold feMul; rw [mod_mul_r, mod_mul_r]; congr 1; ac_rfl

private theorem feMul_pm1_left (a b : Nat) :
    feMul (feMul (p25519 - 1) a) b = feMul (p25519 - 1) (feMul a b) := by
  unfold feMul; rw [mod_mul_l, mod_mul_r, Nat.mul_assoc]

private theorem feSqr_pm1 (x : Nat) : feSqr (feMul (p25519 - 1) x) = feSqr x := by
  change feMul (feMul (p25519 - 1) x) (feMul (p25519 - 1) x) = feMul x x
  rw [feMul_pm1_left, feMul_pm1_right, feMul_pm1_pm1]; unfold feMul; rw [Nat.mod_mod]

private theorem feAdd_pm1 (x y : Nat) :
    feAdd (feMul (p25519 - 1) x) (feMul (p25519 - 1) y) = feMul (p25519 - 1) (feAdd x y) := by
  unfold feAdd feMul
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_add, ← mod_mul_r]

/-- Exact Doubling Algebra (`dalek` `CompletedPoint` vs `Ed25519.edPointDouble`). -/
theorem dalekDouble_spec_eq_neg_edDouble (P : ExtPoint) (C : CurveCompletedPoint)
    (hX : C.X % p25519 = feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.Y) (feSqr P.X)))
    (hY : C.Y % p25519 = feAdd (feSqr P.Y) (feSqr P.X))
    (hZ : C.Z % p25519 = feSub (feSqr P.Y) (feSqr P.X))
    (hT : C.T % p25519 = feSub (feAdd (feSqr P.Z) (feSqr P.Z)) (feSub (feSqr P.Y) (feSqr P.X))) :
    let D := edPointDouble P
    feMul C.X C.T = feMul (p25519 - 1) D.X ∧ feMul C.Y C.Z = feMul (p25519 - 1) D.Y ∧
    feMul C.Z C.T = feMul (p25519 - 1) D.Z ∧ feMul C.X C.Y = feMul (p25519 - 1) D.T ∧
    C.toExtended.Equiv D := by
  dsimp only [edPointDouble, CurveCompletedPoint.toExtended]
  have hSum : feAdd (feSqr P.Y) (feSqr P.X) = feAdd (feSqr P.X) (feSqr P.Y) := by
    unfold feAdd; rw [Nat.add_comm]
  rw [hSum] at hX hY
  have hXm := hX.trans (feSub_mod_p _ _).symm; have hYm := hY.trans (feAdd_mod_p _ _).symm
  have hZm := hZ.trans (feSub_mod_p _ _).symm; have hTm := hT.trans (feSub_mod_p _ _).symm
  have hNegH := feNeg_eq_mul_pm1 (feAdd (feSqr P.X) (feSqr P.Y))
  have hSubT := feSub_eq_neg_swap (feSub (feSqr P.Y) (feSqr P.X)) (feAdd (feSqr P.Z) (feSqr P.Z))
  have h1 : feMul C.X C.T = feMul (p25519 - 1)
      (feMul (feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.X) (feSqr P.Y)))
        (feSub (feSub (feSqr P.Y) (feSqr P.X)) (feAdd (feSqr P.Z) (feSqr P.Z)))) := by
    rw [feMul_mod_congr hXm hTm, hSubT, feMul_pm1_right]
  have h2 : feMul C.Y C.Z = feMul (p25519 - 1)
      (feMul (feSub (feSqr P.Y) (feSqr P.X)) (feNeg (feAdd (feSqr P.X) (feSqr P.Y)))) := by
    rw [feMul_mod_congr hYm hZm, hNegH, feMul_pm1_right, feMul_pm1_pm1]
    unfold feMul; rw [Nat.mul_comm, Nat.mod_mod]
  have h3 : feMul C.Z C.T = feMul (p25519 - 1)
      (feMul (feSub (feSub (feSqr P.Y) (feSqr P.X)) (feAdd (feSqr P.Z) (feSqr P.Z)))
        (feSub (feSqr P.Y) (feSqr P.X))) := by
    rw [feMul_mod_congr hZm hTm, hSubT, feMul_pm1_right]
    unfold feMul; rw [Nat.mul_comm (feSub (feSqr P.Y) (feSqr P.X))]
  have h4 : feMul C.X C.Y = feMul (p25519 - 1)
      (feMul (feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.X) (feSqr P.Y)))
        (feNeg (feAdd (feSqr P.X) (feSqr P.Y)))) := by
    rw [feMul_mod_congr hXm hYm, hNegH, feMul_pm1_right, feMul_pm1_pm1]
    unfold feMul; rw [Nat.mod_mod]
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · change feMul (feMul C.X C.T) _ = feMul _ (feMul C.Z C.T)
    rw [h1, h3, feMul_pm1_left, feMul_pm1_right]
  · change feMul (feMul C.Y C.Z) _ = feMul _ (feMul C.Z C.T)
    rw [h2, h3, feMul_pm1_left, feMul_pm1_right]

theorem edPointDouble_scale_pm1 (P Q : ExtPoint)
    (hX : Q.X % p25519 = feMul (p25519 - 1) P.X) (hY : Q.Y % p25519 = feMul (p25519 - 1) P.Y)
    (hZ : Q.Z % p25519 = feMul (p25519 - 1) P.Z) : edPointDouble Q = edPointDouble P := by
  unfold edPointDouble
  have hXm := hX.trans (feMul_mod_p _ _).symm; have hYm := hY.trans (feMul_mod_p _ _).symm
  have hZm := hZ.trans (feMul_mod_p _ _).symm
  rw [feSqr_mod_congr hXm, feSqr_pm1, feSqr_mod_congr hYm, feSqr_pm1,
      feSqr_mod_congr hZm, feSqr_pm1, feAdd_mod_congr hXm hYm, feAdd_pm1, feSqr_pm1]

theorem mul8_neg_check_iff_smallOrder (P Q : ExtPoint)
    (hX : Q.X % p25519 = feMul (p25519 - 1) (edPointMul8 P).X)
    (hY : Q.Y % p25519 = feMul (p25519 - 1) (edPointMul8 P).Y)
    (hZ : Q.Z % p25519 = feMul (p25519 - 1) (edPointMul8 P).Z) :
    ((Q.X * 1) % p25519 = (0 * Q.Z) % p25519 ∧ (Q.Y * 1) % p25519 = (1 * Q.Z) % p25519) ↔
      edIsSmallOrder P := by
  unfold edIsSmallOrder ExtPoint.Equiv edPointNeutral; dsimp only
  simp only [Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.zero_mod]; rw [hX, hY, hZ]
  have h0 : (0 : Nat) = feMul (p25519 - 1) 0 := by unfold feMul; simp
  constructor
  · rintro ⟨hx, hy⟩; rw [h0] at hx
    exact ⟨by simpa [Nat.zero_mod] using feMul_pm1_cancel.mp hx, feMul_pm1_cancel.mp hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨by rw [h0]; exact feMul_pm1_cancel.mpr (by simpa [Nat.zero_mod] using hx),
           feMul_pm1_cancel.mpr hy⟩

theorem dalekAddNiels_asExt_eq (P Q : ExtPoint) (C : CurveCompletedPoint)
    (hX : C.X % p25519 = feSub (feMul (feAdd P.Y P.X) (extToProjNiels Q).YpX)
                                (feMul (feSub P.Y P.X) (extToProjNiels Q).YmX))
    (hY : C.Y % p25519 = feAdd (feMul (feAdd P.Y P.X) (extToProjNiels Q).YpX)
                                (feMul (feSub P.Y P.X) (extToProjNiels Q).YmX))
    (hZ : C.Z % p25519 = feAdd (feAdd (feMul P.Z (extToProjNiels Q).Z)
                                      (feMul P.Z (extToProjNiels Q).Z))
                                (feMul P.T (extToProjNiels Q).T2d))
    (hT : C.T % p25519 = feSub (feAdd (feMul P.Z (extToProjNiels Q).Z)
                                      (feMul P.Z (extToProjNiels Q).Z))
                                (feMul P.T (extToProjNiels Q).T2d)) :
    C.toExtended = edPointAdd P Q := by
  unfold CurveCompletedPoint.toExtended edPointAdd extToProjNiels at *; dsimp only at *
  have hZZ : feMul P.Z (Q.Z % p25519) = feMul P.Z Q.Z := by unfold feMul; rw [mod_mul_r]
  have hT2d : feMul P.T (feMul ed2D Q.T) = feMul (feMul ed2D P.T) Q.T := by
    unfold feMul; rw [mod_mul_r, mod_mul_l]; congr 1; ac_rfl
  rw [hZZ, hT2d] at hZ hT
  have hXm := hX.trans (feSub_mod_p _ _).symm; have hYm := hY.trans (feAdd_mod_p _ _).symm
  have hZm := hZ.trans (feAdd_mod_p _ _).symm; have hTm := hT.trans (feSub_mod_p _ _).symm
  congr 1
  · exact feMul_mod_congr hXm hTm
  · rw [feMul_mod_congr hYm hZm]; unfold feMul; rw [Nat.mul_comm]
  · rw [feMul_mod_congr hZm hTm]; unfold feMul; rw [Nat.mul_comm]
  · exact feMul_mod_congr hXm hYm

theorem dalekSubNiels_asExt_eq (P Q : ExtPoint) (C : CurveCompletedPoint)
    (hX : C.X % p25519 = feSub (feMul (feAdd P.Y P.X) (extToProjNiels Q).YmX)
                                (feMul (feSub P.Y P.X) (extToProjNiels Q).YpX))
    (hY : C.Y % p25519 = feAdd (feMul (feAdd P.Y P.X) (extToProjNiels Q).YmX)
                                (feMul (feSub P.Y P.X) (extToProjNiels Q).YpX))
    (hZ : C.Z % p25519 = feSub (feAdd (feMul P.Z (extToProjNiels Q).Z)
                                      (feMul P.Z (extToProjNiels Q).Z))
                                (feMul P.T (extToProjNiels Q).T2d))
    (hT : C.T % p25519 = feAdd (feAdd (feMul P.Z (extToProjNiels Q).Z)
                                      (feMul P.Z (extToProjNiels Q).Z))
                                (feMul P.T (extToProjNiels Q).T2d)) :
    C.toExtended = edPointSub P Q := by
  unfold CurveCompletedPoint.toExtended edPointSub edPointAdd edPointNeg extToProjNiels at *
  dsimp only at *
  have hQYpX : feSub (Q.Y % p25519) (feNeg Q.X) = feAdd Q.Y Q.X := by
    rw [feSub_neg_right]; exact feAdd_mod_congr (Nat.mod_mod _ _) rfl
  have hQYmX : feAdd (Q.Y % p25519) (feNeg Q.X) = feSub Q.Y Q.X := by
    rw [feAdd_neg_right]; exact feSub_mod_congr (Nat.mod_mod _ _) rfl
  have hQT : feMul (feMul ed2D P.T) (feNeg Q.T) = feNeg (feMul P.T (feMul ed2D Q.T)) := by
    rw [feNeg_eq_mul_pm1, feNeg_eq_mul_pm1, feMul_pm1_right]
    apply feMul_mod_congr rfl; unfold feMul; rw [mod_mul_l, mod_mul_r]; congr 1; ac_rfl
  rw [hQYpX, hQYmX, hQT, feSub_neg_right, feAdd_neg_right]
  have hXm := hX.trans (feSub_mod_p _ _).symm; have hYm := hY.trans (feAdd_mod_p _ _).symm
  have hZm := hZ.trans (feSub_mod_p _ _).symm; have hTm := hT.trans (feAdd_mod_p _ _).symm
  congr 1
  · exact feMul_mod_congr hXm hTm
  · rw [feMul_mod_congr hYm hZm]; unfold feMul; rw [Nat.mul_comm]
  · rw [feMul_mod_congr hZm hTm]; unfold feMul; rw [Nat.mul_comm]
  · exact feMul_mod_congr hXm hYm

/-! ### `.rodata` Bridges & Limb-Sum / Wide-Square Helpers -/

theorem rodata_d2_eq_word :
    (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep =
      (CryptoRegionV2.word 0x6001_6858#32 10
        (fun i => boot0U32At (RODATA_EDWARDS_D2_OFF + 4 * i))).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  exact congrArg (fun bs : List UInt8 => Eq (bs.At 0x6001_6858#32)) (by decide)

theorem rodata_one_eq_word :
    (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep =
      (CryptoRegionV2.word 0x6001_6830#32 10
        (fun i => boot0U32At (RODATA_FE2625_ONE_OFF + 4 * i))).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  exact congrArg (fun bs : List UInt8 => Eq (bs.At 0x6001_6830#32)) (by decide)

theorem rodata_d2_bnd : Fe2625Bnd (2 ^ 26) (fun i => boot0U32At (RODATA_EDWARDS_D2_OFF + 4 * i)) :=
  fun i hi => by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide | _ + 10 => omega

theorem rodata_one_bnd : Fe2625Bnd (2 ^ 26) (fun i => boot0U32At (RODATA_FE2625_ONE_OFF + 4 * i)) :=
  fun i hi => by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide | _ + 10 => omega

theorem rodata_d2_val : feVal (fun i => boot0U32At (RODATA_EDWARDS_D2_OFF + 4 * i)) = ed2D :=
  bao1xBoot0_ed25519_rodata_exact.2.2.2.1

theorem rodata_one_val : feVal (fun i => boot0U32At (RODATA_FE2625_ONE_OFF + 4 * i)) = 1 :=
  bao1xBoot0_ed25519_rodata_exact.2.1

theorem feVal_add_limbs (a b : Nat → BitVec 32) {Ba Bb : Nat}
    (ha : Fe2625Bnd Ba a) (hb : Fe2625Bnd Bb b) (hSum : Ba + Bb ≤ 2 ^ 32) :
    Fe2625Bnd (Ba + Bb) (fun i => a i + b i) ∧ feVal (fun i => a i + b i) = feVal a + feVal b := by
  have hL : ∀ i < 10, (a i + b i).toNat = (a i).toNat + (b i).toNat := fun i hi => by
    rw [BitVec.toNat_add,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add (ha i hi) (hb i hi)) hSum)]
  refine ⟨fun i hi => by rw [hL i hi]; exact Nat.add_lt_add (ha i hi) (hb i hi), ?_⟩
  unfold feVal fe2625Val; dsimp only
  rw [hL 0 (by decide), hL 1 (by decide), hL 2 (by decide), hL 3 (by decide), hL 4 (by decide),
      hL 5 (by decide), hL 6 (by decide), hL 7 (by decide), hL 8 (by decide), hL 9 (by decide)]
  simp only [Nat.add_mul]; ac_rfl

theorem feVal_congr (a b : Nat → BitVec 32) (h : ∀ i < 10, a i = b i) :
    feVal a = feVal b := by
  unfold feVal fe2625Val; dsimp only
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
      h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide)]

theorem dalekSqInternalSpec_lt_2_62 (a : Fin 10 → BitVec 32)
    (hBnd : ∀ i : Fin 10, (a i).toNat < 2 ^ 26) :
    ∀ i : Fin 10, (dalekSqInternalSpec a i).toNat < 2 ^ 62 := by
  have addLt : ∀ {x y : BitVec 64} {mx my : Nat}, x.toNat < mx → y.toNat < my →
      mx + my ≤ 2 ^ 64 → (x + y).toNat < mx + my := fun hx hy hm => by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add hx hy) hm)]
    exact Nat.add_lt_add hx hy
  have shlLt : ∀ {x : BitVec 64} {mx : Nat}, x.toNat < mx → 2 * mx ≤ 2 ^ 64 →
      (x <<< 1).toNat < 2 * mx := fun hx hm => by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (by decide)) hm)]
    exact Nat.mul_lt_mul_of_pos_left hx (by decide)
  have mulLt : ∀ {x y : BitVec 32} {mx my : Nat}, x.toNat < mx → y.toNat < my →
      mx * my ≤ 2 ^ 64 → (x.zeroExtend 64 * y.zeroExtend 64).toNat < mx * my := fun hx hy hm => by
    have hz : ∀ v : BitVec 32, (v.zeroExtend 64).toNat = v.toNat := fun v => by
      change (v.setWidth 64).toNat = v.toNat
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))
    rw [BitVec.toNat_mul, hz, hz,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hy) hm)]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have s26 : ∀ {x : BitVec 32}, x.toNat < 2 ^ 26 → (x <<< 1).toNat < 2 ^ 27 := fun hx => by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]; omega
  have m19 : ∀ {x : BitVec 32}, x.toNat < 2 ^ 26 → (x * 19#32).toNat < 19 * 2 ^ 26 := fun hx => by
    have h19 : (19#32 : BitVec 32).toNat = 19 := rfl
    rw [BitVec.toNat_mul, h19, Nat.mod_eq_of_lt (by omega)]; omega
  have b0 := hBnd ⟨0, by decide⟩; have b1 := hBnd ⟨1, by decide⟩; have b2 := hBnd ⟨2, by decide⟩
  have b3 := hBnd ⟨3, by decide⟩; have b4 := hBnd ⟨4, by decide⟩; have b5 := hBnd ⟨5, by decide⟩
  have b6 := hBnd ⟨6, by decide⟩; have b7 := hBnd ⟨7, by decide⟩; have b8 := hBnd ⟨8, by decide⟩
  have b9 := hBnd ⟨9, by decide⟩
  have f62 : ∀ {x : BitVec 64} {m : Nat}, x.toNat < m → m ≤ 2 ^ 62 → x.toNat < 2 ^ 62 :=
    fun hx hm => Nat.lt_of_lt_of_le hx hm
  intro ⟨k, hk⟩; dsimp only [dalekSqInternalSpec]
  match k with
  | 0 => exact f62 (addLt (shlLt (addLt (addLt (mulLt (m19 b5) b5 (by decide))
      (mulLt (m19 b7) (s26 b3) (by decide)) (by decide))
      (mulLt (m19 b9) (s26 b1) (by decide)) (by decide)) (by decide))
      (addLt (mulLt (m19 b8) (s26 b2) (by decide))
      (addLt (mulLt (m19 b6) (s26 b4) (by decide)) (mulLt b0 b0 (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)
  | 1 => exact f62 (addLt (shlLt (addLt (mulLt (m19 b7) b4 (by decide))
      (mulLt (m19 b9) b2 (by decide)) (by decide)) (by decide))
      (addLt (mulLt (m19 b8) (s26 b3) (by decide))
      (addLt (mulLt (m19 b6) (s26 b5) (by decide)) (mulLt (s26 b0) b1 (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)
  | 2 => exact f62 (addLt (addLt (mulLt (m19 b8) (s26 b4) (by decide))
      (addLt (mulLt (m19 b6) b6 (by decide))
      (addLt (mulLt b2 (s26 b0) (by decide)) (mulLt (s26 b1) b1 (by decide)) (by decide))
      (by decide)) (by decide))
      (shlLt (addLt (mulLt (m19 b7) (s26 b5) (by decide))
      (mulLt (m19 b9) (s26 b3) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  | 3 => exact f62 (addLt (shlLt (addLt (mulLt (m19 b7) b6 (by decide))
      (mulLt (m19 b9) b4 (by decide)) (by decide)) (by decide))
      (addLt (mulLt (m19 b8) (s26 b5) (by decide))
      (addLt (mulLt (s26 b1) b2 (by decide)) (mulLt b3 (s26 b0) (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)
  | 4 => exact f62 (addLt (addLt (mulLt (m19 b8) (s26 b6) (by decide))
      (addLt (addLt (mulLt (s26 b3) (s26 b1) (by decide)) (mulLt b2 b2 (by decide)) (by decide))
      (mulLt b4 (s26 b0) (by decide)) (by decide)) (by decide))
      (shlLt (addLt (mulLt (m19 b7) b7 (by decide))
      (mulLt (m19 b9) (s26 b5) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  | 5 => exact f62 (addLt (shlLt (mulLt b6 (m19 b9) (by decide)) (by decide))
      (addLt (mulLt (m19 b8) (s26 b7) (by decide))
      (addLt (mulLt b5 (s26 b0) (by decide))
      (addLt (mulLt (s26 b2) b3 (by decide)) (mulLt b4 (s26 b1) (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)
  | 6 => exact f62 (addLt (shlLt (mulLt (s26 b7) (m19 b9) (by decide)) (by decide))
      (addLt (mulLt (m19 b8) b8 (by decide))
      (addLt (mulLt b6 (s26 b0) (by decide))
      (addLt (mulLt (s26 b5) (s26 b1) (by decide))
      (addLt (mulLt b4 (s26 b2) (by decide)) (mulLt (s26 b3) b3 (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  | 7 => exact f62 (addLt (shlLt (mulLt b8 (m19 b9) (by decide)) (by decide))
      (addLt (mulLt b7 (s26 b0) (by decide))
      (addLt (addLt (mulLt (s26 b3) b4 (by decide)) (mulLt b5 (s26 b2) (by decide)) (by decide))
      (mulLt b6 (s26 b1) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  | 8 => exact f62 (addLt (shlLt (mulLt b9 (m19 b9) (by decide)) (by decide))
      (addLt (mulLt b8 (s26 b0) (by decide))
      (addLt (mulLt (s26 b7) (s26 b1) (by decide))
      (addLt (mulLt (s26 b5) (s26 b3) (by decide))
      (addLt (mulLt b4 b4 (by decide)) (mulLt b6 (s26 b2) (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  | 9 => exact f62 (addLt (mulLt b9 (s26 b0) (by decide))
      (addLt (mulLt b8 (s26 b1) (by decide))
      (addLt (addLt (mulLt b6 (s26 b3) (by decide)) (mulLt (s26 b4) b5 (by decide)) (by decide))
      (mulLt b7 (s26 b2) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)

/-! ## 2. Wide `< 2 ^ 63` `fe2625::reduce`, Generic Loops, & `CurveAt` Combinators -/

private theorem u64_shr_lo_c (x : BitVec 64) (k : Nat) (hk : 0 < k) (hk32 : k < 32) :
    (u64Lo x).ushiftRight k ||| (u64Hi x <<< (32 - k)) = u64Lo (x.ushiftRight k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_or]
  change ((u64Lo x >>> k).getLsbD i || (u64Hi x <<< (32 - k)).getLsbD i) =
    (u64Lo (x >>> k)).getLsbD i
  unfold u64Lo u64Hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
             hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases hlt : i < 32 - k
  · simp [hlt, show k + i < 32 by omega, show k + i < 64 by omega]
  · simp [hlt, show ¬(k + i < 32) by omega, show i - (32 - k) < 32 by omega,
          show 32 + (i - (32 - k)) = k + i by omega, show k + i < 64 by omega]

private theorem u64_shr_lo_c' (x : BitVec 64) (k : Nat) (hk : 0 < k) (hk32 : k < 32) :
    (u64Hi x <<< (32 - k)) ||| (u64Lo x).ushiftRight k = u64Lo (x.ushiftRight k) := by
  rw [BitVec.or_comm]; exact u64_shr_lo_c x k hk hk32

private theorem u64_shr_hi_c (x : BitVec 64) (k : Nat) (_hk32 : k < 32) :
    (u64Hi x).ushiftRight k = u64Hi (x.ushiftRight k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (u64Hi x >>> k).getLsbD i = (u64Hi (x >>> k)).getLsbD i; unfold u64Hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases hlt : k + i < 32
  · simp [hlt, show 32 + (k + i) = k + (32 + i) by omega, show k + (32 + i) < 64 by omega]
  · simp [hlt, show 64 ≤ k + (32 + i) by omega]

private theorem u64_shl1_lo_c (x : BitVec 64) : u64Lo x <<< 1 = u64Lo (x <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; unfold u64Lo
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
             show i < 64 by omega, Nat.zero_add]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [show i - 1 < 32 by omega, show i - 1 < 64 by omega]

private theorem u64_shl1_hi_c (x : BitVec 64) :
    (u64Hi x <<< 1) ||| (u64Lo x).ushiftRight 31 = u64Hi (x <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; unfold u64Lo u64Hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hi,
             decide_true, Bool.true_and, show 32 + i < 64 by omega]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [show ¬(31 + i < 32) by omega, h0, show i - 1 < 32 by omega,
          show 32 + (i - 1) = 32 + i - 1 by omega]

private theorem u64_and_m26_c (x : BitVec 64) :
    u64Lo x &&& 0x03ffffff#32 = u64Lo (x &&& 0x03ffffff#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; unfold u64Lo
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
             Nat.zero_add]
  exact congrArg (x.getLsbD i && ·) ((by decide : ∀ j < 32,
    (0x03ffffff#32 : BitVec 32).getLsbD j = (0x03ffffff#64 : BitVec 64).getLsbD j) i hi)

private theorem u64_and_m25_c (x : BitVec 64) :
    u64Lo x &&& 0x01ffffff#32 = u64Lo (x &&& 0x01ffffff#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; unfold u64Lo
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
             Nat.zero_add]
  exact congrArg (x.getLsbD i && ·) ((by decide : ∀ j < 32,
    (0x01ffffff#32 : BitVec 32).getLsbD j = (0x01ffffff#64 : BitVec 64).getLsbD j) i hi)

private theorem u64_and_m26_hi_c (x : BitVec 64) : u64Hi (x &&& 0x03ffffff#64) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; unfold u64Hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
             BitVec.getLsbD_zero]
  rw [(by decide : ∀ j < 32, (0x03ffffff#64 : BitVec 64).getLsbD (32 + j) = false) i hi,
      Bool.and_false]

private theorem u64_mul19_lo (x : BitVec 64) : u64Lo x * 19#32 = u64Lo (x * 19#64) := by
  apply BitVec.eq_of_toNat_eq; unfold u64Lo
  simp only [BitVec.toNat_mul, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [show (19#32 : BitVec 32).toNat = 19 from rfl, show (19#64 : BitVec 64).toNat = 19 from rfl,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), mod_mul_l]

private theorem u64_mul19_hi (x : BitVec 64) :
    u64Hi x * 19#32 + rvMulhu (u64Lo x) 19#32 = u64Hi (x * 19#64) := by
  have hlo : (u64Lo x).toNat = x.toNat % 2 ^ 32 := by unfold u64Lo; simp [BitVec.extractLsb'_toNat]
  have hhi : (u64Hi x).toNat = x.toNat / 2 ^ 32 := by
    unfold u64Hi; simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
  have hhu : (rvMulhu (u64Lo x) 19#32).toNat = (x.toNat % 2 ^ 32 * 19) / 2 ^ 32 := by
    rw [u32_mul_hi]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul]
    have hx : ((u64Lo x).zeroExtend 64).toNat = x.toNat % 2 ^ 32 := by
      change ((u64Lo x).setWidth 64).toNat = _; rw [BitVec.toNat_setWidth, hlo]
      exact Nat.mod_eq_of_lt (by omega)
    have hm : x.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h19 : ((19#32 : BitVec 32).zeroExtend 64).toNat = 19 := rfl
    rw [hx, h19, show (x.toNat % 2 ^ 32 * 19) % 2 ^ 64 = x.toNat % 2 ^ 32 * 19 from
      Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_mul, hhi, hhu]
  rw [show (19#32 : BitVec 32).toNat = 19 from rfl]; unfold u64Hi
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
             show (19#64 : BitVec 64).toNat = 19 from rfl]
  have hSp : x.toNat * 19 = (x.toNat / 2 ^ 32) * 19 * 2 ^ 32 + (x.toNat % 2 ^ 32) * 19 := by
    have h := congrArg (· * 19) (Nat.div_add_mod x.toNat (2 ^ 32)); rw [Nat.add_mul] at h
    have hA : 2 ^ 32 * (x.toNat / 2 ^ 32) * 19 = (x.toNat / 2 ^ 32) * 19 * 2 ^ 32 := by ac_rfl
    omega
  rw [hSp, show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_left_div_self,
      show (x.toNat / 2 ^ 32 * 19 * 2 ^ 32 + x.toNat % 2 ^ 32 * 19) / 2 ^ 32 =
        x.toNat / 2 ^ 32 * 19 + (x.toNat % 2 ^ 32 * 19) / 2 ^ 32 by
        rw [Nat.mul_comm _ (2 ^ 32), Nat.mul_add_div (by decide)],
      mod_add_l, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]

private theorem u64_add_hi_1 (x y : BitVec 64) :
    (if (u64Lo (x + y)).ult (u64Lo x) then 1#32 else 0#32) + (u64Hi x + u64Hi y) =
      u64Hi (x + y) := by
  have hlo : u64Lo x + u64Lo y = u64Lo (x + y) := u64_add_lo_v2 x y
  rw [← hlo]; exact u64_add_hi_v2 x y
private theorem u64_add_hi_2 (x y : BitVec 64) :
    (if (u64Lo (x + y)).ult (u64Lo x) then 1#32 else 0#32) + (u64Hi y + u64Hi x) =
      u64Hi (x + y) := by
  rw [BitVec.add_comm (u64Hi y)]; exact u64_add_hi_1 x y
private theorem u64_add_hi_3 (x y : BitVec 64) :
    (u64Hi x + u64Hi y) + (if (u64Lo (x + y)).ult (u64Lo x) then 1#32 else 0#32) =
      u64Hi (x + y) := by
  rw [BitVec.add_comm]; exact u64_add_hi_1 x y
private theorem u64_add_hi_4 (x y : BitVec 64) :
    (u64Hi y + u64Hi x) + (if (u64Lo (x + y)).ult (u64Lo x) then 1#32 else 0#32) =
      u64Hi (x + y) := by
  rw [BitVec.add_comm (u64Hi y)]; exact u64_add_hi_3 x y
private theorem u64_add_hi_5 (x y : BitVec 64) :
    (if (u64Lo (x + y)).ult (u64Lo y) then 1#32 else 0#32) + (u64Hi y + u64Hi x) =
      u64Hi (x + y) := by
  rw [BitVec.add_comm x y]; exact u64_add_hi_1 y x
private theorem u64_add_hi_6 (x y : BitVec 64) :
    (if (u64Lo (x + y)).ult (u64Lo y) then 1#32 else 0#32) + (u64Hi x + u64Hi y) =
      u64Hi (x + y) := by
  rw [BitVec.add_comm (u64Hi x)]; exact u64_add_hi_5 x y

private noncomputable def tr_red_1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f326#32, 2, .ADDI .sp .sp (.int64 (-32))), (0x6000f328#32, 2, .SW .s0 ⟨.sp, (.int64 28)⟩),
  (0x6000f32a#32, 2, .SW .s1 ⟨.sp, (.int64 24)⟩), (0x6000f32c#32, 2, .SW .s2 ⟨.sp, (.int64 20)⟩),
  (0x6000f32e#32, 2, .SW .s3 ⟨.sp, (.int64 16)⟩), (0x6000f330#32, 2, .SW .s4 ⟨.sp, (.int64 12)⟩),
  (0x6000f332#32, 2, .SW .s5 ⟨.sp, (.int64 8)⟩), (0x6000f334#32, 2, .SW .s6 ⟨.sp, (.int64 4)⟩),
  (0x6000f336#32, 2, .SW .s7 ⟨.sp, (.int64 0)⟩), (0x6000f338#32, 4, .LW .a6 ⟨.a1, (.int64 0)⟩),
  (0x6000f33c#32, 2, .LW .a3 ⟨.a1, (.int64 4)⟩), (0x6000f33e#32, 4, .LW .t3 ⟨.a1, (.int64 8)⟩),
  (0x6000f342#32, 4, .LW .t0 ⟨.a1, (.int64 12)⟩), (0x6000f346#32, 4, .LW .a7 ⟨.a1, (.int64 32)⟩),
  (0x6000f34a#32, 2, .LW .a5 ⟨.a1, (.int64 36)⟩), (0x6000f34c#32, 4, .LW .t6 ⟨.a1, (.int64 40)⟩),
  (0x6000f350#32, 4, .LW .t1 ⟨.a1, (.int64 44)⟩), (0x6000f354#32, 4, .LW .t4 ⟨.a1, (.int64 16)⟩),
  (0x6000f358#32, 4, .LW .t2 ⟨.a1, (.int64 20)⟩), (0x6000f35c#32, 4, .LW .s2 ⟨.a1, (.int64 24)⟩),
  (0x6000f360#32, 4, .LW .t5 ⟨.a1, (.int64 28)⟩), (0x6000f364#32, 4, .SLLI .a2 .a3 6),
  (0x6000f368#32, 4, .SRLI .s0 .a6 26), (0x6000f36c#32, 2, .SRLI .a3 .a3 26),
  (0x6000f36e#32, 4, .SLLI .s1 .a5 6), (0x6000f372#32, 4, .SRLI .a4 .a7 26),
  (0x6000f376#32, 2, .SRLI .a5 .a5 26), (0x6000f378#32, 4, .OR .s3 .s0 .a2),
  (0x6000f37c#32, 2, .ADD .a3 .a3 .t0), (0x6000f37e#32, 2, .OR .a4 .a4 .s1),
  (0x6000f380#32, 2, .ADD .a5 .a5 .t1), (0x6000f382#32, 2, .LW .s0 ⟨.a1, (.int64 48)⟩),
  (0x6000f384#32, 4, .LW .s5 ⟨.a1, (.int64 52)⟩), (0x6000f388#32, 4, .LW .s6 ⟨.a1, (.int64 56)⟩),
  (0x6000f38c#32, 4, .LW .s4 ⟨.a1, (.int64 60)⟩), (0x6000f390#32, 4, .ADD .t0 .t3 .s3),
  (0x6000f394#32, 4, .ADD .t1 .t6 .a4), (0x6000f398#32, 4, .SLTU .a4 .t0 .t3),
  (0x6000f39c#32, 4, .SLTU .s1 .t1 .t6), (0x6000f3a0#32, 2, .ADD .a4 .a4 .a3),
  (0x6000f3a2#32, 4, .SRLI .a2 .t0 25), (0x6000f3a6#32, 2, .ADD .a5 .a5 .s1),
  (0x6000f3a8#32, 4, .SLLI .a3 .a4 7), (0x6000f3ac#32, 2, .OR .a2 .a2 .a3),
  (0x6000f3ae#32, 4, .SRLI .a3 .t1 25), (0x6000f3b2#32, 2, .SRLI .a4 .a4 25),
  (0x6000f3b4#32, 2, .ADD .a4 .a4 .t2), (0x6000f3b6#32, 4, .SLLI .s1 .a5 7),
  (0x6000f3ba#32, 2, .SRLI .a5 .a5 25), (0x6000f3bc#32, 2, .OR .a3 .a3 .s1),
  (0x6000f3be#32, 2, .ADD .a5 .a5 .s5), (0x6000f3c0#32, 4, .ADD .t2 .t4 .a2),
  (0x6000f3c4#32, 4, .ADD .t6 .s0 .a3), (0x6000f3c8#32, 4, .SLTU .a2 .t2 .t4),
  (0x6000f3cc#32, 4, .SLTU .s1 .t6 .s0), (0x6000f3d0#32, 4, .SRLI .s0 .t2 26),
  (0x6000f3d4#32, 4, .SRLI .a3 .t6 26), (0x6000f3d8#32, 2, .ADD .a2 .a2 .a4),
  (0x6000f3da#32, 2, .ADD .a5 .a5 .s1), (0x6000f3dc#32, 4, .SLLI .a4 .a2 6),
  (0x6000f3e0#32, 2, .SRLI .a2 .a2 26), (0x6000f3e2#32, 4, .SLLI .s1 .a5 6),
  (0x6000f3e6#32, 2, .SRLI .a5 .a5 26), (0x6000f3e8#32, 2, .OR .a4 .a4 .s0),
  (0x6000f3ea#32, 2, .ADD .a2 .a2 .t5), (0x6000f3ec#32, 2, .OR .a3 .a3 .s1),
  (0x6000f3ee#32, 2, .ADD .s4 .s4 .a5), (0x6000f3f0#32, 4, .ADD .s5 .s2 .a4),
  (0x6000f3f4#32, 4, .ADD .s3 .s6 .a3), (0x6000f3f8#32, 4, .SLTU .a3 .s5 .s2),
  (0x6000f3fc#32, 4, .SLTU .a4 .s3 .s6), (0x6000f400#32, 4, .SRLI .a5 .s5 25),
  (0x6000f404#32, 4, .SRLI .s1 .s3 25), (0x6000f408#32, 2, .ADD .a2 .a2 .a3),
  (0x6000f40a#32, 2, .ADD .s4 .s4 .a4), (0x6000f40c#32, 4, .SLLI .a3 .a2 7),
  (0x6000f410#32, 4, .SLLI .a4 .s4 7), (0x6000f414#32, 4, .OR .t3 .a5 .a3),
  (0x6000f418#32, 4, .OR .t4 .s1 .a4)
]
private noncomputable def tr_red_2 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f41c#32, 4, .LW .s6 ⟨.a1, (.int64 64)⟩), (0x6000f420#32, 2, .LW .a4 ⟨.a1, (.int64 68)⟩),
  (0x6000f422#32, 4, .LW .s2 ⟨.a1, (.int64 72)⟩), (0x6000f426#32, 4, .LW .t5 ⟨.a1, (.int64 76)⟩),
  (0x6000f42a#32, 4, .SRLI .s0 .s4 25), (0x6000f42e#32, 4, .ADD .s4 .a4 .s0),
  (0x6000f432#32, 4, .LUI .a4 (.int64 0x4000)), (0x6000f436#32, 2, .ADDI .a4 .a4 (.int64 (-1))),
  (0x6000f438#32, 4, .AND .a3 .a7 .a4), (0x6000f43c#32, 2, .SRLI .a2 .a2 25),
  (0x6000f43e#32, 4, .ADD .s1 .a3 .t3), (0x6000f442#32, 4, .ADD .s7 .s6 .t4),
  (0x6000f446#32, 4, .SLTU .a3 .s1 .a3), (0x6000f44a#32, 4, .SLTU .s0 .s7 .s6),
  (0x6000f44e#32, 2, .ADD .a2 .a2 .a3), (0x6000f450#32, 4, .SRLI .a3 .s1 26),
  (0x6000f454#32, 2, .ADD .s0 .s0 .s4), (0x6000f456#32, 4, .SRLI .a5 .s7 26),
  (0x6000f45a#32, 2, .SLLI .a2 .a2 6), (0x6000f45c#32, 4, .OR .s4 .a3 .a2),
  (0x6000f460#32, 4, .SLLI .a3 .s0 6), (0x6000f464#32, 4, .OR .s6 .a5 .a3),
  (0x6000f468#32, 4, .LUI .a5 (.int64 0x2000)), (0x6000f46c#32, 4, .SRLI .t3 .s0 26),
  (0x6000f470#32, 2, .ADD .t3 .t3 .t5), (0x6000f472#32, 2, .ADDI .t5 .x0 (.int64 19)),
  (0x6000f474#32, 2, .ADDI .a5 .a5 (.int64 (-1))), (0x6000f476#32, 4, .AND .t4 .a6 .a4),
  (0x6000f47a#32, 4, .AND .a7 .t0 .a5), (0x6000f47e#32, 4, .AND .s0 .t1 .a5),
  (0x6000f482#32, 4, .AND .a6 .t2 .a4), (0x6000f486#32, 4, .AND .a2 .t6 .a4),
  (0x6000f48a#32, 4, .AND .t0 .s5 .a5), (0x6000f48e#32, 4, .AND .a3 .s3 .a5),
  (0x6000f492#32, 4, .SW .a6 ⟨.a1, (.int64 16)⟩), (0x6000f496#32, 4, .SW .x0 ⟨.a1, (.int64 20)⟩),
  (0x6000f49a#32, 4, .SW .t0 ⟨.a1, (.int64 24)⟩), (0x6000f49e#32, 4, .SW .x0 ⟨.a1, (.int64 28)⟩),
  (0x6000f4a2#32, 2, .SW .a2 ⟨.a1, (.int64 48)⟩), (0x6000f4a4#32, 4, .SW .x0 ⟨.a1, (.int64 52)⟩),
  (0x6000f4a8#32, 2, .SW .a3 ⟨.a1, (.int64 56)⟩), (0x6000f4aa#32, 4, .SW .x0 ⟨.a1, (.int64 60)⟩),
  (0x6000f4ae#32, 2, .AND .s1 .s1 .a4), (0x6000f4b0#32, 4, .AND .t1 .s7 .a4),
  (0x6000f4b4#32, 2, .ADD .s4 .s4 .s0), (0x6000f4b6#32, 2, .ADD .s6 .s6 .s2),
  (0x6000f4b8#32, 4, .SLTU .t6 .s4 .s0), (0x6000f4bc#32, 4, .SLTU .t2 .s6 .s2),
  (0x6000f4c0#32, 4, .AND .a5 .s6 .a5), (0x6000f4c4#32, 4, .SRLI .s0 .s6 25),
  (0x6000f4c8#32, 2, .SW .s1 ⟨.a0, (.int64 16)⟩), (0x6000f4ca#32, 4, .SW .s4 ⟨.a0, (.int64 20)⟩),
  (0x6000f4ce#32, 2, .SW .a2 ⟨.a0, (.int64 24)⟩), (0x6000f4d0#32, 2, .SW .a3 ⟨.a0, (.int64 28)⟩),
  (0x6000f4d2#32, 2, .SW .s1 ⟨.a1, (.int64 32)⟩), (0x6000f4d4#32, 4, .SW .x0 ⟨.a1, (.int64 36)⟩),
  (0x6000f4d8#32, 4, .SW .s4 ⟨.a1, (.int64 40)⟩), (0x6000f4dc#32, 4, .SW .t6 ⟨.a1, (.int64 44)⟩),
  (0x6000f4e0#32, 2, .ADD .t2 .t2 .t3), (0x6000f4e2#32, 4, .SW .t1 ⟨.a1, (.int64 64)⟩),
  (0x6000f4e6#32, 4, .SW .x0 ⟨.a1, (.int64 68)⟩), (0x6000f4ea#32, 2, .SW .a5 ⟨.a1, (.int64 72)⟩),
  (0x6000f4ec#32, 4, .SW .x0 ⟨.a1, (.int64 76)⟩), (0x6000f4f0#32, 4, .SLLI .a2 .t2 7),
  (0x6000f4f4#32, 4, .SRLI .a3 .t2 25), (0x6000f4f8#32, 2, .OR .a2 .a2 .s0),
  (0x6000f4fa#32, 4, .MUL .a3 .a3 .t5), (0x6000f4fe#32, 4, .MULHU .s1 .a2 .t5),
  (0x6000f502#32, 4, .MUL .a2 .a2 .t5), (0x6000f506#32, 2, .ADD .a3 .a3 .s1),
  (0x6000f508#32, 2, .ADD .t4 .t4 .a2), (0x6000f50a#32, 4, .SLTU .a2 .t4 .a2),
  (0x6000f50e#32, 4, .SRLI .s1 .t4 26), (0x6000f512#32, 4, .AND .a4 .t4 .a4),
  (0x6000f516#32, 2, .ADD .a2 .a2 .a3), (0x6000f518#32, 2, .SLLI .a2 .a2 6),
  (0x6000f51a#32, 2, .OR .a2 .a2 .s1), (0x6000f51c#32, 2, .ADD .a7 .a7 .a2),
  (0x6000f51e#32, 4, .SLTU .a2 .a7 .a2), (0x6000f522#32, 2, .SW .a4 ⟨.a0, (.int64 0)⟩),
  (0x6000f524#32, 4, .SW .a7 ⟨.a0, (.int64 4)⟩), (0x6000f528#32, 4, .SW .a6 ⟨.a0, (.int64 8)⟩),
  (0x6000f52c#32, 4, .SW .t0 ⟨.a0, (.int64 12)⟩), (0x6000f530#32, 2, .SW .a4 ⟨.a1, (.int64 0)⟩),
  (0x6000f532#32, 4, .SW .x0 ⟨.a1, (.int64 4)⟩), (0x6000f536#32, 4, .SW .a7 ⟨.a1, (.int64 8)⟩),
  (0x6000f53a#32, 2, .SW .a2 ⟨.a1, (.int64 12)⟩), (0x6000f53c#32, 4, .SW .t1 ⟨.a0, (.int64 32)⟩),
  (0x6000f540#32, 2, .SW .a5 ⟨.a0, (.int64 36)⟩), (0x6000f542#32, 2, .LW .s0 ⟨.sp, (.int64 28)⟩),
  (0x6000f544#32, 2, .LW .s1 ⟨.sp, (.int64 24)⟩), (0x6000f546#32, 2, .LW .s2 ⟨.sp, (.int64 20)⟩),
  (0x6000f548#32, 2, .LW .s3 ⟨.sp, (.int64 16)⟩), (0x6000f54a#32, 2, .LW .s4 ⟨.sp, (.int64 12)⟩),
  (0x6000f54c#32, 2, .LW .s5 ⟨.sp, (.int64 8)⟩), (0x6000f54e#32, 2, .LW .s6 ⟨.sp, (.int64 4)⟩),
  (0x6000f550#32, 2, .LW .s7 ⟨.sp, (.int64 0)⟩), (0x6000f552#32, 2, .ADDI .sp .sp (.int64 32))
]
private noncomputable def tr_dbl_shl1 : List (BitVec 32 × Nat × Operation) := [
  (0x60010e62#32, 2, .LW .a1 ⟨.s0, (.int64 0)⟩), (0x60010e64#32, 2, .LW .a2 ⟨.s0, (.int64 4)⟩),
  (0x60010e66#32, 4, .SRLI .a3 .a1 31), (0x60010e6a#32, 2, .SLLI .a2 .a2 1),
  (0x60010e6c#32, 2, .SLLI .a1 .a1 1), (0x60010e6e#32, 2, .OR .a2 .a2 .a3),
  (0x60010e70#32, 2, .SW .a1 ⟨.s0, (.int64 0)⟩), (0x60010e72#32, 2, .SW .a2 ⟨.s0, (.int64 4)⟩),
  (0x60010e74#32, 2, .ADDI .s0 .s0 (.int64 8))
]

private theorem chk_red_all : boot0CheckTrace tr_red_1 ∧ boot0CheckTrace tr_red_2 ∧
    boot0FetchDecode 0x6000_f554#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private structure RedMid12 where
  t0 : BitVec 32
  t1 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t2 : BitVec 32
  t6 : BitVec 32
  s5 : BitVec 32
  a2 : BitVec 32
  s3 : BitVec 32
  s4 : BitVec 32
  t3 : BitVec 32
  t4 : BitVec 32

private structure RedOut10 where
  w0 : BitVec 32
  w1 : BitVec 32
  w2 : BitVec 32
  w3 : BitVec 32
  w4 : BitVec 32
  w5 : BitVec 32
  w6 : BitVec 32
  w7 : BitVec 32
  w8 : BitVec 32
  w9 : BitVec 32

structure CurveCal12 where
  s0 : BitVec 32
  s1 : BitVec 32
  s2 : BitVec 32
  s3 : BitVec 32
  s4 : BitVec 32
  s5 : BitVec 32
  s6 : BitVec 32
  s7 : BitVec 32
  s8 : BitVec 32
  s9 : BitVec 32
  s10 : BitVec 32
  s11 : BitVec 32

theorem CurveCal12.ext {a b : CurveCal12}
    (h0 : a.s0 = b.s0) (h1 : a.s1 = b.s1) (h2 : a.s2 = b.s2) (h3 : a.s3 = b.s3)
    (h4 : a.s4 = b.s4) (h5 : a.s5 = b.s5) (h6 : a.s6 = b.s6) (h7 : a.s7 = b.s7)
    (h8 : a.s8 = b.s8) (h9 : a.s9 = b.s9) (h10 : a.s10 = b.s10) (h11 : a.s11 = b.s11) :
    a = b := by
  cases a; cases b; dsimp only at *; subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11; rfl

private structure RedCkpt1 where
  pc : BitVec 32
  sp : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  ra : BitVec 32
  mid : RedMid12
  s8 : BitVec 32
  s9 : BitVec 32
  s10 : BitVec 32
  s11 : BitVec 32
  stk : List (BitVec 32)
  r0Meta : BitVec 32 × Nat × Bool

private structure RedCkpt2 where
  pc : BitVec 32
  sp : BitVec 32
  ra : BitVec 32
  cal : CurveCal12
  out : RedOut10
  r1Meta : BitVec 32 × Nat × Bool
  r2Meta : BitVec 32 × Nat × Bool

private noncomputable def red1Exp (inW : Nat → BitVec 32) : RedMid12 :=
  let v0 : BitVec 32 := ((inW 2) + ((((inW 0)).ushiftRight 26) ||| ((inW 1) <<< 6)))
  let v1 : BitVec 32 := ((inW 10) + ((((inW 8)).ushiftRight 26) ||| ((inW 9) <<< 6)))
  let v2 : BitVec 32 :=  ((if (v0).ult (inW 2) then 1#32 else 0#32) + ((((inW 1)).ushiftRight 26) +
    (inW 3)))
  let v3 : BitVec 32 := ((inW 4) + (((v0).ushiftRight 25) ||| (v2 <<< 7)))
  let v4 : BitVec 32 :=  (((((inW 9)).ushiftRight 26) + (inW 11)) + (if (v1).ult (inW 10) then 1#32
    else 0#32))
  let v5 : BitVec 32 := ((inW 12) + (((v1).ushiftRight 25) ||| (v4 <<< 7)))
  let v6 : BitVec 32 :=  ((if (v3).ult (inW 4) then 1#32 else 0#32) + (((v2).ushiftRight 25) + (inW
    5)))
  let v7 : BitVec 32 := ((inW 6) + ((v6 <<< 6) ||| ((v3).ushiftRight 26)))
  let v8 : BitVec 32 :=  ((((v6).ushiftRight 26) + (inW 7)) + (if (v7).ult (inW 6) then 1#32 else
    0#32))
  let v9 : BitVec 32 :=  ((((v4).ushiftRight 25) + (inW 13)) + (if (v5).ult (inW 12) then 1#32 else
    0#32))
  let v10 : BitVec 32 := ((inW 14) + (((v5).ushiftRight 26) ||| (v9 <<< 6)))
  let v11 : BitVec 32 :=  (((inW 15) + ((v9).ushiftRight 26)) + (if (v10).ult (inW 14) then 1#32
    else 0#32))
  {
    t0 := v0,
    t1 := v1,
    a6 := (inW 0),
    a7 := (inW 8),
    t2 := v3,
    t6 := v5,
    s5 := v7,
    a2 := v8,
    s3 := v10,
    s4 := v11,
    t3 := (((v7).ushiftRight 25) ||| (v8 <<< 7)),
    t4 := (((v10).ushiftRight 25) ||| (v11 <<< 7))
  }

private noncomputable def red2Exp (inW : Nat → BitVec 32) (mid : RedMid12) : RedOut10 :=
  let v0 : BitVec 32 := ((inW 16) + mid.t4)
  let v1 : BitVec 32 :=  ((if (v0).ult (inW 16) then 1#32 else 0#32) + ((inW 17) +
    ((mid.s4).ushiftRight 25)))
  let v2 : BitVec 32 := ((((v0).ushiftRight 26) ||| (v1 <<< 6)) + (inW 18))
  let v3 : BitVec 32 :=  ((if (v2).ult (inW 18) then 1#32 else 0#32) + (((v1).ushiftRight 26) + (inW
    19)))
  let v4 : BitVec 32 := ((v3 <<< 7) ||| ((v2).ushiftRight 25))
  let v5 : BitVec 32 := (v4 * 0x00000013#32)
  let v6 : BitVec 32 := ((mid.a6 &&& 0x03ffffff#32) + v5)
  let v7 : BitVec 32 := (mid.a7 &&& 0x03ffffff#32)
  let v8 : BitVec 32 := (v7 + mid.t3)
  {
    w0 := (v6 &&& 0x03ffffff#32),
    w1 :=  ((mid.t0 &&& 0x01ffffff#32) + ((((if (v6).ult v5 then 1#32 else 0#32) +
      ((((v3).ushiftRight 25) * 0x00000013#32) + (rvMulhu v4 0x00000013#32))) <<< 6) |||
      ((v6).ushiftRight 26))),
    w2 := (mid.t2 &&& 0x03ffffff#32),
    w3 := (mid.s5 &&& 0x01ffffff#32),
    w4 := (v8 &&& 0x03ffffff#32),
    w5 :=  ((((v8).ushiftRight 26) ||| ((((mid.a2).ushiftRight 25) + (if (v8).ult v7 then 1#32 else
      0#32)) <<< 6)) + (mid.t1 &&& 0x01ffffff#32)),
    w6 := (mid.t6 &&& 0x03ffffff#32),
    w7 := (mid.s3 &&& 0x01ffffff#32),
    w8 := (v0 &&& 0x03ffffff#32),
    w9 := (v2 &&& 0x01ffffff#32)
  }

private theorem red1Exp_collapse (inW : Nat → BitVec 32) (L : Fin 10 → BitVec 64)
    (hLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i)) :
    let l0 := L ⟨0, by decide⟩; let l1 := L ⟨1, by decide⟩; let l2 := L ⟨2, by decide⟩
    let l3 := L ⟨3, by decide⟩; let l4 := L ⟨4, by decide⟩; let l5 := L ⟨5, by decide⟩
    let l6 := L ⟨6, by decide⟩; let l7 := L ⟨7, by decide⟩
    let l1_1 := l1 + l0.ushiftRight 26; let l5_1 := l5 + l4.ushiftRight 26
    let l2_1 := l2 + l1_1.ushiftRight 25; let l6_1 := l6 + l5_1.ushiftRight 25
    let l3_1 := l3 + l2_1.ushiftRight 26; let l7_1 := l7 + l6_1.ushiftRight 26
    red1Exp inW =
      ⟨u64Lo l1_1, u64Lo l5_1, u64Lo l0, u64Lo l4, u64Lo l2_1, u64Lo l6_1,
       u64Lo l3_1, u64Hi l3_1, u64Lo l7_1, u64Hi l7_1,
       u64Lo (l3_1.ushiftRight 25), u64Lo (l7_1.ushiftRight 25)⟩ := by
  have hlo : ∀ x y : BitVec 64, u64Lo x + u64Lo y = u64Lo (x + y) := u64_add_lo_v2
  have hs26l : ∀ x : BitVec 64, (u64Lo x).ushiftRight 26 ||| (u64Hi x <<< 6) =
      u64Lo (x.ushiftRight 26) := fun x => u64_shr_lo_c x 26 (by decide) (by decide)
  have hs26l' : ∀ x : BitVec 64, (u64Hi x <<< 6) ||| (u64Lo x).ushiftRight 26 =
      u64Lo (x.ushiftRight 26) := fun x => u64_shr_lo_c' x 26 (by decide) (by decide)
  have hs25l : ∀ x : BitVec 64, (u64Lo x).ushiftRight 25 ||| (u64Hi x <<< 7) =
      u64Lo (x.ushiftRight 25) := fun x => u64_shr_lo_c x 25 (by decide) (by decide)
  have hs26h : ∀ x : BitVec 64, (u64Hi x).ushiftRight 26 = u64Hi (x.ushiftRight 26) :=
    fun x => u64_shr_hi_c x 26 (by decide)
  have hs25h : ∀ x : BitVec 64, (u64Hi x).ushiftRight 25 = u64Hi (x.ushiftRight 25) :=
    fun x => u64_shr_hi_c x 25 (by decide)
  have hi0 : inW 0 = u64Lo (L ⟨0, by decide⟩) := hLo ⟨0, by decide⟩
  have hi1 : inW 1 = u64Hi (L ⟨0, by decide⟩) := hHi ⟨0, by decide⟩
  have hi2 : inW 2 = u64Lo (L ⟨1, by decide⟩) := hLo ⟨1, by decide⟩
  have hi3 : inW 3 = u64Hi (L ⟨1, by decide⟩) := hHi ⟨1, by decide⟩
  have hi4 : inW 4 = u64Lo (L ⟨2, by decide⟩) := hLo ⟨2, by decide⟩
  have hi5 : inW 5 = u64Hi (L ⟨2, by decide⟩) := hHi ⟨2, by decide⟩
  have hi6 : inW 6 = u64Lo (L ⟨3, by decide⟩) := hLo ⟨3, by decide⟩
  have hi7 : inW 7 = u64Hi (L ⟨3, by decide⟩) := hHi ⟨3, by decide⟩
  have hi8 : inW 8 = u64Lo (L ⟨4, by decide⟩) := hLo ⟨4, by decide⟩
  have hi9 : inW 9 = u64Hi (L ⟨4, by decide⟩) := hHi ⟨4, by decide⟩
  have hi10 : inW 10 = u64Lo (L ⟨5, by decide⟩) := hLo ⟨5, by decide⟩
  have hi11 : inW 11 = u64Hi (L ⟨5, by decide⟩) := hHi ⟨5, by decide⟩
  have hi12 : inW 12 = u64Lo (L ⟨6, by decide⟩) := hLo ⟨6, by decide⟩
  have hi13 : inW 13 = u64Hi (L ⟨6, by decide⟩) := hHi ⟨6, by decide⟩
  have hi14 : inW 14 = u64Lo (L ⟨7, by decide⟩) := hLo ⟨7, by decide⟩
  have hi15 : inW 15 = u64Hi (L ⟨7, by decide⟩) := hHi ⟨7, by decide⟩
  dsimp only [red1Exp]
  rw [hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hi12, hi13, hi14, hi15]
  simp only [hs26l, hs26l', hs25l, hs26h, hs25h, hlo, u64_add_hi_2, u64_add_hi_3, u64_add_hi_4]

private theorem red2Exp_collapse (inW : Nat → BitVec 32) (L : Fin 10 → BitVec 64)
    (hLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i)) :
    let l0 := L ⟨0, by decide⟩; let l1 := L ⟨1, by decide⟩; let l2 := L ⟨2, by decide⟩
    let l3 := L ⟨3, by decide⟩; let l4 := L ⟨4, by decide⟩; let l5 := L ⟨5, by decide⟩
    let l6 := L ⟨6, by decide⟩; let l7 := L ⟨7, by decide⟩
    let l1_1 := l1 + l0.ushiftRight 26; let l5_1 := l5 + l4.ushiftRight 26
    let l2_1 := l2 + l1_1.ushiftRight 25; let l6_1 := l6 + l5_1.ushiftRight 25
    let l3_1 := l3 + l2_1.ushiftRight 26; let l7_1 := l7 + l6_1.ushiftRight 26
    red2Exp inW ⟨u64Lo l1_1, u64Lo l5_1, u64Lo l0, u64Lo l4, u64Lo l2_1, u64Lo l6_1,
       u64Lo l3_1, u64Hi l3_1, u64Lo l7_1, u64Hi l7_1,
       u64Lo (l3_1.ushiftRight 25), u64Lo (l7_1.ushiftRight 25)⟩ =
      ⟨dalekReduceSpec63 L ⟨0, by decide⟩, dalekReduceSpec63 L ⟨1, by decide⟩,
       dalekReduceSpec63 L ⟨2, by decide⟩, dalekReduceSpec63 L ⟨3, by decide⟩,
       dalekReduceSpec63 L ⟨4, by decide⟩, dalekReduceSpec63 L ⟨5, by decide⟩,
       dalekReduceSpec63 L ⟨6, by decide⟩, dalekReduceSpec63 L ⟨7, by decide⟩,
       dalekReduceSpec63 L ⟨8, by decide⟩, dalekReduceSpec63 L ⟨9, by decide⟩⟩ := by
  have hlo : ∀ x y : BitVec 64, u64Lo x + u64Lo y = u64Lo (x + y) := u64_add_lo_v2
  have hs26l : ∀ x : BitVec 64, (u64Lo x).ushiftRight 26 ||| (u64Hi x <<< 6) =
      u64Lo (x.ushiftRight 26) := fun x => u64_shr_lo_c x 26 (by decide) (by decide)
  have hs26l' : ∀ x : BitVec 64, (u64Hi x <<< 6) ||| (u64Lo x).ushiftRight 26 =
      u64Lo (x.ushiftRight 26) := fun x => u64_shr_lo_c' x 26 (by decide) (by decide)
  have hs25l' : ∀ x : BitVec 64, (u64Hi x <<< 7) ||| (u64Lo x).ushiftRight 25 =
      u64Lo (x.ushiftRight 25) := fun x => u64_shr_lo_c' x 25 (by decide) (by decide)
  have hs26h : ∀ x : BitVec 64, (u64Hi x).ushiftRight 26 = u64Hi (x.ushiftRight 26) :=
    fun x => u64_shr_hi_c x 26 (by decide)
  have hs25h : ∀ x : BitVec 64, (u64Hi x).ushiftRight 25 = u64Hi (x.ushiftRight 25) :=
    fun x => u64_shr_hi_c x 25 (by decide)
  have hZ1 : ∀ x y : BitVec 64,
      u64Hi y + (if (u64Lo ((x &&& 0x03ffffff#64) + y)).ult (u64Lo (x &&& 0x03ffffff#64))
        then 1#32 else 0#32) = u64Hi ((x &&& 0x03ffffff#64) + y) := fun x y => by
    have h := u64_add_hi_3 (x &&& 0x03ffffff#64) y; rwa [u64_and_m26_hi_c, BitVec.zero_add] at h
  have hZ2 : ∀ x y : BitVec 64,
      (if (u64Lo ((x &&& 0x03ffffff#64) + y)).ult (u64Lo y) then 1#32 else 0#32) + u64Hi y =
      u64Hi ((x &&& 0x03ffffff#64) + y) := fun x y => by
    have h := u64_add_hi_5 (x &&& 0x03ffffff#64) y; rwa [u64_and_m26_hi_c, BitVec.add_zero] at h
  have hi16 : inW 16 = u64Lo (L ⟨8, by decide⟩) := hLo ⟨8, by decide⟩
  have hi17 : inW 17 = u64Hi (L ⟨8, by decide⟩) := hHi ⟨8, by decide⟩
  have hi18 : inW 18 = u64Lo (L ⟨9, by decide⟩) := hLo ⟨9, by decide⟩
  have hi19 : inW 19 = u64Hi (L ⟨9, by decide⟩) := hHi ⟨9, by decide⟩
  dsimp only [red2Exp, dalekReduceSpec63]
  rw [hi16, hi17, hi18, hi19, show (0x00000013#32 : BitVec 32) = 19#32 from rfl]
  simp only [u64_and_m26_c, u64_and_m25_c, hs25h, hs26h, hs25l', hs26l, hs26l', hlo,
             u64_mul19_lo, u64_mul19_hi, hZ1, hZ2, u64_add_hi_1, u64_add_hi_6]
  rw [BitVec.add_comm _ (L ⟨9, by decide⟩)]
  congr 1 <;> first | rfl | rw [BitVec.add_comm]

@[expose] def cal12OfRf (rf : RegFile 32) : CurveCal12 :=
  ⟨rf.X8, rf.X9, rf.X18, rf.X19, rf.X20, rf.X21, rf.X22, rf.X23, rf.X24, rf.X25, rf.X26, rf.X27⟩

@[expose] def cal12OfSym (r : CryptoRegsV2) : CurveCal12 :=
  ⟨(r.get .s0).eval, (r.get .s1).eval, (r.get .s2).eval, (r.get .s3).eval,
   (r.get .s4).eval, (r.get .s5).eval, (r.get .s6).eval, (r.get .s7).eval,
   (r.get .s8).eval, (r.get .s9).eval, (r.get .s10).eval, (r.get .s11).eval⟩

theorem cal12_eq_of_curveCalleeRegs {rf1 rf2 : RegFile 32}
    (h : ∀ r ∈ curveCalleeRegs, rf1.get r = rf2.get r) : cal12OfRf rf1 = cal12OfRf rf2 := by
  unfold cal12OfRf; congr 1
  · exact h .s0 (by simp [curveCalleeRegs])
  · exact h .s1 (by simp [curveCalleeRegs])
  · exact h .s2 (by simp [curveCalleeRegs])
  · exact h .s3 (by simp [curveCalleeRegs])
  · exact h .s4 (by simp [curveCalleeRegs])
  · exact h .s5 (by simp [curveCalleeRegs])
  · exact h .s6 (by simp [curveCalleeRegs])
  · exact h .s7 (by simp [curveCalleeRegs])
  · exact h .s8 (by simp [curveCalleeRegs])
  · exact h .s9 (by simp [curveCalleeRegs])
  · exact h .s10 (by simp [curveCalleeRegs])
  · exact h .s11 (by simp [curveCalleeRegs])

theorem curveCalleeRegs_of_cal12_eq {rf1 rf2 : RegFile 32}
    (h : cal12OfRf rf1 = cal12OfRf rf2) : ∀ r ∈ curveCalleeRegs, rf1.get r = rf2.get r := by
  intro r hr; simp only [curveCalleeRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg CurveCal12.s0 h
  · exact congrArg CurveCal12.s1 h
  · exact congrArg CurveCal12.s2 h
  · exact congrArg CurveCal12.s3 h
  · exact congrArg CurveCal12.s4 h
  · exact congrArg CurveCal12.s5 h
  · exact congrArg CurveCal12.s6 h
  · exact congrArg CurveCal12.s7 h
  · exact congrArg CurveCal12.s8 h
  · exact congrArg CurveCal12.s9 h
  · exact congrArg CurveCal12.s10 h
  · exact congrArg CurveCal12.s11 h

theorem cal12_of_agrees {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) : cal12OfRf rf = cal12OfSym cr := by
  unfold cal12OfRf cal12OfSym; congr 1
  · exact (h .s0).1
  · exact (h .s1).1
  · exact (h .s2).1
  · exact (h .s3).1
  · exact (h .s4).1
  · exact (h .s5).1
  · exact (h .s6).1
  · exact (h .s7).1
  · exact (h .s8).1
  · exact (h .s9).1
  · exact (h .s10).1
  · exact (h .s11).1

/-- Wide `< 2 ^ 63` machine-code proof of `FieldElement2625::reduce` (`0x6000_f326`, 178 steps). -/
theorem bao1xBoot0_fe2625_reduce63_mod_p25519 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW outInit inW : Nat → BitVec 32)
    (L : Fin 10 → BitVec 64) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_REDUCE) (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 8 stackW).Valid)
    (hV1 : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hV2 : (CryptoRegionV2.word pIn 20 inW).Valid)
    (hInLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hInHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hBnd : ∀ i : Fin 10, (L i).toNat < 2 ^ 63)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 8 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 20 inW).asSep ⋆ frame) :
    ∃ (st' : MmioState 32) (stackW' outW inW' : Nat → BitVec 32),
      Boot0Steps env 178 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 32#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 8 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pIn 20 inW').asSep ⋆ frame) ∧
      feVal outW % p25519 = fe2625Val64 L % p25519 ∧ Fe2625Bnd (2 ^ 26) outW := by
  obtain ⟨hc1, hc2, hcRet⟩ := chk_red_all; let rf0 := st.mach.data.regs
  let m0 : CryptoMemV2 :=
    ⟨.word spBase 8 stackW, .word pOut 10 outInit, .word pIn 20 inW, .empty, .empty, .empty⟩
  let r0 : CryptoRegsV2 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 spBase 32#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra)]
  let sum1 (s : CryptoSymStateV2) := match s with
    | ⟨pc, regs, ⟨r0, r1, r2, r3, r4, r5⟩⟩ =>
      let sw := match r0 with | .word _ _ w => w | _ => stackW
      (RedCkpt1.mk pc (regs.get .sp).eval (regs.get .a0).eval (regs.get .a1).eval
        (regs.get .ra).eval
        ⟨(regs.get .t0).eval, (regs.get .t1).eval, (regs.get .a6).eval, (regs.get .a7).eval,
         (regs.get .t2).eval, (regs.get .t6).eval, (regs.get .s5).eval, (regs.get .a2).eval,
         (regs.get .s3).eval, (regs.get .s4).eval, (regs.get .t3).eval, (regs.get .t4).eval⟩
        (regs.get .s8).eval (regs.get .s9).eval (regs.get .s10).eval (regs.get .s11).eval
        [sw 0, sw 1, sw 2, sw 3, sw 4, sw 5, sw 6, sw 7]
        (r0.base, r0.size, match r0 with | .word _ _ _ => true | _ => false), r1, r2, r3, r4, r5)
  let exp1 : RedCkpt1 :=
    ⟨0x6000_f41c#32, spBase + 0#32, pOut + 0#32, pIn + 0#32, ra, red1Exp inW,
     rf0.X24, rf0.X25, rf0.X26, rf0.X27,
     [rf0.X23, rf0.X22, rf0.X21, rf0.X20, rf0.X19, rf0.X18, rf0.X9, rf0.X8], (spBase, 32, true)⟩
  obtain ⟨⟨_, _, ⟨r0_1, r1_1, r2_1, r3_1, r4_1, r5_1⟩⟩,
          st1, hB1, hL1, ⟨hPc1, hRegs1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_red_1 hc1 ⟨PC_FE2625_REDUCE, r0, m0⟩ frame st
      sum1 (exp1, .word pOut 10 outInit, .word pIn 20 inW, .empty, .empty, .empty)
      ⟨hPc, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨by simp, hSp, rfl⟩
        · exact ⟨by simp, by rw [hA0]; simp [RVal.eval], rfl⟩
        · exact ⟨by simp, by rw [hA1]; simp [RVal.eval], rfl⟩
        · exact ⟨by simp, hRa, trivial⟩,
        cryptoMemV2_mk3_matches hV0 hV1 hV2 hMem⟩ rfl
  have hC1a := congrArg Prod.fst hCk1
  have hR1E := congrArg (fun x => x.2.1) hCk1; have hR2E := congrArg (fun x => x.2.2.1) hCk1
  have hR3E := congrArg (fun x => x.2.2.2.1) hCk1; have hR4E := congrArg (fun x => x.2.2.2.2.1) hCk1
  have hR5E := congrArg (fun x => x.2.2.2.2.2) hCk1
  dsimp only [sum1, exp1] at hC1a hR1E hR2E hR3E hR4E hR5E
  cases r0_1 with
  | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ =>
    have hBad := congrArg (fun x => x.r0Meta.2.2) hC1a; cases hBad
  | word b0 n0 stk1 =>
    have hb0 : b0 = spBase := congrArg (fun x => x.r0Meta.1) hC1a
    have hn0 : 4 * n0 = 32 := congrArg (fun x => x.r0Meta.2.1) hC1a
    subst b0; have hn0' : n0 = 8 := by omega
    subst hn0'
    have hMidEq := (congrArg RedCkpt1.mid hC1a).trans (red1Exp_collapse inW L hInLo hInHi)
    let l0 := L ⟨0, by decide⟩; let l1 := L ⟨1, by decide⟩; let l2 := L ⟨2, by decide⟩
    let l3 := L ⟨3, by decide⟩; let l4 := L ⟨4, by decide⟩; let l5 := L ⟨5, by decide⟩
    let l6 := L ⟨6, by decide⟩; let l7 := L ⟨7, by decide⟩
    let l1_1 := l1 + l0.ushiftRight 26; let l5_1 := l5 + l4.ushiftRight 26
    let l2_1 := l2 + l1_1.ushiftRight 25; let l6_1 := l6 + l5_1.ushiftRight 25
    let l3_1 := l3 + l2_1.ushiftRight 26; let l7_1 := l7 + l6_1.ushiftRight 26
    let midA : RedMid12 :=
      ⟨u64Lo l1_1, u64Lo l5_1, u64Lo l0, u64Lo l4, u64Lo l2_1, u64Lo l6_1,
       u64Lo l3_1, u64Hi l3_1, u64Lo l7_1, u64Hi l7_1,
       u64Lo (l3_1.ushiftRight 25), u64Lo (l7_1.ushiftRight 25)⟩
    let m1 : CryptoMemV2 :=
      ⟨.word spBase 8 stk1, .word pOut 10 outInit, .word pIn 20 inW, .empty, .empty, .empty⟩
    let r1 : CryptoRegsV2 := mkCryptoRegsV2 st1.mach.data.regs
      [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra),
       (.t0, .val midA.t0), (.t1, .val midA.t1), (.a6, .val midA.a6), (.a7, .val midA.a7),
       (.t2, .val midA.t2), (.t6, .val midA.t6), (.s5, .val midA.s5), (.a2, .val midA.a2),
       (.s3, .val midA.s3), (.s4, .val midA.s4), (.t3, .val midA.t3), (.t4, .val midA.t4)]
    let sum2 (s : CryptoSymStateV2) := match s with
      | ⟨pc, regs, ⟨r0, r1, r2, r3, r4, r5⟩⟩ =>
        let w1 := match r1 with | .word _ _ w => w | _ => outInit
        (RedCkpt2.mk pc (regs.get .sp).eval (regs.get .ra).eval (cal12OfSym regs)
          ⟨w1 0, w1 1, w1 2, w1 3, w1 4, w1 5, w1 6, w1 7, w1 8, w1 9⟩
          (r1.base, r1.size, match r1 with | .word _ _ _ => true | _ => false)
          (r2.base, r2.size, match r2 with | .word _ _ _ => true | _ => false), r0, r3, r4, r5)
    let exp2 : RedCkpt2 :=
      ⟨0x6000_f554#32, spBase + 32#32, ra,
       ⟨stk1 7, stk1 6, stk1 5, stk1 4, stk1 3, stk1 2, stk1 1, stk1 0,
        st1.mach.data.regs.X24, st1.mach.data.regs.X25,
        st1.mach.data.regs.X26, st1.mach.data.regs.X27⟩,
       red2Exp inW midA, (pOut, 40, true), (pIn, 80, true)⟩
    obtain ⟨⟨_, _, ⟨r0_2, r1_2, r2_2, r3_2, r4_2, r5_2⟩⟩,
            st2, hB2, hL2, ⟨hPc2, hRegs2, hMem2⟩, hCk2⟩ :=
      cryptoSymTraceV2_checkpoint env tr_red_2 hc2 ⟨0x6000_f41c#32, r1, m1⟩ frame st1
        sum2 (exp2, .word spBase 8 stk1, .empty, .empty, .empty)
        ⟨hPc1.trans (congrArg pc64 (congrArg RedCkpt1.pc hC1a)), by
          apply mkCryptoRegsV2_agrees; intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by simp, (hRegs1 .sp).1.trans (congrArg RedCkpt1.sp hC1a), rfl⟩
          · exact ⟨by simp, (hRegs1 .a0).1.trans (congrArg RedCkpt1.a0 hC1a), rfl⟩
          · exact ⟨by simp, (hRegs1 .a1).1.trans (congrArg RedCkpt1.a1 hC1a), rfl⟩
          · exact ⟨by simp, (hRegs1 .ra).1.trans (congrArg RedCkpt1.ra hC1a), trivial⟩
          · exact ⟨by simp, (hRegs1 .t0).1.trans (congrArg RedMid12.t0 hMidEq), trivial⟩
          · exact ⟨by simp, (hRegs1 .t1).1.trans (congrArg RedMid12.t1 hMidEq), trivial⟩
          · exact ⟨by simp, (hRegs1 .a6).1.trans (congrArg RedMid12.a6 hMidEq), trivial⟩
          · exact ⟨by simp, (hRegs1 .a7).1.trans (congrArg RedMid12.a7 hMidEq), trivial⟩
          · exact ⟨by simp, (hRegs1 .t2).1.trans (congrArg RedMid12.t2 hMidEq), trivial⟩
          · exact ⟨by simp, (hRegs1 .t6).1.trans (congrArg RedMid12.t6 hMidEq), trivial⟩
          · exact ⟨by simp, (hRegs1 .s5).1.trans (congrArg RedMid12.s5 hMidEq), trivial⟩
          · exact ⟨by simp, (hRegs1 .a2).1.trans (congrArg RedMid12.a2 hMidEq), trivial⟩
          · exact ⟨by simp, (hRegs1 .s3).1.trans (congrArg RedMid12.s3 hMidEq), trivial⟩
          · exact ⟨by simp, (hRegs1 .s4).1.trans (congrArg RedMid12.s4 hMidEq), trivial⟩
          · exact ⟨by simp, (hRegs1 .t3).1.trans (congrArg RedMid12.t3 hMidEq), trivial⟩
          · exact ⟨by simp, (hRegs1 .t4).1.trans (congrArg RedMid12.t4 hMidEq), trivial⟩,
          by rw [hR1E, hR2E, hR3E, hR4E, hR5E] at hMem1; exact hMem1⟩ rfl
    have hC2a := congrArg Prod.fst hCk2
    have h2R0 := congrArg (fun x => x.2.1) hCk2; have h2R3 := congrArg (fun x => x.2.2.1) hCk2
    have h2R4 := congrArg (fun x => x.2.2.2.1) hCk2; have h2R5 := congrArg (fun x => x.2.2.2.2) hCk2
    dsimp only [sum2, exp2] at hC2a h2R0 h2R3 h2R4 h2R5
    cases r1_2 with
    | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ =>
      have hBad := congrArg (fun x => x.r1Meta.2.2) hC2a; cases hBad
    | word b1 n1 outW =>
      cases r2_2 with
      | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ =>
        have hBad := congrArg (fun x => x.r2Meta.2.2) hC2a; cases hBad
      | word b2 n2 inW' =>
        have hb1 : b1 = pOut := congrArg (fun x => x.r1Meta.1) hC2a
        have hn1 : 4 * n1 = 40 := congrArg (fun x => x.r1Meta.2.1) hC2a
        have hb2 : b2 = pIn := congrArg (fun x => x.r2Meta.1) hC2a
        have hn2 : 4 * n2 = 80 := congrArg (fun x => x.r2Meta.2.1) hC2a
        subst b1; subst b2; have hn1' : n1 = 10 := by omega
        have hn2' : n2 = 20 := by omega
        subst hn1'; subst hn2'
        obtain ⟨st3, hRet, hL3, hPc3, hR3, hD3⟩ := boot0Step_ret env
          (hPc2.trans (congrArg pc64 (congrArg RedCkpt2.pc hC2a)))
          ((hRegs2 .ra).1.trans (congrArg RedCkpt2.ra hC2a)) hRaAl hcRet
        have hStk := congrArg RedCkpt1.stk hC1a; simp only [List.cons.injEq, and_true] at hStk
        rcases hStk with ⟨hs7, hs6, hs5, hs4, hs3, hs2, hs1, hs0⟩
        have hS8 : st1.mach.data.regs.X24 = rf0.X24 :=
          (hRegs1 .s8).1.trans (congrArg RedCkpt1.s8 hC1a)
        have hS9 : st1.mach.data.regs.X25 = rf0.X25 :=
          (hRegs1 .s9).1.trans (congrArg RedCkpt1.s9 hC1a)
        have hS10 : st1.mach.data.regs.X26 = rf0.X26 :=
          (hRegs1 .s10).1.trans (congrArg RedCkpt1.s10 hC1a)
        have hS11 : st1.mach.data.regs.X27 = rf0.X27 :=
          (hRegs1 .s11).1.trans (congrArg RedCkpt1.s11 hC1a)
        have hCalEq : cal12OfRf st3.mach.data.regs = cal12OfRf rf0 := by
          rw [hR3, (cal12_of_agrees hRegs2).trans (congrArg RedCkpt2.cal hC2a)]
          rw [hs7, hs6, hs5, hs4, hs3, hs2, hs1, hs0, hS8, hS9, hS10, hS11]; rfl
        have hOutEq := (congrArg RedCkpt2.out hC2a).trans (red2Exp_collapse inW L hInLo hInHi)
        obtain ⟨hMod, hBndOut⟩ := dalekReduceSpec63_mod_p25519 L hBnd
        have hFun : (fun i : Fin 10 => outW i.val) = dalekReduceSpec63 L := by
          funext ⟨k, hk⟩
          match k with
          | 0 => exact congrArg RedOut10.w0 hOutEq | 1 => exact congrArg RedOut10.w1 hOutEq
          | 2 => exact congrArg RedOut10.w2 hOutEq | 3 => exact congrArg RedOut10.w3 hOutEq
          | 4 => exact congrArg RedOut10.w4 hOutEq | 5 => exact congrArg RedOut10.w5 hOutEq
          | 6 => exact congrArg RedOut10.w6 hOutEq | 7 => exact congrArg RedOut10.w7 hOutEq
          | 8 => exact congrArg RedOut10.w8 hOutEq | 9 => exact congrArg RedOut10.w9 hOutEq
        refine ⟨st3, stk1, outW, inW',
          hB1.trans (hB2.trans (.step hRet (.refl (cfg := bao1xCfg) st3))),
          by rw [hL3, hL2, hL1], hPc3,
          by rw [hR3]; exact (hRegs2 .sp).1.trans (congrArg RedCkpt2.sp hC2a),
          curveCalleeRegs_of_cal12_eq hCalEq,
          by rw [hD3]; rw [h2R0, h2R3, h2R4, h2R5] at hMem2
             exact (cryptoMemV2_mk3_unmatch hMem2).2.2.2,
          by unfold feVal; rw [hFun]; exact hMod,
          fun i hi => by
            have h := congrFun hFun ⟨i, hi⟩; dsimp only at h; rw [h]; exact hBndOut ⟨i, hi⟩⟩

/-! ### `CurveAt` Hoare Framework, Generic Loops, & `Save5`/`Save6` Prologue/Epilogue -/

theorem wordRegionV2_valid_offset {p : BitVec 32} {n off m : Nat} {w : Nat → BitVec 32}
    (hV : (CryptoRegionV2.word p n w).Valid) (hm : 0 < m) (hOff : off + m ≤ n) :
    (CryptoRegionV2.word (p + BitVec.ofNat 32 (4 * off)) m (fun i => w (off + i))).Valid := by
  have h1 := hV.1; have h2 := hV.2
  have hAdd : (p + BitVec.ofNat 32 (4 * off)).toNat = p.toNat + 4 * off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [hAdd]; omega, by rw [hAdd]; omega⟩

theorem carve_top_stack {spCal : BitVec 32} {N k : Nat} {calW : Nat → BitVec 32}
    (hk : 0 < k) (hLe : k ≤ N) (hV : (CryptoRegionV2.word spCal N calW).Valid) :
    let spK : BitVec 32 := spCal + BitVec.ofNat 32 (4 * (N - k))
    (CryptoRegionV2.word spCal (N - k) calW).Valid ∧
    (CryptoRegionV2.word spK k (fun i => calW ((N - k) + i))).Valid ∧
    spK + BitVec.ofNat 32 (4 * k) = spCal + BitVec.ofNat 32 (4 * N) ∧
    (CryptoRegionV2.word spCal N calW).asSep =
      (CryptoRegionV2.word spCal (N - k) calW).asSep ⋆
      (CryptoRegionV2.word spK k (fun i => calW ((N - k) + i))).asSep := by
  have h1 := hV.1; have h2 := hV.2; have hSum : N - k + k = N := by omega
  have hSp : (spCal + BitVec.ofNat 32 (4 * (N - k))) + BitVec.ofNat 32 (4 * k) =
      spCal + BitVec.ofNat 32 (4 * N) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (N - k) + 4 * k = 4 * N by omega]
  have hSplit := wordRegionV2_split_at spCal (N - k) k calW (by omega); rw [hSum] at hSplit
  exact ⟨⟨h1, by omega⟩, wordRegionV2_valid_offset hV hk (by omega), hSp, hSplit⟩

theorem wordNoWrap_offset {p : BitVec 32} {n off m : Nat}
    (hV : WordNoWrap p n) (hm : 0 < m) (hOff : off + m ≤ n) :
    WordNoWrap (p + BitVec.ofNat 32 (4 * off)) m := by
  have h1 := hV.1; have h2 := hV.2
  have hAdd : (p + BitVec.ofNat 32 (4 * off)).toNat = p.toNat + 4 * off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [hAdd]; omega, by rw [hAdd]; omega⟩

theorem carve_top_stack_nw {spCal : BitVec 32} {N k : Nat} {calW : Nat → BitVec 32}
    (hk : 0 < k) (hLe : k ≤ N) (hV : WordNoWrap spCal N) :
    let spK : BitVec 32 := spCal + BitVec.ofNat 32 (4 * (N - k))
    WordNoWrap spCal (N - k) ∧ WordNoWrap spK k ∧
    spK + BitVec.ofNat 32 (4 * k) = spCal + BitVec.ofNat 32 (4 * N) ∧
    (CryptoRegionV2.word spCal N calW).asSep =
      (CryptoRegionV2.word spCal (N - k) calW).asSep ⋆
      (CryptoRegionV2.word spK k (fun i => calW ((N - k) + i))).asSep := by
  have h1 := hV.1; have h2 := hV.2; have hSum : N - k + k = N := by omega
  have hSp : (spCal + BitVec.ofNat 32 (4 * (N - k))) + BitVec.ofNat 32 (4 * k) =
      spCal + BitVec.ofNat 32 (4 * N) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (N - k) + 4 * k = 4 * N by omega]
  have hSplit := wordRegionV2_split_at spCal (N - k) k calW (by omega); rw [hSum] at hSplit
  exact ⟨⟨h1, by omega⟩, wordNoWrap_offset hV hk (by omega), hSp, hSplit⟩

theorem glue_top_stack {spCal : BitVec 32} {N k : Nat}
    (calW topW' : Nat → BitVec 32) (hLe : k ≤ N) (hSz : 4 * N ≤ 2 ^ 32) :
    let spK : BitVec 32 := spCal + BitVec.ofNat 32 (4 * (N - k))
    let calW' : Nat → BitVec 32 := fun i => if i < N - k then calW i else topW' (i - (N - k))
    (CryptoRegionV2.word spCal (N - k) calW).asSep ⋆
      (CryptoRegionV2.word spK k topW').asSep = (CryptoRegionV2.word spCal N calW').asSep := by
  intro spK calW'; have hSum : N - k + k = N := by omega
  have hSplit := wordRegionV2_split_at spCal (N - k) k calW' (by omega); rw [hSum] at hSplit
  rw [hSplit]; congr 1
  · exact wordRegionV2_congr spCal (N - k) calW calW' (fun i hi => by dsimp only [calW']; simp [hi])
  · exact wordRegionV2_congr spK k topW' (fun i => calW' (N - k + i))
      (fun i _ => by dsimp only [calW']; simp [show ¬(N - k + i < N - k) by omega])

theorem glue2 {b : BitVec 32} {n1 n2 : Nat} (w1 w2 : Nat → BitVec 32)
    (h : 4 * (n1 + n2) ≤ 2 ^ 32) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.word b n1 w1).asSep ⋆
      (CryptoRegionV2.word (b + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
      (CryptoRegionV2.word b (n1 + n2) w).asSep := by
  refine ⟨fun i => if i < n1 then w1 i else w2 (i - n1), ?_⟩
  rw [wordRegionV2_split_at b n1 n2 _ h]; congr 1
  · exact wordRegionV2_congr _ _ _ _ (fun i hi => by simp [hi])
  · exact wordRegionV2_congr _ _ _ _ (fun i _ => by simp [show ¬(n1 + i < n1) by omega])

theorem byte16_to_word4 (b : BitVec 32) (bs : Nat → UInt8) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.byte b 16 bs).asSep = (CryptoRegionV2.word b 4 w).asSep := by
  let w : Nat → BitVec 32 := fun i =>
    BitVec.ofInt 32 (Int.ofBytes [bs (4 * i), bs (4 * i + 1), bs (4 * i + 2), bs (4 * i + 3)])
  have h4 : ∀ i : Nat, Int.toBytes 4 (w i).toInt =
      [bs (4 * i), bs (4 * i + 1), bs (4 * i + 2), bs (4 * i + 3)] := fun i => by
    dsimp only [w]
    rw [BitVec.toInt_ofInt]
    exact Int.toBytes_bmod_ofBytes 4 _ rfl
  refine ⟨w, ?_⟩
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  apply congrArg (fun l : List UInt8 => Eq (l.At b))
  have hR4 : List.range 4 = [0, 1, 2, 3] := rfl
  have hR16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl
  rw [hR4, hR16]; simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    h4, List.cons_append, List.nil_append]

private theorem emptyMemV2_matches (dmem : Mem 32) :
    (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).Matches (Eq dmem) dmem := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  unfold CryptoMemV2.asSep CryptoRegionV2.asSep; dsimp only
  simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp]

@[expose] def CurveAt (env : MmioEnv 32) (st0 s : MmioState 32) (pc sp : BitVec 32)
    (cal : CurveCal12) (M : Mem 32 → Prop) : Prop :=
  (∃ k, Boot0Steps env k st0 s) ∧ s.mmioLog = st0.mmioLog ∧
  s.mach.pc = pc64 pc ∧ s.mach.data.regs.get .sp = sp ∧
  cal12OfRf s.mach.data.regs = cal ∧ (s.mach.data.dmem =⋆ M)

theorem CurveAt.reframe {env : MmioEnv 32} {st0 s : MmioState 32}
    {pc sp : BitVec 32} {cal : CurveCal12} {M1 M2 : Mem 32 → Prop}
    (h : CurveAt env st0 s pc sp cal M1) (hEq : M1 = M2) : CurveAt env st0 s pc sp cal M2 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hEq ▸ h.2.2.2.2.2⟩

theorem CurveAt.updCal {env : MmioEnv 32} {st0 s : MmioState 32}
    {pc sp : BitVec 32} {c1 c2 : CurveCal12} {M : Mem 32 → Prop}
    (h : CurveAt env st0 s pc sp c1 M) (hEq : c1 = c2) : CurveAt env st0 s pc sp c2 M :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans hEq, h.2.2.2.2.2⟩

abbrev aluStepCheck {α : Type} (tr : List (BitVec 32 × Nat × Operation)) (rf : RegFile 32)
    (pc0 spV : BitVec 32) (c0 : CurveCal12) (proj : CryptoRegsV2 → α)
    (pc1 sp1 : BitVec 32) (c1 : CurveCal12) (out : α) : Prop :=
  (cryptoSymTraceV2 tr ⟨pc0,
    mkCryptoRegsV2 rf
      [(.sp, .val spV), (.s0, .val c0.s0), (.s1, .val c0.s1), (.s2, .val c0.s2),
       (.s3, .val c0.s3), (.s4, .val c0.s4), (.s5, .val c0.s5), (.s6, .val c0.s6),
       (.s7, .val c0.s7), (.s8, .val c0.s8), (.s9, .val c0.s9), (.s10, .val c0.s10),
       (.s11, .val c0.s11)],
    ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩).map
    (fun cs => match cs with
      | ⟨pc, regs, mem⟩ => (mem, pc, (regs.get .sp).eval, cal12OfSym regs, proj regs)) =
    some (⟨.empty, .empty, .empty, .empty, .empty, .empty⟩, pc1, sp1, c1, out)

theorem aluStep_curveAt {α : Type} {env : MmioEnv 32} {st0 s : MmioState 32}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    {pc0 spV : BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (proj : CryptoRegsV2 → α) (pc1 sp1 : BitVec 32) (c1 : CurveCal12) (out : α)
    (hAt : CurveAt env st0 s pc0 spV c0 M)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 spV c0 proj pc1 sp1 c1 out) :
    ∃ (s1 : MmioState 32) (regs1 : CryptoRegsV2),
      CurveAt env st0 s1 pc1 sp1 c1 M ∧
      (∀ r : Reg, s1.mach.data.regs.get r = (regs1.get r).eval) ∧ proj regs1 = out := by
  rcases hAt with ⟨⟨k0, hB0⟩, hL0, hPc, hSp, hCal, hMem⟩
  let mE : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 s.mach.data.regs
    [(.sp, .val spV), (.s0, .val c0.s0), (.s1, .val c0.s1), (.s2, .val c0.s2), (.s3, .val c0.s3),
     (.s4, .val c0.s4), (.s5, .val c0.s5), (.s6, .val c0.s6), (.s7, .val c0.s7), (.s8, .val c0.s8),
     (.s9, .val c0.s9), (.s10, .val c0.s10), (.s11, .val c0.s11)]
  have hAg : r0.agrees mE s.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s0 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s1 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s2 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s3 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s4 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s5 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s6 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s7 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s8 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s9 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s10 hCal, trivial⟩
    · exact ⟨by simp, congrArg CurveCal12.s11 hCal, trivial⟩
  obtain ⟨⟨_, regs1, mem1⟩, st1, hB, hLog, ⟨hPc1, hRegs1, hMem1⟩, hEq⟩ :=
    cryptoSymTraceV2_checkpoint env tr hChk ⟨pc0, r0, mE⟩ (Eq s.mach.data.dmem) s
      (fun cs => match cs with
        | ⟨pc, regs, mem⟩ => (mem, pc, (regs.get .sp).eval, cal12OfSym regs, proj regs))
      (mE, pc1, sp1, c1, out) ⟨hPc, hAg, emptyMemV2_matches _⟩ hRun
  have hMEq : mem1 = mE := congrArg Prod.fst hEq; subst hMEq
  have hDmem : st1.mach.data.dmem = s.mach.data.dmem := by
    rcases hMem1 with ⟨_, _, _, _, _, _, hSep⟩
    dsimp only [mE] at hSep; unfold CryptoMemV2.asSep CryptoRegionV2.asSep at hSep
    dsimp only at hSep; simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp] at hSep
    exact hSep.symm
  exact ⟨st1, regs1, ⟨⟨_, hB0.trans hB⟩, hLog.trans hL0,
    hPc1.trans (congrArg pc64 (congrArg (fun x => x.2.1) hEq)),
    (hRegs1 .sp).1.trans (congrArg (fun x => x.2.2.1) hEq),
    (cal12_of_agrees hRegs1).trans (congrArg (fun x => x.2.2.2.1) hEq),
    by rw [hDmem]; exact hMem⟩,
    fun r => (hRegs1 r).1, congrArg (fun x => x.2.2.2.2) hEq⟩

/-! ### Fast One-Step `CryptoSymOpV2` Lemmas & Generic `add10` / `shl1_64` Loops -/

private theorem regsV2_withSet_eq {α : Type} (cr : CryptoRegsV2) (rg : Reg) (v : RVal)
    (k : CryptoRegsV2 → α) : cr.withSet rg v k = k (cr.set rg v) := by
  have hQ : ∀ {β : Type} (q : RQuad) (j : Nat) (v : RVal) (f : RQuad → β),
      q.withSet j v f = f (q.set j v) := fun q j v f => by
    cases q; match j with | 0 | 1 | 2 | _ + 3 => rfl
  have hB : ∀ {β : Type} (b : RBank16) (j : Nat) (v : RVal) (f : RBank16 → β),
      b.withSet j v f = f (b.set j v) := fun b j v f => by
    cases b; dsimp only [RBank16.withSet, RBank16.set]
    split; · rw [hQ, hQ]; rfl
    · split; · rw [hQ, hQ]; rfl
      · split <;> (rw [hQ, hQ]; rfl)
  cases cr; dsimp only [CryptoRegsV2.withSet, CryptoRegsV2.set]
  split; · rfl
  · split <;> (rw [hB, hB]; rfl)

private theorem memV2_withSet_eq {α : Type} (mm : CryptoMemV2) (tg : Nat) (rg : CryptoRegionV2)
    (k : CryptoMemV2 → α) : mm.withSet tg rg k = k (mm.set tg rg) := by
  cases mm; match tg with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

private theorem opV2_lw_word {pc : BitVec 32} {sz : Nat} {rd br : Reg} {imm : Int64}
    {r : CryptoRegsV2} {m : CryptoMemV2} {tg : Nat} {b off : BitVec 32} {n : Nat}
    {w : Nat → BitVec 32} (hG : r.get br = .ptr tg b off) (hM : m.get tg = some (.word b n w))
    (hAl : (off + imm.toBitVec.setWidth 32).toNat % 4 = 0)
    (hLe : (off + imm.toBitVec.setWidth 32).toNat + 4 ≤ 4 * n) :
    cryptoSymOpV2 sz (.LW rd ⟨br, .int64 imm⟩) ⟨pc, r, m⟩ =
      some ⟨pc + BitVec.ofNat 32 sz,
            r.set rd (.val (w ((off + imm.toBitVec.setWidth 32).toNat / 4))), m⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2; dsimp only; rw [hG]; dsimp only; rw [hM]
  dsimp only
  have hc : (((off + imm.toBitVec.setWidth 32).toNat % 4 == 0) &&
      Nat.ble ((off + imm.toBitVec.setWidth 32).toNat + 4) (4 * n)) = true := by
    rw [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]; exact ⟨hAl, hLe⟩
  rw [hc]; simp only [↓reduceIte, regsV2_withSet_eq]

private theorem opV2_sw_word {pc : BitVec 32} {sz : Nat} {rs br : Reg} {imm : Int64}
    {r : CryptoRegsV2} {m : CryptoMemV2} {tg : Nat} {b off v : BitVec 32} {n : Nat}
    {w : Nat → BitVec 32} (hG : r.get br = .ptr tg b off) (hV : r.get rs = .val v)
    (hM : m.get tg = some (.word b n w))
    (hAl : (off + imm.toBitVec.setWidth 32).toNat % 4 = 0)
    (hLe : (off + imm.toBitVec.setWidth 32).toNat + 4 ≤ 4 * n) :
    cryptoSymOpV2 sz (.SW rs ⟨br, .int64 imm⟩) ⟨pc, r, m⟩ =
      some ⟨pc + BitVec.ofNat 32 sz, r,
            m.set tg (.word b n (fun j =>
              if j == (off + imm.toBitVec.setWidth 32).toNat / 4 then v else w j))⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2; dsimp only; rw [hG]; dsimp only; rw [hM]
  dsimp only
  have hc : (((off + imm.toBitVec.setWidth 32).toNat % 4 == 0) &&
      Nat.ble ((off + imm.toBitVec.setWidth 32).toNat + 4) (4 * n)) = true := by
    rw [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]; exact ⟨hAl, hLe⟩
  rw [hc, hV]; simp only [↓reduceIte, withVal1, memV2_withSet_eq]

private theorem opV2_add_val {pc : BitVec 32} {sz : Nat} {rd r1 r2 : Reg} {r : CryptoRegsV2}
    {m : CryptoMemV2} {v1 v2 : BitVec 32} (h1 : r.get r1 = .val v1) (h2 : r.get r2 = .val v2) :
    cryptoSymOpV2 sz (.ADD rd r1 r2) ⟨pc, r, m⟩ =
      some ⟨pc + BitVec.ofNat 32 sz, r.set rd (.val (v1 + v2)), m⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2; dsimp only; rw [h1, h2]; dsimp only; rw [regsV2_withSet_eq]

private theorem opV2_addi_ptr {pc : BitVec 32} {sz : Nat} {rd r1 : Reg} {imm : Int64}
    {r : CryptoRegsV2} {m : CryptoMemV2} {tg : Nat} {b off : BitVec 32}
    (h1 : r.get r1 = .ptr tg b off) :
    cryptoSymOpV2 sz (.ADDI rd r1 (.int64 imm)) ⟨pc, r, m⟩ =
      some ⟨pc + BitVec.ofNat 32 sz, r.set rd (.ptr tg b (off + imm.toBitVec.setWidth 32)), m⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2; dsimp only; rw [h1]; dsimp only; rw [regsV2_withSet_eq]

private theorem opV2_slli_val {pc : BitVec 32} {sz sh : Nat} {rd r1 : Reg} {r : CryptoRegsV2}
    {m : CryptoMemV2} {v1 : BitVec 32} (hSh : sh < 32) (h1 : r.get r1 = .val v1) :
    cryptoSymOpV2 sz (.SLLI rd r1 sh) ⟨pc, r, m⟩ =
      some ⟨pc + BitVec.ofNat 32 sz, r.set rd (.val (v1 <<< sh)), m⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2; dsimp only
  rw [Nat.blt_eq.mpr hSh, h1]; simp only [↓reduceIte, withVal1, regsV2_withSet_eq]

private theorem opV2_srli_val {pc : BitVec 32} {sz sh : Nat} {rd r1 : Reg} {r : CryptoRegsV2}
    {m : CryptoMemV2} {v1 : BitVec 32} (hSh : sh < 32) (h1 : r.get r1 = .val v1) :
    cryptoSymOpV2 sz (.SRLI rd r1 sh) ⟨pc, r, m⟩ =
      some ⟨pc + BitVec.ofNat 32 sz, r.set rd (.val (v1.ushiftRight sh)), m⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2; dsimp only
  rw [Nat.blt_eq.mpr hSh, h1]; simp only [↓reduceIte, withVal1, regsV2_withSet_eq]

private theorem opV2_or_val {pc : BitVec 32} {sz : Nat} {rd r1 r2 : Reg} {r : CryptoRegsV2}
    {m : CryptoMemV2} {v1 v2 : BitVec 32} (h1 : r.get r1 = .val v1) (h2 : r.get r2 = .val v2) :
    cryptoSymOpV2 sz (.OR rd r1 r2) ⟨pc, r, m⟩ =
      some ⟨pc + BitVec.ofNat 32 sz, r.set rd (.val (v1 ||| v2)), m⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2; dsimp only; rw [h1, h2]
  dsimp only [withVal2]; rw [regsV2_withSet_eq]

private theorem trV2_cons {pc : BitVec 32} {sz : Nat} {op : Operation}
    {rest : List (BitVec 32 × Nat × Operation)} {rg : CryptoRegsV2} {mm : CryptoMemV2}
    {cs' : CryptoSymStateV2} (hOp : cryptoSymOpV2 sz op ⟨pc, rg, mm⟩ = some cs') :
    cryptoSymTraceV2 ((pc, sz, op) :: rest) ⟨pc, rg, mm⟩ = cryptoSymTraceV2 rest cs' := by
  cases rest <;> simp [cryptoSymTraceV2, hOp]

private theorem regsV2_get_set_same (r : CryptoRegsV2) {rg : Reg} (v : RVal) (h : rg ≠ .x0) :
    (r.set rg v).get rg = v := by
  simp only [CryptoRegsV2.get_set, true_and, h, ne_eq, not_false_eq_true, ↓reduceIte]

private theorem regsV2_get_set_ne (r : CryptoRegsV2) {rg rg' : Reg} (v : RVal) (h : rg ≠ rg') :
    (r.set rg v).get rg' = r.get rg' := by
  simp only [CryptoRegsV2.get_set, h, false_and, ↓reduceIte]

@[expose] def add10Body (pc0 : BitVec 32) (rDst rSrc rT1 rT2 : Reg) :
    List (BitVec 32 × Nat × Operation) := [
  (pc0, 2, .LW rT1 ⟨rSrc, (.int64 0)⟩), (pc0 + 2#32, 2, .LW rT2 ⟨rDst, (.int64 0)⟩),
  (pc0 + 4#32, 2, .ADD rT1 rT1 rT2), (pc0 + 6#32, 2, .SW rT1 ⟨rDst, (.int64 0)⟩),
  (pc0 + 8#32, 2, .ADDI rDst rDst (.int64 4)), (pc0 + 10#32, 2, .ADDI rSrc rSrc (.int64 4))
]

theorem fe2625_add10_loop_sound (env : MmioEnv 32)
    (pc0 : BitVec 32) (rDst rSrc rEnd rT1 rT2 : Reg)
    (hNe : rDst ≠ .x0 ∧ rSrc ≠ .x0 ∧ rEnd ≠ .x0 ∧ rT1 ≠ .x0 ∧ rT2 ≠ .x0 ∧
           rDst ≠ rSrc ∧ rDst ≠ rEnd ∧ rDst ≠ rT1 ∧ rDst ≠ rT2 ∧
           rSrc ≠ rEnd ∧ rSrc ≠ rT1 ∧ rSrc ≠ rT2 ∧
           rEnd ≠ rT1 ∧ rEnd ≠ rT2 ∧ rT1 ≠ rT2)
    (hBody : boot0CheckTrace (add10Body pc0 rDst rSrc rT1 rT2))
    (hBne : boot0FetchDecode (pc0 + 12#32) = some (4, ⟨.BNE rDst rEnd (.int64 (-12))⟩))
    (hPcAl : (pc0 + 12#32 + (-12 : Int64).toBitVec.setWidth 32).toNat % 2 = 0)
    (hBack : pc0 + 12#32 + (-12 : Int64).toBitVec.setWidth 32 = pc0)
    (st0 : MmioState 32) (frame : Mem 32 → Prop) (pDst pSrc : BitVec 32)
    (dstW srcW : Nat → BitVec 32)
    (hPc : st0.mach.pc = pc64 pc0) (hDst : st0.mach.data.regs.get rDst = pDst)
    (hSrc : st0.mach.data.regs.get rSrc = pSrc) (hEnd : st0.mach.data.regs.get rEnd = pDst + 40#32)
    (hVDst : (CryptoRegionV2.word pDst 10 dstW).Valid)
    (hVSrc : (CryptoRegionV2.word pSrc 10 srcW).Valid)
    (hMem : st0.mach.data.dmem =⋆
      (CryptoRegionV2.word pDst 10 dstW).asSep ⋆ (CryptoRegionV2.word pSrc 10 srcW).asSep ⋆ frame) :
    let dstW' : Nat → BitVec 32 := fun i => if i < 10 then srcW i + dstW i else dstW i
    ∃ st1 : MmioState 32,
      Boot0Steps env 70 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧ st1.mach.pc = pc64 (pc0 + 16#32) ∧
      st1.mach.data.regs.get rDst = pDst + 40#32 ∧ st1.mach.data.regs.get rSrc = pSrc + 40#32 ∧
      (∀ r : Reg, r ≠ rDst → r ≠ rSrc → r ≠ rT1 → r ≠ rT2 →
        st1.mach.data.regs.get r = st0.mach.data.regs.get r) ∧
      (st1.mach.data.dmem =⋆
        (CryptoRegionV2.word pDst 10 dstW').asSep ⋆
        (CryptoRegionV2.word pSrc 10 srcW).asSep ⋆ frame) := by
  intro dstW'
  rcases hNe with ⟨hDx, hSx, hEx, h1x, h2x, hDS, hDE, hD1, hD2, hSE, hS1, hS2, hE1, hE2, h12⟩
  let curW (i : Nat) : Nat → BitVec 32 := fun j => if j < i then srcW j + dstW j else dstW j
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    i ≤ 10 ∧ s.mach.pc = pc64 (if i < 10 then pc0 else pc0 + 16#32) ∧
    s.mach.data.regs.get rDst = pDst + BitVec.ofNat 32 (4 * i) ∧
    s.mach.data.regs.get rSrc = pSrc + BitVec.ofNat 32 (4 * i) ∧
    (∀ r : Reg, r ≠ rDst → r ≠ rSrc → r ≠ rT1 → r ≠ rT2 →
      s.mach.data.regs.get r = st0.mach.data.regs.get r) ∧
    (s.mach.data.dmem =⋆ (CryptoRegionV2.word pDst 10 (curW i)).asSep ⋆
      (CryptoRegionV2.word pSrc 10 srcW).asSep ⋆ frame)
  have hStep : ∀ i s, i < 10 → Inv i s → ∃ s', Boot0Steps env 7 s s' ∧
      s'.mmioLog = s.mmioLog ∧ Inv (i + 1) s' := by
    intro i s hi ⟨_, hsPc, hsDst, hsSrc, hsRegs, hsMem⟩; simp only [hi, ↓reduceIte] at hsPc
    let off : BitVec 32 := BitVec.ofNat 32 (4 * i)
    let m : CryptoMemV2 :=
      ⟨.word pDst 10 (curW i), .word pSrc 10 srcW, .empty, .empty, .empty, .empty⟩
    let r : CryptoRegsV2 := mkCryptoRegsV2 s.mach.data.regs
      [(rDst, .ptr 0 pDst off), (rSrc, .ptr 1 pSrc off)]
    have hO : (off + (0 : Int64).toBitVec.setWidth 32).toNat = 4 * i := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      dsimp only [off]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hAl : (off + (0 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 := by rw [hO]; omega
    have hLe : (off + (0 : Int64).toBitVec.setWidth 32).toNat + 4 ≤ 4 * 10 := by rw [hO]; omega
    have hDv : (off + (0 : Int64).toBitVec.setWidth 32).toNat / 4 = i := by rw [hO]; omega
    have hRDst : r.get rDst = .ptr 0 pDst off := regsV2_get_set_same _ _ hDx
    have hRSrc : r.get rSrc = .ptr 1 pSrc off := by
      dsimp only [r, mkCryptoRegsV2]; rw [regsV2_get_set_ne _ _ hDS, regsV2_get_set_same _ _ hSx]
    have hO4 : off + (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * (i + 1)) := by
      rw [show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl]; dsimp only [off]
      rw [← BitVec.ofNat_add]; rfl
    let r1 := r.set rT1 (.val (srcW i)); let r2 := r1.set rT2 (.val (curW i i))
    let r3 := r2.set rT1 (.val (srcW i + curW i i))
    let m4 : CryptoMemV2 :=
      ⟨.word pDst 10 (fun j => if j == i then srcW i + curW i i else curW i j),
       .word pSrc 10 srcW, .empty, .empty, .empty, .empty⟩
    let r5 := r3.set rDst (.ptr 0 pDst (BitVec.ofNat 32 (4 * (i + 1))))
    let r6 := r5.set rSrc (.ptr 1 pSrc (BitVec.ofNat 32 (4 * (i + 1))))
    have h1 := opV2_lw_word (pc := pc0) (sz := 2) (rd := rT1) (imm := 0) (r := r) (m := m)
      hRSrc rfl hAl hLe
    rw [hDv, show pc0 + BitVec.ofNat 32 2 = pc0 + 2#32 from rfl] at h1
    have h2 := opV2_lw_word (pc := pc0 + 2#32) (sz := 2) (rd := rT2) (imm := 0) (r := r1) (m := m)
      (by dsimp only [r1]; rw [regsV2_get_set_ne _ _ (Ne.symm hD1), hRDst]) rfl hAl hLe
    rw [hDv, show pc0 + 2#32 + BitVec.ofNat 32 2 = pc0 + 4#32 by rw [BitVec.add_assoc]; rfl] at h2
    have h3 := opV2_add_val (pc := pc0 + 4#32) (sz := 2) (rd := rT1) (r := r2) (m := m)
      (by dsimp only [r2, r1]
          rw [regsV2_get_set_ne _ _ (Ne.symm h12), regsV2_get_set_same _ _ h1x])
      (regsV2_get_set_same r1 _ h2x)
    rw [show pc0 + 4#32 + BitVec.ofNat 32 2 = pc0 + 6#32 by rw [BitVec.add_assoc]; rfl] at h3
    have h4 := opV2_sw_word (pc := pc0 + 6#32) (sz := 2) (rs := rT1) (imm := 0) (r := r3) (m := m)
      (by dsimp only [r3, r2, r1]; rw [regsV2_get_set_ne _ _ (Ne.symm hD1),
          regsV2_get_set_ne _ _ (Ne.symm hD2), regsV2_get_set_ne _ _ (Ne.symm hD1), hRDst])
      (regsV2_get_set_same r2 _ h1x) rfl hAl hLe
    rw [hDv, show pc0 + 6#32 + BitVec.ofNat 32 2 = pc0 + 8#32 by rw [BitVec.add_assoc]; rfl,
        show m.set 0 (.word pDst 10 (fun j => if j == i then srcW i + curW i i else curW i j)) = m4
          from rfl] at h4
    have h5 := opV2_addi_ptr (pc := pc0 + 8#32) (sz := 2) (rd := rDst) (imm := 4)
      (r := r3) (m := m4)
      (by dsimp only [r3, r2, r1]; rw [regsV2_get_set_ne _ _ (Ne.symm hD1),
          regsV2_get_set_ne _ _ (Ne.symm hD2), regsV2_get_set_ne _ _ (Ne.symm hD1), hRDst])
    rw [hO4, show pc0 + 8#32 + BitVec.ofNat 32 2 = pc0 + 10#32 by rw [BitVec.add_assoc]; rfl] at h5
    have h6 := opV2_addi_ptr (pc := pc0 + 10#32) (sz := 2) (rd := rSrc) (imm := 4)
      (r := r5) (m := m4)
      (by dsimp only [r5, r3, r2, r1]; rw [regsV2_get_set_ne _ _ hDS,
          regsV2_get_set_ne _ _ (Ne.symm hS1), regsV2_get_set_ne _ _ (Ne.symm hS2),
          regsV2_get_set_ne _ _ (Ne.symm hS1), hRSrc])
    rw [hO4, show pc0 + 10#32 + BitVec.ofNat 32 2 = pc0 + 12#32 by rw [BitVec.add_assoc]; rfl] at h6
    have hTr : cryptoSymTraceV2 (add10Body pc0 rDst rSrc rT1 rT2) ⟨pc0, r, m⟩ =
        some ⟨pc0 + 12#32, r6, m4⟩ := by
      unfold add10Body; rw [trV2_cons h1, trV2_cons h2, trV2_cons h3, trV2_cons h4,
        trV2_cons h5, trV2_cons h6]; rfl
    have hC1R : ∀ reg, reg ≠ rDst → reg ≠ rSrc → reg ≠ rT1 → reg ≠ rT2 →
        (r6.get reg).eval = s.mach.data.regs.get reg := fun reg ha hb hc hd => by
      dsimp only [r6, r5, r3, r2, r1, r, mkCryptoRegsV2]
      rw [regsV2_get_set_ne _ _ (Ne.symm hb), regsV2_get_set_ne _ _ (Ne.symm ha),
          regsV2_get_set_ne _ _ (Ne.symm hc), regsV2_get_set_ne _ _ (Ne.symm hd),
          regsV2_get_set_ne _ _ (Ne.symm hc), regsV2_get_set_ne _ _ (Ne.symm ha),
          regsV2_get_set_ne _ _ (Ne.symm hb)]; cases reg <;> rfl
    have hM0 : m.Matches frame s.mach.data.dmem :=
      cryptoMemV2_mk2_matches ⟨hVDst.1, hVDst.2⟩ hVSrc hsMem
    obtain ⟨st1, hB1, hL1, ⟨hPc1, hRegs1, hMem1⟩⟩ :=
      cryptoSymTraceV2_sound env _ hBody ⟨hsPc, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨hDx, hsDst, rfl⟩
        · exact ⟨hSx, hsSrc, rfl⟩, hM0⟩ hTr
    obtain ⟨st2, hBneS, hL2, hPc2, hR2, hD2⟩ := boot0Step_bne env hPc1 hBne hPcAl
    have hDst1 : st1.mach.data.regs.get rDst = pDst + BitVec.ofNat 32 (4 * (i + 1)) :=
      (hRegs1 rDst).1.trans (by dsimp only [r6, r5]; rw [regsV2_get_set_ne _ _ (Ne.symm hDS),
        regsV2_get_set_same _ _ hDx]; rfl)
    have hEnd1 : st1.mach.data.regs.get rEnd = pDst + 40#32 := by
      rw [(hRegs1 rEnd).1, hC1R rEnd (Ne.symm hDE) (Ne.symm hSE) hE1 hE2,
          hsRegs rEnd (Ne.symm hDE) (Ne.symm hSE) hE1 hE2, hEnd]
    have hNeqIff : (st1.mach.data.regs.get rDst != st1.mach.data.regs.get rEnd) =
        decide (i + 1 < 10) := by
      rw [hDst1, hEnd1]; by_cases hlt : i + 1 < 10
      · simp only [hlt, decide_true, bne_iff_ne]; intro hEq
        have hSub : BitVec.ofNat 32 (4 * (i + 1)) = 40#32 := by
          simpa [BitVec.add_comm pDst, BitVec.add_sub_cancel] using congrArg (· - pDst) hEq
        have hN := congrArg BitVec.toNat hSub
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hN
        have h40 : (40#32 : BitVec 32).toNat = 40 := rfl; omega
      · have hi9 : i + 1 = 10 := by omega
        rw [hi9, show BitVec.ofNat 32 (4 * 10) = 40#32 from rfl, bne_self_eq_false]; simp
    refine ⟨st2, hB1.trans (.step hBneS (.refl (cfg := bao1xCfg) st2)), hL2.trans hL1, by omega,
      by rw [hPc2, hNeqIff]; by_cases hlt : i + 1 < 10
         · simp only [hlt, decide_true, ↓reduceIte, hBack]
         · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
           apply congrArg pc64; rw [BitVec.add_assoc]; rfl,
      by rw [hR2]; exact hDst1,
      by rw [hR2]
         exact (hRegs1 rSrc).1.trans (by dsimp only [r6]; rw [regsV2_get_set_same _ _ hSx]; rfl),
      fun reg ha hb hc hd => by
        rw [hR2, (hRegs1 reg).1, hC1R reg ha hb hc hd, hsRegs reg ha hb hc hd],
      by rw [hD2]; have hSep := (cryptoMemV2_mk2_unmatch hMem1).2.2
         have hCong := wordRegionV2_congr pDst 10
           (fun j => if j == i then srcW i + curW i i else curW i j) (curW (i + 1)) (fun j _ => by
             dsimp only [curW]; by_cases hji : j = i
             · subst hji; simp [show ¬(j < j) by omega]
             · simp [beq_false_of_ne hji, show (j < i) ↔ (j < i + 1) by omega])
         rwa [hCong] at hSep⟩
  have hLoop : ∀ k, k ≤ 10 → ∃ stK, Boot0Steps env (7 * k) st0 stK ∧ stK.mmioLog = st0.mmioLog ∧
      Inv k stK := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨st0, .refl (cfg := bao1xCfg) st0, rfl, by decide, by simp [hPc],
        by rw [hDst]; simp, by rw [hSrc]; simp, fun _ _ _ _ _ => rfl, ?_⟩
      rwa [← wordRegionV2_congr pDst 10 dstW (curW 0) (fun j _ => by dsimp only [curW]; simp)]
    | succ m ih =>
      intro hm; obtain ⟨stM, hBM, hLM, hIM⟩ := ih (by omega)
      obtain ⟨stM1, hStepM, hLM1, hIM1⟩ := hStep m stM (by omega) hIM
      exact ⟨stM1, by rw [show 7 * (m + 1) = 7 * m + 7 by omega]; exact hBM.trans hStepM,
             hLM1.trans hLM, hIM1⟩
  obtain ⟨stF, hBF, hLF, _, hPcF, hDstF, hSrcF, hRegsF, hMemF⟩ := hLoop 10 (by decide)
  exact ⟨stF, hBF, hLF, by simpa using hPcF, hDstF, hSrcF, hRegsF, hMemF⟩

theorem fe2625_shl1_loop64_sound (env : MmioEnv 32)
    (st0 : MmioState 32) (frame : Mem 32 → Prop) (pBuf : BitVec 32) (bufW : Nat → BitVec 32)
    (L : Fin 10 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x6001_0e62#32) (hS0 : st0.mach.data.regs.get .s0 = pBuf)
    (hA0 : st0.mach.data.regs.get .a0 = pBuf + 80#32)
    (hV : (CryptoRegionV2.word pBuf 20 bufW).Valid)
    (hLo : ∀ i : Fin 10, bufW (2 * i.val) = u64Lo (L i))
    (hHi : ∀ i : Fin 10, bufW (2 * i.val + 1) = u64Hi (L i))
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word pBuf 20 bufW).asSep ⋆ frame) :
    ∃ (st1 : MmioState 32) (bufW' : Nat → BitVec 32),
      Boot0Steps env 100 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧ st1.mach.pc = pc64 0x6001_0e7a#32 ∧
      st1.mach.data.regs.get .sp = st0.mach.data.regs.get .sp ∧
      cal12OfRf st1.mach.data.regs = { cal12OfRf st0.mach.data.regs with s0 := pBuf + 80#32 } ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word pBuf 20 bufW').asSep ⋆ frame) ∧
      (∀ i : Fin 10, bufW' (2 * i.val) = u64Lo (L i <<< 1)) ∧
      (∀ i : Fin 10, bufW' (2 * i.val + 1) = u64Hi (L i <<< 1)) := by
  have hChk : boot0CheckTrace tr_dbl_shl1 := by decide
  have hBne : boot0FetchDecode 0x6001_0e76#32 = some (4, ⟨.BNE .s0 .a0 (.int64 (-20))⟩) := by decide
  let curW (i : Nat) : Nat → BitVec 32 := fun j =>
    if h : j < 2 * i ∧ j < 20 then
      if j % 2 = 0 then u64Lo (L ⟨j / 2, by omega⟩ <<< 1) else u64Hi (L ⟨j / 2, by omega⟩ <<< 1)
    else bufW j
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    i ≤ 10 ∧ s.mach.pc = pc64 (if i < 10 then 0x6001_0e62#32 else 0x6001_0e7a#32) ∧
    s.mach.data.regs.get .sp = st0.mach.data.regs.get .sp ∧
    s.mach.data.regs.get .a0 = pBuf + 80#32 ∧
    cal12OfRf s.mach.data.regs =
      { cal12OfRf st0.mach.data.regs with s0 := pBuf + BitVec.ofNat 32 (8 * i) } ∧
    (s.mach.data.dmem =⋆ (CryptoRegionV2.word pBuf 20 (curW i)).asSep ⋆ frame)
  have hStep : ∀ i s, i < 10 → Inv i s → ∃ s', Boot0Steps env 10 s s' ∧
      s'.mmioLog = s.mmioLog ∧ Inv (i + 1) s' := by
    intro i s hi ⟨_, hsPc, hsSp, hsA0, hsCal, hsMem⟩; simp only [hi, ↓reduceIte] at hsPc
    let off : BitVec 32 := BitVec.ofNat 32 (8 * i)
    let m : CryptoMemV2 := ⟨.word pBuf 20 (curW i), .empty, .empty, .empty, .empty, .empty⟩
    let r : CryptoRegsV2 := mkCryptoRegsV2 s.mach.data.regs [(.s0, .ptr 0 pBuf off)]
    have hO0 : (off + (0 : Int64).toBitVec.setWidth 32).toNat = 8 * i := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      dsimp only [off]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hO4 : (off + (4 : Int64).toBitVec.setWidth 32).toNat = 8 * i + 4 := by
      rw [show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl]; dsimp only [off]
      have h4n : (4#32 : BitVec 32).toNat = 4 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h4n,
          Nat.mod_eq_of_lt (by omega)]
    have hO8 : off + (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (8 * (i + 1)) := by
      rw [show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl]; dsimp only [off]
      rw [← BitVec.ofNat_add]; rfl
    have hRS0 : r.get .s0 = .ptr 0 pBuf off := regsV2_get_set_same _ _ (by decide)
    have hW0 : curW i (2 * i) = u64Lo (L ⟨i, hi⟩) := by
      dsimp only [curW]; rw [dite_eq_right (fun h => by omega)]; exact hLo ⟨i, hi⟩
    have hW1 : curW i (2 * i + 1) = u64Hi (L ⟨i, hi⟩) := by
      dsimp only [curW]; rw [dite_eq_right (fun h => by omega)]; exact hHi ⟨i, hi⟩
    let r1 := r.set .a1 (.val (u64Lo (L ⟨i, hi⟩))); let r2 := r1.set .a2 (.val (u64Hi (L ⟨i, hi⟩)))
    let r3 := r2.set .a3 (.val ((u64Lo (L ⟨i, hi⟩)).ushiftRight 31))
    let r4 := r3.set .a2 (.val (u64Hi (L ⟨i, hi⟩) <<< 1))
    let r5 := r4.set .a1 (.val (u64Lo (L ⟨i, hi⟩) <<< 1))
    let r6 := r5.set .a2 (.val ((u64Hi (L ⟨i, hi⟩) <<< 1) ||| (u64Lo (L ⟨i, hi⟩)).ushiftRight 31))
    let w7 := fun j => if j == 2 * i then u64Lo (L ⟨i, hi⟩) <<< 1 else curW i j
    let m7 : CryptoMemV2 := ⟨.word pBuf 20 w7, .empty, .empty, .empty, .empty, .empty⟩
    let w8 := fun j => if j == 2 * i + 1
      then (u64Hi (L ⟨i, hi⟩) <<< 1) ||| (u64Lo (L ⟨i, hi⟩)).ushiftRight 31 else w7 j
    let m8 : CryptoMemV2 := ⟨.word pBuf 20 w8, .empty, .empty, .empty, .empty, .empty⟩
    let r9 := r6.set .s0 (.ptr 0 pBuf (BitVec.ofNat 32 (8 * (i + 1))))
    have h1 := opV2_lw_word (pc := 0x6001_0e62#32) (sz := 2) (rd := .a1) (imm := 0)
      (r := r) (m := m) hRS0 rfl (by rw [hO0]; omega) (by rw [hO0]; omega)
    rw [show _ / 4 = 2 * i by rw [hO0]; omega, hW0,
        show (0x6001_0e62#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x6001_0e64#32 from rfl] at h1
    have h2 := opV2_lw_word (pc := 0x6001_0e64#32) (sz := 2) (rd := .a2) (imm := 4)
      (r := r1) (m := m)
      (by show r1.get .s0 = _; dsimp only [r1]; rw [regsV2_get_set_ne _ _ (by decide), hRS0]) rfl
      (by rw [hO4]; omega) (by rw [hO4]; omega)
    rw [show _ / 4 = 2 * i + 1 by rw [hO4]; omega, hW1,
        show (0x6001_0e64#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x6001_0e66#32 from rfl] at h2
    have h3 := opV2_srli_val (pc := 0x6001_0e66#32) (sz := 4) (rd := .a3) (sh := 31)
      (r := r2) (m := m)
      (by decide) (by show r2.get .a1 = _; dsimp only [r2, r1]
                      rw [regsV2_get_set_ne _ _ (by decide), regsV2_get_set_same _ _ (by decide)])
    rw [show (0x6001_0e66#32 : BitVec 32) + BitVec.ofNat 32 4 = 0x6001_0e6a#32 from rfl] at h3
    have h4 := opV2_slli_val (pc := 0x6001_0e6a#32) (sz := 2) (rd := .a2) (sh := 1)
      (r := r3) (m := m)
      (by decide) (by show r3.get .a2 = _; dsimp only [r3, r2]
                      rw [regsV2_get_set_ne _ _ (by decide), regsV2_get_set_same _ _ (by decide)])
    rw [show (0x6001_0e6a#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x6001_0e6c#32 from rfl] at h4
    have h5 := opV2_slli_val (pc := 0x6001_0e6c#32) (sz := 2) (rd := .a1) (sh := 1)
      (r := r4) (m := m)
      (by decide) (by show r4.get .a1 = _; dsimp only [r4, r3, r2, r1]
                      repeat rw [regsV2_get_set_ne _ _ (by decide)]
                      exact regsV2_get_set_same _ _ (by decide))
    rw [show (0x6001_0e6c#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x6001_0e6e#32 from rfl] at h5
    have h6 := opV2_or_val (pc := 0x6001_0e6e#32) (sz := 2) (rd := .a2) (r := r5) (m := m)
      (by show r5.get .a2 = _; dsimp only [r5, r4]
          rw [regsV2_get_set_ne _ _ (by decide), regsV2_get_set_same _ _ (by decide)])
      (by show r5.get .a3 = _; dsimp only [r5, r4, r3]
          repeat rw [regsV2_get_set_ne _ _ (by decide)]
          exact regsV2_get_set_same _ _ (by decide))
    rw [show (0x6001_0e6e#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x6001_0e70#32 from rfl] at h6
    have hS0r6 : r6.get .s0 = .ptr 0 pBuf off := by
      dsimp only [r6, r5, r4, r3, r2, r1]; repeat rw [regsV2_get_set_ne _ _ (by decide)]; exact hRS0
    have h7 := opV2_sw_word (pc := 0x6001_0e70#32) (sz := 2) (rs := .a1) (imm := 0)
      (r := r6) (m := m)
      hS0r6 (by show r6.get .a1 = _; dsimp only [r6, r5]
                rw [regsV2_get_set_ne _ _ (by decide), regsV2_get_set_same _ _ (by decide)])
      rfl (by rw [hO0]; omega) (by rw [hO0]; omega)
    rw [show _ / 4 = 2 * i by rw [hO0]; omega,
        show m.set 0 (.word pBuf 20 w7) = m7 from rfl,
        show (0x6001_0e70#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x6001_0e72#32 from rfl] at h7
    have h8 := opV2_sw_word (pc := 0x6001_0e72#32) (sz := 2) (rs := .a2) (imm := 4)
      (r := r6) (m := m7)
      hS0r6 (regsV2_get_set_same r5 _ (by decide)) rfl (by rw [hO4]; omega) (by rw [hO4]; omega)
    rw [show _ / 4 = 2 * i + 1 by rw [hO4]; omega,
        show m7.set 0 (.word pBuf 20 w8) = m8 from rfl,
        show (0x6001_0e72#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x6001_0e74#32 from rfl] at h8
    have h9 := opV2_addi_ptr (pc := 0x6001_0e74#32) (sz := 2) (rd := .s0) (imm := 8)
      (r := r6) (m := m8) hS0r6
    rw [hO8, show (0x6001_0e74#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x6001_0e76#32 from rfl] at h9
    have hTr : cryptoSymTraceV2 tr_dbl_shl1 ⟨0x6001_0e62#32, r, m⟩ =
        some ⟨0x6001_0e76#32, r9, m8⟩ := by
      unfold tr_dbl_shl1; rw [trV2_cons h1, trV2_cons h2, trV2_cons h3, trV2_cons h4, trV2_cons h5,
        trV2_cons h6, trV2_cons h7, trV2_cons h8, trV2_cons h9]; rfl
    have hM0 : m.Matches frame s.mach.data.dmem := cryptoMemV2_mk1_matches ⟨hV.1, hV.2⟩ hsMem
    obtain ⟨st1, hB1, hL1, ⟨hPc1, hRegs1, hMem1⟩⟩ :=
      cryptoSymTraceV2_sound env _ hChk ⟨hsPc, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        exact ⟨show Reg.s0 ≠ .x0 by decide, congrArg CurveCal12.s0 hsCal, rfl⟩, hM0⟩ hTr
    dsimp only at hPc1
    obtain ⟨st2, hBneS, hL2, hPc2, hR2, hD2⟩ := boot0Step_bne env hPc1 hBne (by decide)
    have hS0_1 : st1.mach.data.regs.get .s0 = pBuf + BitVec.ofNat 32 (8 * (i + 1)) :=
      (hRegs1 .s0).1.trans (by dsimp only [r9]; rw [regsV2_get_set_same _ _ (by decide)]; rfl)
    have hOth : ∀ reg, reg ≠ .s0 → reg ≠ .a1 → reg ≠ .a2 → reg ≠ .a3 →
        st1.mach.data.regs.get reg = s.mach.data.regs.get reg := fun reg ha hb hc hd => by
      rw [(hRegs1 reg).1]; dsimp only [r9, r6, r5, r4, r3, r2, r1, r, mkCryptoRegsV2]
      rw [regsV2_get_set_ne _ _ (Ne.symm ha), regsV2_get_set_ne _ _ (Ne.symm hc),
          regsV2_get_set_ne _ _ (Ne.symm hb), regsV2_get_set_ne _ _ (Ne.symm hc),
          regsV2_get_set_ne _ _ (Ne.symm hd), regsV2_get_set_ne _ _ (Ne.symm hc),
          regsV2_get_set_ne _ _ (Ne.symm hb), regsV2_get_set_ne _ _ (Ne.symm ha)]
      cases reg <;> rfl
    have hA0_1 : st1.mach.data.regs.get .a0 = pBuf + 80#32 :=
      (hOth .a0 (by decide) (by decide) (by decide) (by decide)).trans hsA0
    have hNeqIff : (st1.mach.data.regs.get .s0 != st1.mach.data.regs.get .a0) =
        decide (i + 1 < 10) := by
      rw [hS0_1, hA0_1]; by_cases hlt : i + 1 < 10
      · simp only [hlt, decide_true, bne_iff_ne]; intro hEq
        have hSub : BitVec.ofNat 32 (8 * (i + 1)) = 80#32 := by
          simpa [BitVec.add_comm pBuf, BitVec.add_sub_cancel] using congrArg (· - pBuf) hEq
        have hN := congrArg BitVec.toNat hSub
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hN
        have h80 : (80#32 : BitVec 32).toNat = 80 := rfl; omega
      · have hi9 : i + 1 = 10 := by omega
        rw [hi9, show BitVec.ofNat 32 (8 * 10) = 80#32 from rfl, bne_self_eq_false]; simp
    exact ⟨st2, hB1.trans (.step hBneS (.refl (cfg := bao1xCfg) st2)), hL2.trans hL1, by omega,
      by rw [hPc2, hNeqIff]; by_cases hlt : i + 1 < 10
         · simp only [hlt, decide_true, ↓reduceIte]; rfl
         · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl,
      by rw [hR2]; exact (hOth .sp (by decide) (by decide) (by decide) (by decide)).trans hsSp,
      by rw [hR2]; exact hA0_1,
      by rw [hR2]; unfold cal12OfRf
         have hS := fun r (h : r ≠ .s0 ∧ r ≠ .a1 ∧ r ≠ .a2 ∧ r ≠ .a3) =>
           hOth r h.1 h.2.1 h.2.2.1 h.2.2.2
         rw [show st1.mach.data.regs.X8 = pBuf + BitVec.ofNat 32 (8 * (i + 1)) from hS0_1]; congr 1
         · exact (hS .s1 (by decide)).trans (congrArg CurveCal12.s1 hsCal)
         · exact (hS .s2 (by decide)).trans (congrArg CurveCal12.s2 hsCal)
         · exact (hS .s3 (by decide)).trans (congrArg CurveCal12.s3 hsCal)
         · exact (hS .s4 (by decide)).trans (congrArg CurveCal12.s4 hsCal)
         · exact (hS .s5 (by decide)).trans (congrArg CurveCal12.s5 hsCal)
         · exact (hS .s6 (by decide)).trans (congrArg CurveCal12.s6 hsCal)
         · exact (hS .s7 (by decide)).trans (congrArg CurveCal12.s7 hsCal)
         · exact (hS .s8 (by decide)).trans (congrArg CurveCal12.s8 hsCal)
         · exact (hS .s9 (by decide)).trans (congrArg CurveCal12.s9 hsCal)
         · exact (hS .s10 (by decide)).trans (congrArg CurveCal12.s10 hsCal)
         · exact (hS .s11 (by decide)).trans (congrArg CurveCal12.s11 hsCal),
      by rw [hD2]; have hSep := (cryptoMemV2_mk1_unmatch hMem1).2
         have hCong := wordRegionV2_congr pBuf 20 w8 (curW (i + 1)) (fun j hj => by
           dsimp only [w8, w7, curW]; by_cases h1 : j = 2 * i + 1
           · subst h1; simp only [beq_self_eq_true, ↓reduceIte,
               show 2 * i + 1 < 2 * (i + 1) ∧ 2 * i + 1 < 20 by omega,
               show (2 * i + 1) % 2 ≠ 0 by omega,
               show (2 * i + 1) / 2 = i by omega]; exact u64_shl1_hi_c _
           · by_cases h0 : j = 2 * i
             · subst h0; simp only [beq_false_of_ne h1, beq_self_eq_true, Bool.false_eq_true,
                 ↓reduceIte, show 2 * i < 2 * (i + 1) ∧ 2 * i < 20 by omega,
                 show (2 * i) % 2 = 0 by omega, show (2 * i) / 2 = i by omega]
               exact u64_shl1_lo_c _
             · simp only [beq_false_of_ne h1, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte,
                 show (j < 2 * i ∧ j < 20) ↔ (j < 2 * (i + 1) ∧ j < 20) by omega])
         rwa [hCong] at hSep⟩
  have hLoop : ∀ k, k ≤ 10 → ∃ stK, Boot0Steps env (10 * k) st0 stK ∧ stK.mmioLog = st0.mmioLog ∧
      Inv k stK := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨st0, .refl (cfg := bao1xCfg) st0, rfl, by decide, by simp [hPc], rfl, hA0,
        by have hS0' : st0.mach.data.regs.X8 = pBuf := hS0
           unfold cal12OfRf; congr 1; simpa using hS0', ?_⟩
      rwa [← wordRegionV2_congr pBuf 20 bufW (curW 0) (fun j _ => by dsimp only [curW]; simp)]
    | succ m ih =>
      intro hm; obtain ⟨stM, hBM, hLM, hIM⟩ := ih (by omega)
      obtain ⟨stM1, hStepM, hLM1, hIM1⟩ := hStep m stM (by omega) hIM
      exact ⟨stM1, by rw [show 10 * (m + 1) = 10 * m + 10 by omega]; exact hBM.trans hStepM,
             hLM1.trans hLM, hIM1⟩
  obtain ⟨stF, hBF, hLF, _, hPcF, hSpF, _, hCalF, hMemF⟩ := hLoop 10 (by decide)
  refine ⟨stF, curW 10, hBF, hLF, by simpa using hPcF, hSpF, hCalF, hMemF,
    fun ⟨k, hk⟩ => by
      dsimp only [curW]
      simp [show 2 * k < 20 by omega, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega],
    fun ⟨k, hk⟩ => by dsimp only [curW]; simp [show 2 * k + 1 < 20 by omega,
      show (2 * k + 1) / 2 = k by omega]⟩

/-- Generic prologue combinator for functions saving `(s3, s2, s1, s0, ra)` in 5 stack words. -/
theorem enterSave5 {α : Type} {env : MmioEnv 32} {st : MmioState 32}
    (fr : Mem 32 → Prop) {pc0 spF svOff a0V a1V ra : BitVec 32} {svInit : Nat → BitVec 32}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (proj : CryptoRegsV2 → α) (pc1 sp1e : BitVec 32) (c1 : CurveCal12) (out : α)
    (hPc : st.mach.pc = pc64 pc0) (hSp : st.mach.data.regs.get .sp = (spF + svOff) + 20#32)
    (hA0 : st.mach.data.regs.get .a0 = a0V) (hA1 : st.mach.data.regs.get .a1 = a1V)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hVSv : WordNoWrap (spF + svOff) 5)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + svOff) 5 svInit).asSep ⋆ fr)
    (hSp1 : sp1e = spF)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0,
      mkCryptoRegsV2 st.mach.data.regs
        [(.sp, .ptr 0 (spF + svOff) 20#32), (.a0, .val a0V), (.a1, .val a1V), (.ra, .val ra)],
      ⟨.word (spF + svOff) 5 svInit, .empty, .empty, .empty, .empty, .empty⟩⟩).map
      (fun cs => match cs with
        | ⟨pc, regs, ⟨r0, r1, r2, r3, r4, r5⟩⟩ =>
          let w := match r0 with | .word _ _ f => f | _ => svInit
          (pc, (regs.get .sp).eval, cal12OfSym regs, proj regs,
           (w 0, w 1, w 2, w 3, w 4),
           (r0.base, r0.size, match r0 with | .word _ _ _ => true | _ => false),
           r1, r2, r3, r4, r5)) =
      some (pc1, sp1e, c1, out,
            (st.mach.data.regs.X19, st.mach.data.regs.X18, st.mach.data.regs.X9,
             st.mach.data.regs.X8, ra),
            (spF + svOff, 20, true), .empty, .empty, .empty, .empty, .empty)) :
    ∃ (st1 : MmioState 32) (regs1 : CryptoRegsV2) (svW : Nat → BitVec 32),
      CurveAt env st st1 pc1 spF c1 ((CryptoRegionV2.word (spF + svOff) 5 svW).asSep ⋆ fr) ∧
      (∀ r : Reg, st1.mach.data.regs.get r = (regs1.get r).eval) ∧ proj regs1 = out ∧
      svW 0 = st.mach.data.regs.X19 ∧ svW 1 = st.mach.data.regs.X18 ∧
      svW 2 = st.mach.data.regs.X9 ∧ svW 3 = st.mach.data.regs.X8 ∧ svW 4 = ra := by
  obtain ⟨⟨_, regs1, ⟨r0_0, r1_0, r2_0, r3_0, r4_0, r5_0⟩⟩, st1, hB, hL, ⟨hPc1, hR1, hM1⟩, hCk⟩ :=
    cryptoSymTraceV2_checkpoint env tr hChk _ fr st _ _
      ⟨hPc, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨by simp, hSp, rfl⟩
        · exact ⟨by simp, hA0, trivial⟩
        · exact ⟨by simp, hA1, trivial⟩
        · exact ⟨by simp, hRa, trivial⟩,
        cryptoMemV2_mk1_matches hVSv.toValid hMem⟩ hRun
  have hPcE := congrArg Prod.fst hCk
  have hSpE := congrArg (fun x => x.2.1) hCk
  have hCalE := congrArg (fun x => x.2.2.1) hCk
  have hOutE := congrArg (fun x => x.2.2.2.1) hCk
  have hSvE := congrArg (fun x => x.2.2.2.2.1) hCk
  have hMt := congrArg (fun x => x.2.2.2.2.2.1) hCk
  have hr1 := congrArg (fun x => x.2.2.2.2.2.2.1) hCk
  have hr2 := congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk
  have hr3 := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hCk
  have hr4 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hCk
  have hr5 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2) hCk
  dsimp only at hPcE hSpE hCalE hOutE hSvE hMt hr1 hr2 hr3 hr4 hr5
  cases r0_0 with
  | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ =>
    have hBad := congrArg (fun x => x.2.2) hMt; cases hBad
  | word bSv nSv svW =>
    have hb : bSv = spF + svOff := congrArg Prod.fst hMt
    have hn : 4 * nSv = 20 := congrArg (fun x => x.2.1) hMt
    subst bSv; have hn' : nSv = 5 := by omega
    subst hn'; rw [hr1, hr2, hr3, hr4, hr5] at hM1
    exact ⟨st1, regs1, svW, ⟨⟨_, hB⟩, hL, hPc1.trans (congrArg pc64 hPcE),
      ((hR1 .sp).1.trans hSpE).trans hSp1, (cal12_of_agrees hR1).trans hCalE,
      (cryptoMemV2_mk1_unmatch hM1).2⟩, fun r => (hR1 r).1, hOutE,
      congrArg Prod.fst hSvE, congrArg (fun x => x.2.1) hSvE, congrArg (fun x => x.2.2.1) hSvE,
      congrArg (fun x => x.2.2.2.1) hSvE, congrArg (fun x => x.2.2.2.2) hSvE⟩

/-- Generic epilogue + `ret` combinator for `Save5` functions (also returns final `a0`). -/
theorem exitSave5 {env : MmioEnv 32} {st0 s : MmioState 32} (fr : Mem 32 → Prop)
    {M : Mem 32 → Prop} {pcE spF svOff ra : BitVec 32} {svW : Nat → BitVec 32} {c0 : CurveCal12}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (pcRet a0Out : BitVec 32)
    (hRetDec : boot0FetchDecode pcRet = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩))
    (hAl : ra.toNat % 2 = 0) (hVSv : WordNoWrap (spF + svOff) 5)
    (hAt : CurveAt env st0 s pcE spF c0 M)
    (hMF : M = (CryptoRegionV2.word (spF + svOff) 5 svW).asSep ⋆ fr)
    (hSv0 : svW 0 = st0.mach.data.regs.X19) (hSv1 : svW 1 = st0.mach.data.regs.X18)
    (hSv2 : svW 2 = st0.mach.data.regs.X9) (hSv3 : svW 3 = st0.mach.data.regs.X8)
    (hSv4 : svW 4 = ra)
    (hHi : c0.s4 = st0.mach.data.regs.X20 ∧ c0.s5 = st0.mach.data.regs.X21 ∧
           c0.s6 = st0.mach.data.regs.X22 ∧ c0.s7 = st0.mach.data.regs.X23 ∧
           c0.s8 = st0.mach.data.regs.X24 ∧ c0.s9 = st0.mach.data.regs.X25 ∧
           c0.s10 = st0.mach.data.regs.X26 ∧ c0.s11 = st0.mach.data.regs.X27)
    (hSpE : (spF + svOff) + (-svOff) = spF)
    (hRun : (cryptoSymTraceV2 tr ⟨pcE,
      mkCryptoRegsV2 s.mach.data.regs [(.sp, .ptr 0 (spF + svOff) (-svOff))],
      ⟨.word (spF + svOff) 5 svW, .empty, .empty, .empty, .empty, .empty⟩⟩).map
      (fun cs => match cs with
        | ⟨pc, regs, mem⟩ =>
          (mem, pc, (regs.get .sp).eval, (regs.get .ra).eval, (regs.get .a0).eval,
           cal12OfSym regs)) =
      some (⟨.word (spF + svOff) 5 svW, .empty, .empty, .empty, .empty, .empty⟩,
            pcRet, (spF + svOff) + 20#32, svW 4, a0Out,
            { cal12OfRf s.mach.data.regs with
              s0 := svW 3, s1 := svW 2, s2 := svW 1, s3 := svW 0 })) :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st0 st' ∧ st'.mmioLog = st0.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = (spF + svOff) + 20#32 ∧ st'.mach.data.regs.get .a0 = a0Out ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st0.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + svOff) 5 svW).asSep ⋆ fr) := by
  let mE : CryptoMemV2 := ⟨.word (spF + svOff) 5 svW, .empty, .empty, .empty, .empty, .empty⟩
  obtain ⟨⟨_, _, memE⟩, st1, hBE, hLE, ⟨hPc1, hR1, hM1⟩, hCk⟩ :=
    cryptoSymTraceV2_checkpoint env tr hChk _ fr s _ _
      ⟨hAt.2.2.1, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        exact ⟨by simp, hAt.2.2.2.1.trans hSpE.symm, rfl⟩,
        cryptoMemV2_mk1_matches hVSv.toValid (hMF ▸ hAt.2.2.2.2.2)⟩ hRun
  have hMeq : memE = mE := congrArg Prod.fst hCk; subst hMeq
  obtain ⟨st2, hRet, hLRet, hPc2, hR2, hD2⟩ := boot0Step_ret env
    (hPc1.trans (congrArg pc64 (congrArg (fun x => x.2.1) hCk)))
    (((hR1 .ra).1.trans (congrArg (fun x => x.2.2.2.1) hCk)).trans hSv4) hAl hRetDec
  rcases hAt.1 with ⟨k0, hB0⟩; rcases hHi with ⟨h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hCal1 := (cal12_of_agrees hR1).trans (congrArg (fun x => x.2.2.2.2.2) hCk)
  dsimp only at hCal1
  refine ⟨_, st2, hB0.trans (hBE.trans (.step hRet (.refl (cfg := bao1xCfg) st2))),
    by rw [hLRet, hLE, hAt.2.1], hPc2,
    by rw [hR2]; exact (hR1 .sp).1.trans (congrArg (fun x => x.2.2.1) hCk),
    by rw [hR2]; exact (hR1 .a0).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk),
    curveCalleeRegs_of_cal12_eq (by
      rw [hR2, hCal1, hAt.2.2.2.2.1, hSv3, hSv2, hSv1, hSv0, h4, h5, h6, h7, h8, h9, h10, h11]
      rfl),
    by rw [hD2]; exact (cryptoMemV2_mk1_unmatch hM1).2⟩

/-- Generic prologue combinator for `Save6` functions saving `(s4..s0, ra)` in 6 words. -/
theorem enterSave6 {α : Type} {env : MmioEnv 32} {st : MmioState 32}
    (fr : Mem 32 → Prop) {pc0 spF svOff a0V a1V a2V ra : BitVec 32} {svInit : Nat → BitVec 32}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (proj : CryptoRegsV2 → α) (pc1 sp1e : BitVec 32) (c1 : CurveCal12) (out : α)
    (hPc : st.mach.pc = pc64 pc0) (hSp : st.mach.data.regs.get .sp = (spF + svOff) + 24#32)
    (hA0 : st.mach.data.regs.get .a0 = a0V) (hA1 : st.mach.data.regs.get .a1 = a1V)
    (hA2 : st.mach.data.regs.get .a2 = a2V) (hRa : st.mach.data.regs.get .ra = ra)
    (hVSv : WordNoWrap (spF + svOff) 6)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + svOff) 6 svInit).asSep ⋆ fr)
    (hSp1 : sp1e = spF)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0,
      mkCryptoRegsV2 st.mach.data.regs
        [(.sp, .ptr 0 (spF + svOff) 24#32), (.a0, .val a0V), (.a1, .val a1V), (.a2, .val a2V),
         (.ra, .val ra)],
      ⟨.word (spF + svOff) 6 svInit, .empty, .empty, .empty, .empty, .empty⟩⟩).map
      (fun cs => match cs with
        | ⟨pc, regs, ⟨r0, r1, r2, r3, r4, r5⟩⟩ =>
          let w := match r0 with | .word _ _ f => f | _ => svInit
          (pc, (regs.get .sp).eval, cal12OfSym regs, proj regs,
           (w 0, w 1, w 2, w 3, w 4, w 5),
           (r0.base, r0.size, match r0 with | .word _ _ _ => true | _ => false),
           r1, r2, r3, r4, r5)) =
      some (pc1, sp1e, c1, out,
            (st.mach.data.regs.X20, st.mach.data.regs.X19, st.mach.data.regs.X18,
             st.mach.data.regs.X9, st.mach.data.regs.X8, ra),
            (spF + svOff, 24, true), .empty, .empty, .empty, .empty, .empty)) :
    ∃ (st1 : MmioState 32) (regs1 : CryptoRegsV2) (svW : Nat → BitVec 32),
      CurveAt env st st1 pc1 spF c1 ((CryptoRegionV2.word (spF + svOff) 6 svW).asSep ⋆ fr) ∧
      (∀ r : Reg, st1.mach.data.regs.get r = (regs1.get r).eval) ∧ proj regs1 = out ∧
      svW 0 = st.mach.data.regs.X20 ∧ svW 1 = st.mach.data.regs.X19 ∧
      svW 2 = st.mach.data.regs.X18 ∧ svW 3 = st.mach.data.regs.X9 ∧
      svW 4 = st.mach.data.regs.X8 ∧ svW 5 = ra := by
  obtain ⟨⟨_, regs1, ⟨r0_0, r1_0, r2_0, r3_0, r4_0, r5_0⟩⟩, st1, hB, hL, ⟨hPc1, hR1, hM1⟩, hCk⟩ :=
    cryptoSymTraceV2_checkpoint env tr hChk _ fr st _ _
      ⟨hPc, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by simp, hSp, rfl⟩
        · exact ⟨by simp, hA0, trivial⟩
        · exact ⟨by simp, hA1, trivial⟩
        · exact ⟨by simp, hA2, trivial⟩
        · exact ⟨by simp, hRa, trivial⟩,
        cryptoMemV2_mk1_matches hVSv.toValid hMem⟩ hRun
  have hPcE := congrArg Prod.fst hCk
  have hSpE := congrArg (fun x => x.2.1) hCk
  have hCalE := congrArg (fun x => x.2.2.1) hCk
  have hOutE := congrArg (fun x => x.2.2.2.1) hCk
  have hSvE := congrArg (fun x => x.2.2.2.2.1) hCk
  have hMt := congrArg (fun x => x.2.2.2.2.2.1) hCk
  have hr1 := congrArg (fun x => x.2.2.2.2.2.2.1) hCk
  have hr2 := congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk
  have hr3 := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hCk
  have hr4 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hCk
  have hr5 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2) hCk
  dsimp only at hPcE hSpE hCalE hOutE hSvE hMt hr1 hr2 hr3 hr4 hr5
  cases r0_0 with
  | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ =>
    have hBad := congrArg (fun x => x.2.2) hMt; cases hBad
  | word bSv nSv svW =>
    have hb : bSv = spF + svOff := congrArg Prod.fst hMt
    have hn : 4 * nSv = 24 := congrArg (fun x => x.2.1) hMt
    subst bSv; have hn' : nSv = 6 := by omega
    subst hn'; rw [hr1, hr2, hr3, hr4, hr5] at hM1
    exact ⟨st1, regs1, svW, ⟨⟨_, hB⟩, hL, hPc1.trans (congrArg pc64 hPcE),
      ((hR1 .sp).1.trans hSpE).trans hSp1, (cal12_of_agrees hR1).trans hCalE,
      (cryptoMemV2_mk1_unmatch hM1).2⟩, fun r => (hR1 r).1, hOutE,
      congrArg Prod.fst hSvE, congrArg (fun x => x.2.1) hSvE, congrArg (fun x => x.2.2.1) hSvE,
      congrArg (fun x => x.2.2.2.1) hSvE, congrArg (fun x => x.2.2.2.2.1) hSvE,
      congrArg (fun x => x.2.2.2.2.2) hSvE⟩

/-- Generic epilogue + `ret` combinator for `Save6` functions. -/
theorem exitSave6 {env : MmioEnv 32} {st0 s : MmioState 32} (fr : Mem 32 → Prop)
    {M : Mem 32 → Prop} {pcE spF svOff ra : BitVec 32} {svW : Nat → BitVec 32} {c0 : CurveCal12}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (pcRet : BitVec 32)
    (hRetDec : boot0FetchDecode pcRet = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩))
    (hAl : ra.toNat % 2 = 0) (hVSv : WordNoWrap (spF + svOff) 6)
    (hAt : CurveAt env st0 s pcE spF c0 M)
    (hMF : M = (CryptoRegionV2.word (spF + svOff) 6 svW).asSep ⋆ fr)
    (hSv0 : svW 0 = st0.mach.data.regs.X20) (hSv1 : svW 1 = st0.mach.data.regs.X19)
    (hSv2 : svW 2 = st0.mach.data.regs.X18) (hSv3 : svW 3 = st0.mach.data.regs.X9)
    (hSv4 : svW 4 = st0.mach.data.regs.X8) (hSv5 : svW 5 = ra)
    (hHi : c0.s5 = st0.mach.data.regs.X21 ∧ c0.s6 = st0.mach.data.regs.X22 ∧
           c0.s7 = st0.mach.data.regs.X23 ∧ c0.s8 = st0.mach.data.regs.X24 ∧
           c0.s9 = st0.mach.data.regs.X25 ∧ c0.s10 = st0.mach.data.regs.X26 ∧
           c0.s11 = st0.mach.data.regs.X27)
    (hSpE : (spF + svOff) + (-svOff) = spF)
    (hRun : (cryptoSymTraceV2 tr ⟨pcE,
      mkCryptoRegsV2 s.mach.data.regs [(.sp, .ptr 0 (spF + svOff) (-svOff))],
      ⟨.word (spF + svOff) 6 svW, .empty, .empty, .empty, .empty, .empty⟩⟩).map
      (fun cs => match cs with
        | ⟨pc, regs, mem⟩ =>
          (mem, pc, (regs.get .sp).eval, (regs.get .ra).eval, cal12OfSym regs)) =
      some (⟨.word (spF + svOff) 6 svW, .empty, .empty, .empty, .empty, .empty⟩,
            pcRet, (spF + svOff) + 24#32, svW 5,
            { cal12OfRf s.mach.data.regs with
              s0 := svW 4, s1 := svW 3, s2 := svW 2, s3 := svW 1, s4 := svW 0 })) :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st0 st' ∧ st'.mmioLog = st0.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = (spF + svOff) + 24#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st0.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + svOff) 6 svW).asSep ⋆ fr) := by
  let mE : CryptoMemV2 := ⟨.word (spF + svOff) 6 svW, .empty, .empty, .empty, .empty, .empty⟩
  obtain ⟨⟨_, _, memE⟩, st1, hBE, hLE, ⟨hPc1, hR1, hM1⟩, hCk⟩ :=
    cryptoSymTraceV2_checkpoint env tr hChk _ fr s _ _
      ⟨hAt.2.2.1, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        exact ⟨by simp, hAt.2.2.2.1.trans hSpE.symm, rfl⟩,
        cryptoMemV2_mk1_matches hVSv.toValid (hMF ▸ hAt.2.2.2.2.2)⟩ hRun
  have hMeq : memE = mE := congrArg Prod.fst hCk; subst hMeq
  obtain ⟨st2, hRet, hLRet, hPc2, hR2, hD2⟩ := boot0Step_ret env
    (hPc1.trans (congrArg pc64 (congrArg (fun x => x.2.1) hCk)))
    (((hR1 .ra).1.trans (congrArg (fun x => x.2.2.2.1) hCk)).trans hSv5) hAl hRetDec
  rcases hAt.1 with ⟨k0, hB0⟩; rcases hHi with ⟨h5, h6, h7, h8, h9, h10, h11⟩
  have hCal1 := (cal12_of_agrees hR1).trans (congrArg (fun x => x.2.2.2.2) hCk)
  dsimp only at hCal1
  refine ⟨_, st2, hB0.trans (hBE.trans (.step hRet (.refl (cfg := bao1xCfg) st2))),
    by rw [hLRet, hLE, hAt.2.1], hPc2,
    by rw [hR2]; exact (hR1 .sp).1.trans (congrArg (fun x => x.2.2.1) hCk),
    curveCalleeRegs_of_cal12_eq (by
      rw [hR2, hCal1, hAt.2.2.2.2.1, hSv4, hSv3, hSv2, hSv1, hSv0, h5, h6, h7, h8, h9, h10, h11]
      rfl),
    by rw [hD2]; exact (cryptoMemV2_mk1_unmatch hM1).2⟩

/-! ### Modular Tier-1 Contracts & `CurveAt` Step Combinators -/

/-- Callee contracts for `memcpy(40)` (`0x6001_3df4`) and `fe2625::sub_assign` (`0x6000_f556`).
`fe2625::mul`, `fe2625::square_internal`, and `fe2625::reduce` are ALL discharged directly! -/
structure CurveBaseContracts (env : MmioEnv 32) where
  memcpyStack : Nat
  hMemcpyPos  : 0 < memcpyStack
  subStack    : Nat
  hSubPos     : 0 < subStack
  memcpy40 : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pDst pSrc : BitVec 32) (stackW dstInit srcW : Nat → BitVec 32) (ra : BitVec 32),
    st.mach.pc = pc64 0x6001_3df4#32 →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * memcpyStack) →
    st.mach.data.regs.get .a0 = pDst → st.mach.data.regs.get .a1 = pSrc →
    st.mach.data.regs.get .a2 = 40#32 → st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    WordNoWrap spBase memcpyStack → WordNoWrap pDst 10 → WordNoWrap pSrc 10 →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase memcpyStack stackW).asSep ⋆
      (CryptoRegionV2.word pDst 10 dstInit).asSep ⋆
      (CryptoRegionV2.word pSrc 10 srcW).asSep ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' dstW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * memcpyStack) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase memcpyStack stackW').asSep ⋆
        (CryptoRegionV2.word pDst 10 dstW').asSep ⋆
        (CryptoRegionV2.word pSrc 10 srcW).asSep ⋆ frame) ∧
      (∀ i < 10, dstW' i = srcW i)
  subAssign : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pA pB : BitVec 32) (stackW aW bW : Nat → BitVec 32) (ra : BitVec 32),
    st.mach.pc = pc64 PC_FE2625_SUB_ASSIGN →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * subStack) →
    st.mach.data.regs.get .a0 = pA → st.mach.data.regs.get .a1 = pB →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    WordNoWrap spBase subStack → WordNoWrap pA 10 → WordNoWrap pB 10 →
    Fe2625Bnd (2 ^ 27) aW → Fe2625Bnd (2 ^ 27) bW →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase subStack stackW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * subStack) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase subStack stackW').asSep ⋆
        (CryptoRegionV2.word pA 10 outW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      feVal outW % p25519 = feSub (feVal aW) (feVal bW) ∧ Fe2625Bnd (2 ^ 26) outW

/-- Additional Tier-1 contracts for `EdwardsPoint::is_small_order`.
`ProjectivePoint::double` ×3, `fe2625::mul` ×4, and `subtle::black_box` are discharged directly! -/
structure SmallOrderContracts (env : MmioEnv 32) where
  base        : CurveBaseContracts env
  memsetStack : Nat
  hMemsetPos  : 0 < memsetStack
  asProjStack : Nat
  hAsProjPos  : 0 < asProjStack
  asExtStack  : Nat
  hAsExtPos   : 0 < asExtStack
  ctEqStack   : Nat
  hCtEqPos    : 0 < ctEqStack
  memsetZero40 : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pDst : BitVec 32) (stackW dstInit : Nat → BitVec 32) (ra : BitVec 32),
    st.mach.pc = pc64 0x6001_3dfc#32 →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * memsetStack) →
    st.mach.data.regs.get .a0 = pDst → st.mach.data.regs.get .a1 = 0#32 →
    st.mach.data.regs.get .a2 = 40#32 → st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    WordNoWrap spBase memsetStack → WordNoWrap pDst 10 →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase memsetStack stackW).asSep ⋆
      (CryptoRegionV2.word pDst 10 dstInit).asSep ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' dstW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * memsetStack) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase memsetStack stackW').asSep ⋆
        (CryptoRegionV2.word pDst 10 dstW').asSep ⋆ frame) ∧
      (∀ i < 10, dstW' i = 0#32)
  completedAsProj : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut pIn : BitVec 32) (stackW o0 o1 o2 xW yW zW tW : Nat → BitVec 32)
      (ra : BitVec 32),
    st.mach.pc = pc64 0x6001_0db8#32 →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * asProjStack) →
    st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = pIn →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    WordNoWrap spBase asProjStack →
    ProjPointValid pOut → ExtPointValid pIn →
    Fe2625Bnd (2 ^ 27) xW → Fe2625Bnd (2 ^ 27) yW →
    Fe2625Bnd (2 ^ 27) zW → Fe2625Bnd (2 ^ 27) tW →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase asProjStack stackW).asSep ⋆
      ProjPointRegion pOut o0 o1 o2 ⋆ ExtPointRegion pIn xW yW zW tW ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' pxW pyW pzW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * asProjStack) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase asProjStack stackW').asSep ⋆
        ProjPointRegion pOut pxW pyW pzW ⋆ ExtPointRegion pIn xW yW zW tW ⋆ frame) ∧
      feVal pxW % p25519 = feMul (feVal xW) (feVal tW) ∧
      feVal pyW % p25519 = feMul (feVal yW) (feVal zW) ∧
      feVal pzW % p25519 = feMul (feVal zW) (feVal tW) ∧
      Fe2625Bnd (2 ^ 26) pxW ∧ Fe2625Bnd (2 ^ 26) pyW ∧ Fe2625Bnd (2 ^ 26) pzW
  completedAsExt : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut pIn : BitVec 32) (stackW o0 o1 o2 o3 xW yW zW tW : Nat → BitVec 32)
      (ra : BitVec 32),
    st.mach.pc = pc64 0x6001_0f6a#32 →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * asExtStack) →
    st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = pIn →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    WordNoWrap spBase asExtStack →
    ExtPointValid pOut → ExtPointValid pIn →
    Fe2625Bnd (2 ^ 27) xW → Fe2625Bnd (2 ^ 27) yW →
    Fe2625Bnd (2 ^ 27) zW → Fe2625Bnd (2 ^ 27) tW →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase asExtStack stackW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pIn xW yW zW tW ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' exW eyW ezW etW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * asExtStack) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase asExtStack stackW').asSep ⋆
        ExtPointRegion pOut exW eyW ezW etW ⋆ ExtPointRegion pIn xW yW zW tW ⋆ frame) ∧
      feVal exW % p25519 = feMul (feVal xW) (feVal tW) ∧
      feVal eyW % p25519 = feMul (feVal yW) (feVal zW) ∧
      feVal ezW % p25519 = feMul (feVal zW) (feVal tW) ∧
      feVal etW % p25519 = feMul (feVal xW) (feVal yW) ∧
      Fe2625Bnd (2 ^ 26) exW ∧ Fe2625Bnd (2 ^ 26) eyW ∧
      Fe2625Bnd (2 ^ 26) ezW ∧ Fe2625Bnd (2 ^ 26) etW
  feCtEq : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pA pB : BitVec 32) (stackW aW bW : Nat → BitVec 32) (ra : BitVec 32),
    st.mach.pc = pc64 0x6000_f0ac#32 →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * ctEqStack) →
    st.mach.data.regs.get .a0 = pA → st.mach.data.regs.get .a1 = pB →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    WordNoWrap spBase ctEqStack → WordNoWrap pA 10 → WordNoWrap pB 10 →
    Fe2625Bnd (2 ^ 26) aW → Fe2625Bnd (2 ^ 26) bW →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase ctEqStack stackW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * ctEqStack) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase ctEqStack stackW').asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      (st'.mach.data.regs.get .a0 = 0#32 ∨ st'.mach.data.regs.get .a0 = 1#32) ∧
      (st'.mach.data.regs.get .a0 = 1#32 ↔ feVal aW % p25519 = feVal bW % p25519)

theorem sep_rot2 (A B C D : Mem 32 → Prop) : (A ⋆ B) ⋆ C ⋆ D = B ⋆ C ⋆ (A ⋆ D) := by
  simp only [Std.ExtHashMap.sep_assoc]; rw [Std.ExtHashMap.sep_comm A (B ⋆ _)]
  simp only [Std.ExtHashMap.sep_assoc]; rw [Std.ExtHashMap.sep_comm D A]

theorem sep_rot3 (A B C D E : Mem 32 → Prop) :
    (A ⋆ B) ⋆ C ⋆ D ⋆ E = B ⋆ C ⋆ D ⋆ (A ⋆ E) := by
  simp only [Std.ExtHashMap.sep_assoc]; rw [Std.ExtHashMap.sep_comm A (B ⋆ _)]
  simp only [Std.ExtHashMap.sep_assoc]; rw [Std.ExtHashMap.sep_comm E A]

theorem sep_rot4 (A B C D E F : Mem 32 → Prop) :
    (A ⋆ B) ⋆ C ⋆ D ⋆ E ⋆ F = B ⋆ C ⋆ D ⋆ E ⋆ (A ⋆ F) := by
  simp only [Std.ExtHashMap.sep_assoc]; rw [Std.ExtHashMap.sep_comm A (B ⋆ _)]
  simp only [Std.ExtHashMap.sep_assoc]; rw [Std.ExtHashMap.sep_comm F A]

theorem stepMemcpy {env : MmioEnv 32} (cb : CurveBaseContracts env)
    {st0 s : MmioState 32} {spCal pD pS pc0 : BitVec 32} {calWords : Nat}
    {cW dInit sW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : cb.memcpyStack ≤ calWords) (hVC : WordNoWrap spCal calWords)
    (hVD : WordNoWrap pD 10) (hVS : WordNoWrap pS 10)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pD 10 dInit).asSep ⋆ (CryptoRegionV2.word pS 10 sW).asSep ⋆ fr)
    (hA0e : a0e = pD) (hA1e : a1e = pS)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      0x6001_3df4#32 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e, 40#32)) :
    ∃ (s' : MmioState 32) (cW' dW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pD 10 dW').asSep ⋆ (CryptoRegionV2.word pS 10 sW).asSep ⋆ fr) ∧
      (∀ i < 10, dW' i = sW i) := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ 0x6001_3df4#32 _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw cb.hMemcpyPos (calW := cW) hLe hVC
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨_, s2, tW', dW', hB2, hL2, hPc2, hSp2, hC2, hM2, hEq⟩ :=
    cb.memcpy40 s1 ((CryptoRegionV2.word spCal (calWords - cb.memcpyStack) cW).asSep ⋆ fr)
      _ pD pS _ dInit sW raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO))
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVD hVS hM1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - cb.memcpyStack then cW i else tW' (i - (calWords - cb.memcpyStack))
  refine ⟨s2, cW', dW', ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hEq⟩
  rw [← glue_top_stack cW tW' hLe (by have := hVC.2; omega), sep_rot3]; exact hM2

theorem stepSub {env : MmioEnv 32} (cb : CurveBaseContracts env)
    {st0 s : MmioState 32} {spCal pA pB pc0 : BitVec 32} {calWords : Nat}
    {cW aW bW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : cb.subStack ≤ calWords) (hVC : WordNoWrap spCal calWords)
    (hVA : WordNoWrap pA 10) (hVB : WordNoWrap pB 10)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr)
    (hBA : Fe2625Bnd (2 ^ 27) aW) (hBB : Fe2625Bnd (2 ^ 27) bW)
    (hA0e : a0e = pA) (hA1e : a1e = pB)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_FE2625_SUB_ASSIGN (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (cW' outW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pA 10 outW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr) ∧
      feVal outW % p25519 = feSub (feVal aW) (feVal bW) ∧ Fe2625Bnd (2 ^ 26) outW := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ PC_FE2625_SUB_ASSIGN _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw cb.hSubPos (calW := cW) hLe hVC
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨_, s2, tW', outW, hB2, hL2, hPc2, hSp2, hC2, hM2, hMod, hBnd⟩ :=
    cb.subAssign s1 ((CryptoRegionV2.word spCal (calWords - cb.subStack) cW).asSep ⋆ fr)
      _ pA pB _ aW bW raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVA hVB hBA hBB hM1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - cb.subStack then cW i else tW' (i - (calWords - cb.subStack))
  refine ⟨s2, cW', outW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hMod, hBnd⟩
  rw [← glue_top_stack cW tW' hLe (by have := hVC.2; omega), sep_rot3]; exact hM2

theorem stepMul {env : MmioEnv 32}
    {st0 s : MmioState 32} {spCal pO pA pB pc0 : BitVec 32} {calWords : Nat}
    {cW oInit aW bW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e a2e : BitVec 32) (c1 : CurveCal12)
    (hLe : 224 ≤ calWords) (hVC : WordNoWrap spCal calWords)
    (hVO : WordNoWrap pO 10) (hVA : WordNoWrap pA 10)
    (hVB : WordNoWrap pB 10) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pO 10 oInit).asSep ⋆ (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr)
    (hBA : Fe2625Bnd (2 ^ 27) aW) (hBB : Fe2625Bnd (2 ^ 27) bW)
    (hA0e : a0e = pO) (hA1e : a1e = pA) (hA2e : a2e = pB)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      0x6000_f630#32 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e, a2e)) :
    ∃ (s' : MmioState 32) (cW' outW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆ (CryptoRegionV2.word pO 10 outW).asSep ⋆
         (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr) ∧
      feVal outW % p25519 = feMul (feVal aW) (feVal bW) ∧ Fe2625Bnd (2 ^ 26) outW := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ 0x6000_f630#32 _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw (by decide : 0 < 224) (calW := cW) hLe hVC
  have h896 : BitVec.ofNat 32 (4 * 224) = 896#32 := rfl; rw [h896] at hSpT
  rw [hSpEq, sep_rot4] at hM1
  obtain ⟨s2, tW', outW, hB2, hL2, hPc2, hSp2, hC2, hM2, _, hMod, hBnd⟩ :=
    bao1xBoot0_fe2625_mul_mod_p25519 env s1
      ((CryptoRegionV2.word spCal (calWords - 224) cW).asSep ⋆ fr) _ pO pA pB _ oInit aW bW raC
      hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      (((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO)).trans hA2e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT.toValid hVO.toValid hVA.toValid hVB.toValid
      hBA hBB hM1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 224 then cW i else tW' (i - (calWords - 224))
  refine ⟨s2, cW', outW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hMod, hBnd⟩
  rw [← glue_top_stack cW tW' hLe (by have := hVC.2; omega), sep_rot4]; exact hM2


end

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_reduce63_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_reduce63_mod_p25519

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
