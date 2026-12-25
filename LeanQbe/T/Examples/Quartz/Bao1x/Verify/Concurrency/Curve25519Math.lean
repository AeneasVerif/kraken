/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.X25519.Spec

/-! # Curve25519 Arithmetic & SafeGCD `divstep2` Foundations -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum

@[expose] public section

abbrev W32 := BitVec 32

/-! ## Limbs -/

def limbs32Val : List W32 → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * limbs32Val ws

def wordToBytesLE (w : W32) : List UInt8 :=
  [0, 8, 16, 24].map fun k => .ofBitVec (w.extractLsb' k 8)

def bytesToWordLE (b0 b1 b2 b3 : UInt8) : W32 :=
  .ofNat 32 (littleEndian [b0, b1, b2, b3])

theorem wordToBytesLE_littleEndian (w : W32) :
    littleEndian (wordToBytesLE w) = w.toNat := by
  grind [wordToBytesLE, littleEndian]

theorem bytesToWordLE_wordToBytesLE (w : W32) :
    bytesToWordLE (.ofBitVec (w.extractLsb' 0 8)) (.ofBitVec (w.extractLsb' 8 8))
      (.ofBitVec (w.extractLsb' 16 8)) (.ofBitVec (w.extractLsb' 24 8)) = w := by
  grind [bytesToWordLE, littleEndian, BitVec.eq_of_toNat_eq]

def words32ToBytes : List W32 → List UInt8
  | [] => []
  | w :: ws => wordToBytesLE w ++ words32ToBytes ws

theorem littleEndian_append_4 : ∀ (a b : List UInt8), a.length = 4 →
    littleEndian (a ++ b) = littleEndian a + 2 ^ 32 * littleEndian b
  | [_, _, _, _], _, _ => by grind [littleEndian]

theorem littleEndian_words32ToBytes (ws : List W32) :
    littleEndian (words32ToBytes ws) = limbs32Val ws := by
  induction ws with
  | nil => rfl
  | cons _ _ ih =>
    rw [words32ToBytes, limbs32Val, littleEndian_append_4 _ _ rfl,
      wordToBytesLE_littleEndian, ih]

def Canonical (x : Nat) : Prop := x < p25519
def Loose (B x : Nat) : Prop := x < 2 ^ 255 + B

/-! ## Carry-Fold & Split-Product -/

theorem pow256_mod_p25519 : 2 ^ 256 % p25519 = 38 := rfl

theorem fold_256_mod_p25519 (l h : Nat) :
    (l + 2 ^ 256 * h) % p25519 = (l + 38 * h) % p25519 := by
  grind [p25519]

theorem add_fold_overflow_bound (B a b : Nat) :
    Loose B a → Loose B b → 2 ^ 256 ≤ a + b →
    let w := a + b - 2 ^ 256
    w < 2 * B ∧ w + 38 < 2 * B + 38 ∧ (w + 38) % p25519 = (a + b) % p25519 := by
  grind [Loose, p25519]

theorem split_product_exact (x t l m h : Nat) :
    x < 2 ^ 256 → t < 2 ^ 256 →
    l = x * (t % 2 ^ 64) → m = x * (t / 2 ^ 64 % 2 ^ 96) → h = x * (t / 2 ^ 160) →
    l + 2 ^ 64 * m + 2 ^ 160 * h = x * t := by
  intros
  have : t / 2 ^ 64 / 2 ^ 96 = t / 2 ^ 160 := by omega
  grind [Nat.div_add_mod]

/-! ## SafeGCD `divstep2` -/

/-- Single Bernstein-Yang `divstep2` step (`d = 2 * delta`). -/
def divstep2Spec (d f g : Int) : Int × Int × Int :=
  if 0 < d ∧ g % 2 = 1 then (2 - d, g, (g - f) / 2)
  else (d + 2, f, (g + g % 2 * f) / 2)

/-- 2×2 integer transition matrix for `divstep2`. -/
structure DivstepMat where
  u : Int
  v : Int
  q : Int
  r : Int
  deriving Repr, BEq, DecidableEq

namespace DivstepMat

def id : DivstepMat := ⟨1, 0, 0, 1⟩
def det (m : DivstepMat) : Int := m.u * m.r - m.v * m.q
def apply (m : DivstepMat) (f g : Int) : Int × Int := (m.u * f + m.v * g, m.q * f + m.r * g)
def mul (a b : DivstepMat) : DivstepMat :=
  ⟨a.u * b.u + a.v * b.q, a.u * b.v + a.v * b.r,
   a.q * b.u + a.r * b.q, a.q * b.v + a.r * b.r⟩

end DivstepMat

open DivstepMat (det apply mul)

def divstep2MatStep (d _ g : Int) : DivstepMat :=
  if g % 2 = 1 then
    if 0 < d then ⟨0, 2, -1, 1⟩ else ⟨2, 0, 1, 1⟩
  else
    ⟨2, 0, 0, 1⟩

def divstep2Iter : Nat → Int → Int → Int → Int × Int × Int × DivstepMat
  | 0, d, f, g => (d, f, g, .id)
  | k + 1, d, f, g =>
    let (d, f, g, m) := divstep2Iter k d f g
    let (d', f', g') := divstep2Spec d f g
    (d', f', g', (divstep2MatStep d f g).mul m)

def divstep2NegDelta (d f g : Int) : Int × Int × Int :=
  if d < 0 ∧ g % 2 = 1 then (-d - 2, g, (g - f) / 2)
  else (d - 2, f, (g + g % 2 * f) / 2)

theorem divstep2NegDelta_eq (d f g : Int) :
    let (a, b, c) := divstep2NegDelta (-d) f g
    let (x, y, z) := divstep2Spec d f g
    a = -x ∧ b = y ∧ c = z := by
  grind [divstep2NegDelta, divstep2Spec]

theorem divstep2_step_inv {d f g : Int} :
    f % 2 = 1 →
    let (_, a, b) := divstep2Spec d f g
    let m := divstep2MatStep d f g
    a % 2 = 1 ∧ m.det = 2 ∧ m.apply f g = (2 * a, 2 * b) := by
  grind [divstep2Spec, divstep2MatStep, det, apply]

theorem divstep2_iter_invariant (k : Nat) (d f g : Int) (hf : f % 2 = 1) :
    let (_, a, b, m) := divstep2Iter k d f g
    a % 2 = 1 ∧ m.det = 2 ^ k ∧ m.apply f g = (2 ^ k * a, 2 ^ k * b) := by
  induction k with
  | zero => grind [divstep2Iter, DivstepMat.id, det, apply]
  | succ k ih =>
    rcases h : divstep2Iter k d f g with ⟨d', f', g', _⟩
    have := @divstep2_step_inv d' f' g' (h ▸ ih).1
    grind [divstep2Iter, mul, det, apply, Int.pow_succ]

def inv2_590 : Nat :=
  0x276508b2417706156c6c893805ac5242a8c68f3f1d132595a0f99e2375022099

def safeGcdSteps590 : Nat := 590

set_option exponentiation.threshold 600 in
theorem inv2_590_exact : (2 ^ safeGcdSteps590 * inv2_590) % p25519 = 1 := by decide

theorem divstep2_modinv_gen (k i : Nat) (h : (2 ^ k * i) % p25519 = 1)
    {z s : Int} : s = 1 ∨ s = -1 → ∀ {d f g : Int} {m : DivstepMat},
    divstep2Iter k 1 p25519 z = (d, f, g, m) → f = s →
    s * m.v * i * z % p25519 = 1 := by
  intro _ _ _ _ m hi _
  have := hi ▸ divstep2_iter_invariant k 1 p25519 z rfl
  have : (2 ^ k * i : Int) % p25519 = 1 := by exact_mod_cast h
  rw [← Int.add_mul_emod_self_left _ p25519 (s * m.u * i)]
  grind [apply]

theorem divstep2_590_modinv {z s : Int} : s = 1 ∨ s = -1 → ∀ {d f g : Int} {m : DivstepMat},
    divstep2Iter safeGcdSteps590 1 p25519 z = (d, f, g, m) → f = s →
    s * m.v * inv2_590 * z % p25519 = 1 :=
  divstep2_modinv_gen _ _ inv2_590_exact

theorem divstep2_zero_v_eq_zero (k : Nat) (d f : Int) :
    let (_, a, b, m) := divstep2Iter k d f 0
    a = f ∧ b = 0 ∧ m.v = 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rcases h : divstep2Iter k d f 0 with ⟨_, _, _, _⟩
    simp_all [divstep2Iter, divstep2Spec, divstep2MatStep, mul]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
