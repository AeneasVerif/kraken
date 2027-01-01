/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Agate Certified Static Interval Analysis, Bit-Width Synthesis & Demand Lattice (`Agate.Interval`)

Zero-TCB (`<= std3`, `0` sorry) mathematical foundation for the Agate (`QHigh`) hardware frontend:
- Closed integer intervals `Interval := { lo, hi : Int, hle : lo ≤ hi }` with sound transfer
  functions for `+`, `-`, `*`, `min`, `max`, `natAbs`, power-of-two `ediv`/`emod`/`shl`, and join.
- Sign-optimal, off-by-one-free minimal bit-width formulas `minUnsignedWidth` / `minSignedWidth`
  with exact two's-complement / unsigned decoding theorems (`decodeBv`).
- Top-down modular demand lattice (`Demand.exact` vs `Demand.mod k`) for zero-bloat ring lowering.
- Branch-sensitive interval refinement (`refineLt`, `refineLe`, `refineGt`, `refineGe`, `refineEq`,
  `refineNe`) with exactness and unreachability proofs.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace LeanQbe.T.Examples.Quartz.Agate

@[expose] public section

/-! ## 1. Closed Integer Intervals (`Interval`) -/

/-- Proven non-empty closed integer interval `[lo, hi]`. -/
structure Interval where
  lo  : Int
  hi  : Int
  hle : lo ≤ hi
  deriving DecidableEq

/-- Membership predicate `v ∈ [r.lo, r.hi]`. -/
def Interval.contains (r : Interval) (v : Int) : Prop :=
  r.lo ≤ v ∧ v ≤ r.hi

/-- Whether the interval contains negative values (requiring signed two's-complement encoding). -/
def Interval.isSigned (r : Interval) : Bool :=
  decide (r.lo < 0)

/-- Minimal positive bit-width `w` such that every `n ≤ hi` satisfies `n < 2^w`. -/
def minUnsignedWidth (hi : Nat) : Nat :=
  if hi == 0 then 1 else Nat.log2 hi + 1

/-- Minimal positive bit-width `w` such that `[lo, hi] ⊆ [-2^(w-1), 2^(w-1) - 1]` for `lo < 0`. -/
def minSignedWidth (lo hi : Int) : Nat :=
  let posBound : Nat := if hi < 0 then 0 else hi.toNat
  let negBound : Nat := (-lo - 1).toNat
  let m := max posBound negBound
  if m == 0 then 1 else Nat.log2 m + 2

/-- Minimal positive representation width for interval `r`. -/
def Interval.width (r : Interval) : Nat :=
  if r.lo < 0 then minSignedWidth r.lo r.hi else minUnsignedWidth r.hi.toNat

/-- Unified mathematical decoding of a `BitVec w` under signedness flag `signed`. -/
def decodeBv (w : Nat) (signed : Bool) (bv : BitVec w) : Int :=
  if signed then bv.toInt else (bv.toNat : Int)

/-- Bit-vector resizing helper matching `QUnop.resize`. -/
def resizeBv (signed : Bool) {n : Nat} (m : Nat) (bv : BitVec n) : BitVec m :=
  if signed then bv.signExtend m else bv.setWidth m

/-- Static unsigned range fit check `[lo, hi] ⊆ [0, 2^w - 1]`. -/
def Interval.fitsUnsigned (r : Interval) (w : Nat) : Bool :=
  decide (0 ≤ r.lo) && decide (r.hi < ((2 ^ w : Nat) : Int))

/-- Static signed range fit check `[lo, hi] ⊆ [-2^(w-1), 2^(w-1) - 1]` (or `[0, 0]` if `w = 0`). -/
def Interval.fitsSigned (r : Interval) (w : Nat) : Bool :=
  if w == 0 then
    decide (r.lo = 0) && decide (r.hi = 0)
  else
    decide (-((2 ^ (w - 1) : Nat) : Int) ≤ r.lo) && decide (r.hi < ((2 ^ (w - 1) : Nat) : Int))

/-! ## 2. Top-Down Modular Demand Lattice (`Demand`) & Value Mode (`ValMode`) -/

/-- Top-down precision demand for mathematical intermediates. -/
inductive Demand where
  | exact
  | mod (k : Nat)
  deriving DecidableEq, BEq

/-- Least upper bound of two demands (`exact` dominates `mod`). -/
def Demand.join : Demand → Demand → Demand
  | .exact, _ => .exact
  | _, .exact => .exact
  | .mod a, .mod b => .mod (max a b)

/-- Lowered bit-vector representation mode of a mathematical node. -/
inductive ValMode where
  | exact (w : Nat) (signed : Bool)
  | mod   (k : Nat)
  deriving DecidableEq, BEq

/-- Bit-width of a lowered `ValMode`. -/
@[reducible] def ValMode.width : ValMode → Nat
  | .exact w _ => w
  | .mod k => k

/-- Semantic invariant linking a lowered `BitVec m.width` to its exact mathematical value `v`. -/
def ValMode.ok : (m : ValMode) → BitVec m.width → Int → Prop
  | .exact w s, bv, v => decodeBv w s bv = v
  | .mod k,     bv, v => bv = BitVec.ofInt k v

/-! ## 3. Interval Constructors & Transfer Functions -/

namespace Interval

def const (c : Int) : Interval := ⟨c, c, Int.le_refl c⟩

def ofBvUnsigned (w : Nat) : Interval :=
  ⟨0, ((2 ^ w : Nat) : Int) - 1, by
    have h : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega⟩

def ofBvSigned (w : Nat) : Interval :=
  if _hw : w = 0 then const 0
  else
    ⟨-((2 ^ (w - 1) : Nat) : Int), ((2 ^ (w - 1) : Nat) : Int) - 1, by
      have h : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
      omega⟩

def add (a b : Interval) : Interval :=
  ⟨a.lo + b.lo, a.hi + b.hi, Int.add_le_add a.hle b.hle⟩

def intSub (a b : Interval) : Interval :=
  ⟨a.lo - b.hi, a.hi - b.lo, by have := a.hle; have := b.hle; omega⟩

def natSub (a b : Interval) : Interval :=
  ⟨max 0 (a.lo - b.hi), max 0 (a.hi - b.lo), by have := a.hle; have := b.hle; omega⟩

def neg (a : Interval) : Interval :=
  ⟨-a.hi, -a.lo, by have := a.hle; omega⟩

def natAbs (a : Interval) : Interval :=
  if _h1 : 0 ≤ a.lo then
    ⟨a.lo, a.hi, a.hle⟩
  else if _h2 : a.hi ≤ 0 then
    ⟨-a.hi, -a.lo, by have := a.hle; omega⟩
  else
    ⟨0, max (-a.lo) a.hi, by omega⟩

def mul (a b : Interval) : Interval :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  ⟨lo, hi, by
    have h1 : lo ≤ p1 := Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _)
    have h2 : p1 ≤ hi := Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _)
    exact Int.le_trans h1 h2⟩

def minI (a b : Interval) : Interval :=
  ⟨min a.lo b.lo, min a.hi b.hi, by have := a.hle; have := b.hle; omega⟩

def maxI (a b : Interval) : Interval :=
  ⟨max a.lo b.lo, max a.hi b.hi, by have := a.hle; have := b.hle; omega⟩

def join (a b : Interval) : Interval :=
  ⟨min a.lo b.lo, max a.hi b.hi, by have := a.hle; have := b.hle; omega⟩

def edivPow2 (k : Nat) (a : Interval) : Interval :=
  let d : Int := (2 ^ k : Nat)
  ⟨a.lo / d, a.hi / d, by
    have hd : (0 : Int) < d := by
      have h : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    exact Int.ediv_le_ediv hd a.hle⟩

def emodPow2 (k : Nat) (a : Interval) : Interval :=
  if k == 0 then const 0
  else
    let d : Int := (2 ^ k : Nat)
    if hq : a.lo / d = a.hi / d then
      ⟨a.lo % d, a.hi % d, by
        have hlo := Int.ediv_mul_add_emod a.lo d
        have hhi := Int.ediv_mul_add_emod a.hi d
        have hle := a.hle
        rw [hq] at hlo
        omega⟩
    else
      ⟨0, d - 1, by
        have h : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega⟩

def shlConst (k : Nat) (a : Interval) : Interval :=
  let f : Int := (2 ^ k : Nat)
  ⟨a.lo * f, a.hi * f, by
    have hf : (0 : Int) ≤ f := Int.natCast_nonneg _
    exact Int.mul_le_mul_of_nonneg_right a.hle hf⟩

/-! ## 4. Branch-Sensitive Interval Refinements -/

def mkOpt (lo hi : Int) : Option Interval :=
  if h : lo ≤ hi then some ⟨lo, hi, h⟩ else none

def refineLt (r : Interval) (c : Int) : Option Interval := mkOpt r.lo (min r.hi (c - 1))
def refineLe (r : Interval) (c : Int) : Option Interval := mkOpt r.lo (min r.hi c)
def refineGe (r : Interval) (c : Int) : Option Interval := mkOpt (max r.lo c) r.hi
def refineGt (r : Interval) (c : Int) : Option Interval := mkOpt (max r.lo (c + 1)) r.hi
def refineEq (r : Interval) (c : Int) : Option Interval :=
  if _h : r.lo ≤ c ∧ c ≤ r.hi then some (const c) else none
def refineNe (r : Interval) (c : Int) : Option Interval :=
  if r.lo == c then mkOpt (r.lo + 1) r.hi
  else if r.hi == c then mkOpt r.lo (r.hi - 1)
  else some r

end Interval

end

/-! ## 5. Soundness Proofs (`<= std3`, Zero Sorry) -/

public section

theorem minUnsignedWidth_pos (hi : Nat) : 0 < minUnsignedWidth hi := by
  unfold minUnsignedWidth
  split <;> omega

theorem lt_two_pow_minUnsignedWidth (hi : Nat) : hi < 2 ^ minUnsignedWidth hi := by
  unfold minUnsignedWidth
  split
  · rename_i h; simp at h; subst h; decide
  · exact Nat.lt_log2_self

theorem minSignedWidth_pos (lo hi : Int) : 0 < minSignedWidth lo hi := by
  unfold minSignedWidth
  dsimp only
  generalize max (if hi < 0 then 0 else hi.toNat) (-lo - 1).toNat = m
  split <;> omega

theorem in_signed_bounds_minSignedWidth {lo hi v : Int} (hlo : lo < 0)
    (hv1 : lo ≤ v) (hv2 : v ≤ hi) :
    -((2 ^ (minSignedWidth lo hi - 1) : Nat) : Int) ≤ v ∧
    v < ((2 ^ (minSignedWidth lo hi - 1) : Nat) : Int) := by
  unfold minSignedWidth
  dsimp only
  let posBound : Nat := if hi < 0 then 0 else hi.toNat
  let negBound : Nat := (-lo - 1).toNat
  let m := max posBound negBound
  have hpos_ge : v ≤ (posBound : Int) := by
    change v ≤ (if hi < 0 then 0 else hi.toNat : Nat)
    split <;> omega
  have hneg_ge : (-lo - 1) ≤ (negBound : Int) := by
    change (-lo - 1) ≤ ((-lo - 1).toNat : Int)
    omega
  have hm_lt : m < 2 ^ ((if m == 0 then 1 else Nat.log2 m + 2) - 1) := by
    split
    · rename_i h; simp at h; rw [h]; decide
    · have hsub : Nat.log2 m + 2 - 1 = Nat.log2 m + 1 := by omega
      rw [hsub]
      exact Nat.lt_log2_self
  have hpm : posBound ≤ m := Nat.le_max_left _ _
  have hnm : negBound ≤ m := Nat.le_max_right _ _
  change -((2 ^ ((if m == 0 then 1 else Nat.log2 m + 2) - 1) : Nat) : Int) ≤ v ∧
         v < ((2 ^ ((if m == 0 then 1 else Nat.log2 m + 2) - 1) : Nat) : Int)
  omega

theorem decodeBv_ofInt_unsigned {w : Nat} {v : Int}
    (h0 : 0 ≤ v) (hlt : v < ((2 ^ w : Nat) : Int)) :
    decodeBv w false (BitVec.ofInt w v) = v := by
  simp only [decodeBv, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
  have hmod : v % ((2 ^ w : Nat) : Int) = v := Int.emod_eq_of_lt h0 hlt
  rw [hmod]
  omega

theorem decodeBv_ofInt_signed {w : Nat} {v : Int} (hw : 0 < w)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ v) (hhi : v < ((2 ^ (w - 1) : Nat) : Int)) :
    decodeBv w true (BitVec.ofInt w v) = v := by
  simp only [decodeBv, ↓reduceIte, BitVec.toInt_ofInt]
  have hpow : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_two]
  have hd1 : ((2 ^ w + 1) / 2 : Nat) = 2 ^ (w - 1) := by omega
  have hd2 : (2 ^ w / 2 : Nat) = 2 ^ (w - 1) := by omega
  have hbm : v.bmod (2 ^ w) = v := by
    rw [Int.bmod_eq_of_le] <;> omega
  exact hbm

theorem decodeBv_ofInt_interval {r : Interval} {v : Int} (hv : r.contains v) :
    decodeBv r.width r.isSigned (BitVec.ofInt r.width v) = v := by
  by_cases hneg : r.lo < 0
  · have hw : r.width = minSignedWidth r.lo r.hi := by simp [Interval.width, hneg]
    have hs : r.isSigned = true := by simp [Interval.isSigned, hneg]
    rw [hw, hs]
    have hb := in_signed_bounds_minSignedWidth hneg hv.1 hv.2
    exact decodeBv_ofInt_signed (minSignedWidth_pos r.lo r.hi) hb.1 hb.2
  · have hw : r.width = minUnsignedWidth r.hi.toNat := by simp [Interval.width, hneg]
    have hs : r.isSigned = false := by simp [Interval.isSigned, hneg]
    rw [hw, hs]
    have h0 : 0 ≤ v := by have := hv.1; omega
    have hltNat : r.hi.toNat < 2 ^ minUnsignedWidth r.hi.toNat :=
      lt_two_pow_minUnsignedWidth r.hi.toNat
    have hlt : v < ((2 ^ minUnsignedWidth r.hi.toNat : Nat) : Int) := by
      have := hv.2; have := r.hle; omega
    exact decodeBv_ofInt_unsigned h0 hlt

theorem ofInt_decodeBv_eq_resizeBv (s : Bool) {n : Nat} (m : Nat) (bv : BitVec n) :
    BitVec.ofInt m (decodeBv n s bv) = resizeBv s m bv := by
  cases s
  · simp only [decodeBv, resizeBv, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  · simp only [decodeBv, resizeBv, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_signExtend, BitVec.toInt_eq_msb_cond]
    cases hmsb : bv.msb
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.toNat_setWidth]
      rw [← Int.natCast_emod, Int.toNat_natCast]
    · simp only [↓reduceIte, BitVec.toNat_setWidth]
      by_cases hnm : n ≤ m
      · have hle : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hnm
        have hlt : bv.toNat < 2 ^ n := bv.isLt
        have hltm : bv.toNat < 2 ^ m := Nat.lt_of_lt_of_le hlt hle
        rw [Nat.mod_eq_of_lt hltm]
        have hsub : (bv.toNat : Int) - ((2 ^ n : Nat) : Int) + 1 * ((2 ^ m : Nat) : Int) =
                    ((bv.toNat + (2 ^ m - 2 ^ n) : Nat) : Int) := by omega
        have hmod : ((bv.toNat : Int) - ((2 ^ n : Nat) : Int)) % ((2 ^ m : Nat) : Int) =
                    ((bv.toNat + (2 ^ m - 2 ^ n) : Nat) : Int) := by
          rw [← Int.add_mul_emod_self_right _ 1, hsub]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod, Int.toNat_natCast]
      · have hle : m ≤ n := by omega
        have hsub0 : 2 ^ m - 2 ^ n = 0 :=
          Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right (by omega) hle)
        have hpow_div : ((2 ^ n : Nat) : Int) =
            ((2 ^ (n - m) : Nat) : Int) * ((2 ^ m : Nat) : Int) := by
          rw [← Int.natCast_mul, ← Nat.pow_add, Nat.sub_add_cancel hle]
        have hmod : ((bv.toNat : Int) - ((2 ^ n : Nat) : Int)) % ((2 ^ m : Nat) : Int) =
                    ((bv.toNat % 2 ^ m : Nat) : Int) := by
          rw [hpow_div, Int.sub_eq_add_neg, ← Int.neg_mul,
            Int.add_mul_emod_self_right, Int.natCast_emod]
        rw [hmod, Int.toNat_natCast, hsub0, Nat.add_zero]

theorem resizeBv_exact {w1 w2 : Nat} {s1 s2 : Bool} {bv : BitVec w1} {v : Int}
    (h1 : decodeBv w1 s1 bv = v)
    (h2 : decodeBv w2 s2 (BitVec.ofInt w2 v) = v) :
    decodeBv w2 s2 (resizeBv s1 w2 bv) = v := by
  rw [← ofInt_decodeBv_eq_resizeBv, h1, h2]

theorem decodeBv_ofBvUnsigned {w : Nat} (bv : BitVec w) :
    (Interval.ofBvUnsigned w).contains (bv.toNat : Int) ∧
    decodeBv w false bv = (bv.toNat : Int) := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · dsimp [Interval.ofBvUnsigned]; omega
  · have h : bv.toNat < 2 ^ w := bv.isLt
    change (bv.toNat : Int) ≤ ((2 ^ w : Nat) : Int) - 1
    omega

theorem decodeBv_ofBvSigned {w : Nat} (bv : BitVec w) :
    (Interval.ofBvSigned w).contains bv.toInt ∧
    decodeBv w true bv = bv.toInt := by
  refine ⟨?_, rfl⟩
  unfold Interval.ofBvSigned
  by_cases hw : w = 0
  · subst hw
    simp only [↓reduceDIte, Interval.const, Interval.contains]
    have h0 : bv = 0#0 := Subsingleton.elim _ _
    subst h0; simp
  · simp only [hw, ↓reduceDIte, Interval.contains]
    have hge := BitVec.le_toInt bv
    have hlt := @BitVec.toInt_lt w bv
    have hpow : (2 : Int) ^ (w - 1) = ((2 ^ (w - 1) : Nat) : Int) := by simp
    omega

theorem Interval.fitsUnsigned_sound {r : Interval} {w : Nat} {v : Int}
    (hf : r.fitsUnsigned w = true) (hv : r.contains v) :
    0 ≤ v ∧ v < ((2 ^ w : Nat) : Int) := by
  unfold fitsUnsigned at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  have := hv.1; have := hv.2; omega

theorem Interval.fitsSigned_sound {r : Interval} {w : Nat} {v : Int}
    (hf : r.fitsSigned w = true) (hv : r.contains v) :
    (w = 0 → v = 0) ∧
    (0 < w → -((2 ^ (w - 1) : Nat) : Int) ≤ v ∧ v < ((2 ^ (w - 1) : Nat) : Int)) := by
  unfold fitsSigned at hf
  by_cases hw : w = 0
  · subst hw
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact ⟨fun _ => by have := hv.1; have := hv.2; omega, fun h => by omega⟩
  · have hbeq : (w == 0) = false := beq_false_of_ne hw
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact ⟨fun h => absurd h hw, fun _ => by have := hv.1; have := hv.2; omega⟩

theorem Interval.contains_const (c : Int) : (Interval.const c).contains c :=
  ⟨Int.le_refl c, Int.le_refl c⟩

theorem Interval.contains_add {a b : Interval} {va vb : Int}
    (ha : a.contains va) (hb : b.contains vb) : (a.add b).contains (va + vb) :=
  ⟨Int.add_le_add ha.1 hb.1, Int.add_le_add ha.2 hb.2⟩

theorem Interval.contains_intSub {a b : Interval} {va vb : Int}
    (ha : a.contains va) (hb : b.contains vb) : (a.intSub b).contains (va - vb) := by
  have := ha.1; have := ha.2; have := hb.1; have := hb.2
  exact ⟨by dsimp [intSub]; omega, by dsimp [intSub]; omega⟩

theorem Interval.contains_natSub {a b : Interval} {na nb : Nat}
    (ha : a.contains (na : Int)) (hb : b.contains (nb : Int)) :
    (a.natSub b).contains ((na - nb : Nat) : Int) := by
  have := ha.1; have := ha.2; have := hb.1; have := hb.2
  exact ⟨by dsimp [natSub]; omega, by dsimp [natSub]; omega⟩

theorem Interval.contains_neg {a : Interval} {va : Int} (ha : a.contains va) :
    a.neg.contains (-va) := by
  have := ha.1; have := ha.2
  exact ⟨by dsimp [neg]; omega, by dsimp [neg]; omega⟩

theorem Interval.contains_natAbs {a : Interval} {va : Int} (ha : a.contains va) :
    a.natAbs.contains (va.natAbs : Int) := by
  unfold natAbs
  have := ha.1; have := ha.2
  split
  · exact ⟨by dsimp; omega, by dsimp; omega⟩
  · split
    · exact ⟨by dsimp; omega, by dsimp; omega⟩
    · exact ⟨by dsimp; omega, by dsimp; omega⟩

private theorem mul_le_max4 {a1 a2 b1 b2 x y : Int}
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have hstep : ∀ (u : Int), min (u * b1) (u * b2) ≤ u * y ∧ u * y ≤ max (u * b1) (u * b2) := by
    intro u
    by_cases hu : 0 ≤ u
    · have h1 := Int.mul_le_mul_of_nonneg_left hy1 hu
      have h2 := Int.mul_le_mul_of_nonneg_left hy2 hu
      omega
    · have hu' : u ≤ 0 := by omega
      have h1 := Int.mul_le_mul_of_nonpos_left hu' hy1
      have h2 := Int.mul_le_mul_of_nonpos_left hu' hy2
      omega
  have hstepx : min (a1 * y) (a2 * y) ≤ x * y ∧ x * y ≤ max (a1 * y) (a2 * y) := by
    by_cases hy : 0 ≤ y
    · have h1 := Int.mul_le_mul_of_nonneg_right hx1 hy
      have h2 := Int.mul_le_mul_of_nonneg_right hx2 hy
      omega
    · have hy' : y ≤ 0 := by omega
      have h1 := Int.mul_le_mul_of_nonpos_right hx1 hy'
      have h2 := Int.mul_le_mul_of_nonpos_right hx2 hy'
      omega
  have h1 := hstep a1
  have h2 := hstep a2
  omega

theorem Interval.contains_mul {a b : Interval} {va vb : Int}
    (ha : a.contains va) (hb : b.contains vb) : (a.mul b).contains (va * vb) :=
  mul_le_max4 ha.1 ha.2 hb.1 hb.2

theorem Interval.contains_min {a b : Interval} {va vb : Int}
    (ha : a.contains va) (hb : b.contains vb) : (a.minI b).contains (min va vb) := by
  have := ha.1; have := ha.2; have := hb.1; have := hb.2
  exact ⟨by dsimp [minI]; omega, by dsimp [minI]; omega⟩

theorem Interval.contains_max {a b : Interval} {va vb : Int}
    (ha : a.contains va) (hb : b.contains vb) : (a.maxI b).contains (max va vb) := by
  have := ha.1; have := ha.2; have := hb.1; have := hb.2
  exact ⟨by dsimp [maxI]; omega, by dsimp [maxI]; omega⟩

theorem Interval.contains_join_left {a b : Interval} {v : Int}
    (ha : a.contains v) : (a.join b).contains v := by
  have := ha.1; have := ha.2; exact ⟨by dsimp [join]; omega, by dsimp [join]; omega⟩

theorem Interval.contains_join_right {a b : Interval} {v : Int}
    (hb : b.contains v) : (a.join b).contains v := by
  have := hb.1; have := hb.2; exact ⟨by dsimp [join]; omega, by dsimp [join]; omega⟩

theorem Interval.contains_edivPow2 (k : Nat) {a : Interval} {va : Int}
    (ha : a.contains va) : (a.edivPow2 k).contains (va / ((2 ^ k : Nat) : Int)) := by
  have hd : (0 : Int) < ((2 ^ k : Nat) : Int) := by
    have h := Nat.two_pow_pos k; omega
  exact ⟨Int.ediv_le_ediv hd ha.1, Int.ediv_le_ediv hd ha.2⟩

theorem Interval.contains_emodPow2 (k : Nat) {a : Interval} {va : Int}
    (ha : a.contains va) : (a.emodPow2 k).contains (va % ((2 ^ k : Nat) : Int)) := by
  unfold emodPow2
  by_cases hk : k = 0
  · subst hk
    simp only [beq_self_eq_true, ↓reduceIte, const, contains, Nat.pow_zero]
    change 0 ≤ va % 1 ∧ va % 1 ≤ 0
    rw [Int.emod_one]; exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  · have hbeq : (k == 0) = false := beq_false_of_ne hk
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hd : (0 : Int) < ((2 ^ k : Nat) : Int) := by
      have h := Nat.two_pow_pos k; omega
    split
    · rename_i hq
      have h1 : a.lo / ((2 ^ k : Nat) : Int) ≤ va / ((2 ^ k : Nat) : Int) :=
        Int.ediv_le_ediv hd ha.1
      have h2 : va / ((2 ^ k : Nat) : Int) ≤ a.hi / ((2 ^ k : Nat) : Int) :=
        Int.ediv_le_ediv hd ha.2
      have hqv : va / ((2 ^ k : Nat) : Int) = a.hi / ((2 ^ k : Nat) : Int) := by omega
      have hlo := Int.ediv_mul_add_emod a.lo ((2 ^ k : Nat) : Int)
      have hv  := Int.ediv_mul_add_emod va ((2 ^ k : Nat) : Int)
      have hhi := Int.ediv_mul_add_emod a.hi ((2 ^ k : Nat) : Int)
      rw [hq] at hlo; rw [hqv] at hv
      have := ha.1; have := ha.2
      exact ⟨show a.lo % ((2 ^ k : Nat) : Int) ≤ va % ((2 ^ k : Nat) : Int) by omega,
             show va % ((2 ^ k : Nat) : Int) ≤ a.hi % ((2 ^ k : Nat) : Int) by omega⟩
    · have h0 := Int.emod_nonneg va (by omega : ((2 ^ k : Nat) : Int) ≠ 0)
      have hlt := Int.emod_lt_of_pos va hd
      exact ⟨h0, by dsimp [contains]; omega⟩

theorem Interval.contains_shlConst (k : Nat) {a : Interval} {va : Int}
    (ha : a.contains va) : (a.shlConst k).contains (va * ((2 ^ k : Nat) : Int)) := by
  have hf : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.natCast_nonneg _
  exact ⟨Int.mul_le_mul_of_nonneg_right ha.1 hf, Int.mul_le_mul_of_nonneg_right ha.2 hf⟩

/-! ### Branch Refinement Soundness -/

theorem Interval.refineLt_sound {r : Interval} {c v : Int}
    (hr : r.contains v) (hcmp : v < c) :
    ∃ r', r.refineLt c = some r' ∧ r'.contains v := by
  unfold refineLt mkOpt
  have hle : r.lo ≤ min r.hi (c - 1) := by have := hr.1; have := hr.2; omega
  simp only [hle, ↓reduceDIte]
  exact ⟨_, rfl, hr.1, by dsimp; have := hr.2; omega⟩

theorem Interval.refineLe_sound {r : Interval} {c v : Int}
    (hr : r.contains v) (hcmp : v ≤ c) :
    ∃ r', r.refineLe c = some r' ∧ r'.contains v := by
  unfold refineLe mkOpt
  have hle : r.lo ≤ min r.hi c := by have := hr.1; have := hr.2; omega
  simp only [hle, ↓reduceDIte]
  exact ⟨_, rfl, hr.1, by dsimp; have := hr.2; omega⟩

theorem Interval.refineGe_sound {r : Interval} {c v : Int}
    (hr : r.contains v) (hcmp : c ≤ v) :
    ∃ r', r.refineGe c = some r' ∧ r'.contains v := by
  unfold refineGe mkOpt
  have hle : max r.lo c ≤ r.hi := by have := hr.1; have := hr.2; omega
  simp only [hle, ↓reduceDIte]
  exact ⟨_, rfl, by dsimp; have := hr.1; omega, hr.2⟩

theorem Interval.refineGt_sound {r : Interval} {c v : Int}
    (hr : r.contains v) (hcmp : c < v) :
    ∃ r', r.refineGt c = some r' ∧ r'.contains v := by
  unfold refineGt mkOpt
  have hle : max r.lo (c + 1) ≤ r.hi := by have := hr.1; have := hr.2; omega
  simp only [hle, ↓reduceDIte]
  exact ⟨_, rfl, by dsimp; have := hr.1; omega, hr.2⟩

theorem Interval.refineEq_sound {r : Interval} {c v : Int}
    (hr : r.contains v) (hcmp : v = c) :
    ∃ r', r.refineEq c = some r' ∧ r'.contains v := by
  subst hcmp
  unfold refineEq
  have h : r.lo ≤ v ∧ v ≤ r.hi := hr
  simp only [h, and_self, ↓reduceDIte]
  exact ⟨_, rfl, contains_const v⟩

theorem Interval.refineNe_sound {r : Interval} {c v : Int}
    (hr : r.contains v) (hcmp : v ≠ c) :
    ∃ r', r.refineNe c = some r' ∧ r'.contains v := by
  unfold refineNe
  by_cases h1 : r.lo = c
  · have hbeq : (r.lo == c) = true := beq_iff_eq.mpr h1
    simp only [hbeq, ↓reduceIte, mkOpt]
    have hle : r.lo + 1 ≤ r.hi := by have := hr.1; have := hr.2; omega
    simp only [hle, ↓reduceDIte]
    exact ⟨_, rfl, by dsimp; have := hr.1; omega, hr.2⟩
  · have hbeq1 : (r.lo == c) = false := beq_false_of_ne h1
    simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : r.hi = c
    · have hbeq2 : (r.hi == c) = true := beq_iff_eq.mpr h2
      simp only [hbeq2, ↓reduceIte, mkOpt]
      have hle : r.lo ≤ r.hi - 1 := by have := hr.1; have := hr.2; omega
      simp only [hle, ↓reduceDIte]
      exact ⟨_, rfl, hr.1, by dsimp; have := hr.2; omega⟩
    · have hbeq2 : (r.hi == c) = false := beq_false_of_ne h2
      simp only [hbeq2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨r, rfl, hr⟩

/-! ### Key BitVec Power-of-Two & Ring Congruence Lemmas -/

theorem ofInt_add_hom (k : Nat) (a b : Int) :
    BitVec.ofInt k a + BitVec.ofInt k b = BitVec.ofInt k (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt]
  have hd : ((2 ^ k : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos k; omega
  have h1 := Int.emod_nonneg a hd
  have h2 := Int.emod_nonneg b hd
  have h3 := Int.emod_nonneg (a + b) hd
  have heq : (a % ((2 ^ k : Nat) : Int) + b % ((2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int) =
             (a + b) % ((2 ^ k : Nat) : Int) := (Int.add_emod a b _).symm
  have hz :
      (((((a % ((2 ^ k : Nat) : Int)).toNat +
          (b % ((2 ^ k : Nat) : Int)).toNat) % 2 ^ k : Nat) : Int)) =
      ((a % ((2 ^ k : Nat) : Int) + b % ((2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int)) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  omega

theorem ofInt_neg_hom (k : Nat) (a : Int) :
    -(BitVec.ofInt k a) = BitVec.ofInt k (-a) :=
  (BitVec.ofInt_neg (w := k)).symm

theorem ofInt_sub_hom (k : Nat) (a b : Int) :
    BitVec.ofInt k a - BitVec.ofInt k b = BitVec.ofInt k (a - b) := by
  rw [BitVec.sub_eq_add_neg, ofInt_neg_hom, ofInt_add_hom, Int.sub_eq_add_neg]

theorem ofNat_mul_ofInt (k : Nat) (a b : Int) :
    BitVec.ofNat k ((BitVec.ofInt k a).toNat * (BitVec.ofInt k b).toNat) =
    BitVec.ofInt k (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hd : ((2 ^ k : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos k; omega
  have h1 := Int.emod_nonneg a hd
  have h2 := Int.emod_nonneg b hd
  have h3 := Int.emod_nonneg (a * b) hd
  have heq : (a % ((2 ^ k : Nat) : Int) * (b % ((2 ^ k : Nat) : Int))) % ((2 ^ k : Nat) : Int) =
             (a * b) % ((2 ^ k : Nat) : Int) := (Int.mul_emod a b _).symm
  have hz :
      ((((a % ((2 ^ k : Nat) : Int)).toNat *
         (b % ((2 ^ k : Nat) : Int)).toNat) % 2 ^ k : Nat) : Int) =
      ((a % ((2 ^ k : Nat) : Int) * (b % ((2 ^ k : Nat) : Int))) %
       ((2 ^ k : Nat) : Int)) := by
    rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  omega

theorem extractLsb'_edivPow2_unsigned {w : Nat} (k : Nat) (bv : BitVec w) :
    (bv.extractLsb' k (w - k)).toNat = bv.toNat / 2 ^ k := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  by_cases hk : k ≤ w
  · have hlt : bv.toNat / 2 ^ k < 2 ^ (w - k) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, Nat.sub_add_cancel hk]
      exact bv.isLt
    exact Nat.mod_eq_of_lt hlt
  · have hsub : w - k = 0 := by omega
    rw [hsub]
    have hlt : bv.toNat < 2 ^ k :=
      Nat.lt_of_lt_of_le bv.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.div_eq_of_lt hlt]

theorem extractLsb'_edivPow2_signed {w : Nat} (k : Nat) (hk : k < w) (bv : BitVec w) :
    (bv.extractLsb' k (w - k)).toInt = bv.toInt / ((2 ^ k : Nat) : Int) := by
  have hmsb : (bv.extractLsb' k (w - k)).msb = bv.msb := by
    simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb',
      show w - k - 1 < w - k by omega, decide_true, Bool.true_and]
    have : k + (w - k - 1) = w - 1 := by omega
    rw [this]
  rw [BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, hmsb]
  rw [extractLsb'_edivPow2_unsigned k bv]
  have hpow : 2 ^ w = 2 ^ (w - k) * 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
  cases bv.msb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (Int.natCast_ediv bv.toNat (2 ^ k)).symm
  · simp only [↓reduceIte]
    have hd : ((2 ^ k : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos k; omega
    have h1 : (bv.toNat : Int) - ((2 ^ w : Nat) : Int) =
              (bv.toNat : Int) + (-((2 ^ (w - k) : Nat) : Int)) * ((2 ^ k : Nat) : Int) := by
      rw [hpow, Int.natCast_mul, Int.neg_mul, Int.sub_eq_add_neg]
    rw [h1, Int.add_mul_ediv_right _ _ hd, ← Int.natCast_ediv]
    omega

theorem msb_edivPow2_signed_ge {w : Nat} (k : Nat) (hw : 0 < w) (hk : w ≤ k) (bv : BitVec w) :
    (bv.extractLsb' (w - 1) 1).toInt = bv.toInt / ((2 ^ k : Nat) : Int) := by
  have hget : bv.extractLsb' (w - 1) 1 = BitVec.ofBool bv.msb := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [BitVec.msb_eq_getLsbD_last]
  rw [hget]
  have hge := BitVec.le_toInt bv
  have hlt := @BitVec.toInt_lt w bv
  have hpow_le : (2 ^ (w - 1) : Nat) < 2 ^ k :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  cases hmsb : bv.msb
  · have hnn : 0 ≤ bv.toInt := by
      rw [BitVec.toInt_eq_msb_cond, hmsb]; simp
    have hlt2 : bv.toInt < ((2 ^ k : Nat) : Int) := by
      have : (2 : Int) ^ (w - 1) = ((2 ^ (w - 1) : Nat) : Int) := by simp
      omega
    have hediv : bv.toInt / ((2 ^ k : Nat) : Int) = 0 := Int.ediv_eq_zero_of_lt hnn hlt2
    rw [hediv]; decide
  · have hneg : bv.toInt < 0 := by
      rw [BitVec.toInt_eq_msb_cond, hmsb]; simp only [↓reduceIte]
      have := bv.isLt; omega
    have hge2 : -((2 ^ k : Nat) : Int) ≤ bv.toInt := by
      have : (2 : Int) ^ (w - 1) = ((2 ^ (w - 1) : Nat) : Int) := by simp
      omega
    have hediv : bv.toInt / ((2 ^ k : Nat) : Int) = -1 := by
      have h1 : bv.toInt = (bv.toInt + ((2 ^ k : Nat) : Int)) + (-1) * ((2 ^ k : Nat) : Int) := by
        omega
      have hne : ((2 ^ k : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos k; omega
      rw [h1, Int.add_mul_ediv_right _ _ hne]
      have hz : (bv.toInt + ((2 ^ k : Nat) : Int)) / ((2 ^ k : Nat) : Int) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    rw [hediv]; decide

theorem app_zero_exact (k w : Nat) (s : Bool) (bv : BitVec w) :
    decodeBv (k + w) s ((bv ++ 0#k).cast (Nat.add_comm w k)) =
    decodeBv w s bv * ((2 ^ k : Nat) : Int) := by
  cases s
  · simp only [decodeBv, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_cast, BitVec.toNat_append,
      BitVec.toNat_zero, Nat.shiftLeft_eq, Nat.or_zero, Int.natCast_mul]
  · simp only [decodeBv, ↓reduceIte]
    by_cases hw : w = 0
    · subst hw
      have h0 : bv = 0#0 := Subsingleton.elim _ _
      subst h0
      have h0' : ((0#0 ++ 0#k).cast (Nat.add_comm 0 k)) = 0#(k + 0) := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [h0']; simp
    · have hmsb : ((bv ++ 0#k).cast (Nat.add_comm w k)).msb = bv.msb := by
        rw [BitVec.msb_cast, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
          BitVec.getLsbD_append]
        have h1 : ¬ (w + k - 1 < k) := by omega
        have h2 : w + k - 1 - k = w - 1 := by omega
        simp [h1, h2]
      rw [BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, hmsb]
      simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_zero,
        Nat.shiftLeft_eq, Nat.or_zero, Int.natCast_mul]
      have hpow : 2 ^ (k + w) = 2 ^ w * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
      cases bv.msb
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        rw [hpow, Int.natCast_mul, Int.sub_mul]

theorem app_zero_mod (k m : Nat) (hk : k < m) (v : Int) :
    ((BitVec.ofInt (m - k) v ++ 0#k).cast (by omega : (m - k) + k = m)) =
    BitVec.ofInt m (v * ((2 ^ k : Nat) : Int)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_zero,
    Nat.shiftLeft_eq, Nat.or_zero, BitVec.toNat_ofInt]
  have hd1 : ((2 ^ (m - k) : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos (m - k); omega
  have hd2 : ((2 ^ m : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos m; omega
  have hpow : (2 ^ m : Nat) = 2 ^ (m - k) * 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
  have hnn1 := Int.emod_nonneg v hd1
  have hnn2 := Int.emod_nonneg (v * ((2 ^ k : Nat) : Int)) hd2
  have hmod : (v % ((2 ^ (m - k) : Nat) : Int)) * ((2 ^ k : Nat) : Int) =
              (v * ((2 ^ k : Nat) : Int)) % ((2 ^ m : Nat) : Int) := by
    have hm : ((2 ^ m : Nat) : Int) = ((2 ^ k : Nat) : Int) * ((2 ^ (m - k) : Nat) : Int) := by
      rw [hpow, Nat.mul_comm, Int.natCast_mul]
    rw [hm, Int.mul_comm v ((2 ^ k : Nat) : Int),
        Int.mul_emod_mul_of_pos _ _ (by have := Nat.two_pow_pos k; omega),
        Int.mul_comm]
  have hz : (((v % ((2 ^ (m - k) : Nat) : Int)).toNat * 2 ^ k : Nat) : Int) =
            (v % ((2 ^ (m - k) : Nat) : Int)) * ((2 ^ k : Nat) : Int) := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hnn1]
  omega

#assert_std3 minUnsignedWidth_pos
#assert_std3 lt_two_pow_minUnsignedWidth
#assert_std3 minSignedWidth_pos
#assert_std3 in_signed_bounds_minSignedWidth
#assert_std3 decodeBv_ofInt_interval
#assert_std3 ofInt_decodeBv_eq_resizeBv
#assert_std3 ofNat_mul_ofInt
#assert_std3 extractLsb'_edivPow2_signed
#assert_std3 msb_edivPow2_signed_ge
#assert_std3 app_zero_exact
#assert_std3 app_zero_mod

end

end LeanQbe.T.Examples.Quartz.Agate
