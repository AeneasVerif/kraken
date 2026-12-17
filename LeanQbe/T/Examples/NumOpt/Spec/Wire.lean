/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.BwenDuality
public import LeanQbe.T.Examples.NumOpt.Interval.Float64Rat

/-!
# `NumOpt.Spec.Wire`: `BWN1` Wire Decoders & Unified Tier-1 + Tier-2 Weak Duality

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) specification matching `bwen_checker.h` verbatim:
1. `BWN1` wire format decoders (`decodeProbWords`, `decodeCertWords`, `decodeOutHdr`) mapping
   flat little-endian `List (BitVec 64)` buffers into exact rational optimization problems
   (`UnifiedProb`), certificate inputs (`CertInput`), and 64-byte certified headers (`OutHdr`).
2. Unified Tier-1 (`BWEN`) + Tier-2 (`ELITIST`, `GROUP_SGL`) objective (`UnifiedProb.unifiedObj`),
   box feasibility (`UnifiedProb.BoxFeas`), per-coordinate / infimal-convolution conjugate bounds,
   and master weak-duality + `1`-strong-concavity dual-sphere theorem (`UnifiedProb.weak_duality`,
   `UnifiedProb.dual_gap_sphere`).
3. Direct Tier-1 specialization `UnifiedProb.toBwenProblem` connecting `UnifiedProb` to
   `BwenDuality.BwenProblem` and `BwenProblem.universal_dual_sphere`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open LeanQbe.T

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem nat_add_lt_of_lt_sub {a b c : Nat} (h : b < c - a) : a + b < c := by
  by_cases hac : a ≤ c
  · have h2 := Nat.add_lt_add_left h a
    rwa [Nat.add_sub_of_le hac] at h2
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hac))] at h
    exact absurd h (Nat.not_lt_zero b)

private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem r_zero_div (a : Rat) : (0 : Rat) / a = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem r_add_le_right {a b : Rat} (h : a ≤ b) (c : Rat) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem r_add_le_left {a b : Rat} (h : a ≤ b) (c : Rat) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (r_add_le_right h1 c) (r_add_le_left h2 b)

private theorem r_add_lt_right {a b : Rat} (h : a < b) (c : Rat) : a + c < b + c :=
  Rat.add_lt_add_right.mpr h

private theorem r_sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have := r_add_le_right h (-a)
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this

private theorem r_sub_nonpos_of_le {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have := r_add_le_right h (-b)
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this

private theorem r_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ b - a) : a ≤ b := by
  have := r_add_le_right h a
  rwa [Rat.zero_add, r_sub_add_cancel] at this

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_le_add_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a ≤ c + b := by
  have := r_add_le_right h b; rwa [r_sub_add_cancel] at this

private theorem r_le_add_of_nn_right {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have := r_add_le_left hb a; rwa [Rat.add_zero] at this

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem r_neg_nonneg {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have := Rat.neg_le_neg h; rwa [Rat.neg_zero] at this

private theorem r_not_le_of_lt {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h

private theorem r_lt_of_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)

private theorem r_half_two : (2 : Rat) * (1 / 2) = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel 2 (by decide)]

private theorem r_two_eq : (2 : Rat) = 1 + 1 := by
  change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
  rw [← Rat.natCast_add]

private theorem r_div_two_mul_two (a : Rat) : a / 2 * 2 = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.mul_one]

private theorem r_two_mul_half (a : Rat) : a / 2 + a / 2 = a := by
  have h1 : a / 2 + a / 2 = (1 + 1) * (a / 2) := by rw [Rat.add_mul, Rat.one_mul]
  rw [h1, ← r_two_eq, Rat.mul_comm, r_div_two_mul_two]

private theorem r_sq_sub_expand (a b : Rat) :
    (a - b) * (a - b) = a * a + ((-2) * (a * b) + b * b) := by
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a, r_two_eq, Rat.neg_add,
    Rat.add_mul, Rat.neg_mul, Rat.one_mul]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl

/-! ## 1. `BWN1` Wire Constants & Layout Helpers (`bwen_checker.h:21-149`) -/

@[expose] public def bwenWireMagic : BitVec 64 := 0x314E5742#64
@[expose] public def bwenWireVersion : BitVec 64 := 1#64
@[expose] public def bwenWireHdrBytes : Nat := 64
@[expose] public def bwenOutHdrBytes : Nat := 64

@[expose] public def bwenKindBwen : Nat := 0
@[expose] public def bwenKindElitist : Nat := 1
@[expose] public def bwenKindGroupSgl : Nat := 2

@[expose] public def bwenErrOk : BitVec 64 := 0#64
@[expose] public def bwenErrBadProb : BitVec 64 := 1#64
@[expose] public def bwenErrPrimalInfeas : BitVec 64 := 2#64
@[expose] public def bwenErrPrimalNonfin : BitVec 64 := 3#64
@[expose] public def bwenErrDualInfeas : BitVec 64 := 4#64
@[expose] public def bwenErrDualNonfin : BitVec 64 := 5#64
@[expose] public def bwenErrGapAboveTol : BitVec 64 := 6#64
@[expose] public def bwenErrBadBuf : BitVec 64 := 7#64

/-- Round `x` up to the next multiple of `8` (matching `bwen_align8` at `bwen_checker.h:102`). -/
@[expose] public def bwenAlign8 (x : Nat) : Nat := ((x + 7) / 8) * 8

/-- Exact `BWN1` byte length for `(n, p, ng)` (`0` on invalid dimensions), matching
`bwen_prob_bytes_size` at `bwen_checker.h:131-149`. -/
@[expose] public def bwenProbBytesSize (n p ng : Nat) : Nat :=
  if n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || ng > p then 0
  else
    let base := bwenWireHdrBytes + n * p * 8 + n * 8 + p * 40
    if ng > 0 then
      base + bwenAlign8 ((ng + 1) * 4) + bwenAlign8 (ng * 4) + ng * 8
    else base

/-- Exact little-endian `u32` extraction from a 64-bit word list starting at word offset `w0`. -/
@[expose] public def getU32Word (ws : List (BitVec 64)) (w0 idx : Nat) : Nat :=
  let w := ws.getD (w0 + idx / 2) 0#64
  if idx % 2 == 0 then w.toNat % 2 ^ 32 else w.toNat / 2 ^ 32

/-- Decode a `binary64` lower bound word: `-Inf ↦ some none`, finite `↦ some (some val)`,
`+Inf`/NaN `↦ none` (rejected by `bwen_validate_prob`). -/
@[expose] public def decodeLoBound (b : BitVec 64) : Option (Option Rat) :=
  if f64IsFinite b then some (some (f64ValRat b))
  else if b == 0xFFF0000000000000#64 then some none
  else none

/-- Decode a `binary64` upper bound word: `+Inf ↦ some none`, finite `↦ some (some val)`,
`-Inf`/NaN `↦ none` (rejected by `bwen_validate_prob`). -/
@[expose] public def decodeHiBound (b : BitVec 64) : Option (Option Rat) :=
  if f64IsFinite b then some (some (f64ValRat b))
  else if b == 0x7FF0000000000000#64 then some none
  else none

/-- Order check `lo ≤ hi` on extended rational bounds (`none` on `lo` = `-∞`, `hi` = `+∞`). -/
@[expose] public def optBoundLe (lo hi : Option Rat) : Bool :=
  match lo, hi with
  | some l, some h => decide (l ≤ h)
  | _, _ => true

/-- Lower-bound satisfaction `lo ≤ z` (`none` = `-∞` always holds). -/
@[expose] public def loSat (lo : Option Rat) (z : Rat) : Prop :=
  match lo with
  | none => True
  | some l => l ≤ z

/-- Upper-bound satisfaction `z ≤ hi` (`none` = `+∞` always holds). -/
@[expose] public def hiSat (hi : Option Rat) (z : Rat) : Prop :=
  match hi with
  | none => True
  | some h => z ≤ h

/-! ## 2. Unified Tier-1 + Tier-2 Problem Record (`UnifiedProb`) -/

/-- Block regularizer kind matching `BWEN_KIND_*` (`bwen_checker.h:27-29`). -/
public inductive BlockKind
  | bwen
  | elitist
  | groupSgl
  deriving DecidableEq, Repr, Inhabited

@[expose] public def decodeBlockKind (k : Nat) : Option BlockKind :=
  match k with
  | 0 => some .bwen
  | 1 => some .elitist
  | 2 => some .groupSgl
  | _ => none

/-- Sum of `f j` over indices `j : Fin p` with `g0 ≤ j.val < g1`. -/
@[expose] public def rangeSum {p : Nat} (g0 g1 : Nat) (f : Fin p → Rat) : Rat :=
  finSum fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then f j else 0

/-- Slice `v : RVec p` onto `Fin (g1 - g0)` starting at `g0`. -/
@[expose] public def sliceVec {p : Nat} (g0 g1 : Nat) (hg1 : g1 ≤ p) (v : RVec p) :
    RVec (g1 - g0) :=
  fun t => v ⟨g0 + t.val,
    Nat.lt_of_lt_of_le (Nat.add_comm g0 t.val ▸ Nat.add_lt_of_lt_sub t.isLt) hg1⟩

/-- Unified Tier-1 (`BWEN`) + Tier-2 (`ELITIST`, `GROUP_SGL`) rational convex optimization problem
decoded from a validated `BWN1` wire payload. -/
public structure UnifiedProb where
  n : Nat
  p : Nat
  ng : Nat
  hn : 1 ≤ n ∧ n ≤ bwenMaxDim
  hp : 1 ≤ p ∧ p ≤ bwenMaxDim
  hng : ng ≤ p
  X : Fin n → Fin p → Rat
  y : RVec n
  lamPos : RVec p
  lamNeg : RVec p
  rho : RVec p
  lo : Fin p → Option Rat
  hi : Fin p → Option Rat
  hlamPos : ∀ j, 0 ≤ lamPos j
  hlamNeg : ∀ j, 0 ≤ lamNeg j
  hrho : ∀ j, 0 ≤ rho j
  hbox : ∀ j, optBoundLe (lo j) (hi j) = true
  gPtr : Fin ((if ng == 0 then 1 else ng) + 1) → Nat
  gKind : Fin (if ng == 0 then 1 else ng) → BlockKind
  gWeight : Fin (if ng == 0 then 1 else ng) → Rat
  hgPtr0 : gPtr ⟨0, Nat.zero_lt_succ _⟩ = 0
  hgPtrLast : gPtr ⟨if ng == 0 then 1 else ng, Nat.lt_succ_self _⟩ = p
  hgPtrMono : ∀ g : Fin (if ng == 0 then 1 else ng), gPtr g.castSucc < gPtr g.succ
  hgWeight : ∀ g : Fin (if ng == 0 then 1 else ng), 0 ≤ gWeight g

namespace UnifiedProb

public abbrev effNg (P : UnifiedProb) : Nat :=
  if P.ng == 0 then 1 else P.ng

@[expose] public def g0 (P : UnifiedProb) (g : Fin P.effNg) : Nat := P.gPtr g.castSucc
@[expose] public def g1 (P : UnifiedProb) (g : Fin P.effNg) : Nat := P.gPtr g.succ

@[expose] public def col (P : UnifiedProb) (j : Fin P.p) : RVec P.n := fun i => P.X i j
@[expose] public def matVec (P : UnifiedProb) (β : RVec P.p) : RVec P.n :=
  fun i => finSum fun j => P.X i j * β j
@[expose] public def res (P : UnifiedProb) (β : RVec P.p) : RVec P.n := vecSub P.y (P.matVec β)
@[expose] public def xtVec (P : UnifiedProb) (θ : RVec P.n) (j : Fin P.p) : Rat := dot (P.col j) θ

/-- Box feasibility on possibly infinite bounds `[lo j, hi j]`. -/
@[expose] public def BoxFeas (P : UnifiedProb) (β : RVec P.p) : Prop :=
  ∀ j : Fin P.p, loSat (P.lo j) (β j) ∧ hiSat (P.hi j) (β j)

/-- Per-coordinate asymmetric Elastic Net penalty `λ⁺ z⁺ + λ⁻ z⁻ + (ρ/2) z²`. -/
@[expose] public def penCoord (P : UnifiedProb) (j : Fin P.p) (z : Rat) : Rat :=
  P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z + (P.rho j / 2) * ratSq z

/-- Block penalty `Ω_g(β_g)` using a nonneg upper bound `s_g ≥ ‖β_g‖₂` for `GROUP_SGL` blocks
(zero `Real.sqrt` needed!). -/
@[expose] public def blockPen (P : UnifiedProb) (g : Fin P.effNg) (β : RVec P.p) (s : Rat) : Rat :=
  let base := rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j))
  match P.gKind g with
  | .bwen => base
  | .elitist => base + (P.gWeight g / 2) * ratSq (rangeSum (P.g0 g) (P.g1 g) (fun j => (β j).abs))
  | .groupSgl => base + P.gWeight g * s

/-- Valid Euclidean norm upper bounds `s_g ≥ ‖β_g‖₂` for each block `g`. -/
@[expose] public def NormBounds (P : UnifiedProb) (β : RVec P.p) (s : Fin P.effNg → Rat) : Prop :=
  ∀ g : Fin P.effNg, 0 ≤ s g ∧ rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) ≤ ratSq (s g)

/-- Unified primal objective `P(β; s) = ½ ‖y - X β‖₂² + ∑_g Ω_g(β_g; s_g)`. -/
@[expose] public def unifiedObj (P : UnifiedProb) (β : RVec P.p) (s : Fin P.effNg → Rat) : Rat :=
  (1 / 2) * normSq (P.res β) + finSum (fun g : Fin P.effNg => P.blockPen g β (s g))

/-- Semantic block conjugate upper-bound predicate: `C_g ≥ Ω_g^*(v_g)` over all box-feasible `β`. -/
@[expose] public def BlockConjBound (P : UnifiedProb) (g : Fin P.effNg) (v : RVec P.p)
    (C_g : Rat) : Prop :=
  ∀ (β : RVec P.p) (s_g : Rat), P.BoxFeas β → 0 ≤ s_g →
    rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) ≤ ratSq s_g →
    rangeSum (P.g0 g) (P.g1 g) (fun j => v j * β j) ≤ P.blockPen g β s_g + C_g

end UnifiedProb

/-! ## 3. Partition, Slice, & Conjugate Fenchel Inequalities (`<= std3`) -/

public section

theorem rangeSum_congr {p g0 g1 : Nat} {f h : Fin p → Rat}
    (heq : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → f j = h j) :
    rangeSum g0 g1 f = rangeSum g0 g1 h :=
  finSum_congr fun j => by
    by_cases hr : g0 ≤ j.val ∧ j.val < g1
    · simp only [hr]; exact heq j hr.1 hr.2
    · simp [hr]

theorem rangeSum_add {p g0 g1 : Nat} (f h : Fin p → Rat) :
    rangeSum g0 g1 (fun j => f j + h j) = rangeSum g0 g1 f + rangeSum g0 g1 h := by
  unfold rangeSum; rw [← finSum_add]
  refine finSum_congr fun j => ?_
  by_cases hr : g0 ≤ j.val ∧ j.val < g1
  · simp [hr]
  · simp [hr, Rat.add_zero]

theorem rangeSum_le {p g0 g1 : Nat} {f h : Fin p → Rat}
    (hle : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → f j ≤ h j) :
    rangeSum g0 g1 f ≤ rangeSum g0 g1 h :=
  finSum_le fun j => by
    by_cases hr : g0 ≤ j.val ∧ j.val < g1
    · simp only [hr]; exact hle j hr.1 hr.2
    · simp [hr]

theorem rangeSum_nonneg {p g0 g1 : Nat} {f : Fin p → Rat}
    (hnn : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → 0 ≤ f j) :
    0 ≤ rangeSum g0 g1 f :=
  finSum_nonneg fun j => by
    by_cases hr : g0 ≤ j.val ∧ j.val < g1
    · simp only [hr]; exact hnn j hr.1 hr.2
    · simp [hr]

theorem rangeSum_full {p : Nat} (f : Fin p → Rat) : rangeSum 0 p f = finSum f :=
  finSum_congr fun j => by simp [Nat.zero_le, j.isLt]

/-- Exact slice bijection connecting `rangeSum g0 g1` to `finSum` on `Fin (g1 - g0)`. -/
public theorem finSum_slice_eq_rangeSum {p g0 g1 : Nat} (hg0 : g0 ≤ g1) (hg1 : g1 ≤ p)
    (f : Fin p → Rat) :
    finSum (fun t : Fin (g1 - g0) =>
      f ⟨g0 + t.val,
        Nat.lt_of_lt_of_le (Nat.add_comm g0 t.val ▸ Nat.add_lt_of_lt_sub t.isLt) hg1⟩) =
      rangeSum g0 g1 f := by
  have _ := hg0
  have h1 : finSum (fun t : Fin (g1 - g0) =>
        f ⟨g0 + t.val,
          Nat.lt_of_lt_of_le (Nat.add_comm g0 t.val ▸ Nat.add_lt_of_lt_sub t.isLt) hg1⟩) =
      finSum (fun t : Fin (g1 - g0) =>
        finSum (fun j : Fin p => if j.val = g0 + t.val then f j else 0)) := by
    refine finSum_congr fun t => ?_
    let j0 : Fin p := ⟨g0 + t.val, Nat.lt_of_lt_of_le (nat_add_lt_of_lt_sub t.isLt) hg1⟩
    have hite := finSum_ite_eq j0 (f j0)
    rw [← hite]; refine finSum_congr fun j => ?_
    by_cases he : j = j0
    · subst he; simp [j0]
    · have hne : j.val ≠ g0 + t.val := fun hv => he (Fin.ext hv)
      simp [he, hne]
  rw [h1, finSum_swap]; unfold rangeSum
  refine finSum_congr fun j => ?_
  by_cases hr : g0 ≤ j.val ∧ j.val < g1
  · rw [ite_eq_left hr]
    let t0 : Fin (g1 - g0) := ⟨j.val - g0, Nat.sub_lt_sub_right hr.1 hr.2⟩
    refine (finSum_congr fun t => ?_).trans (finSum_ite_eq t0 (f j))
    by_cases ht : t = t0
    · rw [ht, ite_eq_left (Nat.add_sub_of_le hr.1).symm, ite_eq_left rfl]
    · have hne : j.val ≠ g0 + t.val := fun hv =>
        ht (Fin.ext ((Nat.add_sub_cancel_left g0 t.val).symm.trans (congrArg (· - g0) hv.symm)))
      rw [ite_eq_right hne, ite_eq_right ht]
  · rw [ite_eq_right hr]
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun t => by
      have hne : j.val ≠ g0 + t.val := fun hv =>
        hr ⟨hv ▸ Nat.le_add_right g0 t.val, hv ▸ nat_add_lt_of_lt_sub t.isLt⟩
      simp [hne]), finSum_zero]

private theorem partition_unique_block :
    ∀ (m : Nat) (ptr : Fin (m + 1) → Nat),
      (∀ g : Fin m, ptr g.castSucc < ptr g.succ) →
      ∀ x : Nat, ptr ⟨0, Nat.zero_lt_succ m⟩ ≤ x → x < ptr ⟨m, Nat.lt_succ_self m⟩ →
        ∃ g : Fin m, ptr g.castSucc ≤ x ∧ x < ptr g.succ ∧
          ∀ g' : Fin m, (ptr g'.castSucc ≤ x ∧ x < ptr g'.succ) → g' = g
  | 0, _, _, _, h0, h1 => absurd (Nat.lt_of_le_of_lt h0 h1) (Nat.lt_irrefl _)
  | m + 1, ptr, hmono, x, h0, h1 => by
    have hle_chain : ∀ a b : Fin (m + 2), a.val ≤ b.val → ptr a ≤ ptr b :=
      fun _ _ hab => fin_mono_of_adj ptr (fun g => Nat.le_of_lt (hmono g)) hab
    let mFin : Fin (m + 2) := ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
    by_cases hlast : ptr mFin ≤ x
    · refine ⟨⟨m, Nat.lt_succ_self m⟩, hlast, h1, fun g' hg' => ?_⟩
      apply Fin.ext; dsimp only
      by_cases heq : g'.val = m
      · exact heq
      · exfalso
        have hlt := g'.isLt
        have hle : g'.succ.val ≤ m := by
          simp only [Fin.val_succ]
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) heq)
        have hp := hle_chain g'.succ mFin hle
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans hp hlast) hg'.2)
    · have ih := partition_unique_block m (fun i => ptr i.castSucc)
        (fun g => hmono g.castSucc) x h0 (Nat.lt_of_not_ge hlast)
      rcases ih with ⟨g, hg1, hg2, huniq⟩
      refine ⟨g.castSucc, hg1, hg2, fun g' hg' => ?_⟩
      by_cases hgm : g'.val < m
      · have h := huniq ⟨g'.val, hgm⟩ hg'
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · have hlt := g'.isLt
        have heq : g' = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.le_of_not_lt hgm))
        subst heq; exfalso; exact hlast hg'.1

/-- Partition sum identity: summing `rangeSum` over contiguous disjoint blocks recovers `finSum`. -/
public theorem finSum_rangeSum_partition {p m : Nat} (ptr : Fin (m + 1) → Nat)
    (h0 : ptr ⟨0, Nat.zero_lt_succ m⟩ = 0) (hp : ptr ⟨m, Nat.lt_succ_self m⟩ = p)
    (hmono : ∀ g : Fin m, ptr g.castSucc < ptr g.succ) (f : Fin p → Rat) :
    finSum (fun g : Fin m => rangeSum (ptr g.castSucc) (ptr g.succ) f) = finSum f := by
  unfold rangeSum; rw [finSum_swap]
  refine finSum_congr fun j => ?_
  have ⟨g0, hg1, hg2, huniq⟩ := partition_unique_block m ptr hmono j.val
    (by rw [h0]; exact Nat.zero_le _) (by rw [hp]; exact j.isLt)
  refine (finSum_congr fun g => ?_).trans (finSum_ite_eq g0 (f j))
  by_cases hg : g = g0
  · rw [hg, ite_eq_left ⟨hg1, hg2⟩, ite_eq_left rfl]
  · have hnot : ¬(ptr g.castSucc ≤ j.val ∧ j.val < ptr g.succ) := fun h => hg (huniq g h)
    rw [ite_eq_right hnot, ite_eq_right hg]

/-- Monotonicity of `P.gPtr`: `P.g1 g ≤ P.p` for every block `g`. -/
public theorem UnifiedProb.g1_le_p (P : UnifiedProb) (g : Fin P.effNg) : P.g1 g ≤ P.p := by
  have h := fin_mono_of_adj P.gPtr (fun k => Nat.le_of_lt (P.hgPtrMono k))
    (a := g.succ) (b := ⟨P.effNg, Nat.lt_succ_self _⟩)
    (by simp only [Fin.val_succ]; exact Nat.succ_le_of_lt g.isLt)
  rwa [P.hgPtrLast] at h

/-! ### Exact Fenchel Conjugate Lemmas Matching `bwen_checker.h:220-682` -/

/-- **1D Half-Line Conjugate Upper Bound (`bwen_half_conj_hi`, `bwen_checker.h:220-264`):**
For `0 ≤ a ≤ x`, `hiSat b x`, `0 ≤ rho`, `c ≤ bar_c`:
- If `b = some 0`: `c * x - (rho/2) x² ≤ 0`.
- If `rho = 0`:
  - `b = none`, `bar_c ≤ 0`: `≤ bar_c * a` (and `0` when `a = 0`).
  - `b = some bVal`, `0 ≤ bar_c`: `≤ bar_c * bVal`.
  - `b = some bVal`, `bar_c ≤ 0`: `≤ bar_c * a`.
- If `0 < rho`:
  - `bar_c ≤ rho * a`: `≤ bar_c * a - (rho/2) a²`.
  - `b = some bVal` and `rho * bVal ≤ bar_c`: `≤ bar_c * bVal - (rho/2) bVal²`.
  - Always (interior or boundary!): `≤ bar_c² / (2 * rho)`. -/
public theorem halfConj_fenchel_ineq_quad {c bar_c rho x : Rat} (hrho : 0 < rho)
    (hc : c ≤ bar_c) (hx : 0 ≤ x) :
    c * x - (rho / 2) * ratSq x ≤ ratSq bar_c / (2 * rho) := by
  have hsq := ratSq_nonneg (rho * x - bar_c)
  have h2rho : 0 < 2 * rho := rat_mul_pos (by decide : (0 : Rat) < 2) hrho
  have hdiv := rat_div_nonneg hsq h2rho
  have h2rho_ne : 2 * rho ≠ 0 := fun hz => r_not_le_of_lt h2rho (hz ▸ Rat.le_refl)
  have halg : ratSq (rho * x - bar_c) / (2 * rho) =
      (rho / 2) * ratSq x + ratSq bar_c / (2 * rho) - bar_c * x := by
    unfold ratSq
    rw [r_sq_sub_expand, Rat.div_def, Rat.add_mul, Rat.add_mul, ← Rat.div_def, ← Rat.div_def,
      ← Rat.div_def]
    have ht1 : rho * x * (rho * x) / (2 * rho) = rho / 2 * (x * x) := by
      rw [show rho * x * (rho * x) = rho / 2 * (x * x) * (2 * rho) by
        rw [show rho / 2 * (x * x) * (2 * rho) = (rho / 2 * 2) * (rho * x * x) by ac_rfl,
          r_div_two_mul_two]; ac_rfl,
        Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ h2rho_ne, Rat.mul_one]
    have ht2 : (-2) * (rho * x * bar_c) / (2 * rho) = -(bar_c * x) := by
      rw [Rat.neg_mul, show -(2 * (rho * x * bar_c)) = -(bar_c * x) * (2 * rho) by
        rw [Rat.neg_mul]; congr 1; ac_rfl,
        Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ h2rho_ne, Rat.mul_one]
    rw [ht1, ht2, Rat.sub_eq_add_neg]; ac_rfl
  rw [halg] at hdiv
  have hbar : bar_c * x - (rho / 2) * ratSq x ≤ ratSq bar_c / (2 * rho) := by
    have hle := r_le_of_sub_nonneg hdiv
    have hsub := r_add_le_right hle (-(rho / 2 * ratSq x))
    rw [← Rat.sub_eq_add_neg,
      show rho / 2 * ratSq x + ratSq bar_c / (2 * rho) + -(rho / 2 * ratSq x) =
        (rho / 2 * ratSq x + -(rho / 2 * ratSq x)) + ratSq bar_c / (2 * rho) by ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add] at hsub
    exact hsub
  have hm := Rat.mul_le_mul_of_nonneg_right hc hx
  exact Rat.le_trans (r_sub_le hm Rat.le_refl) hbar

public theorem halfConj_fenchel_ineq_lo {c bar_c rho a x : Rat} (hrho : 0 ≤ rho)
    (hc : c ≤ bar_c) (ha : 0 ≤ a) (hax : a ≤ x) (hslope : bar_c ≤ rho * a) :
    c * x - (rho / 2) * ratSq x ≤ bar_c * a - (rho / 2) * ratSq a := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_trans ha hax)
  have h2 := Rat.mul_le_mul_of_nonneg_right (r_sub_nonpos_of_le hslope) (r_sub_nonneg_of_le hax)
  rw [Rat.zero_mul] at h2
  have h3 := Rat.mul_nonneg (rat_div_nonneg hrho (by decide : (0 : Rat) < 2)) (ratSq_nonneg (x - a))
  have halg : (bar_c * x - (rho / 2) * ratSq x) - (bar_c * a - (rho / 2) * ratSq a) =
      (bar_c - rho * a) * (x - a) - (rho / 2) * ratSq (x - a) := by
    unfold ratSq
    rw [r_sq_sub_expand, r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_add, Rat.mul_add,
      show rho / 2 * ((-2) * (x * a)) = -(rho * a * x) by
        rw [Rat.neg_mul, Rat.mul_neg,
          show rho / 2 * (2 * (x * a)) = (rho / 2 * 2) * (a * x) by ac_rfl,
          r_div_two_mul_two, Rat.mul_assoc]]
    have hha : rho * a * a - rho / 2 * (a * a) = rho / 2 * (a * a) := by
      rw [Rat.mul_assoc rho a a,
        show rho * (a * a) = rho / 2 * (a * a) + rho / 2 * (a * a) by
          rw [← Rat.add_mul, r_two_mul_half],
        Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    rw [show bar_c * x - bar_c * a - (rho * a * x - rho * a * a) -
          (rho / 2 * (x * x) + (-(rho * a * x) + rho / 2 * (a * a))) =
        (bar_c * x - rho / 2 * (x * x)) - bar_c * a +
          ((-(rho * a * x) + rho * a * x) + (rho * a * a - rho / 2 * (a * a))) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl,
      Rat.neg_add_cancel, Rat.zero_add, hha]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  have hnp : (bar_c * x - (rho / 2) * ratSq x) - (bar_c * a - (rho / 2) * ratSq a) ≤ 0 := by
    rw [halg]
    have hsub := r_sub_le h2 h3
    rwa [r_sub_zero] at hsub
  have hbar := r_le_add_of_sub_le hnp
  rw [Rat.zero_add] at hbar
  exact Rat.le_trans (r_sub_le h1 Rat.le_refl) hbar

public theorem halfConj_fenchel_ineq_hi {c bar_c rho b x : Rat} (hrho : 0 ≤ rho)
    (hc : c ≤ bar_c) (hx : 0 ≤ x) (hxb : x ≤ b) (hslope : rho * b ≤ bar_c) :
    c * x - (rho / 2) * ratSq x ≤ bar_c * b - (rho / 2) * ratSq b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hc hx
  have h2 := Rat.mul_le_mul_of_nonneg_right (r_sub_nonneg_of_le hslope) (r_sub_nonneg_of_le hxb)
  rw [Rat.zero_mul] at h2
  have h3 := Rat.mul_nonneg (rat_div_nonneg hrho (by decide : (0 : Rat) < 2)) (ratSq_nonneg (b - x))
  have halg : (bar_c * b - (rho / 2) * ratSq b) - (bar_c * x - (rho / 2) * ratSq x) =
      (bar_c - rho * b) * (b - x) + (rho / 2) * ratSq (b - x) := by
    unfold ratSq
    rw [r_sq_sub_expand, r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_add, Rat.mul_add,
      show rho / 2 * ((-2) * (b * x)) = -(rho * b * x) by
        rw [Rat.neg_mul, Rat.mul_neg,
          show rho / 2 * (2 * (b * x)) = (rho / 2 * 2) * (b * x) by ac_rfl,
          r_div_two_mul_two, Rat.mul_assoc]]
    have hhb : rho / 2 * (b * b) - rho * b * b = -(rho / 2 * (b * b)) := by
      rw [Rat.mul_assoc rho b b,
        show rho * (b * b) = rho / 2 * (b * b) + rho / 2 * (b * b) by
          rw [← Rat.add_mul, r_two_mul_half],
        Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    rw [show bar_c * b - bar_c * x - (rho * b * b - rho * b * x) +
          (rho / 2 * (b * b) + (-(rho * b * x) + rho / 2 * (x * x))) =
        bar_c * b - (bar_c * x - rho / 2 * (x * x)) +
          ((rho * b * x + -(rho * b * x)) + (rho / 2 * (b * b) - rho * b * b)) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add, hhb]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  have hbar := r_le_of_sub_nonneg (halg ▸ Rat.add_nonneg h2 h3)
  exact Rat.le_trans (r_sub_le h1 Rat.le_refl) hbar

/-- **Per-Coordinate Conjugate (`bwen_coord_conj_hi_p`, `bwen_checker.h:270-301`):**
Splits `z ∈ [lo j, hi j]` into nonnegative (`z ≥ 0`) and nonpositive (`-z ≥ 0`) half-lines. -/
public theorem UnifiedProb.coordConj_split (P : UnifiedProb) (j : Fin P.p) (v C : Rat)
    (hpos : ∀ z : Rat, 0 ≤ z → loSat (P.lo j) z → hiSat (P.hi j) z →
      (v - P.lamPos j) * z - (P.rho j / 2) * ratSq z ≤ C)
    (hneg : ∀ y : Rat, 0 ≤ y → loSat (P.lo j) (-y) → hiSat (P.hi j) (-y) →
      (-v - P.lamNeg j) * y - (P.rho j / 2) * ratSq y ≤ C) :
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → v * z ≤ P.penCoord j z + C := by
  intro z hlo hhi
  unfold penCoord ratPosPart ratNegPart
  by_cases hz : 0 ≤ z
  · have h1 := hpos z hz hlo hhi
    by_cases hz0 : z ≤ 0
    · have hze : z = 0 := Rat.le_antisymm hz0 hz
      subst hze
      simp only [ratSq, Rat.le_refl, ↓reduceIte, Rat.mul_zero, Rat.neg_zero,
        Rat.add_zero, Rat.zero_add, r_sub_zero] at h1 ⊢
      exact h1
    · simp only [hz, hz0, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
      rw [r_sub_mul] at h1
      have h2 := r_le_add_of_sub_le (r_le_add_of_sub_le h1)
      rwa [show C + P.rho j / 2 * ratSq z + P.lamPos j * z =
        P.lamPos j * z + P.rho j / 2 * ratSq z + C by ac_rfl] at h2
  · have hz' : z ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hz)
    have h1 := hneg (-z) (r_neg_nonneg hz') (by rwa [Rat.neg_neg]) (by rwa [Rat.neg_neg])
    have hsq : ratSq (-z) = ratSq z := by unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [hsq] at h1
    simp only [hz, hz', ↓reduceIte, Rat.mul_zero, Rat.zero_add]
    rw [r_sub_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h1
    have h2 := r_le_add_of_sub_le (r_le_add_of_sub_le h1)
    rwa [show C + P.rho j / 2 * ratSq z + P.lamNeg j * -z =
      P.lamNeg j * -z + P.rho j / 2 * ratSq z + C by ac_rfl] at h2

/-- **Block Conjugate: `.bwen` (or `gWeight = 0`)** (`bwen_checker.h:480-493`). -/
public theorem UnifiedProb.blockConj_bwen (P : UnifiedProb) (g : Fin P.effNg) (v c : RVec P.p)
    (hkind : P.gKind g = .bwen ∨ P.gWeight g = 0)
    (hc : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → v j * z ≤ P.penCoord j z + c j) :
    P.BlockConjBound g v (rangeSum (P.g0 g) (P.g1 g) c) := by
  intro β s_g hβ _ _
  have hsum : rangeSum (P.g0 g) (P.g1 g) (fun j => v j * β j) ≤
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) +
        rangeSum (P.g0 g) (P.g1 g) c := by
    rw [← rangeSum_add]
    exact rangeSum_le fun j h1 h2 => hc j h1 h2 (β j) (hβ j).1 (hβ j).2
  unfold blockPen
  rcases hkind with hk | hw
  · rw [hk]; exact hsum
  · cases P.gKind g
    · exact hsum
    · simp only [hw, r_zero_div, Rat.zero_mul, Rat.add_zero]; exact hsum
    · simp only [hw, Rat.zero_mul, Rat.add_zero]; exact hsum

/-- **Block Conjugate: `.elitist` via Infimal Convolution** (`bwen_checker.h:497-555`,
using `BwenDuality.elitist_group_fenchel_ineq`!). Covers BOTH pure (`u = v`, `w = 0`, `c = 0`)
and general (`rho > 0` / box-constrained) Elitist blocks! -/
public theorem UnifiedProb.blockConj_elitist (P : UnifiedProb) (g : Fin P.effNg)
    (v u c : RVec P.p) {uMax : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g) (huMax0 : 0 ≤ uMax)
    (hu : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → (u j).abs ≤ uMax)
    (hw : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → (v j - u j) * z ≤ P.penCoord j z + c j) :
    P.BlockConjBound g v (ratSq uMax / (2 * P.gWeight g) + rangeSum (P.g0 g) (P.g1 g) c) := by
  intro β s_g hβ _ _
  have hg01 : P.g0 g ≤ P.g1 g := Nat.le_of_lt (P.hgPtrMono g)
  have hg1p : P.g1 g ≤ P.p := P.g1_le_p g
  let wOne : RVec (P.g1 g - P.g0 g) := fun _ => 1
  let βs := sliceVec (P.g0 g) (P.g1 g) hg1p β
  let us := sliceVec (P.g0 g) (P.g1 g) hg1p u
  have hel := elitist_group_fenchel_ineq hgw huMax0 wOne βs us (fun _ => by decide)
    (fun t => by
      dsimp only [us, wOne, sliceVec]
      rw [Rat.mul_one]
      exact hu ⟨P.g0 g + t.val, Nat.lt_of_lt_of_le (nat_add_lt_of_lt_sub t.isLt) hg1p⟩
        (Nat.le_add_right _ _) (nat_add_lt_of_lt_sub t.isLt))
  have hdot_eq : dot us βs = rangeSum (P.g0 g) (P.g1 g) (fun j => u j * β j) :=
    finSum_slice_eq_rangeSum hg01 hg1p (fun j => u j * β j)
  have hl1_eq : finSum (fun t => wOne t * (βs t).abs) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => (β j).abs) := by
    have h1 : finSum (fun t => wOne t * (βs t).abs) = finSum (fun t => (βs t).abs) :=
      finSum_congr fun _ => Rat.one_mul _
    rw [h1]; exact finSum_slice_eq_rangeSum hg01 hg1p (fun j => (β j).abs)
  rw [hdot_eq, hl1_eq] at hel
  have hw_sum : rangeSum (P.g0 g) (P.g1 g) (fun j => (v j - u j) * β j) ≤
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) +
        rangeSum (P.g0 g) (P.g1 g) c := by
    rw [← rangeSum_add]
    exact rangeSum_le fun j h1 h2 => hw j h1 h2 (β j) (hβ j).1 (hβ j).2
  have hsplit : rangeSum (P.g0 g) (P.g1 g) (fun j => v j * β j) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => u j * β j) +
        rangeSum (P.g0 g) (P.g1 g) (fun j => (v j - u j) * β j) := by
    rw [← rangeSum_add]
    exact rangeSum_congr fun j _ _ => by rw [r_sub_mul, Rat.add_comm, r_sub_add_cancel]
  unfold blockPen; rw [hkind, hsplit]
  have hsum := r_add_le hel hw_sum
  rwa [show P.gWeight g / 2 * ratSq (rangeSum (P.g0 g) (P.g1 g) fun j => (β j).abs) +
        ratSq uMax / (2 * P.gWeight g) +
        (rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) + rangeSum (P.g0 g) (P.g1 g) c) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) +
        P.gWeight g / 2 * ratSq (rangeSum (P.g0 g) (P.g1 g) fun j => (β j).abs) +
        (ratSq uMax / (2 * P.gWeight g) + rangeSum (P.g0 g) (P.g1 g) c) by ac_rfl] at hsum

/-- **Block Conjugate: `.groupSgl` via Infimal Convolution** (`bwen_checker.h:579-682`).
For ANY split `v = u + (v - u)` with `∑_{j ∈ g} u_j² ≤ w_g²` and per-coordinate conjugate `c_j`
on `v_j - u_j`, proves `BlockConjBound P g v (∑_{j ∈ g} c_j)`! -/
public theorem UnifiedProb.blockConj_groupSgl_infconv (P : UnifiedProb) (g : Fin P.effNg)
    (v u c : RVec P.p) (hkind : P.gKind g = .groupSgl)
    (hu : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (u j)) ≤ ratSq (P.gWeight g))
    (hw : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → (v j - u j) * z ≤ P.penCoord j z + c j) :
    P.BlockConjBound g v (rangeSum (P.g0 g) (P.g1 g) c) := by
  intro β s_g hβ hs0 hs_bd
  have hg01 : P.g0 g ≤ P.g1 g := Nat.le_of_lt (P.hgPtrMono g)
  have hg1p : P.g1 g ≤ P.p := P.g1_le_p g
  let βs := sliceVec (P.g0 g) (P.g1 g) hg1p β
  let us := sliceVec (P.g0 g) (P.g1 g) hg1p u
  have hcs := cauchy_schwarz_sq us βs
  have hd : dot us βs = rangeSum (P.g0 g) (P.g1 g) (fun j => u j * β j) :=
    finSum_slice_eq_rangeSum hg01 hg1p (fun j => u j * β j)
  have hnu : normSq us = rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (u j)) :=
    finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (u j))
  have hnb : normSq βs = rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) :=
    finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (β j))
  rw [hd, hnu, hnb] at hcs
  have hprod : ratSq (rangeSum (P.g0 g) (P.g1 g) (fun j => u j * β j)) ≤
      ratSq (P.gWeight g * s_g) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hu
      (rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g) (f := fun j => ratSq (β j))
        fun j _ _ => ratSq_nonneg (β j))
    have h2 := Rat.mul_le_mul_of_nonneg_left hs_bd (ratSq_nonneg (P.gWeight g))
    have hsq : ratSq (P.gWeight g) * ratSq s_g = ratSq (P.gWeight g * s_g) := by
      unfold ratSq; ac_rfl
    exact Rat.le_trans hcs (Rat.le_trans h1 (hsq ▸ h2))
  have hu_le : rangeSum (P.g0 g) (P.g1 g) (fun j => u j * β j) ≤ P.gWeight g * s_g := by
    have hws : 0 ≤ P.gWeight g * s_g := Rat.mul_nonneg (P.hgWeight g) hs0
    by_cases ha : 0 ≤ rangeSum (P.g0 g) (P.g1 g) (fun j => u j * β j)
    · exact rat_le_of_sq_le ha hws hprod
    · exact Rat.le_trans (Rat.le_of_lt (Rat.not_le.mp ha)) hws
  have hw_sum : rangeSum (P.g0 g) (P.g1 g) (fun j => (v j - u j) * β j) ≤
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) +
        rangeSum (P.g0 g) (P.g1 g) c := by
    rw [← rangeSum_add]
    exact rangeSum_le fun j h1 h2 => hw j h1 h2 (β j) (hβ j).1 (hβ j).2
  have hsplit : rangeSum (P.g0 g) (P.g1 g) (fun j => v j * β j) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => u j * β j) +
        rangeSum (P.g0 g) (P.g1 g) (fun j => (v j - u j) * β j) := by
    rw [← rangeSum_add]
    exact rangeSum_congr fun j _ _ => by rw [r_sub_mul, Rat.add_comm, r_sub_add_cancel]
  unfold blockPen; rw [hkind, hsplit]
  have hsum := r_add_le hu_le hw_sum
  rwa [show P.gWeight g * s_g +
        (rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) + rangeSum (P.g0 g) (P.g1 g) c) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) + P.gWeight g * s_g +
        rangeSum (P.g0 g) (P.g1 g) c by ac_rfl] at hsum

/-- **Block Conjugate: Pure Asymmetric `.groupSgl`** (`bwen_checker.h:558-577`, zero `C_g = 0`).
Handles asymmetric `lamPos ≠ lamNeg` and arbitrary `rho ≥ 0` via `blockConj_groupSgl_infconv`
with `u_j = ratSoftAsym (lamPos j) (lamNeg j) (v j)`! -/
public theorem UnifiedProb.blockConj_groupSgl_pure (P : UnifiedProb) (g : Fin P.effNg)
    (v sBound : RVec P.p) (hkind : P.gKind g = .groupSgl)
    (hsb : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      0 ≤ sBound j ∧ v j - P.lamPos j ≤ sBound j ∧ -v j - P.lamNeg j ≤ sBound j)
    (hnorm : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (sBound j)) ≤ ratSq (P.gWeight g)) :
    P.BlockConjBound g v 0 := by
  let u : RVec P.p := fun j => ratSoftAsym (P.lamPos j) (P.lamNeg j) (v j)
  have hu_sq : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (u j)) ≤ ratSq (P.gWeight g) := by
    refine Rat.le_trans (rangeSum_le fun j h1 h2 => ?_) hnorm
    have ⟨hs0, hsp, hsn⟩ := hsb j h1 h2
    refine rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq (sBound j)]; simp only [hs0, ↓reduceIte]
    dsimp only [u]; unfold ratSoftAsym
    by_cases hgt : P.lamPos j < v j
    · simp only [hgt, ↓reduceIte, rat_abs_eq]
      rw [ite_eq_left (r_sub_nonneg_of_le (Rat.le_of_lt hgt))]; exact hsp
    · by_cases hlt : v j < -P.lamNeg j
      · simp only [hgt, hlt, ↓reduceIte, rat_abs_eq]
        have hnp : v j + P.lamNeg j < 0 := by
          have := r_add_lt_right hlt (P.lamNeg j); rwa [Rat.neg_add_cancel] at this
        rw [ite_eq_right (r_not_le_of_lt hnp), Rat.neg_add, ← Rat.sub_eq_add_neg]
        exact hsn
      · simp only [hgt, hlt, ↓reduceIte, rat_abs_eq, Rat.le_refl]; exact hs0
  have h0sum : rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => (0 : Rat)) = 0 := by
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by split <;> rfl), finSum_zero]
  rw [← h0sum]
  refine P.blockConj_groupSgl_infconv g v u (fun _ => 0) hkind hu_sq fun j h1 h2 z _ _ => ?_
  have hlp := P.hlamPos j; have hln := P.hlamNeg j; have hrho := P.hrho j
  have hrho_nn : 0 ≤ (P.rho j / 2) * ratSq z :=
    Rat.mul_nonneg (rat_div_nonneg hrho (by decide : (0 : Rat) < 2)) (ratSq_nonneg z)
  have hvu : -P.lamNeg j ≤ v j - u j ∧ v j - u j ≤ P.lamPos j := by
    dsimp only [u]; unfold ratSoftAsym
    by_cases hgt : P.lamPos j < v j
    · simp only [hgt, ↓reduceIte]
      have heq : v j - (v j - P.lamPos j) = P.lamPos j := by
        rw [Rat.sub_eq_add_neg, r_neg_sub, Rat.sub_eq_add_neg, Rat.add_comm, Rat.add_assoc,
          Rat.neg_add_cancel, Rat.add_zero]
      rw [heq]
      exact ⟨Rat.le_trans (by have := Rat.neg_le_neg hln; rwa [Rat.neg_zero] at this) hlp,
        Rat.le_refl⟩
    · by_cases hlt : v j < -P.lamNeg j
      · simp only [hgt, hlt, ↓reduceIte]
        have heq : v j - (v j + P.lamNeg j) = -P.lamNeg j := by
          rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
        rw [heq]
        exact ⟨Rat.le_refl,
          Rat.le_trans (by have := Rat.neg_le_neg hln; rwa [Rat.neg_zero] at this) hlp⟩
      · simp only [hgt, hlt, ↓reduceIte, r_sub_zero]
        exact ⟨Rat.not_lt.mp hlt, Rat.not_lt.mp hgt⟩
  unfold penCoord ratPosPart ratNegPart
  by_cases hz : 0 ≤ z
  · by_cases hz0 : z ≤ 0
    · have hze : z = 0 := Rat.le_antisymm hz0 hz
      subst hze
      simp only [ratSq, Rat.le_refl, ↓reduceIte, Rat.mul_zero, Rat.neg_zero, Rat.add_zero]
    · simp only [hz, hz0, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hvu.2 hz) (r_le_add_of_nn_right hrho_nn)
  · have hz' : z ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hz)
    simp only [hz, hz', ↓reduceIte, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
    have hneg_vu : -(v j - u j) ≤ P.lamNeg j := by
      have := Rat.neg_le_neg hvu.1; rwa [Rat.neg_neg] at this
    have hm := Rat.mul_le_mul_of_nonneg_right hneg_vu (r_neg_nonneg hz')
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hm
    exact Rat.le_trans hm (r_le_add_of_nn_right hrho_nn)

/-- Symmetric `.groupSgl` bridge directly invoking `BwenDuality.group_sgl_fenchel_ineq`. -/
public theorem UnifiedProb.blockConj_groupSgl_sym (P : UnifiedProb) (g : Fin P.effNg)
    (v : RVec P.p) (hkind : P.gKind g = .groupSgl)
    (hsym : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → P.lamNeg j = P.lamPos j)
    (hdual : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (ratSoft (P.lamPos j) (v j))) ≤
      ratSq (P.gWeight g)) :
    P.BlockConjBound g v 0 := by
  intro β s_g hβ hs0 hs_bd
  have hg01 : P.g0 g ≤ P.g1 g := Nat.le_of_lt (P.hgPtrMono g)
  have hg1p : P.g1 g ≤ P.p := P.g1_le_p g
  let lam := sliceVec (P.g0 g) (P.g1 g) hg1p P.lamPos
  let βs := sliceVec (P.g0 g) (P.g1 g) hg1p β
  let vs := sliceVec (P.g0 g) (P.g1 g) hg1p v
  have hnb : normSq βs ≤ ratSq s_g := by
    rwa [show normSq βs = rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) from
      finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (β j))]
  have hnd : normSq (fun t => ratSoft (lam t) (vs t)) ≤ ratSq (P.gWeight g + 0) := by
    rw [Rat.add_zero]
    rwa [show normSq (fun t => ratSoft (lam t) (vs t)) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (ratSoft (P.lamPos j) (v j))) from
      finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (ratSoft (P.lamPos j) (v j)))]
  have hfg := group_sgl_fenchel_ineq (P.hgWeight g) Rat.le_refl hs0 Rat.le_refl
    lam βs vs (fun t => P.hlamPos ⟨P.g0 g + t.val,
      Nat.lt_of_lt_of_le (nat_add_lt_of_lt_sub t.isLt) hg1p⟩) hnb hnd (fun _ => rfl)
  simp only [show ¬((0 : Rat) < 0) by decide, ↓reduceIte] at hfg
  have hdot : dot vs βs = rangeSum (P.g0 g) (P.g1 g) (fun j => v j * β j) :=
    finSum_slice_eq_rangeSum hg01 hg1p (fun j => v j * β j)
  have hl1 : finSum (fun t => lam t * (βs t).abs) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.lamPos j * (β j).abs) :=
    finSum_slice_eq_rangeSum hg01 hg1p (fun j => P.lamPos j * (β j).abs)
  rw [hdot, hl1] at hfg
  have hpen_ge : rangeSum (P.g0 g) (P.g1 g) (fun j => P.lamPos j * (β j).abs) ≤
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) :=
    rangeSum_le fun j h1 h2 => by
      unfold UnifiedProb.penCoord; rw [hsym j h1 h2]
      have habs := rat_posPart_add_negPart (β j)
      have hrho_nn : 0 ≤ (P.rho j / 2) * ratSq (β j) :=
        Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg (β j))
      have hmul : P.lamPos j * (β j).abs =
          P.lamPos j * ratPosPart (β j) + P.lamPos j * ratNegPart (β j) := by
        rw [← habs, Rat.mul_add]
      rw [← hmul]; exact r_le_add_of_nn_right hrho_nn
  unfold UnifiedProb.blockPen; rw [hkind, Rat.add_zero]
  rw [r_zero_div, Rat.zero_mul, Rat.add_zero, Rat.add_zero] at hfg
  exact Rat.le_trans hfg (r_add_le_right hpen_ge (P.gWeight g * s_g))

/-! ## 4. Master Tier-1 + Tier-2 Weak Duality & Universal Dual Sphere -/

/-- Adjoint identity `⟨X β, θ⟩ = ⟨β, Xᵀ θ⟩` for `UnifiedProb`. -/
public theorem UnifiedProb.dot_matVec (P : UnifiedProb) (β : RVec P.p) (θ : RVec P.n) :
    dot (P.matVec β) θ = finSum (fun j => β j * P.xtVec θ j) := by
  unfold dot matVec xtVec col
  have h1 : finSum (fun i => finSum (fun j => P.X i j * β j) * θ i) =
      finSum (fun i => finSum (fun j => P.X i j * β j * θ i)) := by
    refine finSum_congr fun i => ?_
    rw [Rat.mul_comm _ (θ i), ← finSum_mul_left]
    exact finSum_congr fun j => by ac_rfl
  rw [h1, finSum_swap]; refine finSum_congr fun j => ?_
  unfold dot; rw [← finSum_mul_left]; exact finSum_congr fun i => by ac_rfl

/-- **Master Unified Tier-1 + Tier-2 Weak Duality & `1`-Strong-Concavity Dual Sphere (`<= std3`):**
For ANY `θ : RVec P.n`, ANY certified block conjugate upper bounds `C : Fin P.effNg → Rat`,
ANY box-feasible `β : RVec P.p`, and ANY valid group-norm bounds `s`:
`½ ‖res(β) - θ‖₂² ≤ unifiedObj P β s - (⟨y, θ⟩ - ½ ‖θ‖₂² - ∑_g C_g)`! -/
public theorem UnifiedProb.dual_gap_sphere (P : UnifiedProb) {β : RVec P.p}
    {s : Fin P.effNg → Rat} {θ : RVec P.n} {C : Fin P.effNg → Rat}
    (hβ : P.BoxFeas β) (hs : P.NormBounds β s)
    (hC : ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) :
    (1 / 2) * normSq (vecSub (P.res β) θ) ≤
      P.unifiedObj β s - (dot P.y θ - (1 / 2) * normSq θ - finSum C) := by
  have hsq : (1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ) =
      (1 / 2) * normSq (vecSub (P.res β) θ) - dot (P.matVec β) θ := by
    have hdot : dot (P.res β) θ = dot P.y θ - dot (P.matVec β) θ := by
      unfold dot res vecSub; rw [← finSum_sub]; exact finSum_congr fun i => r_sub_mul _ _ _
    have hns : normSq (vecSub (P.res β) θ) =
        normSq (P.res β) - 2 * dot (P.res β) θ + normSq θ := by
      unfold normSq dot vecSub ratSq
      have h1 : finSum (fun i => (P.res β i - θ i) * (P.res β i - θ i)) =
          finSum (fun i => P.res β i * P.res β i + ((-2) * (P.res β i * θ i) + θ i * θ i)) :=
        finSum_congr fun i => r_sq_sub_expand _ _
      rw [h1, finSum_add, finSum_add, finSum_mul_left, Rat.neg_mul, ← Rat.add_assoc,
        ← Rat.sub_eq_add_neg]
    rw [hns, hdot, Rat.mul_add, r_mul_sub, r_mul_sub 2, r_mul_sub (1 / 2),
      ← Rat.mul_assoc (1 / 2) 2, ← Rat.mul_assoc (1 / 2) 2,
      Rat.mul_comm (1 / 2) 2, r_half_two, Rat.one_mul, Rat.one_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show (1 / 2) * normSq (P.res β) + (-dot P.y θ + dot (P.matVec β) θ) +
          (1 / 2) * normSq θ + -dot (P.matVec β) θ =
        (1 / 2) * normSq (P.res β) + (-dot P.y θ + (1 / 2) * normSq θ) +
          (dot (P.matVec β) θ + -dot (P.matVec β) θ) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  have hpart : dot (P.matVec β) θ =
      finSum (fun g : Fin P.effNg => rangeSum (P.g0 g) (P.g1 g) (fun j => P.xtVec θ j * β j)) := by
    rw [P.dot_matVec β θ,
      finSum_congr (g := fun j => P.xtVec θ j * β j) (fun j => Rat.mul_comm _ _)]
    exact (finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono _).symm
  have hblocks : finSum (fun g : Fin P.effNg =>
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.xtVec θ j * β j)) ≤
      finSum (fun g : Fin P.effNg => P.blockPen g β (s g)) + finSum C := by
    rw [← finSum_add]
    exact finSum_le fun g => hC g β (s g) hβ (hs g).1 (hs g).2
  unfold unifiedObj
  have hdiff : (1 / 2) * normSq (P.res β) + finSum (fun g : Fin P.effNg => P.blockPen g β (s g)) -
      (dot P.y θ - (1 / 2) * normSq θ - finSum C) =
      (1 / 2) * normSq (vecSub (P.res β) θ) +
      (finSum (fun g : Fin P.effNg => P.blockPen g β (s g)) + finSum C - dot (P.matVec β) θ) := by
    rw [show (1 / 2) * normSq (P.res β) + finSum (fun g : Fin P.effNg => P.blockPen g β (s g)) -
          (dot P.y θ - (1 / 2) * normSq θ - finSum C) =
        ((1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ)) +
        (finSum (fun g : Fin P.effNg => P.blockPen g β (s g)) + finSum C) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl, hsq]
    simp only [Rat.sub_eq_add_neg]; ac_rfl
  rw [hdiff]
  exact r_le_add_of_nn_right (r_sub_nonneg_of_le (hpart ▸ hblocks))

/-- **Master Unified Tier-1 + Tier-2 Weak Duality (`<= std3`):**
For every box-feasible `β` and valid group-norm bounds `s`,
`dot P.y θ - (1 / 2) * normSq θ - finSum C ≤ P.unifiedObj β s`. -/
public theorem UnifiedProb.weak_duality (P : UnifiedProb) {β : RVec P.p}
    {s : Fin P.effNg → Rat} {θ : RVec P.n} {C : Fin P.effNg → Rat}
    (hβ : P.BoxFeas β) (hs : P.NormBounds β s)
    (hC : ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) :
    dot P.y θ - (1 / 2) * normSq θ - finSum C ≤ P.unifiedObj β s := by
  have hsphere := P.dual_gap_sphere hβ hs hC
  have hnn : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  exact r_le_of_sub_nonneg (Rat.le_trans hnn hsphere)

/-! ## 5. Tier-1 `BwenProblem` Specialization & Universal Dual Sphere Corollary -/

/-- Specialize a finite-box, pure-`BWEN` `UnifiedProb` into `BwenDuality.BwenProblem`. -/
@[expose] public def UnifiedProb.toBwenProblem (P : UnifiedProb)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j) :
    BwenProblem P.n P.p where
  X := P.X
  y := P.y
  lamPos := P.lamPos
  lamNeg := P.lamNeg
  rho := P.rho
  lo := loVal
  hi := hiVal
  hlam := fun j => Rat.add_nonneg (P.hlamPos j) (P.hlamNeg j)
  hrho := P.hrho
  hbox := fun j => by
    have hb := P.hbox j; rw [hlo j, hhi j] at hb; unfold optBoundLe at hb
    exact of_decide_eq_true hb
  hcurv := hcurv

public theorem UnifiedProb.toBwenProblem_boxFeas_iff (P : UnifiedProb)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (β : RVec P.p) :
    (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β ↔ P.BoxFeas β := by
  unfold BwenProblem.BoxFeas UnifiedProb.BoxFeas toBwenProblem
  constructor <;> (intro h j; have hj := h j; rw [hlo j, hhi j] at *; exact hj)

public theorem UnifiedProb.toBwenProblem_obj_eq (P : UnifiedProb)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    (β : RVec P.p) (s : Fin P.effNg → Rat) :
    (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj β = P.unifiedObj β s := by
  unfold BwenProblem.obj UnifiedProb.unifiedObj toBwenProblem
  have hpen : finSum (fun g : Fin P.effNg => P.blockPen g β (s g)) =
      finSum (fun j : Fin P.p => P.penCoord j (β j)) := by
    rw [← finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono
      (fun j => P.penCoord j (β j))]
    refine finSum_congr fun g => ?_
    unfold blockPen
    rcases hbwen g with hk | hw
    · rw [hk]; rfl
    · cases P.gKind g
      · rfl
      · dsimp only [g0, g1]; rw [hw, r_zero_div, Rat.zero_mul, Rat.add_zero]
      · dsimp only [g0, g1]; rw [hw, Rat.zero_mul, Rat.add_zero]
  rw [hpen]; rfl

/-- **Tier-1 Optimality Gap & Universal Dual Sphere Corollary (`<= std3`):**
For any certified `(P_hi, D_lo, gap_hi, β, θ)` on a Tier-1 `UnifiedProb` (all blocks `.bwen`
or `gWeight = 0`, finite box), concludes BOTH the exact optimality gap `B.obj β - B.obj β' ≤ gap_hi`
and the `1`-strong-concavity dual sphere `‖B.res β* - θ‖₂² ≤ 2 * gap_hi` for every global
minimizer `β*`! -/
public theorem UnifiedProb.tier1_certified_gap_and_sphere (P : UnifiedProb)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    {β : RVec P.p} {θ : RVec P.n} {C : Fin P.effNg → Rat} {P_hi D_lo gap_hi : Rat}
    (hβ : P.BoxFeas β)
    (hPhi : P.unifiedObj β (fun _ => 0) ≤ P_hi)
    (hDlo : D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C)
    (hgap : P_hi - D_lo ≤ gap_hi)
    (hC : ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    (∀ β' : RVec P.p, B.BoxFeas β' → B.obj β - B.obj β' ≤ gap_hi) ∧
    (∀ βstar : RVec P.p, B.BoxFeas βstar → (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
      normSq (vecSub (B.res βstar) θ) ≤ 2 * gap_hi) := by
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  have hobj_eq : ∀ γ, B.obj γ = P.unifiedObj γ (fun _ => 0) :=
    fun γ => P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen γ (fun _ => 0)
  have hbox_iff : ∀ γ, B.BoxFeas γ ↔ P.BoxFeas γ :=
    P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv
  -- For any `γ` with `BoxFeas γ`, pick valid `s_γ` with `rangeSum (ratSq γ) ≤ ratSq (s_γ)`!
  have hmk_s : ∀ γ : RVec P.p, ∃ s : Fin P.effNg → Rat, P.NormBounds γ s := fun γ => by
    refine ⟨fun g => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (γ j)) + 1, fun g => ?_⟩
    have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
      (f := fun j => ratSq (γ j)) (fun j _ _ => ratSq_nonneg (γ j))
    refine ⟨Rat.add_nonneg hnn (by decide : (0 : Rat) ≤ 1), ?_⟩
    let a := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (γ j))
    have ha2 : 0 ≤ a * a := Rat.mul_nonneg hnn hnn
    change a ≤ ratSq (a + 1)
    unfold ratSq
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add]
    simp only [Rat.one_mul, Rat.mul_one]
    rw [show a * a + a + (a + 1) = a + (a * a + (a + 1)) by ac_rfl]
    exact r_le_add_of_nn_right (Rat.add_nonneg ha2 (Rat.add_nonneg hnn (by decide : (0 : Rat) ≤ 1)))
  constructor
  · intro β' hβ'
    obtain ⟨s', hs'⟩ := hmk_s β'
    have hweak := P.weak_duality ((hbox_iff β').mp hβ') hs' hC
    have heq' := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen β' s'
    rw [hobj_eq β, heq']
    exact Rat.le_trans (r_sub_le hPhi (Rat.le_trans hDlo hweak)) hgap
  · intro βstar hstar hmin
    -- Use `dual_gap_sphere` directly (works for any `C` satisfying `BlockConjBound`, even looser
    -- than exact `B.conjCoord`!) AND note `B.obj βstar ≤ B.obj β`!
    obtain ⟨sStar, hsStar⟩ := hmk_s βstar
    have hsphere := P.dual_gap_sphere ((hbox_iff βstar).mp hstar) hsStar hC
    have heqStar := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen βstar sStar
    have hmin_β := hmin β ((hbox_iff β).mpr hβ)
    rw [hobj_eq β, heqStar] at hmin_β
    change normSq (vecSub (P.res βstar) θ) ≤ 2 * gap_hi
    have h1 := Rat.le_trans hsphere
      (Rat.le_trans (r_sub_le (Rat.le_trans hmin_β hPhi) hDlo) hgap)
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 2)
    rwa [← Rat.mul_assoc, r_half_two, Rat.one_mul] at h2

/-- Direct Tier-1 `BlockConjBound` via `BwenDuality.BwenProblem.penCoord_fenchel_ineq`. -/
public theorem UnifiedProb.blockConj_bwen_of_bwenProblem (P : UnifiedProb)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (g : Fin P.effNg) (hkind : P.gKind g = .bwen ∨ P.gWeight g = 0) (v : RVec P.p) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    P.BlockConjBound g v (rangeSum (P.g0 g) (P.g1 g) (fun j => B.conjCoord j (v j))) := by
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  refine P.blockConj_bwen g v (fun j => B.conjCoord j (v j)) hkind fun j _ _ z hl hh => ?_
  rw [hlo j] at hl; rw [hhi j] at hh
  exact B.penCoord_fenchel_ineq j (v j) ⟨hl, hh⟩

/-- Direct Tier-1 corollary invoking `BwenDuality.BwenProblem.universal_dual_sphere` on `B`. -/
public theorem UnifiedProb.tier1_universal_dual_sphere (P : UnifiedProb)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    {βstar β : RVec P.p} {θ : RVec P.n} {gap_hi : Rat}
    (hstar : P.BoxFeas βstar)
    (hmin : ∀ γ, P.BoxFeas γ → P.unifiedObj βstar (fun _ => 0) ≤ P.unifiedObj γ (fun _ => 0))
    (hβ : P.BoxFeas β)
    (hgap : (P.toBwenProblem loVal hiVal hlo hhi hcurv).dualGap β θ ≤ gap_hi) :
    normSq (vecSub (P.res βstar) θ) ≤ 2 * gap_hi := by
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  have hbox := P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv
  have hobj := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen
  have hsph := B.universal_dual_sphere (θ := θ) ((hbox βstar).mpr hstar)
    (fun γ hγ => by
      rw [hobj βstar (fun _ => 0), hobj γ (fun _ => 0)]
      exact hmin γ ((hbox γ).mp hγ))
    ((hbox β).mpr hβ)
  change normSq (vecSub (B.res βstar) θ) ≤ 2 * gap_hi
  exact Rat.le_trans hsph (Rat.mul_le_mul_of_nonneg_left hgap (by decide : (0 : Rat) ≤ 2))

/-! ## 6. `BWN1` Wire Decoders (`decodeProbWords`, `decodeCertWords`, `decodeOutHdr`) -/

theorem checkAllFin_sound {n : Nat} (p : Fin n → Bool)
    (h : (List.finRange n).all p = true) : ∀ i : Fin n, p i = true := by
  intro i; exact (List.all_eq_true.mp h) i (List.mem_finRange i)

/-- Non-telescopic tail validators shared by `BWN1` (`decodeProbWords`) and
`BWN2` (`decodeBwn2ProbWords`), avoiding inline `._proof_*` `.olean` bloat. -/
@[expose] public def probYOk (pws : List (BitVec 64)) (n offY : Nat) : Bool :=
  (List.finRange n).all fun i => f64IsFinite (pws.getD (offY + i.val) 0#64)

@[expose] public def probNonnegVecOk (pws : List (BitVec 64)) (p off : Nat) : Bool :=
  (List.finRange p).all fun j =>
    let w := pws.getD (off + j.val) 0#64
    f64IsFinite w && decide (0 ≤ f64ValRat w)

@[expose] public def probBoxOk (pws : List (BitVec 64)) (p offLo offHi : Nat) : Bool :=
  (List.finRange p).all fun j =>
    match decodeLoBound (pws.getD (offLo + j.val) 0#64),
          decodeHiBound (pws.getD (offHi + j.val) 0#64) with
    | some l, some h => optBoundLe l h
    | _, _ => false

@[expose] public def probGPtrFn (pws : List (BitVec 64)) (p ng offGPtr : Nat)
    (k : Fin ((if ng == 0 then 1 else ng) + 1)) : Nat :=
  if ng == 0 then (if k.val == 0 then 0 else p) else getU32Word pws offGPtr k.val

@[expose] public def probGKindOpt (pws : List (BitVec 64)) (ng offGKind : Nat)
    (g : Fin (if ng == 0 then 1 else ng)) : Option BlockKind :=
  if ng == 0 then some .bwen else decodeBlockKind (getU32Word pws offGKind g.val)

@[expose] public def probGWFn (pws : List (BitVec 64)) (ng offGW : Nat)
    (g : Fin (if ng == 0 then 1 else ng)) : Rat :=
  if ng == 0 then 0 else f64ValRat (pws.getD (offGW + g.val) 0#64)

@[expose] public def probGrpOk (pws : List (BitVec 64))
    (p ng offGPtr offGKind offGW : Nat) : Bool :=
  let effNg := if ng == 0 then 1 else ng
  decide (probGPtrFn pws p ng offGPtr ⟨0, Nat.zero_lt_succ _⟩ = 0) &&
  decide (probGPtrFn pws p ng offGPtr ⟨effNg, Nat.lt_succ_self _⟩ = p) &&
  (List.finRange effNg).all (fun g =>
    decide (probGPtrFn pws p ng offGPtr g.castSucc < probGPtrFn pws p ng offGPtr g.succ) &&
    (probGKindOpt pws ng offGKind g).isSome &&
    (if ng == 0 then true
     else let w := pws.getD (offGW + g.val) 0#64
          f64IsFinite w && decide (0 ≤ f64ValRat w)))

public theorem probNonnegVec_sound {pws : List (BitVec 64)} {p off : Nat}
    (h : probNonnegVecOk pws p off = true) :
    ∀ j : Fin p, 0 ≤ f64ValRat (pws.getD (off + j.val) 0#64) := fun j =>
  of_decide_eq_true (Bool.and_eq_true_iff.mp (checkAllFin_sound _ h j)).2

public theorem probBox_sound {pws : List (BitVec 64)} {p offLo offHi : Nat}
    (h : probBoxOk pws p offLo offHi = true) :
    ∀ j : Fin p,
      optBoundLe ((decodeLoBound (pws.getD (offLo + j.val) 0#64)).getD none)
                 ((decodeHiBound (pws.getD (offHi + j.val) 0#64)).getD none) = true := fun j => by
  have hj := checkAllFin_sound _ h j
  cases hl : decodeLoBound (pws.getD (offLo + j.val) 0#64) <;>
    cases hh : decodeHiBound (pws.getD (offHi + j.val) 0#64)
  · rw [hl, hh] at hj; cases hj
  · rw [hl, hh] at hj; cases hj
  · rw [hl, hh] at hj; cases hj
  · rw [hl, hh] at hj; exact hj

public theorem probGrp_gPtr0 {pws : List (BitVec 64)} {p ng offGPtr offGKind offGW : Nat}
    (h : probGrpOk pws p ng offGPtr offGKind offGW = true) :
    probGPtrFn pws p ng offGPtr ⟨0, Nat.zero_lt_succ _⟩ = 0 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

public theorem probGrp_gPtrLast {pws : List (BitVec 64)} {p ng offGPtr offGKind offGW : Nat}
    (h : probGrpOk pws p ng offGPtr offGKind offGW = true) :
    probGPtrFn pws p ng offGPtr ⟨if ng == 0 then 1 else ng, Nat.lt_succ_self _⟩ = p :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

public theorem probGrp_gPtrMono {pws : List (BitVec 64)} {p ng offGPtr offGKind offGW : Nat}
    (h : probGrpOk pws p ng offGPtr offGKind offGW = true) :
    ∀ g : Fin (if ng == 0 then 1 else ng),
      probGPtrFn pws p ng offGPtr g.castSucc < probGPtrFn pws p ng offGPtr g.succ := fun g =>
  let hg := checkAllFin_sound _ (Bool.and_eq_true_iff.mp h).2 g
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1).1

public theorem probGrp_gWeight {pws : List (BitVec 64)} {p ng offGPtr offGKind offGW : Nat}
    (h : probGrpOk pws p ng offGPtr offGKind offGW = true) :
    ∀ g : Fin (if ng == 0 then 1 else ng), 0 ≤ probGWFn pws ng offGW g := fun g => by
  have hg3 := (Bool.and_eq_true_iff.mp (checkAllFin_sound _ (Bool.and_eq_true_iff.mp h).2 g)).2
  dsimp only [probGWFn]
  by_cases hng0 : (ng == 0) = true
  · simp [hng0]
  · simp only [hng0] at hg3
    simp only [hng0, Bool.false_eq_true, ↓reduceIte]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hg3).2

/-- Shared non-telescopic `UnifiedProb` builder for `BWN1` (`decodeProbWords`) and
`BWN2` (`decodeBwn2ProbWords`). Zero inline `by` proofs ⇒ zero `._proof_*` `.olean` bloat. -/
@[expose] public def buildUnifiedProbFromValidated
    (pws : List (BitVec 64)) (n p ng offY : Nat)
    (hn : 1 ≤ n ∧ n ≤ bwenMaxDim) (hp : 1 ≤ p ∧ p ≤ bwenMaxDim) (hng : ng ≤ p)
    (X : Fin n → Fin p → Rat) (xOk : Bool) : Option UnifiedProb :=
  let offLp := offY + n
  let offLn := offLp + p
  let offRho := offLn + p
  let offLo := offRho + p
  let offHi := offLo + p
  let offGPtr := offHi + p
  let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
  let offGW := offGKind + bwenAlign8 (ng * 4) / 8
  if hval : xOk = true ∧
      probYOk pws n offY = true ∧
      probNonnegVecOk pws p offLp = true ∧
      probNonnegVecOk pws p offLn = true ∧
      probNonnegVecOk pws p offRho = true ∧
      probBoxOk pws p offLo offHi = true ∧
      probGrpOk pws p ng offGPtr offGKind offGW = true then
    some {
      n := n
      p := p
      ng := ng
      hn := hn
      hp := hp
      hng := hng
      X := X
      y := fun i => f64ValRat (pws.getD (offY + i.val) 0#64)
      lamPos := fun j => f64ValRat (pws.getD (offLp + j.val) 0#64)
      lamNeg := fun j => f64ValRat (pws.getD (offLn + j.val) 0#64)
      rho := fun j => f64ValRat (pws.getD (offRho + j.val) 0#64)
      lo := fun j => (decodeLoBound (pws.getD (offLo + j.val) 0#64)).getD none
      hi := fun j => (decodeHiBound (pws.getD (offHi + j.val) 0#64)).getD none
      hlamPos := probNonnegVec_sound hval.2.2.1
      hlamNeg := probNonnegVec_sound hval.2.2.2.1
      hrho := probNonnegVec_sound hval.2.2.2.2.1
      hbox := probBox_sound hval.2.2.2.2.2.1
      gPtr := probGPtrFn pws p ng offGPtr
      gKind := fun g => (probGKindOpt pws ng offGKind g).getD .bwen
      gWeight := probGWFn pws ng offGW
      hgPtr0 := probGrp_gPtr0 hval.2.2.2.2.2.2
      hgPtrLast := probGrp_gPtrLast hval.2.2.2.2.2.2
      hgPtrMono := probGrp_gPtrMono hval.2.2.2.2.2.2
      hgWeight := probGrp_gWeight hval.2.2.2.2.2.2
    }
  else none

/-- Decode and validate a `BWN1` flat 64-bit word list into a `UnifiedProb` (matching
`bwen_parse_prob_bytes` + `bwen_validate_prob` at `bwen_checker.h:152-212, 1320-1372`). -/
@[expose] public def decodeProbWords (pws : List (BitVec 64)) : Option UnifiedProb :=
  if pws.length < 8 then none
  else
    let magic := pws.getD 0 0#64
    let ver := pws.getD 1 0#64
    let n := (pws.getD 2 0#64).toNat
    let p := (pws.getD 3 0#64).toNat
    let ng := (pws.getD 4 0#64).toNat
    let flags := pws.getD 5 0#64
    let totalBytes := (pws.getD 7 0#64).toNat
    let expected := bwenProbBytesSize n p ng
    if hhdr : magic = bwenWireMagic ∧ ver = bwenWireVersion ∧ flags = 0#64 ∧
        1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim ∧ ng ≤ p ∧
        expected ≠ 0 ∧ totalBytes = expected ∧ pws.length * 8 = expected then
      let offX := 8
      let xOk := (List.finRange n).all fun i =>
        (List.finRange p).all fun j => f64IsFinite (pws.getD (offX + j.val * n + i.val) 0#64)
      buildUnifiedProbFromValidated pws n p ng (offX + n * p)
        ⟨hhdr.2.2.2.1, hhdr.2.2.2.2.1⟩
        ⟨hhdr.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.1⟩
        hhdr.2.2.2.2.2.2.2.1
        (fun i j => f64ValRat (pws.getD (offX + j.val * n + i.val) 0#64))
        xOk
    else none

/-- Decoded certificate input buffer (`bwen_checker.h:1385-1389, 1438-1445`). -/
public structure CertInput where
  tolBits : BitVec 64
  tol : Rat
  htolFin : f64IsFinite tolBits = true
  htolNN : 0 ≤ tol
  hasTheta : Bool
  betaBits : List (BitVec 64)
  thetaBits? : Option (List (BitVec 64))

/-- Decode a certificate 64-bit word list for dimensions `(n, p)`. -/
@[expose] public def decodeCertWords (n p : Nat) (cws : List (BitVec 64)) : Option CertInput :=
  if cws.length < 2 then none
  else
    let tolBits := cws.getD 0 0#64
    let flags := cws.getD 1 0#64
    let hasTheta := (flags &&& 1#64) != 0#64
    let need := 2 + p + if hasTheta then n else 0
    if cws.length ≠ need then none
    else if htol : f64IsFinite tolBits = true ∧ 0 ≤ f64ValRat tolBits then
      let betaBits := (cws.drop 2).take p
      let thetaBits? := if hasTheta then some ((cws.drop (2 + p)).take n) else none
      some {
        tolBits := tolBits
        tol := f64ValRat tolBits
        htolFin := htol.1
        htolNN := htol.2
        hasTheta := hasTheta
        betaBits := betaBits
        thetaBits? := thetaBits?
      }
    else none

/-- Decoded 64-byte certified output header (`bwen_checker.h:1390-1392, 1464-1470`). -/
public structure OutHdr where
  status : BitVec 64
  D_lo : BitVec 64
  P_hi : BitVec 64
  gap_hi : BitVec 64
  errCode : BitVec 64
  screenedCount : BitVec 64
  n : BitVec 64
  p : BitVec 64
  deriving DecidableEq, Repr

/-- Decode the 8-word (64-byte) output header written to `work[0..64)`. -/
@[expose] public def decodeOutHdr (ows : List (BitVec 64)) : Option OutHdr :=
  if ows.length < 8 then none
  else
    some {
      status := ows.getD 0 0#64
      D_lo := ows.getD 1 0#64
      P_hi := ows.getD 2 0#64
      gap_hi := ows.getD 3 0#64
      errCode := ows.getD 4 0#64
      screenedCount := ows.getD 5 0#64
      n := ows.getD 6 0#64
      p := ows.getD 7 0#64
    }

theorem decodeOutHdr_of_words (s dlo phi ghi err scr n p : BitVec 64) (rest : List (BitVec 64)) :
    decodeOutHdr (s :: dlo :: phi :: ghi :: err :: scr :: n :: p :: rest) =
      some ⟨s, dlo, phi, ghi, err, scr, n, p⟩ := by
  unfold decodeOutHdr; simp [List.getD]

end

end LeanQbe.T.Examples.NumOpt.Spec
