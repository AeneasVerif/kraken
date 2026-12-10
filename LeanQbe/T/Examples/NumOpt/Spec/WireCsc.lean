/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Wire
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind

/-!
# `NumOpt.Spec.WireCsc`: Verified Sparse CSC `BWN2` Wire Format & Dense Equivalence

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) specification for the sparse CSC wire format
`BWN2`, matching `bwen_csc.h` verbatim:
1. `BWN2` 64-byte header (`magic = 0x324E5742`, `ver = 2`, `n`, `p`, `n_groups`, `nnz`, `flags`,
   `total_bytes`) and 8-byte aligned payload (`col_ptr[p+1]` `u64`, `row_idx[nnz]` `u32` align8,
   `vals[nnz]` `f64`, followed by `y[n]`, `lam_pos[p]`, `lam_neg[p]`, `rho[p]`, `lo[p]`, `hi[p]`,
   and optional `group_ptr`, `group_kind`, `group_w`).
2. `CscMat` and `CscMatValid` enforcing `col_ptr[0] = 0`, `col_ptr[j] ≤ col_ptr[j+1]`,
   `col_ptr[p] = nnz`, strictly increasing `row_idx[k] < row_idx[k+1] < n` within each column,
   and finite `vals[k]`.
3. `decodeBwn2ProbWords` and `decodeBwn2ProbBytes` decoding any valid `BWN2` buffer into the
   **exact same `UnifiedProb`** as `BWN1`, requiring zero changes to `BwenDuality`,
   `BwenConvergence`, or `Proc`.
4. `#assert_std3`-audited theorems:
   - `csc_row_unique`
   - `finSum_eq_csc_sum` (and `finSum_eq_csc_sum_slice`)
   - `csc_primal_res_eq`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open LeanQbe.T

/-! ## 1. `BWN2` Wire Constants & Layout Helpers -/

@[expose] public def bwen2WireMagic : BitVec 64 := 0x324E5742#64
@[expose] public def bwen2WireVersion : BitVec 64 := 2#64
@[expose] public def bwen2WireHdrBytes : Nat := 64

/-- Exact `BWN2` byte length for `(n, p, ng, nnz)` (`0` on invalid dimensions), matching
`bwen2_prob_bytes_size` in `bwen_csc.h`. -/
@[expose] public def bwen2ProbBytesSize (n p ng nnz : Nat) : Nat :=
  if n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || ng > p || nnz > n * p then 0
  else
    let base := bwen2WireHdrBytes + (p + 1) * 8 + bwenAlign8 (nnz * 4) + nnz * 8 +
      n * 8 + p * 40
    if ng > 0 then
      base + bwenAlign8 ((ng + 1) * 4) + bwenAlign8 (ng * 4) + ng * 8
    else base

/-- Convert a little-endian 8-byte chunk into a `BitVec 64`. -/
@[expose] public def leBytes8ToU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (
    b0.toNat +
    b1.toNat * 2 ^ 8 +
    b2.toNat * 2 ^ 16 +
    b3.toNat * 2 ^ 24 +
    b4.toNat * 2 ^ 32 +
    b5.toNat * 2 ^ 40 +
    b6.toNat * 2 ^ 48 +
    b7.toNat * 2 ^ 56)

/-- Parse a little-endian byte list into 64-bit words (`none` if length is not a multiple of 8). -/
@[expose] public def bytesToWords64 : List UInt8 → Option (List (BitVec 64))
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    match bytesToWords64 rest with
    | some ws => some (leBytes8ToU64 b0 b1 b2 b3 b4 b5 b6 b7 :: ws)
    | none => none
  | _ => none

/-! ## 2. Sparse CSC Matrix Representation & Validity -/

/-- Compressed Sparse Column (CSC) matrix with `binary64` values. -/
public structure CscMat where
  n : Nat
  p : Nat
  nnz : Nat
  colPtr : Fin (p + 1) → Nat
  rowIdx : Fin nnz → Nat
  valsBits : Fin nnz → BitVec 64

/-- Structural & finiteness validity for a CSC matrix:
- `colPtr[0] = 0`, `colPtr[p] = nnz`, `colPtr[j] ≤ colPtr[j+1]`
- Every `rowIdx[k] < n`
- Within each column `j`, `rowIdx` is strictly increasing (`k1 < k2 → rowIdx[k1] < rowIdx[k2]`)
- Every stored value `valsBits[k]` is finite (`f64IsFinite`). -/
public structure CscMatValid (M : CscMat) : Prop where
  ptr0 : M.colPtr ⟨0, Nat.zero_lt_succ _⟩ = 0
  ptrLast : M.colPtr ⟨M.p, Nat.lt_succ_self _⟩ = M.nnz
  ptrMono : ∀ j : Fin M.p, M.colPtr j.castSucc ≤ M.colPtr j.succ
  rowLt : ∀ k : Fin M.nnz, M.rowIdx k < M.n
  rowStrict : ∀ (j : Fin M.p) (k1 k2 : Fin M.nnz),
    M.colPtr j.castSucc ≤ k1.val → k1.val < k2.val → k2.val < M.colPtr j.succ →
    M.rowIdx k1 < M.rowIdx k2
  valsFinite : ∀ k : Fin M.nnz, f64IsFinite (M.valsBits k) = true

/-- Dense entry `(i, j)` decoded from CSC matrix `M`. Under `CscMatValid M`, at most one term
in the sum is nonzero (`csc_row_unique`), yielding `f64ValRat (M.valsBits k)` at that unique `k`
or `0` if row `i` is absent from column `j`. -/
@[expose] public def cscEntry (M : CscMat) (i : Fin M.n) (j : Fin M.p) : Rat :=
  finSum fun k : Fin M.nnz =>
    if M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ ∧ M.rowIdx k = i.val then
      f64ValRat (M.valsBits k)
    else 0

/-- Sparse column dot product `∑_{k ∈ [colPtr[j], colPtr[j+1])} vals[k] * v[rowIdx[k]]`. -/
@[expose] public def cscColDot (M : CscMat) (j : Fin M.p) (v : RVec M.n) : Rat :=
  rangeSum (M.colPtr j.castSucc) (M.colPtr j.succ) fun k : Fin M.nnz =>
    if h : M.rowIdx k < M.n then f64ValRat (M.valsBits k) * v ⟨M.rowIdx k, h⟩ else 0

/-- Sparse column-accumulated mat-vec product `(X_csc * β)_i`. -/
@[expose] public def cscMatVec (M : CscMat) (β : RVec M.p) : RVec M.n :=
  fun i => finSum fun j : Fin M.p =>
    rangeSum (M.colPtr j.castSucc) (M.colPtr j.succ) fun k : Fin M.nnz =>
      if M.rowIdx k = i.val then f64ValRat (M.valsBits k) * β j else 0

/-- Sparse primal residual `y - ∑_j β_j * X_csc[:, j]`. -/
@[expose] public def cscPrimalRes (M : CscMat) (y : RVec M.n) (β : RVec M.p) : RVec M.n :=
  vecSub y (cscMatVec M β)

/-! ## 3. Core CSC Equivalence Theorems (`<= std3`) -/

public section

/-- Monotone chain along `colPtr`: `a ≤ b → colPtr[a] ≤ colPtr[b]`. -/
theorem csc_colPtr_le_of_le {M : CscMat} (hV : CscMatValid M)
    {a b : Fin (M.p + 1)} (hab : a.val ≤ b.val) :
    M.colPtr a ≤ M.colPtr b := by
  have aux : ∀ d : Nat, ∀ i : Nat, (hi : i + d < M.p + 1) →
      M.colPtr ⟨i, by omega⟩ ≤ M.colPtr ⟨i + d, hi⟩ := by
    intro d
    induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      have hstep := hV.ptrMono ⟨i + d, by omega⟩
      have hprev := ih i (by omega)
      exact Nat.le_trans hprev hstep
  have h := aux (b.val - a.val) a.val (by omega)
  have hba : a.val + (b.val - a.val) = b.val := by omega
  simpa [hba] using h

/-- Every column pointer is bounded by `nnz`. -/
theorem csc_colPtr_le_nnz {M : CscMat} (hV : CscMatValid M) (a : Fin (M.p + 1)) :
    M.colPtr a ≤ M.nnz := by
  have h := csc_colPtr_le_of_le hV (a := a) (b := ⟨M.p, Nat.lt_succ_self _⟩)
    (Nat.le_of_lt_succ a.isLt)
  rwa [hV.ptrLast] at h

/-- Slice form of the sparse column dot product over `Fin (colPtr[j+1] - colPtr[j])`. -/
@[expose] public def cscColDotSlice (M : CscMat) (hV : CscMatValid M)
    (j : Fin M.p) (v : RVec M.n) : Rat :=
  let c0 := M.colPtr j.castSucc
  let c1 := M.colPtr j.succ
  have hc1 : c1 ≤ M.nnz := csc_colPtr_le_nnz hV j.succ
  finSum fun t : Fin (c1 - c0) =>
    let k : Fin M.nnz := ⟨c0 + t.val, by omega⟩
    f64ValRat (M.valsBits k) * v ⟨M.rowIdx k, hV.rowLt k⟩

/-- Adjacent strict monotonicity within a column implies pairwise strict monotonicity. -/
theorem csc_rowStrict_of_adj {M : CscMat}
    (hadj : ∀ (j : Fin M.p) (k : Nat) (hk1 : k + 1 < M.nnz),
      M.colPtr j.castSucc ≤ k → k + 1 < M.colPtr j.succ →
      M.rowIdx ⟨k, by omega⟩ < M.rowIdx ⟨k + 1, hk1⟩) :
    ∀ (j : Fin M.p) (k1 k2 : Fin M.nnz),
      M.colPtr j.castSucc ≤ k1.val → k1.val < k2.val → k2.val < M.colPtr j.succ →
      M.rowIdx k1 < M.rowIdx k2 := by
  intro j k1 k2 hc0 hlt hc1
  have aux : ∀ d : Nat, ∀ a : Nat, (ha : a + d + 1 < M.nnz) →
      M.colPtr j.castSucc ≤ a → a + d + 1 < M.colPtr j.succ →
      M.rowIdx ⟨a, by omega⟩ < M.rowIdx ⟨a + d + 1, ha⟩ := by
    intro d
    induction d with
    | zero =>
      intro a ha hlo hhi
      exact hadj j a ha hlo hhi
    | succ d ih =>
      intro a ha hlo hhi
      have hprev := ih a (by omega) hlo (by omega)
      have hstep := hadj j (a + d + 1) ha (by omega) hhi
      exact Nat.lt_trans hprev hstep
  have hd : k1.val + (k2.val - k1.val - 1) + 1 = k2.val := by omega
  have h := aux (k2.val - k1.val - 1) k1.val (by omega) hc0 (by omega)
  simpa [hd] using h

/-- **Theorem 1 (`csc_row_unique`)**: Strictly increasing `rowIdx` guarantees at most one
non-zero index `k ∈ [colPtr[j], colPtr[j+1])` with `rowIdx[k] = i`. -/
public theorem csc_row_unique {M : CscMat} (hV : CscMatValid M)
    (j : Fin M.p) (k1 k2 : Fin M.nnz)
    (hk1 : M.colPtr j.castSucc ≤ k1.val ∧ k1.val < M.colPtr j.succ)
    (hk2 : M.colPtr j.castSucc ≤ k2.val ∧ k2.val < M.colPtr j.succ)
    (hrow : M.rowIdx k1 = M.rowIdx k2) : k1 = k2 := by
  apply Fin.ext
  by_cases hlt : k1.val < k2.val
  · have := hV.rowStrict j k1 k2 hk1.1 hlt hk2.2
    omega
  · by_cases hgt : k2.val < k1.val
    · have := hV.rowStrict j k2 k1 hk2.1 hgt hk1.2
      omega
    · omega

/-- Evaluation of `cscEntry M i j` at a present entry `k ∈ [colPtr[j], colPtr[j+1])`. -/
public theorem cscEntry_eq_val {M : CscMat} (hV : CscMatValid M)
    (i : Fin M.n) (j : Fin M.p) (k0 : Fin M.nnz)
    (hk0 : M.colPtr j.castSucc ≤ k0.val ∧ k0.val < M.colPtr j.succ)
    (hrow : M.rowIdx k0 = i.val) :
    cscEntry M i j = f64ValRat (M.valsBits k0) := by
  unfold cscEntry
  rw [← finSum_ite_eq k0 (f64ValRat (M.valsBits k0))]
  refine finSum_congr fun k => ?_
  by_cases heq : k = k0
  · subst heq; simp [hk0.1, hk0.2, hrow]
  · have hcond : ¬(M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ ∧ M.rowIdx k = i.val) := by
      intro h
      exact heq (csc_row_unique hV j k k0 ⟨h.1, h.2.1⟩ hk0 (h.2.2.trans hrow.symm))
    simp [heq, hcond]

/-- Evaluation of `cscEntry M i j` when row `i` is absent from column `j`. -/
public theorem cscEntry_eq_zero {M : CscMat}
    (i : Fin M.n) (j : Fin M.p)
    (habs : ∀ k : Fin M.nnz, M.colPtr j.castSucc ≤ k.val → k.val < M.colPtr j.succ →
      M.rowIdx k ≠ i.val) :
    cscEntry M i j = 0 := by
  unfold cscEntry
  rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
    by_cases h : M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ ∧ M.rowIdx k = i.val
    · exact absurd h.2.2 (habs k h.1 h.2.1)
    · simp [h]), finSum_zero]

/-- **Theorem 2 (`finSum_eq_csc_sum`)**: Exact equality between the dense inner product
`dot (fun i => cscEntry M i j) v` and the sparse column sum `cscColDot M j v`. -/
public theorem finSum_eq_csc_sum {M : CscMat} (hV : CscMatValid M)
    (j : Fin M.p) (v : RVec M.n) :
    dot (fun i => cscEntry M i j) v = cscColDot M j v := by
  unfold dot cscEntry cscColDot rangeSum
  have h1 : (finSum fun i : Fin M.n =>
      (finSum fun k : Fin M.nnz =>
        if M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ ∧ M.rowIdx k = i.val then
          f64ValRat (M.valsBits k)
        else 0) * v i) =
      finSum fun i : Fin M.n => finSum fun k : Fin M.nnz =>
        if M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ ∧ M.rowIdx k = i.val then
          f64ValRat (M.valsBits k) * v i
        else 0 := by
    refine finSum_congr fun i => ?_
    have hmul := finSum_mul_left (v i) (fun k : Fin M.nnz =>
      if M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ ∧ M.rowIdx k = i.val then
        f64ValRat (M.valsBits k)
      else 0)
    have hcomm : (finSum fun k : Fin M.nnz =>
        if M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ ∧ M.rowIdx k = i.val then
          f64ValRat (M.valsBits k)
        else 0) * v i =
      v i * finSum (fun k : Fin M.nnz =>
        if M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ ∧ M.rowIdx k = i.val then
          f64ValRat (M.valsBits k)
        else 0) := by grind
    rw [hcomm, ← hmul]
    refine finSum_congr fun k => ?_
    split <;> grind
  rw [h1, finSum_swap]
  refine finSum_congr fun k => ?_
  by_cases hr : M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ
  · have hlt : M.rowIdx k < M.n := hV.rowLt k
    let i0 : Fin M.n := ⟨M.rowIdx k, hlt⟩
    rw [ite_eq_left hr]
    dsimp only
    rw [dite_eq_left hlt]
    rw [← finSum_ite_eq i0 (f64ValRat (M.valsBits k) * v i0)]
    refine finSum_congr fun i => ?_
    by_cases hi : i = i0
    · subst hi; simp [hr, i0]
    · have hne : M.rowIdx k ≠ i.val := fun hv => hi (Fin.ext (by dsimp [i0]; omega))
      simp [hr, hi, hne]
  · rw [ite_eq_right hr]
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by
      have hcond : ¬(M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ ∧ M.rowIdx k = i.val) :=
        fun h => hr ⟨h.1, h.2.1⟩
      simp [hcond]), finSum_zero]

/-- Slice corollary: dense `dot (col X j) v` equals the indexed `Fin (colPtr[j+1] - colPtr[j])`
sparse loop sum `cscColDotSlice`. -/
public theorem finSum_eq_csc_sum_slice {M : CscMat} (hV : CscMatValid M)
    (j : Fin M.p) (v : RVec M.n) :
    dot (fun i => cscEntry M i j) v = cscColDotSlice M hV j v := by
  rw [finSum_eq_csc_sum hV j v]
  unfold cscColDot cscColDotSlice
  have hc0 : M.colPtr j.castSucc ≤ M.colPtr j.succ := hV.ptrMono j
  have hc1 : M.colPtr j.succ ≤ M.nnz := csc_colPtr_le_nnz hV j.succ
  rw [← finSum_slice_eq_rangeSum hc0 hc1]
  refine finSum_congr fun t => ?_
  let k : Fin M.nnz := ⟨M.colPtr j.castSucc + t.val, by omega⟩
  dsimp only
  rw [dite_eq_left (hV.rowLt k)]

/-- **Theorem 3 (`csc_primal_res_eq`)**: Sparse primal residual `y - ∑_j β_j * X_csc[:, j]`
equals the dense residual `y - X * β` entry-by-entry. -/
public theorem csc_primal_res_eq {M : CscMat} (y : RVec M.n) (β : RVec M.p) :
    cscPrimalRes M y β = vecSub y (fun i => finSum fun j => cscEntry M i j * β j) := by
  funext i
  unfold cscPrimalRes vecSub cscMatVec cscEntry rangeSum
  congr 1
  refine finSum_congr fun j => ?_
  have hmul := finSum_mul_left (β j) (fun k : Fin M.nnz =>
    if M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ ∧ M.rowIdx k = i.val then
      f64ValRat (M.valsBits k)
    else 0)
  have hcomm : (finSum fun k : Fin M.nnz =>
      if M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ ∧ M.rowIdx k = i.val then
        f64ValRat (M.valsBits k)
      else 0) * β j =
    β j * finSum (fun k : Fin M.nnz =>
      if M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ ∧ M.rowIdx k = i.val then
        f64ValRat (M.valsBits k)
      else 0) := by grind
  rw [hcomm, ← hmul]
  refine finSum_congr fun k => ?_
  by_cases hr : M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ
  · by_cases hi : M.rowIdx k = i.val
    · simp [hr, hi]; grind
    · simp [hr, hi]
  · have hcond : ¬(M.colPtr j.castSucc ≤ k.val ∧ k.val < M.colPtr j.succ ∧ M.rowIdx k = i.val) :=
      fun h => hr ⟨h.1, h.2.1⟩
    simp [hr, hcond]

/-! ## 4. `BWN2` Wire Decoders into `UnifiedProb` -/

/-- Extract the raw `CscMat` from a `BWN2` 64-bit word list at header dimensions `(n, p, nnz)`. -/
@[expose] public def extractCscMat (pws : List (BitVec 64)) (n p nnz : Nat) : CscMat :=
  let offColPtr := 8
  let offRowIdx := offColPtr + (p + 1)
  let offVals := offRowIdx + bwenAlign8 (nnz * 4) / 8
  { n := n
    p := p
    nnz := nnz
    colPtr := fun j => (pws.getD (offColPtr + j.val) 0#64).toNat
    rowIdx := fun k => getU32Word pws offRowIdx k.val
    valsBits := fun k => pws.getD (offVals + k.val) 0#64 }

/-- Computable boolean validator for `CscMatValid`. -/
@[expose] public def checkCscMatValid (M : CscMat) : Bool :=
  decide (M.colPtr ⟨0, Nat.zero_lt_succ _⟩ = 0) &&
  decide (M.colPtr ⟨M.p, Nat.lt_succ_self _⟩ = M.nnz) &&
  (List.finRange M.p).all (fun j => decide (M.colPtr j.castSucc ≤ M.colPtr j.succ)) &&
  (List.finRange M.nnz).all (fun k =>
    decide (M.rowIdx k < M.n) && f64IsFinite (M.valsBits k)) &&
  (List.finRange M.p).all (fun j =>
    (List.finRange M.nnz).all (fun k =>
      if h : M.colPtr j.castSucc ≤ k.val ∧ k.val + 1 < M.colPtr j.succ ∧ k.val + 1 < M.nnz then
        decide (M.rowIdx k < M.rowIdx ⟨k.val + 1, h.2.2⟩)
      else true))

theorem checkCscMatValid_sound {M : CscMat} (h : checkCscMatValid M = true) :
    CscMatValid M := by
  unfold checkCscMatValid at h
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  have h4 := Bool.and_eq_true_iff.mp h3.1
  have hptr0 : M.colPtr ⟨0, Nat.zero_lt_succ _⟩ = 0 := of_decide_eq_true h4.1
  have hptrLast : M.colPtr ⟨M.p, Nat.lt_succ_self _⟩ = M.nnz := of_decide_eq_true h4.2
  have hptrMono : ∀ j : Fin M.p, M.colPtr j.castSucc ≤ M.colPtr j.succ := fun j =>
    of_decide_eq_true (checkAllFin_sound _ h3.2 j)
  have hrowLt : ∀ k : Fin M.nnz, M.rowIdx k < M.n := fun k =>
    of_decide_eq_true (Bool.and_eq_true_iff.mp (checkAllFin_sound _ h2.2 k)).1
  have hvalsFin : ∀ k : Fin M.nnz, f64IsFinite (M.valsBits k) = true := fun k =>
    (Bool.and_eq_true_iff.mp (checkAllFin_sound _ h2.2 k)).2
  have hadj : ∀ (j : Fin M.p) (k : Nat) (hk1 : k + 1 < M.nnz),
      M.colPtr j.castSucc ≤ k → k + 1 < M.colPtr j.succ →
      M.rowIdx ⟨k, by omega⟩ < M.rowIdx ⟨k + 1, hk1⟩ := by
    intro j k hk1 hlo hhi
    have hj := checkAllFin_sound _ h1.2 j
    have hk := checkAllFin_sound _ hj ⟨k, by omega⟩
    have hcond : M.colPtr j.castSucc ≤ k ∧ k + 1 < M.colPtr j.succ ∧ k + 1 < M.nnz :=
      ⟨hlo, hhi, hk1⟩
    simp only [hcond, and_self, ↓reduceDIte] at hk
    exact of_decide_eq_true hk
  exact {
    ptr0 := hptr0
    ptrLast := hptrLast
    ptrMono := hptrMono
    rowLt := hrowLt
    rowStrict := csc_rowStrict_of_adj hadj
    valsFinite := hvalsFin
  }

/-- Decode and validate a `BWN2` flat 64-bit word list into the **exact same `UnifiedProb`**
as `BWN1` (`decodeProbWords`), matching `bwen2_parse_prob_bytes` + `bwen2_validate_csc`. -/
@[expose] public def decodeBwn2ProbWords (pws : List (BitVec 64)) : Option UnifiedProb :=
  if hlen8 : pws.length < 8 then none
  else
    let magic := pws.getD 0 0#64
    let ver := pws.getD 1 0#64
    let n := (pws.getD 2 0#64).toNat
    let p := (pws.getD 3 0#64).toNat
    let ng := (pws.getD 4 0#64).toNat
    let nnz := (pws.getD 5 0#64).toNat
    let flags := pws.getD 6 0#64
    let totalBytes := (pws.getD 7 0#64).toNat
    let expected := bwen2ProbBytesSize n p ng nnz
    if hhdr : magic = bwen2WireMagic ∧ ver = bwen2WireVersion ∧ flags = 0#64 ∧
        1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim ∧ ng ≤ p ∧ nnz ≤ n * p ∧
        expected ≠ 0 ∧ totalBytes = expected ∧ pws.length * 8 = expected then
      let M := extractCscMat pws n p nnz
      let offY := 8 + (p + 1) + bwenAlign8 (nnz * 4) / 8 + nnz
      let offLp := offY + n
      let offLn := offLp + p
      let offRho := offLn + p
      let offLo := offRho + p
      let offHi := offLo + p
      let offGPtr := offHi + p
      let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
      let offGW := offGKind + bwenAlign8 (ng * 4) / 8
      let effNg := if ng == 0 then 1 else ng
      let cscOk := checkCscMatValid M
      let yOk := (List.finRange n).all fun i => f64IsFinite (pws.getD (offY + i.val) 0#64)
      let lpOk := (List.finRange p).all fun j =>
        let w := pws.getD (offLp + j.val) 0#64
        f64IsFinite w && decide (0 ≤ f64ValRat w)
      let lnOk := (List.finRange p).all fun j =>
        let w := pws.getD (offLn + j.val) 0#64
        f64IsFinite w && decide (0 ≤ f64ValRat w)
      let rhoOk := (List.finRange p).all fun j =>
        let w := pws.getD (offRho + j.val) 0#64
        f64IsFinite w && decide (0 ≤ f64ValRat w)
      let loFn : Fin p → Option (Option Rat) :=
        fun j => decodeLoBound (pws.getD (offLo + j.val) 0#64)
      let hiFn : Fin p → Option (Option Rat) :=
        fun j => decodeHiBound (pws.getD (offHi + j.val) 0#64)
      let boxOk := (List.finRange p).all fun j =>
        match loFn j, hiFn j with
        | some l, some h => optBoundLe l h
        | _, _ => false
      let gPtrFn : Fin (effNg + 1) → Nat := fun k =>
        if ng == 0 then (if k.val == 0 then 0 else p)
        else getU32Word pws offGPtr k.val
      let gKindOpt : Fin effNg → Option BlockKind := fun g =>
        if ng == 0 then some .bwen
        else decodeBlockKind (getU32Word pws offGKind g.val)
      let gWFn : Fin effNg → Rat := fun g =>
        if ng == 0 then 0
        else f64ValRat (pws.getD (offGW + g.val) 0#64)
      let grpOk :=
        decide (gPtrFn ⟨0, Nat.zero_lt_succ _⟩ = 0) &&
        decide (gPtrFn ⟨effNg, Nat.lt_succ_self _⟩ = p) &&
        (List.finRange effNg).all (fun g =>
          decide (gPtrFn g.castSucc < gPtrFn g.succ) &&
          (gKindOpt g).isSome &&
          (if ng == 0 then true
           else let w := pws.getD (offGW + g.val) 0#64
                f64IsFinite w && decide (0 ≤ f64ValRat w)))
      if hval : cscOk = true ∧ yOk = true ∧ lpOk = true ∧ lnOk = true ∧ rhoOk = true ∧
          boxOk = true ∧ grpOk = true then
        have hlp_all : ∀ j : Fin p, 0 ≤ f64ValRat (pws.getD (offLp + j.val) 0#64) := fun j => by
          have hj := checkAllFin_sound _ hval.2.2.1 j
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2
        have hln_all : ∀ j : Fin p, 0 ≤ f64ValRat (pws.getD (offLn + j.val) 0#64) := fun j => by
          have hj := checkAllFin_sound _ hval.2.2.2.1 j
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2
        have hrho_all : ∀ j : Fin p, 0 ≤ f64ValRat (pws.getD (offRho + j.val) 0#64) := fun j => by
          have hj := checkAllFin_sound _ hval.2.2.2.2.1 j
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2
        have hbox_all : ∀ j : Fin p, optBoundLe ((loFn j).getD none) ((hiFn j).getD none) = true :=
          fun j => by
            have hj := checkAllFin_sound _ hval.2.2.2.2.2.1 j
            cases hl : loFn j <;> cases hh : hiFn j <;> simp [hl, hh] at hj ⊢
            exact hj
        have hgrp := hval.2.2.2.2.2.2
        have hgp1 := Bool.and_eq_true_iff.mp hgrp
        have hgp0 := Bool.and_eq_true_iff.mp hgp1.1
        have hg0_eq : gPtrFn ⟨0, Nat.zero_lt_succ _⟩ = 0 := of_decide_eq_true hgp0.1
        have hgl_eq : gPtrFn ⟨effNg, Nat.lt_succ_self _⟩ = p := of_decide_eq_true hgp0.2
        have hgmono : ∀ g : Fin effNg, gPtrFn g.castSucc < gPtrFn g.succ := fun g => by
          have hg := checkAllFin_sound _ hgp1.2 g
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1).1
        have hgw_nn : ∀ g : Fin effNg, 0 ≤ gWFn g := fun g => by
          have hg := checkAllFin_sound _ hgp1.2 g
          have hg3 := (Bool.and_eq_true_iff.mp hg).2
          dsimp only [gWFn]
          by_cases hng0 : (ng == 0) = true
          · simp [hng0]
          · simp only [hng0] at hg3
            simp only [hng0, Bool.false_eq_true, ↓reduceIte]
            exact of_decide_eq_true (Bool.and_eq_true_iff.mp hg3).2
        some {
          n := n
          p := p
          ng := ng
          hn := ⟨hhdr.2.2.2.1, hhdr.2.2.2.2.1⟩
          hp := ⟨hhdr.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.1⟩
          hng := hhdr.2.2.2.2.2.2.2.1
          X := fun i j => cscEntry M i j
          y := fun i => f64ValRat (pws.getD (offY + i.val) 0#64)
          lamPos := fun j => f64ValRat (pws.getD (offLp + j.val) 0#64)
          lamNeg := fun j => f64ValRat (pws.getD (offLn + j.val) 0#64)
          rho := fun j => f64ValRat (pws.getD (offRho + j.val) 0#64)
          lo := fun j => (loFn j).getD none
          hi := fun j => (hiFn j).getD none
          hlamPos := hlp_all
          hlamNeg := hln_all
          hrho := hrho_all
          hbox := hbox_all
          gPtr := gPtrFn
          gKind := fun g => (gKindOpt g).getD .bwen
          gWeight := gWFn
          hgPtr0 := hg0_eq
          hgPtrLast := hgl_eq
          hgPtrMono := hgmono
          hgWeight := hgw_nn
        }
      else none
    else none

/-- Decode and validate a raw little-endian `BWN2` byte buffer into `UnifiedProb`. -/
@[expose] public def decodeBwn2ProbBytes (bs : List UInt8) : Option UnifiedProb :=
  match bytesToWords64 bs with
  | some pws => decodeBwn2ProbWords pws
  | none => none

end

/-! ## 5. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 csc_row_unique
#assert_std3 cscEntry_eq_val
#assert_std3 cscEntry_eq_zero
#assert_std3 finSum_eq_csc_sum
#assert_std3 finSum_eq_csc_sum_slice
#assert_std3 csc_primal_res_eq
#assert_std3 checkCscMatValid_sound

end LeanQbe.T.Examples.NumOpt.Spec
