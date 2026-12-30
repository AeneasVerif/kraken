/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.LimbGrind

/-!
# Reflective Multi-Limb Carry-Chain Polynomial Certificate (`KrakenKit.LimbPolyCert`)

Kernel-fast, zero-TCB (`<= std3`), zero-`omega`-explosion reflective checker for multi-limb
carry-chain polynomial identities over `Int` (32-bit radix `2^32` and general bit splits):
1. `SparsePoly` normalized sorted monomial representation (`List (Int × List Nat)`) with
   structurally recursive `O(T log N)` binary-bucket merge + cancellation.
2. `CarryEq` covering elementary 32-bit hardware carry/borrow/WMAC/bit-split/linear identities:
   `mul32`, `addc32`, `subb32`, `wmac32`, `splitBit`, and `linEq`.
3. `checkCarryElim` + master soundness theorem `evalPoly_eq_of_checkCarryElim` verifying
   `∑ (w_i * 2^(32 * k_i)) * eq_i = lhs - rhs` symbolically without `ring`/`omega` blowup.
4. Multi-limb radix-`2^32` builders (`limbsPoly32`, `prodLimbsPoly32`) and live tests including
   full 8×8 Comba/operand-scanning multiplication + 8×8 SOS Montgomery reduction
   (`A * B + Q * P = 2^256 * Out`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open LeanQbe.T.LimbGrind

@[expose] public section

/-! ## 1. `SparsePoly` & Binary-Bucket Reflective Normalization -/

/-- Sorted product of variable indices representing a monomial. -/
abbrev Mono := List Nat

/-- Sparse multivariate integer polynomial: list of `(coeff, monomial)` pairs. -/
abbrev SparsePoly := List (Int × List Nat)

/-- Kernel-fast `2 ^ (32 * k)` in `Nat` using `k` GMP multiplies (no `exponentiation.threshold`). -/
noncomputable def pow2Radix32 : Nat → Nat
  | 0 => 1
  | k + 1 => 4294967296 * pow2Radix32 k

/-- Kernel-fast `2 ^ k` in `Int` without hitting `exponentiation.threshold`. -/
noncomputable def pow2Int (k : Nat) : Int :=
  Int.ofNat (pow2Radix32 (k / 32) * (2 ^ (k % 32)))

/-- Kernel-fast zero test on `Int` without typeclass dispatch. -/
noncomputable def isZeroInt : Int → Bool
  | .ofNat 0 => true
  | _ => false

/-- Evaluate a monomial under variable assignment `env : Nat → Int`. -/
noncomputable def evalMono (env : Nat → Int) : Mono → Int
  | [] => 1
  | v :: vs => env v * evalMono env vs

/-- Evaluate a `SparsePoly` under variable assignment `env : Nat → Int`. -/
noncomputable def evalPoly (env : Nat → Int) : SparsePoly → Int
  | [] => 0
  | (c, m) :: rest => c * evalMono env m + evalPoly env rest

/-- Lexicographic comparison on monomials using native `Nat.beq`/`Nat.ble`. -/
noncomputable def cmpMono : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if Nat.beq a b then cmpMono as bs
    else if Nat.ble a b then .lt
    else .gt

/-- Insert a variable index into a sorted monomial. -/
noncomputable def insertNat (x : Nat) : Mono → Mono
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertNat x ys

/-- Sort a monomial's variable indices into ascending canonical order. -/
noncomputable def sortMono : Mono → Mono
  | [] => []
  | x :: xs => insertNat x (sortMono xs)

/-- Scale every coefficient of a `SparsePoly` by `s` (dropping zeros). -/
noncomputable def scalePolyAux (s : Int) : SparsePoly → SparsePoly
  | [] => []
  | (c, m) :: rest =>
    let cs := s * c
    if isZeroInt cs then scalePolyAux s rest else (cs, m) :: scalePolyAux s rest

/-- Scale a `SparsePoly` by `s` with O(1) zero short-circuit. -/
noncomputable def scalePoly (s : Int) (p : SparsePoly) : SparsePoly :=
  if isZeroInt s then [] else scalePolyAux s p

/-- Negate a `SparsePoly`. -/
noncomputable def negPoly (p : SparsePoly) : SparsePoly := scalePoly (-1) p

/-- Structurally recursive inner step for `mergePoly` (zero `WellFounded.fix`). -/
noncomputable def mergeStep (c1 : Int) (m1 : Mono) (recP : SparsePoly → SparsePoly) :
    SparsePoly → SparsePoly
  | [] => (c1, m1) :: recP []
  | (c2, m2) :: q =>
    match cmpMono m1 m2 with
    | .lt => (c1, m1) :: recP ((c2, m2) :: q)
    | .gt => (c2, m2) :: mergeStep c1 m1 recP q
    | .eq =>
      let c := c1 + c2
      if isZeroInt c then recP q else (c, m1) :: recP q

/-- Merge two sorted `SparsePoly`s, coalescing equal monomials and dropping zero terms. -/
noncomputable def mergePoly : SparsePoly → SparsePoly → SparsePoly
  | [], q => q
  | (c1, m1) :: p, q => mergeStep c1 m1 (mergePoly p) q

/-- Structurally recursive binary-counter bucket insertion for `O(T log N)` polynomial sums. -/
noncomputable def addBucket (p : SparsePoly) : List SparsePoly → List SparsePoly
  | [] => [p]
  | [] :: bs => p :: bs
  | b :: bs => [] :: addBucket (mergePoly p b) bs

/-- Collapse all binary buckets into a single merged `SparsePoly`. -/
noncomputable def finishBuckets : List SparsePoly → SparsePoly
  | [] => []
  | b :: bs => mergePoly b (finishBuckets bs)

/-- Feed all terms of `p` into binary buckets with sorted monomials and zero filtering. -/
noncomputable def normalizePolyAux : SparsePoly → List SparsePoly → List SparsePoly
  | [], acc => acc
  | (c, m) :: rest, acc =>
    let acc' := if isZeroInt c then acc else addBucket [(c, sortMono m)] acc
    normalizePolyAux rest acc'

/-- Canonicalize an arbitrary `SparsePoly` into sorted, coalesced, zero-free form. -/
noncomputable def normalizePoly (p : SparsePoly) : SparsePoly :=
  finishBuckets (normalizePolyAux p [])

private noncomputable def evalBuckets (env : Nat → Int) : List SparsePoly → Int
  | [] => 0
  | b :: bs => evalPoly env b + evalBuckets env bs

private theorem pow2Radix32_eq : ∀ k : Nat, pow2Radix32 k = 2 ^ (32 * k)
  | 0 => rfl
  | k + 1 => by
    rw [pow2Radix32, pow2Radix32_eq k, show 32 * (k + 1) = 32 + 32 * k by omega, Nat.pow_add]

private theorem pow2Radix32_int (k : Nat) : Int.ofNat (pow2Radix32 k) = (2 ^ (32 * k) : Int) := by
  rw [pow2Radix32_eq]
  exact_mod_cast rfl

theorem pow2Int_eq (k : Nat) : pow2Int k = (2 : Int) ^ k := by
  unfold pow2Int
  rw [pow2Radix32_eq, ← Nat.pow_add, Nat.div_add_mod]
  exact_mod_cast rfl

private theorem isZeroInt_eq_zero {c : Int} (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ => cases h

private theorem cmpMono_eq : ∀ {m1 m2 : Mono}, cmpMono m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [cmpMono] at h
  | _ :: _, [], h => by simp [cmpMono] at h
  | a :: as, b :: bs, h => by
    unfold cmpMono at h
    cases hab : Nat.beq a b
    · rw [hab] at h
      cases hle : Nat.ble a b <;> simp [hle] at h
    · rw [hab] at h
      rw [Nat.eq_of_beq_eq_true hab, cmpMono_eq h]

private theorem evalMono_insertNat (env : Nat → Int) (x : Nat) :
    ∀ m : Mono, evalMono env (insertNat x m) = env x * evalMono env m
  | [] => by simp [insertNat, evalMono]
  | y :: ys => by
    unfold insertNat
    cases Nat.ble x y <;> simp [evalMono, evalMono_insertNat env x ys, Int.mul_left_comm]

theorem evalMono_sortMono (env : Nat → Int) :
    ∀ m : Mono, evalMono env (sortMono m) = evalMono env m
  | [] => rfl
  | x :: xs => by simp [sortMono, evalMono, evalMono_insertNat, evalMono_sortMono env xs]

theorem evalPoly_append (env : Nat → Int) :
    ∀ p q : SparsePoly, evalPoly env (p ++ q) = evalPoly env p + evalPoly env q
  | [], q => by simp [evalPoly]
  | (c, m) :: rest, q => by
    simp only [List.cons_append, evalPoly, evalPoly_append env rest q, Int.add_assoc]

private theorem evalPoly_scalePolyAux (env : Nat → Int) (s : Int) :
    ∀ p : SparsePoly, evalPoly env (scalePolyAux s p) = s * evalPoly env p
  | [] => by simp [scalePolyAux, evalPoly]
  | (c, m) :: rest => by
    unfold scalePolyAux
    dsimp only
    cases hz : isZeroInt (s * c)
    · simp only [evalPoly, evalPoly_scalePolyAux env s rest, Bool.false_eq_true, ↓reduceIte]
      grind
    · have h0 := isZeroInt_eq_zero hz
      simp only [evalPoly, evalPoly_scalePolyAux env s rest, ↓reduceIte]
      grind

theorem evalPoly_scalePoly (env : Nat → Int) (s : Int) (p : SparsePoly) :
    evalPoly env (scalePoly s p) = s * evalPoly env p := by
  unfold scalePoly
  cases hz : isZeroInt s
  · exact evalPoly_scalePolyAux env s p
  · rw [isZeroInt_eq_zero hz]
    simp [evalPoly]

theorem evalPoly_negPoly (env : Nat → Int) (p : SparsePoly) :
    evalPoly env (negPoly p) = -evalPoly env p := by
  simp [negPoly, evalPoly_scalePoly]

private theorem evalPoly_mergeStep (env : Nat → Int) (c1 : Int) (m1 : Mono)
    (p : SparsePoly) (recP : SparsePoly → SparsePoly)
    (hrec : ∀ q, evalPoly env (recP q) = evalPoly env p + evalPoly env q) :
    ∀ q : SparsePoly,
      evalPoly env (mergeStep c1 m1 recP q) =
        c1 * evalMono env m1 + evalPoly env p + evalPoly env q
  | [] => by
    simp only [mergeStep, evalPoly, hrec []]
    grind
  | (c2, m2) :: q => by
    unfold mergeStep
    cases hcmp : cmpMono m1 m2 with
    | lt =>
      simp only [evalPoly, hrec ((c2, m2) :: q)]
      grind
    | gt =>
      simp only [evalPoly, evalPoly_mergeStep env c1 m1 p recP hrec q]
      grind
    | eq =>
      have hm := cmpMono_eq hcmp
      subst hm
      dsimp only
      cases hz : isZeroInt (c1 + c2)
      · simp only [evalPoly, hrec q, Bool.false_eq_true, ↓reduceIte]
        grind
      · have h0 := isZeroInt_eq_zero hz
        simp only [evalPoly, hrec q, ↓reduceIte]
        grind

theorem evalPoly_mergePoly (env : Nat → Int) :
    ∀ p q : SparsePoly, evalPoly env (mergePoly p q) = evalPoly env p + evalPoly env q
  | [], q => by simp [mergePoly, evalPoly]
  | (c1, m1) :: p, q => by
    simp only [mergePoly, evalPoly, evalPoly_mergeStep env c1 m1 p (mergePoly p)
      (evalPoly_mergePoly env p) q]

private theorem evalBuckets_addBucket (env : Nat → Int) :
    ∀ (p : SparsePoly) (bs : List SparsePoly),
      evalBuckets env (addBucket p bs) = evalPoly env p + evalBuckets env bs
  | p, [] => by simp [addBucket, evalBuckets]
  | p, [] :: bs => by simp [addBucket, evalBuckets, evalPoly]
  | p, (t :: ts) :: bs => by
    simp only [addBucket, evalBuckets, evalPoly,
      evalBuckets_addBucket env (mergePoly p (t :: ts)) bs, evalPoly_mergePoly]
    grind

private theorem evalPoly_finishBuckets (env : Nat → Int) :
    ∀ bs : List SparsePoly, evalPoly env (finishBuckets bs) = evalBuckets env bs
  | [] => rfl
  | b :: bs => by
    simp [finishBuckets, evalBuckets, evalPoly_mergePoly, evalPoly_finishBuckets env bs]

private theorem evalBuckets_normalizePolyAux (env : Nat → Int) :
    ∀ (p : SparsePoly) (acc : List SparsePoly),
      evalBuckets env (normalizePolyAux p acc) = evalPoly env p + evalBuckets env acc
  | [], acc => by simp [normalizePolyAux, evalPoly]
  | (c, m) :: rest, acc => by
    unfold normalizePolyAux
    dsimp only
    cases hz : isZeroInt c
    · simp only [Bool.false_eq_true, ↓reduceIte, evalBuckets_normalizePolyAux env rest,
        evalBuckets_addBucket, evalPoly, evalMono_sortMono]
      grind
    · rw [isZeroInt_eq_zero hz]
      simp only [↓reduceIte, evalBuckets_normalizePolyAux env rest, evalPoly]
      grind

theorem evalPoly_normalizePoly (env : Nat → Int) (p : SparsePoly) :
    evalPoly env (normalizePoly p) = evalPoly env p := by
  simp [normalizePoly, evalPoly_finishBuckets, evalBuckets_normalizePolyAux, evalBuckets]

/-! ## 2. `CarryEq` & Master Soundness Theorem `evalPoly_eq_of_checkCarryElim` -/

/-- Elementary 32-bit carry/borrow/WMAC/bit-split/linear equations for reflective elimination. -/
inductive CarryEq where
  /-- Widening 32×32 multiplication: `lo + 2^32 * hi = a * b`. -/
  | mul32 (lo hi a b : Nat)
  /-- Addition with carry: `s + 2^32 * c = a + b + cin`. -/
  | addc32 (s c a b cin : Nat)
  /-- Subtraction with borrow: `d = a - b - bin + 2^32 * brw`. -/
  | subb32 (d brw a b bin : Nat)
  /-- Widening multiply-accumulate: `lo + 2^32 * hi = a * b + w + cin`. -/
  | wmac32 (lo hi a b w cin : Nat)
  /-- Arbitrary `k`-bit split: `x = lo + 2^k * hi`. -/
  | splitBit (x lo hi k : Nat)
  /-- General polynomial/linear identity: `lhs = rhs`. -/
  | linEq (lhs rhs : SparsePoly)
  deriving DecidableEq, Repr

/-- Semantics of a `CarryEq` over `env : Nat → Int`. -/
def CarryEq.Holds (env : Nat → Int) : CarryEq → Prop
  | .mul32 lo hi a b => env lo + (2 ^ 32 : Int) * env hi = env a * env b
  | .addc32 s c a b cin => env s + (2 ^ 32 : Int) * env c = env a + env b + env cin
  | .subb32 d brw a b bin => env d = env a - env b - env bin + (2 ^ 32 : Int) * env brw
  | .wmac32 lo hi a b w cin => env lo + (2 ^ 32 : Int) * env hi = env a * env b + env w + env cin
  | .splitBit x lo hi k => env x = env lo + (2 ^ k : Int) * env hi
  | .linEq lhs rhs => evalPoly env lhs = evalPoly env rhs

/-- All equations in `eqs` hold under `env`. -/
def CarryEqsHold (env : Nat → Int) (eqs : List CarryEq) : Prop :=
  ∀ eq ∈ eqs, eq.Holds env

/-- Unnormalized polynomial `LHS - RHS` associated with a `CarryEq`. -/
noncomputable def carryEqRawPoly : CarryEq → SparsePoly
  | .mul32 lo hi a b => [(1, [lo]), (4294967296, [hi]), (-1, [a, b])]
  | .addc32 s c a b cin => [(1, [s]), (4294967296, [c]), (-1, [a]), (-1, [b]), (-1, [cin])]
  | .subb32 d brw a b bin => [(1, [d]), (-1, [a]), (1, [b]), (1, [bin]), (-4294967296, [brw])]
  | .wmac32 lo hi a b w cin =>
    [(1, [lo]), (4294967296, [hi]), (-1, [a, b]), (-1, [w]), (-1, [cin])]
  | .splitBit x lo hi k => [(1, [x]), (-1, [lo]), (-pow2Int k, [hi])]
  | .linEq lhs rhs => lhs ++ negPoly rhs

/-- Canonical normalized polynomial for a `CarryEq`. -/
noncomputable def carryEqPoly (eq : CarryEq) : SparsePoly :=
  normalizePoly (carryEqRawPoly eq)

theorem evalPoly_carryEqPoly_eq_zero {env : Nat → Int} {eq : CarryEq} (h : eq.Holds env) :
    evalPoly env (carryEqPoly eq) = 0 := by
  rw [carryEqPoly, evalPoly_normalizePoly]
  cases eq <;>
    simp_all [CarryEq.Holds, carryEqRawPoly, evalPoly, evalMono, pow2Int_eq,
      evalPoly_append, evalPoly_negPoly] <;>
    grind

/-- Accumulate `∑ (w_i * 2^(32 * k_i)) * carryEqPoly eq_i` into binary buckets. -/
noncomputable def accumCarryEqs :
    List CarryEq → List (Int × Nat) → List SparsePoly → Option (List SparsePoly)
  | [], [], acc => some acc
  | eq :: eqs, (w, k) :: ws, acc =>
    let acc' :=
      if isZeroInt w then acc
      else addBucket (scalePoly (w * Int.ofNat (pow2Radix32 k)) (carryEqPoly eq)) acc
    accumCarryEqs eqs ws acc'
  | _, _, _ => none

/-- Reflective carry-chain elimination checker: verifies
`∑ (w_i * 2^(32 * k_i)) * eq_i = lhs - rhs` as normalized `SparsePoly`. -/
noncomputable def checkCarryElim
    (eqs : List CarryEq) (weights : List (Int × Nat)) (lhs rhs : SparsePoly) : Bool :=
  let init := addBucket (negPoly (normalizePoly lhs)) (addBucket (normalizePoly rhs) [])
  match accumCarryEqs eqs weights init with
  | none => false
  | some acc => (finishBuckets acc).isEmpty

private theorem accumCarryEqs_eval (env : Nat → Int) :
    ∀ {eqs : List CarryEq} {ws : List (Int × Nat)} {acc out : List SparsePoly},
      CarryEqsHold env eqs →
      accumCarryEqs eqs ws acc = some out →
      evalBuckets env out = evalBuckets env acc
  | [], [], _, _, _, h => by
    simp only [accumCarryEqs, Option.some.injEq] at h
    exact congrArg (evalBuckets env) h.symm
  | [], _ :: _, _, _, _, h => by simp [accumCarryEqs] at h
  | _ :: _, [], _, _, _, h => by simp [accumCarryEqs] at h
  | eq :: eqs, (w, k) :: ws, _, _, heqs, h => by
    have heq := heqs eq List.mem_cons_self
    simp only [accumCarryEqs] at h
    rw [accumCarryEqs_eval env (fun e hm => heqs e (List.mem_cons_of_mem eq hm)) h]
    cases isZeroInt w
    · simp [evalBuckets_addBucket, evalPoly_scalePoly, evalPoly_carryEqPoly_eq_zero heq]
    · rfl

/-- **Master Soundness Theorem (`KrakenKit.LimbPolyCert`):**
If `checkCarryElim eqs weights lhs rhs = true` and every equation in `eqs` holds under `env`,
then `evalPoly env lhs = evalPoly env rhs` with zero `omega`/`ring` blowup (`<= std3`). -/
theorem evalPoly_eq_of_checkCarryElim (env : Nat → Int)
    (eqs : List CarryEq) (weights : List (Int × Nat)) (lhs rhs : SparsePoly)
    (heqs : CarryEqsHold env eqs)
    (hchk : checkCarryElim eqs weights lhs rhs = true) :
    evalPoly env lhs = evalPoly env rhs := by
  unfold checkCarryElim at hchk
  dsimp only at hchk
  split at hchk
  · cases hchk
  · rename_i acc hacc
    have hempty : finishBuckets acc = [] := by
      cases hfb : finishBuckets acc with
      | nil => rfl
      | cons _ _ => simp [hfb] at hchk
    have h0 : evalPoly env (finishBuckets acc) = 0 := by
      rw [hempty]
      rfl
    rw [evalPoly_finishBuckets, accumCarryEqs_eval env heqs hacc] at h0
    simp only [evalBuckets_addBucket, evalBuckets, evalPoly_negPoly, evalPoly_normalizePoly] at h0
    omega

/-! ## 3. Multi-Limb Radix-`2^32` Builders & `Nat` Equation Helpers -/

/-- Little-endian positional evaluation of radix-`2^32` variable limbs in `Int`. -/
noncomputable def evalLimbs32 (env : Nat → Int) : List Nat → Int
  | [] => 0
  | v :: vs => env v + (2 ^ 32 : Int) * evalLimbs32 env vs

/-- Construct a `SparsePoly` representing `2^(32 * shift) * evalLimbs32 env vars`. -/
noncomputable def limbsPoly32 : List Nat → (shift : Nat := 0) → SparsePoly
  | [], _ => []
  | v :: vs, shift => (Int.ofNat (pow2Radix32 shift), [v]) :: limbsPoly32 vs (shift + 1)

theorem evalPoly_limbsPoly32 (env : Nat → Int) :
    ∀ (vars : List Nat) (shift : Nat),
      evalPoly env (limbsPoly32 vars shift) = (2 ^ (32 * shift) : Int) * evalLimbs32 env vars
  | [], _ => by simp [limbsPoly32, evalPoly, evalLimbs32]
  | v :: vs, shift => by
    simp only [limbsPoly32, evalPoly, evalMono, evalLimbs32, pow2Radix32_int,
      evalPoly_limbsPoly32 env vs (shift + 1), Int.mul_one]
    rw [show 32 * (shift + 1) = 32 * shift + 32 by omega, Int.pow_add]
    grind

theorem evalLimbs32_eq_evalRadix (env : Nat → Int) :
    ∀ (vars xs : List Nat), vars.map env = xs.map Int.ofNat →
      evalLimbs32 env vars = (evalRadix (2 ^ 32) xs : Int)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | v :: vs, x :: xs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [evalLimbs32, evalRadix, h.1, evalLimbs32_eq_evalRadix env vs xs h.2,
      Int.natCast_add, Int.natCast_mul]
    rfl

/-- Helper multiplying variable `x` by radix-`2^32` limbs `ys` shifted by `shift`. -/
noncomputable def mulVarLimbsPoly32 (x : Nat) : List Nat → Nat → SparsePoly
  | [], _ => []
  | y :: ys, shift =>
    (Int.ofNat (pow2Radix32 shift), [x, y]) :: mulVarLimbsPoly32 x ys (shift + 1)

/-- Construct a `SparsePoly` for `2^(32 * shift) * (evalLimbs32 env xs * evalLimbs32 env ys)`. -/
noncomputable def prodLimbsPoly32 : List Nat → List Nat → (shift : Nat := 0) → SparsePoly
  | [], _, _ => []
  | x :: xs, ys, shift => mulVarLimbsPoly32 x ys shift ++ prodLimbsPoly32 xs ys (shift + 1)

private theorem evalPoly_mulVarLimbsPoly32 (env : Nat → Int) (x : Nat) :
    ∀ (ys : List Nat) (shift : Nat),
      evalPoly env (mulVarLimbsPoly32 x ys shift) =
        (2 ^ (32 * shift) : Int) * (env x * evalLimbs32 env ys)
  | [], _ => by simp [mulVarLimbsPoly32, evalPoly, evalLimbs32]
  | y :: ys, shift => by
    simp only [mulVarLimbsPoly32, evalPoly, evalMono, evalLimbs32, pow2Radix32_int,
      evalPoly_mulVarLimbsPoly32 env x ys (shift + 1), Int.mul_one]
    rw [show 32 * (shift + 1) = 32 * shift + 32 by omega, Int.pow_add]
    grind

theorem evalPoly_prodLimbsPoly32 (env : Nat → Int) :
    ∀ (xs ys : List Nat) (shift : Nat),
      evalPoly env (prodLimbsPoly32 xs ys shift) =
        (2 ^ (32 * shift) : Int) * (evalLimbs32 env xs * evalLimbs32 env ys)
  | [], ys, shift => by simp [prodLimbsPoly32, evalPoly, evalLimbs32]
  | x :: xs, ys, shift => by
    simp only [prodLimbsPoly32, evalPoly_append, evalPoly_mulVarLimbsPoly32,
      evalPoly_prodLimbsPoly32 env xs ys (shift + 1), evalLimbs32]
    rw [show 32 * (shift + 1) = 32 * shift + 32 by omega, Int.pow_add]
    grind

/-- Lift `Nat` `mul32` equation into `CarryEq.Holds`. -/
theorem CarryEq.holds_mul32_nat {env : Nat → Nat} {lo hi a b : Nat}
    (h : env lo + 2 ^ 32 * env hi = env a * env b) :
    CarryEq.Holds (fun i => (env i : Int)) (.mul32 lo hi a b) := by
  simp only [CarryEq.Holds]
  exact_mod_cast h

/-- Lift `Nat` `addc32` equation into `CarryEq.Holds`. -/
theorem CarryEq.holds_addc32_nat {env : Nat → Nat} {s c a b cin : Nat}
    (h : env s + 2 ^ 32 * env c = env a + env b + env cin) :
    CarryEq.Holds (fun i => (env i : Int)) (.addc32 s c a b cin) := by
  simp only [CarryEq.Holds]
  exact_mod_cast h

/-- Lift `Nat` `subb32` equation (`d + b + bin = a + 2^32 * brw`) into `CarryEq.Holds`. -/
theorem CarryEq.holds_subb32_nat {env : Nat → Nat} {d brw a b bin : Nat}
    (h : env d + env b + env bin = env a + 2 ^ 32 * env brw) :
    CarryEq.Holds (fun i => (env i : Int)) (.subb32 d brw a b bin) := by
  simp only [CarryEq.Holds]
  have hI : (env d : Int) + (env b : Int) + (env bin : Int) =
      (env a : Int) + (2 ^ 32 : Int) * (env brw : Int) := by exact_mod_cast h
  omega

/-- Lift `Nat` `wmac32` equation into `CarryEq.Holds`. -/
theorem CarryEq.holds_wmac32_nat {env : Nat → Nat} {lo hi a b w cin : Nat}
    (h : env lo + 2 ^ 32 * env hi = env a * env b + env w + env cin) :
    CarryEq.Holds (fun i => (env i : Int)) (.wmac32 lo hi a b w cin) := by
  simp only [CarryEq.Holds]
  exact_mod_cast h

/-- Lift `Nat` `splitBit` equation into `CarryEq.Holds`. -/
theorem CarryEq.holds_splitBit_nat {env : Nat → Nat} {x lo hi k : Nat}
    (h : env x = env lo + 2 ^ k * env hi) :
    CarryEq.Holds (fun i => (env i : Int)) (.splitBit x lo hi k) := by
  simp only [CarryEq.Holds]
  exact_mod_cast h

/-! ## 4. Live Tests: `subb32`/`splitBit`, 4×4 Comba, & Full 8×8 Mul + Montgomery Reduction -/

/-- Variable layout for 8×8 multiplication + 8×8 SOS Montgomery reduction (`A*B + Q*P = 2^256*Out`):
- `0`: constant zero (`env 0 = 0`)
- `1..8`: `A[0..7]`
- `9..16`: `B[0..7]`
- `17..24`: `P[0..7]`
- `25..32`: `Q[0..7]`
- `33..160`: `mulS (i, k)` (`i ∈ 1..8, k ∈ 0..15`, where `mulS 0 _ = 0` and `mulS 8 _ = T`)
- `161..224`: `mulC (i, j)` (`i ∈ 0..7, j ∈ 0..7`)
- `225..352`: `redS (i, k)` (`i ∈ 1..8, k ∈ 0..15`, where `redS 0 k = mulS 8 k`)
- `353..416`: `redC (i, j)` (`i ∈ 0..7, j ∈ 0..7`)
- `417..424`: `redCarry i` (`i ∈ 1..8`, where `redCarry 0 = 0`) -/
noncomputable def mont8A (i : Nat) : Nat := 1 + i
noncomputable def mont8B (j : Nat) : Nat := 9 + j
noncomputable def mont8P (j : Nat) : Nat := 17 + j
noncomputable def mont8Q (i : Nat) : Nat := 25 + i

noncomputable def mont8MulC (i j : Nat) : Nat := 161 + 8 * i + j

noncomputable def mont8MulS : Nat → Nat → Nat
  | 0, _ => 0
  | i + 1, k =>
    if k < i then mont8MulS i k
    else if k == i + 8 then mont8MulC i 7
    else if i + 8 < k then 0
    else 33 + 16 * i + k

noncomputable def mont8RedC (i j : Nat) : Nat := 353 + 8 * i + j

noncomputable def mont8RedCarry : Nat → Nat
  | 0 => 0
  | i + 1 => 417 + i

noncomputable def mont8RedS : Nat → Nat → Nat
  | 0, k => mont8MulS 8 k
  | i + 1, k =>
    if i + 8 < k then mont8RedS i k
    else 225 + 16 * i + k

noncomputable def zeroEq : CarryEq := .linEq [(1, [0])] []

noncomputable def mont8MulEqs : List (CarryEq × (Int × Nat)) :=
  (List.range 8).flatMap fun i =>
    (List.range 8).flatMap fun j =>
      let w := mont8MulS i (i + j)
      let cin := if j == 0 then 0 else mont8MulC i (j - 1)
      let hi := mont8MulC i j
      let main : CarryEq × (Int × Nat) :=
        (.wmac32 (mont8MulS (i + 1) (i + j)) hi (mont8A i) (mont8B j) w cin, (1, i + j))
      let zW := if w == 0 then [(zeroEq, (1, i + j))] else []
      let zC := if cin == 0 then [(zeroEq, (1, i + j))] else []
      main :: zW ++ zC

noncomputable def mont8RedEqs : List (CarryEq × (Int × Nat)) :=
  (List.range 8).flatMap fun i =>
    let eq0 : CarryEq × (Int × Nat) :=
      (.wmac32 0 (mont8RedC i 0) (mont8Q i) (mont8P 0) (mont8RedS i i) 0, (1, i))
    let eqs17 := (List.range 7).map fun r =>
      let j := r + 1
      (.wmac32 (mont8RedS (i + 1) (i + j)) (mont8RedC i j) (mont8Q i) (mont8P j)
         (mont8RedS i (i + j)) (mont8RedC i (j - 1)), (1, i + j))
    let cPrev := mont8RedCarry i
    let eq8 : CarryEq × (Int × Nat) :=
      (.addc32 (mont8RedS (i + 1) (i + 8)) (mont8RedCarry (i + 1))
         (mont8RedS i (i + 8)) (mont8RedC i 7) cPrev, (1, i + 8))
    let z8 := if cPrev == 0 then [(zeroEq, (1, i + 8))] else []
    eq0 :: eqs17 ++ eq8 :: z8

/-- Complete certificate for 8×8 multiplication + 8×8 SOS Montgomery reduction
(`64` mul `wmac32` + `64` montred `wmac32` + `8` `addc32` + zero anchors). -/
noncomputable def mont8Cert : List (CarryEq × (Int × Nat)) :=
  mont8MulEqs ++ mont8RedEqs

/-- Variable lists `(aVars, bVars, pVars, qVars, tVars, outVars)` for the 8×8 Mul + MontRed test. -/
noncomputable def mont8AVars : List Nat := (List.range 8).map mont8A
noncomputable def mont8BVars : List Nat := (List.range 8).map mont8B
noncomputable def mont8PVars : List Nat := (List.range 8).map mont8P
noncomputable def mont8QVars : List Nat := (List.range 8).map mont8Q
noncomputable def mont8TVars : List Nat := (List.range 16).map (mont8MulS 8)
noncomputable def mont8OutVars : List Nat :=
  (List.range 8).map (fun r => mont8RedS 8 (8 + r)) ++ [mont8RedCarry 8]

set_option maxRecDepth 4096 in
/-- **Live Test 1 (8×8 Multiplication):** Closes full 8×8 `A * B = T` (64 `wmac32` equations)
in `< 10` lines via `checkCarryElim`. -/
theorem live_test_mul8x8 (env : Nat → Int)
    (heqs : CarryEqsHold env (mont8MulEqs.map Prod.fst)) :
    evalLimbs32 env mont8TVars = evalLimbs32 env mont8AVars * evalLimbs32 env mont8BVars := by
  have h := evalPoly_eq_of_checkCarryElim env
    (mont8MulEqs.map Prod.fst)
    (mont8MulEqs.map Prod.snd)
    (limbsPoly32 mont8TVars 0)
    (prodLimbsPoly32 mont8AVars mont8BVars 0)
    heqs
    (by rfl)
  simpa [evalPoly_limbsPoly32, evalPoly_prodLimbsPoly32] using h

set_option maxRecDepth 4096 in
/-- **Live Test 2 (Full 8×8 Multiplication + 8×8 SOS Montgomery Reduction):**
Closes `A * B + Q * P = 2^256 * Out` (136 hardware carry/WMAC equations, 425 variables) in `< 10`
lines via `checkCarryElim` with zero `omega`/`ring` blowup! -/
theorem live_test_mul_montred_8x8 (env : Nat → Int)
    (heqs : CarryEqsHold env (mont8Cert.map Prod.fst)) :
    evalLimbs32 env mont8AVars * evalLimbs32 env mont8BVars +
      evalLimbs32 env mont8QVars * evalLimbs32 env mont8PVars =
      (2 ^ 256 : Int) * evalLimbs32 env mont8OutVars := by
  have h := evalPoly_eq_of_checkCarryElim env
    (mont8Cert.map Prod.fst)
    (mont8Cert.map Prod.snd)
    (limbsPoly32 mont8OutVars 8)
    (prodLimbsPoly32 mont8AVars mont8BVars 0 ++ prodLimbsPoly32 mont8QVars mont8PVars 0)
    heqs
    (by rfl)
  simpa [evalPoly_append, evalPoly_prodLimbsPoly32, evalPoly_limbsPoly32] using h.symm

/-- **Live Test 3 (`mul32` + `subb32` + `splitBit`):** Exercises all remaining `CarryEq`
constructors on a 2-limb borrow subtraction + bit-split + widening product identity. -/
theorem live_test_subb_split_mul (env : Nat → Int)
    (hmul : env 2 + (2 ^ 32 : Int) * env 3 = env 0 * env 1)
    (hsub0 : env 6 = env 2 - env 4 - env 10 + (2 ^ 32 : Int) * env 8)
    (hsub1 : env 7 = env 3 - env 5 - env 8 + (2 ^ 32 : Int) * env 9)
    (hsp : env 6 = env 11 + (2 ^ 16 : Int) * env 12)
    (hbin : env 10 = 0) :
    env 11 + (2 ^ 16 : Int) * env 12 + (2 ^ 32 : Int) * env 7 - (2 ^ 64 : Int) * env 9 =
      env 0 * env 1 - (env 4 + (2 ^ 32 : Int) * env 5) := by
  have h := evalPoly_eq_of_checkCarryElim env
    [.mul32 2 3 0 1, .subb32 6 8 2 4 10, .subb32 7 9 3 5 8, .splitBit 6 11 12 16,
      .linEq [(1, [10])] []]
    [(1, 0), (1, 0), (1, 1), (-1, 0), (-1, 0)]
    [(1, [11]), (65536, [12]), (4294967296, [7]), (-18446744073709551616, [9])]
    [(1, [0, 1]), (-1, [4]), (-4294967296, [5])]
    (by
      intro eq hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
        simp_all [CarryEq.Holds, evalPoly, evalMono])
    (by rfl)
  simp only [evalPoly, evalMono] at h
  grind

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
