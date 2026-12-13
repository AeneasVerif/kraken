/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.Cnf1
public import LeanQbe.T.Examples.Vibesat.Ref.XorF2

/-!
# Pure `VXG2` Subsumption-Tolerant $\mathbb{F}_2$ / Watched-Gauss Definitions (`Vibesat.Xor.Theory`)

Pure mathematical definitions for `VXG2`:
1. `u64` parity-mask lookup `parityMask64` across widths `k ∈ [1..6]` and SWAR popcount.
2. Certified unit-assignment table `ValsSound` and **subsumption-tolerant** clause-subset XOR
   evidence `ClauseSubsumesXorMask` (relaxing `VXG1`'s exact-width `found == (1<<k)-1` check).
3. Certified `XorRow` pool, sparse `mark`-toggle $\mathbb{F}_2$ linear combination, and
   trail-relative parity-reason / conflict clause synthesis `gaussReasonClause`.
4. Streaming equivalence invariant `Vxg2StreamInv` preserving exact model equivalence
   `ClausesSat α Facc ↔ ClausesSat α F0` and certifying `Unsat` on `0 = 1` or unit conflict.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref

@[expose] public section

/-- Little-endian `"VXG2"` certificate magic word (`0x32475856`). -/
def vxg2Magic : BitVec 32 := 0x32475856#32

/-- Exact C0 SWAR 32-bit Hamming weight (`popcount`). -/
def vxg2Popcnt32 (x : BitVec 32) : BitVec 32 :=
  let x1 := x - ((x >>> 1) &&& 0x55555555#32)
  let x2 := (x1 &&& 0x33333333#32) + ((x1 >>> 2) &&& 0x33333333#32)
  let x3 := (x2 + (x2 >>> 4)) &&& 0x0F0F0F0F#32
  (x3 * 0x01010101#32) >>> 24

/-- Canonical `u64` forbidden-assignment parity bitmask for `k ∈ [1..6]` and target equation
`⊕_{t < k} v_t = rhs`: bit `m < 2^k` is `1` iff `maskParity k m = !rhs`. -/
def parityMask64 (k : Nat) (rhs : Bool) : BitVec 64 :=
  if k = 1 then if rhs then 0x1#64 else 0x2#64
  else if k = 2 then if rhs then 0x9#64 else 0x6#64
  else if k = 3 then if rhs then 0x69#64 else 0x96#64
  else if k = 4 then if rhs then 0x9669#64 else 0x6996#64
  else if k = 5 then if rhs then 0x69969669#64 else 0x96696996#64
  else if k = 6 then if rhs then 0x9669699669969669#64 else 0x6996966996696996#64
  else 0#64

/-- Certified unit table invariant: every non-zero entry `vals[l]` (`l < 2 * nv`) is entailed by
the input formula `F0`. -/
def ValsSound (F0 : List (List Nat)) (twoNv : Nat) (vals : List (BitVec 32)) : Prop :=
  ∀ l < twoNv, vals.getD l 0#32 ≠ 0#32 → ∀ α : Nat → Bool, ClausesSat α F0 → litEval α l = true

/-- Subsumption-tolerant parity-slot clause match: every literal `l ∈ c` is either falsified by a
certified complementary unit in `vals` (`vals[l ^^^ 1] ≠ 0`) or belongs to the expected parity
clause `xorMaskClause vs m`. Accepts arbitrary subsumed/vivified subclauses `c' ⊆ xorMaskClause`! -/
def ClauseSubsumesXorMask (vals : List (BitVec 32)) (vs : List Nat) (m : Nat)
    (c : List Nat) : Prop :=
  ∀ l ∈ c, vals.getD (l ^^^ 1) 0#32 ≠ 0#32 ∨ l ∈ xorMaskClause vs m

/-- A sparse $\mathbb{F}_2$ linear equation `⊕_{v ∈ vars} α(v) = rhs`. -/
structure XorRow where
  vars : List Nat
  rhs : Bool
  deriving Repr, DecidableEq

/-- Semantic soundness of `r : XorRow` wrt clause list `F0`. -/
def XorRowEntailed (F0 : List (List Nat)) (r : XorRow) : Prop :=
  ∀ α : Nat → Bool, ClausesSat α F0 → xorEvalVars α r.vars = r.rhs

/-- Every row in `pool` has variables `< nv` and is semantically entailed by `F0`. -/
def XorPoolSound (F0 : List (List Nat)) (nv : Nat) (pool : List XorRow) : Prop :=
  ∀ r ∈ pool, (∀ v ∈ r.vars, v < nv) ∧ XorRowEntailed F0 r

/-- Boolean XOR parity sum of `mrk[v] != 0` weighted by `α(v)` across `v ∈ [0 ..< nv)`. -/
def xorMrk32Sum (mrk : List (BitVec 32)) (α : Nat → Bool) (nv : Nat) : Bool :=
  (List.range nv).foldl
    (fun acc v => if mrk.getD v 0#32 != 0#32 then acc != α v else acc) false

/-- Negated trail literal for a reason variable `rv` under trail array `tvals`:
if `tvals[2 * rv] != 0` (`rv` assigned `true`), emits negative literal `2 * rv + 1`;
otherwise (`rv` assigned `false`), emits positive literal `2 * rv`. -/
def negTrailLit (tvals : List (BitVec 32)) (rv : Nat) : Nat :=
  if tvals.getD (2 * rv) 0#32 != 0#32 then 2 * rv + 1 else 2 * rv

/-- Assigned Boolean value of `rv` read from `tvals[2 * rv] != 0`. -/
def trailPol (tvals : List (BitVec 32)) (rv : Nat) : Bool :=
  tvals.getD (2 * rv) 0#32 != 0#32

/-- Synthesized CDCL conflict (`impLit? = none`) or unit-propagation reason (`impLit? = some l`)
clause from trail-relative watched-Gauss elimination. -/
def gaussReasonClause (tvals : List (BitVec 32)) (reasonVars : List Nat) :
    Option Nat → List Nat
  | none => reasonVars.map (negTrailLit tvals)
  | some imp => imp :: reasonVars.map (negTrailLit tvals)

/-- Streaming model-equivalence invariant across `VXG2` inprocessing:
all literals in `Facc` have variable `< nv`, and `Facc` has the exact same models as `F0`. -/
structure Vxg2StreamInv (nv : Nat) (F0 Facc : List (List Nat)) : Prop where
  vars_bounded : VarsBounded nv Facc
  models_iff : ∀ α : Nat → Bool, ClausesSat α Facc ↔ ClausesSat α F0

end

end LeanQbe.T.Examples.Vibesat.Xor
