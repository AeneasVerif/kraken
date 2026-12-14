/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Cohesive Specification Module for `Cardinality` (`Vibesat.Spec.Cardinality`)

Pure domain definitions (`cardArrs`, `CardUfReach`, `CardHasRoot`, `CardSameRoot`, `CardUfForest`),
FrameCalc contracts (`vibesatCardUfFindSpec`, `vibesatCardRefuteSpec`), and canonical `2`-row
`specs` table matching `Vibesat.Src.Cardinality.fns` 1-to-1 (`0` theorems, `0` `Src.*`, `0`
`Proofs.*`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.Cardinality

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search

/-- Exact `8`-array footprint accessed by `vibesat_card_refute`:
`4` read-only core arrays (`values`, `watch_vec`, `watch_stk`, `arena`) and
`4` scratch arrays (`work_stk1`, `work_stk2`, `wsort`, `tarjan_reach`). -/
@[expose] def cardArrs : List ArrayFieldTag :=
  [.values, .watch_vec, .watch_stk, .arena, .work_stk1, .work_stk2, .wsort, .tarjan_reach]

/-- Acyclic parent-pointer path of exact length `d` from `x` to root `r` in `par[0 ..< cv)`. -/
inductive CardUfReach (cv : Nat) (par : List (BitVec 32)) : Nat → Nat → Nat → Prop where
  | refl {x : Nat} :
      x < cv → par[x]? = some (BitVec.ofNat 32 x) → CardUfReach cv par x x 0
  | step {x y r d : Nat} :
      x < cv → y < cv → y ≠ x → par[x]? = some (BitVec.ofNat 32 y) →
      CardUfReach cv par y r d → CardUfReach cv par x r (d + 1)

/-- Vertex `x` reaches root `r` in union-find array `par[0 ..< cv)`. -/
@[expose] def CardHasRoot (cv : Nat) (par : List (BitVec 32)) (x r : Nat) : Prop :=
  ∃ d, CardUfReach cv par x r d

/-- Vertices `u` and `v` belong to the same active union-find component in `par[0 ..< cv)`. -/
@[expose] def CardSameRoot (cv : Nat) (par : List (BitVec 32)) (u v : Nat) : Prop :=
  ∃ r, CardHasRoot cv par u r ∧ CardHasRoot cv par v r

/-- Valid union-find forest on `par[0 ..< cv)`: every `u < cv` is either inactive (`0xFFFFFFFF`)
or reaches a root via `CardUfReach`. -/
@[expose] def CardUfForest (cv : Nat) (par : List (BitVec 32)) : Prop :=
  cv ≤ par.length ∧ cv < 2 ^ 31 ∧
  ∀ u < cv, par[u]? = some 0xFFFFFFFF#32 ∨ ∃ r, CardHasRoot cv par u r

/-- FrameCalc specification of `vibesat_card_uf_find(par, x)`:
given a valid union-find forest `par[0 ..< cv)` where `x` reaches root `r`, returns `r`,
compresses `par'[x] = r`, preserves `CardUfForest`, inactive slots, tail `i ≥ cv`, and the
root of every vertex `u < cv`. -/
@[expose] def vibesatCardUfFindSpec : Spec [i64, i32] [i32] :=
  fun (parPtr, x, ()) m Q _ =>
    ∃ (cv r : Nat) (par : List (BitVec 32)) (R : Mem 64 → Prop),
      CardUfForest cv par ∧ par.length < 2 ^ 60 ∧ CardHasRoot cv par x.toNat r ∧
      (array (t := i32) parPtr par ⋆ R) m ∧
      ∀ (par' : List (BitVec 32)) (m' : Mem 64),
        par'.length = par.length →
        (∀ i, cv ≤ i → par'[i]? = par[i]?) →
        CardUfForest cv par' →
        (∀ u < cv, par'[u]? = some 0xFFFFFFFF#32 ↔ par[u]? = some 0xFFFFFFFF#32) →
        (∀ u r', u < cv → (CardHasRoot cv par' u r' ↔ CardHasRoot cv par u r')) →
        (∀ w rw, w < cv → rw < cv →
          par[w]? = some (BitVec.ofNat 32 rw) →
          par[rw]? = some (BitVec.ofNat 32 rw) →
          par'[w]? = some (BitVec.ofNat 32 rw)) →
        par'[x.toNat]? = some (BitVec.ofNat 32 r) →
        (array (t := i32) parPtr par' ⋆ R) m' →
        Q (BitVec.ofNat 32 r, ()) m'

/-- FrameCalc specification of `vibesat_card_refute(h)`:
runs the exact root-level (`h.cur_level = 0#64`) AMO-clique / pigeonhole cardinality refuter
using only scratch arrays (`work_stk1`, `work_stk2`, `wsort`, `tarjan_reach`), preserving
`SearchSparseInv` and `h` on `1ULL` return, and certifying `F0.Unsat` (with
`h'.inconsistent = 1#64` whenever `h.inconsistent = 0#64`) on `20ULL` return. -/
@[expose] def vibesatCardRefuteSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      (SearchPrepMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
        (r = 1#64 ∨ r = 20#64) →
        h'.fuel = h.fuel → h'.cur_level = 0#64 →
        (r = 1#64 → h' = h ∧ SearchSparseInv F0 h' vs') →
        (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64 ∧
          (h.inconsistent = 0#64 → h'.inconsistent = 1#64)) →
        (SearchPrepMem hp h' ext vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `2`-row `SpecEntry` table matching `Vibesat.Src.Cardinality.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"vibesat_card_uf_find", [i64, i32], [i32], vibesatCardUfFindSpec, true⟩
  , ⟨"vibesat_card_refute",  [i64],      [i64], vibesatCardRefuteSpec, true⟩ ]

end LeanQbe.T.Examples.Vibesat.Spec.Cardinality
