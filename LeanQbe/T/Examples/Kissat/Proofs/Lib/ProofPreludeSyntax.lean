/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit
public meta import Lean.Elab.Tactic
public meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public meta import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPreludeTactics

/-!
# Kissat `ProofPrelude` Syntax & Tactic Entrypoints (`Proofs.Lib.ProofPreludeSyntax`)

Thin syntax, macro, `@[tactic]` delegate, and `FrameCalc` hook registration module delegating to
`ProofPreludeTactics` via `public meta import`, keeping compiled tactic IR out of non-meta proof
closures.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib

public meta section

/-- Discharge `∀ a ∈ sub, vs₁ a = vs₂ a`, `∀ a ∉ sub, vs₁ a = vs₂ a`, or `ArrSet` congruence in
one line without 41-branch `cases a` explosion. -/
syntax (name := tacArrCongr) "arr_congr" : tactic

/-- Discharge `ArrLensOk h' sub vs'` from an `ArrLensOk` hypothesis in context and `decide`
subset inclusion. -/
syntax (name := tacArrLensSub) "arr_lens_sub" : tactic

/-- Project all scalar inequalities from `*HdrBounds` / `DenseHdrBounds` / `DenseM6CapBounds`
hypotheses into the local context with `dimacsBound` unfolded. -/
syntax (name := tacHdrBounds) "hdr_bounds" (term)? : tactic

/-- Close any `*HdrBounds h'` / `DenseHdrBounds h'` / `DenseM6CapBounds h'` goal from local
`*HdrBounds` hypotheses, `FullHdr.CfgEq` / `FullHdr.set_*`, and updated scalar bounds. -/
syntax (name := tacHdrBoundsPreserve) "hdr_bounds_preserve" : tactic

/-- Batch-emit `public theorem <pfx><f> {h : FullHdr} (hb : <Bounds> h) (v : BitVec 64) :
<Bounds> (FullHdr.set_<f> h v)` preservation lemmas for a `*HdrBounds` structure. -/
syntax "hdr_bounds_set! " ident " => " ident " [" ident,* "]" : command

/-- Emit typed `NatMaxHeap` / `NatMaxHeapExcept` / `NatHoleParent` aliases plus `sift_done`,
`sift_step`, and `root_ge` projection wrappers specialized to a `BitVec 32 → Nat` key. -/
syntax "sort_kit_heap! " ident " => " term : command

end

meta section

open Lean Elab Tactic

initialize
  FC.registerFcallPureCloser closeArrPureGoalImpl

@[tactic tacArrCongr] public def evalArrCongr : Tactic := fun _ =>
  evalArrCongrImpl

@[tactic tacArrLensSub] public def evalArrLensSub : Tactic := fun _ =>
  evalArrLensSubImpl

@[tactic tacHdrBounds] public def evalHdrBounds : Tactic
  | `(tactic| hdr_bounds $[$hb?]?) => evalHdrBoundsImpl hb?
  | _ => throwUnsupportedSyntax

@[tactic tacHdrBoundsPreserve] public def evalHdrBoundsPreserve : Tactic := fun _ =>
  evalHdrBoundsPreserveImpl

end

macro_rules
  | `(hdr_bounds_set! $bounds:ident => $pfx:ident [$fs,*]) => do
    mkHdrBoundsSetLemmasImpl bounds pfx fs.getElems (← `(tactic| hdr_bounds_preserve))

macro_rules
  | `(sort_kit_heap! $nm:ident => $k:term) => mkSortKitHeapWrappersImpl nm k

/-- Project `SortKit` packing/swap equations (`u32PairToU64`, `swapIdx`, `packU32ToU64`,
`unpackU64ToU32`) in the goal and local context. -/
macro "sort_kit_proj" : tactic =>
  `(tactic| simp only [
    SortKit.u32PairToU64_lo_toNat, SortKit.u32PairToU64_hi_toNat,
    SortKit.u32PairToU64_shr32, SortKit.u32PairToU64_and_mask32,
    SortKit.u32PairToU64_hi_setWidth32, LeanQbe.T.FC.u64ToU32Lo_u32PairToU64,
    Common.bv32_setWidth64_toNat, SortKit.swapIdx_length,
    LeanQbe.T.FC.packU32ToU64_length, LeanQbe.T.FC.unpackU64ToU32_length] at *)

/-- Run `arr_congr` inside a `sym =>` session. -/
macro "arr_congr" : grind => `(grind| tactic => arr_congr)

/-- Run `arr_lens_sub` inside a `sym =>` session. -/
macro "arr_lens_sub" : grind => `(grind| tactic => arr_lens_sub)

/-- Run `hdr_bounds` inside a `sym =>` session. -/
macro "hdr_bounds" : grind => `(grind| tactic => hdr_bounds)

/-- Run `hdr_bounds_preserve` inside a `sym =>` session. -/
macro "hdr_bounds_preserve" : grind => `(grind| tactic => hdr_bounds_preserve)

/-- Run `sort_kit_proj` inside a `sym =>` session. -/
macro "sort_kit_proj" : grind => `(grind| tactic => sort_kit_proj)

end LeanQbe.T.Examples.Kissat.Proofs.Lib
