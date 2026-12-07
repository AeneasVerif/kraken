/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lib.ArrContract
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_allocate_clause
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas

/-!
# Widened `ArrContract` Definitions for `Kissat.Spec.Arena` (`Proofs.Arena.Contracts`)

Provides `ArrContract` representations, canonical `toSpec.Le` bridges, and widened
`onFootprint` theorems for `kissat_allocate_clause` and `kissat_arena_next` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Arena

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Arena

/-- Exact `1`-array footprint of `Arena` operations (`[.arena]`). -/
@[expose] public def arenaArrs : List ArrayFieldTag := [.arena]

public theorem arenaArrs_nodup : arenaArrs.Nodup := by decide

private theorem arenaArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h arenaArrs vs = array (t := i32) h.arena vs.arena := by
  simp only [arenaArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp]

/-- Canonical `ArrContract` for `kissat_allocate_clause(h, sz, glue, red)`. -/
@[expose] public def allocClauseC : ArrContract [i64, i32, i32, .bool] [i64] Unit where
  hp   := fun (hp, _, _, _, ()) => hp
  arrs := arenaArrs
  pre  := fun _ _ h vs => ArenaOk h vs.arena
  noop := fun (_, sz, _, _, ()) _ h _ (r, ()) =>
    h.arena_cap.toNat - h.arena_len.toNat < 3 + sz.toNat ∧ r = 0xFFFFFFFF#64
  post := fun (_, sz, glue, red, ()) _ h vs (r, ()) h' vs' =>
    let a := h.arena_len.toNat
    h.CfgEq h' ∧
    ¬ (h.arena_cap.toNat - a < 3 + sz.toNat) ∧
    r = h.arena_len ∧
    h' = h.set_arena_len (h.arena_len + 3#64 + sz.setWidth 64) ∧
    vs'.arena =
      (((vs.arena.set a (arenaHdrWord glue red)).set (a + 1) 2#32).set (a + 2) sz)

public theorem allocClauseC_le : allocClauseC.toSpec.Le allocClauseSpec := by
  rintro ⟨hp, sz, glue, red, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, hNoop, hPost⟩
  dsimp [allocClauseC] at hok hm hNoop hPost
  rw [arenaArrSet_eq] at hm
  refine ⟨h, vs.arena, R, hok, hm, ?_⟩
  by_cases hoom : h.arena_cap.toNat - h.arena_len.toNat < 3 + sz.toNat
  · simp only [hoom, ↓reduceIte]
    exact hNoop (0xFFFFFFFF#64, ()) ⟨hoom, rfl⟩
  · simp only [hoom, ↓reduceIte]
    intro m' hm'
    let a := h.arena_len.toNat
    let h' := h.set_arena_len (h.arena_len + 3#64 + sz.setWidth 64)
    let vs' := vs.set .arena
      (((vs.arena.set a (arenaHdrWord glue red)).set (a + 1) 2#32).set (a + 2) sz)
    refine hPost (h.arena_len, ()) h' vs' m' ⟨rfl, hoom, rfl, rfl, rfl⟩ ?_
    rw [arenaArrSet_eq]
    exact hm'

public theorem allocClauseC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : arenaArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (allocClauseC.onFootprint big F W).Le allocClauseSpec :=
  allocClauseC.widen_le allocClauseC_le hsub hnd arenaArrs_nodup
    (fun _ _ _ _ _ _ _ hp => hp.1) hF

/-- Canonical `ArrContract` for `kissat_arena_next(h, cref)`. -/
@[expose] public def arenaNextC : ArrContract [i64, i32] [i32] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := arenaArrs
  pre  := fun _ _ h vs => ArenaOk h vs.arena
  noop := fun (_, cref, ()) _ h vs (r, ()) =>
    r = BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref.toNat)
  post := fun _ _ h _ _ h' _ => h.CfgEq h' ∧ False

public theorem arenaNextC_le : arenaNextC.toSpec.Le arenaNextSpec := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, hNoop, _⟩
  dsimp [arenaNextC] at hok hm hNoop
  rw [arenaArrSet_eq] at hm
  exact ⟨h, vs.arena, R, hok, hm, hNoop _ rfl⟩

public theorem arenaNextC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : arenaArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (arenaNextC.onFootprint big F W).Le arenaNextSpec := by
  arr_widen arenaNextC using arenaNextC_le

end LeanQbe.T.Examples.Kissat.Proofs.Arena
