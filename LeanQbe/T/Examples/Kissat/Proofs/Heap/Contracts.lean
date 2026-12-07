/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lib.ArrContract
public import LeanQbe.T.Examples.Kissat.Spec.Heap.Base
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_push_heap
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_pop_heap
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_up
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_down
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas

/-!
# Widened `ArrContract` Definitions for `Kissat.Spec.Heap` (`Proofs.Heap.Contracts`)

Provides `ArrContract` representations, canonical `toSpec.Le` bridges, and widened
`onFootprint` theorems for all `4` heap specs (`push_heap`, `pop_heap`, `bubble_up`,
`bubble_down`) (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Heap

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Heap

/-- Exact `3`-array footprint of VSIDS binary max-heap operations (`[.heap, .pos, .score]`). -/
@[expose] public def heapArrs : List ArrayFieldTag := [.heap, .pos, .score]

public theorem heapArrs_nodup : heapArrs.Nodup := by decide

private theorem heapMem_eq_arrSet (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) :
    HeapMem hp h vs.heap vs.pos vs.score = (Eq (h.At hp) ⋆ ArrSet h heapArrs vs) := by
  simp only [HeapMem, heapArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

/-- Canonical `ArrContract` for `kissat_push_heap(h, v)`. -/
@[expose] public def pushHeapC : ArrContract [i64, i32] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := heapArrs
  pre  := fun _ _ h vs => HeapOk h vs.heap vs.pos vs.score
  post := fun _ _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ hl', h' = h.set_heap_len hl') ∧
    vs'.heap.length = vs.heap.length ∧
    vs'.pos.length = vs.pos.length ∧
    vs'.score = vs.score

public theorem pushHeapC_le : pushHeapC.toSpec.Le pushHeapSpec := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, _, hPost⟩
  dsimp [pushHeapC] at hok hm hPost
  rw [← heapMem_eq_arrSet] at hm
  refine ⟨h, vs.heap, vs.pos, vs.score, R, hok, hm, ?_⟩
  intro hl' hp' ps' m' hhp hps hm'
  let h' := h.set_heap_len hl'
  let vs' := (vs.set .heap hp').set .pos ps'
  refine hPost () h' vs' m' ⟨rfl, ⟨hl', rfl⟩, hhp, hps, rfl⟩ ?_
  rw [← heapMem_eq_arrSet]
  exact hm'

public theorem pushHeapC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : heapArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (pushHeapC.onFootprint big F W).Le pushHeapSpec :=
  pushHeapC.widen_le pushHeapC_le hsub hnd heapArrs_nodup
    (fun _ _ _ _ _ _ _ hp => hp.1) hF

/-- Canonical `ArrContract` for `kissat_pop_heap(h)`. -/
@[expose] public def popHeapC : ArrContract [i64] [i64] Unit where
  hp   := fun (hp, ()) => hp
  arrs := heapArrs
  pre  := fun _ _ h vs => HeapOk h vs.heap vs.pos vs.score
  post := fun _ _ h vs (r, ()) h' vs' =>
    h.CfgEq h' ∧
    (∃ hl', h' = h.set_heap_len hl' ∧
      (0 < h.heap_len.toNat ∧ h.heap_len.toNat ≤ h.cur_vars.toNat → hl' = h.heap_len - 1#64)) ∧
    (r = 0xFFFFFFFF#64 ∨ r.toNat < h.cur_vars.toNat) ∧
    vs'.heap.length = vs.heap.length ∧
    vs'.pos.length = vs.pos.length ∧
    vs'.score = vs.score

public theorem popHeapC_le : popHeapC.toSpec.Le popHeapSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, _, hPost⟩
  dsimp [popHeapC] at hok hm hPost
  rw [← heapMem_eq_arrSet] at hm
  refine ⟨h, vs.heap, vs.pos, vs.score, R, hok, hm, ?_⟩
  intro r hl' hp' ps' m' hr hhl hhp hps hm'
  let h' := h.set_heap_len hl'
  let vs' := (vs.set .heap hp').set .pos ps'
  refine hPost (r, ()) h' vs' m' ⟨rfl, ⟨hl', rfl, hhl⟩, hr, hhp, hps, rfl⟩ ?_
  rw [← heapMem_eq_arrSet]
  exact hm'

public theorem popHeapC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : heapArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (popHeapC.onFootprint big F W).Le popHeapSpec :=
  popHeapC.widen_le popHeapC_le hsub hnd heapArrs_nodup
    (fun _ _ _ _ _ _ _ hp => hp.1) hF

/-- Canonical `ArrContract` for `kissat_bubble_up(h, v)`. -/
@[expose] public def bubbleUpC : ArrContract [i64, i32] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := heapArrs
  pre  := fun _ _ h vs => HeapOk h vs.heap vs.pos vs.score
  post := fun _ _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    h' = h ∧
    vs'.heap.length = vs.heap.length ∧
    vs'.pos.length = vs.pos.length ∧
    vs'.score = vs.score

public theorem bubbleUpC_le : bubbleUpC.toSpec.Le bubbleUpSpec := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, _, hPost⟩
  dsimp [bubbleUpC] at hok hm hPost
  rw [← heapMem_eq_arrSet] at hm
  refine ⟨h, vs.heap, vs.pos, vs.score, R, hok, hm, ?_⟩
  intro hp' ps' m' hhp hps hm'
  let vs' := (vs.set .heap hp').set .pos ps'
  refine hPost () h vs' m' ⟨rfl, rfl, hhp, hps, rfl⟩ ?_
  rw [← heapMem_eq_arrSet]
  exact hm'

public theorem bubbleUpC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : heapArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (bubbleUpC.onFootprint big F W).Le bubbleUpSpec :=
  bubbleUpC.widen_le bubbleUpC_le hsub hnd heapArrs_nodup
    (fun _ _ _ _ _ _ _ hp => hp.1) hF

/-- Canonical `ArrContract` for `kissat_bubble_down(h, v)`. -/
@[expose] public def bubbleDownC : ArrContract [i64, i32] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := heapArrs
  pre  := fun _ _ h vs => HeapOk h vs.heap vs.pos vs.score
  post := fun _ _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    h' = h ∧
    vs'.heap.length = vs.heap.length ∧
    vs'.pos.length = vs.pos.length ∧
    vs'.score = vs.score

public theorem bubbleDownC_le : bubbleDownC.toSpec.Le bubbleDownSpec := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hok, hm, _, hPost⟩
  dsimp [bubbleDownC] at hok hm hPost
  rw [← heapMem_eq_arrSet] at hm
  refine ⟨h, vs.heap, vs.pos, vs.score, R, hok, hm, ?_⟩
  intro hp' ps' m' hhp hps hm'
  let vs' := (vs.set .heap hp').set .pos ps'
  refine hPost () h vs' m' ⟨rfl, rfl, hhp, hps, rfl⟩ ?_
  rw [← heapMem_eq_arrSet]
  exact hm'

public theorem bubbleDownC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : heapArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (bubbleDownC.onFootprint big F W).Le bubbleDownSpec :=
  bubbleDownC.widen_le bubbleDownC_le hsub hnd heapArrs_nodup
    (fun _ _ _ _ _ _ _ hp => hp.1) hF

end LeanQbe.T.Examples.Kissat.Proofs.Heap
