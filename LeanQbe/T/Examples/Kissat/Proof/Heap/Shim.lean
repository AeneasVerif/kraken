/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
public import LeanQbe.T.Examples.Kissat.Spec.Heap
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Spec Adapters for `Kissat.Proof.Heap` (`Proof.Heap.Shim`)

Proves `oldSpec.Le newSpec` via `LegacyBridge` for the `4` heap functions in `Src.Heap.fns`
so `Proof.Heap.Spec` flips its specification table to `Spec.Heap.specs` while preserving all
legacy `has_*` signatures unchanged.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Heap

open Std.ExtHashMap
open LeanQbe.T
open Std.ExtHashMap
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Spec
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Spec.Heap
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Proof.Spec
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

private theorem cur_vars_toNat_eq (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
    (toFullHdr c s).cur_vars.toNat = s.core.cur_vars := by
  have hmx : c.max_vars < 2 * Ref.dimacsBound := c.hmaxv
  unfold Ref.dimacsBound at hmx
  have hcv := hlen.core_ok.cur_vars_le
  dsimp only [toFullHdr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem heapOk_of_legacy (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
    HeapOk (toFullHdr c s) s.scratch.heap s.scratch.pos s.scratch.score := by
  have hmx : c.max_vars < 2 * Ref.dimacsBound := c.hmaxv
  unfold Ref.dimacsBound at hmx
  have hcv := hlen.core_ok.cur_vars_le
  have hcv_nat := cur_vars_toNat_eq c s hlen
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have := hlen.scratch_ok.heap_len_arr; omega
  · have := hlen.scratch_ok.pos_len; omega
  · have := hlen.scratch_ok.score_len; omega

private theorem lengthsOk_upd_heap_pos (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c)
    (hp' ps' : List (BitVec 32)) (hl' : Nat)
    (hhp : hp'.length = s.scratch.heap.length) (hps : ps'.length = s.scratch.pos.length) :
    ({ s with scratch :=
        { s.scratch with heap := hp', pos := ps', heap_len := hl' } } : FullState).LengthsOk c :=
  LengthsOk.of_set hlen fun a => by cases a <;> first | exact hhp | exact hps | rfl

private theorem probePres_upd (s : FullState) (hp' ps' : List (BitVec 32)) (hl' : Nat) :
    FullProbeScratchPres s
      { s with scratch := { s.scratch with heap := hp', pos := ps', heap_len := hl' } } :=
  ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem toFullHdr_upd_hp_ps_hl (c : FullCfg) (s : FullState)
    (hp' ps' : List (BitVec 32)) (hl' : BitVec 64) :
    toFullHdr c { s with scratch :=
      { s.scratch with heap := hp', pos := ps', heap_len := hl'.toNat } } =
      (toFullHdr c s).set_heap_len hl' := by
  have hword := toFullHdr_setWord .heap_len rfl c s hl'
  have heq : (toFullHdr c s).setWord .heap_len hl' = (toFullHdr c s).set_heap_len hl' := rfl
  rw [heq] at hword
  exact hword.symm

/-- Row refinement `fullHeapUpSpec.Le bubbleUpSpec`. -/
public theorem bubbleUp_legacy_le : fullHeapUpSpec.Le bubbleUpSpec := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  dsimp only [fullSafetySlice] at hm hlen
  have hok := heapOk_of_legacy c s hlen
  legacy_open [.heap, .pos, .score] at hm
  refine ⟨toFullHdr c s, s.scratch.heap, s.scratch.pos, s.scratch.score,
    hole c s [.heap, .pos, .score] ⋆ R, hok, ?_, ?_⟩
  · dsimp only [HeapMem]
    simp only [sep_assoc] at hm ⊢
    exact hm
  · intro hp' ps' m' hhp' hps' hm'
    let s' : FullState :=
      { s with scratch := { s.scratch with heap := hp', pos := ps' } }
    have hlen' : s'.LengthsOk c :=
      lengthsOk_upd_heap_pos c s hlen hp' ps' s.scratch.heap_len hhp' hps'
    refine hQ () s' m' rfl hlen' ⟨probePres_upd s hp' ps' s.scratch.heap_len, hp', ps', rfl⟩ ?_
    dsimp only [fullSafetySlice]
    dsimp only [HeapMem] at hm'
    legacy_close [.heap, .pos, .score] (s := s') at hm'

/-- Row refinement `fullHeapDownSpec.Le bubbleDownSpec`. -/
public theorem bubbleDown_legacy_le : fullHeapDownSpec.Le bubbleDownSpec := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  dsimp only [fullSafetySlice] at hm hlen
  have hok := heapOk_of_legacy c s hlen
  legacy_open [.heap, .pos, .score] at hm
  refine ⟨toFullHdr c s, s.scratch.heap, s.scratch.pos, s.scratch.score,
    hole c s [.heap, .pos, .score] ⋆ R, hok, ?_, ?_⟩
  · dsimp only [HeapMem]
    simp only [sep_assoc] at hm ⊢
    exact hm
  · intro hp' ps' m' hhp' hps' hm'
    let s' : FullState :=
      { s with scratch := { s.scratch with heap := hp', pos := ps' } }
    have hlen' : s'.LengthsOk c :=
      lengthsOk_upd_heap_pos c s hlen hp' ps' s.scratch.heap_len hhp' hps'
    refine hQ () s' m' rfl hlen' ⟨rfl, probePres_upd s hp' ps' s.scratch.heap_len⟩ ?_
    dsimp only [fullSafetySlice]
    dsimp only [HeapMem] at hm'
    legacy_close [.heap, .pos, .score] (s := s') at hm'

/-- Row refinement `fullHeapPushSpec.Le pushHeapSpec`. -/
public theorem pushHeap_legacy_le : fullHeapPushSpec.Le pushHeapSpec := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  dsimp only [fullSafetySlice] at hm hlen
  have hok := heapOk_of_legacy c s hlen
  legacy_open [.heap, .pos, .score] at hm
  refine ⟨toFullHdr c s, s.scratch.heap, s.scratch.pos, s.scratch.score,
    hole c s [.heap, .pos, .score] ⋆ R, hok, ?_, ?_⟩
  · dsimp only [HeapMem]
    simp only [sep_assoc] at hm ⊢
    exact hm
  · intro hl' hp' ps' m' hhp' hps' hm'
    let s' : FullState :=
      { s with scratch := { s.scratch with heap := hp', pos := ps', heap_len := hl'.toNat } }
    have hlen' : s'.LengthsOk c :=
      lengthsOk_upd_heap_pos c s hlen hp' ps' hl'.toNat hhp' hps'
    have hhdr := toFullHdr_upd_hp_ps_hl c s hp' ps' hl'
    have hset : ((toFullHdr c s).set_heap_len hl').heap = c.pHeap ∧
        ((toFullHdr c s).set_heap_len hl').pos = c.pPos ∧
        ((toFullHdr c s).set_heap_len hl').score = c.pScore := ⟨rfl, rfl, rfl⟩
    refine hQ () s' m' rfl hlen' ⟨probePres_upd s hp' ps' hl'.toNat, hp', ps', hl'.toNat, rfl⟩ ?_
    dsimp only [fullSafetySlice]
    dsimp only [HeapMem] at hm'
    rw [hset.1, hset.2.1, hset.2.2, ← hhdr] at hm'
    legacy_close [.heap, .pos, .score] (s := s') at hm'

/-- Row refinement `fullHeapPopSpec.Le popHeapSpec`. -/
public theorem popHeap_legacy_le : fullHeapPopSpec.Le popHeapSpec := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  dsimp only [fullSafetySlice] at hm hlen
  have hok := heapOk_of_legacy c s hlen
  have hcv_nat := cur_vars_toNat_eq c s hlen
  have hmx : c.max_vars < 2 * Ref.dimacsBound := c.hmaxv
  unfold Ref.dimacsBound at hmx
  have hcv := hlen.core_ok.cur_vars_le
  legacy_open [.heap, .pos, .score] at hm
  refine ⟨toFullHdr c s, s.scratch.heap, s.scratch.pos, s.scratch.score,
    hole c s [.heap, .pos, .score] ⋆ R, hok, ?_, ?_⟩
  · dsimp only [HeapMem]
    simp only [sep_assoc] at hm ⊢
    exact hm
  · intro r hl' hp' ps' m' hr hhl' hhp' hps' hm'
    let s' : FullState :=
      { s with scratch := { s.scratch with heap := hp', pos := ps', heap_len := hl'.toNat } }
    have hlen' : s'.LengthsOk c :=
      lengthsOk_upd_heap_pos c s hlen hp' ps' hl'.toNat hhp' hps'
    have hhdr := toFullHdr_upd_hp_ps_hl c s hp' ps' hl'
    have hset : ((toFullHdr c s).set_heap_len hl').heap = c.pHeap ∧
        ((toFullHdr c s).set_heap_len hl').pos = c.pPos ∧
        ((toFullHdr c s).set_heap_len hl').score = c.pScore := ⟨rfl, rfl, rfl⟩
    have hr' : r = 0xFFFFFFFF#64 ∨ r.toNat < s.core.cur_vars := by
      rcases hr with rfl | hlt
      · exact .inl rfl
      · exact .inr (by omega)
    have hhl_dec : 0 < s.scratch.heap_len ∧ s.scratch.heap_len ≤ s.core.cur_vars →
        s'.scratch.heap_len = s.scratch.heap_len - 1 := by
      rintro ⟨hpos, hle⟩
      have hhl_nat : (toFullHdr c s).heap_len.toNat = s.scratch.heap_len := by
        dsimp only [toFullHdr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have heq_hl := hhl' ⟨by omega, by omega⟩
      dsimp only [s']
      rw [heq_hl]
      bv_omega
    refine hQ (r, ()) s' m' rfl hlen' ⟨hr', hhl_dec, probePres_upd s hp' ps' hl'.toNat⟩ ?_
    dsimp only [fullSafetySlice]
    dsimp only [HeapMem] at hm'
    rw [hset.1, hset.2.1, hset.2.2, ← hhdr] at hm'
    legacy_close [.heap, .pos, .score] (s := s') at hm'

end LeanQbe.T.Examples.Kissat.Proof.Heap
