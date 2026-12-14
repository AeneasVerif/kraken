/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Strengthened `lk_pset_insert` WP Contract for `Core/` Algorithms (`ProofsCoreAlgPset.lean`)

Strengthens `lkPsetInsertSpec` (`lkPsetInsertStrongSpec`, `lk_pset_insert_strong_wp`,
`framecalc.check true`, `<= std3`, `0` `sorry`) WITHOUT modifying `Runtime/ProofsHashMap.lean`,
retaining the three `lkPsetRehashSpec` postconditions needed by multi-insert DAG-memoized `Core/`
algorithms (`lk_expr_has_loose_bvar`, `lk_has_loose_bvars_in_domain`, `lk_expr_eq_core`):
1. Exact `live1` allocation-map update (preserving caller's `ps_raw`/`stk` live entries) and
   `len.toNat < cap1.toNat` on rehash.
2. Exact `lkHmapCountUsed es1` preservation across rehash (enabling repeated inserts).
3. Exact membership equivalence across rehash + probe-hit membership lemmas.
-/

set_option autoImplicit false
set_option Elab.async false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open scoped LeanQbe.T.FC

public section

/-- Strengthened `lk_pset_insert` WP contract preserving `live1` framing, `lkHmapCountUsed`,
`len < cap1`, and exact slot-membership equivalence across rehashes. -/
@[expose] def lkPsetInsertStrongSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (mh, s, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (entries cap len : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap : Nat) (R : Mem 64 → Prop),
      (entries = 0#64 ↔ cap = 0#64) ∧
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
        lkHmapCountUsed es ≤ len.toNat ∧
        cap.toNat * 24 ≤ allocCap ∧ allocCap ≤ 2 ^ 64 ∧ live entries = some allocCap) ∧
      let foot := lkSlot24BufFoot entries cap es allocCap
      (MultiHeapInv mh regs live ⋆ lkPsetHdrMem s entries cap len ⋆ foot ⋆ R) m ∧
      if entries ≠ 0#64 ∧
          lkPsetProbeAux es (cap - 1#64) a b (lkHashPair a b &&& (cap - 1#64)) cap.toNat = true
      then Q (0#32, ()) m
      else
        ∀ r m',
          ((r = 2#32 ∧ (cap = 0#64 ∨ cap.ult ((len + 1#64) * 2#64) = true) ∧
            (MultiHeapInv mh regs live ⋆ lkPsetHdrMem s entries cap len ⋆ foot ⋆ R) m') ∨
           (∃ (regs1 : List RegionEntry) (live1 : AllocMap) (entries1 cap1 : BitVec 64)
              (es1 : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap1 : Nat),
              SameRegionsGeom regs regs1 ∧ entries1 ≠ 0#64 ∧ cap1 ≠ 0#64 ∧
              es1.length = cap1.toNat ∧ cap1.toNat < 2 ^ 59 ∧
              cap1.toNat * 24 ≤ allocCap1 ∧ allocCap1 ≤ 2 ^ 64 ∧ live1 entries1 = some allocCap1 ∧
              lkHmapCountUsed es1 = (if entries = 0#64 then 0 else lkHmapCountUsed es) ∧
              (∀ x y, (∃ e ∈ es1, e.2.2 = 1#64 ∧ e.1 = x ∧ e.2.1 = y) ↔
                (entries ≠ 0#64 ∧ ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = x ∧ e.2.1 = y)) ∧
              (cap ≠ 0#64 → cap.ult ((len + 1#64) * 2#64) = false →
                regs1 = regs ∧ live1 = live ∧ entries1 = entries ∧ cap1 = cap ∧
                es1 = es ∧ allocCap1 = allocCap) ∧
              ((cap = 0#64 ∨ cap.ult ((len + 1#64) * 2#64) = true) →
                live entries1 = none ∧ len.toNat < cap1.toNat ∧
                (∀ e ∈ es1, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
                live1 = (if entries = 0#64 then AllocMap.insert live entries1 allocCap1
                  else (AllocMap.insert live entries1 allocCap1).erase entries)) ∧
              match lkPsetInsProbe es1 cap1 a b with
              | some (some dst) => r = 1#32 ∧ dst.toNat < cap1.toNat ∧
                  (es1.getD dst.toNat (0#64, 0#64, 0#64)).2.2 = 0#64 ∧
                  (MultiHeapInv mh regs1 live1 ⋆ lkPsetHdrMem s entries1 cap1 (len + 1#64) ⋆
                   lkSlot24BufFoot entries1 cap1 (es1.set dst.toNat (a, b, 1#64)) allocCap1 ⋆ R) m'
              | some none => r = 0#32 ∧
                  (MultiHeapInv mh regs1 live1 ⋆ lkPsetHdrMem s entries1 cap1 len ⋆
                   lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R) m'
              | none => r = 2#32 ∧
                  (MultiHeapInv mh regs1 live1 ⋆ lkPsetHdrMem s entries1 cap1 len ⋆
                   lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R) m')) →
          Q (r, ()) m'

theorem lkPsetProbeAux_true_mem (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (mask a b : BitVec 64) :
    ∀ (fuel : Nat) (idx : BitVec 64),
      lkPsetProbeAux es mask a b idx fuel = true →
      ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b
  | 0, _, h => by simp [lkPsetProbeAux] at h
  | fuel + 1, idx, h => by
    unfold lkPsetProbeAux at h; dsimp only at h
    split at h
    · simp at h
    · split at h
      · rename_i _ hmatch
        by_cases hlt : idx.toNat < es.length
        · have hdef := getD_eq_getElem (d := (0#64, 0#64, 0#64)) hlt
          rw [hdef] at hmatch
          exact ⟨es[idx.toNat]'hlt, List.getElem_mem hlt, hmatch⟩
        · have hge' : es.length ≤ idx.toNat := Nat.le_of_not_lt hlt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge'] at hmatch
          simp at hmatch
      · exact lkPsetProbeAux_true_mem es mask a b fuel _ h

theorem lkPsetInsProbeAux_some_none_mem (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (mask a b : BitVec 64) :
    ∀ (fuel : Nat) (idx : BitVec 64),
      lkPsetInsProbeAux es mask a b idx fuel = some none →
      ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b
  | 0, _, h => by simp [lkPsetInsProbeAux] at h
  | fuel + 1, idx, h => by
    unfold lkPsetInsProbeAux at h; dsimp only at h
    split at h
    · simp at h
    · split at h
      · rename_i _ hmatch
        by_cases hlt : idx.toNat < es.length
        · have hdef := getD_eq_getElem (d := (0#64, 0#64, 0#64)) hlt
          rw [hdef] at hmatch
          exact ⟨es[idx.toNat]'hlt, List.getElem_mem hlt, hmatch⟩
        · have hge' : es.length ≤ idx.toNat := Nat.le_of_not_lt hlt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge'] at hmatch
          simp at hmatch
      · exact lkPsetInsProbeAux_some_none_mem es mask a b fuel _ h

theorem lkPsetInsProbe_some_none_mem {es : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {cap a b : BitVec 64} (h : lkPsetInsProbe es cap a b = some none) :
    ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b :=
  lkPsetInsProbeAux_some_none_mem es (cap - 1#64) a b cap.toNat _ h

theorem lkHmapCountUsed_set_zero {es : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {i : Nat} {a b : BitVec 64} (hi : i < es.length)
    (h0 : (es[i]'hi).2.2 = 0#64) :
    lkHmapCountUsed (es.set i (a, b, 1#64)) = lkHmapCountUsed es + 1 := by
  induction es generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at h0
      simp only [List.set_cons_zero, lkHmapCountUsed, h0, show (0#64 : BitVec 64) ≠ 1#64 by decide,
        ↓reduceIte, Nat.zero_add]
      omega
    | succ k =>
      simp only [List.getElem_cons_succ] at h0
      simp only [List.set_cons_succ, lkHmapCountUsed]
      have hrec := ih (Nat.lt_of_succ_lt_succ hi) h0
      omega

private def lkPsetJoinInv (mh s : BitVec 64) (regs : List RegionEntry) (live : AllocMap)
    (entries cap len : BitVec 64) (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (allocCap : Nat) (R : Mem 64 → Prop)
    (st : BitVec 64 × List RegionEntry × AllocMap × BitVec 64 ×
      List (BitVec 64 × BitVec 64 × BitVec 64) × Nat) (m1 : Mem 64) : Prop :=
  let (cap1, regs1, live1, entries1, es1, allocCap1) := st
  SameRegionsGeom regs regs1 ∧ entries1 ≠ 0#64 ∧ cap1 ≠ 0#64 ∧ es1.length = cap1.toNat ∧
  cap1.toNat < 2 ^ 59 ∧ cap1.toNat * 24 ≤ allocCap1 ∧ allocCap1 ≤ 2 ^ 64 ∧
  live1 entries1 = some allocCap1 ∧
  lkHmapCountUsed es1 = (if entries = 0#64 then 0 else lkHmapCountUsed es) ∧
  (∀ x y, (∃ e ∈ es1, e.2.2 = 1#64 ∧ e.1 = x ∧ e.2.1 = y) ↔
    (entries ≠ 0#64 ∧ ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = x ∧ e.2.1 = y)) ∧
  (cap ≠ 0#64 → cap.ult ((len + 1#64) * 2#64) = false →
    regs1 = regs ∧ live1 = live ∧ entries1 = entries ∧ cap1 = cap ∧
    es1 = es ∧ allocCap1 = allocCap) ∧
  ((cap = 0#64 ∨ cap.ult ((len + 1#64) * 2#64) = true) →
    live entries1 = none ∧ len.toNat < cap1.toNat ∧
    (∀ e ∈ es1, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
    live1 = (if entries = 0#64 then AllocMap.insert live entries1 allocCap1
      else (AllocMap.insert live entries1 allocCap1).erase entries)) ∧
  (MultiHeapInv mh regs1 live1 ⋆ lkPsetHdrMem s entries1 cap1 len ⋆
   lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R) m1

theorem lk_pset_insert_strong_wp (Γ : Env)
    (hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec)
    (hRehash : Γ.Has "lk_pset_rehash" lkPsetRehashSpec)
    (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec) :
    ∀ xs m Q X, lkPsetInsertStrongSpec xs m Q X → Func.wp Γ lk_pset_insert.body xs m Q X := by
  rintro ⟨mh, s, a, b, ⟨⟩⟩ m Q X
    ⟨regs, live, entries, cap, len, es, allocCap, R, hec, hes, hm, hPost⟩
  dsimp only [Func.wp, lk_pset_insert, lk_pset_insert_body]
  let foot := lkSlot24BufFoot entries cap es allocCap
  have hContMem : (lkPsetHdrMem s entries cap len ⋆
      (if cap = 0#64 ∨ entries = 0#64 then emp else lkSlot24Array entries es) ⋆
      (MultiHeapInv mh regs live ⋆ (if entries = 0#64 then emp else
        region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)) ⋆ R))
      m := by
    by_cases he0 : entries = 0#64
    · have hc0 := hec.mp he0; subst he0; subst hc0
      dsimp only [foot, lkSlot24BufFoot] at hm
      simp only [or_self, ↓reduceIte, sep_emp] at hm ⊢; sep_ac hm
    have hc0 : cap ≠ 0#64 := fun h => he0 (hec.mpr h)
    have hne : ¬ (cap = 0#64 ∨ entries = 0#64) := fun h => h.elim hc0 he0
    dsimp only [foot, lkSlot24BufFoot] at hm
    rw [ite_eq_right he0] at hm; rw [ite_eq_right hne, ite_eq_right he0]; sep_ac hm
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hCont _ _ _ _ ?_; dsimp only [lkPsetContainsSpec, vals, Arg.val]
  refine ⟨entries, cap, len, es, MultiHeapInv mh regs live ⋆ (if entries = 0#64 then emp else
    region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)) ⋆ R,
    fun _ he0 => ⟨(hes he0).1, (hes he0).2.1⟩, hContMem, ?_⟩
  by_cases hhit : entries ≠ 0#64 ∧
      lkPsetProbeAux es (cap - 1#64) a b (lkHashPair a b &&& (cap - 1#64)) cap.toNat = true
  · rw [ite_eq_left hhit] at hPost
    have hc0 : cap ≠ 0#64 := fun h => hhit.1 (hec.mpr h)
    rw [ite_eq_right (fun h : cap = 0#64 ∨ entries = 0#64 => h.elim hc0 hhit.1), hhit.2]
    simp only [↓reduceIte]; sym => fsteps
  rw [ite_eq_right hhit] at hPost
  have hhit0 : (if cap = 0#64 ∨ entries = 0#64 then false
      else lkPsetProbeAux es (cap - 1#64) a b (lkHashPair a b &&& (cap - 1#64)) cap.toNat) =
      false := by
    by_cases he0 : entries = 0#64; · simp [he0]
    have hc0 : cap ≠ 0#64 := fun h => he0 (hec.mpr h)
    rw [ite_eq_right (fun h : cap = 0#64 ∨ entries = 0#64 => h.elim hc0 he0)]
    cases hpr : lkPsetProbeAux es (cap - 1#64) a b (lkHashPair a b &&& (cap - 1#64)) cap.toNat
    · rfl
    · exact absurd ⟨he0, hpr⟩ hhit
  rw [hhit0]; simp only [Bool.false_eq_true, ↓reduceIte]; unfold lkPsetHdrMem at hm
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state1 (α := BitVec 64 × List RegionEntry × AllocMap × BitVec 64 ×
      List (BitVec 64 × BitVec 64 × BitVec 64) × Nat) (t := i64) (fun st => st.1)
    (lkPsetJoinInv mh s regs live entries cap len es allocCap R)
    (fun _ ⟨cap1, regs1, live1, entries1, es1, allocCap1⟩ m1
        ⟨hgeom1, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, hm1⟩ =>
      ?_)
    (fun Jmain hJmain => ?_)
  · unfold lkPsetHdrMem lkSlot24BufFoot at hm1; rw [ite_eq_right he1] at hm1
    sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hPair _ _ _ _ ?_; dsimp only [lkHashPairSpec, vals, Arg.val]
    sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun st => (st.1, st.2, ())) (fun st => cap1.toNat - st.2.toNat)
      (fun st => st.2.toNat ≤ cap1.toNat ∧ st.1.toNat < cap1.toNat ∧
        lkPsetInsProbeAux es1 (cap1 - 1#64) a b st.1 (cap1.toNat - st.2.toNat) =
          lkPsetInsProbe es1 cap1 a b)
      (fun _ hL => hL (lkHashPair a b &&& (cap1 - 1#64), 0#64)
        ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc1, rfl⟩)
      fun _ ⟨idx, step⟩ ⟨hsle, hilt, hpr⟩ ih => ?_
    dsimp only [Blocks.get] at hsle hilt hpr ⊢
    by_cases hslt : step.toNat < cap1.toNat
    · have hult : step.ult cap1 = true := by simp [BitVec.ult, hslt]
      have hidxB : idx.toNat < es1.length := by omega
      let tail1 := region (entries1 + BitVec.ofNat 64 (cap1.toNat * 24))
        (allocCap1 - cap1.toNat * 24)
      obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m1) hidxB
        (F := MultiHeapInv mh regs1 live1 ⋆ cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆
          cell64 (s + 16#64) len ⋆ tail1 ⋆ R) (by dsimp only [tail1]; sep_ac hm1)
      rw [bv64_mul24_eq idx (by omega)] at hslot hClose; unfold lkSlot24Cell at hslot
      rw [show cap1.toNat - step.toNat = (cap1.toNat - (step.toNat + 1)) + 1 by omega] at hpr
      unfold lkPsetInsProbeAux at hpr; rw [getD_eq_getElem hidxB] at hpr
      by_cases hst0 : (es1[idx.toNat]'hidxB).2.2 = 0#64
      · simp only [hst0, ↓reduceIte] at hpr; clear hm1; sym => fsteps; tactic =>
          rename_i hm2
          have hm2' := hClose (MultiHeapInv mh regs1 live1 ⋆ cell64 s entries1 ⋆
            cell64 (s + 8#64) cap1 ⋆ cell64 (s + 16#64) (len + 1#64) ⋆ tail1 ⋆ R) (a, b, 1#64) _
            (by unfold lkSlot24Cell; sep_ac hm2)
          exact Or.inr ⟨regs1, live1, entries1, cap1, es1, allocCap1, hgeom1, he1, hc1, hes1,
            hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, by
              rw [← hpr]; refine ⟨rfl, hilt, by rw [getD_eq_getElem hidxB]; exact hst0, ?_⟩
              unfold lkPsetHdrMem lkSlot24BufFoot
              rw [ite_eq_right he1]; dsimp only [tail1] at hm2'; sep_ac hm2'⟩
      simp only [hst0, ↓reduceIte] at hpr; sym => fsteps_nogrp; ftactic =>
      refine wp_join_group
        (fun _ mJ => mJ = m1 ∧ lkPsetInsProbeAux es1 (cap1 - 1#64) a b
          ((idx + 1#64) &&& (cap1 - 1#64)) (cap1.toNat - (step.toNat + 1)) =
          lkPsetInsProbe es1 cap1 a b)
        (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J2 hJ2 => ?_)
      · subst mJ; have hs1 := bv64_add1_toNat (a := step) (by omega)
        sym => fsteps; tactic =>
          exact ih ((idx + 1#64) &&& (cap1 - 1#64), step + 1#64) (by dsimp only; omega)
            ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc1, by simpa [hs1] using hpr'⟩
      by_cases hst1 : (es1[idx.toNat]'hidxB).2.2 = 1#64
      · by_cases ha : (es1[idx.toNat]'hidxB).1 = a
        · by_cases hb : (es1[idx.toNat]'hidxB).2.1 = b
          · simp only [hst1, ha, hb, and_self, ↓reduceIte] at hpr
            sym => fsteps; tactic =>
              exact Or.inr ⟨regs1, live1, entries1, cap1, es1, allocCap1, hgeom1, he1, hc1, hes1,
                hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, by
                  rw [← hpr]; refine ⟨rfl, ?_⟩
                  unfold lkPsetHdrMem lkSlot24BufFoot; rw [ite_eq_right he1]; sep_ac hm1⟩
          · simp only [hst1, ha, hb, and_false, ↓reduceIte] at hpr
            sym => fsteps; tactic => exact ⟨rfl, hpr⟩
        · simp only [hst1, ha, false_and, and_false, ↓reduceIte] at hpr
          sym => fsteps; tactic => exact ⟨rfl, hpr⟩
      · simp only [hst1, false_and, ↓reduceIte] at hpr; sym => fsteps; tactic => exact ⟨rfl, hpr⟩
    have hult : step.ult cap1 = false := by simp [BitVec.ult, hslt]
    rw [show cap1.toNat - step.toNat = 0 by omega] at hpr; unfold lkPsetInsProbeAux at hpr
    sym => fsteps; tactic =>
      exact Or.inr ⟨regs1, live1, entries1, cap1, es1, allocCap1, hgeom1, he1, hc1, hes1, hcapLt1,
        hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, by
          rw [← hpr]; refine ⟨rfl, ?_⟩
          unfold lkPsetHdrMem lkSlot24BufFoot; rw [ite_eq_right he1]; sep_ac hm1⟩
  by_cases hc0 : cap = 0#64
  · subst hc0; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hRehash _ _ _ _ ?_; dsimp only [lkPsetRehashSpec, vals, Arg.val]
    refine ⟨regs, live, entries, 0#64, len, es, allocCap, R, hes,
      by unfold lkPsetHdrMem; sep_ac hm, fun ok m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨rfl, hnc0, _, _, hlenLt1, regs1, ne, newEs, newAllocCap,
       hgeom1, hneNe, _, hneNone, hle1, hfit1, hlen1, hcnt1, hst1, hmem1, hm1⟩
    · sym => fsteps; tactic => exact Or.inl ⟨rfl, Or.inl rfl, hm1⟩
    have he0 : entries = 0#64 := hec.mpr rfl
    subst he0; simp only [↓reduceIte] at hm1; unfold lkPsetHdrMem at hm1
    sym => fsteps; tactic =>
      exact hJmain (16#64, regs1, AllocMap.insert live ne newAllocCap, ne, newEs, newAllocCap) m1
        ⟨hgeom1, hneNe, hnc0, hlen1, by decide, hle1, hfit1,
          AllocMap.insert_self live ne newAllocCap, hcnt1, hmem1,
          fun hc _ => absurd rfl hc,
          fun _ => ⟨hneNone, hlenLt1, hst1, by simp⟩,
          by unfold lkPsetHdrMem; sep_ac hm1⟩
  have he0 : entries ≠ 0#64 := fun h => hc0 (hec.mp h)
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (fun xs mJ => Jmain xs mJ)
    (fun _ xs mJ h => by dsimp only [Blocks.get, wp, vals, Arg.val]; exact h) (fun J2 hJ2 => ?_)
  by_cases hgrow : cap.ult ((len + 1#64) * 2#64) = true
  · sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hRehash _ _ _ _ ?_; dsimp only [lkPsetRehashSpec, vals, Arg.val]
    refine ⟨regs, live, entries, cap, len, es, allocCap, R, hes,
      by unfold lkPsetHdrMem; sep_ac hm, fun ok m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨rfl, hnc0, _, hncLe, hlenLt1, regs1, ne, newEs, newAllocCap,
       hgeom1, hneNe, _, hneNone, hle1, hfit1, hlen1, hcnt1, hst1, hmem1, hm1⟩
    · sym => fsteps; tactic => exact Or.inl ⟨rfl, Or.inr hgrow, hm1⟩
    rw [ite_eq_right he0] at hm1
    have hneOld : ne ≠ entries := fun h => by
      subst h; rw [hneNone] at hes; nomatch (hes he0).2.2.2.2.2
    have hlive1 : ((AllocMap.insert live ne newAllocCap).erase entries) ne = some newAllocCap := by
      rw [AllocMap.erase_ne _ hneOld, AllocMap.insert_self]
    unfold lkPsetHdrMem at hm1; sym => fsteps; tactic =>
      exact hJmain (cap <<< (1 : BitVec 64), regs1,
        (AllocMap.insert live ne newAllocCap).erase entries, ne, newEs, newAllocCap) m1
        ⟨hgeom1, hneNe, hnc0, hlen1, Nat.lt_of_le_of_lt hncLe (by decide), hle1, hfit1, hlive1,
          hcnt1, hmem1, fun _ hf => absurd (hgrow.symm.trans hf) (by decide),
          fun _ => ⟨hneNone, hlenLt1, hst1, by rw [ite_eq_right he0]⟩,
          by unfold lkPsetHdrMem; sep_ac hm1⟩
  have hgrowF : cap.ult ((len + 1#64) * 2#64) = false := Bool.eq_false_iff.mpr hgrow
  have ⟨hesLen, hcapLt, _, hle, hfit, hlive⟩ := hes he0; sym => fsteps; tactic =>
    exact hJmain (cap, regs, live, entries, es, allocCap) m
      ⟨⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩, he0, hc0, hesLen, hcapLt, hle, hfit, hlive,
        by rw [ite_eq_right he0], fun x y => by simp [he0],
        fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun h =>
          h.elim (fun h1 => absurd h1 hc0)
            (fun h2 => absurd (h2.symm.trans hgrowF) (by decide)),
        by unfold lkPsetHdrMem; sep_ac hm⟩

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
