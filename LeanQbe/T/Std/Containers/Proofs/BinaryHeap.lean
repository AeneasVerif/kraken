/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Src.BinaryHeap
public import LeanQbe.T.Std.Containers.Spec.BinaryHeap
public import LeanQbe.T.Std.Containers.Spec.RingBuf
public import LeanQbe.T.Std.Containers.Spec.BitSet
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Std.Containers.Src.BitSet
import LeanQbe.T.Std.Containers.Src.RingBuf
import LeanQbe.T.Std.Containers.Proofs.BitSet
import LeanQbe.T.Std.Containers.Proofs.RingBuf
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.FastInterp.LayoutLemmas
import Kraken.Separation

/-!
# Verified Binary Min-Heap & Combined P2 Container Certificates
(`Std/Containers/Proofs/BinaryHeap.lean`)

End-to-end FrameCalc WP proofs (`<= std3`), `SegCert`, `ModuleOk`, `NativeProc` (`c0BHeapExecProc`),
and `FastInterp.Spec6At` (`c0BHeapFi6Spec6`) for `c0BinaryHeapMod`, plus the combined
`c0ContainersP2Mod_moduleOk` certificate covering all 38 functions across `c0BitSetMod`,
`c0RingBufMod`, and `c0BinaryHeapMod`.

Reuses shared byte/ops/array64/region/`Spec6At` helpers from `Proofs.RingBuf`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true
set_option framecalc.check true

namespace LeanQbe.T.Std.Containers.Proofs.BinaryHeap

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Native
open LeanQbe.T.Std.Containers.Src.BinaryHeap
open LeanQbe.T.Std.Containers.Spec.BinaryHeap
open LeanQbe.T.Std.Containers.Proofs.RingBuf

public section

/-! ## 1. `BinHeap.RawAt` & `BinHeap.At` Separation-Logic Frame Helpers -/

private theorem bv64_toNat_of_lt61 {n : Nat} (hn : n < 2 ^ 61) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem rawAt_elim {pH pData : BitVec 64} {xs : List (BitVec 64)} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BinHeap.RawAt pH pData xs cap ⋆ R) m) :
    ∃ slack : List (BitVec 64),
      BinHeap.Wf cap xs slack ∧
      (bytes pH (C0BinHeap.mk pData (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 cap)).toBytes ⋆
        array (t := i64) pData (xs ++ slack) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨slack, hwf, hm1⟩, hm2⟩
  exact ⟨slack, hwf, sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩⟩

private theorem rawAt_intro {pH pData : BitVec 64} {xs slack : List (BitVec 64)} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : BinHeap.Wf cap xs slack)
    (hm : (bytes pH (C0BinHeap.mk pData (BitVec.ofNat 64 xs.length)
                      (BitVec.ofNat 64 cap)).toBytes ⋆
            array (t := i64) pData (xs ++ slack) ⋆ R) m) :
    (BinHeap.RawAt pH pData xs cap ⋆ R) m := by
  have hm' :
      ((bytes pH (C0BinHeap.mk pData (BitVec.ofNat 64 xs.length)
                    (BitVec.ofNat 64 cap)).toBytes ⋆
        array (t := i64) pData (xs ++ slack)) ⋆ R) m := sep_cast hm (by ac_rfl)
  rcases sep_iff.mp hm' with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨slack, hwf, hm1⟩, hm2⟩

private theorem at_elim {pH pData : BitVec 64} {xs : List (BitVec 64)} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BinHeap.At pH pData xs cap ⋆ R) m) :
    IsMinHeap xs ∧ (BinHeap.RawAt pH pData xs cap ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hmin, hraw⟩, hm2⟩
  exact ⟨hmin, sep_iff.mpr ⟨m1, m2, hu, hd, hraw, hm2⟩⟩

private theorem at_intro {pH pData : BitVec 64} {xs : List (BitVec 64)} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hmin : IsMinHeap xs) (hm : (BinHeap.RawAt pH pData xs cap ⋆ R) m) :
    (BinHeap.At pH pData xs cap ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hmin, hm1⟩, hm2⟩

private theorem isMinHeap_nil : IsMinHeap [] :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private theorem rawAt_append_elim {pH pData : BitVec 64} {xs : List (BitVec 64)} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BinHeap.RawAt pH pData xs cap ⋆ R) m) :
    ∃ slack : List (BitVec 64),
      BinHeap.Wf cap xs slack ∧
      (bytes pH (C0BinHeap.mk pData (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 cap)).toBytes ⋆
        (array (t := i64) pData (xs ++ slack) ⋆ R)) m := by
  obtain ⟨slack, hwf, hm1⟩ := rawAt_elim hm
  exact ⟨slack, hwf, sep_cast hm1 (by ac_rfl)⟩

private theorem listSwap_comm {α : Type _} [Inhabited α] (xs : List α) {i j : Nat}
    (hne : i ≠ j) (hi : i < xs.length) (hj : j < xs.length) :
    listSwap xs i j = listSwap xs j i := by
  unfold listSwap
  rw [getElem!_pos xs i hi, getElem!_pos xs j hj]
  exact List.set_comm _ _ hne

private theorem listSwap_append_left {α : Type _} [Inhabited α] (xs ys : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    listSwap (xs ++ ys) i j = listSwap xs i j ++ ys := by
  unfold listSwap
  rw [getElem!_pos (xs ++ ys) j (by simp; omega),
    getElem!_pos (xs ++ ys) i (by simp; omega),
    getElem!_pos xs j hj, getElem!_pos xs i hi,
    List.getElem_append_left hj, List.getElem_append_left hi,
    List.set_append_left (h := hi), List.set_append_left (h := by simp [hj])]

private theorem listSwap_eq_set {α : Type _} [Inhabited α] (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    listSwap xs i j = (xs.set i xs[j]).set j xs[i] := by
  unfold listSwap
  rw [getElem!_pos xs j hj, getElem!_pos xs i hi]

/-! ## 2. Weakest-Precondition Proofs: Core Operations -/

theorem c0_bheap_init_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bheap_init.as) (m : Mem 64)
      (Q : Post c0_bheap_init.rs) (X : XPost),
    c0BHeapInitSpec xs m Q X → Func.wp Γ c0_bheap_init.body xs m Q X := by
  dsimp only [c0_bheap_init]
  rintro ⟨pH, pData, cap, ⟨⟩⟩ m Q X ⟨hcap61, hdr0, initSlots, R, hhdr0, hinitLen, hm, hQ⟩
  have hm_reg : (region pH C0BinHeap.sizeof ⋆ (array (t := i64) pData initSlots ⋆ R)) m := by
    have hm1 : (bytes pH hdr0 ⋆ (array (t := i64) pData initSlots ⋆ R)) m :=
      sep_cast hm (by ac_rfl)
    have h2 := sep_mono (fun _ h => bytes_to_region h) hm1
    rwa [hhdr0] at h2
  obtain ⟨h0, hm_h0⟩ := C0BinHeap.of_region_frame hm_reg
  clear hm hm_reg
  have hcapBv : BitVec.ofNat 64 cap.toNat = cap := by simp
  unfold Func.wp c0_bheap_init_body
  sym =>
    fsteps
    all_goals ftactic =>
      refine at_intro isMinHeap_nil
        (rawAt_intro (slack := initSlots) ⟨hcap61, by simpa using hinitLen⟩ ?_)
      simp only [List.length_nil, List.nil_append, hcapBv]
      framecalc

theorem c0_bheap_clear_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bheap_clear.as) (m : Mem 64)
      (Q : Post c0_bheap_clear.rs) (X : XPost),
    c0BHeapClearSpec xs m Q X → Func.wp Γ c0_bheap_clear.body xs m Q X := by
  dsimp only [c0_bheap_clear]
  rintro ⟨pH, ⟨⟩⟩ m Q X ⟨pData, xs, cap, R, hm_at, hQ⟩
  obtain ⟨slack, hwf, hm⟩ := rawAt_elim hm_at
  unfold Func.wp c0_bheap_clear_body
  sym =>
    fsteps
    all_goals ftactic =>
      refine at_intro isMinHeap_nil
        (rawAt_intro (slack := xs ++ slack) ⟨hwf.1, by simp [hwf.2]⟩ ?_)
      simp only [List.length_nil, List.nil_append]
      framecalc

theorem c0_bheap_len_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bheap_len.as) (m : Mem 64)
      (Q : Post c0_bheap_len.rs) (X : XPost),
    c0BHeapLenSpec xs m Q X → Func.wp Γ c0_bheap_len.body xs m Q X := by
  dsimp only [c0_bheap_len]
  rintro ⟨pH, ⟨⟩⟩ m Q X ⟨pData, xs, cap, R, hm_at, hQ⟩
  obtain ⟨slack, hwf, hm⟩ := rawAt_elim hm_at
  unfold Func.wp c0_bheap_len_body
  sym =>
    fsteps
    all_goals ftactic => exact hm_at

theorem c0_bheap_empty_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bheap_empty.as) (m : Mem 64)
      (Q : Post c0_bheap_empty.rs) (X : XPost),
    c0BHeapEmptySpec xs m Q X → Func.wp Γ c0_bheap_empty.body xs m Q X := by
  dsimp only [c0_bheap_empty]
  rintro ⟨pH, ⟨⟩⟩ m Q X ⟨pData, xs, cap, R, hm_at, hQ⟩
  obtain ⟨slack, hwf, hm⟩ := rawAt_elim hm_at
  have hlen61 : xs.length < 2 ^ 61 := by have := hwf.1; have := hwf.2; omega
  unfold Func.wp c0_bheap_empty_body
  by_cases hemp : xs.length = 0
  · simp only [hemp, beq_self_eq_true, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; have := hemp; rw [this] at *; omega)
        | exact hm_at
  · have hnz : BitVec.ofNat 64 xs.length ≠ 0#64 := by
      intro h; apply hemp
      have ht := congrArg BitVec.toNat h
      rw [bv64_toNat_of_lt61 hlen61] at ht; exact ht
    simp only [mt beq_iff_eq.mp hemp, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; exact hnz ‹_›)
        | exact hm_at

theorem c0_bheap_peek_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bheap_peek.as) (m : Mem 64)
      (Q : Post c0_bheap_peek.rs) (X : XPost),
    c0BHeapPeekSpec xs m Q X → Func.wp Γ c0_bheap_peek.body xs m Q X := by
  dsimp only [c0_bheap_peek]
  rintro ⟨pH, pOut, ⟨⟩⟩ m Q X ⟨pData, oldOut, xs, cap, R, hm_at, hQ⟩
  obtain ⟨slack, hwf, hm⟩ := rawAt_elim (R := cell64 pOut oldOut ⋆ R) (sep_cast hm_at (by ac_rfl))
  have hlen61 : xs.length < 2 ^ 61 := by have := hwf.1; have := hwf.2; omega
  unfold Func.wp c0_bheap_peek_body
  cases xs with
  | nil =>
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; simp only [List.length_nil] at *; omega)
        | exact hm_at
  | cons v rest =>
    rw [List.cons_append, ← array64_eq_array, array64_isArray.cons] at hm
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso
           have ht := congrArg BitVec.toNat ‹_›
           simp only [List.length_cons, show (0 : BitVec 64).toNat = 0 from rfl] at ht hlen61
           rw [bv64_toNat_of_lt61 hlen61] at ht; omega)
        | (refine sep_cast (rawAt_intro hwf (R := cell64 pOut v ⋆ R) ?_) (by ac_rfl)
           rw [List.cons_append, ← array64_eq_array, array64_isArray.cons]; framecalc)

theorem c0_bheap_sift_up_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bheap_sift_up.as) (m : Mem 64)
      (Q : Post c0_bheap_sift_up.rs) (X : XPost),
    c0BHeapSiftUpSpec xs m Q X → Func.wp Γ c0_bheap_sift_up.body xs m Q X := by
  dsimp only [c0_bheap_sift_up]
  rintro ⟨pData, idx, ⟨⟩⟩ m Q X ⟨xs, slack, R, hidx, hfit, hm, hQ⟩
  unfold Func.wp c0_bheap_sift_up_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record
        (ts := [i64]) (α := List (BitVec 64) × Nat)
        (fun st => (BitVec.ofNat 64 st.2, ()))
        (fun st => st.2)
        (fun st => st.1.length = xs.length ∧ st.2 < st.1.length ∧
          siftUpList st.1 st.2 = siftUpList xs idx.toNat)
        (fun st => array (t := i64) pData (st.1 ++ slack))
        R
        ?_ ?_
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            have hst := hJ (xs, idx.toNat) m ⟨rfl, hidx, rfl⟩ hm
            simpa using hst
      · intro J ⟨cur, i⟩ ml ⟨hclen, hilt, hsu⟩ hml ih
        dsimp only at hclen hilt hsu hml ⊢
        cases i with
        | zero =>
          t_wp_unfold
          constructor <;> intro hc
          · exfalso
            exact absurd hc (by decide)
          · apply hQ ml
            have h0 : siftUpList cur 0 = cur := by simp [siftUpList]
            rw [← hsu, h0]
            exact hml
        | succ i' =>
          have hp_bv : (BitVec.ofNat 64 (i' + 1) - 1#64) >>> (1 : Nat) =
              BitVec.ofNat 64 (i' / 2) := by
            apply BitVec.eq_of_toNat_eq
            have h1_le : (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (i' + 1)).toNat := by
              simp [Nat.mod_eq_of_lt (by omega : i' + 1 < 2 ^ 64)]
            rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1_le),
              BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i' + 1 < 2 ^ 64),
              show (1 : Nat) % 2 ^ 64 = 1 from rfl,
              Nat.shiftRight_eq_div_pow]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i' / 2 < 2 ^ 64)]
            rfl
          have hi_div : (BitVec.ofNat 64 (i' + 1) * 8#64).toNat / 8 = i' + 1 :=
            u64_ofNat_mul8_div8 (by omega)
          have hp_div : ((BitVec.ofNat 64 (i' + 1) - 1#64) >>> (1 : Nat) * 8#64).toNat / 8 =
              i' / 2 := by
            rw [hp_bv]; exact u64_ofNat_mul8_div8 (by omega)
          have hi_raw : (i' + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = i' + 1 := by
            rw [Nat.mod_eq_of_lt (by omega : i' + 1 < 2 ^ 64)]; exact raw_mul8_div8 (by omega)
          have hp_raw : ((BitVec.ofNat 64 (i' + 1) - 1#64) >>> (1 : Nat)).toNat *
              (8 % 2 ^ 64) % 2 ^ 64 / 8 = i' / 2 := by
            rw [hp_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i' / 2 < 2 ^ 64)]
            exact raw_mul8_div8 (by omega)
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i _ m1 pk1 hpk1 _ _ m2 pk2 hpk2 _ hm2
                rw [list_getElem_eq_getElem! (cur ++ slack) _ hi_raw,
                  list_getElem_eq_getElem! (cur ++ slack) _ hp_raw,
                  getElem!_pos (cur ++ slack) (i' + 1) (by simp; omega),
                  getElem!_pos (cur ++ slack) (i' / 2) (by simp; omega),
                  List.getElem_append_left hilt, List.getElem_append_left (by omega)] at hc
                rw [list_getElem_eq_getElem! (cur ++ slack) _ hp_div,
                  getElem!_pos (cur ++ slack) (i' / 2) (by simp; omega),
                  List.getElem_append_left (by omega), hi_div] at hpk1
                rw [list_getElem_eq_getElem! (cur ++ slack) _ hi_div,
                  getElem!_pos (cur ++ slack) (i' + 1) (by simp; omega),
                  List.getElem_append_left hilt, hp_div] at hpk2
                have hlt : cur[i' + 1]'hilt < cur[i' / 2]'(by omega) := hc
                rw [hpk2, hpk1] at hm2
                have hsw : ((cur ++ slack).set (i' + 1) cur[i' / 2]).set (i' / 2) cur[i' + 1] =
                    listSwap cur (i' + 1) (i' / 2) ++ slack := by
                  rw [← listSwap_append_left cur slack hilt (by omega),
                    listSwap_eq_set (cur ++ slack) (by simp; omega) (by simp; omega),
                    List.getElem_append_left hilt, List.getElem_append_left (by omega)]
                rw [hsw] at hm2
                have hsu' : siftUpList (listSwap cur (i' + 1) (i' / 2)) (i' / 2) =
                    siftUpList xs idx.toNat := by
                  conv at hsu => lhs; unfold siftUpList
                  dsimp only at hsu
                  rw [ite_eq_left hilt, show i' + 1 - 1 = i' by omega,
                    getElem!_pos cur (i' + 1) hilt, getElem!_pos cur (i' / 2) (by omega),
                    ite_eq_left hlt] at hsu
                  exact hsu
                have hnext := ih (listSwap cur (i' + 1) (i' / 2), i' / 2) _ (by dsimp; omega)
                  ⟨by simp [listSwap_length, hclen], by simp [listSwap_length]; omega, hsu'⟩ hm2
                dsimp only at hnext
                change J ((BitVec.ofNat 64 (i' + 1) - 1#64) >>> (1 : Nat), ()) m2
                rw [hp_bv]
                exact hnext
            · ftactic =>
                rw [list_getElem_eq_getElem! (cur ++ slack) _ hi_raw,
                  list_getElem_eq_getElem! (cur ++ slack) _ hp_raw,
                  getElem!_pos (cur ++ slack) (i' + 1) (by simp; omega),
                  getElem!_pos (cur ++ slack) (i' / 2) (by simp; omega),
                  List.getElem_append_left hilt, List.getElem_append_left (by omega)] at hc
                have hge : ¬ cur[i' + 1]'hilt < cur[i' / 2]'(by omega) := hc
                have hdone : siftUpList cur (i' + 1) = cur := by
                  conv => lhs; unfold siftUpList
                  dsimp only
                  rw [ite_eq_left hilt, show i' + 1 - 1 = i' by omega,
                    getElem!_pos cur (i' + 1) hilt, getElem!_pos cur (i' / 2) (by omega),
                    ite_eq_right hge]
                rw [← hsu, hdone]
                exact hml

private theorem siftDownList_ge (xs : List (BitVec 64)) {i : Nat} (hge : ¬ i < xs.length / 2) :
    siftDownList xs i = xs := by
  unfold siftDownList
  exact dite_eq_right hge

private theorem siftDownList_lt (xs : List (BitVec 64)) {i : Nat} (hlt : i < xs.length / 2)
    (best : Nat)
    (hbest : best =
      if 2 * i + 2 < xs.length ∧ xs[2 * i + 2]! < xs[2 * i + 1]! then 2 * i + 2 else 2 * i + 1)
    (hc : xs[best]! < xs[i]!) :
    siftDownList xs i = siftDownList (listSwap xs i best) best := by
  conv => lhs; unfold siftDownList
  rw [dite_eq_left hlt]
  dsimp only
  rw [show (2 * i + 1 + 1) = 2 * i + 2 by omega, ← hbest, ite_eq_left hc]

private theorem siftDownList_stop (xs : List (BitVec 64)) {i : Nat} (hlt : i < xs.length / 2)
    (best : Nat)
    (hbest : best =
      if 2 * i + 2 < xs.length ∧ xs[2 * i + 2]! < xs[2 * i + 1]! then 2 * i + 2 else 2 * i + 1)
    (hc : ¬ xs[best]! < xs[i]!) :
    siftDownList xs i = xs := by
  conv => lhs; unfold siftDownList
  rw [dite_eq_left hlt]
  dsimp only
  rw [show (2 * i + 1 + 1) = 2 * i + 2 by omega, ← hbest, ite_eq_right hc]

theorem c0_bheap_sift_down_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bheap_sift_down.as) (m : Mem 64)
      (Q : Post c0_bheap_sift_down.rs) (X : XPost),
    c0BHeapSiftDownSpec xs m Q X → Func.wp Γ c0_bheap_sift_down.body xs m Q X := by
  dsimp only [c0_bheap_sift_down]
  rintro ⟨pData, len, idx, ⟨⟩⟩ m Q X ⟨xs, slack, R, hlen, hidx, hfit, hm, hQ⟩
  unfold Func.wp c0_bheap_sift_down_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record
        (ts := [i64]) (α := List (BitVec 64) × Nat)
        (fun st => (BitVec.ofNat 64 st.2, ()))
        (fun st => xs.length - st.2)
        (fun st => st.1.length = xs.length ∧ st.2 ≤ st.1.length ∧
          siftDownList st.1 st.2 = siftDownList xs idx.toNat)
        (fun st => array (t := i64) pData (st.1 ++ slack))
        R
        ?_ ?_
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            have hst := hJ (xs, idx.toNat) m ⟨rfl, hidx, rfl⟩ hm
            simpa using hst
      · intro J ⟨cur, i⟩ ml ⟨hclen, hile, hsd⟩ hml ih
        dsimp only at hclen hile hsd hml ⊢
        by_cases hlt : i < xs.length / 2
        · have hleft_lt : 2 * i + 1 < cur.length := by omega
          have hleft_bv : BitVec.ofNat 64 i <<< (1 : Nat) + 1#64 = BitVec.ofNat 64 (2 * i + 1) := by
            apply BitVec.eq_of_toNat_eq
            have hsh : (BitVec.ofNat 64 i <<< (1 : Nat)).toNat = 2 * i := by
              rw [BitVec.toNat_shiftLeft, bv64_toNat_of_lt61 (by omega), Nat.shiftLeft_eq,
                Nat.mod_eq_of_lt (by omega)]
              omega
            rw [BitVec.toNat_add, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega), bv64_toNat_of_lt61 (by omega)]
          have hright_bv : (BitVec.ofNat 64 i <<< (1 : Nat) + 1#64) + 1#64 =
              BitVec.ofNat 64 (2 * i + 2) := by
            apply BitVec.eq_of_toNat_eq
            rw [hleft_bv, BitVec.toNat_add, bv64_toNat_of_lt61 (by omega),
              show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega), bv64_toNat_of_lt61 (by omega)]
          have hleft_div : ((BitVec.ofNat 64 i <<< (1 : Nat) + 1#64) * 8#64).toNat / 8 =
              2 * i + 1 := by
            rw [hleft_bv]; exact u64_ofNat_mul8_div8 (by omega)
          let best :=
            if 2 * i + 2 < cur.length ∧ cur[2 * i + 2]! < cur[2 * i + 1]! then 2 * i + 2
            else 2 * i + 1
          have hbest_lt : best < cur.length := by dsimp [best]; split <;> omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_group (ts := [i64, i64])
                  (fun bs m1 => m1 = ml ∧ bs = (BitVec.ofNat 64 best, cur[best]!, ()))
                  ?_ ?_
                · intro J1 ⟨bestBv, bestVal, ⟨⟩⟩ m1 ⟨rfl, hbs_eq⟩
                  cases hbs_eq
                  have hi_lt_best : i < best := by dsimp [best]; split <;> omega
                  have hi_div : (BitVec.ofNat 64 i * 8#64).toNat / 8 = i :=
                    u64_ofNat_mul8_div8 (by omega)
                  have hb_div : (BitVec.ofNat 64 best * 8#64).toNat / 8 = best :=
                    u64_ofNat_mul8_div8 (by omega)
                  have hi_raw : i % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = i := by
                    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
                    exact raw_mul8_div8 (by omega : i < 2 ^ 61)
                  rw [getElem!_pos cur best hbest_lt]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i hc m1 pk1 hpk1 _ _ m2 pk2 hpk2 _ hm2
                        rw [list_getElem_eq_getElem! (cur ++ slack) _ hi_raw,
                          getElem!_pos (cur ++ slack) i (by simp; omega),
                          List.getElem_append_left (by omega)] at hc
                        rw [hi_div] at hpk1
                        rw [hb_div, list_getElem_eq_getElem! (cur ++ slack) _ hi_div,
                          getElem!_pos (cur ++ slack) i (by simp; omega),
                          List.getElem_append_left (by omega)] at hpk2
                        have hlt_bv : cur[best]! < cur[i]! := by
                          rw [getElem!_pos cur best hbest_lt, getElem!_pos cur i (by omega)]
                          exact hc
                        rw [hpk2, hpk1] at hm2
                        have hsw : ((cur ++ slack).set i cur[best]).set best cur[i] =
                            listSwap cur i best ++ slack := by
                          rw [← listSwap_append_left cur slack (by omega) hbest_lt,
                            listSwap_eq_set (cur ++ slack) (by simp; omega) (by simp; omega),
                            List.getElem_append_left hbest_lt, List.getElem_append_left (by omega)]
                        rw [hsw] at hm2
                        have hsd' : siftDownList (listSwap cur i best) best =
                            siftDownList xs idx.toNat := by
                          rwa [← siftDownList_lt cur (by omega) best rfl hlt_bv]
                        have hnext := ih (listSwap cur i best, best) _ (by dsimp; omega)
                          ⟨by simp [listSwap_length, hclen], by simp [listSwap_length]; omega,
                            hsd'⟩ hm2
                        simpa using hnext
                    · ftactic =>
                        rw [list_getElem_eq_getElem! (cur ++ slack) _ hi_raw,
                          getElem!_pos (cur ++ slack) i (by simp; omega),
                          List.getElem_append_left (by omega)] at hc
                        have hnl : ¬ cur[best]! < cur[i]! := by
                          rw [getElem!_pos cur best hbest_lt, getElem!_pos cur i (by omega)]
                          exact hc
                        rw [← hsd, siftDownList_stop cur (by omega) best rfl hnl]
                        exact hml
                · intro J1 hJ1
                  by_cases hr : 2 * i + 2 < cur.length
                  · have hright_div :
                        ((BitVec.ofNat 64 i <<< (1 : Nat) + 1#64 + 1#64) * 8#64).toNat / 8 =
                          2 * i + 2 := by
                      rw [hright_bv]; exact u64_ofNat_mul8_div8 (by omega)
                    have hleft_raw :
                        ((BitVec.ofNat 64 i <<< (1 : Nat)).toNat + 1) % 2 ^ 64 *
                          (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * i + 1 := by
                      have hsh : (BitVec.ofNat 64 i <<< (1 : Nat)).toNat = 2 * i := by
                        rw [BitVec.toNat_shiftLeft, bv64_toNat_of_lt61 (by omega),
                          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
                        omega
                      rw [hsh, Nat.mod_eq_of_lt (by omega : 2 * i + 1 < 2 ^ 64)]
                      exact raw_mul8_div8 (by omega : 2 * i + 1 < 2 ^ 61)
                    have hright_raw :
                        ((BitVec.ofNat 64 i <<< (1 : Nat)).toNat + 1 + 1) % 2 ^ 64 *
                          (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * i + 2 := by
                      have hsh : (BitVec.ofNat 64 i <<< (1 : Nat)).toNat = 2 * i := by
                        rw [BitVec.toNat_shiftLeft, bv64_toNat_of_lt61 (by omega),
                          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
                        omega
                      rw [hsh, Nat.mod_eq_of_lt (by omega : 2 * i + 1 + 1 < 2 ^ 64)]
                      exact raw_mul8_div8 (by omega : 2 * i + 2 < 2 ^ 61)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_join_group (ts := [i64, i64])
                            (fun bs m1 => m1 = ml ∧ bs = (BitVec.ofNat 64 best, cur[best]!, ()))
                            (fun J2 xs _ ⟨hm1, hxs⟩ => by
                              rw [hm1, hxs]
                              simp only [Blocks.get_here, wp_jump]
                              dsimp only [vals, Arg.val]
                              exact hJ1 _ ml ⟨rfl, rfl⟩)
                            fun J2 hJ2 => by
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    rename_i hc
                                    rw [list_getElem_eq_getElem! (cur ++ slack) _ hleft_raw,
                                      list_getElem_eq_getElem! (cur ++ slack) _ hright_raw,
                                      getElem!_pos (cur ++ slack) (2 * i + 1) (by simp; omega),
                                      getElem!_pos (cur ++ slack) (2 * i + 2) (by simp; omega),
                                      List.getElem_append_left hleft_lt,
                                      List.getElem_append_left hr] at hc
                                    have hb_eq : best = 2 * i + 2 := by
                                      dsimp [best]
                                      rw [ite_eq_left ⟨hr, by
                                        rw [getElem!_pos cur (2 * i + 2) hr,
                                          getElem!_pos cur (2 * i + 1) hleft_lt]
                                        exact hc⟩]
                                    have hr_bv :
                                        (BitVec.ofNat 64 i <<< OfNat.ofNat 1 + 1 + 1 : BitVec 64) =
                                          BitVec.ofNat 64 (2 * i + 2) := hright_bv
                                    rw [list_getElem_eq_getElem! (cur ++ slack) _ hright_div,
                                      getElem!_pos (cur ++ slack) (2 * i + 2) (by simp; omega),
                                      List.getElem_append_left hr, hr_bv]
                                    exact ⟨rfl, by simp [hb_eq, getElem!_pos cur (2 * i + 2) hr]⟩
                                · ftactic =>
                                    rename_i hc
                                    rw [list_getElem_eq_getElem! (cur ++ slack) _ hleft_raw,
                                      list_getElem_eq_getElem! (cur ++ slack) _ hright_raw,
                                      getElem!_pos (cur ++ slack) (2 * i + 1) (by simp; omega),
                                      getElem!_pos (cur ++ slack) (2 * i + 2) (by simp; omega),
                                      List.getElem_append_left hleft_lt,
                                      List.getElem_append_left hr] at hc
                                    have hb_eq : best = 2 * i + 1 := by
                                      dsimp [best]
                                      rw [ite_eq_right (fun hcond => by
                                        rw [getElem!_pos cur (2 * i + 2) hr,
                                          getElem!_pos cur (2 * i + 1) hleft_lt] at hcond
                                        exact hc hcond.2)]
                                    rw [list_getElem_eq_getElem! (cur ++ slack) _ hleft_div,
                                      getElem!_pos (cur ++ slack) (2 * i + 1) (by simp; omega),
                                      List.getElem_append_left hleft_lt,
                                      show (BitVec.ofNat 64 i <<< OfNat.ofNat 1 + 1 : BitVec 64) =
                                        BitVec.ofNat 64 (2 * i + 1) from hleft_bv]
                                    have hl_eq :
                                        cur[2 * i + 1]! = cur[2 * i + 1]'hleft_lt :=
                                      getElem!_pos cur (2 * i + 1) hleft_lt
                                    exact ⟨rfl, by simp [hb_eq, hl_eq]⟩
                  · t_wp_unfold
                    constructor <;> intro hc
                    · exfalso
                      simp only [BitVec.ult, decide_eq_true_eq] at hc
                      rw [show (BitVec.ofNat 64 i <<< OfNat.ofNat 1 + 1 + 1 : BitVec 64) =
                        BitVec.ofNat 64 (2 * i + 2) from hright_bv,
                        bv64_toNat_of_lt61 (by omega), ← hlen] at hc
                      exact hr (hclen.symm ▸ hc)
                    · have hb_eq : best = 2 * i + 1 := by
                        dsimp [best]; rw [ite_eq_right (fun hcond => hr hcond.1)]
                      dsimp only [vals, Arg.val]
                      rw [list_getElem_eq_getElem! (cur ++ slack) _ hleft_div,
                        getElem!_pos (cur ++ slack) (2 * i + 1) (by simp; omega),
                        List.getElem_append_left hleft_lt,
                        show (BitVec.ofNat 64 i <<< OfNat.ofNat 1 + 1 : BitVec 64) =
                          BitVec.ofNat 64 (2 * i + 1) from hleft_bv]
                      exact hJ1 _ ml ⟨rfl, by simp [hb_eq, getElem!_pos cur (2 * i + 1) hleft_lt]⟩
            · tactic =>
                exfalso
                simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                  Nat.pow_one, ← hlen] at *
                rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)] at *
                omega
        · t_wp_unfold
          constructor <;> intro hc
          · exfalso
            simp only [BitVec.ult, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
              Nat.pow_one, ← hlen, decide_eq_true_eq] at hc
            rw [bv64_toNat_of_lt61 (by omega)] at hc
            exact hlt hc
          · apply hQ ml
            rw [← hsd, siftDownList_ge cur (by omega)]
            exact hml

private theorem list_cons_set_zero_append {α : Type _} (v u : α) (zs slack : List α)
    (hne : zs ≠ []) :
    ((v :: zs) ++ slack).set 0 u = (u :: zs.dropLast) ++ (zs.getLast hne :: slack) := by
  have hdrop : zs.dropLast ++ [zs.getLast hne] = zs := List.dropLast_concat_getLast hne
  rw [List.cons_append, List.set_cons_zero]
  conv => lhs; rhs; lhs; rw [← hdrop]
  simp [List.append_assoc]

theorem c0_bheap_push_wp (Γ : Env) (hSiftUp : Γ.Has "c0_bheap_sift_up" c0BHeapSiftUpSpec) :
    ∀ (xs : Tup Val c0_bheap_push.as) (m : Mem 64)
      (Q : Post c0_bheap_push.rs) (X : XPost),
    c0BHeapPushSpec xs m Q X → Func.wp Γ c0_bheap_push.body xs m Q X := by
  dsimp only [c0_bheap_push]
  rintro ⟨pH, val, ⟨⟩⟩ m Q X ⟨pData, xs, cap, R, hm_at, hQ⟩
  obtain ⟨slack, hwf, hm⟩ := rawAt_elim hm_at
  have hcap61 : cap < 2 ^ 61 := hwf.1
  have hlen61 : xs.length < 2 ^ 61 := by have := hwf.2; omega
  unfold Func.wp c0_bheap_push_body
  by_cases hok : xs.length < cap
  · dsimp only at hQ
    simp only [hok, ↓reduceIte] at hQ ⊢
    rcases slack with _ | ⟨s0, slack'⟩
    · have := hwf.2; simp at this; omega
    · have hxs_div : (BitVec.ofNat 64 xs.length * 8#64).toNat / 8 = xs.length :=
        u64_ofNat_mul8_div8 (by omega)
      have hlen1 : BitVec.ofNat 64 xs.length + 1#64 = BitVec.ofNat 64 (xs.length + 1) :=
        bv64_add_ofNat_eq (by omega)
      have hset_eq : (xs ++ s0 :: slack').set xs.length val = (xs ++ [val]) ++ slack' := by
        simp [List.set_append_right]
      sym =>
        fsteps_nogrp
        · ftactic =>
            apply wp_call_of_spec
            apply hSiftUp
            dsimp only [vals, Arg.val, c0BHeapSiftUpSpec]
            rename_i pk1 hpk1 _ _ _ hm_post
            rw [hxs_div] at hpk1
            subst hpk1
            rw [hset_eq] at hm_post
            dsimp only at hm_post
            refine ⟨xs ++ [val], slack',
              bytes pH (C0BinHeap.mk pData (BitVec.ofNat 64 xs.length + 1#64)
                (BitVec.ofNat 64 cap)).toBytes ⋆ R,
              by simp [bv64_toNat_of_lt61 hlen61], by have := hwf.2; simp at this ⊢; omega,
              sep_cast hm_post (by ac_rfl), fun m' hm' => ?_⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                refine rawAt_intro (slack := slack') ⟨hwf.1, ?_⟩ ?_
                · change (siftUpList (xs ++ [val]) xs.length).length + slack'.length = cap
                  rw [siftUpList_length, List.length_append, List.length_singleton]
                  have := hwf.2; simp at this; omega
                · have hblen : (bheapPushList xs val).length = xs.length + 1 := by
                    dsimp [bheapPushList]; rw [siftUpList_length, List.length_append]; rfl
                  have hpu : siftUpList (xs ++ [val]) xs.length = bheapPushList xs val := rfl
                  rw [bv64_toNat_of_lt61 hlen61, hpu] at hm'
                  rw [hblen, ← hlen1]
                  exact sep_cast hm' (by ac_rfl)
  · dsimp only at hQ
    simp only [hok, ↓reduceIte] at hQ ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; rw [bv64_toNat_of_lt61 hlen61, bv64_toNat_of_lt61 hcap61] at *; omega)
        | exact hm_at

theorem c0_bheap_pop_wp (Γ : Env) (hSiftDown : Γ.Has "c0_bheap_sift_down" c0BHeapSiftDownSpec) :
    ∀ (xs : Tup Val c0_bheap_pop.as) (m : Mem 64)
      (Q : Post c0_bheap_pop.rs) (X : XPost),
    c0BHeapPopSpec xs m Q X → Func.wp Γ c0_bheap_pop.body xs m Q X := by
  dsimp only [c0_bheap_pop]
  rintro ⟨pH, pOut, ⟨⟩⟩ m Q X ⟨pData, oldOut, xs, cap, R, hm_at, hQ⟩
  obtain ⟨slack, hwf, hm⟩ := rawAt_elim (R := cell64 pOut oldOut ⋆ R) (sep_cast hm_at (by ac_rfl))
  have hlen61 : xs.length < 2 ^ 61 := by have := hwf.1; have := hwf.2; omega
  unfold Func.wp c0_bheap_pop_body
  cases xs with
  | nil =>
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; simp only [List.length_nil] at *; omega)
        | exact hm_at
  | cons v rest =>
    cases rest with
    | nil =>
      rw [List.singleton_append, ← array64_eq_array, array64_isArray.cons] at hm
      have hsub0 : BitVec.ofNat 64 [v].length - 1#64 = 0#64 := by simp
      dsimp only [bheapPopList] at hQ
      sym =>
        fsteps
        ftactic =>
          refine sep_cast (rawAt_intro (xs := []) (slack := v :: slack) (R := cell64 pOut v ⋆ R)
            ⟨hwf.1, by have := hwf.2; simp at this ⊢; omega⟩ ?_) (by ac_rfl)
          simp only [List.length_nil, List.nil_append, ← array64_eq_array, array64_isArray.cons]
          rw [hsub0] at *
          framecalc
    | cons b bs =>
      have hlen_bb : (b :: bs).length + 1 < 2 ^ 61 := hlen61
      have hsub : BitVec.ofNat 64 (v :: b :: bs).length - 1#64 =
          BitVec.ofNat 64 (b :: bs).length := by
        rw [List.length_cons (a := v)]
        exact bv64_sub_ofNat_eq (by omega) (by omega)
      have hnn_div : (BitVec.ofNat 64 (b :: bs).length * 8#64).toNat / 8 = (b :: bs).length :=
        u64_ofNat_mul8_div8 (by omega)
      have hblt : (b :: bs).length < (v :: b :: bs).length := by simp
      have hlast_eq : ((v :: b :: bs) ++ slack)[(b :: bs).length]'(by
          simp only [List.length_append, List.length_cons]; omega) =
          (b :: bs).getLast (by simp) := by
        rw [List.getElem_append_left hblt, List.getLast_eq_getElem (l := b :: bs) (by simp)]
        rfl
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (ts := [])
            (fun _ m2 => (BinHeap.RawAt pH pData (bheapPopList (v :: b :: bs)) cap ⋆
              cell64 pOut v ⋆ R) m2)
            (fun J2 _ m2 hm2 => by
              simp only [Blocks.get_here, wp_ret]
              exact hQ m2 (by simpa using hm2))
            fun J2 hJ2 => by
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec
                  apply hSiftDown
                  dsimp only [vals, Arg.val, c0BHeapSiftDownSpec]
                  rename_i pk1 hpk1 _ hm_post
                  have hnn_div' :
                      ((BitVec.ofNat 64 (v :: b :: bs).length - 1#64) * 8#64).toNat / 8 =
                        (b :: bs).length := by rw [hsub]; exact hnn_div
                  rw [list_getElem_eq_getElem! ((v :: b :: bs) ++ slack) _ hnn_div',
                    getElem!_pos ((v :: b :: bs) ++ slack) (b :: bs).length (by
                      simp only [List.length_append, List.length_cons]; omega),
                    hlast_eq, show (0 : Nat) / 8 = 0 from rfl] at hpk1
                  subst hpk1
                  dsimp only at hm_post
                  rw [list_cons_set_zero_append v ((b :: bs).getLast (by simp)) (b :: bs)
                    slack (by simp)] at hm_post
                  refine ⟨(b :: bs).getLast (by simp) :: (b :: bs).dropLast,
                    (b :: bs).getLast (by simp) :: slack,
                    bytes pH (C0BinHeap.mk pData (BitVec.ofNat 64 (v :: b :: bs).length - 1#64)
                      (BitVec.ofNat 64 cap)).toBytes ⋆ cell64 pOut v ⋆ R,
                    by rw [show (BitVec.ofNat 64 (v :: b :: bs).length - 1 : BitVec 64) =
                         BitVec.ofNat 64 (b :: bs).length from hsub, bv64_toNat_of_lt61 (by omega)]
                       simp,
                    by simp, by have := hwf.1; have := hwf.2; simp at *; omega,
                    sep_cast hm_post (by ac_rfl), fun m' hm' => ?_⟩
                  rw [wp_jump]
                  refine hJ2 () m' (sep_cast (rawAt_intro (R := cell64 pOut v ⋆ R)
                    (slack := (b :: bs).getLast (by simp) :: slack) ⟨hwf.1, ?_⟩ ?_) (by ac_rfl))
                  · dsimp only [bheapPopList]
                    rw [siftDownList_length]
                    have := hwf.2; simp at this ⊢; omega
                  · have hpop_eq : bheapPopList (v :: b :: bs) =
                        siftDownList ((b :: bs).getLast (by simp) :: (b :: bs).dropLast) 0 := rfl
                    have hpop_len :
                        (bheapPopList (v :: b :: bs)).length = (b :: bs).length := by
                      rw [hpop_eq, siftDownList_length]; simp
                    rw [show BitVec.toNat (0 : BitVec 64) = 0 from rfl] at hm'
                    rw [hpop_len, ← hsub, hpop_eq]
                    exact sep_cast hm' (by ac_rfl)

theorem c0_bheap_heapify_wp (Γ : Env)
    (hSiftDown : Γ.Has "c0_bheap_sift_down" c0BHeapSiftDownSpec) :
    ∀ (xs : Tup Val c0_bheap_heapify.as) (m : Mem 64)
      (Q : Post c0_bheap_heapify.rs) (X : XPost),
    c0BHeapHeapifySpec xs m Q X → Func.wp Γ c0_bheap_heapify.body xs m Q X := by
  dsimp only [c0_bheap_heapify]
  rintro ⟨pH, ⟨⟩⟩ m Q X ⟨pData, xs, cap, R, hm_at, hQ⟩
  obtain ⟨slack, hwf, hm⟩ := rawAt_elim hm_at
  have hlen61 : xs.length < 2 ^ 61 := by have := hwf.1; have := hwf.2; omega
  unfold Func.wp c0_bheap_heapify_body
  by_cases hle1 : xs.length ≤ 1
  · have hmin : IsMinHeap xs := fun i hi =>
      ⟨fun h1 => absurd h1 (by omega), fun h2 => absurd h2 (by omega)⟩
    have hfl : heapifyList xs = xs := by
      unfold heapifyList
      rw [show xs.length / 2 = 0 by omega]
      rfl
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | (exfalso; rename_i hc; rw [bv64_toNat_of_lt61 hlen61] at hc; omega)
        | (rw [hfl]; exact at_intro hmin hm_at)
  · sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_while_record
            (ts := [i64]) (α := List (BitVec 64) × Nat)
            (fun st => (BitVec.ofNat 64 st.2, ()))
            (fun st => st.2)
            (fun st => st.1.length = xs.length ∧ st.2 ≤ xs.length / 2 ∧
              heapifyLoop st.1 st.2 = heapifyList xs)
            (fun st => bytes pH (C0BinHeap.mk pData (BitVec.ofNat 64 xs.length)
                (BitVec.ofNat 64 cap)).toBytes ⋆
              array (t := i64) pData (st.1 ++ slack))
            R
            ?_ ?_
          · intro J hJ
            sym =>
              fsteps_nogrp
              ftactic =>
                have hhalf : (BitVec.ofNat 64 xs.length >>> (1 : Nat)) =
                    BitVec.ofNat 64 (xs.length / 2) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                    bv64_toNat_of_lt61 hlen61, BitVec.toNat_ofNat, Nat.pow_one,
                    Nat.mod_eq_of_lt (by omega : xs.length / 2 < 2 ^ 64)]
                have hst := hJ (xs, xs.length / 2) m ⟨rfl, Nat.le_refl _, rfl⟩ hm
                simpa [hhalf] using hst
          · intro J ⟨cur, i⟩ ml ⟨hclen, hile, hhl⟩ hml ih
            dsimp only at hclen hile hhl hml ⊢
            cases i with
            | zero =>
              t_wp_unfold
              constructor <;> intro hc
              · exfalso; exact absurd hc (by decide)
              · apply hQ ml
                have hdone : heapifyLoop cur 0 = cur := rfl
                rw [hdone] at hhl
                have hmin : IsMinHeap cur := hhl ▸ isMinHeap_heapifyList xs
                rw [← hhl]
                exact at_intro hmin
                  (rawAt_intro (slack := slack) ⟨hwf.1, by rw [hclen]; exact hwf.2⟩
                    (by rw [hclen]; exact hml))
            | succ i' =>
              have hsub1 : (BitVec.ofNat 64 (i' + 1) - 1 : BitVec 64) = BitVec.ofNat 64 i' :=
                bv64_sub_ofNat_eq (a := i' + 1) (b := 1) (by omega) (by omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    apply wp_call_of_spec
                    apply hSiftDown
                    dsimp only [vals, Arg.val, c0BHeapSiftDownSpec]
                    refine ⟨cur, slack,
                      bytes pH (C0BinHeap.mk pData (BitVec.ofNat 64 xs.length)
                        (BitVec.ofNat 64 cap)).toBytes ⋆ R,
                      by rw [bv64_toNat_of_lt61 hlen61, hclen],
                      by rw [hsub1, bv64_toNat_of_lt61 (by omega), hclen]; omega,
                      by have := hwf.1; have := hwf.2; omega,
                      sep_cast hml (by ac_rfl), fun m' hm' => ?_⟩
                    rw [hsub1, bv64_toNat_of_lt61 (by omega)] at hm'
                    rw [wp_jump]
                    dsimp only [vals, Arg.val]
                    rw [hsub1]
                    have hhl' : heapifyLoop (siftDownList cur i') i' = heapifyList xs := by
                      simpa [heapifyLoop] using hhl
                    exact ih (siftDownList cur i', i') m' (by dsimp; omega)
                      ⟨by rw [siftDownList_length, hclen], by omega, hhl'⟩
                      (sep_cast hm' (by ac_rfl))

end

/-! ## 3. Driver Step, Loop, `fi6` WP Proofs -/

private def execPrefix (ops : List (BitVec 64 × BitVec 64)) :
    Nat → BitVec 64 × List (BitVec 64)
  | 0 => (0#64, [])
  | k + 1 =>
    let (acc, xs) := execPrefix ops k
    if _h : k < ops.length then
      let (xs', res) := bheapExecStep xs 64 ops[k].1 ops[k].2
      (acc * 1315423911#64 ^^^ (res + BitVec.ofNat 64 k * 17#64 + 1#64), xs')
    else (acc, xs)

private theorem execBHeapLoop_drop_eq (ops : List (BitVec 64 × BitVec 64)) :
    ∀ n k, n + k = ops.length →
      let st := execPrefix ops k
      execBHeapLoop (ops.drop k) k st.1 st.2 = execPrefix ops ops.length
  | 0, k, h => by
    have heq : k = ops.length := by omega
    subst heq; simp [List.drop_length, execBHeapLoop]
  | n + 1, k, h => by
    have hk : k < ops.length := by omega
    rw [List.drop_eq_getElem_cons hk]
    simp only [execBHeapLoop]
    simpa [execPrefix, hk] using execBHeapLoop_drop_eq ops n (k + 1) (by omega)

private theorem bheapExecStep_len {xs : List (BitVec 64)} (hxs : xs.length ≤ 64)
    (code arg : BitVec 64) : (bheapExecStep xs 64 code arg).1.length ≤ 64 := by
  unfold bheapExecStep
  by_cases c0 : code == 0#64
  · rw [ite_eq_left c0]
    split
    · simp [bheapPushList, siftUpList_length]; omega
    · exact hxs
  · rw [ite_eq_right c0]
    by_cases c1 : code == 1#64
    · rw [ite_eq_left c1]
      cases xs with
      | nil => simp
      | cons v rest =>
        cases rest with
        | nil => simp [bheapPopList]
        | cons b bs =>
          simp only [bheapPopList, siftDownList_length, List.length_cons, List.length_dropLast]
          simp only [List.length_cons] at hxs
          omega
    · rw [ite_eq_right c1]
      by_cases c2 : code == 2#64
      · rw [ite_eq_left c2]; cases xs <;> simp at hxs ⊢ <;> omega
      · rw [ite_eq_right c2]
        by_cases c3 : code == 3#64
        · rw [ite_eq_left c3]; simp
        · rw [ite_eq_right c3]
          by_cases c4 : code == 4#64
          · rw [ite_eq_left c4]
            split
            · simp; omega
            · exact hxs
          · rw [ite_eq_right c4]
            by_cases c5 : code == 5#64
            · rw [ite_eq_left c5]; rw [heapifyList_length]; exact hxs
            · rw [ite_eq_right c5]; exact hxs

private theorem execPrefix_len (ops : List (BitVec 64 × BitVec 64)) (k : Nat) :
    (execPrefix ops k).2.length ≤ 64 := by
  induction k with
  | zero => simp [execPrefix]
  | succ k ih =>
    dsimp only [execPrefix]
    split
    · exact bheapExecStep_len ih _ _
    · exact ih

private theorem c0_bheap_exec_step_wp (Γ : Env)
    (hPush : Γ.Has "c0_bheap_push" c0BHeapPushSpec)
    (hPop : Γ.Has "c0_bheap_pop" c0BHeapPopSpec)
    (hPeek : Γ.Has "c0_bheap_peek" c0BHeapPeekSpec)
    (hClear : Γ.Has "c0_bheap_clear" c0BHeapClearSpec)
    (hHeapify : Γ.Has "c0_bheap_heapify" c0BHeapHeapifySpec)
    (hEmpty : Γ.Has "c0_bheap_empty" c0BHeapEmptySpec)
    (hLen : Γ.Has "c0_bheap_len" c0BHeapLenSpec)
    (pH pData pTmp code arg tmpVal : BitVec 64) (xs : List (BitVec 64)) (_hxs64 : xs.length ≤ 64)
    (R : Mem 64 → Prop) (m : Mem 64) {rs : List Ty} (Q : Post rs) (X : XPost) (J : Cont [i64])
    (hm : (BinHeap.RawAt pH pData xs 64 ⋆ cell64 pTmp tmpVal ⋆ R) m)
    (hQ : ∀ (m' : Mem 64) (t' : BitVec 64),
      let st := bheapExecStep xs 64 code arg
      (BinHeap.RawAt pH pData st.1 64 ⋆ cell64 pTmp t' ⋆ R) m' → J (st.2, ()) m') :
    wp Γ Q X
      (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 0, ())⟩ fun p =>
        .jnz (Arg.var p.fst)
          (.call "c0_bheap_push" (as := [i64, i64]) (bs := [i64])
            (Arg.var pH, Arg.var arg, ()) fun r => .jump J (Arg.var r.fst, ()))
          (.group (fun _ =>
              Blocks.cons (fun (p : Tup Val [i64]) => .jump J (Arg.var p.fst, ())) Blocks.nil)
            fun Js =>
            .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 1, ())⟩
              fun p =>
              .jnz (Arg.var p.fst)
                (.store (Arg.imm (t := i64) 0) (Arg.var pTmp)
                  (.call "c0_bheap_pop" (as := [i64, i64]) (bs := [i64])
                    (Arg.var pH, Arg.var pTmp, ()) fun ok =>
                    .load i64 (Arg.var pTmp) fun tv =>
                      .let_ ⟨OpCode.mul i64, (Arg.var tv, Arg.imm 3, ())⟩ fun pm =>
                        .let_ ⟨OpCode.xor i64, (Arg.var ok.fst, Arg.var pm.fst, ())⟩ fun px =>
                          .jump Js.fst (Arg.var px.fst, ())))
                (.group (fun _ =>
                    Blocks.cons (fun (p : Tup Val [i64]) => .jump Js.fst (Arg.var p.fst, ()))
                      Blocks.nil) fun Js =>
                  .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                      (Arg.var code, Arg.imm 2, ())⟩ fun p =>
                    .jnz (Arg.var p.fst)
                      (.store (Arg.imm (t := i64) 0) (Arg.var pTmp)
                        (.call "c0_bheap_peek" (as := [i64, i64]) (bs := [i64])
                          (Arg.var pH, Arg.var pTmp, ()) fun ok =>
                          .load i64 (Arg.var pTmp) fun tv =>
                            .let_ ⟨OpCode.mul i64, (Arg.var tv, Arg.imm 5, ())⟩ fun pm =>
                              .let_ ⟨OpCode.xor i64, (Arg.var ok.fst, Arg.var pm.fst, ())⟩
                                fun px => .jump Js.fst (Arg.var px.fst, ())))
                      (.group (fun _ =>
                          Blocks.cons (fun (p : Tup Val [i64]) =>
                            .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                        .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                            (Arg.var code, Arg.imm 3, ())⟩ fun p =>
                          .jnz (Arg.var p.fst)
                            (.call "c0_bheap_clear" (as := [i64]) (bs := [])
                              (Arg.var pH, ()) fun _ =>
                              .jump Js.fst (Arg.imm 1, ()))
                            (.group (fun _ =>
                                Blocks.cons (fun (p : Tup Val [i64]) =>
                                  .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                              .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                  (Arg.var code, Arg.imm 4, ())⟩ fun p =>
                                .jnz (Arg.var p.fst)
                                  (.let_ ⟨OpCode.add i64, (Arg.var pH, Arg.imm 8, ())⟩ fun p =>
                                    .load i64 (Arg.var p.fst) fun ld =>
                                      .group (fun _ =>
                                          Blocks.cons (fun (p : Tup Val [i64]) =>
                                            .jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                                        fun Js =>
                                        .let_ ⟨OpCode.add i64, (Arg.var pH, Arg.imm 16, ())⟩
                                          fun p =>
                                          .load i64 (Arg.var p.fst) fun ld2 =>
                                            .let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by simp),
                                                (Arg.var ld, Arg.var ld2, ())⟩ fun p =>
                                              .jnz (Arg.var p.fst)
                                                (.let_ ⟨OpCode.mul i64, (Arg.var ld, Arg.imm 8, ())⟩
                                                  fun p =>
                                                  .let_ ⟨OpCode.add i64,
                                                      (Arg.var pData, Arg.var p.fst, ())⟩ fun p =>
                                                    .store (t := i64)
                                                      (Arg.var (t := i64) arg) (Arg.var p.fst)
                                                      (.let_ ⟨OpCode.add i64,
                                                          (Arg.var ld, Arg.imm 1, ())⟩ fun p =>
                                                        .let_ ⟨OpCode.add i64,
                                                            (Arg.var pH, Arg.imm 8, ())⟩ fun p14 =>
                                                          .store (Arg.var p.fst) (Arg.var p14.fst)
                                                            (.jump Js.fst (Arg.imm 1, ()))))
                                                (.jump Js.fst (Arg.imm 0, ())))
                                  (.group (fun _ =>
                                      Blocks.cons (fun (p : Tup Val [i64]) =>
                                        .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                                    .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                        (Arg.var code, Arg.imm 5, ())⟩ fun p =>
                                      .jnz (Arg.var p.fst)
                                        (.call "c0_bheap_heapify" (as := [i64]) (bs := [])
                                          (Arg.var pH, ()) fun _ =>
                                          .jump Js.fst (Arg.imm 1, ()))
                                        (.call "c0_bheap_empty" (as := [i64]) (bs := [i64])
                                          (Arg.var pH, ()) fun p =>
                                          .call "c0_bheap_len" (as := [i64]) (bs := [i64])
                                            (Arg.var pH, ()) fun p14 =>
                                            .let_ ⟨OpCode.shl i64, (Arg.var p.fst, Arg.imm 32, ())⟩
                                              fun p =>
                                              .let_ ⟨OpCode.xor i64,
                                                  (Arg.var p14.fst, Arg.var p.fst, ())⟩ fun p =>
                                                .jump Js.fst (Arg.var p.fst, ()))))))))
      m := by
  let R1 := cell64 pTmp tmpVal ⋆ R
  by_cases h0 : code = 0#64
  · subst h0; simp only [bheapExecStep, beq_self_eq_true, ↓reduceIte] at hQ ⊢
    by_cases hcap : xs.length < 64
    · simp only [hcap, ↓reduceIte] at hQ ⊢
      have hm1 : (BinHeap.RawAt pH pData xs 64 ⋆ R1) m := sep_cast hm (by dsimp only [R1]; ac_rfl)
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val, c0BHeapPushSpec]
        refine ⟨pData, xs, 64, R1, hm1, fun m' hm' => ?_⟩
        simp only [hcap, ↓reduceIte] at hm' ⊢
        rw [wp_jump]; exact hQ m' tmpVal (sep_cast hm' (by dsimp [R1]; ac_rfl))
    · simp only [hcap, ↓reduceIte] at hQ ⊢
      have hm1 : (BinHeap.RawAt pH pData xs 64 ⋆ R1) m := sep_cast hm (by dsimp only [R1]; ac_rfl)
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val, c0BHeapPushSpec]
        refine ⟨pData, xs, 64, R1, hm1, fun m' hm' => ?_⟩
        simp only [hcap, ↓reduceIte] at hm' ⊢
        rw [wp_jump]; exact hQ m' tmpVal (sep_cast hm' (by dsimp [R1]; ac_rfl))
  · by_cases h1 : code = 1#64
    · subst h1
      simp only [bheapExecStep, show (1#64 == 0#64) = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      sym =>
        fsteps
        ftactic =>
          apply wp_call_of_spec; apply hPop; dsimp only [vals, Arg.val, c0BHeapPopSpec]
          rename_i m1 hm1
          refine ⟨pData, 0#64, xs, 64, R, sep_cast hm1 (by ac_rfl), fun m2 => ?_⟩
          cases xs with
          | nil =>
            intro hm2
            sym => fsteps; ftactic => exact hQ m2 0#64 (sep_cast hm2 (by ac_rfl))
          | cons v rest =>
            intro hm2
            sym => fsteps; ftactic => exact hQ m2 v (sep_cast hm2 (by ac_rfl))
    · by_cases h2 : code = 2#64
      · subst h2
        simp only [bheapExecStep, show (2#64 == 0#64) = false by decide,
          show (2#64 == 1#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte] at hQ ⊢
        sym =>
          fsteps
          ftactic =>
            apply wp_call_of_spec; apply hPeek; dsimp only [vals, Arg.val, c0BHeapPeekSpec]
            rename_i m1 hm1
            refine ⟨pData, 0#64, xs, 64, R, sep_cast hm1 (by ac_rfl), fun m2 => ?_⟩
            cases xs with
            | nil =>
              intro hm2
              sym => fsteps; ftactic => exact hQ m2 0#64 (sep_cast hm2 (by ac_rfl))
            | cons v rest =>
              intro hm2
              sym => fsteps; ftactic => exact hQ m2 v (sep_cast hm2 (by ac_rfl))
      · by_cases h3 : code = 3#64
        · subst h3
          simp only [bheapExecStep, show (3#64 == 0#64) = false by decide,
            show (3#64 == 1#64) = false by decide, show (3#64 == 2#64) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
          have hm1 : (BinHeap.RawAt pH pData xs 64 ⋆ R1) m :=
            sep_cast hm (by dsimp only [R1]; ac_rfl)
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hClear; dsimp only [vals, Arg.val, c0BHeapClearSpec]
            refine ⟨pData, xs, 64, R1, hm1, fun m' hm' => ?_⟩
            sym => fsteps; ftactic =>
              exact hQ m' tmpVal (sep_cast (at_elim hm').2 (by dsimp [R1]; ac_rfl))
        · by_cases h4 : code = 4#64
          · subst h4
            simp only [bheapExecStep, show (4#64 == 0#64) = false by decide,
              show (4#64 == 1#64) = false by decide, show (4#64 == 2#64) = false by decide,
              show (4#64 == 3#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
              ↓reduceIte] at hQ ⊢
            obtain ⟨slack, hwf, hm_raw⟩ :=
              rawAt_elim (R := R1) (sep_cast hm (by dsimp only [R1]; ac_rfl))
            have hlen61 : xs.length < 2 ^ 61 := by have := hwf.1; have := hwf.2; omega
            by_cases hcap : xs.length < 64
            · simp only [hcap, ↓reduceIte] at hQ ⊢
              rcases slack with _ | ⟨s0, slack'⟩
              · exfalso; have := hwf.2; simp at this; omega
              · sym =>
                  fsteps
                  all_goals ftactic =>
                    first
                    | (exfalso
                       rw [bv64_toNat_of_lt61 hlen61,
                         bv64_toNat_of_lt61 (by decide : 64 < 2 ^ 61)] at *
                       omega)
                    | (rename_i m' hm'
                       have hdiv : (BitVec.ofNat 64 xs.length * 8#64).toNat / 8 = xs.length :=
                         u64_ofNat_mul8_div8 hlen61
                       have hadd1 : (BitVec.ofNat 64 xs.length + 1 : BitVec 64) =
                           BitVec.ofNat 64 (xs.length + 1) :=
                         bv64_add_ofNat_eq (a := xs.length) (b := 1) (by omega)
                       have hset : (xs ++ s0 :: slack').set xs.length arg =
                           (xs ++ [arg]) ++ slack' := by
                         simp [List.set_append_right]
                       subst_vars
                       dsimp only at hm'
                       rw [hdiv, hset] at hm'
                       apply hQ m' tmpVal
                       refine sep_cast
                         (rawAt_intro (xs := xs ++ [arg]) (slack := slack') (R := R1)
                           ⟨hwf.1, by
                             have := hwf.2
                             simp only [List.length_append, List.length_cons,
                               List.length_nil] at this ⊢
                             omega⟩ ?_)
                         (by dsimp only [R1]; ac_rfl)
                       rw [List.length_append, List.length_singleton, ← hadd1]
                       exact sep_cast hm' (by dsimp only [R1]; ac_rfl))
            · simp only [hcap, ↓reduceIte] at hQ ⊢
              sym =>
                fsteps
                all_goals ftactic =>
                  first
                  | (exfalso
                     rw [bv64_toNat_of_lt61 hlen61,
                       bv64_toNat_of_lt61 (by decide : 64 < 2 ^ 61)] at *
                     omega)
                  | exact hQ m tmpVal hm
          · by_cases h5 : code = 5#64
            · subst h5
              simp only [bheapExecStep, show (5#64 == 0#64) = false by decide,
                show (5#64 == 1#64) = false by decide, show (5#64 == 2#64) = false by decide,
                show (5#64 == 3#64) = false by decide, show (5#64 == 4#64) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
              have hm1 : (BinHeap.RawAt pH pData xs 64 ⋆ R1) m :=
                sep_cast hm (by dsimp only [R1]; ac_rfl)
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hHeapify
                dsimp only [vals, Arg.val, c0BHeapHeapifySpec]
                refine ⟨pData, xs, 64, R1, hm1, fun m' hm' => ?_⟩
                sym => fsteps; ftactic =>
                  exact hQ m' tmpVal (sep_cast (at_elim hm').2 (by dsimp [R1]; ac_rfl))
            · have hm1 : (BinHeap.RawAt pH pData xs 64 ⋆ R1) m :=
                sep_cast hm (by dsimp only [R1]; ac_rfl)
              simp only [bheapExecStep, mt beq_iff_eq.mp h0, mt beq_iff_eq.mp h1,
                mt beq_iff_eq.mp h2, mt beq_iff_eq.mp h3, mt beq_iff_eq.mp h4,
                mt beq_iff_eq.mp h5, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hEmpty; dsimp only [vals, Arg.val, c0BHeapEmptySpec]
                refine ⟨pData, xs, 64, R1, hm1, fun m1 hm1 => ?_⟩
                apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, c0BHeapLenSpec]
                refine ⟨pData, xs, 64, R1, hm1, fun m2 hm2 => ?_⟩
                sym => fsteps; ftactic =>
                  exact hQ m2 tmpVal (sep_cast hm2 (by dsimp [R1]; ac_rfl))

theorem c0_bheap_exec_wp (Γ : Env)
    (hInit : Γ.Has "c0_bheap_init" c0BHeapInitSpec)
    (hPush : Γ.Has "c0_bheap_push" c0BHeapPushSpec)
    (hPop : Γ.Has "c0_bheap_pop" c0BHeapPopSpec)
    (hPeek : Γ.Has "c0_bheap_peek" c0BHeapPeekSpec)
    (hClear : Γ.Has "c0_bheap_clear" c0BHeapClearSpec)
    (hHeapify : Γ.Has "c0_bheap_heapify" c0BHeapHeapifySpec)
    (hEmpty : Γ.Has "c0_bheap_empty" c0BHeapEmptySpec)
    (hLen : Γ.Has "c0_bheap_len" c0BHeapLenSpec) :
    ∀ (xs : Tup Val c0_bheap_exec.as) (m : Mem 64)
      (Q : Post c0_bheap_exec.rs) (X : XPost),
    c0BHeapExecSpec xs m Q X → Func.wp Γ c0_bheap_exec.body xs m Q X := by
  dsimp only [c0_bheap_exec]
  rintro ⟨opsPtr, opsLen, workPtr, workLen, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BHeapExecSpec] at hSpec
  rcases hSpec with ⟨h560, hworkLt, opsBytes, workRem, R, hopsLen, hopsLt, hrem, hm, hQ⟩
  have hm_top : (byteArr opsPtr opsBytes ⋆
      (region workPtr 16 ⋆ region (workPtr + 16#64) workRem ⋆ R)) m := by framecalc
  obtain ⟨opWords, hopLen, hopGet, heqOps, hm_ops⟩ :=
    opsBytes_as_array64_gen (enc := u64ToLeBytes) (dec := bytesToU64At)
      (fun _ => rfl) (fun _ _ => rfl) opsPtr opsBytes hopsLt hm_top
  let ops := decodeOpPairs opsBytes
  have hopsLen_eq : ops.length = opsBytes.length / 16 := by simp [ops, decodeOpPairs]
  have hm_out16 : (region workPtr 16 ⋆ (region (workPtr + 16#64) workRem ⋆
      array (t := i64) opsPtr opWords ⋆
      byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
        (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m := by framecalc
  clear hm hm_top hm_ops
  obtain ⟨f_out, f_r, hu_o, hd_o, hf_o, hf_r⟩ := sep_iff.mp hm_out16
  clear hm_out16
  obtain ⟨outInit, houtInitLen, houtInitArr⟩ := region_to_word8Array 2 (by decide) hf_o
  rw [← array64_eq_word8Array, array64_eq_array] at houtInitArr
  rcases outInit with _ | ⟨ow0, _ | ⟨ow1, _ | _⟩⟩ <;> try (simp at houtInitLen; done)
  have hm_arrOut : (region (workPtr + 16#64) workRem ⋆
      (array (t := i64) workPtr [ow0, ow1] ⋆ array (t := i64) opsPtr opWords ⋆
       byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
         (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m :=
    sep_cast (sep_iff.mpr ⟨_, f_r, hu_o, hd_o, houtInitArr, hf_r⟩) (by ac_rfl)
  clear f_out f_r hu_o hd_o hf_o hf_r houtInitArr
  have hrem_sp : region (workPtr + 16#64) workRem =
      (region (workPtr + 16#64) 24 ⋆ (region (workPtr + 40#64) 8 ⋆
       (region (workPtr + 48#64) 512 ⋆ region (workPtr + 560#64) (workLen.toNat - 560)))) := by
    have hs1 := region_split_eq (a := workPtr + 16#64) (n := workRem) (n1 := 24)
      (n2 := workRem - 24) (by omega) (by omega)
    have hs2 := region_split_eq (a := workPtr + 40#64) (n := workRem - 24) (n1 := 8)
      (n2 := workRem - 32) (by omega) (by omega)
    have hs3 := region_split_eq (a := workPtr + 48#64) (n := workRem - 32) (n1 := 512)
      (n2 := workLen.toNat - 560) (by omega) (by omega)
    have ha1 : workPtr + 16#64 + BitVec.ofNat 64 24 = workPtr + 40#64 := by
      apply BitVec.eq_of_toNat_eq; simp
    have ha2 : workPtr + 40#64 + BitVec.ofNat 64 8 = workPtr + 48#64 := by
      apply BitVec.eq_of_toNat_eq; simp
    have ha3 : workPtr + 48#64 + BitVec.ofNat 64 512 = workPtr + 560#64 := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [ha1] at hs1; rw [ha2] at hs2; rw [ha3] at hs3
    rw [hs1, hs2, hs3]
  have hm_sp0 : (region (workPtr + 16#64) 24 ⋆ (region (workPtr + 40#64) 8 ⋆
      (region (workPtr + 48#64) 512 ⋆ region (workPtr + 560#64) (workLen.toNat - 560) ⋆
       array (t := i64) workPtr [ow0, ow1] ⋆ array (t := i64) opsPtr opWords ⋆
       byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
         (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R))) m := by
    rw [hrem_sp] at hm_arrOut; framecalc
  clear hm_arrOut
  obtain ⟨hdr0, hhdr0, hm_sp1⟩ := region_to_bytes_frame hm_sp0; clear hm_sp0
  have hm_sp1' : (region (workPtr + 40#64) 8 ⋆
      (bytes (workPtr + 16#64) hdr0 ⋆ region (workPtr + 48#64) 512 ⋆
       region (workPtr + 560#64) (workLen.toNat - 560) ⋆
       array (t := i64) workPtr [ow0, ow1] ⋆ array (t := i64) opsPtr opWords ⋆
       byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
         (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m := sep_cast hm_sp1 (by ac_rfl)
  clear hm_sp1
  obtain ⟨tv0, hm_sp2⟩ := region8_to_cell64_frame hm_sp1'; clear hm_sp1'
  have hm_sp2' : (region (workPtr + 48#64) 512 ⋆
      (bytes (workPtr + 16#64) hdr0 ⋆ cell64 (workPtr + 40#64) tv0 ⋆
       region (workPtr + 560#64) (workLen.toNat - 560) ⋆
       array (t := i64) workPtr [ow0, ow1] ⋆ array (t := i64) opsPtr opWords ⋆
       byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
         (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m := sep_cast hm_sp2 (by ac_rfl)
  clear hm_sp2
  obtain ⟨initData, hInitLen, hm_sp3⟩ :=
    region_to_array64_frame 64 (by decide) hm_sp2'; clear hm_sp2'
  have hm_init : (bytes (workPtr + 16#64) hdr0 ⋆
      array (t := i64) (workPtr + 48#64) initData ⋆
      cell64 (workPtr + 40#64) tv0 ⋆ region (workPtr + 560#64) (workLen.toNat - 560) ⋆
      array (t := i64) workPtr [ow0, ow1] ⋆ array (t := i64) opsPtr opWords ⋆
      byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
        (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R) m := by
    framecalc
  clear hm_sp3
  let Rbase : Mem 64 → Prop := region (workPtr + 560#64) (workLen.toNat - 560) ⋆
    array (t := i64) opsPtr opWords ⋆
    byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
      (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R
  let Rtail : Mem 64 → Prop := array (t := i64) workPtr [ow0, ow1] ⋆ Rbase
  have hnops_bv : (opsLen >>> 4).toNat = ops.length := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hopsLen, hopsLen_eq]
  unfold Func.wp c0_bheap_exec_body
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      first
      | (exfalso
         rw [bv64_toNat_of_lt61 (by decide : 560 < 2 ^ 61)] at *
         omega)
      | (apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, c0BHeapInitSpec]
         refine ⟨by decide, hdr0, initData, cell64 (workPtr + 40#64) 0#64 ⋆ Rtail,
           by simpa [C0BinHeap.sizeof] using hhdr0, hInitLen,
           by dsimp only [Rtail, Rbase]; framecalc, fun m1 hm1 => ?_⟩
         clear hm_init
         refine wp_while_record_mem (ts := [i64, i64]) (α := Nat)
           (fun oi => ((execPrefix ops oi).1, BitVec.ofNat 64 oi, ()))
           (fun oi => ops.length - oi)
           (fun oi ml => oi ≤ ops.length ∧ ∃ tv : BitVec 64,
             (BinHeap.RawAt (workPtr + 16#64) (workPtr + 48#64) (execPrefix ops oi).2 64 ⋆
               cell64 (workPtr + 40#64) tv ⋆
               array (t := i64) workPtr [ow0, ow1] ⋆ Rbase) ml)
           ?_ ?_
         · intro J hJ
           sym =>
             fsteps_nogrp
             · tactic =>
                 have hm1' : (BinHeap.RawAt (workPtr + 16#64) (workPtr + 48#64)
                       (execPrefix ops 0).2 64 ⋆
                     cell64 (workPtr + 40#64) 0#64 ⋆
                     array (t := i64) workPtr [ow0, ow1] ⋆ Rbase) m1 := by
                   dsimp only [Rtail] at hm1
                   have hm1r := (at_elim hm1).2
                   dsimp only [execPrefix]
                   exact sep_cast hm1r (by ac_rfl)
                 have hj := hJ 0 m1 ⟨Nat.zero_le _, 0#64, hm1'⟩
                 dsimp only [execPrefix] at hj
                 exact hj
         · intro J oi ml ⟨hoi, tv, hml⟩ ih
           by_cases hdone : ops.length ≤ oi
           · have heq : oi = ops.length := by omega
             subst heq
             have hloop_eq : execBHeapLoop ops 0 0#64 [] = execPrefix ops ops.length := by
               simpa only [List.drop_zero, execPrefix] using
                 execBHeapLoop_drop_eq ops ops.length 0 (by omega)
             let stFinal := execPrefix ops ops.length
             sym =>
               fsteps_nogrp
               · tactic =>
                   rename_i hc
                   change ops.length % 2 ^ 64 < (opsLen >>> 4).toNat at hc
                   rw [hnops_bv, Nat.mod_eq_of_lt (by omega)] at hc; omega
               · ftactic =>
                   apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, c0BHeapLenSpec]
                   refine ⟨workPtr + 48#64, stFinal.2, 64,
                     cell64 (workPtr + 40#64) tv ⋆ array (t := i64) workPtr [stFinal.1, ow1] ⋆
                       Rbase,
                     by framecalc, fun m2 hm2 => ?_⟩
                   clear hml
                   rw [← array64_eq_array,
                     array64_split_idx workPtr [stFinal.1, ow1] 1 (by simp)] at hm2
                   simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                     List.drop_nil, array64_isArray.cons, array64_isArray.nil, sep_emp,
                     List.getElem_cons_succ, List.getElem_cons_zero] at hm2
                   have hsp8 : workPtr + BitVec.ofNat 64 (8 * 1) = workPtr + 8#64 := rfl
                   rw [hsp8] at hm2
                   change (BinHeap.RawAt (workPtr + 16#64) (workPtr + 48#64) stFinal.2 64 ⋆
                     (cell64 (workPtr + 40#64) tv ⋆
                       (cell64 (workPtr + 8#64) ow1 ⋆ cell64 workPtr stFinal.1) ⋆ Rbase)) m2
                     at hm2
                   rw [show (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) * 8 : BitVec 64) =
                     8#64 from rfl]
                   refine wp_store_cell64 (v0 := ow1) (a := Arg.var (workPtr + 8#64))
                     (v := Arg.var (BitVec.ofNat 64 stFinal.2.length))
                     (R := BinHeap.RawAt (workPtr + 16#64) (workPtr + 48#64) stFinal.2 64 ⋆
                       cell64 (workPtr + 40#64) tv ⋆ cell64 workPtr stFinal.1 ⋆ Rbase)
                     (sep_cast hm2 (by ac_rfl)) fun ms hm_stored => ?_
                   dsimp only [Arg.val] at hm_stored
                   rw [wp_ret]
                   have hm_st' : (BinHeap.RawAt (workPtr + 16#64) (workPtr + 48#64) stFinal.2 64 ⋆
                       (cell64 (workPtr + 40#64) tv ⋆
                        cell64 (workPtr + 8#64) (BitVec.ofNat 64 stFinal.2.length) ⋆
                        cell64 workPtr stFinal.1 ⋆ Rbase)) ms := sep_cast hm_stored (by ac_rfl)
                   obtain ⟨slackFin, hwfFin, hm_rawFin⟩ := rawAt_elim hm_st'
                   have hreass :
                       array (t := i64) workPtr [stFinal.1, BitVec.ofNat 64 stFinal.2.length] =
                       (cell64 (workPtr + 8#64) (BitVec.ofNat 64 stFinal.2.length) ⋆
                         cell64 workPtr stFinal.1) := by
                     rw [← array64_eq_array, array64_split_idx workPtr
                       [stFinal.1, BitVec.ofNat 64 stFinal.2.length] 1 (by simp)]
                     simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                       List.drop_nil, array64_isArray.cons, array64_isArray.nil, sep_emp,
                       List.getElem_cons_succ, List.getElem_cons_zero, hsp8]
                   have h2b := array64_two_eq_byteArr_gen (enc := u64ToLeBytes) (fun _ => rfl)
                     workPtr stFinal.1 (BitVec.ofNat 64 stFinal.2.length)
                   let hdrFin : List UInt8 :=
                     ({ data := workPtr + 48#64
                      , len := BitVec.ofNat 64 stFinal.2.length
                      , cap := BitVec.ofNat 64 64 } : C0BinHeap).toBytes
                   have hm_unp : (bytes (workPtr + 16#64) hdrFin ⋆
                       (array (t := i64) (workPtr + 48#64) (stFinal.2 ++ slackFin) ⋆
                        (cell64 (workPtr + 40#64) tv ⋆
                         (byteArr workPtr (u64ToLeBytes stFinal.1 ++
                            u64ToLeBytes (BitVec.ofNat 64 stFinal.2.length)) ⋆ Rbase)))) ms := by
                     rw [← h2b, hreass]; exact sep_cast hm_rawFin (by ac_rfl)
                   have hreg_r : ∀ f, bytes (workPtr + 16#64) hdrFin f →
                       region (workPtr + 16#64) 24 f :=
                     fun _ hf => by
                       simpa [hdrFin, C0BinHeap.toBytes_length] using bytes_to_region hf
                   have hreg_t : ∀ f, cell64 (workPtr + 40#64) tv f →
                       region (workPtr + 40#64) 8 f := by
                     intro f hf
                     have hf64 : array64 (workPtr + 40#64) [tv] f := by
                       rwa [array64_isArray.cons, array64_isArray.nil, sep_emp]
                     exact array64_to_region_len (n := 1) (by simp) (by simp) hf64
                   have hreg_d : ∀ f,
                       array (t := i64) (workPtr + 48#64) (stFinal.2 ++ slackFin) f →
                       region (workPtr + 48#64) 512 f := by
                     intro f hf
                     have hf64 : array64 (workPtr + 48#64) (stFinal.2 ++ slackFin) f := by
                       rwa [array64_eq_array]
                     have h512 : 8 * (stFinal.2 ++ slackFin).length = 512 := by
                       simp only [List.length_append]; have := hwfFin.2; omega
                     rw [← h512]
                     exact array64_to_region_len rfl (by omega) hf64
                   have hm_a1 : (region (workPtr + 16#64) 24 ⋆
                       (array (t := i64) (workPtr + 48#64) (stFinal.2 ++ slackFin) ⋆
                        (cell64 (workPtr + 40#64) tv ⋆
                         (byteArr workPtr (u64ToLeBytes stFinal.1 ++
                            u64ToLeBytes (BitVec.ofNat 64 stFinal.2.length)) ⋆ Rbase)))) ms :=
                     sep_mono hreg_r hm_unp
                   have hm_a2 : (region (workPtr + 48#64) 512 ⋆
                       (region (workPtr + 16#64) 24 ⋆
                        (cell64 (workPtr + 40#64) tv ⋆
                         (byteArr workPtr (u64ToLeBytes stFinal.1 ++
                            u64ToLeBytes (BitVec.ofNat 64 stFinal.2.length)) ⋆ Rbase)))) ms :=
                     sep_mono hreg_d (sep_cast hm_a1 (by ac_rfl))
                   have hm_all : (region (workPtr + 40#64) 8 ⋆
                       (region (workPtr + 16#64) 24 ⋆
                        (region (workPtr + 48#64) 512 ⋆
                         (byteArr workPtr (u64ToLeBytes stFinal.1 ++
                            u64ToLeBytes (BitVec.ofNat 64 stFinal.2.length)) ⋆ Rbase)))) ms :=
                     sep_mono hreg_t (sep_cast hm_a2 (by ac_rfl))
                   have hm_fin : (byteArr opsPtr opsBytes ⋆
                       byteArr workPtr (u64ToLeBytes stFinal.1 ++
                         u64ToLeBytes (BitVec.ofNat 64 stFinal.2.length)) ⋆
                       region (workPtr + 16#64) workRem ⋆ R) ms := by
                     rw [hrem_sp, heqOps]; dsimp only [Rbase] at hm_all ⊢; framecalc
                   dsimp only [ops] at hloop_eq
                   dsimp only [vals, Arg.val, execBHeapModel, ops, stFinal] at hQ hm_fin ⊢
                   rw [hloop_eq] at hQ; exact hQ _ hm_fin
           · have hoi_lt : oi < ops.length := by omega
             have hinv_len : (execPrefix ops oi).2.length ≤ 64 := execPrefix_len ops oi
             have hoi_16 : (BitVec.ofNat 64 oi <<< 1) = BitVec.ofNat 64 (2 * oi) := by
               apply BitVec.eq_of_toNat_eq
               rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
                 Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
                 BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
               omega
             have hbase0 : (BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8 = 2 * oi := by
               rw [hoi_16]; exact u64_ofNat_mul8_div8 (by omega)
             have hbase1 : ((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8 = 2 * oi + 1 := by
               rw [hoi_16, show BitVec.ofNat 64 (2 * oi) + 1#64 = BitVec.ofNat 64 (2 * oi + 1) from
                 by apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : 2 * oi < 2 ^ 64),
                      Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : 2 * oi + 1 < 2 ^ 64)]]
               exact u64_ofNat_mul8_div8 (by omega)
             dsimp only [Rbase] at hml
             sym =>
               fsteps_nogrp
               · ftactic =>
                   first
                   | (exfalso; rename_i hc _; change ¬ oi % 2 ^ 64 < (opsLen >>> 4).toNat at hc
                      rw [hnops_bv, Nat.mod_eq_of_lt (by omega)] at hc; exact absurd hoi_lt hc)
                   | (rw [wp]; intro Js hJs
                      apply @c0_bheap_exec_step_wp Γ hPush hPop hPeek hClear hHeapify hEmpty hLen
                        (workPtr + 16#64) (workPtr + 48#64) (workPtr + 40#64)
                        opWords[(BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8]
                        opWords[((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8]
                        tv (execPrefix ops oi).2 hinv_len
                        (array (t := i64) workPtr [ow0, ow1] ⋆ Rbase)
                        ml [i64] Q X Js.fst (sep_cast hml (by dsimp only [Rbase]; ac_rfl))
                      dsimp only; intro m' t' hm'
                      apply hJs.1 ((bheapExecStep (execPrefix ops oi).2 64
                        opWords[(BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8]
                        opWords[((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8]).2, ()) m'
                      have hop_p := hopGet oi (by rw [← hopsLen_eq]; exact hoi_lt)
                      rw [list_getElem_eq_getElem! opWords _ hbase0,
                        list_getElem_eq_getElem! opWords _ hbase1, hop_p.1, hop_p.2] at hm' ⊢
                      have h1 : bytesToU64At opsBytes (16 * oi) = ops[oi].1 := by
                        simp [ops, decodeOpPairs]
                      have h2 : bytesToU64At opsBytes (16 * oi + 8) = ops[oi].2 := by
                        simp [ops, decodeOpPairs]
                      rw [h1, h2] at hm' ⊢
                      have hoi1 : (BitVec.ofNat 64 oi + 1 : BitVec 64) =
                          BitVec.ofNat 64 (oi + 1) := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                          show (1 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega : oi < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : oi + 1 < 2 ^ 64)]
                      have hpf : (execPrefix ops (oi + 1)).1 =
                          (execPrefix ops oi).1 * 1315423911 ^^^
                            ((bheapExecStep (execPrefix ops oi).2 64 ops[oi].1 ops[oi].2).2 +
                              BitVec.ofNat 64 oi * 17 + 1) := by
                        simp only [execPrefix, hoi_lt, ↓reduceDIte]; rfl
                      t_wp_unfold
                      dsimp only [vals, Arg.val]
                      rw [hoi1, ← hpf]
                      refine ih (oi + 1) m' (by omega) ⟨by omega, t', ?_⟩
                      dsimp only [execPrefix]; simp only [hoi_lt, ↓reduceDIte]
                      exact sep_cast hm' (by dsimp only [Rbase]; ac_rfl))
               · tactic =>
                   rename_i hc _ _; change ¬ oi % 2 ^ 64 < (opsLen >>> 4).toNat at hc
                   rw [hnops_bv, Nat.mod_eq_of_lt (by omega)] at hc; exact absurd hoi_lt hc)

theorem c0_bheap_fi6_wp (Γ : Env) (hExec : Γ.Has "c0_bheap_exec" c0BHeapExecSpec) :
    ∀ (xs : Tup Val c0_bheap_fi6.as) (m : Mem 64)
      (Q : Post c0_bheap_fi6.rs) (X : XPost),
    c0BHeapFi6Spec xs m Q X → Func.wp Γ c0_bheap_fi6.body xs m Q X := by
  dsimp only [c0_bheap_fi6]
  rintro ⟨p1, l1, p2, l2, po, outlen, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BHeapFi6Spec] at hSpec
  rcases hSpec with ⟨h560, hl2, h16, houtLt, opsBytes, workRem, outTail, R,
    hl1, hopsLt, hwRem, hoTail, hm, hQ⟩
  unfold Func.wp c0_bheap_fi6_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hExec; dsimp only [vals, Arg.val, c0BHeapExecSpec]
      have hm_exec : (byteArr p1 opsBytes ⋆ region p2 16 ⋆ region (p2 + 16#64) workRem ⋆
          (region po 16 ⋆ region (po + 16#64) outTail ⋆ R)) m := by framecalc
      clear hm
      refine ⟨h560, hl2, opsBytes, workRem, region po 16 ⋆ region (po + 16#64) outTail ⋆ R,
        hl1, hopsLt, hwRem, hm_exec, fun m1 hm1 => ?_⟩
      let res := execBHeapModel opsBytes
      have h2b := array64_two_eq_byteArr_gen (enc := u64ToLeBytes) (fun _ => rfl)
      have hm1' : (region po 16 ⋆ (array (t := i64) p2 [res.1, res.2] ⋆
          byteArr p1 opsBytes ⋆ region (p2 + 16#64) workRem ⋆
          region (po + 16#64) outTail ⋆ R)) m1 := by
        rw [← h2b p2 res.1 res.2] at hm1; framecalc
      clear hm1
      obtain ⟨f_out, f_r, hu_o, hd_o, hf_o, hf_r⟩ := sep_iff.mp hm1'; clear hm1'
      obtain ⟨outInit, houtInitLen, houtInitArr⟩ := region_to_word8Array 2 (by decide) hf_o
      rw [← array64_eq_word8Array, array64_eq_array] at houtInitArr
      rcases outInit with _ | ⟨ow0, _ | ⟨ow1, _ | _⟩⟩ <;> try (simp at houtInitLen; done)
      have hm_go : (array (t := i64) p2 [res.1, res.2] ⋆ array (t := i64) po [ow0, ow1] ⋆
          byteArr p1 opsBytes ⋆ region (p2 + 16#64) workRem ⋆
          region (po + 16#64) outTail ⋆ R) m1 := by
        have hm_tmp := sep_iff.mpr ⟨_, f_r, hu_o, hd_o, houtInitArr, hf_r⟩; framecalc
      sym =>
        fsteps
        all_goals ftactic =>
          first | (exfalso; omega) |
          (rename_i m' hm_fin
           have hm_out : (byteArr p1 opsBytes ⋆
               byteArr p2 (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
               region (p2 + 16#64) workRem ⋆
               byteArr po (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
               region (po + 16#64) outTail ⋆ R) m' := by
             have hm_f : (array (t := i64) p2 [res.1, res.2] ⋆ array (t := i64) po [res.1, res.2] ⋆
                 byteArr p1 opsBytes ⋆ region (p2 + 16#64) workRem ⋆
                 region (po + 16#64) outTail ⋆ R) m' := by framecalc
             rw [h2b p2 res.1 res.2, h2b po res.1 res.2] at hm_f
             clear hm_fin; framecalc
           clear hm_fin; dsimp only [res, execBHeapModel] at hQ hm_out ⊢; exact hm_out)

/-! ## 4. BinaryHeap Certificates, `NativeProc`, `Spec6At`, & Combined 38-Fn P2 Bundle -/

public section

/-- Segment certificate for `c0BinaryHeap_fns` (`12` functions). -/
theorem c0BinaryHeapSegCert : SegCert [] c0BinaryHeap_fns Spec.BinaryHeap.specs := by
  intro Γ _ hSat
  simp only [TableImpl, c0BinaryHeap_fns, Spec.BinaryHeap.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bheap_init_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bheap_clear_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bheap_len_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bheap_empty_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bheap_peek_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bheap_sift_up_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bheap_sift_down_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bheap_push_wp Γ (has_c0_bheap_sift_up hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bheap_pop_wp Γ (has_c0_bheap_sift_down hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bheap_heapify_wp Γ (has_c0_bheap_sift_down hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bheap_exec_wp Γ
      (has_c0_bheap_init hSat) (has_c0_bheap_push hSat) (has_c0_bheap_pop hSat)
      (has_c0_bheap_peek hSat) (has_c0_bheap_clear hSat) (has_c0_bheap_heapify hSat)
      (has_c0_bheap_empty hSat) (has_c0_bheap_len hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bheap_fi6_wp Γ (has_c0_bheap_exec hSat)⟩

/-- Canonical `ModuleOk` for `c0BinaryHeapMod`. -/
theorem c0BinaryHeapMod_moduleOk :
    ModuleOk (Env.ofTable Spec.BinaryHeap.specs) c0BinaryHeapMod := by
  have hWf : AllFns Fn.Wf c0BinaryHeapMod.fns := by
    repeat
      first
      | refine ⟨c0BinaryHeapMod_fns_wf _ (by simp [c0BinaryHeapMod, c0BinaryHeap_fns]), ?_⟩
      | exact trivial
  exact ModuleOk.ofCanonical c0BinaryHeapMod_checkAcyclic hWf rfl
    (fun Γ hSat => c0BinaryHeapSegCert Γ (fun _ h => nomatch h) hSat)

/-- Verified `QbeUnit` for `C0BinHeap`. -/
@[expose] def c0BinaryHeapUnit : Native.QbeUnit where
  mod := c0BinaryHeapMod
  env := Env.ofTable Spec.BinaryHeap.specs
  modOk := c0BinaryHeapMod_moduleOk

/-- Canonical native ABI for `c0_bheap_exec` (`1` read-only ops input, `560` B scratch). -/
@[expose] def c0BHeapExecAbi : Native.NativeAbi :=
  Native.NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[560] #[(0, 16)]

/-- Decidable native domain guard for `c0_bheap_exec`. -/
@[expose] def c0BHeapExecDom : Native.NativeDom :=
  fun ins => decide (ins.size = 1) &&
    Native.nativeArenaDom c0BHeapExecAbi Native.maxNativeArenaBytes ins

/-- Native postcondition for `c0_bheap_exec`. -/
@[expose] def c0BHeapExecPost : Native.NativePost :=
  fun ins obs =>
    let res := execBHeapModel (ins.getD 0 [])
    obs.rc = res.1 ∧ obs.outs = #[u64ToLeBytes res.1 ++ u64ToLeBytes res.2]

theorem bheapExecCallSpec (U : QbeUnit)
    (hMem : c0_bheap_exec ∈ U.mod.fns)
    (hSat : U.env.Sat Spec.BinaryHeap.specs) :
    QbeCallSpec U "c0_bheap_exec" c0BHeapExecAbi c0BHeapExecDom c0BHeapExecPost := by
  refine QbeCallSpec.ofIn ⟨⟨c0_bheap_exec, hMem, rfl⟩, rfl, ?_, ?_⟩
  · intro ins hdom
    simp only [c0BHeapExecDom, Bool.and_eq_true] at hdom; exact hdom.2
  · intro ins hdom inBufs scrBufs hin hscr hnwIn hnwScr m hm
    simp only [c0BHeapExecDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
    rcases hin with ⟨hinLen, hinGet⟩; rcases hscr with ⟨hscrLen, hscrGet⟩
    have hlen1 : inBufs.length = 1 := hinLen.trans hdom.1
    have hlenS : scrBufs.length = 1 := by
      simpa [c0BHeapExecAbi, Native.NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨pOps, bOps⟩, _ | _⟩ <;> simp at hlen1
    rcases scrBufs with _ | ⟨⟨pWork, bWork⟩, _ | _⟩ <;> simp at hlenS
    have hbOps : bOps = ins[0] := hinGet 0 (by omega)
    have hOpsD : ins.getD 0 [] = bOps := by simp [Array.getD, hdom.1, hbOps]
    have hbWork : bWork = List.replicate 560 0 := hscrGet 0 (by decide)
    have hWorkNw : pWork.toNat + bWork.length < 2 ^ 64 := hnwScr (pWork, bWork) (by simp)
    have hOpsNw : pOps.toNat + bOps.length < 2 ^ 64 := hnwIn (pOps, bOps) (by simp)
    simp only [Native.arenaMem, sep_emp, Native.nativeArgs, Native.evalNativeArg,
      c0BHeapExecAbi, Native.NativeAbi.ofArgs, List.getD, List.getElem?_cons_zero,
      Option.getD_some] at hm ⊢
    have hm1 : (byteArr pOps bOps ⋆ region pWork 16 ⋆ region (pWork + 16#64) 544 ⋆ emp) m := by
      have h1 : (bytes pOps bOps ⋆ region pWork 560) m :=
        sep_mono_r (fun _ hb => ⟨bWork, by rw [hbWork, List.length_replicate], hb.symm⟩) hm
      rw [← byteArr_eq_bytes pOps bOps (by omega),
        region_split_eq (a := pWork) (n1 := 16) (n2 := 544) (n := 560) rfl (by decide)] at h1
      framecalc
    refine has_c0_bheap_exec hSat _ m _ _ ?_
    have hlen_fit : bOps.length < 2 ^ 64 := by omega
    have hlen_bv : bOps.length = (BitVec.ofNat 64 bOps.length).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_fit]
    have hlen_w : (BitVec.ofNat 64 bWork.length).toNat = 560 := by
      rw [hbWork, List.length_replicate]; decide
    refine ⟨by rw [hlen_w]; decide, by rw [hlen_w]; decide, bOps, 544, emp,
      hlen_bv, hlen_fit, by rw [hlen_w], hm1, fun (m' : Mem 64) hm' => ?_⟩
    let res := execBHeapModel bOps
    have hm'_f : (byteArr pWork (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
        (byteArr pOps bOps ⋆ region (pWork + 16#64) 544 ⋆ emp)) m' := by
      dsimp only [res, execBHeapModel]; framecalc
    have hlen16 : (u64ToLeBytes res.1 ++ u64ToLeBytes res.2).length < 2 ^ 64 := by
      simp [u64ToLeBytes]
    have hload : m'.loadBytes pWork 16 = some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) :=
      loadBytes_of_byteArr_sep hlen16 hm'_f
    refine ⟨#[u64ToLeBytes res.1 ++ u64ToLeBytes res.2],
      Native.ArenaReadsOuts.singleton (j := 0) (len := 16) (by simpa using hload), ?_⟩
    simp only [c0BHeapExecPost, hOpsD]; exact ⟨rfl, rfl⟩

/-- Verified `NativeProc` for `c0_bheap_exec`. -/
@[expose] def c0BHeapExecProc : Native.NativeProc where
  unit := c0BinaryHeapUnit
  fn := "c0_bheap_exec"
  abi := c0BHeapExecAbi
  dom := c0BHeapExecDom
  post := c0BHeapExecPost
  spec := bheapExecCallSpec c0BinaryHeapUnit
    (by simp [c0BinaryHeapUnit, c0BinaryHeapMod, c0BinaryHeap_fns])
    (Env.Sat.ofTable (Module.fns_namesNodup_of_checkAcyclic c0BinaryHeapMod_checkAcyclic)
      (fun _ h => h))

/-- Precondition for `base = 0` FastInterp entrypoint `c0_bheap_fi6`. -/
@[expose] public def c0BHeapFi6Pre (_opsBytes workBytes : List UInt8) (outCap : Nat) : Prop :=
  560 ≤ workBytes.length ∧ 16 ≤ outCap

/-- Postcondition for `base = 0` FastInterp entrypoint `c0_bheap_fi6`. -/
@[expose] public def c0BHeapFi6Post (opsBytes workBytes : List UInt8) (_outCap : Nat)
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  let res := execBHeapModel opsBytes
  rc = res.1 ∧
    m'.loadBytes (FastInterp.po opsBytes.length workBytes.length) 16 =
      some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2)

private theorem bheapFi6Spec6_of
    {mod : LeanQbe.T.Module} {env : Env}
    (hExecMod : (Env.ofModule mod env).Has "c0_bheap_exec" c0BHeapExecSpec) :
    FastInterp.Spec6At env mod c0_bheap_fi6 c0BHeapFi6Pre c0BHeapFi6Post := by
  refine FastInterp.Spec6At.mk ⟨rfl, rfl⟩ fun bs1 bs2 n hPre hfit => ?_
  rcases hPre with ⟨h560, h16⟩
  have hm1 := fi6_spec6_mem_split bs1 bs2 n (by omega) h16 hfit
  refine c0_bheap_fi6_wp (Env.ofModule mod env) hExecMod
    _ ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) _ _ ?_
  have htoNat (k : Nat) (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  refine ⟨by rw [htoNat _ (by omega)]; exact h560, by rw [htoNat _ (by omega)]; omega,
    by rw [htoNat _ (by omega)]; exact h16, by rw [htoNat _ (by omega)]; omega,
    bs1, bs2.length - 16, n - 16, emp, (htoNat _ (by omega)).symm, by omega,
    by rw [htoNat _ (by omega)], by rw [htoNat _ (by omega)], hm1, ?_⟩
  intro (m' : Mem 64) hm'
  let res := execBHeapModel bs1
  have hm'_f : (byteArr (FastInterp.po bs1.length bs2.length)
        (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
      (byteArr FastInterp.p1 bs1 ⋆
       byteArr (FastInterp.p2 bs1.length) (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
       region (FastInterp.p2 bs1.length + 16#64) (bs2.length - 16) ⋆
       region (FastInterp.po bs1.length bs2.length + 16#64) (n - 16) ⋆ emp)) m' := by
    dsimp only [res, execBHeapModel]; framecalc
  have hlen16 : (u64ToLeBytes res.1 ++ u64ToLeBytes res.2).length < 2 ^ 64 := by
    simp [u64ToLeBytes]
  have hload : Mem.loadBytes m' (FastInterp.po bs1.length bs2.length) 16 =
      some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) :=
    loadBytes_of_byteArr_sep hlen16 hm'_f
  dsimp only [c0BHeapFi6Post, res, execBHeapModel]
  exact ⟨rfl, hload⟩

/-- Verified fuel-free `Spec6At` contract for `c0_bheap_fi6`. -/
theorem c0BHeapFi6Spec6 :
    FastInterp.Spec6At (Env.ofTable Spec.BinaryHeap.specs) c0BinaryHeapMod c0_bheap_fi6
      c0BHeapFi6Pre c0BHeapFi6Post := by
  have hNodup : (Spec.BinaryHeap.specs.map SpecEntry.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclic c0BinaryHeapMod_checkAcyclic
  have hSat : Env.Sat (Env.ofTable Spec.BinaryHeap.specs) Spec.BinaryHeap.specs :=
    Env.Sat.ofTable hNodup (fun _ h => h)
  have hExecMod :
      (Env.ofModule c0BinaryHeapMod (Env.ofTable Spec.BinaryHeap.specs)).Has
        "c0_bheap_exec" c0BHeapExecSpec :=
    fun xs mx Qx Xx hsp => ⟨by decide, has_c0_bheap_exec hSat xs mx Qx Xx hsp⟩
  exact bheapFi6Spec6_of hExecMod

/-- Combined `38`-entry canonical spec table for `c0ContainersP2Mod`. -/
public abbrev c0ContainersP2Specs : List SpecEntry :=
  Spec.BitSet.specs ++ Spec.RingBuf.specs ++ Spec.BinaryHeap.specs

/-- Combined canonical environment for `c0ContainersP2Mod`. -/
public abbrev c0ContainersP2Env : Env :=
  Env.ofTable c0ContainersP2Specs

theorem c0ContainersP2Specs_sigs :
    c0ContainersP2Specs.map SpecEntry.sig = c0ContainersP2Mod.fns.map Fn.sig := by
  simp only [c0ContainersP2Specs, c0ContainersP2Mod, List.map_append]
  have hb := Spec.BitSet.specs_sigs
  have hr := Spec.RingBuf.specs_sigs
  have hh := Spec.BinaryHeap.specs_sigs
  simp only [Src.BitSet.c0BitSetMod, Src.RingBuf.c0RingBufMod, c0BinaryHeapMod,
    Module.sigs, List.map_nil, List.append_nil] at hb hr hh
  rw [hb, hr, hh]

private theorem allFns_wf_of_forall : ∀ {fs : List Fn}, (∀ f ∈ fs, f.Wf) → AllFns Fn.Wf fs
  | [], _ => trivial
  | f :: fs, h =>
    ⟨h f List.mem_cons_self,
      allFns_wf_of_forall (fs := fs) fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-- Closed segment certificate covering all `38` P2 container functions. -/
theorem c0ContainersP2Cert : SegCert [] c0ContainersP2Mod.fns c0ContainersP2Specs := by
  intro Γ _ hOwn
  have hB : Γ.Sat Spec.BitSet.specs := hOwn.left.left
  have hR : Γ.Sat Spec.RingBuf.specs := hOwn.left.right
  have hH : Γ.Sat Spec.BinaryHeap.specs := hOwn.right
  change TableImpl Γ
    ((Src.BitSet.c0BitSet_fns ++ Src.RingBuf.c0RingBuf_fns) ++ c0BinaryHeap_fns)
    ((Spec.BitSet.specs ++ Spec.RingBuf.specs) ++ Spec.BinaryHeap.specs)
  have hBit_sigs :
      Spec.BitSet.specs.map SpecEntry.sig = Src.BitSet.c0BitSet_fns.map Fn.sig := by
    simpa [Src.BitSet.c0BitSetMod, Module.sigs] using Spec.BitSet.specs_sigs
  have hBitRing_sigs :
      (Spec.BitSet.specs ++ Spec.RingBuf.specs).map SpecEntry.sig =
        (Src.BitSet.c0BitSet_fns ++ Src.RingBuf.c0RingBuf_fns).map Fn.sig := by
    have hb := hBit_sigs
    have hr : Spec.RingBuf.specs.map SpecEntry.sig = Src.RingBuf.c0RingBuf_fns.map Fn.sig := by
      simpa [Src.RingBuf.c0RingBufMod, Module.sigs] using Spec.RingBuf.specs_sigs
    simp only [List.map_append, hb, hr]
  exact TableImpl.append_sigs
    (TableImpl.append_sigs (Proofs.BitSet.c0BitSetSegCert Γ (fun _ h => nomatch h) hB)
      hBit_sigs (Proofs.RingBuf.c0RingBufSegCert Γ (fun _ h => nomatch h) hR))
    hBitRing_sigs
    (c0BinaryHeapSegCert Γ (fun _ h => nomatch h) hH)

/-- Closed whole-module soundness theorem for `c0ContainersP2Mod` (`38` fns, `≤ std3`). -/
theorem c0ContainersP2Mod_moduleOk : ModuleOk c0ContainersP2Env c0ContainersP2Mod :=
  ModuleOk.ofCanonicalSigs c0ContainersP2Mod_checkAcyclic
    (allFns_wf_of_forall c0ContainersP2Mod_fns_wf) c0ContainersP2Specs_sigs
    fun Γ hOwn => c0ContainersP2Cert Γ (Env.Sat.nil Γ) hOwn

/-- Verified `QbeUnit` bundling all `38` P2 container functions (`BitSet` + `RingBuf` +
`BinHeap`). -/
@[expose] def c0ContainersP2Unit : Native.QbeUnit where
  mod := c0ContainersP2Mod
  env := c0ContainersP2Env
  modOk := c0ContainersP2Mod_moduleOk

private theorem c0ContainersP2Env_sat : c0ContainersP2Env.Sat c0ContainersP2Specs :=
  Env.Sat.ofTable (Module.fns_namesNodup_of_checkAcyclic c0ContainersP2Mod_checkAcyclic)
    (fun _ h => h)

/-- Combined-unit `QbeCallSpec` for `c0_bheap_exec` inside `c0ContainersP2Unit`. -/
theorem c0BHeap_p2_callSpec :
    QbeCallSpec c0ContainersP2Unit "c0_bheap_exec"
      c0BHeapExecAbi c0BHeapExecDom c0BHeapExecPost :=
  bheapExecCallSpec c0ContainersP2Unit
    (by simp [c0ContainersP2Unit, c0ContainersP2Mod, c0BinaryHeap_fns])
    c0ContainersP2Env_sat.right

/-- Combined-unit `Spec6At` for `c0_bheap_fi6` on `c0ContainersP2Mod`. -/
theorem c0BHeapP2Fi6Spec6 :
    FastInterp.Spec6At c0ContainersP2Env c0ContainersP2Mod c0_bheap_fi6
      c0BHeapFi6Pre c0BHeapFi6Post :=
  bheapFi6Spec6_of fun xs mx Qx Xx hsp =>
    ⟨by decide, Spec.BinaryHeap.has_c0_bheap_exec c0ContainersP2Env_sat.right xs mx Qx Xx hsp⟩

end

end LeanQbe.T.Std.Containers.Proofs.BinaryHeap
