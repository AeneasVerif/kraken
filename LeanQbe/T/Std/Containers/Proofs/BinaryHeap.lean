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
import LeanQbe.T.Std.Containers.Proofs.ExecKit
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
open LeanQbe.T.Std.Containers.Spec.ExecCommon
open LeanQbe.T.Std.Containers.Spec.BinaryHeap
open LeanQbe.T.Std.Containers.Proofs.ExecKit

/-! ## 1. `BinHeap.RawAt` & `BinHeap.At` Separation-Logic Frame Helpers -/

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

public theorem c0_bheap_init_wp (Γ : Env) :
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

public theorem c0_bheap_clear_wp (Γ : Env) :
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

public theorem c0_bheap_len_wp (Γ : Env) :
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

public theorem c0_bheap_empty_wp (Γ : Env) :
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

public theorem c0_bheap_peek_wp (Γ : Env) :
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

public theorem c0_bheap_sift_up_wp (Γ : Env) :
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

public theorem c0_bheap_sift_down_wp (Γ : Env) :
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

public theorem c0_bheap_push_wp (Γ : Env) (hSiftUp : Γ.Has "c0_bheap_sift_up" c0BHeapSiftUpSpec) :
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

public theorem c0_bheap_pop_wp (Γ : Env)
    (hSiftDown : Γ.Has "c0_bheap_sift_down" c0BHeapSiftDownSpec) :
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

public theorem c0_bheap_heapify_wp (Γ : Env)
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

/-! ## 3. Driver Step, Loop, `fi6` WP Proofs -/

private abbrev execPrefix (ops : List (BitVec 64 × BitVec 64)) (k : Nat) :
    BitVec 64 × List (BitVec 64) :=
  execPrefixGen [] (fun xs c a => bheapExecStep xs 64 c a) ops k

private theorem execBHeapLoop_eq_prefix (ops : List (BitVec 64 × BitVec 64)) :
    execBHeapLoop ops 0 0#64 [] = execPrefix ops ops.length :=
  execLoopGen_eq_prefix [] (fun xs c a => bheapExecStep xs 64 c a) execBHeapLoop
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ops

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
    (execPrefix ops k).2.length ≤ 64 :=
  execPrefixGen_inv (fun xs => xs.length ≤ 64) [] (fun xs c a => bheapExecStep xs 64 c a)
    (Nat.zero_le _) (fun _ c a h => bheapExecStep_len h c a) ops k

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
  have hm1_top : (BinHeap.RawAt pH pData xs 64 ⋆ R1) m := sep_cast hm (by dsimp only [R1]; ac_rfl)
  by_cases h0 : code = 0#64
  · subst h0; simp only [bheapExecStep, beq_self_eq_true, ↓reduceIte] at hQ ⊢
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val, c0BHeapPushSpec]
      refine ⟨pData, xs, 64, R1, hm1_top, fun m' hm' => ?_⟩
      by_cases hcap : xs.length < 64 <;> simp only [hcap, ↓reduceIte] at hm' hQ ⊢ <;>
        (rw [wp_jump]; exact hQ m' tmpVal (sep_cast hm' (by dsimp [R1]; ac_rfl)))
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
  obtain ⟨h560, opsBytes, opWords, ow0, ow1, Rframe, hnops_bv, hopsLt60, _, hopPair,
    hm_pre, hFinish⟩ := exec_preamble_carve (by decide) (by decide) hSpec
  let ops := decodeOpPairs opsBytes
  let Rbase : Mem 64 → Prop := array (t := i64) opsPtr opWords ⋆ Rframe
  let Rtail : Mem 64 → Prop := array (t := i64) workPtr [ow0, ow1] ⋆ Rbase
  obtain ⟨hdr0, tv0, initData, hhdr0, hInitLen, hm_init⟩ :=
    exec_slot64_carve (hdrSz := 24) (workPtr := workPtr) (offTmp := 40#64) (offData := 48#64)
      (by decide) rfl rfl (Rrest := Rtail)
      (sep_cast hm_pre (by dsimp only [Rtail, Rbase]; ac_rfl))
  clear hm_pre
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
           by dsimp only [Rtail, Rbase] at *; framecalc, fun m1 hm1 => ?_⟩
         clear hm_init
         refine wp_while_record_mem (ts := [i64, i64]) (α := Nat)
           (fun oi => ((execPrefix ops oi).1, BitVec.ofNat 64 oi, ()))
           (fun oi => ops.length - oi)
           (fun oi ml => oi ≤ ops.length ∧ ∃ tv : BitVec 64,
             (BinHeap.RawAt (workPtr + 16#64) (workPtr + 48#64) (execPrefix ops oi).2 64 ⋆
               cell64 (workPtr + 40#64) tv ⋆
               array (t := i64) workPtr [ow0, ow1] ⋆ Rbase) ml)
           ?_ ?_
         · intro _J hJ
           sym =>
             fsteps_nogrp
             · tactic =>
                 dsimp only [Rtail] at hm1
                 have hm1r := (at_elim hm1).2
                 have hj := hJ 0 m1 ⟨Nat.zero_le _, 0#64, by
                   dsimp only [execPrefix, execPrefixGen]
                   exact sep_cast hm1r (by ac_rfl)⟩
                 dsimp only [execPrefix, execPrefixGen] at hj
                 exact hj
         · intro _J oi ml ⟨hoi, tv, hml⟩ ih
           by_cases hdone : ops.length ≤ oi
           · have heq : oi = ops.length := by omega
             subst heq
             let stFinal := execPrefix ops ops.length
             sym =>
               fsteps_nogrp
               · tactic =>
                   rename_i hc
                   exact False.elim (exec_loop_done_contra hnops_bv hopsLt60 hc)
               · ftactic =>
                   apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, c0BHeapLenSpec]
                   refine ⟨workPtr + 48#64, stFinal.2, 64,
                     cell64 (workPtr + 40#64) tv ⋆ array (t := i64) workPtr [stFinal.1, ow1] ⋆
                       Rbase,
                     by framecalc, fun m2 hm2 => ?_⟩
                   clear hml
                   have hm2' : (array (t := i64) workPtr [stFinal.1, ow1] ⋆
                       (BinHeap.RawAt (workPtr + 16#64) (workPtr + 48#64) stFinal.2 64 ⋆
                         cell64 (workPtr + 40#64) tv ⋆ Rbase)) m2 :=
                     sep_cast hm2 (by ac_rfl)
                   clear hm2
                   sym =>
                     fsteps_nogrp
                     ftactic =>
                       rename_i ms hm_stored
                       clear hm2'
                       obtain ⟨slackFin, hwfFin, hm_rawFin⟩ :=
                         rawAt_elim (pH := workPtr + 16#64) (pData := workPtr + 48#64)
                           (xs := stFinal.2) (cap := 64)
                           (R := array (t := i64) workPtr
                             [stFinal.1, BitVec.ofNat 64 stFinal.2.length] ⋆
                             cell64 (workPtr + 40#64) tv ⋆ Rbase)
                           (sep_cast hm_stored (by ac_rfl))
                       clear hm_stored
                       have hm_reg := exec_slot64_epilogue
                         (hdrSz := 24) (workPtr := workPtr) (offTmp := 40#64) (offData := 48#64)
                         (by decide) rfl rfl (C0BinHeap.toBytes_length _)
                         (slotsFin := stFinal.2 ++ slackFin)
                         (by rw [List.length_append]; exact hwfFin.2)
                         (tv := tv)
                         (Rrest := array (t := i64) workPtr
                           [stFinal.1, BitVec.ofNat 64 stFinal.2.length] ⋆ Rbase)
                         (sep_cast hm_rawFin (by ac_rfl))
                       have hmod_eq : execBHeapModel opsBytes =
                           (stFinal.1, BitVec.ofNat 64 stFinal.2.length) := by
                         dsimp only [execBHeapModel]
                         rw [show execBHeapLoop (decodeOpPairs opsBytes) 0 0#64 [] = stFinal from
                           execBHeapLoop_eq_prefix ops]
                       have hfin := hFinish ms
                       rw [hmod_eq] at hfin
                       apply hfin
                       exact sep_cast hm_reg (by dsimp only [Rbase]; ac_rfl)
           · have hoi_lt : oi < ops.length := by omega
             have hinv_len : (execPrefix ops oi).2.length ≤ 64 := execPrefix_len ops oi
             obtain ⟨h0, h1, hc_eq, ha_eq⟩ := hopPair oi hoi_lt
             dsimp only [Rbase] at hml
             sym =>
               fsteps_nogrp
               · ftactic =>
                   first
                   | (exfalso; rename_i hc _
                      exact exec_loop_active_contra hnops_bv hoi_lt hopsLt60 hc)
                   | (rw [wp]; intro Js hJs
                      apply @c0_bheap_exec_step_wp Γ hPush hPop hPeek hClear hHeapify hEmpty hLen
                        (workPtr + 16#64) (workPtr + 48#64) (workPtr + 40#64)
                        (opWords[(BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8]'h0)
                        (opWords[((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8]'h1)
                        tv (execPrefix ops oi).2 hinv_len
                        (array (t := i64) workPtr [ow0, ow1] ⋆ Rbase)
                        ml [i64] Q X Js.fst (sep_cast hml (by dsimp only [Rbase]; ac_rfl))
                      dsimp only; intro m' t' hm'
                      apply hJs.1 ((bheapExecStep (execPrefix ops oi).2 64
                        (opWords[(BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8]'h0)
                        (opWords[((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8]'h1)).2, ())
                        m'
                      rw [hc_eq, ha_eq] at hm' ⊢
                      have hsucc := execPrefixGen_succ_of_lt []
                        (fun xs c a => bheapExecStep xs 64 c a) ops hoi_lt
                      t_wp_unfold
                      dsimp only [vals, Arg.val]
                      rw [bv64_succ_of_lt60 hoi_lt hopsLt60]
                      have hacc : (execPrefix ops (oi + 1)).1 =
                          (execPrefix ops oi).1 * 1315423911 ^^^
                            ((bheapExecStep (execPrefix ops oi).2 64 (ops[oi]'hoi_lt).1
                              (ops[oi]'hoi_lt).2).2 + BitVec.ofNat 64 oi * 17 + 1) := by
                        dsimp only [execPrefix, execAccStep] at hsucc ⊢
                        rw [hsucc]; rfl
                      rw [← hacc]
                      refine ih (oi + 1) m' (by omega) ⟨by omega, t', ?_⟩
                      rw [hsucc]
                      exact sep_cast hm' (by dsimp only [Rbase]; ac_rfl))
               · tactic =>
                   rename_i hc _ _
                   exact False.elim (exec_loop_active_contra hnops_bv hoi_lt hopsLt60 hc))

theorem c0_bheap_fi6_wp (Γ : Env) (hExec : Γ.Has "c0_bheap_exec" c0BHeapExecSpec) :
    ∀ (xs : Tup Val c0_bheap_fi6.as) (m : Mem 64)
      (Q : Post c0_bheap_fi6.rs) (X : XPost),
    c0BHeapFi6Spec xs m Q X → Func.wp Γ c0_bheap_fi6.body xs m Q X := by
  dsimp only [c0_bheap_fi6]
  rintro ⟨p1, l1, p2, l2, po, outlen, ⟨⟩⟩ m Q X
    ⟨h560, hl2, h16, _, opsBytes, workRem, outTail, R, hl1, hopsLt, hwRem, _, hm, hQ⟩
  unfold Func.wp c0_bheap_fi6_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hExec; dsimp only [vals, Arg.val, c0BHeapExecSpec,
        c0ContainerExecSpec]
      refine ⟨h560, hl2, opsBytes, workRem, region po 16 ⋆ region (po + 16#64) outTail ⋆ R,
        hl1, hopsLt, hwRem, sep_cast hm (by ac_rfl), fun m1 hm1 => ?_⟩
      clear hm
      obtain ⟨_ow0, _ow1, _Rf, hm_go, hOut⟩ :=
        fi6_copy_carve (res := execBHeapModel opsBytes) hm1
      clear hm1
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; omega)
          | (rename_i m' hm_fin; clear hm_go; exact hOut m' (sep_cast hm_fin (by ac_rfl)))

/-! ## 4. BinaryHeap Certificates, `NativeProc`, `Spec6At`, & Combined 38-Fn P2 Bundle -/

/-- Segment certificate for `c0BinaryHeap_fns` (`12` functions). -/
public theorem c0BinaryHeapSegCert : SegCert [] c0BinaryHeap_fns Spec.BinaryHeap.specs := by
  intro Γ _ hSat
  dsimp only [TableImpl, c0BinaryHeap_fns, Spec.BinaryHeap.specs]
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
public theorem c0BinaryHeapMod_moduleOk :
    ModuleOk (Env.ofTable Spec.BinaryHeap.specs) c0BinaryHeapMod :=
  ModuleOk.ofCanonical c0BinaryHeapMod_checkAcyclic
    (allFns_wf_of_forall c0BinaryHeapMod_fns_wf) rfl
    (fun Γ hSat => c0BinaryHeapSegCert Γ (fun _ h => nomatch h) hSat)

/-- Verified `QbeUnit` for `C0BinHeap`. -/
@[expose] public def c0BinaryHeapUnit : Native.QbeUnit where
  mod := c0BinaryHeapMod
  env := Env.ofTable Spec.BinaryHeap.specs
  modOk := c0BinaryHeapMod_moduleOk

/-- Canonical native ABI for `c0_bheap_exec` (`1` read-only ops input, `560` B scratch). -/
@[expose] public def c0BHeapExecAbi : Native.NativeAbi :=
  Native.NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[560] #[(0, 16)]

/-- Decidable native domain guard for `c0_bheap_exec`. -/
@[expose] public def c0BHeapExecDom : Native.NativeDom :=
  fun ins => decide (ins.size = 1) &&
    Native.nativeArenaDom c0BHeapExecAbi Native.maxNativeArenaBytes ins

/-- Native postcondition for `c0_bheap_exec`. -/
@[expose] public def c0BHeapExecPost : Native.NativePost :=
  fun ins obs =>
    let res := execBHeapModel (ins.getD 0 [])
    obs.rc = res.1 ∧ obs.outs = #[u64ToLeBytes res.1 ++ u64ToLeBytes res.2]

public theorem bheapExecCallSpec (U : QbeUnit)
    (hMem : c0_bheap_exec ∈ U.mod.fns)
    (hSat : U.env.Sat Spec.BinaryHeap.specs) :
    QbeCallSpec U "c0_bheap_exec" c0BHeapExecAbi c0BHeapExecDom c0BHeapExecPost :=
  containerExecCallSpec 560 (by decide) (by decide) execBHeapModel U c0_bheap_exec hMem
    rfl rfl rfl (fun _ => rfl) (fun _ _ => Iff.rfl) (has_c0_bheap_exec hSat)

/-- Verified `NativeProc` for `c0_bheap_exec`. -/
@[expose] public def c0BHeapExecProc : Native.NativeProc where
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
    FastInterp.Spec6At env mod c0_bheap_fi6 c0BHeapFi6Pre c0BHeapFi6Post :=
  containerFi6Spec6_of 560 (by decide) execBHeapModel c0_bheap_fi6 rfl rfl
    c0BHeapFi6Pre (fun _ _ _ h => h) c0BHeapFi6Post (fun _ _ _ _ _ h => h)
    (c0_bheap_fi6_wp _ hExecMod)

/-- Verified fuel-free `Spec6At` contract for `c0_bheap_fi6`. -/
public theorem c0BHeapFi6Spec6 :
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

public theorem c0ContainersP2Specs_sigs :
    c0ContainersP2Specs.map SpecEntry.sig = c0ContainersP2Mod.fns.map Fn.sig := by
  simp only [c0ContainersP2Specs, c0ContainersP2Mod, List.map_append]
  have hb := Spec.BitSet.specs_sigs
  have hr := Spec.RingBuf.specs_sigs
  have hh := Spec.BinaryHeap.specs_sigs
  simp only [Src.BitSet.c0BitSetMod, Src.RingBuf.c0RingBufMod, c0BinaryHeapMod,
    Module.sigs, List.map_nil, List.append_nil] at hb hr hh
  rw [hb, hr, hh]

/-- Closed segment certificate covering all `38` P2 container functions. -/
public theorem c0ContainersP2Cert : SegCert [] c0ContainersP2Mod.fns c0ContainersP2Specs := by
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
public theorem c0ContainersP2Mod_moduleOk : ModuleOk c0ContainersP2Env c0ContainersP2Mod :=
  ModuleOk.ofCanonicalSigs c0ContainersP2Mod_checkAcyclic
    (allFns_wf_of_forall c0ContainersP2Mod_fns_wf) c0ContainersP2Specs_sigs
    fun Γ hOwn => c0ContainersP2Cert Γ (Env.Sat.nil Γ) hOwn

/-- Verified `QbeUnit` bundling all `38` P2 container functions (`BitSet` + `RingBuf` +
`BinHeap`). -/
@[expose] public def c0ContainersP2Unit : Native.QbeUnit where
  mod := c0ContainersP2Mod
  env := c0ContainersP2Env
  modOk := c0ContainersP2Mod_moduleOk

private theorem c0ContainersP2Env_sat : c0ContainersP2Env.Sat c0ContainersP2Specs :=
  Env.Sat.ofTable (Module.fns_namesNodup_of_checkAcyclic c0ContainersP2Mod_checkAcyclic)
    (fun _ h => h)

/-- Combined-unit `QbeCallSpec` for `c0_bheap_exec` inside `c0ContainersP2Unit`. -/
public theorem c0BHeap_p2_callSpec :
    QbeCallSpec c0ContainersP2Unit "c0_bheap_exec"
      c0BHeapExecAbi c0BHeapExecDom c0BHeapExecPost :=
  bheapExecCallSpec c0ContainersP2Unit
    (by simp [c0ContainersP2Unit, c0ContainersP2Mod, c0BinaryHeap_fns])
    c0ContainersP2Env_sat.right

/-- Combined-unit `Spec6At` for `c0_bheap_fi6` on `c0ContainersP2Mod`. -/
public theorem c0BHeapP2Fi6Spec6 :
    FastInterp.Spec6At c0ContainersP2Env c0ContainersP2Mod c0_bheap_fi6
      c0BHeapFi6Pre c0BHeapFi6Post :=
  bheapFi6Spec6_of fun xs mx Qx Xx hsp =>
    ⟨by decide, Spec.BinaryHeap.has_c0_bheap_exec c0ContainersP2Env_sat.right xs mx Qx Xx hsp⟩

end LeanQbe.T.Std.Containers.Proofs.BinaryHeap
