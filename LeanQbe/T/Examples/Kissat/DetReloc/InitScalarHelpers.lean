/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.PlacementBridge
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers

/-!
# Kissat Initial Scalar Normalization Equivalence (`Kissat.DetReloc.InitScalarBridge`)

Proves `same_placement_scalar_eq`: at any single valid buffer placement `(inPtr, workPtr)` with
`3456 ≤ wInit.length`, executing `kissat_solve_bytes` from `wInit` vs `canonWorkInit ρ wInit`
yields identical `(r, ())`, preserves `cnfBytes`, and produces `kissatScalarBytesEq` post-work
buffers (and identical post-memories & `extractSolverModel` whenever initialization succeeds).

Zero `Kissat.Proof.*` imports (`module`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full

/-! ## 1. Splitting `[32, 1152)` Header into Scalar Words vs `41` `R_DATA` Pointers -/

private theorem eq_At_cell64 (a v : BitVec 64) :
    Eq ((Int.toBytes 8 v.toInt).At a) = cell64 a v := by
  change _ = Eq ((Int.toBytes 8 ((v.setWidth 64).toInt)).At a)
  rw [BitVec.setWidth_eq]

private theorem mem_union_iff (m₁ m₂ : Mem 64) (a : BitVec 64) :
    a ∈ m₁.union m₂ ↔ a ∈ m₁ ∨ a ∈ m₂ := by
  simp only [union_eq, Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.getElem?_union]
  cases m₁[a]? <;> cases m₂[a]? <;> simp

@[expose] public def hdrWordMem (hdr_addr : BitVec 64) (bs : List UInt8) (q : Nat) : Mem 64 :=
  ((bs.drop (8 * q)).take 8).At (hdr_addr + BitVec.ofNat 64 (8 * q))

@[expose] public def hdrRangeMem (hdr_addr : BitVec 64) (bs : List UInt8) (q0 : Nat) :
    Nat → Bool → Mem 64
  | 0, _ => ∅
  | n + 1, keep41 =>
    let rest := hdrRangeMem hdr_addr bs (q0 + 1) n keep41
    if decide (q0 ∈ fullHdrDataPtrQs) == keep41 then
      (hdrWordMem hdr_addr bs q0).union rest
    else rest

private theorem mem_hdrWordMem_iff {hdr_addr a : BitVec 64} {bs : List UInt8} {q : Nat}
    (hq : 8 * q + 8 ≤ bs.length) :
    a ∈ hdrWordMem hdr_addr bs q ↔
      ∃ k, k < 8 ∧ a = hdr_addr + BitVec.ofNat 64 (8 * q + k) := by
  have hlen : ((bs.drop (8 * q)).take 8).length = 8 :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  dsimp only [hdrWordMem]
  rw [mem_At_iff, hlen]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩

private theorem hdrWordMem_disjoint_word {hdr_addr a : BitVec 64} {bs₁ bs₂ : List UInt8}
    {q1 q2 : Nat} (hq1 : 8 * q1 + 8 ≤ bs₁.length) (hq2 : 8 * q2 + 8 ≤ bs₂.length)
    (hfit1 : hdr_addr.toNat + 8 * q1 + 8 ≤ 2 ^ 64)
    (hfit2 : hdr_addr.toNat + 8 * q2 + 8 ≤ 2 ^ 64)
    (hne : q1 ≠ q2) (h1 : a ∈ hdrWordMem hdr_addr bs₁ q1) :
    a ∉ hdrWordMem hdr_addr bs₂ q2 := by
  intro h2
  obtain ⟨k1, hk1, rfl⟩ := (mem_hdrWordMem_iff hq1).mp h1
  obtain ⟨k2, hk2, heq⟩ := (mem_hdrWordMem_iff hq2).mp h2
  have hnat := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hne (by omega)

public theorem mem_hdrRangeMem_iff {hdr_addr a : BitVec 64} {bs : List UInt8}
    (hbs : bs.length = 1152) (hfit : hdr_addr.toNat + 1152 ≤ 2 ^ 64) :
    ∀ {q0 n : Nat} {keep41 : Bool}, q0 + n ≤ 144 →
      (a ∈ hdrRangeMem hdr_addr bs q0 n keep41 ↔
        ∃ q k, q0 ≤ q ∧ q < q0 + n ∧ decide (q ∈ fullHdrDataPtrQs) = keep41 ∧ k < 8 ∧
          a = hdr_addr + BitVec.ofNat 64 (8 * q + k))
  | _, 0, _, _ => by
    simp only [hdrRangeMem, Nat.add_zero]
    constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨q, _, h1, h2, _⟩; omega
  | q0, n + 1, keep41, hqn => by
    have ih := mem_hdrRangeMem_iff hbs hfit (a := a) (q0 := q0 + 1) (n := n)
      (keep41 := keep41) (by omega)
    dsimp only [hdrRangeMem]
    by_cases hcond : decide (q0 ∈ fullHdrDataPtrQs) = keep41
    · simp only [hcond, beq_self_eq_true, ↓reduceIte]
      rw [mem_union_iff, mem_hdrWordMem_iff (a := a) (by omega), ih]
      constructor
      · rintro (⟨k, hk, rfl⟩ | ⟨q, k, h1, h2, hc, hk, rfl⟩)
        · exact ⟨q0, k, Nat.le_refl _, by omega, hcond, hk, rfl⟩
        · exact ⟨q, k, by omega, by omega, hc, hk, rfl⟩
      · rintro ⟨q, k, h1, h2, hc, hk, rfl⟩
        by_cases hq0 : q = q0
        · subst hq0; exact .inl ⟨k, hk, rfl⟩
        · exact .inr ⟨q, k, by omega, by omega, hc, hk, rfl⟩
    · have hbf : (decide (q0 ∈ fullHdrDataPtrQs) == keep41) = false := by
        cases h1 : decide (q0 ∈ fullHdrDataPtrQs) <;> cases keep41 <;> simp_all
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨q, k, h1, h2, hc, hk, rfl⟩
        exact ⟨q, k, by omega, by omega, hc, hk, rfl⟩
      · rintro ⟨q, k, h1, h2, hc, hk, rfl⟩
        by_cases hq0 : q = q0
        · subst hq0; exact absurd hc hcond
        · exact ⟨q, k, by omega, by omega, hc, hk, rfl⟩

private theorem hdrRangeMem_inter_empty {hdr_addr : BitVec 64} {bs : List UInt8}
    (hbs : bs.length = 1152) (hfit : hdr_addr.toNat + 1152 ≤ 2 ^ 64)
    {q0 n : Nat} (hqn : q0 + n ≤ 144) :
    (hdrRangeMem hdr_addr bs q0 n false).inter (hdrRangeMem hdr_addr bs q0 n true) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]
  intro a ha
  rw [inter_eq, mem_inter_iff] at ha
  obtain ⟨q1, k1, _, _, hc1, hk1, rfl⟩ := (mem_hdrRangeMem_iff hbs hfit hqn).mp ha.1
  obtain ⟨q2, k2, _, _, hc2, hk2, heq⟩ := (mem_hdrRangeMem_iff hbs hfit hqn).mp ha.2
  have hnat := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  have hqeq : q1 = q2 := by omega
  subst hqeq
  rw [hc1] at hc2; cases hc2

private theorem hdrRangeMem_union {hdr_addr : BitVec 64} {bs : List UInt8}
    (hbs : bs.length = 1152) (hfit : hdr_addr.toNat + 1152 ≤ 2 ^ 64) :
    ∀ {q0 n : Nat}, q0 + n ≤ 144 →
      (hdrRangeMem hdr_addr bs q0 n false).union (hdrRangeMem hdr_addr bs q0 n true) =
        ((bs.drop (8 * q0)).take (8 * n)).At (hdr_addr + BitVec.ofNat 64 (8 * q0))
  | q0, 0, _ => by
    simp only [hdrRangeMem, Nat.mul_zero, List.take_zero, list_At_nil_eq_empty]
    apply Std.ExtHashMap.ext_getElem?; intro a
    simp [union_eq]
  | q0, n + 1, hqn => by
    have ih := hdrRangeMem_union hbs hfit (q0 := q0 + 1) (n := n) (by omega)
    have hsplit : (bs.drop (8 * q0)).take (8 * (n + 1)) =
        (bs.drop (8 * q0)).take 8 ++ (bs.drop (8 * (q0 + 1))).take (8 * n) := by
      have hsl := List.take_add (l := bs.drop (8 * q0)) (i := 8) (j := 8 * n)
      rw [show 8 + 8 * n = 8 * (n + 1) by omega, List.drop_drop,
        show 8 * q0 + 8 = 8 * (q0 + 1) by omega] at hsl
      exact hsl
    have hw_len : ((bs.drop (8 * q0)).take 8).length = 8 :=
      List.length_take_of_le (by simp only [List.length_drop]; omega)
    have hr_len : ((bs.drop (8 * (q0 + 1))).take (8 * n)).length = 8 * n :=
      List.length_take_of_le (by simp only [List.length_drop]; omega)
    have happ_sep := Mem.At_append_sep ((bs.drop (8 * q0)).take 8)
      ((bs.drop (8 * (q0 + 1))).take (8 * n)) (hdr_addr + BitVec.ofNat 64 (8 * q0))
      (by rw [hw_len, hr_len]; omega)
    rw [hw_len, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * q0 + 8 = 8 * (q0 + 1) by omega] at happ_sep
    have hAt : (((bs.drop (8 * q0)).take (8 * (n + 1))).At (hdr_addr + BitVec.ofNat 64 (8 * q0))) =
        (hdrWordMem hdr_addr bs q0).union
          (((bs.drop (8 * (q0 + 1))).take (8 * n)).At
            (hdr_addr + BitVec.ofNat 64 (8 * (q0 + 1)))) := by
      rw [hsplit]
      have hsep := (congrFun happ_sep (((bs.drop (8 * q0)).take 8 ++
        (bs.drop (8 * (q0 + 1))).take (8 * n)).At (hdr_addr + BitVec.ofNat 64 (8 * q0)))).mp rfl
      rw [sep_iff] at hsep
      rcases hsep with ⟨_, _, hu, _, rfl, rfl⟩
      exact hu.symm
    rw [hAt, ← ih]
    apply Std.ExtHashMap.ext_getElem?
    intro a
    have hnot_f : a ∈ hdrWordMem hdr_addr bs q0 →
        a ∉ hdrRangeMem hdr_addr bs (q0 + 1) n false := by
      intro h1 h2
      obtain ⟨k1, hk1, rfl⟩ := (mem_hdrWordMem_iff (by omega)).mp h1
      obtain ⟨q2, k2, hq2_lo, _, _, hk2, heq⟩ :=
        (mem_hdrRangeMem_iff hbs hfit (q0 := q0 + 1) (n := n) (by omega)).mp h2
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      omega
    dsimp only [hdrRangeMem]
    by_cases hmem : q0 ∈ fullHdrDataPtrQs
    · have ht : (decide (q0 ∈ fullHdrDataPtrQs) == false) = false := by simp [hmem]
      have hf : (decide (q0 ∈ fullHdrDataPtrQs) == true) = true := by simp [hmem]
      simp only [ht, hf, Bool.false_eq_true, ↓reduceIte, union_eq, Std.ExtHashMap.getElem?_union]
      by_cases ha : a ∈ hdrWordMem hdr_addr bs q0
      · have hnone : (hdrRangeMem hdr_addr bs (q0 + 1) n false)[a]? = none :=
          Std.ExtHashMap.getElem?_eq_none (hnot_f ha)
        rw [hnone]
        cases (hdrWordMem hdr_addr bs q0)[a]? <;>
          cases (hdrRangeMem hdr_addr bs (q0 + 1) n true)[a]? <;> rfl
      · have hnone : (hdrWordMem hdr_addr bs q0)[a]? = none := Std.ExtHashMap.getElem?_eq_none ha
        rw [hnone]
        cases (hdrRangeMem hdr_addr bs (q0 + 1) n false)[a]? <;>
          cases (hdrRangeMem hdr_addr bs (q0 + 1) n true)[a]? <;> rfl
    · have ht : (decide (q0 ∈ fullHdrDataPtrQs) == false) = true := by simp [hmem]
      have hf : (decide (q0 ∈ fullHdrDataPtrQs) == true) = false := by simp [hmem]
      simp only [ht, hf, Bool.false_eq_true, ↓reduceIte, union_eq, Std.ExtHashMap.getElem?_union]
      cases (hdrWordMem hdr_addr bs q0)[a]? <;>
        cases (hdrRangeMem hdr_addr bs (q0 + 1) n false)[a]? <;>
        cases (hdrRangeMem hdr_addr bs (q0 + 1) n true)[a]? <;> rfl

public theorem hdrRangeMem_congr {hdr_addr : BitVec 64} {bs₁ bs₂ : List UInt8}
    {keep41 : Bool} :
    ∀ q0 n : Nat, (∀ q, q0 ≤ q → q < q0 + n → decide (q ∈ fullHdrDataPtrQs) = keep41 →
      (bs₁.drop (8 * q)).take 8 = (bs₂.drop (8 * q)).take 8) →
    hdrRangeMem hdr_addr bs₁ q0 n keep41 = hdrRangeMem hdr_addr bs₂ q0 n keep41
  | _, 0, _ => rfl
  | q0, n + 1, h => by
    dsimp only [hdrRangeMem]
    rw [hdrRangeMem_congr (q0 + 1) n (fun q h1 h2 hc => h q (by omega) (by omega) hc)]
    by_cases hcond : decide (q0 ∈ fullHdrDataPtrQs) = keep41
    · simp only [hcond, beq_iff_eq, ↓reduceIte]
      dsimp only [hdrWordMem]
      rw [h q0 (Nat.le_refl _) (by omega) hcond]
    · have hbf : (decide (q0 ∈ fullHdrDataPtrQs) == keep41) = false := by
        cases h1 : decide (q0 ∈ fullHdrDataPtrQs) <;> cases keep41 <;> simp_all
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]

private def hdrRangeMemExcl (hdr_addr : BitVec 64) (bs : List UInt8) (qExcl q0 : Nat) :
    Nat → Bool → Mem 64
  | 0, _ => ∅
  | n + 1, keep41 =>
    let rest := hdrRangeMemExcl hdr_addr bs qExcl (q0 + 1) n keep41
    if q0 ≠ qExcl ∧ decide (q0 ∈ fullHdrDataPtrQs) = keep41 then
      (hdrWordMem hdr_addr bs q0).union rest
    else rest

private theorem hdrWordMem_eq_cell64 {hdr_addr : BitVec 64} {bs : List UInt8} {q : Nat}
    (hq : 8 * q + 8 ≤ bs.length) :
    let v : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes ((bs.drop (8 * q)).take 8))
    Eq (hdrWordMem hdr_addr bs q) = cell64 (hdr_addr + BitVec.ofNat 64 (8 * q)) v := by
  intro v
  have hlen : ((bs.drop (8 * q)).take 8).length = 8 :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hv_bytes : Int.toBytes 8 ((v.setWidth 64).toInt) = (bs.drop (8 * q)).take 8 := by
    rw [BitVec.setWidth_eq, ← Int.toBytes_emod]
    have hmod : (BitVec.ofInt 64 (Int.ofBytes ((bs.drop (8 * q)).take 8))).toInt % (2 : Int) ^ 64 =
        Int.ofBytes ((bs.drop (8 * q)).take 8) % (2 : Int) ^ 64 := by
      rw [BitVec.toInt_ofInt]; exact Int.bmod_emod
    change Int.toBytes 8 (v.toInt % (2 : Int) ^ (8 * 8)) = (bs.drop (8 * q)).take 8
    rw [show (2 : Int) ^ (8 * 8) = (2 : Int) ^ 64 by decide, hmod]
    change Int.toBytes 8 (Int.take (Int.ofBytes ((bs.drop (8 * q)).take 8)) (8 * 8)) = _
    rw [Int.toBytes_emod]
    have h1 := Int.toBytes_ofBytes_all ((bs.drop (8 * q)).take 8)
    rw [hlen] at h1
    exact h1
  change Eq (((bs.drop (8 * q)).take 8).At _) = Eq ((Int.toBytes 8 (v.setWidth 64).toInt).At _)
  rw [hv_bytes]

private theorem mem_hdrRangeMemExcl_iff {hdr_addr a : BitVec 64} {bs : List UInt8}
    (hbs : bs.length = 1152) (hfit : hdr_addr.toNat + 1152 ≤ 2 ^ 64) {qExcl : Nat} :
    ∀ {q0 n : Nat} {keep41 : Bool}, q0 + n ≤ 144 →
      (a ∈ hdrRangeMemExcl hdr_addr bs qExcl q0 n keep41 ↔
        ∃ q k, q0 ≤ q ∧ q < q0 + n ∧ q ≠ qExcl ∧
          decide (q ∈ fullHdrDataPtrQs) = keep41 ∧ k < 8 ∧
          a = hdr_addr + BitVec.ofNat 64 (8 * q + k))
  | _, 0, _, _ => by
    simp only [hdrRangeMemExcl, Nat.add_zero]
    constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨q, _, h1, h2, _⟩; omega
  | q0, n + 1, keep41, hqn => by
    have ih := mem_hdrRangeMemExcl_iff hbs hfit (a := a) (qExcl := qExcl) (q0 := q0 + 1) (n := n)
      (keep41 := keep41) (by omega)
    dsimp only [hdrRangeMemExcl]
    by_cases hcond : q0 ≠ qExcl ∧ decide (q0 ∈ fullHdrDataPtrQs) = keep41
    · simp only [hcond.1, hcond.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [mem_union_iff, mem_hdrWordMem_iff (a := a) (by omega), ih]
      constructor
      · rintro (⟨k, hk, rfl⟩ | ⟨q, k, h1, h2, hne, hc, hk, rfl⟩)
        · exact ⟨q0, k, Nat.le_refl _, by omega, hcond.1, hcond.2, hk, rfl⟩
        · exact ⟨q, k, by omega, by omega, hne, hc, hk, rfl⟩
      · rintro ⟨q, k, h1, h2, hne, hc, hk, rfl⟩
        by_cases hq0 : q = q0
        · subst hq0; exact .inl ⟨k, hk, rfl⟩
        · exact .inr ⟨q, k, by omega, by omega, hne, hc, hk, rfl⟩
    · simp only [hcond, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨q, k, h1, h2, hne, hc, hk, rfl⟩
        exact ⟨q, k, by omega, by omega, hne, hc, hk, rfl⟩
      · rintro ⟨q, k, h1, h2, hne, hc, hk, rfl⟩
        by_cases hq0 : q = q0
        · subst hq0; exact absurd ⟨hne, hc⟩ hcond
        · exact ⟨q, k, by omega, by omega, hne, hc, hk, rfl⟩

private theorem hdrRangeMemExcl_congr {hdr_addr : BitVec 64} {bs₁ bs₂ : List UInt8}
    {qExcl : Nat} {keep41 : Bool}
    (h : ∀ q, q ≠ qExcl → decide (q ∈ fullHdrDataPtrQs) = keep41 →
      (bs₁.drop (8 * q)).take 8 = (bs₂.drop (8 * q)).take 8) :
    ∀ q0 n : Nat,
      hdrRangeMemExcl hdr_addr bs₁ qExcl q0 n keep41 =
        hdrRangeMemExcl hdr_addr bs₂ qExcl q0 n keep41
  | _, 0 => rfl
  | q0, n + 1 => by
    dsimp only [hdrRangeMemExcl]
    rw [hdrRangeMemExcl_congr h (q0 + 1) n]
    by_cases hcond : q0 ≠ qExcl ∧ decide (q0 ∈ fullHdrDataPtrQs) = keep41
    · simp only [hcond.1, hcond.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      dsimp only [hdrWordMem]
      rw [h q0 hcond.1 hcond.2]
    · simp only [hcond, ↓reduceIte]

private theorem hdrRangeMem_peel_slot {hdr_addr : BitVec 64} {bs : List UInt8}
    (hbs : bs.length = 1152) (hfit : hdr_addr.toNat + 1152 ≤ 2 ^ 64)
    {q : Nat} (hq4 : 4 ≤ q) (hq144 : q < 144) (hq41 : q ∉ fullHdrDataPtrQs) :
    let m_rest := hdrRangeMemExcl hdr_addr bs q 4 140 false
    (hdrWordMem hdr_addr bs q).inter m_rest = ∅ ∧
    (hdrWordMem hdr_addr bs q).union m_rest = hdrRangeMem hdr_addr bs 4 140 false ∧
    (Eq (hdrWordMem hdr_addr bs q) ⋆ Eq m_rest) (hdrRangeMem hdr_addr bs 4 140 false) := by
  intro m_rest
  have hdj : (hdrWordMem hdr_addr bs q).inter m_rest = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    obtain ⟨k1, hk1, rfl⟩ := (mem_hdrWordMem_iff (by omega)).mp ha.1
    obtain ⟨q2, k2, _, hq2_hi, hne, _, hk2, heq⟩ :=
      (mem_hdrRangeMemExcl_iff hbs hfit (qExcl := q) (q0 := 4) (n := 140) (by decide)).mp ha.2
    have hnat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    exact hne (by omega)
  have hu : (hdrWordMem hdr_addr bs q).union m_rest = hdrRangeMem hdr_addr bs 4 140 false := by
    have hgen : ∀ q0 n : Nat, q0 + n ≤ 144 →
        (hdrRangeMem hdr_addr bs q0 n false) =
          if q0 ≤ q ∧ q < q0 + n then
            (hdrWordMem hdr_addr bs q).union (hdrRangeMemExcl hdr_addr bs q q0 n false)
          else hdrRangeMemExcl hdr_addr bs q q0 n false := by
      intro q0 n
      induction n generalizing q0 with
      | zero =>
        intro _; dsimp only [hdrRangeMem, hdrRangeMemExcl]
        have hf : ¬(q0 ≤ q ∧ q < q0 + 0) := by omega
        simp only [hf, ↓reduceIte]
      | succ n ih =>
        intro hqn
        have ih' := ih (q0 + 1) (by omega)
        dsimp only [hdrRangeMem, hdrRangeMemExcl]
        rw [ih']
        by_cases h0 : q0 = q
        · subst h0
          have hc1 : decide (q0 ∈ fullHdrDataPtrQs) = false := decide_eq_false hq41
          have hhi : q0 ≤ q0 ∧ q0 < q0 + (n + 1) := by omega
          have hlo : ¬(q0 + 1 ≤ q0 ∧ q0 < q0 + 1 + n) := by omega
          simp [hc1, hhi, hlo]
        · have hne : q0 ≠ q := h0
          by_cases h41 : q0 ∈ fullHdrDataPtrQs
          · have hbf : (decide (q0 ∈ fullHdrDataPtrQs) == false) = false := by
              simp [h41]
            have hcond : ¬(q0 ≠ q ∧ decide (q0 ∈ fullHdrDataPtrQs) = false) := by
              simp [h41]
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, hcond]
            by_cases hin : q0 + 1 ≤ q ∧ q < q0 + 1 + n
            · have hin' : q0 ≤ q ∧ q < q0 + (n + 1) := by omega
              simp [hin, hin']
            · have hin' : ¬(q0 ≤ q ∧ q < q0 + (n + 1)) := by omega
              simp [hin, hin']
          · have hc1 : (decide (q0 ∈ fullHdrDataPtrQs) == false) = true := by simp [h41]
            have hcond : q0 ≠ q ∧ decide (q0 ∈ fullHdrDataPtrQs) = false :=
              ⟨hne, decide_eq_false h41⟩
            simp [hcond]
            by_cases hin : q0 + 1 ≤ q ∧ q < q0 + 1 + n
            · have hin' : q0 ≤ q ∧ q < q0 + (n + 1) := by omega
              simp [hin, hin']
              apply Std.ExtHashMap.ext_getElem?; intro a
              simp only [Std.ExtHashMap.getElem?_union]
              by_cases ha : a ∈ hdrWordMem hdr_addr bs q0
              · have hnotq : a ∉ hdrWordMem hdr_addr bs q :=
                  hdrWordMem_disjoint_word (by omega) (by omega) (by omega) (by omega) hne ha
                rw [Std.ExtHashMap.getElem?_eq_none hnotq]
                cases (hdrWordMem hdr_addr bs q0)[a]? <;>
                  cases (hdrRangeMemExcl hdr_addr bs q (q0 + 1) n false)[a]? <;> rfl
              · rw [Std.ExtHashMap.getElem?_eq_none ha]
                cases (hdrWordMem hdr_addr bs q)[a]? <;>
                  cases (hdrRangeMemExcl hdr_addr bs q (q0 + 1) n false)[a]? <;> rfl
            · have hin' : ¬(q0 ≤ q ∧ q < q0 + (n + 1)) := by omega
              simp [hin, hin']
    have h4 := hgen 4 140 (by decide)
    have hq4_140 : 4 ≤ q ∧ q < 4 + 140 := by omega
    simp [hq4_140] at h4
    exact h4.symm
  exact ⟨hdj, hu, sep_iff.mpr ⟨_, m_rest, hu, hdj, rfl, rfl⟩⟩

public theorem store_hdrRangeMem_false {hdr_addr : BitVec 64} {bs : List UInt8}
    {m_other : Mem 64} {q : Nat} (v : BitVec 64)
    (hbs : bs.length = 1152) (hfit : hdr_addr.toNat + 1152 ≤ 2 ^ 64)
    (hq4 : 4 ≤ q) (hq144 : q < 144) (hq41 : q ∉ fullHdrDataPtrQs)
    (hdj_o : (hdrRangeMem hdr_addr bs 4 140 false).inter m_other = ∅) :
    storeOk ((hdrRangeMem hdr_addr bs 4 140 false).union m_other) i64
      (hdr_addr + BitVec.ofNat 64 (8 * q)) ∧
    storeMem ((hdrRangeMem hdr_addr bs 4 140 false).union m_other) i64
      (hdr_addr + BitVec.ofNat 64 (8 * q)) v =
      (hdrRangeMem hdr_addr (writeU64Slot bs (8 * q) v) 4 140 false).union m_other := by
  obtain ⟨hdj_w, hu_w, hcell_w⟩ := hdrRangeMem_peel_slot hbs hfit hq4 hq144 hq41
  rw [hdrWordMem_eq_cell64 (by omega : 8 * q + 8 ≤ bs.length)] at hcell_w
  have hsep : (cell64 (hdr_addr + BitVec.ofNat 64 (8 * q))
      (BitVec.ofInt 64 (Int.ofBytes ((bs.drop (8 * q)).take 8))) ⋆
      (Eq (hdrRangeMemExcl hdr_addr bs q 4 140 false) ⋆ Eq m_other))
      ((hdrRangeMem hdr_addr bs 4 140 false).union m_other) := by
    have hs1 : (Eq (hdrRangeMem hdr_addr bs 4 140 false) ⋆ Eq m_other)
        ((hdrRangeMem hdr_addr bs 4 140 false).union m_other) :=
      sep_iff.mpr ⟨_, _, rfl, hdj_o, rfl, rfl⟩
    have hs2 := sep_mono (fun _ hm => (hm ▸ hcell_w)) hs1
    exact sep_cast hs2 (by ac_rfl)
  have hst := store_cell64 v hsep
  refine ⟨hst.1, ?_⟩
  let bs' := writeU64Slot bs (8 * q) v
  have hbs' : bs'.length = 1152 := by simp [bs', writeU64Slot, hbs]
  have hw'_eq : hdrWordMem hdr_addr bs' q = (Int.toBytes 8 v.toInt).At
      (hdr_addr + BitVec.ofNat 64 (8 * q)) := by
    dsimp only [hdrWordMem, bs']
    congr 1
    apply List.ext_getElem?
    intro k
    by_cases hk : k < 8
    · rw [List.getElem?_take_of_lt hk, List.getElem?_drop]
      have hhit : (writeU64Slot bs (8 * q) v)[8 * q + k]? = (Int.toBytes 8 v.toInt)[k]? := by
        unfold writeU64Slot
        rw [List.getElem?_eq_getElem (by rw [List.length_mapIdx]; omega), List.getElem_mapIdx]
        have hcond : 8 * q ≤ 8 * q + k ∧ 8 * q + k < 8 * q + 8 := by omega
        simp only [hcond, and_self, ↓reduceIte, show 8 * q + k - 8 * q = k by omega]
        rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hk)]; rfl
      exact hhit
    · rw [List.getElem?_eq_none (by simp only [List.length_take, List.length_drop]; omega),
        List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)]
  have hexcl_eq : hdrRangeMemExcl hdr_addr bs q 4 140 false =
      hdrRangeMemExcl hdr_addr bs' q 4 140 false := by
    refine hdrRangeMemExcl_congr (fun q' hne _ => ?_) 4 140
    apply List.ext_getElem?
    intro k
    by_cases hk : k < 8
    · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
        List.getElem?_drop, List.getElem?_drop]
      unfold bs' writeU64Slot
      by_cases hlt : 8 * q' + k < bs.length
      · rw [List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem (by rw [List.length_mapIdx]; exact hlt), List.getElem_mapIdx]
        have hnc : ¬(8 * q ≤ 8 * q' + k ∧ 8 * q' + k < 8 * q + 8) := by omega
        simp [hnc]
      · rw [List.getElem?_eq_none (by omega),
          List.getElem?_eq_none (by rw [List.length_mapIdx]; omega)]
    · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
        List.getElem?_eq_none (by simp only [List.length_take]; omega)]
  obtain ⟨_, _, hcell_w'⟩ := hdrRangeMem_peel_slot hbs' hfit hq4 hq144 hq41
  have hcell_w'' : (Eq ((Int.toBytes 8 v.toInt).At (hdr_addr + BitVec.ofNat 64 (8 * q))) ⋆
      Eq (hdrRangeMemExcl hdr_addr bs q 4 140 false))
      (hdrRangeMem hdr_addr bs' 4 140 false) := by
    simpa only [hw'_eq, hexcl_eq] using hcell_w'
  have hdj_o' : (hdrRangeMem hdr_addr bs' 4 140 false).inter m_other = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    obtain ⟨q1, k1, hq1_lo, hq1_hi, hc1, hk1, rfl⟩ :=
      (mem_hdrRangeMem_iff hbs' hfit (q0 := 4) (n := 140) (by decide)).mp ha.1
    have h_in1 : hdr_addr + BitVec.ofNat 64 (8 * q1 + k1) ∈
        hdrRangeMem hdr_addr bs 4 140 false :=
      (mem_hdrRangeMem_iff hbs hfit (q0 := 4) (n := 140) (by decide)).mpr
        ⟨q1, k1, hq1_lo, hq1_hi, hc1, hk1, rfl⟩
    have hbot := eq_empty_iff_forall_not_mem.mp hdj_o (hdr_addr + BitVec.ofNat 64 (8 * q1 + k1))
    rw [inter_eq, mem_inter_iff] at hbot
    exact hbot ⟨h_in1, ha.2⟩
  have htarget : (Eq ((Int.toBytes 8 v.toInt).At (hdr_addr + BitVec.ofNat 64 (8 * q))) ⋆
      Eq (hdrRangeMemExcl hdr_addr bs q 4 140 false) ⋆ Eq m_other)
      ((hdrRangeMem hdr_addr bs' 4 140 false).union m_other) := by
    have hs := sep_iff.mpr ⟨_, _, rfl, hdj_o', hcell_w'', rfl⟩
    exact sep_cast hs (by ac_rfl)
  have hsrc : (Eq ((Int.toBytes 8 v.toInt).At (hdr_addr + BitVec.ofNat 64 (8 * q))) ⋆
      Eq (hdrRangeMemExcl hdr_addr bs q 4 140 false) ⋆ Eq m_other)
      (storeMem ((hdrRangeMem hdr_addr bs 4 140 false).union m_other) i64
        (hdr_addr + BitVec.ofNat 64 (8 * q)) v) := by
    have hs := sep_cast hst.2 (by ac_rfl)
    have hcell_eq : cell64 (hdr_addr + BitVec.ofNat 64 (8 * q)) v =
        Eq ((Int.toBytes 8 v.toInt).At (hdr_addr + BitVec.ofNat 64 (8 * q))) := by
      rw [eq_At_cell64]
    exact sep_cast hs (by rw [show q * 8 = 8 * q by omega, ← hcell_eq]; ac_rfl)
  exact sep_eq_uniq3 hsrc htarget

/-! ## 2. `initArenasUpd` Equality Outside `41` `R_DATA` Pointers -/

private def zero41Hdr (hd : FullHdr) : FullHdr :=
  { hd with
    values := 0#64, mark := 0#64, level := 0#64, reason := 0#64, trail := 0#64,
    watch_vec := 0#64, arena := 0#64, watch_stk := 0#64, delayed := 0#64, tmp_lits := 0#64,
    heap := 0#64, pos := 0#64, score := 0#64, phases := 0#64, min_stk := 0#64, min_clr := 0#64,
    trail_pos := 0#64, q_prev := 0#64, q_next := 0#64, q_stamp := 0#64,
    phases_target := 0#64, phases_best := 0#64, wsort := 0#64, shrink_stk := 0#64,
    red_refs := 0#64, glue_used := 0#64, flags := 0#64, lit_mark := 0#64, repr := 0#64,
    sim_sig := 0#64, frame_trail := 0#64, frame_dec := 0#64, work_stk1 := 0#64,
    work_stk2 := 0#64, tarjan_mark := 0#64, tarjan_reach := 0#64, walk_vals := 0#64,
    walk_best := 0#64, extend_stk := 0#64, scratch_buf := 0#64, last_learned := 0#64 }

private theorem fullHdrWords_zero41 (hd : FullHdr) :
    fullHdrWords (zero41Hdr hd) =
      (fullHdrWords hd).mapIdx (fun j w => if decide (j ∈ fullHdrDataPtrQs) then 0#64 else w) := by
  t_kernel_rfl

private theorem initArenasUpd_zero41 (hd : FullHdr) (hdr_addr : BitVec 64) (mx adyn : Nat) :
    initArenasUpd hd hdr_addr mx adyn = initArenasUpd (zero41Hdr hd) hdr_addr mx adyn := by
  dsimp only [initArenasUpd, initPtrsUpd, zero41Hdr]

public theorem wordsToBytes_slice {ws : List (BitVec 64)} {q : Nat} (hq : q < ws.length) :
    ((wordsToBytes ws).drop (8 * q)).take 8 = Int.toBytes 8 ws[q].toInt := by
  induction ws generalizing q with
  | nil => simp at hq
  | cons w ws ih =>
    simp only [wordsToBytes, List.flatMap_cons]
    have hwl : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length _ _
    cases q with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ q =>
      rw [show 8 * (q + 1) = 8 + 8 * q by omega, List.drop_append, hwl,
        List.drop_of_length_le (by rw [hwl]; omega), List.nil_append,
        show 8 + 8 * q - 8 = 8 * q by omega, List.getElem_cons_succ]
      exact ih (by simp only [List.length_cons] at hq; omega)

public theorem bv64_of_toBytes_eq' {x y : BitVec 64}
    (h : Int.toBytes 8 x.toInt = Int.toBytes 8 y.toInt) : x = y := by
  have load_at : ∀ v : BitVec 64,
      loadVal ((Int.toBytes 8 v.toInt).At 0#64) i64 0#64 = some (BitVec.ofInt 64 v.toInt) :=
    fun v => loadVal_toBytes_bits (n := 64) (a := 0#64) (x := v.toInt) (by decide)
      (R := emp) (m := (Int.toBytes 8 v.toInt).At 0#64) (by rw [sep_emp]; rfl)
  have l1 := load_at x; have l2 := load_at y; rw [h, l2, Option.some.injEq] at l1
  have hbv : ∀ z : BitVec 64, BitVec.ofInt 64 z.toInt = z := fun z => by grind
  simpa [hbv] using l1.symm

public theorem initArenasUpd_eq_of_eq_outside_41 {hd₁ hd₂ : FullHdr}
    (hnon41 : ∀ q < 144, q ∉ fullHdrDataPtrQs →
      (hd₁.toBytes.drop (8 * q)).take 8 = (hd₂.toBytes.drop (8 * q)).take 8)
    (hdr_addr : BitVec 64) (mx adyn : Nat) :
    hd₁.delayed_cap = hd₂.delayed_cap ∧ hd₁.extend_cap = hd₂.extend_cap ∧
    initArenasUpd hd₁ hdr_addr mx adyn = initArenasUpd hd₂ hdr_addr mx adyn := by
  have hw_eq : ∀ q < 144, q ∉ fullHdrDataPtrQs →
      (fullHdrWords hd₁)[q]? = (fullHdrWords hd₂)[q]? := by
    intro q hq hnotin
    have hq1 : q < (fullHdrWords hd₁).length := by rw [fullHdrWords_length]; exact hq
    have hq2 : q < (fullHdrWords hd₂).length := by rw [fullHdrWords_length]; exact hq
    have hs := hnon41 q hq hnotin
    rw [fullHdrToBytes_eq_wordsToBytes hd₁, fullHdrToBytes_eq_wordsToBytes hd₂,
      wordsToBytes_slice hq1, wordsToBytes_slice hq2] at hs
    rw [List.getElem?_eq_getElem hq1, List.getElem?_eq_getElem hq2, Option.some.injEq]
    exact bv64_of_toBytes_eq' hs
  have hz_words : fullHdrWords (zero41Hdr hd₁) = fullHdrWords (zero41Hdr hd₂) := by
    rw [fullHdrWords_zero41, fullHdrWords_zero41]
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 144
    · have hj1 : j < (fullHdrWords hd₁).length := by rw [fullHdrWords_length]; exact hj
      have hj2 : j < (fullHdrWords hd₂).length := by rw [fullHdrWords_length]; exact hj
      rw [List.getElem?_eq_getElem (by simp [hj1]), List.getElem?_eq_getElem (by simp [hj2]),
        List.getElem_mapIdx, List.getElem_mapIdx]
      by_cases h41 : j ∈ fullHdrDataPtrQs
      · simp [h41]
      · have he := hw_eq j hj h41
        rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2, Option.some.injEq] at he
        simp [h41, he]
    · rw [List.getElem?_eq_none (by simp [fullHdrWords_length]; omega),
        List.getElem?_eq_none (by simp [fullHdrWords_length]; omega)]
  have hz_eq : zero41Hdr hd₁ = zero41Hdr hd₂ := by
    apply FullHdr.toBytes_inj
    rw [fullHdrToBytes_eq_wordsToBytes, fullHdrToBytes_eq_wordsToBytes, hz_words]
  have hdc : hd₁.delayed_cap = hd₂.delayed_cap := by
    have := congrArg FullHdr.delayed_cap hz_eq
    exact this
  have hec : hd₁.extend_cap = hd₂.extend_cap := by
    have := congrArg FullHdr.extend_cap hz_eq
    exact this
  exact ⟨hdc, hec, by rw [initArenasUpd_zero41 hd₁, initArenasUpd_zero41 hd₂, hz_eq]⟩

/-! ## 3. Lockstep `kissat_init_state_impl` & `same_placement_scalar_eq` -/

public theorem fullEnv_has_init_state_impl :
    fullEnv.Has "kissat_init_state_impl" kissatInitStateImplSpec :=
  Env.Sat.has fullEnv_sat_internal
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      List.mem_cons_self)))))))))
    (by unfold kissatInitStateImplSpec; xfree)

public theorem fnMem_initStateImpl' : Src.Internal.fns[9] ∈ kissatModule.fns :=
  fnInitStateImpl_mem

public theorem fullHdr_of_dimacs_range {hdr_addr : BitVec 64} {d : KissatDimacs}
    {bs : List UInt8} (hbs : bs.length = 1152) (hfit : hdr_addr.toNat + 1152 ≤ 2 ^ 64)
    {m : Mem 64}
    (hm : (Eq (d.At hdr_addr) ⋆ Eq (hdrRangeMem hdr_addr bs 4 140 false) ⋆
      Eq (hdrRangeMem hdr_addr bs 4 140 true)) m) :
    ∃ hd : FullHdr,
      hd.d = d ∧
      (∀ q < 144, q ∉ fullHdrDataPtrQs →
        (hd.toBytes.drop (8 * q)).take 8 =
          if q < 4 then (d.toBytes.drop (8 * q)).take 8 else (bs.drop (8 * q)).take 8) ∧
      Eq (hd.At hdr_addr) m := by
  have hm_u : (Eq (d.At hdr_addr) ⋆
      Eq ((hdrRangeMem hdr_addr bs 4 140 false).union (hdrRangeMem hdr_addr bs 4 140 true))) m := by
    have hm_r : (Eq (d.At hdr_addr) ⋆
        (Eq (hdrRangeMem hdr_addr bs 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs 4 140 true))) m :=
      sep_cast hm (by ac_rfl)
    exact sep_mono_r (fun _ hk => by
      rcases sep_iff.mp hk with ⟨_, _, rfl, _, rfl, rfl⟩; rfl) hm_r
  rw [hdrRangeMem_union hbs hfit (q0 := 4) (n := 140) (by decide)] at hm_u
  have h1120 : ((bs.drop (8 * 4)).take (8 * 140)).length = 1120 :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hreg_32 : region (hdr_addr + 32#64) 1120
      (((bs.drop (8 * 4)).take (8 * 140)).At (hdr_addr + BitVec.ofNat 64 (8 * 4))) :=
    ⟨_, h1120, rfl⟩
  have hm_reg : (Eq (d.At hdr_addr) ⋆ region (hdr_addr + 32#64) 1120) m :=
    sep_mono_r (fun _ h => h ▸ hreg_32) hm_u
  have hreg1152 : region hdr_addr 1152 m := by
    have h1 : (region hdr_addr 32 ⋆ region (hdr_addr + 32#64) 1120) m :=
      sep_mono (fun _ (h : Eq (d.At hdr_addr) _) =>
        (⟨d.toBytes, KissatDimacs.toBytes_length d, h.symm⟩ : region hdr_addr 32 _)) hm_reg
    rwa [← show hdr_addr + BitVec.ofNat 64 32 = hdr_addr + 32#64 from rfl,
      ← region_split (n1 := 32) (n2 := 1120) (by decide)] at h1
  obtain ⟨hd, hhd⟩ := FullHdr.of_region hreg1152
  have hd_len : hd.toBytes.length = 1152 := FullHdr.toBytes_length hd
  have hslice_all : hd.toBytes = d.toBytes ++ (bs.drop 32).take 1120 := by
    have hbytes_m : (d.toBytes ++ (bs.drop 32).take 1120).At hdr_addr = m := by
      have happ := Mem.At_append_sep d.toBytes ((bs.drop 32).take 1120) hdr_addr
        (by rw [KissatDimacs.toBytes_length,
          show (bs.drop 32).take 1120 = (bs.drop (8 * 4)).take (8 * 140) from rfl, h1120]; decide)
      rw [KissatDimacs.toBytes_length] at happ
      exact (congrFun happ m).mpr hm_u
    have hhd_sep : (bytes hdr_addr hd.toBytes ⋆ emp) m := by rw [sep_emp]; exact hhd
    have hrhs_sep : (bytes hdr_addr (d.toBytes ++ (bs.drop 32).take 1120) ⋆ emp) m := by
      rw [sep_emp]; exact hbytes_m
    have hload_hd := loadBytes_sep_At (by rw [hd_len]; omega) hhd_sep
    have hload_rhs := loadBytes_sep_At
      (by simp only [List.length_append, KissatDimacs.toBytes_length, h1120]; omega) hrhs_sep
    rw [hd_len] at hload_hd
    rw [List.length_append, KissatDimacs.toBytes_length, h1120] at hload_rhs
    rw [hload_rhs, Option.some.injEq] at hload_hd
    exact hload_hd.symm
  have hdd : hd.d = d := by
    have hm1 : (Eq (d.toBytes.At hdr_addr) ⋆ region (hdr_addr + 32#64) 1120) m := hm_reg
    have hm2 : (Eq (hd.d.toBytes.At hdr_addr) ⋆
        bytes (hdr_addr + 32#64) (hd.toBytes.drop 32)) m := by
      have hpre := bytes_prefix hdr_addr hd.toBytes 32 (by rw [hd_len]; decide)
        (by rw [hd_len]; decide)
      rw [FullHdr.slice_d hd] at hpre
      change (bytes hdr_addr hd.toBytes) m at hhd
      rwa [hpre] at hhd
    have hl1 := loadBytes_sep_At (by rw [KissatDimacs.toBytes_length]; decide) hm1
    have hl2 := loadBytes_sep_At (by rw [KissatDimacs.toBytes_length]; decide) hm2
    rw [KissatDimacs.toBytes_length] at hl1 hl2
    rw [hl2, Option.some.injEq] at hl1
    have hl0 : Int.toBytes 8 d.mv.toInt = Int.toBytes 8 hd.d.mv.toInt := by
      rw [← KissatDimacs.slice_mv, ← KissatDimacs.slice_mv, hl1]
    have hl1' : Int.toBytes 8 d.nc.toInt = Int.toBytes 8 hd.d.nc.toInt := by
      rw [← KissatDimacs.slice_nc, ← KissatDimacs.slice_nc, hl1]
    have hl2' : Int.toBytes 8 d.cur.toInt = Int.toBytes 8 hd.d.cur.toInt := by
      rw [← KissatDimacs.slice_cur, ← KissatDimacs.slice_cur, hl1]
    have hl3 : Int.toBytes 8 d.val.toInt = Int.toBytes 8 hd.d.val.toInt := by
      rw [← KissatDimacs.slice_val, ← KissatDimacs.slice_val, hl1]
    have emv := bv64_of_toBytes_eq' hl0
    have enc := bv64_of_toBytes_eq' hl1'
    have ecur := bv64_of_toBytes_eq' hl2'
    have eval := bv64_of_toBytes_eq' hl3
    cases h1 : hd.d
    cases h2 : d
    rw [h1] at emv enc ecur eval
    rw [h2] at emv enc ecur eval
    simp only [KissatDimacs.mk.injEq]
    exact ⟨emv.symm, enc.symm, ecur.symm, eval.symm⟩
  refine ⟨hd, hdd, fun q hq _ => ?_, hhd⟩
  rw [hslice_all]
  by_cases hq4 : q < 4
  · simp only [hq4, ↓reduceIte]
    rw [List.drop_append_of_le_length (by rw [KissatDimacs.toBytes_length]; omega),
      List.take_append_of_le_length (by simp [KissatDimacs.toBytes_length]; omega)]
  · simp only [hq4, ↓reduceIte]
    have hge4 : 4 ≤ q := by omega
    apply List.ext_getElem?; intro k
    by_cases hk : k < 8
    · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
        List.getElem?_drop, List.getElem?_drop,
        List.getElem?_append_right (by rw [KissatDimacs.toBytes_length]; omega),
        KissatDimacs.toBytes_length, List.getElem?_take_of_lt (by omega),
        List.getElem?_drop, show 32 + (8 * q + k - 32) = 8 * q + k by omega]
    · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
        List.getElem?_eq_none (by simp only [List.length_take]; omega)]

public theorem canonWorkInit_hdrRangeMem_false
    {inPtr workPtr hdr_addr : BitVec 64} {cnfBytes wInit : List UInt8}
    (_hw3456 : 3456 ≤ wInit.length) :
    let ρ := placementOfBuffers inPtr workPtr cnfBytes.length wInit.length
    let bs1 := (wInit.drop 2304).take 1152
    let bs2 := ((canonWorkInit ρ wInit).drop 2304).take 1152
    hdrRangeMem hdr_addr bs1 4 140 false = hdrRangeMem hdr_addr bs2 4 140 false := by
  intro ρ bs1 bs2
  refine hdrRangeMem_congr 4 140 (fun q hq_lo hq_hi hq_f => ?_)
  apply List.ext_getElem?; intro k
  by_cases hk : k < 8
  · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
      List.getElem?_drop, List.getElem?_drop,
      List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, List.getElem?_drop,
      show 2304 + (8 * q + k) = 2304 + 8 * q + k by omega]
    have hnotin : q ∉ fullHdrDataPtrQs := by
      intro hm; simp [hm] at hq_f
    have hsc : isKissatScalarOff (2304 + 8 * q + k) = true := by
      unfold isKissatScalarOff
      have hlo : 2304 ≤ 2304 + 8 * q + k := by omega
      have hhi : 2304 + 8 * q + k < 3456 := by omega
      have hslot : (2304 + 8 * q + k - 2304) / 8 = q := by omega
      simp only [decide_eq_true hlo, decide_eq_true hhi, Bool.and_self, ↓reduceIte, hslot]
      have hnc : kissatHdrPtrSlots.contains q = false := by
        cases hc : kissatHdrPtrSlots.contains q
        · rfl
        · have hmem := List.contains_iff_mem.mp hc
          have hqs : kissatHdrPtrSlots = 2 :: fullHdrDataPtrQs := by decide
          rw [hqs, List.mem_cons] at hmem
          rcases hmem with h2 | hrest
          · omega
          · exact absurd hrest hnotin
      rw [hnc]; rfl
    exact (canonWorkInit_scalar ρ wInit hsc).symm
  · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
      List.getElem?_eq_none (by simp only [List.length_take]; omega)]

public theorem dimacs_At_cells' (d : KissatDimacs) (p : BitVec 64) :
    Eq (d.At p) = (cell64 p d.mv ⋆ cell64 (p + 8#64) d.nc ⋆
      cell64 (p + 16#64) d.cur ⋆ cell64 (p + 24#64) d.val) := by
  have h0 : d.toBytes = Int.toBytes 8 d.mv.toInt ++ Int.toBytes 8 d.nc.toInt ++
      Int.toBytes 8 d.cur.toInt ++ Int.toBytes 8 d.val.toInt := by
    simp only [KissatDimacs.toBytes, List.append_assoc]
  change Eq (d.toBytes.At p) = _
  rw [h0]
  rw [Mem.At_append_sep _ _ p (by simp [Int.toBytes_length]),
    Mem.At_append_sep _ _ p (by simp [Int.toBytes_length]),
    Mem.At_append_sep _ _ p (by simp [Int.toBytes_length])]
  simp only [List.length_append, Int.toBytes_length]
  rw [show p + BitVec.ofNat 64 (8 + 8) = p + 16#64 from rfl,
    show p + BitVec.ofNat 64 (8 + 8 + 8) = p + 24#64 from rfl]
  simp only [eq_At_cell64]

private theorem empty_union' (m : Mem 64) : (∅ : Mem 64).union m = m := by
  apply Std.ExtHashMap.ext_getElem?; intro a
  simp [union_eq, Std.ExtHashMap.getElem?_union]

public theorem eval_pure_call {fn : Fn} (_hfn : fn ∈ kissatModule.fns)
    {args : Tup Val fn.as} {r : Tup Val fn.rs} {m : Mem 64} {f : Nat}
    (hrun : interpFn kissatModule f fn args ∅ = .ok r ∅) :
    ∃ f', interpFn kissatModule f' fn args m = .ok r m := by
  have hdj : (∅ : Mem 64).inter m = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro a ha; rw [inter_eq, mem_inter_iff] at ha; exact absurd ha.1 (by simp)
  obtain ⟨_, h⟩ := interpFlat_frame hdj hrun
  rw [empty_union'] at h
  exact ⟨f, h⟩

public theorem sep_unfold_initTail
    {inPtr hdr_addr : BitVec 64} {cnfBytes bs tail : List UInt8}
    (hbs : bs.length = 1152) (hfit_c : inPtr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_h : hdr_addr.toNat + (bs.length + tail.length) < 2 ^ 64)
    (hdj : DisjointBytes inPtr cnfBytes.length hdr_addr (bs.length + tail.length)) :
    ∃ d : KissatDimacs,
      (Eq (d.At hdr_addr) = Eq ((bs.take 32).At hdr_addr)) ∧
      (bytes inPtr cnfBytes ⋆ Eq (d.At hdr_addr) ⋆ Eq (hdrRangeMem hdr_addr bs 4 140 false) ⋆
        Eq (hdrRangeMem hdr_addr bs 4 140 true) ⋆ Eq (tail.At (hdr_addr + 1152#64)))
        ((cnfBytes.At inPtr).union ((bs ++ tail).At hdr_addr)) := by
  have hbt_len : (bs ++ tail).length = bs.length + tail.length := List.length_append
  have hdj_cd : (cnfBytes.At inPtr).inter ((bs ++ tail).At hdr_addr) = ∅ :=
    bytes_At_inter_empty hfit_c (by rw [hbt_len]; exact hfit_h) (hbt_len ▸ hdj)
  have hm_base : (bytes inPtr cnfBytes ⋆ Eq ((bs ++ tail).At hdr_addr))
      ((cnfBytes.At inPtr).union ((bs ++ tail).At hdr_addr)) :=
    sep_iff.mpr ⟨_, _, rfl, hdj_cd, rfl, rfl⟩
  have hbt_eq : Eq ((bs ++ tail).At hdr_addr) =
      (Eq (bs.At hdr_addr) ⋆ Eq (tail.At (hdr_addr + 1152#64))) := by
    rw [Mem.At_append_sep _ _ _ (by rw [hbs]; omega), hbs]
  have hbs_split : bs = bs.take 32 ++ (bs.drop 32).take 1120 := by
    have h1 := List.take_append_drop 32 bs
    rw [show bs.drop 32 = (bs.drop 32).take 1120 from
      (List.take_of_length_le (by simp only [List.length_drop]; omega)).symm] at h1
    exact h1.symm
  have h32_len : (bs.take 32).length = 32 := List.length_take_of_le (by omega)
  have h1120_len : ((bs.drop 32).take 1120).length = 1120 :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hbs_eq : Eq (bs.At hdr_addr) =
      (Eq ((bs.take 32).At hdr_addr) ⋆
        Eq (((bs.drop (8 * 4)).take (8 * 140)).At (hdr_addr + BitVec.ofNat 64 (8 * 4)))) := by
    have hsp : Eq (bs.At hdr_addr) = Eq ((bs.take 32 ++ (bs.drop 32).take 1120).At hdr_addr) := by
      rw [← hbs_split]
    rw [hsp, Mem.At_append_sep _ _ _ (by rw [h32_len, h1120_len]; decide), h32_len]
  obtain ⟨d, hd_eq⟩ := KissatDimacs.of_region
    (⟨bs.take 32, h32_len, rfl⟩ : region hdr_addr 32 ((bs.take 32).At hdr_addr))
  have hd_eq' : Eq (d.At hdr_addr) = Eq ((bs.take 32).At hdr_addr) := by
    change Eq (d.toBytes.At hdr_addr) = Eq ((bs.take 32).At hdr_addr)
    rw [← hd_eq]
  have hrng : Eq (((bs.drop (8 * 4)).take (8 * 140)).At (hdr_addr + BitVec.ofNat 64 (8 * 4))) =
      (Eq (hdrRangeMem hdr_addr bs 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs 4 140 true)) := by
    rw [← hdrRangeMem_union hbs (by omega) (q0 := 4) (n := 140) (by decide)]
    funext m'; apply propext; constructor
    · rintro rfl
      exact sep_iff.mpr ⟨_, _, rfl, hdrRangeMem_inter_empty hbs (by omega) (by decide), rfl, rfl⟩
    · intro hs; rcases sep_iff.mp hs with ⟨_, _, rfl, _, rfl, rfl⟩; rfl
  rw [hbt_eq, hbs_eq, ← hd_eq', hrng] at hm_base
  exact ⟨d, hd_eq', sep_cast hm_base (by ac_rfl)⟩

public theorem pack_pair_mem {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) :
    ∃ (ma mb : Mem 64), (Eq ma ⋆ Eq mb) m ∧ (A ⋆ B) ma ∧ (C ⋆ D ⋆ E) mb := by
  have hs : ((A ⋆ B) ⋆ (C ⋆ D ⋆ E)) m := sep_cast h (by ac_rfl)
  rcases sep_iff.mp hs with ⟨ma, mb, hu, hd, hma, hmb⟩
  exact ⟨ma, mb, sep_iff.mpr ⟨_, _, hu, hd, rfl, rfl⟩, hma, hmb⟩

public theorem unpack_pair_mem {A B C D E : Mem 64 → Prop} {ma mb : Mem 64}
    (hma : (A ⋆ B) ma) (hmb : (C ⋆ D ⋆ E) mb) (hdj : ma.inter mb = ∅) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E) (ma.union mb) :=
  sep_cast (sep_iff.mpr ⟨ma, mb, rfl, hdj, hma, hmb⟩) (by ac_rfl)

public theorem sep_dimacs_to_mv {C A C1 C2 C3 C4 R1 R2 R3 : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ A ⋆ R1 ⋆ R2 ⋆ R3) m) (heq : A = (C1 ⋆ C2 ⋆ C3 ⋆ C4)) :
    (C1 ⋆ (C2 ⋆ (C3 ⋆ C4 ⋆ C ⋆ R1 ⋆ R2 ⋆ R3))) m := by
  rw [heq] at h; exact sep_cast h (by ac_rfl)

public theorem sep_mv_to_nc {C1 C2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C1 ⋆ (C2 ⋆ R)) m) : (C2 ⋆ (C1 ⋆ R)) m := sep_cast h (by ac_rfl)

public theorem initStateImpl_lockstep_fail
    {inPtr cnf_end hdr_addr avail fuel f0 : BitVec 64}
    {mv nc : Nat} {cnfBytes bs1 bs_t tail : List UInt8}
    {d' : KissatDimacs} {m_cd m_ph1 m_r : Mem 64} {f_p f_f0 : Nat}
    (hnc_lt : nc < dimacsBound)
    (hdmv : d'.mv = BitVec.ofNat 64 mv) (hdnc : d'.nc = BitVec.ofNat 64 nc)
    (hf0_nat : f0.toNat = Spec.Internal.fullFixedBytes mv)
    (hfail : avail.toNat < Spec.Internal.fullFixedBytes mv + nc * 40 + 136)
    (hrun_f0 : interpFn kissatModule f_f0 Src.Internal.fns[2] (BitVec.ofNat 64 mv, ()) ∅ =
      .ok (f0, ()) ∅)
    (hm_ph_sep : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr)) m_ph1)
    (hm_r : (Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆
      Eq (hdrRangeMem hdr_addr bs_t 4 140 true) ⋆ Eq (tail.At (hdr_addr + 1152#64))) m_r)
    (hdj_m : m_ph1.inter m_r = ∅)
    (hph_run : interpFn kissatModule f_p Src.Dimacs.fns[5] (inPtr, cnf_end, hdr_addr, ())
      (m_cd.union m_r) = .ok (true, ()) (m_ph1.union m_r)) :
    ∃ f_is, interpFn kissatModule f_is fnInitStateImpl
      (inPtr, cnf_end, hdr_addr, avail, fuel, ()) (m_cd.union m_r) =
      .ok (false, ()) (m_ph1.union m_r) := by
  have hsep : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
      Eq (hdrRangeMem hdr_addr bs1 4 140 false) ⋆
      Eq (hdrRangeMem hdr_addr bs_t 4 140 true) ⋆
      Eq (tail.At (hdr_addr + 1152#64))) (m_ph1.union m_r) :=
    unpack_pair_mem hm_ph_sep hm_r hdj_m
  have hm_d_cells := sep_dimacs_to_mv hsep (dimacs_At_cells' d' hdr_addr)
  have hld_mv : loadVal (m_ph1.union m_r) i64 hdr_addr = some (BitVec.ofNat 64 mv) := by
    rw [← hdmv]; exact loadVal_cell (by decide : i64.bytes ≤ 2 ^ 64) hm_d_cells
  have hm_nc_cells := sep_mv_to_nc hm_d_cells
  have hld_nc : loadVal (m_ph1.union m_r) i64 (hdr_addr + 8#64) =
      some (BitVec.ofNat 64 nc) := by
    rw [← hdnc]; exact loadVal_cell (by decide : i64.bytes ≤ 2 ^ 64) hm_nc_cells
  obtain ⟨f_fb, hrun_fb⟩ := eval_pure_call fnMem_fixedBytes (m := m_ph1.union m_r) hrun_f0
  have hwp : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Internal.kissat_init_state_impl_body
      (inPtr, cnf_end, hdr_addr, avail, fuel, ()) (m_cd.union m_r)
      (fun r m' => r = (false, ()) ∧ m' = m_ph1.union m_r) (fun _ _ _ _ => False) := by
    unfold Func.wp Src.Internal.kissat_init_state_impl_body
    c0_hstraight
    refine ⟨_, _, runEnv_call_intro
      (P := fun r m' => r = (true, ()) ∧ m' = m_ph1.union m_r)
      fnMem_parseHeader hph_run ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨rfl, rfl⟩
    c0_hstraight
    refine jnz_true rfl ?_
    refine ⟨BitVec.ofNat 64 mv, hld_mv, ?_⟩
    c0_hstraight
    refine ⟨BitVec.ofNat 64 nc, hld_nc, ?_⟩
    c0_hstraight
    refine ⟨_, _, runEnv_call_intro
      (P := fun r m' => r = (f0, ()) ∧ m' = m_ph1.union m_r)
      fnMem_fixedBytes hrun_fb ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨rfl, rfl⟩
    c0_hstraight
    by_cases hlt1 : avail.toNat < Spec.Internal.fullFixedBytes mv
    · refine jnz_true (by
        dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hf0_nat]; exact hlt1)
        (by c0_hstraight; exact ⟨rfl, rfl⟩)
    · have hf1 : avail.ult f0 = false := by
        dsimp only [BitVec.ult]; rw [decide_eq_false_iff_not, hf0_nat]; exact hlt1
      have hf2 : (avail - f0).ult (BitVec.ofNat 64 nc * 40#64 + 136#64) = true := by
        dsimp only [BitVec.ult]; rw [decide_eq_true_eq]
        have hnc_lt' : nc < 268435456 := by unfold dimacsBound at hnc_lt; exact hnc_lt
        have hf0_le : Spec.Internal.fullFixedBytes mv ≤ avail.toNat := by omega
        have : (avail - f0).toNat = avail.toNat - Spec.Internal.fullFixedBytes mv := by grind
        have : (BitVec.ofNat 64 nc * 40#64 + 136#64).toNat = nc * 40 + 136 := by grind
        omega
      refine jnz_false hf1 ?_
      c0_hstraight
      refine jnz_true hf2 (by c0_hstraight; exact ⟨rfl, rfl⟩)
  obtain ⟨f_is, r_out, m_out, hrun_out, hok_out⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnMem_initStateImpl' hwp
  rw [hok_out.1, hok_out.2] at hrun_out
  exact ⟨f_is, hrun_out⟩

public theorem wp_group_join_elim {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {b : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : wp Γ Q X (.group (sig := [ts]) (fun _ => Blocks.cons b .nil) entry) m) :
    wp Γ Q X (entry (fun xs md => wp Γ Q X (b xs) md, ())) m :=
  h (fun xs md => wp Γ Q X (b xs) md, ()) ⟨fun _ _ hw => hw, trivial⟩

public theorem store_hdr_false_step {hdr_addr v : BitVec 64} {q : Nat}
    {C D T1 T2 : Mem 64 → Prop} {bs_f : List UInt8} {m : Mem 64}
    (hbs_f : bs_f.length = 1152) (hfit : hdr_addr.toNat + 1152 ≤ 2 ^ 64)
    (hq4 : 4 ≤ q) (hq144 : q < 144) (hq41 : q ∉ fullHdrDataPtrQs)
    (h : (C ⋆ D ⋆ Eq (hdrRangeMem hdr_addr bs_f 4 140 false) ⋆ T1 ⋆ T2) m) :
    storeOk m i64 (hdr_addr + BitVec.ofNat 64 (8 * q)) ∧
    (C ⋆ D ⋆ Eq (hdrRangeMem hdr_addr (writeU64Slot bs_f (8 * q) v) 4 140 false) ⋆ T1 ⋆ T2)
      (storeMem m i64 (hdr_addr + BitVec.ofNat 64 (8 * q)) v) := by
  have hs : (Eq (hdrRangeMem hdr_addr bs_f 4 140 false) ⋆ (C ⋆ D ⋆ T1 ⋆ T2)) m :=
    sep_cast h (by ac_rfl)
  obtain ⟨m_f, m_o, hm_eq, hdj, rfl, hm_o⟩ := sep_iff.mp hs
  subst hm_eq
  obtain ⟨hok, hmem⟩ := store_hdrRangeMem_false v hbs_f hfit hq4 hq144 hq41 hdj
  refine ⟨hok, ?_⟩
  rw [hmem]
  have hs' : (Eq (hdrRangeMem hdr_addr (writeU64Slot bs_f (8 * q) v) 4 140 false) ⋆
      (C ⋆ D ⋆ T1 ⋆ T2))
      ((hdrRangeMem hdr_addr (writeU64Slot bs_f (8 * q) v) 4 140 false).union m_o) := by
    refine sep_iff.mpr ⟨_, m_o, rfl, ?_, rfl, hm_o⟩
    rw [eq_empty_iff_forall_not_mem]
    intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    have hbs' : (writeU64Slot bs_f (8 * q) v).length = 1152 := by simp [writeU64Slot, hbs_f]
    obtain ⟨q1, k1, hq1_lo, hq1_hi, hc1, hk1, rfl⟩ :=
      (mem_hdrRangeMem_iff hbs' hfit (q0 := 4) (n := 140) (by decide)).mp ha.1
    have h_in1 : hdr_addr + BitVec.ofNat 64 (8 * q1 + k1) ∈
        hdrRangeMem hdr_addr bs_f 4 140 false :=
      (mem_hdrRangeMem_iff hbs_f hfit (q0 := 4) (n := 140) (by decide)).mpr
        ⟨q1, k1, hq1_lo, hq1_hi, hc1, hk1, rfl⟩
    have hbot := eq_empty_iff_forall_not_mem.mp hdj (hdr_addr + BitVec.ofNat 64 (8 * q1 + k1))
    rw [inter_eq, mem_inter_iff] at hbot
    exact hbot ⟨h_in1, ha.2⟩
  exact sep_cast hs' (by ac_rfl)

public theorem sep_pack_hdr_tail {C D F T Tl : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ D ⋆ F ⋆ T ⋆ Tl) m) : ((D ⋆ F ⋆ T) ⋆ (C ⋆ Tl)) m := sep_ac h

private theorem hdrRangeMem_writeU64Slot_true {hdr_addr v : BitVec 64} {q₀ : Nat}
    {bs : List UInt8} (hq41 : q₀ ∉ fullHdrDataPtrQs) :
    hdrRangeMem hdr_addr bs 4 140 true =
      hdrRangeMem hdr_addr (writeU64Slot bs (8 * q₀) v) 4 140 true := by
  refine hdrRangeMem_congr 4 140 (fun q _ _ hbt => ?_)
  have hmem41 : q ∈ fullHdrDataPtrQs := by simpa using hbt
  have hne : q ≠ q₀ := fun heq => hq41 (heq ▸ hmem41)
  apply List.ext_getElem?; intro k
  by_cases hk : k < 8
  · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
      List.getElem?_drop, List.getElem?_drop]
    unfold writeU64Slot
    by_cases hlt : 8 * q + k < bs.length
    · rw [List.getElem?_eq_getElem hlt,
        List.getElem?_eq_getElem (by rw [List.length_mapIdx]; exact hlt), List.getElem_mapIdx]
      have hnc : ¬(8 * q₀ ≤ 8 * q + k ∧ 8 * q + k < 8 * q₀ + 8) := by omega
      simp [hnc]
    · rw [List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by rw [List.length_mapIdx]; omega)]
  · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
      List.getElem?_eq_none (by simp only [List.length_take]; omega)]

end LeanQbe.T.Examples.Kissat.DetReloc
