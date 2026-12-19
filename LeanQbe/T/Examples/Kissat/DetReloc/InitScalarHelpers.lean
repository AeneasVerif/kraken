/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.PlacementBridge
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Det.BoundaryTactics
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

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

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Det.BoundaryKit LeanQbe.T.ProofUtil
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

private theorem mem_union_iff (m₁ m₂ : Mem 64) (a : BitVec 64) :
    a ∈ m₁.union m₂ ↔ a ∈ m₁ ∨ a ∈ m₂ := by
  simp only [union_eq, Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.getElem?_union]
  cases m₁[a]? <;> cases m₂[a]? <;> simp

private theorem mem_union_assoc (a b c : Mem 64) : (a.union b).union c = a.union (b.union c) := by
  apply Std.ExtHashMap.ext_getElem?; intro x
  simp only [union_eq, Std.ExtHashMap.getElem?_union]
  cases a[x]? <;> cases b[x]? <;> cases c[x]? <;> rfl

private theorem mem_union_comm_of_disj {a b : Mem 64} (h : ∀ x, x ∈ a → x ∉ b) :
    a.union b = b.union a := by
  apply Std.ExtHashMap.ext_getElem?; intro x
  simp only [union_eq, Std.ExtHashMap.getElem?_union]
  by_cases hx : x ∈ a
  · rw [Std.ExtHashMap.getElem?_eq_none (h x hx)]; cases a[x]? <;> rfl
  · rw [Std.ExtHashMap.getElem?_eq_none hx]; cases b[x]? <;> rfl

private theorem drop_take_len {α : Type} {bs : List α} {off n : Nat} (h : off + n ≤ bs.length) :
    ((bs.drop off).take n).length = n :=
  List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h)

private theorem take8_ge_none {bs : List UInt8} {k : Nat} (hk : ¬k < 8) :
    (bs.take 8)[k]? = none :=
  List.getElem?_eq_none (Nat.le_trans (List.length_take_le 8 bs) (Nat.le_of_not_lt hk))

private theorem q0_lt_of_succ {q0 n m : Nat} (h : q0 + (n + 1) ≤ m) : q0 < m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.zero_lt_succ n) q0) h

private theorem mul8_add8_le {q n : Nat} (h : q < n) : 8 * q + 8 ≤ 8 * n :=
  Nat.mul_le_mul_left 8 h

private theorem mul8_add8_le_1152 {q : Nat} (h : q < 144) : 8 * q + 8 ≤ 1152 :=
  Nat.mul_le_mul_left 8 h

private theorem mem_succ_range_iff {q0 n q : Nat} (hne : q0 ≠ q) :
    (q0 + 1 ≤ q ∧ q < q0 + 1 + n) ↔ (q0 ≤ q ∧ q < q0 + (n + 1)) :=
  ⟨fun ⟨h1, h2⟩ => ⟨Nat.le_of_succ_le h1, Nat.add_right_comm q0 1 n ▸ h2⟩,
   fun ⟨h1, h2⟩ => ⟨Nat.lt_of_le_of_ne h1 hne, (Nat.add_right_comm q0 1 n).symm ▸ h2⟩⟩

private theorem hdrSlot_inj {hdr_addr : BitVec 64} {q1 q2 k1 k2 : Nat}
    (hq1 : 8 * q1 + 8 ≤ 1152) (hq2 : 8 * q2 + 8 ≤ 1152) (hk1 : k1 < 8) (hk2 : k2 < 8)
    (heq : hdr_addr + BitVec.ofNat 64 (8 * q1 + k1) =
      hdr_addr + BitVec.ofNat 64 (8 * q2 + k2)) : q1 = q2 := by
  have hbv : BitVec.ofNat 64 (8 * q1 + k1) = BitVec.ofNat 64 (8 * q2 + k2) := by
    simpa only [BitVec.add_comm hdr_addr, BitVec.add_sub_cancel] using congrArg (· - hdr_addr) heq
  have hlt1 : 8 * q1 + k1 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk1 _) (Nat.le_trans hq1 (by decide))
  have hlt2 : 8 * q2 + k2 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk2 _) (Nat.le_trans hq2 (by decide))
  have hnat := congrArg BitVec.toNat hbv
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hnat
  have hdiv := congrArg (· / 8) hnat
  rw [Nat.mul_add_div (by decide), Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt hk1, Nat.div_eq_of_lt hk2, Nat.add_zero, Nat.add_zero] at hdiv
  exact hdiv

private theorem slot_disj {q1 q2 k : Nat} (hne : q1 ≠ q2) (hk : k < 8) :
    ¬(8 * q1 ≤ 8 * q2 + k ∧ 8 * q2 + k < 8 * q1 + 8) := by
  rintro ⟨hlo, hhi⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.not_lt.mpr
      (Nat.le_trans (Nat.mul_le_mul_left 8 hlt) (Nat.le_add_right _ k)) hhi
  · exact Nat.not_lt.mpr hlo
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.mul_le_mul_left 8 hgt))

private theorem writeU64Slot_slice_self' {bs : List UInt8} {q : Nat} (v : BitVec 64)
    (hq : 8 * q + 8 ≤ bs.length) :
    ((writeU64Slot bs (8 * q) v).drop (8 * q)).take 8 = Int.toBytes 8 v.toInt := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < 8
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop]
    dsimp only [writeU64Slot]
    have hlt : 8 * q + k < (bs.mapIdx fun i b =>
        if 8 * q ≤ i ∧ i < 8 * q + 8 then (Int.toBytes 8 v.toInt)[i - 8 * q]?.getD b
        else b).length := by
      rw [List.length_mapIdx]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hq
    rw [List.getElem?_eq_getElem hlt, List.getElem_mapIdx]
    have hc : 8 * q ≤ 8 * q + k ∧ 8 * q + k < 8 * q + 8 :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩
    simp only [hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hk)]; rfl
  · rw [take8_ge_none hk,
      List.getElem?_eq_none (by rw [Int.toBytes_length]; exact Nat.le_of_not_lt hk)]

private theorem writeU64Slot_slice_neq' {bs : List UInt8} {q₀ q : Nat} (v : BitVec 64)
    (hne : q₀ ≠ q) :
    ((writeU64Slot bs (8 * q₀) v).drop (8 * q)).take 8 = (bs.drop (8 * q)).take 8 := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < 8
  · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
      List.getElem?_drop, List.getElem?_drop]
    dsimp only [writeU64Slot]
    by_cases hlt : 8 * q + k < bs.length
    · rw [List.getElem?_eq_getElem (by rw [List.length_mapIdx]; exact hlt),
        List.getElem?_eq_getElem hlt, List.getElem_mapIdx]
      simp only [slot_disj hne hk, ↓reduceIte]
    · rw [List.getElem?_eq_none (by rw [List.length_mapIdx]; exact Nat.le_of_not_lt hlt),
        List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
  · rw [take8_ge_none hk, take8_ge_none hk]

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

private def hdrPredMem (hdr_addr : BitVec 64) (bs : List UInt8) (P : Nat → Bool) (q0 : Nat) :
    Nat → Mem 64
  | 0 => ∅
  | n + 1 =>
    let rest := hdrPredMem hdr_addr bs P (q0 + 1) n
    if P q0 then (hdrWordMem hdr_addr bs q0).union rest else rest

private theorem hdrRangeMem_eq_pred (hdr_addr : BitVec 64) (bs : List UInt8) (keep41 : Bool) :
    ∀ q0 n : Nat, hdrRangeMem hdr_addr bs q0 n keep41 =
      hdrPredMem hdr_addr bs (fun q => decide (q ∈ fullHdrDataPtrQs) == keep41) q0 n
  | _, 0 => rfl
  | q0, n + 1 => by
    dsimp only [hdrRangeMem, hdrPredMem]
    rw [hdrRangeMem_eq_pred hdr_addr bs keep41 (q0 + 1) n]

private theorem mem_hdrWordMem_iff {hdr_addr a : BitVec 64} {bs : List UInt8} {q : Nat}
    (hq : 8 * q + 8 ≤ bs.length) :
    a ∈ hdrWordMem hdr_addr bs q ↔
      ∃ k, k < 8 ∧ a = hdr_addr + BitVec.ofNat 64 (8 * q + k) := by
  dsimp only [hdrWordMem]; rw [mem_At_iff, drop_take_len hq]
  exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.trans (by rw [BitVec.add_assoc, ← BitVec.ofNat_add])⟩,
         fun ⟨k, hk, h⟩ => ⟨k, hk, h.trans (by rw [BitVec.ofNat_add, BitVec.add_assoc])⟩⟩

private theorem hdrWordMem_disjoint_word {hdr_addr a : BitVec 64} {bs₁ bs₂ : List UInt8}
    {q1 q2 : Nat} (hbs1 : bs₁.length = 1152) (hbs2 : bs₂.length = 1152)
    (hq1 : q1 < 144) (hq2 : q2 < 144) (hne : q1 ≠ q2)
    (h1 : a ∈ hdrWordMem hdr_addr bs₁ q1) :
    a ∉ hdrWordMem hdr_addr bs₂ q2 := by
  intro h2
  obtain ⟨k1, hk1, rfl⟩ := (mem_hdrWordMem_iff (hbs1 ▸ mul8_add8_le hq1)).mp h1
  obtain ⟨k2, hk2, heq⟩ := (mem_hdrWordMem_iff (hbs2 ▸ mul8_add8_le hq2)).mp h2
  exact hne (hdrSlot_inj (mul8_add8_le hq1) (mul8_add8_le hq2) hk1 hk2 heq)

private theorem mem_hdrPredMem_iff {hdr_addr a : BitVec 64} {bs : List UInt8} {P : Nat → Bool}
    (hbs : bs.length = 1152) :
    ∀ {q0 n : Nat}, q0 + n ≤ 144 →
      (a ∈ hdrPredMem hdr_addr bs P q0 n ↔
        ∃ q k, q0 ≤ q ∧ q < q0 + n ∧ P q = true ∧ k < 8 ∧
          a = hdr_addr + BitVec.ofNat 64 (8 * q + k))
  | _, 0, _ => by
    simp only [hdrPredMem, Nat.add_zero]
    exact ⟨fun h => absurd h (by simp), fun ⟨_, _, h1, h2, _⟩ => absurd h2 (Nat.not_lt.mpr h1)⟩
  | q0, n + 1, hqn => by
    have ih := mem_hdrPredMem_iff (hdr_addr := hdr_addr) (a := a) (P := P) hbs (q0 := q0 + 1)
      (n := n) (Nat.add_right_comm q0 1 n ▸ hqn)
    dsimp only [hdrPredMem]
    by_cases hP : P q0 = true
    · simp only [hP, ↓reduceIte]
      rw [mem_union_iff, mem_hdrWordMem_iff (hbs ▸ mul8_add8_le_1152 (q0_lt_of_succ hqn)), ih]
      constructor
      · rintro (⟨k, hk, he⟩ | ⟨q, k, h1, h2, hp, hk, he⟩)
        · exact ⟨q0, k, Nat.le_refl _, Nat.add_lt_add_left (Nat.zero_lt_succ n) q0, hP, hk, he⟩
        · exact ⟨q, k, Nat.le_of_succ_le h1, Nat.add_right_comm q0 1 n ▸ h2, hp, hk, he⟩
      · rintro ⟨q, k, h1, h2, hp, hk, he⟩
        by_cases hq : q = q0
        · subst hq; exact .inl ⟨k, hk, he⟩
        · exact .inr ⟨q, k, Nat.lt_of_le_of_ne h1 (Ne.symm hq),
            (Nat.add_right_comm q0 1 n).symm ▸ h2, hp, hk, he⟩
    · simp only [hP, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨q, k, h1, h2, hp, hk, he⟩
        exact ⟨q, k, Nat.le_of_succ_le h1, Nat.add_right_comm q0 1 n ▸ h2, hp, hk, he⟩
      · rintro ⟨q, k, h1, h2, hp, hk, he⟩
        by_cases hq : q = q0
        · subst hq; exact absurd hp hP
        · exact ⟨q, k, Nat.lt_of_le_of_ne h1 (Ne.symm hq),
            (Nat.add_right_comm q0 1 n).symm ▸ h2, hp, hk, he⟩

public theorem mem_hdrRangeMem_iff {hdr_addr a : BitVec 64} {bs : List UInt8}
    (hbs : bs.length = 1152) (hfit : hdr_addr.toNat + 1152 ≤ 2 ^ 64) :
    ∀ {q0 n : Nat} {keep41 : Bool}, q0 + n ≤ 144 →
      (a ∈ hdrRangeMem hdr_addr bs q0 n keep41 ↔
        ∃ q k, q0 ≤ q ∧ q < q0 + n ∧ decide (q ∈ fullHdrDataPtrQs) = keep41 ∧ k < 8 ∧
          a = hdr_addr + BitVec.ofNat 64 (8 * q + k)) := by
  intro q0 n keep41 hqn; have _ := hfit
  rw [hdrRangeMem_eq_pred, mem_hdrPredMem_iff hbs hqn]; simp only [beq_iff_eq]

private theorem hdrRangeMem_inter_empty {hdr_addr : BitVec 64} {bs : List UInt8}
    (hbs : bs.length = 1152) (hfit : hdr_addr.toNat + 1152 ≤ 2 ^ 64)
    {q0 n : Nat} (hqn : q0 + n ≤ 144) :
    (hdrRangeMem hdr_addr bs q0 n false).inter (hdrRangeMem hdr_addr bs q0 n true) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a ha
  rw [inter_eq, mem_inter_iff] at ha
  obtain ⟨q1, k1, _, h1hi, hc1, hk1, rfl⟩ := (mem_hdrRangeMem_iff hbs hfit hqn).mp ha.1
  obtain ⟨q2, k2, _, h2hi, hc2, hk2, heq⟩ := (mem_hdrRangeMem_iff hbs hfit hqn).mp ha.2
  have hqeq : q1 = q2 := hdrSlot_inj (mul8_add8_le (Nat.lt_of_lt_of_le h1hi hqn))
    (mul8_add8_le (Nat.lt_of_lt_of_le h2hi hqn)) hk1 hk2 heq
  subst hqeq; rw [hc1] at hc2; cases hc2

private theorem hdrRangeMem_inter_preserve {hdr_addr : BitVec 64} {bs bs' : List UInt8}
    {m_other : Mem 64} (hbs : bs.length = 1152) (hbs' : bs'.length = 1152)
    (hfit : hdr_addr.toNat + 1152 ≤ 2 ^ 64)
    (hdj : (hdrRangeMem hdr_addr bs 4 140 false).inter m_other = ∅) :
    (hdrRangeMem hdr_addr bs' 4 140 false).inter m_other = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a ha
  rw [inter_eq, mem_inter_iff] at ha
  obtain ⟨q1, k1, hq1_lo, hq1_hi, hc1, hk1, rfl⟩ :=
    (mem_hdrRangeMem_iff hbs' hfit (q0 := 4) (n := 140) (by decide)).mp ha.1
  have h_in1 := (mem_hdrRangeMem_iff hbs hfit (q0 := 4) (n := 140) (by decide)).mpr
    ⟨q1, k1, hq1_lo, hq1_hi, hc1, hk1, rfl⟩
  have hbot := eq_empty_iff_forall_not_mem.mp hdj (hdr_addr + BitVec.ofNat 64 (8 * q1 + k1))
  rw [inter_eq, mem_inter_iff] at hbot; exact hbot ⟨h_in1, ha.2⟩

private theorem hdrRangeMem_union {hdr_addr : BitVec 64} {bs : List UInt8}
    (hbs : bs.length = 1152) (hfit : hdr_addr.toNat + 1152 ≤ 2 ^ 64) :
    ∀ {q0 n : Nat}, q0 + n ≤ 144 →
      (hdrRangeMem hdr_addr bs q0 n false).union (hdrRangeMem hdr_addr bs q0 n true) =
        ((bs.drop (8 * q0)).take (8 * n)).At (hdr_addr + BitVec.ofNat 64 (8 * q0))
  | q0, 0, _ => by
    simp only [hdrRangeMem, Nat.mul_zero, List.take_zero, list_At_nil_eq_empty]
    apply Std.ExtHashMap.ext_getElem?; intro a; simp [union_eq]
  | q0, n + 1, hqn => by
    have hqn' : q0 + 1 + n ≤ 144 := Nat.add_right_comm q0 1 n ▸ hqn
    have hq0 : q0 < 144 := q0_lt_of_succ hqn
    have ih := hdrRangeMem_union hbs hfit (q0 := q0 + 1) (n := n) hqn'
    have hsplit : (bs.drop (8 * q0)).take (8 * (n + 1)) =
        (bs.drop (8 * q0)).take 8 ++ (bs.drop (8 * (q0 + 1))).take (8 * n) := by
      have hsl := List.take_add (l := bs.drop (8 * q0)) (i := 8) (j := 8 * n)
      rw [Nat.add_comm 8 (8 * n), List.drop_drop] at hsl; exact hsl
    have hw_len : ((bs.drop (8 * q0)).take 8).length = 8 :=
      drop_take_len (hbs ▸ mul8_add8_le hq0)
    have hr_len : ((bs.drop (8 * (q0 + 1))).take (8 * n)).length = 8 * n :=
      drop_take_len (by rw [hbs, ← Nat.mul_add]; exact Nat.mul_le_mul_left 8 hqn')
    have h8n_le : 8 + 8 * n ≤ 2 ^ 64 := by
      rw [Nat.add_comm 8 (8 * n)]
      exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_trans (Nat.le_add_left _ q0) hqn))
        (by decide)
    have happ_sep := Mem.At_append_sep ((bs.drop (8 * q0)).take 8)
      ((bs.drop (8 * (q0 + 1))).take (8 * n)) (hdr_addr + BitVec.ofNat 64 (8 * q0))
      (by rw [hw_len, hr_len]; exact h8n_le)
    rw [hw_len, BitVec.add_assoc, ← BitVec.ofNat_add] at happ_sep
    have hAt : (((bs.drop (8 * q0)).take (8 * (n + 1))).At (hdr_addr + BitVec.ofNat 64 (8 * q0))) =
        (hdrWordMem hdr_addr bs q0).union
          (((bs.drop (8 * (q0 + 1))).take (8 * n)).At
            (hdr_addr + BitVec.ofNat 64 (8 * (q0 + 1)))) := by
      rw [hsplit]
      have hsep := (congrFun happ_sep (((bs.drop (8 * q0)).take 8 ++
        (bs.drop (8 * (q0 + 1))).take (8 * n)).At (hdr_addr + BitVec.ofNat 64 (8 * q0)))).mp rfl
      rcases sep_iff.mp hsep with ⟨_, _, hu, _, rfl, rfl⟩; exact hu.symm
    rw [hAt, ← ih]
    have hnot_f : ∀ a, a ∈ hdrWordMem hdr_addr bs q0 →
        a ∉ hdrRangeMem hdr_addr bs (q0 + 1) n false := by
      intro a h1 h2
      obtain ⟨k1, hk1, rfl⟩ := (mem_hdrWordMem_iff (hbs ▸ mul8_add8_le hq0)).mp h1
      obtain ⟨q2, k2, hq2_lo, hq2_hi, _, hk2, heq⟩ :=
        (mem_hdrRangeMem_iff hbs hfit (q0 := q0 + 1) (n := n) hqn').mp h2
      exact Nat.lt_irrefl q0 ((hdrSlot_inj (mul8_add8_le hq0)
        (mul8_add8_le (Nat.lt_of_lt_of_le hq2_hi hqn')) hk1 hk2 heq) ▸ hq2_lo)
    dsimp only [hdrRangeMem]
    by_cases hmem : q0 ∈ fullHdrDataPtrQs
    · have ht : (decide (q0 ∈ fullHdrDataPtrQs) == false) = false := by
        rw [decide_eq_true hmem]; rfl
      have hf : (decide (q0 ∈ fullHdrDataPtrQs) == true) = true := by
        rw [decide_eq_true hmem]; rfl
      simp only [ht, hf, Bool.false_eq_true, ↓reduceIte]
      rw [← mem_union_assoc, ← mem_union_comm_of_disj hnot_f, mem_union_assoc]
    · have ht : (decide (q0 ∈ fullHdrDataPtrQs) == false) = true := by
        rw [decide_eq_false hmem]; rfl
      have hf : (decide (q0 ∈ fullHdrDataPtrQs) == true) = false := by
        rw [decide_eq_false hmem]; rfl
      simp only [ht, hf, Bool.false_eq_true, ↓reduceIte]
      exact mem_union_assoc _ _ _

private theorem hdrPredMem_congr {hdr_addr : BitVec 64} {bs₁ bs₂ : List UInt8} {P : Nat → Bool} :
    ∀ q0 n : Nat, (∀ q, q0 ≤ q → q < q0 + n → P q = true →
      (bs₁.drop (8 * q)).take 8 = (bs₂.drop (8 * q)).take 8) →
    hdrPredMem hdr_addr bs₁ P q0 n = hdrPredMem hdr_addr bs₂ P q0 n
  | _, 0, _ => rfl
  | q0, n + 1, h => by
    dsimp only [hdrPredMem]
    rw [hdrPredMem_congr (q0 + 1) n
      (fun q h1 h2 hp => h q (Nat.le_of_succ_le h1) (Nat.add_right_comm q0 1 n ▸ h2) hp)]
    cases hP : P q0
    · rfl
    · dsimp only [hdrWordMem]
      rw [h q0 (Nat.le_refl _) (Nat.add_lt_add_left (Nat.zero_lt_succ n) q0) hP]

public theorem hdrRangeMem_congr {hdr_addr : BitVec 64} {bs₁ bs₂ : List UInt8}
    {keep41 : Bool} :
    ∀ q0 n : Nat, (∀ q, q0 ≤ q → q < q0 + n → decide (q ∈ fullHdrDataPtrQs) = keep41 →
      (bs₁.drop (8 * q)).take 8 = (bs₂.drop (8 * q)).take 8) →
    hdrRangeMem hdr_addr bs₁ q0 n keep41 = hdrRangeMem hdr_addr bs₂ q0 n keep41 :=
  fun q0 n h => by
    rw [hdrRangeMem_eq_pred, hdrRangeMem_eq_pred]
    exact hdrPredMem_congr q0 n fun q h1 h2 hp => h q h1 h2 (beq_iff_eq.mp hp)

private theorem hdrWordMem_eq_cell64 {hdr_addr : BitVec 64} {bs : List UInt8} {q : Nat}
    (hq : 8 * q + 8 ≤ bs.length) :
    let v : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes ((bs.drop (8 * q)).take 8))
    Eq (hdrWordMem hdr_addr bs q) = cell64 (hdr_addr + BitVec.ofNat 64 (8 * q)) v := by
  intro v
  have hlen : ((bs.drop (8 * q)).take 8).length = 8 := drop_take_len hq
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
    rw [hlen] at h1; exact h1
  change Eq (((bs.drop (8 * q)).take 8).At _) = Eq ((Int.toBytes 8 (v.setWidth 64).toInt).At _)
  rw [hv_bytes]

private theorem hdrPredMem_peel {hdr_addr : BitVec 64} {bs : List UInt8} {P : Nat → Bool}
    (hbs : bs.length = 1152) {q : Nat} (hq144 : q < 144) (hPq : P q = true) :
    ∀ q0 n : Nat, q0 + n ≤ 144 →
      hdrPredMem hdr_addr bs P q0 n =
        if q0 ≤ q ∧ q < q0 + n then
          (hdrWordMem hdr_addr bs q).union
            (hdrPredMem hdr_addr bs (fun j => decide (j ≠ q) && P j) q0 n)
        else hdrPredMem hdr_addr bs (fun j => decide (j ≠ q) && P j) q0 n
  | q0, 0, _ => by
    dsimp only [hdrPredMem]
    have hf : ¬(q0 ≤ q ∧ q < q0 + 0) := fun ⟨h1, h2⟩ => Nat.not_lt.mpr h1 h2
    simp only [hf, ↓reduceIte]
  | q0, n + 1, hqn => by
    dsimp only [hdrPredMem]
    rw [hdrPredMem_peel hbs hq144 hPq (q0 + 1) n (Nat.add_right_comm q0 1 n ▸ hqn)]
    by_cases h0 : q0 = q
    · subst h0
      have hhi : q0 ≤ q0 ∧ q0 < q0 + (n + 1) :=
        ⟨Nat.le_refl _, Nat.add_lt_add_left (Nat.zero_lt_succ n) q0⟩
      have hlo : ¬(q0 + 1 ≤ q0 ∧ q0 < q0 + 1 + n) := fun ⟨h1, _⟩ => Nat.lt_irrefl q0 h1
      simp only [hPq, hhi, hlo, ne_eq, not_true_eq_false, decide_false, Bool.false_and,
        Bool.false_eq_true, and_self, ↓reduceIte]
    · simp only [decide_eq_true h0, Bool.true_and]
      by_cases hP0 : P q0 = true
      · simp only [hP0, ↓reduceIte]
        by_cases hin : q0 + 1 ≤ q ∧ q < q0 + 1 + n
        · have hin' := (mem_succ_range_iff h0).mp hin
          simp only [hin, hin', and_self, ↓reduceIte]
          rw [← mem_union_assoc,
            mem_union_comm_of_disj
              (fun _ => hdrWordMem_disjoint_word hbs hbs (q0_lt_of_succ hqn) hq144 h0),
            mem_union_assoc]
        · have hin' : ¬(q0 ≤ q ∧ q < q0 + (n + 1)) := fun h => hin ((mem_succ_range_iff h0).mpr h)
          simp only [hin, hin', ↓reduceIte]
      · simp only [hP0, Bool.false_eq_true, ↓reduceIte]
        by_cases hin : q0 + 1 ≤ q ∧ q < q0 + 1 + n
        · have hin' := (mem_succ_range_iff h0).mp hin
          simp only [hin, hin', and_self, ↓reduceIte]
        · have hin' : ¬(q0 ≤ q ∧ q < q0 + (n + 1)) := fun h => hin ((mem_succ_range_iff h0).mpr h)
          simp only [hin, hin', ↓reduceIte]

private abbrev hdrRangeMemExcl (hdr_addr : BitVec 64) (bs : List UInt8) (qExcl : Nat) : Mem 64 :=
  hdrPredMem hdr_addr bs (fun j => decide (j ≠ qExcl) && (decide (j ∈ fullHdrDataPtrQs) == false))
    4 140

private theorem hdrRangeMem_peel_slot {hdr_addr : BitVec 64} {bs : List UInt8}
    (hbs : bs.length = 1152) {q : Nat} (hq4 : 4 ≤ q) (hq144 : q < 144)
    (hq41 : q ∉ fullHdrDataPtrQs) :
    (Eq (hdrWordMem hdr_addr bs q) ⋆ Eq (hdrRangeMemExcl hdr_addr bs q))
      (hdrRangeMem hdr_addr bs 4 140 false) := by
  have hdj : (hdrWordMem hdr_addr bs q).inter (hdrRangeMemExcl hdr_addr bs q) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    obtain ⟨k1, hk1, rfl⟩ := (mem_hdrWordMem_iff (hbs ▸ mul8_add8_le hq144)).mp ha.1
    obtain ⟨q2, k2, _, hq2_hi, hp2, hk2, heq⟩ :=
      (mem_hdrPredMem_iff hbs (q0 := 4) (n := 140) (by decide)).mp ha.2
    have hne : q2 ≠ q := of_decide_eq_true (Bool.and_eq_true_iff.mp hp2).1
    exact hne (hdrSlot_inj (mul8_add8_le hq144) (mul8_add8_le hq2_hi) hk1 hk2 heq).symm
  have hPq : (decide (q ∈ fullHdrDataPtrQs) == false) = true := by
    rw [decide_eq_false hq41]; rfl
  have h4 := hdrPredMem_peel (hdr_addr := hdr_addr) (bs := bs)
    (P := fun j => decide (j ∈ fullHdrDataPtrQs) == false) hbs hq144 hPq 4 140 (by decide)
  have hq4_140 : 4 ≤ q ∧ q < 4 + 140 := ⟨hq4, hq144⟩
  simp only [hq4_140, and_self, ↓reduceIte] at h4
  rw [← hdrRangeMem_eq_pred] at h4
  exact sep_iff.mpr ⟨_, _, h4.symm, hdj, rfl, rfl⟩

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
  have hcell_w := hdrRangeMem_peel_slot (hdr_addr := hdr_addr) hbs hq4 hq144 hq41
  rw [hdrWordMem_eq_cell64 (hbs ▸ mul8_add8_le hq144)] at hcell_w
  have hsep : (cell64 (hdr_addr + BitVec.ofNat 64 (8 * q))
      (BitVec.ofInt 64 (Int.ofBytes ((bs.drop (8 * q)).take 8))) ⋆
      (Eq (hdrRangeMemExcl hdr_addr bs q) ⋆ Eq m_other))
      ((hdrRangeMem hdr_addr bs 4 140 false).union m_other) := by
    have hs := sep_mono (fun _ hm => (hm ▸ hcell_w))
      (sep_iff.mpr ⟨_, _, rfl, hdj_o, rfl, rfl⟩ :
        (Eq (hdrRangeMem hdr_addr bs 4 140 false) ⋆ Eq m_other) _)
    fperm hs
  have hst := store_cell64 v hsep
  refine ⟨hst.1, ?_⟩
  let bs' := writeU64Slot bs (8 * q) v
  have hbs' : bs'.length = 1152 := by simp [bs', writeU64Slot, hbs]
  have hw'_eq : hdrWordMem hdr_addr bs' q = (Int.toBytes 8 v.toInt).At
      (hdr_addr + BitVec.ofNat 64 (8 * q)) := by
    dsimp only [hdrWordMem, bs']; rw [writeU64Slot_slice_self' v (hbs ▸ mul8_add8_le hq144)]
  have hexcl_eq : hdrRangeMemExcl hdr_addr bs q = hdrRangeMemExcl hdr_addr bs' q :=
    hdrPredMem_congr 4 140 fun _ _ _ hp =>
      (writeU64Slot_slice_neq' v (Ne.symm (of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1))).symm
  have hcell_w' := hdrRangeMem_peel_slot (hdr_addr := hdr_addr) hbs' hq4 hq144 hq41
  have hcell_w'' : (Eq ((Int.toBytes 8 v.toInt).At (hdr_addr + BitVec.ofNat 64 (8 * q))) ⋆
      Eq (hdrRangeMemExcl hdr_addr bs q))
      (hdrRangeMem hdr_addr bs' 4 140 false) := by
    simpa only [hw'_eq, hexcl_eq] using hcell_w'
  have htarget : (Eq ((Int.toBytes 8 v.toInt).At (hdr_addr + BitVec.ofNat 64 (8 * q))) ⋆
      Eq (hdrRangeMemExcl hdr_addr bs q) ⋆ Eq m_other)
      ((hdrRangeMem hdr_addr bs' 4 140 false).union m_other) := by
    have hs := sep_iff.mpr ⟨_, _, rfl,
      hdrRangeMem_inter_preserve hbs hbs' hfit hdj_o, hcell_w'', rfl⟩
    fperm hs
  have hsrc : (Eq ((Int.toBytes 8 v.toInt).At (hdr_addr + BitVec.ofNat 64 (8 * q))) ⋆
      Eq (hdrRangeMemExcl hdr_addr bs q) ⋆ Eq m_other)
      (storeMem ((hdrRangeMem hdr_addr bs 4 140 false).union m_other) i64
        (hdr_addr + BitVec.ofNat 64 (8 * q)) v) := by
    have hs := hst.2; rw [← eq_At_cell64] at hs; fperm hs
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
  | nil => cases hq
  | cons w ws ih =>
    simp only [wordsToBytes, List.flatMap_cons]
    have hwl : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length _ _
    cases q with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (Nat.le_of_eq hwl.symm),
        List.take_of_length_le (Nat.le_of_eq hwl)]
    | succ q =>
      rw [Nat.mul_succ, Nat.add_comm (8 * q) 8, List.drop_append, hwl,
        List.drop_of_length_le (hwl ▸ Nat.le_add_right 8 (8 * q)), List.nil_append,
        Nat.add_sub_cancel_left, List.getElem_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hq)

public theorem bv64_of_toBytes_eq' {x y : BitVec 64}
    (h : Int.toBytes 8 x.toInt = Int.toBytes 8 y.toInt) : x = y := by
  have load_at : ∀ v : BitVec 64,
      loadVal ((Int.toBytes 8 v.toInt).At 0#64) i64 0#64 = some (BitVec.ofInt 64 v.toInt) :=
    fun v => loadVal_toBytes_bits (n := 64) (a := 0#64) (x := v.toInt) (by decide)
      (R := emp) (m := (Int.toBytes 8 v.toInt).At 0#64) (by rw [sep_emp]; rfl)
  have l1 := load_at x; have l2 := load_at y; rw [h, l2, Option.some.injEq] at l1
  simpa [BitVec.ofInt_toInt] using l1.symm

public theorem initArenasUpd_eq_of_eq_outside_41 {hd₁ hd₂ : FullHdr}
    (hnon41 : ∀ q < 144, q ∉ fullHdrDataPtrQs →
      (hd₁.toBytes.drop (8 * q)).take 8 = (hd₂.toBytes.drop (8 * q)).take 8)
    (hdr_addr : BitVec 64) (mx adyn : Nat) :
    hd₁.delayed_cap = hd₂.delayed_cap ∧ hd₁.extend_cap = hd₂.extend_cap ∧
    initArenasUpd hd₁ hdr_addr mx adyn = initArenasUpd hd₂ hdr_addr mx adyn := by
  have hw_eq : ∀ q < 144, q ∉ fullHdrDataPtrQs →
      (fullHdrWords hd₁)[q]? = (fullHdrWords hd₂)[q]? := by
    intro q hq hnotin
    have hq1 : q < (fullHdrWords hd₁).length := fullHdrWords_length hd₁ ▸ hq
    have hq2 : q < (fullHdrWords hd₂).length := fullHdrWords_length hd₂ ▸ hq
    have hs := hnon41 q hq hnotin
    rw [fullHdrToBytes_eq_wordsToBytes hd₁, fullHdrToBytes_eq_wordsToBytes hd₂,
      wordsToBytes_slice hq1, wordsToBytes_slice hq2] at hs
    rw [List.getElem?_eq_getElem hq1, List.getElem?_eq_getElem hq2, Option.some.injEq]
    exact bv64_of_toBytes_eq' hs
  have hz_words : fullHdrWords (zero41Hdr hd₁) = fullHdrWords (zero41Hdr hd₂) := by
    rw [fullHdrWords_zero41, fullHdrWords_zero41]
    apply List.ext_getElem?; intro j
    by_cases hj : j < 144
    · have hj1 : j < (fullHdrWords hd₁).length := fullHdrWords_length hd₁ ▸ hj
      have hj2 : j < (fullHdrWords hd₂).length := fullHdrWords_length hd₂ ▸ hj
      rw [List.getElem?_eq_getElem (by rw [List.length_mapIdx]; exact hj1),
        List.getElem?_eq_getElem (by rw [List.length_mapIdx]; exact hj2),
        List.getElem_mapIdx, List.getElem_mapIdx]
      by_cases h41 : j ∈ fullHdrDataPtrQs
      · simp [h41]
      · have he := hw_eq j hj h41
        rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2, Option.some.injEq] at he
        simp [h41, he]
    · have hge := Nat.le_of_not_lt hj
      rw [List.getElem?_eq_none (by rw [List.length_mapIdx, fullHdrWords_length]; exact hge),
        List.getElem?_eq_none (by rw [List.length_mapIdx, fullHdrWords_length]; exact hge)]
  have hz_eq : zero41Hdr hd₁ = zero41Hdr hd₂ := by
    apply FullHdr.toBytes_inj
    rw [fullHdrToBytes_eq_wordsToBytes, fullHdrToBytes_eq_wordsToBytes, hz_words]
  have hdc : hd₁.delayed_cap = hd₂.delayed_cap := by
    have := congrArg FullHdr.delayed_cap hz_eq; exact this
  have hec : hd₁.extend_cap = hd₂.extend_cap := by
    have := congrArg FullHdr.extend_cap hz_eq; exact this
  exact ⟨hdc, hec, by rw [initArenasUpd_zero41 hd₁, initArenasUpd_zero41 hd₂, hz_eq]⟩

/-! ## 3. Lockstep `kissat_init_state_impl` & `same_placement_scalar_eq` -/

public theorem fullEnv_has_init_state_impl :
    fullEnv.Has "kissat_init_state_impl" kissatInitStateImplSpec :=
  Env.Sat.has fullEnv_sat_internal
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      List.mem_cons_self)))))))))
    (by unfold kissatInitStateImplSpec; xfree)

public theorem fnMem_initStateImpl' : fnInitStateImpl ∈ kissatModule.fns :=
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
    have hm_r : (Eq (d.At hdr_addr) ⋆ (Eq (hdrRangeMem hdr_addr bs 4 140 false) ⋆
        Eq (hdrRangeMem hdr_addr bs 4 140 true))) m := by fperm hm
    exact sep_mono_r (fun _ hk => by rcases sep_iff.mp hk with ⟨_, _, rfl, _, rfl, rfl⟩; rfl) hm_r
  rw [hdrRangeMem_union hbs hfit (q0 := 4) (n := 140) (by decide)] at hm_u
  have h1120 : ((bs.drop (8 * 4)).take (8 * 140)).length = 1120 :=
    drop_take_len (hbs ▸ Nat.le_refl 1152)
  have hm_reg : (Eq (d.At hdr_addr) ⋆ region (hdr_addr + 32#64) 1120) m :=
    sep_mono_r (fun _ h => h ▸ (⟨_, h1120, rfl⟩ : region (hdr_addr + 32#64) 1120 _)) hm_u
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
    have hload_hd := loadBytes_sep_At (by rw [hd_len]; decide)
      ((by rw [sep_emp]; exact hhd) : (bytes hdr_addr hd.toBytes ⋆ emp) m)
    have hload_rhs := loadBytes_sep_At
      (by rw [List.length_append, KissatDimacs.toBytes_length, h1120]; decide)
      ((by rw [sep_emp]; exact hbytes_m) :
        (bytes hdr_addr (d.toBytes ++ (bs.drop 32).take 1120) ⋆ emp) m)
    rw [hd_len] at hload_hd
    rw [List.length_append, KissatDimacs.toBytes_length, h1120] at hload_rhs
    rw [hload_rhs, Option.some.injEq] at hload_hd; exact hload_hd.symm
  have hdd : hd.d = d := by
    have hpre := bytes_prefix hdr_addr hd.toBytes 32 (by rw [hd_len]; decide)
      (by rw [hd_len]; decide)
    rw [FullHdr.slice_d hd] at hpre
    have hl1 := loadBytes_sep_At (by rw [KissatDimacs.toBytes_length]; decide) hm_reg
    have hl2 := loadBytes_sep_At (by rw [KissatDimacs.toBytes_length]; decide)
      (hpre ▸ (hhd : (bytes hdr_addr hd.toBytes) m))
    rw [KissatDimacs.toBytes_length] at hl1 hl2
    rw [hl2, Option.some.injEq] at hl1
    have emv : d.mv = hd.d.mv :=
      bv64_of_toBytes_eq' (by rw [← KissatDimacs.slice_mv, ← KissatDimacs.slice_mv, hl1])
    have enc : d.nc = hd.d.nc :=
      bv64_of_toBytes_eq' (by rw [← KissatDimacs.slice_nc, ← KissatDimacs.slice_nc, hl1])
    have ecur : d.cur = hd.d.cur :=
      bv64_of_toBytes_eq' (by rw [← KissatDimacs.slice_cur, ← KissatDimacs.slice_cur, hl1])
    have eval : d.val = hd.d.val :=
      bv64_of_toBytes_eq' (by rw [← KissatDimacs.slice_val, ← KissatDimacs.slice_val, hl1])
    cases h1 : hd.d; cases h2 : d
    rw [h1] at emv enc ecur eval; rw [h2] at emv enc ecur eval
    simp only [KissatDimacs.mk.injEq]; exact ⟨emv.symm, enc.symm, ecur.symm, eval.symm⟩
  refine ⟨hd, hdd, fun q hq _ => ?_, hhd⟩
  rw [hslice_all]
  by_cases hq4 : q < 4
  · simp only [hq4, ↓reduceIte]
    have hle32 : 8 * q + 8 ≤ 32 := mul8_add8_le hq4
    rw [List.drop_append_of_le_length
          (by rw [KissatDimacs.toBytes_length]; exact Nat.le_trans (Nat.le_add_right _ 8) hle32),
      List.take_append_of_le_length
        (by rw [List.length_drop, KissatDimacs.toBytes_length]
            exact Nat.le_sub_of_add_le' hle32)]
  · simp only [hq4, ↓reduceIte]
    have hge4 : 4 ≤ q := Nat.le_of_not_lt hq4
    apply List.ext_getElem?; intro k
    by_cases hk : k < 8
    · have h32_le : 32 ≤ 8 * q + k :=
        Nat.le_trans (Nat.mul_le_mul_left 8 hge4) (Nat.le_add_right _ k)
      have hsub_lt : 8 * q + k - 32 < 1120 :=
        Nat.sub_lt_left_of_lt_add h32_le
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (mul8_add8_le hq))
      rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
        List.getElem?_drop, List.getElem?_drop,
        List.getElem?_append_right (by rw [KissatDimacs.toBytes_length]; exact h32_le),
        KissatDimacs.toBytes_length, List.getElem?_take_of_lt hsub_lt,
        List.getElem?_drop, Nat.add_sub_cancel' h32_le]
    · rw [take8_ge_none hk, take8_ge_none hk]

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
  · have hq8k : 8 * q + k < 1152 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (mul8_add8_le hq_hi)
    rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
      List.getElem?_drop, List.getElem?_drop,
      List.getElem?_take_of_lt hq8k, List.getElem?_take_of_lt hq8k,
      List.getElem?_drop, List.getElem?_drop, ← Nat.add_assoc]
    have hsc : isKissatScalarOff (2304 + 8 * q + k) = true := by
      dsimp only [isKissatScalarOff]
      have hlo : 2304 ≤ 2304 + 8 * q + k :=
        Nat.le_trans (Nat.le_add_right 2304 (8 * q)) (Nat.le_add_right _ k)
      have hhi : 2304 + 8 * q + k < 3456 := by
        rw [Nat.add_assoc]; exact Nat.add_lt_add_left hq8k 2304
      have hslot : (2304 + 8 * q + k - 2304) / 8 = q := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_div (by decide),
          Nat.div_eq_of_lt hk, Nat.add_zero]
      simp only [decide_eq_true hlo, decide_eq_true hhi, Bool.and_self, ↓reduceIte, hslot]
      have hnc : kissatHdrPtrSlots.contains q = false := by
        cases hc : kissatHdrPtrSlots.contains q
        · rfl
        · have hmem := List.contains_iff_mem.mp hc
          rw [show kissatHdrPtrSlots = 2 :: fullHdrDataPtrQs by decide, List.mem_cons] at hmem
          rcases hmem with rfl | hrest
          · exact absurd hq_lo (by decide)
          · exact absurd hrest (of_decide_eq_false hq_f)
      rw [hnc]; rfl
    exact (canonWorkInit_scalar ρ wInit hsc).symm
  · rw [take8_ge_none hk, take8_ge_none hk]

private theorem empty_union' (m : Mem 64) : (∅ : Mem 64).union m = m := by
  apply Std.ExtHashMap.ext_getElem?; intro a; simp [union_eq, Std.ExtHashMap.getElem?_union]

public theorem eval_pure_call {fn : Fn} (_hfn : fn ∈ kissatModule.fns)
    {args : Tup Val fn.as} {r : Tup Val fn.rs} {m : Mem 64} {f : Nat}
    (hrun : interpFn kissatModule f fn args ∅ = .ok r ∅) :
    ∃ f', interpFn kissatModule f' fn args m = .ok r m := by
  have hdj : (∅ : Mem 64).inter m = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro a ha; rw [inter_eq, mem_inter_iff] at ha; exact absurd ha.1 (by simp)
  obtain ⟨_, h⟩ := interpFlat_frame hdj hrun
  rw [empty_union'] at h; exact ⟨f, h⟩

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
  have hm_base : (bytes inPtr cnfBytes ⋆ Eq ((bs ++ tail).At hdr_addr))
      ((cnfBytes.At inPtr).union ((bs ++ tail).At hdr_addr)) :=
    sep_iff.mpr ⟨_, _, rfl,
      bytes_At_inter_empty hfit_c (hbt_len ▸ hfit_h) (hbt_len ▸ hdj), rfl, rfl⟩
  have hbt_le : bs.length + tail.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ hdr_addr.toNat) hfit_h)
  have hfit1152 : hdr_addr.toNat + 1152 ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (hbs ▸ Nat.le_add_right bs.length tail.length) hdr_addr.toNat) hfit_h)
  have hbt_eq : Eq ((bs ++ tail).At hdr_addr) =
      (Eq (bs.At hdr_addr) ⋆ Eq (tail.At (hdr_addr + 1152#64))) := by
    rw [Mem.At_append_sep _ _ _ hbt_le, hbs]
  have hbs_split : bs = bs.take 32 ++ (bs.drop 32).take 1120 := by
    have h1 := List.take_append_drop 32 bs
    rw [show bs.drop 32 = (bs.drop 32).take 1120 from
      (List.take_of_length_le (by rw [List.length_drop, hbs]; exact Nat.le_refl 1120)).symm] at h1
    exact h1.symm
  have h32_len : (bs.take 32).length = 32 := List.length_take_of_le (hbs ▸ by decide)
  have h1120_len : ((bs.drop 32).take 1120).length = 1120 :=
    drop_take_len (hbs ▸ Nat.le_refl 1152)
  have hbs_eq : Eq (bs.At hdr_addr) =
      (Eq ((bs.take 32).At hdr_addr) ⋆
        Eq (((bs.drop (8 * 4)).take (8 * 140)).At (hdr_addr + BitVec.ofNat 64 (8 * 4)))) := by
    have hsp : Eq (bs.At hdr_addr) = Eq ((bs.take 32 ++ (bs.drop 32).take 1120).At hdr_addr) := by
      rw [← hbs_split]
    rw [hsp, Mem.At_append_sep _ _ _ (by rw [h32_len, h1120_len]; decide), h32_len]
  obtain ⟨d, hd_eq⟩ := KissatDimacs.of_region
    (⟨bs.take 32, h32_len, rfl⟩ : region hdr_addr 32 ((bs.take 32).At hdr_addr))
  have hd_eq' : Eq (d.At hdr_addr) = Eq ((bs.take 32).At hdr_addr) := by
    change Eq (d.toBytes.At hdr_addr) = Eq ((bs.take 32).At hdr_addr); rw [← hd_eq]
  have hrng : Eq (((bs.drop (8 * 4)).take (8 * 140)).At (hdr_addr + BitVec.ofNat 64 (8 * 4))) =
      (Eq (hdrRangeMem hdr_addr bs 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs 4 140 true)) := by
    rw [← hdrRangeMem_union hbs hfit1152 (q0 := 4) (n := 140) (by decide)]
    funext m'; apply propext
    exact ⟨fun hm => hm ▸ sep_iff.mpr ⟨_, _, rfl,
        hdrRangeMem_inter_empty hbs hfit1152 (by decide), rfl, rfl⟩,
      fun hs => by rcases sep_iff.mp hs with ⟨_, _, rfl, _, rfl, rfl⟩; rfl⟩
  rw [hbt_eq, hbs_eq, ← hd_eq', hrng] at hm_base
  exact ⟨d, hd_eq', by fperm hm_base⟩

public theorem pack_pair_mem {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) :
    ∃ (ma mb : Mem 64), (Eq ma ⋆ Eq mb) m ∧ (A ⋆ B) ma ∧ (C ⋆ D ⋆ E) mb := by
  have hs : ((A ⋆ B) ⋆ (C ⋆ D ⋆ E)) m := by fperm h
  rcases sep_iff.mp hs with ⟨ma, mb, hu, hd, hma, hmb⟩
  exact ⟨ma, mb, sep_iff.mpr ⟨_, _, hu, hd, rfl, rfl⟩, hma, hmb⟩

public theorem unpack_pair_mem {A B C D E : Mem 64 → Prop} {ma mb : Mem 64}
    (hma : (A ⋆ B) ma) (hmb : (C ⋆ D ⋆ E) mb) (hdj : ma.inter mb = ∅) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E) (ma.union mb) := by
  fperm (sep_iff.mpr ⟨ma, mb, rfl, hdj, hma, hmb⟩)

public theorem sep_dimacs_load_mv_nc {inPtr hdr_addr : BitVec 64} {mv nc : Nat}
    {cnfBytes bs_f bs_t tail : List UInt8} {d' : KissatDimacs} {m_r : Mem 64}
    (hdmv : d'.mv = BitVec.ofNat 64 mv) (hdnc : d'.nc = BitVec.ofNat 64 nc)
    (hm_r : (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
      Eq (hdrRangeMem hdr_addr bs_f 4 140 false) ⋆
      Eq (hdrRangeMem hdr_addr bs_t 4 140 true) ⋆ Eq (tail.At (hdr_addr + 1152#64))) m_r) :
    loadVal m_r i64 hdr_addr = some (BitVec.ofNat 64 mv) ∧
    loadVal m_r i64 (hdr_addr + 8#64) = some (BitVec.ofNat 64 nc) := by
  rw [dimacs_At_cells d' hdr_addr] at hm_r
  let R0 := cell64 (hdr_addr + 16#64) d'.cur ⋆ cell64 (hdr_addr + 24#64) d'.val ⋆
    bytes inPtr cnfBytes ⋆ Eq (hdrRangeMem hdr_addr bs_f 4 140 false) ⋆
    Eq (hdrRangeMem hdr_addr bs_t 4 140 true) ⋆ Eq (tail.At (hdr_addr + 1152#64))
  have hm_d : (cell64 hdr_addr d'.mv ⋆ (cell64 (hdr_addr + 8#64) d'.nc ⋆ R0)) m_r := by
    dsimp only [R0]; fperm hm_r
  have hm_nc : (cell64 (hdr_addr + 8#64) d'.nc ⋆ (cell64 hdr_addr d'.mv ⋆ R0)) m_r := by
    fperm hm_d
  exact ⟨by rw [← hdmv]; exact loadVal_cell (by decide : i64.bytes ≤ 2 ^ 64) hm_d,
    by rw [← hdnc]; exact loadVal_cell (by decide : i64.bytes ≤ 2 ^ 64) hm_nc⟩

private theorem nc40_add136_toNat {nc : Nat} (hnc_lt : nc < dimacsBound) :
    (BitVec.ofNat 64 nc * 40#64 + 136#64).toNat = nc * 40 + 136 := by
  have hnc : nc < 268435456 := hnc_lt
  have hnc64 : nc < 2 ^ 64 := Nat.lt_trans hnc (by decide)
  have hmul64 : nc * 40 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hnc (by decide)) (by decide)
  have hadd64 : nc * 40 + 136 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hnc (by decide)) 136)
      (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc64, Nat.mod_eq_of_lt (by decide : 40 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 136 < 2 ^ 64), Nat.mod_eq_of_lt hmul64,
    Nat.mod_eq_of_lt hadd64]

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
  obtain ⟨hld_mv, hld_nc⟩ := sep_dimacs_load_mv_nc hdmv hdnc (unpack_pair_mem hm_ph_sep hm_r hdj_m)
  obtain ⟨f_fb, hrun_fb⟩ := eval_pure_call fnMem_fixedBytes (m := m_ph1.union m_r) hrun_f0
  have hwp : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Internal.kissat_init_state_impl_body
      (inPtr, cnf_end, hdr_addr, avail, fuel, ()) (m_cd.union m_r)
      (fun r m' => r = (false, ()) ∧ m' = m_ph1.union m_r) (fun _ _ _ _ => False) := by
    dsimp only [Func.wp, Src.Internal.kissat_init_state_impl_body]
    fsteps_straight
    refine ⟨_, _, runEnv_call_intro
      (P := fun r m' => r = (true, ()) ∧ m' = m_ph1.union m_r)
      fnMem_parseHeader hph_run ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨rfl, rfl⟩
    fguard
    refine ⟨BitVec.ofNat 64 mv, hld_mv, ?_⟩
    fsteps_straight
    refine ⟨BitVec.ofNat 64 nc, hld_nc, ?_⟩
    fsteps_straight
    refine ⟨_, _, runEnv_call_intro
      (P := fun r m' => r = (f0, ()) ∧ m' = m_ph1.union m_r)
      fnMem_fixedBytes hrun_fb ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨rfl, rfl⟩
    fguard_split hlt1, hge1 => exact ⟨rfl, rfl⟩
    have hf0_le : Spec.Internal.fullFixedBytes mv ≤ avail.toNat := hf0_nat ▸ hge1
    have hf2 : (avail - f0).toNat < (BitVec.ofNat 64 nc * 40#64 + 136#64).toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge1), hf0_nat, nc40_add136_toNat hnc_lt]
      exact Nat.sub_lt_left_of_lt_add hf0_le (Nat.add_assoc _ _ _ ▸ hfail)
    fguard_split _, _ => exact ⟨rfl, rfl⟩
  obtain ⟨f_is, r_out, m_out, hrun_out, hok_out⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnMem_initStateImpl' hwp
  rw [hok_out.1, hok_out.2] at hrun_out; exact ⟨f_is, hrun_out⟩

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
  have hs : (Eq (hdrRangeMem hdr_addr bs_f 4 140 false) ⋆ (C ⋆ D ⋆ T1 ⋆ T2)) m := by fperm h
  obtain ⟨m_f, m_o, hm_eq, hdj, rfl, hm_o⟩ := sep_iff.mp hs
  subst hm_eq
  obtain ⟨hok, hmem⟩ := store_hdrRangeMem_false v hbs_f hfit hq4 hq144 hq41 hdj
  refine ⟨hok, ?_⟩; rw [hmem]
  have hbs' : (writeU64Slot bs_f (8 * q) v).length = 1152 := by simp [writeU64Slot, hbs_f]
  have hs' : (Eq (hdrRangeMem hdr_addr (writeU64Slot bs_f (8 * q) v) 4 140 false) ⋆
      (C ⋆ D ⋆ T1 ⋆ T2))
      ((hdrRangeMem hdr_addr (writeU64Slot bs_f (8 * q) v) 4 140 false).union m_o) :=
    sep_iff.mpr ⟨_, m_o, rfl, hdrRangeMem_inter_preserve hbs_f hbs' hfit hdj, rfl, hm_o⟩
  fperm hs'

public theorem sep_pack_hdr_tail {C D F T Tl : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ D ⋆ F ⋆ T ⋆ Tl) m) : ((D ⋆ F ⋆ T) ⋆ (C ⋆ Tl)) m := by fperm h

public theorem hdrRangeMem_writeU64Slot_true {hdr_addr v : BitVec 64} {q₀ : Nat}
    {bs : List UInt8} (hq41 : q₀ ∉ fullHdrDataPtrQs) :
    hdrRangeMem hdr_addr bs 4 140 true =
      hdrRangeMem hdr_addr (writeU64Slot bs (8 * q₀) v) 4 140 true :=
  hdrRangeMem_congr 4 140 fun q _ _ hbt =>
    (writeU64Slot_slice_neq' (q₀ := q₀) (q := q) v
      (fun heq => hq41 (heq.symm ▸ of_decide_eq_true hbt))).symm

end LeanQbe.T.Examples.Kissat.DetReloc
