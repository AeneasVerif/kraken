/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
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
# RC-Owning `LkObjPtrPairSet` WP Soundness Proofs (`Runtime/ProofsObjPset.lean`)

`Γ`-parametric FrameCalc WP soundness proofs (`framecalc.check true`, `<= std3`)
for all `7` `LkObjPtrPairSet` functions in `Runtime/HashMap.lean`:
- `lk_obj_pset_init_wp`, `lk_obj_pset_rehash_wp`,
- `lk_obj_pset_contains_wp`, `lk_obj_pset_contains_sym_wp`,
- `lk_obj_pset_clear_wp`, `lk_obj_pset_destroy_wp`, `lk_obj_pset_insert_sym_wp`.
-/

set_option autoImplicit false
set_option Elab.async false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsObjPset

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open scoped LeanQbe.T.FC

/-! ## 1. Pure Slot-Array, Power-of-Two & Spatial Helpers -/

public section

/-- Number of `LK_SLOT_USED` (`state = 1#64`) entries in a 24-byte slot list. -/
@[expose] def lkSlot24CountUsed : List (BitVec 64 × BitVec 64 × BitVec 64) → Nat
  | [] => 0
  | e :: es => (if e.2.2 = 1#64 then 1 else 0) + lkSlot24CountUsed es

/-- Pure linear-probing insert model for open-addressed `(a, b)` pair sets:
- `some (some dst)`: empty slot at `dst` (`state = 0`) found for insertion (`1u`),
- `some none`: duplicate `(a, b)` already present (`0u`),
- `none`: table full after `cap` probe steps (`2u`). -/
@[expose] def lkObjPsetInsProbeAux (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (mask a b idx : BitVec 64) : Nat → Option (Option (BitVec 64))
  | 0 => none
  | rem + 1 =>
    let e := es.getD idx.toNat (0#64, 0#64, 0#64)
    if e.2.2 = 0#64 then some (some idx)
    else if e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b then some none
    else lkObjPsetInsProbeAux es mask a b ((idx + 1#64) &&& mask) rem

@[expose] def lkObjPsetInsProbe (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (cap a b : BitVec 64) : Option (Option (BitVec 64)) :=
  lkObjPsetInsProbeAux es (cap - 1#64) a b (lkHashPair a b &&& (cap - 1#64)) cap.toNat

@[expose] def lkObjPsetClearedSlots (es : List (BitVec 64 × BitVec 64 × BitVec 64)) :
    List (BitVec 64 × BitVec 64 × BitVec 64) :=
  es.map (fun e => if e.2.2 = 1#64 then (0#64, 0#64, 0#64) else e)

/-- Backing buffer footprint of an `LkObjPtrPairSet`: empty if null, inline `m_initial[16]` if
`entries = s + 24`, or heap-allocated `lkSlot24Array` plus allocator slack tail. -/
@[expose] def lkObjPsetBufFoot (s entries cap : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap : Nat) : Mem 64 → Prop :=
  if entries = 0#64 then emp
  else if entries = s + 24#64 then lkSlot24Array entries es
  else lkSlot24Array entries es ⋆
       region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)

/-- Full 408-byte `LkObjPtrPairSet` struct footprint (header + inline `m_initial[16]` + optional
heap-spilled backing array). -/
@[expose] def lkObjPsetFullMem (s entries cap len : BitVec 64)
    (initEs es : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap : Nat) : Mem 64 → Prop :=
  lkPsetHdrMem s entries cap len ⋆
  (if entries = s + 24#64 then lkSlot24Array (s + 24#64) es
   else lkSlot24Array (s + 24#64) initEs ⋆
        (if entries = 0#64 then emp
         else lkSlot24Array entries es ⋆
              region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)))

/-- External `C0MultiHeap` allocation map carrying `s->entries` whenever heap-spilled. -/
@[expose] def lkObjPsetExt (s entries : BitVec 64) (allocCap : Nat) (ext0 : AllocMap) :
    AllocMap :=
  if entries = 0#64 ∨ entries = s + 24#64 then ext0
  else AllocMap.insert ext0 entries allocCap

/-- Left-to-right RC drop relation across all `LK_SLOT_USED` pairs in `es`. -/
@[expose] def LkObjPsetClearRel (rt : BitVec 64) (H_persist : LkPersistMap)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (m : Mem 64) :
    Nat → LkHeapMap → LkHeapMap → Prop
  | 0, H, H' => H' = H
  | n + 1, H, H' =>
    let idx := es.length - (n + 1)
    let e := es.getD idx (0#64, 0#64, 0#64)
    if e.2.2 = 1#64 then
      ∃ H1 H2, LkDecReady rt H_persist H e.1 H1 m ∧
        LkDecReady rt H_persist H1 e.2.1 H2 m ∧
        LkObjPsetClearRel rt H_persist es m n H2 H'
    else LkObjPsetClearRel rt H_persist es m n H H'

end

private theorem sameRegionsGeom_trans {r1 r2 r3 : List RegionEntry}
    (h1 : SameRegionsGeom r1 r2) (h2 : SameRegionsGeom r2 r3) : SameRegionsGeom r1 r3 := by
  refine ⟨h2.1.trans h1.1, fun k hk1 hk3 => ?_⟩
  have hk2 : k < r2.length := by have := h1.1; omega
  have a := h1.2 k hk1 hk2; have b := h2.2 k hk2 hk3
  exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

private theorem lkSlot24CountUsed_replicate_empty :
    ∀ n : Nat, lkSlot24CountUsed (List.replicate n (0#64, 0#64, 0#64)) = 0
  | 0 => rfl
  | n + 1 => by
      simp only [List.replicate_succ, lkSlot24CountUsed, show (0#64 : BitVec 64) ≠ 1#64 by decide,
        ↓reduceIte, Nat.zero_add]
      exact lkSlot24CountUsed_replicate_empty n

private theorem lkSlot24CountUsed_exists_not_used :
    ∀ (es : List (BitVec 64 × BitVec 64 × BitVec 64)),
      lkSlot24CountUsed es < es.length →
      ∃ (j : Nat) (hj : j < es.length), (es[j]'hj).2.2 ≠ 1#64
  | [], h => by simp [lkSlot24CountUsed] at h
  | e :: es, h => by
      simp only [lkSlot24CountUsed, List.length_cons] at h
      by_cases he : e.2.2 = 1#64
      · simp only [he, ↓reduceIte] at h
        obtain ⟨j, hj, hne⟩ := lkSlot24CountUsed_exists_not_used es (by omega)
        exact ⟨j + 1, by simp; omega, hne⟩
      · exact ⟨0, Nat.zero_lt_succ _, he⟩

private theorem lkSlot24CountUsed_set :
    ∀ (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (i : Nat)
      (e' : BitVec 64 × BitVec 64 × BitVec 64) (hi : i < es.length),
      lkSlot24CountUsed (es.set i e') + (if (es[i]'hi).2.2 = 1#64 then 1 else 0) =
      lkSlot24CountUsed es + (if e'.2.2 = 1#64 then 1 else 0)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | e :: es, 0, e', _ => by
      simp only [List.set_cons_zero, lkSlot24CountUsed, List.getElem_cons_zero]; omega
  | e :: es, i + 1, e', hi => by
      have hi' : i < es.length := by simp at hi; omega
      have ih := lkSlot24CountUsed_set es i e' hi'
      simp only [List.set_cons_succ, lkSlot24CountUsed, List.getElem_cons_succ]
      omega

private theorem lkSlot24CountUsed_append :
    ∀ (xs ys : List (BitVec 64 × BitVec 64 × BitVec 64)),
      lkSlot24CountUsed (xs ++ ys) = lkSlot24CountUsed xs + lkSlot24CountUsed ys
  | [], ys => by simp [lkSlot24CountUsed]
  | x :: xs, ys => by simp [lkSlot24CountUsed, lkSlot24CountUsed_append xs ys, Nat.add_assoc]

private theorem lkSlot24CountUsed_take_succ (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    {i : Nat} (hi : i < es.length) :
    lkSlot24CountUsed (es.take (i + 1)) =
      lkSlot24CountUsed (es.take i) + (if (es[i]'hi).2.2 = 1#64 then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, lkSlot24CountUsed_append]
  simp [lkSlot24CountUsed]

private theorem lkSlot24CountUsed_take_le (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (i : Nat) : lkSlot24CountUsed (es.take i) ≤ lkSlot24CountUsed es := by
  have h := congrArg lkSlot24CountUsed (List.take_append_drop i es)
  rw [lkSlot24CountUsed_append] at h; omega

private theorem nat_testBit_of_ne_zero : ∀ n : Nat, n ≠ 0 → ∃ i : Nat, n.testBit i = true := by
  intro n hne
  exact Classical.byContradiction fun hall => hne <| Nat.eq_of_testBit_eq fun i => by
    rw [Nat.zero_testBit]
    cases h : n.testBit i
    · rfl
    · exact absurd ⟨i, h⟩ hall

private theorem pow2_probe_dist_lt {n eIdx idx : Nat}
    (he : eIdx < n) (hi : idx < n) (hne : idx ≠ eIdx) :
    (eIdx + n - (idx + 1) % n) % n < (eIdx + n - idx) % n := by
  by_cases hlt : idx < eIdx
  · have hmod : (idx + 1) % n = idx + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, show eIdx + n - (idx + 1) = (eIdx - idx - 1) + n by omega,
      show eIdx + n - idx = (eIdx - idx) + n by omega,
      Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases htop : idx + 1 < n
    · rw [Nat.mod_eq_of_lt htop, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · have htopEq : idx + 1 = n := by omega
      rw [htopEq, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt he,
        Nat.mod_eq_of_lt (by omega)]
      omega

private theorem nat_is_pow2_of_and_sub_one_eq_zero :
    ∀ n : Nat, 0 < n → n &&& (n - 1) = 0 → ∃ k : Nat, n = 2 ^ k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos hand
    by_cases h1 : n = 1
    · exact ⟨0, by omega⟩
    · by_cases hodd : n % 2 = 1
      · have hm : 0 < n / 2 := by omega
        obtain ⟨i, hi⟩ := nat_testBit_of_ne_zero (n / 2) (by omega)
        have htb1 : n.testBit (i + 1) = true := by rw [Nat.testBit_succ]; exact hi
        have htb2 : (n - 1).testBit (i + 1) = true := by
          rw [Nat.testBit_succ, show (n - 1) / 2 = n / 2 by omega]; exact hi
        have htbA : (n &&& (n - 1)).testBit (i + 1) = true := by
          rw [Nat.testBit_and, htb1, htb2]; rfl
        rw [hand, Nat.zero_testBit] at htbA; cases htbA
      · have hev : n % 2 = 0 := by omega
        let m := n / 2
        have hm_pos : 0 < m := by omega
        have hm_lt : m < n := by omega
        have hm_and : m &&& (m - 1) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.zero_testBit]
          have h0 := congrArg (fun x => x.testBit (i + 1)) hand
          rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ,
            show (n - 1) / 2 = m - 1 by omega] at h0
          exact h0
        obtain ⟨k, hk⟩ := ih m hm_lt hm_pos hm_and
        exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩

private theorem bv64_and_sub1_eq_mod (x cap : BitVec 64)
    (hne : cap ≠ 0#64) (hpow : (cap &&& (cap - 1#64)) = 0#64) :
    (x &&& (cap - 1#64)).toNat = x.toNat % cap.toNat := by
  have hpos : 0 < cap.toNat := by
    have : cap.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := bv64_sub_toNat hpos
  have handNat : cap.toNat &&& (cap.toNat - 1) = 0 := by
    have h := congrArg BitVec.toNat hpow
    rwa [BitVec.toNat_and, hsub] at h
  obtain ⟨k, hk⟩ := nat_is_pow2_of_and_sub_one_eq_zero cap.toNat hpos handNat
  rw [BitVec.toNat_and, hsub, hk, Nat.and_two_pow_sub_one_eq_mod]

private theorem region_to_slot24Array :
    ∀ (n : Nat) (p : BitVec 64) (cap : Nat) (F : Mem 64 → Prop) (m : Mem 64),
      n * 24 ≤ cap → cap ≤ 2 ^ 64 → (region p cap ⋆ F) m →
      ∃ es : List (BitVec 64 × BitVec 64 × BitVec 64), es.length = n ∧
        (lkSlot24Array p es ⋆ region (p + BitVec.ofNat 64 (n * 24)) (cap - n * 24) ⋆ F) m
  | 0, p, cap, F, m, _, _, hm =>
      ⟨[], rfl, by
        simp only [Nat.zero_mul, BitVec.add_zero, Nat.sub_zero, lkSlot24Array, emp_sep]; exact hm⟩
  | n + 1, p, cap, F, m, hle, hfit, hm => by
      have hsp : region p cap =
          (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
           region (p + 24#64) (cap - 24)) := by
        rw [region_split_at (a := 8) (by omega) hfit,
          region_split_at (p := p + 8#64) (a := 8) (by omega) (by omega),
          region_split_at (p := p + 8#64 + 8#64) (a := 8) (by omega) (by omega),
          show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
          show p + 16#64 + 8#64 = p + 24#64 by bv_omega,
          show cap - 8 - 8 - 8 = cap - 24 by omega]; ac_rfl
      rw [hsp] at hm
      obtain ⟨v0, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
        (sep_cast hm (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) 8 ⋆
          region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m))
      change (cell64 p v0 ⋆ (region (p + 8#64) 8 ⋆
        region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m at hm1
      obtain ⟨v1, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
        (sep_cast hm1 (by ac_rfl) : (region (p + 8#64) 8 ⋆ (cell64 p v0 ⋆
          region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m))
      change (cell64 (p + 8#64) v1 ⋆ (cell64 p v0 ⋆
        region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m at hm2
      obtain ⟨v2, hm3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
        (sep_cast hm2 (by ac_rfl) : (region (p + 16#64) 8 ⋆ (cell64 p v0 ⋆
          cell64 (p + 8#64) v1 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m))
      change (cell64 (p + 16#64) v2 ⋆ (cell64 p v0 ⋆
        cell64 (p + 8#64) v1 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m at hm3
      have hcell : (region (p + 24#64) (cap - 24) ⋆ (lkSlot24Cell p (v0, v1, v2) ⋆ F)) m := by
        unfold lkSlot24Cell; dsimp only; framecalc using hm3
      obtain ⟨es, hes_len, hm4⟩ := region_to_slot24Array n (p + 24#64) (cap - 24)
        (lkSlot24Cell p (v0, v1, v2) ⋆ F) m (by omega) (by omega) hcell
      refine ⟨(v0, v1, v2) :: es, by simp [hes_len], ?_⟩
      rw [lkSlot24Array,
        show p + BitVec.ofNat 64 ((n + 1) * 24) = p + 24#64 + BitVec.ofNat 64 (n * 24) by
          rw [addr_off_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul, Nat.add_comm],
        show cap - (n + 1) * 24 = cap - 24 - n * 24 by omega]
      framecalc using hm4

private theorem slot24Array_to_region :
    ∀ (p : BitVec 64) (es : List (BitVec 64 × BitVec 64 × BitVec 64))
      (F : Mem 64 → Prop) (m : Mem 64), es.length * 24 ≤ 2 ^ 64 →
      (lkSlot24Array p es ⋆ F) m → (region p (es.length * 24) ⋆ F) m
  | p, [], F, m, _, hm => by
      simp only [List.length_nil, Nat.zero_mul, region_zero, lkSlot24Array] at hm ⊢; exact hm
  | p, e :: es, F, m, hfit, hm => by
      simp only [lkSlot24Array] at hm
      have hc : (region p 24 ⋆ (lkSlot24Array (p + 24#64) es ⋆ F)) m := by
        have h1 : ((region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8) ⋆
            (lkSlot24Array (p + 24#64) es ⋆ F)) m := by
          refine sep_mono (P := lkSlot24Cell p e) (fun _ hx => ?_) (sep_cast hm (by ac_rfl))
          unfold lkSlot24Cell at hx
          exact sep_mono2 (sep_mono2 (fun _ => cell64_to_region8) (fun _ => cell64_to_region8))
            (fun _ => cell64_to_region8) _ hx
        rw [region_merge_off (n := 16) (by bv_omega) rfl (by decide),
          region_merge_off (n := 24) (by bv_omega) rfl (by decide)] at h1
        exact h1
      have h2 := slot24Array_to_region (p + 24#64) es (region p 24 ⋆ F) m
        (by simp at hfit; omega) (sep_cast hc (by ac_rfl))
      have h3 : ((region p 24 ⋆ region (p + 24#64) (es.length * 24)) ⋆ F) m :=
        sep_cast h2 (by ac_rfl)
      rw [region_merge_off (n := (e :: es).length * 24) rfl (by simp; omega) hfit] at h3
      exact h3

private theorem mem_set_iff_used {es : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {idx : Nat} {a b : BitVec 64} (hi : idx < es.length) (hnu : (es[idx]'hi).2.2 ≠ 1#64)
    {x y : BitVec 64} :
    (∃ e ∈ es.set idx (a, b, 1#64), e.2.2 = 1#64 ∧ e.1 = x ∧ e.2.1 = y) ↔
    ((x = a ∧ y = b) ∨ ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = x ∧ e.2.1 = y) := by
  constructor
  · rintro ⟨e, he, hst, rfl, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [List.length_set] at hj
    by_cases hji : j = idx
    · subst hji; rw [List.getElem_set_self] at *; exact Or.inl ⟨rfl, rfl⟩
    · rw [List.getElem_set_ne (Ne.symm hji)] at hst ⊢
      exact Or.inr ⟨es[j]'hj, List.getElem_mem hj, hst, rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨e, he, hst, rfl, rfl⟩)
    · refine ⟨(x, y, 1#64), ?_, rfl, rfl, rfl⟩
      have hmem := List.getElem_mem (l := es.set idx (x, y, 1#64)) (n := idx)
        (by rw [List.length_set]; exact hi)
      rw [List.getElem_set_self] at hmem; exact hmem
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hji : j ≠ idx := fun heq => by subst heq; exact hnu hst
      refine ⟨es[j]'hj, ?_, hst, rfl, rfl⟩
      have hset : (es.set idx (a, b, 1#64))[j]'(by rw [List.length_set]; exact hj) = es[j]'hj :=
        List.getElem_set_ne (Ne.symm hji) _
      rw [← hset]; exact List.getElem_mem (by rw [List.length_set]; exact hj)

/-! ## 2. Specifications & WP Proofs: `init`, `rehash`, `contains`, `contains_sym` -/

public section

@[expose] def lkObjPsetInitSpec : Spec [i64] [] :=
  fun (s, ()) m Q _ =>
    ∃ (e0 c0 l0 : BitVec 64)
      (initEs : List (BitVec 64 × BitVec 64 × BitVec 64)) (R : Mem 64 → Prop),
      initEs.length = 16 ∧
      (lkPsetHdrMem s e0 c0 l0 ⋆ lkSlot24Array (s + 24#64) initEs ⋆ R) m ∧
      ∀ m', (lkPsetHdrMem s (s + 24#64) 16#64 0#64 ⋆
        lkSlot24Array (s + 24#64) (List.replicate 16 (0#64, 0#64, 0#64)) ⋆ R) m' → Q () m'

theorem lk_obj_pset_init_wp (Γ : Env) :
    ∀ xs m Q X, lkObjPsetInitSpec xs m Q X → Func.wp Γ lk_obj_pset_init.body xs m Q X := by
  rintro ⟨s, ⟨⟩⟩ m Q X ⟨e0, c0, l0, initEs, R, hlen, hm, hQ⟩
  dsimp only [Func.wp, lk_obj_pset_init, lk_obj_pset_init_body]
  unfold lkPsetHdrMem at hm
  sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64])
        (α := BitVec 64 × List (BitVec 64 × BitVec 64 × BitVec 64))
        (fun st => (st.1, ())) (fun st => 16 - st.1.toNat)
        (fun st => st.1.toNat ≤ 16 ∧ st.2.length = 16 ∧
          ∀ j, j < st.1.toNat → st.2[j]? = some (0#64, 0#64, 0#64))
        (fun st => lkSlot24Array (s + 24#64) st.2)
        (cell64 s e0 ⋆ cell64 (s + 8#64) c0 ⋆ cell64 (s + 16#64) l0 ⋆ R)
        (fun _ hL => hL (0#64, initEs) m ⟨Nat.zero_le _, hlen, fun _ h => by simp at h⟩
          (by framecalc using hm))
        fun _ ⟨i, es'⟩ m1 ⟨hile, helen, hall⟩ hm1 ih => ?_
      dsimp only [Blocks.get] at hile helen hall hm1 ⊢
      by_cases hilt : i.toNat < 16
      · have hult : i.ult 16#64 = true := by simp [BitVec.ult, hilt]
        have hi1 := bv64_add1_of_lt16 i hilt
        have hiB : i.toNat < es'.length := by omega
        obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m1) hiB
          (F := cell64 s e0 ⋆ cell64 (s + 8#64) c0 ⋆ cell64 (s + 16#64) l0 ⋆ R) hm1
        rw [bv64_mul24_eq i (by omega)] at hslot hClose; unfold lkSlot24Cell at hslot
        sym => fsteps; tactic =>
            rename_i m2 hm2
            have hm2' := hClose
              (cell64 s e0 ⋆ cell64 (s + 8#64) c0 ⋆ cell64 (s + 16#64) l0 ⋆ R)
              (0#64, 0#64, 0#64) m2 (by unfold lkSlot24Cell; framecalc using hm2)
            refine ih (i + 1#64, es'.set i.toNat (0#64, 0#64, 0#64)) m2 (by dsimp only; omega)
              ⟨by dsimp only; omega, by simp [helen], fun j hj => by
                dsimp only at hj ⊢; by_cases hji : j = i.toNat
                · subst hji; simp [helen, hilt]
                · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hall j (by omega)⟩
              hm2'
      · have hult : i.ult 16#64 = false := by simp [BitVec.ult, hilt]
        have hesEq := list_eq_replicate_of_all helen (fun j hj => hall j (by omega))
        sym => fsteps; tactic => rw [← hesEq]; unfold lkPsetHdrMem; framecalc

@[expose] def lkObjPsetRehashSpec : Spec [i64, i64, i64] [i64] :=
  fun (mh, s, newCap, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (entries cap len : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (oldAllocCap : Nat) (R : Mem 64 → Prop),
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
        lkSlot24CountUsed es ≤ len.toNat) ∧
      (entries ≠ 0#64 → entries ≠ s + 24#64 →
        cap.toNat * 24 ≤ oldAllocCap ∧ oldAllocCap ≤ 2 ^ 64 ∧ live entries = some oldAllocCap) ∧
      let oldFoot := lkObjPsetBufFoot s entries cap es oldAllocCap
      (MultiHeapInv mh regs live ⋆ lkPsetHdrMem s entries cap len ⋆ oldFoot ⋆ R) m ∧
      ∀ ok m',
        ((ok = 0#64 ∧
          (newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
           0x08000000 < newCap.toNat ∨ newCap.toNat ≤ len.toNat ∨
           MultiMayOom regs (newCap.toNat * 24)) ∧
          (MultiHeapInv mh regs live ⋆ lkPsetHdrMem s entries cap len ⋆ oldFoot ⋆ R) m') ∨
         (ok = 1#64 ∧ newCap ≠ 0#64 ∧ (newCap &&& (newCap - 1#64)) = 0#64 ∧
          newCap.toNat ≤ 0x08000000 ∧ len.toNat < newCap.toNat ∧
          ∃ (regs' : List RegionEntry) (ne : BitVec 64)
            (newEs : List (BitVec 64 × BitVec 64 × BitVec 64)) (newAllocCap : Nat),
            let live' :=
              if entries = 0#64 ∨ entries = s + 24#64 then AllocMap.insert live ne newAllocCap
              else (AllocMap.insert live ne newAllocCap).erase entries
            let oldPostFoot :=
              if entries ≠ 0#64 ∧ entries = s + 24#64 then lkSlot24Array entries es else emp
            SameRegionsGeom regs regs' ∧ ne ≠ 0#64 ∧ ne.toNat % 16 = 0 ∧
            live ne = none ∧ newCap.toNat * 24 ≤ newAllocCap ∧ newAllocCap ≤ 2 ^ 64 ∧
            newEs.length = newCap.toNat ∧
            lkSlot24CountUsed newEs = (if entries = 0#64 then 0 else lkSlot24CountUsed es) ∧
            (∀ e ∈ newEs, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
            (∀ a b, (∃ e ∈ newEs, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b) ↔
              (entries ≠ 0#64 ∧ ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b)) ∧
            (MultiHeapInv mh regs' live' ⋆ lkPsetHdrMem s ne newCap len ⋆ oldPostFoot ⋆
             lkSlot24Array ne newEs ⋆
             region (ne + BitVec.ofNat 64 (newCap.toNat * 24))
               (newAllocCap - newCap.toNat * 24) ⋆ R) m')) →
        Q (ok, ()) m'

theorem lk_obj_pset_rehash_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkObjPsetRehashSpec xs m Q X → Func.wp Γ lk_obj_pset_rehash.body xs m Q X := by
  rintro ⟨mh, s, newCap, ⟨⟩⟩ m Q X
    ⟨regs, live, entries, cap, len, es, oldAllocCap, R, hes, hold, hm, hQ⟩
  dsimp only [Func.wp, lk_obj_pset_rehash, lk_obj_pset_rehash_body]
  let oldFoot := lkObjPsetBufFoot s entries cap es oldAllocCap
  unfold lkPsetHdrMem at hm
  by_cases hnc0 : newCap = 0#64
  · subst hnc0; sym => fsteps; tactic =>
      left; exact ⟨rfl, Or.inl rfl, by unfold lkPsetHdrMem; framecalc using hm⟩
  · by_cases hpow : (newCap &&& (newCap - 1#64)) ≠ 0#64
    · sym => fsteps; tactic =>
        left; exact ⟨rfl, Or.inr (Or.inl hpow), by unfold lkPsetHdrMem; framecalc using hm⟩
    · have hpow0 : (newCap &&& (newCap - 1#64)) = 0#64 := Classical.not_not.mp hpow
      by_cases hbig : 0x08000000 < newCap.toNat
      · have hugt : (0x08000000#64 : BitVec 64).ult newCap = true := by simp [BitVec.ult, hbig]
        sym => fsteps; tactic =>
          left; exact ⟨rfl, Or.inr (Or.inr (Or.inl hbig)),
            by unfold lkPsetHdrMem; framecalc using hm⟩
      · have hugt : (0x08000000#64 : BitVec 64).ult newCap = false := by simp [BitVec.ult, hbig]
        by_cases hle : newCap.toNat ≤ len.toNat
        · have hule : newCap.ule len = true := by simp [BitVec.ule, hle]
          sym => fsteps; tactic =>
            left; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hle))),
              by unfold lkPsetHdrMem; framecalc using hm⟩
        · have hule : newCap.ule len = false := by simp [BitVec.ule, hle]
          have hnc_le : newCap.toNat ≤ 0x08000000 := by omega
          have hlen_lt : len.toNat < newCap.toNat := by omega
          have hmul24 : (newCap * (24 : BitVec 64)).toNat = newCap.toNat * 24 := by
            rw [BitVec.toNat_mul, show (24 : BitVec 64).toNat = 24 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; refine hMalloc _ _ _ _ ?_
              dsimp only [c0MheapMallocSpec, vals, Arg.val]
              refine ⟨regs, live, cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
                cell64 (s + 16#64) len ⋆ oldFoot ⋆ R,
                by dsimp only [oldFoot]; framecalc using hm, fun raw m1 hres => ?_⟩
              rcases hres with ⟨rfl, hoom, hm1⟩ |
                ⟨regs1, newAllocCap, hgeom1, hrawNe, hrawAl, hrawLe, _, _, _, hrawFit, hrawNone,
                  hm1⟩
              · rw [hmul24] at hoom
                sym => fsteps; tactic =>
                  left; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr hoom))),
                    by unfold lkPsetHdrMem; dsimp only [oldFoot] at hm1; framecalc using hm1⟩
              · rw [hmul24] at hrawLe
                let newTail := region (raw + BitVec.ofNat 64 (newCap.toNat * 24))
                  (newAllocCap - newCap.toNat * 24)
                let F1 := MultiHeapInv mh regs1 (AllocMap.insert live raw newAllocCap) ⋆
                  cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
                  oldFoot ⋆ newTail ⋆ R
                obtain ⟨ne0, hne0_len, hm1a⟩ := region_to_slot24Array newCap.toNat raw newAllocCap
                  (MultiHeapInv mh regs1 (AllocMap.insert live raw newAllocCap) ⋆
                   cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
                   oldFoot ⋆ R) m1 hrawLe (by omega) (sep_cast hm1 (by ac_rfl))
                sym => fsteps_nogrp; ftactic =>
                    refine wp_while_record (ts := [i64])
                      (α := BitVec 64 × List (BitVec 64 × BitVec 64 × BitVec 64))
                      (fun st => (st.1, ())) (fun st => newCap.toNat - st.1.toNat)
                      (fun st => st.1.toNat ≤ newCap.toNat ∧ st.2.length = newCap.toNat ∧
                        ∀ j, j < st.1.toNat → st.2[j]? = some (0#64, 0#64, 0#64))
                      (fun st => lkSlot24Array raw st.2) F1
                      (fun _ hL => hL (0#64, ne0) m1
                        ⟨Nat.zero_le _, hne0_len, fun _ h => by simp at h⟩
                        (by dsimp only [F1, newTail]; framecalc using hm1a))
                      fun _ ⟨i, neCur⟩ m2 ⟨hile, hnelen, hall⟩ hm2 ih => ?_
                    dsimp only [Blocks.get] at hile hnelen hall hm2 ⊢
                    by_cases hilt : i.toNat < newCap.toNat
                    · have hult : i.ult newCap = true := by simp [BitVec.ult, hilt]
                      have hi1 := bv64_add1_toNat (a := i) (by omega)
                      have hiB : i.toNat < neCur.length := by omega
                      obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m2) hiB hm2
                      rw [bv64_mul24_eq i (by omega)] at hslot hClose
                      unfold lkSlot24Cell at hslot
                      sym => fsteps; tactic =>
                          rename_i m3 hm3
                          have hm3' := hClose F1 (0#64, 0#64, 0#64) m3
                            (by unfold lkSlot24Cell; framecalc using hm3)
                          refine ih (i + 1#64, neCur.set i.toNat (0#64, 0#64, 0#64)) m3
                            (by dsimp only; omega)
                            ⟨by dsimp only; omega, by simp [hnelen], fun j hj => by
                              dsimp only at hj ⊢; by_cases hji : j = i.toNat
                              · subst hji; simp [hnelen, hilt]
                              · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hall j (by omega)⟩
                            hm3'
                    · have hult : i.ult newCap = false := by simp [BitVec.ult, hilt]
                      have hneEq := list_eq_replicate_of_all hnelen (fun j hj => hall j (by omega))
                      subst hneEq
                      let neInit := List.replicate newCap.toNat (0#64, 0#64, 0#64)
                      dsimp only [F1] at hm2
                      sym => fsteps_nogrp; ftactic =>
                          refine wp_join_group
                            (fun _ mJ => ∃ (regsJ : List RegionEntry)
                              (neJ : List (BitVec 64 × BitVec 64 × BitVec 64)),
                              let liveJ :=
                                if entries = 0#64 ∨ entries = s + 24#64 then
                                  AllocMap.insert live raw newAllocCap
                                else (AllocMap.insert live raw newAllocCap).erase entries
                              let oldPostFoot :=
                                if entries ≠ 0#64 ∧ entries = s + 24#64 then
                                  lkSlot24Array entries es
                                else emp
                              SameRegionsGeom regs regsJ ∧ neJ.length = newCap.toNat ∧
                              lkSlot24CountUsed neJ =
                                (if entries = 0#64 then 0 else lkSlot24CountUsed es) ∧
                              (∀ e ∈ neJ, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
                              (∀ a b, (∃ e ∈ neJ, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b) ↔
                                (entries ≠ 0#64 ∧ ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b)) ∧
                              (MultiHeapInv mh regsJ liveJ ⋆ cell64 s entries ⋆
                               cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆ oldPostFoot ⋆
                               lkSlot24Array raw neJ ⋆ newTail ⋆ R) mJ)
                            (fun _ _ mJ ⟨regsJ, neJ, hgeomJ, hlenJ, hcntJ, hstJ, hmemJ, hmJ⟩ => ?_)
                            (fun J hJ => ?_)
                          · sym => fsteps; tactic =>
                                rename_i mEnd hmEnd
                                right; refine ⟨rfl, hnc0, hpow0, hnc_le, hlen_lt,
                                  regsJ, raw, neJ, newAllocCap, hgeomJ, hrawNe, hrawAl, hrawNone,
                                  hrawLe, by omega, hlenJ, hcntJ, hstJ, hmemJ, ?_⟩
                                unfold lkPsetHdrMem; dsimp only [newTail] at hmEnd
                                framecalc using hmEnd
                          · by_cases he0 : entries = 0#64
                            · subst he0
                              dsimp only [oldFoot, lkObjPsetBufFoot] at hm2
                              simp only [↓reduceIte, sep_emp] at hm2
                              sym => fsteps; tactic =>
                                  refine ⟨regs1, neInit, hgeom1, List.length_replicate,
                                    lkSlot24CountUsed_replicate_empty _,
                                    fun e he => Or.inl (by
                                      have := List.eq_of_mem_replicate he; subst this; rfl),
                                    fun a b => ⟨fun ⟨e, he, hst, _⟩ => by
                                      have := List.eq_of_mem_replicate he; subst this
                                      exact absurd hst (by decide),
                                      fun ⟨hc, _⟩ => absurd rfl hc⟩, ?_⟩
                                  simp only [not_true_eq_false, false_and, true_or,
                                    ↓reduceIte, sep_emp]
                                  framecalc using hm2
                            · have ⟨hesLen, hcapLt, hcntLe⟩ := hes he0
                              let Floop := MultiHeapInv mh regs1
                                (AllocMap.insert live raw newAllocCap) ⋆
                                cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
                                oldFoot ⋆ newTail ⋆ R
                              sym => fsteps_nogrp; ftactic =>
                                  refine wp_while_record (ts := [i64])
                                    (α := BitVec 64 × List (BitVec 64 × BitVec 64 × BitVec 64))
                                    (fun st => (st.1, ())) (fun st => cap.toNat - st.1.toNat)
                                    (fun st => st.1.toNat ≤ cap.toNat ∧ st.2.length = newCap.toNat ∧
                                      lkSlot24CountUsed st.2 =
                                        lkSlot24CountUsed (es.take st.1.toNat) ∧
                                      (∀ e ∈ st.2, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
                                      (∀ a b, (∃ e ∈ st.2, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b) ↔
                                        (∃ e ∈ es.take st.1.toNat,
                                          e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b)))
                                    (fun st => lkSlot24Array raw st.2) Floop
                                    (fun _ hL => hL (0#64, neInit) m2
                                      ⟨Nat.zero_le _, List.length_replicate,
                                        by simp [neInit, lkSlot24CountUsed_replicate_empty,
                                          lkSlot24CountUsed],
                                        fun e he => Or.inl (by
                                          have := List.eq_of_mem_replicate he; subst this; rfl),
                                        fun a b => ⟨fun ⟨e, he, hst, _⟩ => by
                                          have := List.eq_of_mem_replicate he; subst this
                                          exact absurd hst (by decide),
                                          fun ⟨_, he, _⟩ => by simp at he⟩⟩
                                      (by dsimp only [Floop]; framecalc using hm2))
                                    fun _ ⟨i, neC⟩ m3 ⟨hile, hnelen, hcnt, hst, hmem⟩ hm3 ih => ?_
                                  dsimp only [Blocks.get] at hile hnelen hcnt hst hmem hm3 ⊢
                                  by_cases hilt : i.toNat < cap.toNat
                                  · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
                                    have hi1 := bv64_add1_toNat (a := i) (by omega)
                                    have hiB : i.toNat < es.length := by omega
                                    have hOldSplit : ∃ Rold,
                                        (lkSlot24Cell (entries + i * 24#64) (es[i.toNat]'hiB) ⋆
                                          Rold) m3 := by
                                      dsimp only [Floop, oldFoot, lkObjPsetBufFoot] at hm3
                                      simp only [he0, ↓reduceIte] at hm3
                                      by_cases h24 : entries = s + 24#64
                                      · simp only [h24, ↓reduceIte] at hm3
                                        obtain ⟨R', hs, _⟩ := lkSlot24Array_focus_frame
                                          (base := entries) (m := m3) hiB
                                          (F := lkSlot24Array raw neC ⋆
                                            MultiHeapInv mh regs1
                                              (AllocMap.insert live raw newAllocCap) ⋆
                                            cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
                                            cell64 (s + 16#64) len ⋆ newTail ⋆ R)
                                          (by framecalc using hm3)
                                        rw [bv64_mul24_eq i (by omega)] at hs
                                        exact ⟨R' ⋆ (lkSlot24Array raw neC ⋆
                                          MultiHeapInv mh regs1
                                            (AllocMap.insert live raw newAllocCap) ⋆
                                          cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
                                          cell64 (s + 16#64) len ⋆ newTail ⋆ R),
                                          sep_cast hs (by ac_rfl)⟩
                                      · simp only [h24, ↓reduceIte] at hm3
                                        obtain ⟨R', hs, _⟩ := lkSlot24Array_focus_frame
                                          (base := entries) (m := m3) hiB
                                          (F := lkSlot24Array raw neC ⋆
                                            MultiHeapInv mh regs1
                                              (AllocMap.insert live raw newAllocCap) ⋆
                                            cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
                                            cell64 (s + 16#64) len ⋆
                                            region (entries + BitVec.ofNat 64 (cap.toNat * 24))
                                              (oldAllocCap - cap.toNat * 24) ⋆
                                            newTail ⋆ R)
                                          (by framecalc using hm3)
                                        rw [bv64_mul24_eq i (by omega)] at hs
                                        exact ⟨R' ⋆ (lkSlot24Array raw neC ⋆
                                          MultiHeapInv mh regs1
                                            (AllocMap.insert live raw newAllocCap) ⋆
                                          cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
                                          cell64 (s + 16#64) len ⋆
                                          region (entries + BitVec.ofNat 64 (cap.toNat * 24))
                                            (oldAllocCap - cap.toNat * 24) ⋆
                                          newTail ⋆ R),
                                          sep_cast hs (by ac_rfl)⟩
                                    obtain ⟨Rold, hslotOld⟩ := hOldSplit
                                    unfold lkSlot24Cell at hslotOld
                                    sym => fsteps_nogrp; ftactic =>
                                        refine wp_join_group
                                          (fun _ mN => ∃ neN, neN.length = newCap.toNat ∧
                                            lkSlot24CountUsed neN =
                                              lkSlot24CountUsed (es.take (i.toNat + 1)) ∧
                                            (∀ e ∈ neN, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
                                            (∀ a b,
                                              (∃ e ∈ neN, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b) ↔
                                              (∃ e ∈ es.take (i.toNat + 1),
                                                e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b)) ∧
                                            (lkSlot24Array raw neN ⋆ Floop) mN)
                                          (fun _ _ mN ⟨neN, hlnN, hcnN, hstN, hmmN, hmN⟩ => ?_)
                                          (fun JN hJN => ?_)
                                        · sym => fsteps; tactic =>
                                              exact ih (i + 1#64, neN) mN (by dsimp only; omega)
                                                ⟨by dsimp only; omega, hlnN,
                                                  by simpa [hi1] using hcnN, hstN,
                                                  by simpa [hi1] using hmmN⟩ hmN
                                        · by_cases hused : (es[i.toNat]'hiB).2.2 = 1#64
                                          · have hcntLt : lkSlot24CountUsed neC < neC.length := by
                                              have h1 := lkSlot24CountUsed_take_succ es hiB
                                              have h2 := lkSlot24CountUsed_take_le es (i.toNat + 1)
                                              simp only [hused, ↓reduceIte] at h1; omega
                                            obtain ⟨eIdx, heIdx, hneU⟩ :=
                                              lkSlot24CountUsed_exists_not_used neC hcntLt
                                            have heIdxLt : eIdx < newCap.toNat := by omega
                                            sym => fsteps_nogrp; ftactic =>
                                                apply wp_call_of_spec; refine hPair _ _ _ _ ?_
                                                dsimp only [lkHashPairSpec, vals, Arg.val]
                                                sym => fsteps_nogrp; ftactic =>
                                                    let pa := (es[i.toNat]'hiB).1
                                                    let pb := (es[i.toNat]'hiB).2.1
                                                    refine wp_while_record_pure (ts := [i64])
                                                      (α := BitVec 64) (fun idx => (idx, ()))
                                                      (fun idx =>
                                                        (eIdx + newCap.toNat - idx.toNat) %
                                                          newCap.toNat)
                                                      (fun idx => idx.toNat < newCap.toNat)
                                                      (fun _ hL =>
                                                        hL (lkHashPair pa pb &&& (newCap - 1#64))
                                                          (bv64_and_sub1_lt _ _ hnc0))
                                                      fun _ idx hiltIdx ihIdx => ?_
                                                    dsimp only [Blocks.get] at hiltIdx ⊢
                                                    have hidxB : idx.toNat < neC.length := by omega
                                                    obtain ⟨Rne, hslotNe, hCloseNe⟩ :=
                                                      lkSlot24Array_focus_frame (m := m3) hidxB hm3
                                                    rw [bv64_mul24_eq idx (by omega)] at hslotNe
                                                    rw [bv64_mul24_eq idx (by omega)] at hCloseNe
                                                    unfold lkSlot24Cell at hslotNe
                                                    by_cases hst1 :
                                                        (neC[idx.toNat]'hidxB).2.2 = 1#64
                                                    · have hneE : idx.toNat ≠ eIdx := fun heq => by
                                                        subst heq; exact hneU hst1
                                                      have hidx1 : (idx + 1#64).toNat =
                                                          idx.toNat + 1 :=
                                                        bv64_add1_toNat (by omega)
                                                      have hmod := bv64_and_sub1_eq_mod
                                                        (idx + 1#64) newCap hnc0 hpow0
                                                      rw [hidx1] at hmod
                                                      have hdist :
                                                          (eIdx + newCap.toNat -
                                                            ((idx + 1#64) &&&
                                                              (newCap - 1#64)).toNat) %
                                                            newCap.toNat <
                                                          (eIdx + newCap.toNat - idx.toNat) %
                                                            newCap.toNat := by
                                                        rw [hmod]
                                                        exact pow2_probe_dist_lt
                                                          heIdxLt hiltIdx hneE
                                                      sym =>
                                                        fsteps
                                                        · tactic => exact hdist
                                                        · tactic => exact bv64_and_sub1_lt _ _ hnc0
                                                    · sym => fsteps; tactic =>
                                                          rename_i m4 hm4
                                                          have hm4' := hCloseNe Floop (pa, pb, 1#64)
                                                            m4 (by
                                                              unfold lkSlot24Cell
                                                              framecalc using hm4)
                                                          have hcs := lkSlot24CountUsed_set neC
                                                            idx.toNat (pa, pb, 1#64) hidxB
                                                          simp only [hst1, ↓reduceIte] at hcs
                                                          have hts := lkSlot24CountUsed_take_succ
                                                            es hiB
                                                          simp only [hused, ↓reduceIte] at hts
                                                          refine ⟨neC.set idx.toNat (pa, pb, 1#64),
                                                            by simp [hnelen], by omega,
                                                            fun e he => by
                                                              obtain ⟨j, hj, rfl⟩ :=
                                                                List.getElem_of_mem he
                                                              rw [List.length_set] at hj
                                                              by_cases hji : j = idx.toNat
                                                              · subst hji; simp
                                                              · rw [List.getElem_set_ne
                                                                  (Ne.symm hji)]
                                                                exact hst _ (List.getElem_mem hj),
                                                            fun a b => by
                                                              rw [mem_set_iff_used hidxB hst1,
                                                                hmem a b, List.take_add_one,
                                                                List.getElem?_eq_getElem hiB,
                                                                Option.toList_some]
                                                              constructor
                                                              · rintro (⟨rfl, rfl⟩ |
                                                                  ⟨e, he, h1, h2, h3⟩)
                                                                · exact ⟨es[i.toNat]'hiB,
                                                                    List.mem_append_right _
                                                                      List.mem_cons_self,
                                                                    hused, rfl, rfl⟩
                                                                · exact ⟨e, List.mem_append_left _
                                                                    he, h1, h2, h3⟩
                                                              · rintro ⟨e, he, h1, h2, h3⟩
                                                                rcases List.mem_append.mp he with
                                                                  hL | hR
                                                                · exact Or.inr ⟨e, hL, h1, h2, h3⟩
                                                                · rw [List.mem_singleton] at hR
                                                                  subst hR; exact Or.inl
                                                                    ⟨h2.symm, h3.symm⟩,
                                                            hm4'⟩
                                          · sym => fsteps; tactic =>
                                                have hts := lkSlot24CountUsed_take_succ es hiB
                                                simp only [hused, ↓reduceIte] at hts
                                                refine ⟨neC, hnelen, by omega, hst, fun a b => by
                                                  rw [hmem a b, List.take_add_one,
                                                    List.getElem?_eq_getElem hiB,
                                                    Option.toList_some]
                                                  constructor
                                                  · rintro ⟨e, he, h1, h2, h3⟩
                                                    exact ⟨e, List.mem_append_left _ he, h1, h2, h3⟩
                                                  · rintro ⟨e, he, h1, h2, h3⟩
                                                    rcases List.mem_append.mp he with hL | hR
                                                    · exact ⟨e, hL, h1, h2, h3⟩
                                                    · rw [List.mem_singleton] at hR; subst hR
                                                      exact absurd h1 hused,
                                                  hm3⟩
                                  · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
                                    have hiCap : i.toNat = cap.toNat := by omega
                                    have htakeAll : es.take i.toNat = es := by
                                      rw [hiCap, ← hesLen, List.take_length]
                                    rw [htakeAll] at hcnt hmem
                                    dsimp only [Floop, oldFoot, lkObjPsetBufFoot] at hm3
                                    simp only [he0, ↓reduceIte] at hm3
                                    by_cases h24 : entries = s + 24#64
                                    · simp only [h24, ↓reduceIte] at hm3
                                      have h24ne0 : s + 24#64 ≠ 0#64 := h24 ▸ he0
                                      sym => fsteps; tactic =>
                                          refine ⟨regs1, neC, hgeom1, hnelen, by simp [he0, hcnt],
                                            hst, fun a b => by simp [he0, hmem a b], ?_⟩
                                          simp only [h24, h24ne0, not_false_eq_true, and_self,
                                            or_true, ↓reduceIte]
                                          framecalc using hm3
                                    · simp only [h24, ↓reduceIte] at hm3
                                      have ⟨hcapLe, holdFit, hliveOld⟩ := hold he0 h24
                                      have hneEntries : raw ≠ entries := fun heq => by
                                        subst heq; rw [hrawNone] at hliveOld; nomatch hliveOld
                                      have hm3_reg : (region entries oldAllocCap ⋆
                                          (MultiHeapInv mh regs1
                                            (AllocMap.insert live raw newAllocCap) ⋆
                                           cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
                                           cell64 (s + 16#64) len ⋆ lkSlot24Array raw neC ⋆
                                           newTail ⋆ R)) m3 := by
                                        have h1 := slot24Array_to_region entries es
                                          (region (entries + BitVec.ofNat 64 (cap.toNat * 24))
                                            (oldAllocCap - cap.toNat * 24) ⋆
                                           MultiHeapInv mh regs1
                                             (AllocMap.insert live raw newAllocCap) ⋆
                                           cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
                                           cell64 (s + 16#64) len ⋆ lkSlot24Array raw neC ⋆
                                           newTail ⋆ R) m3 (by omega) (by framecalc using hm3)
                                        rw [hesLen] at h1
                                        have h2 : ((region entries (cap.toNat * 24) ⋆
                                            region (entries + BitVec.ofNat 64 (cap.toNat * 24))
                                              (oldAllocCap - cap.toNat * 24)) ⋆
                                            (MultiHeapInv mh regs1
                                              (AllocMap.insert live raw newAllocCap) ⋆
                                             cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
                                             cell64 (s + 16#64) len ⋆ lkSlot24Array raw neC ⋆
                                             newTail ⋆ R)) m3 := sep_cast h1 (by ac_rfl)
                                        rw [region_merge_off (n := oldAllocCap) rfl
                                          (by omega) holdFit] at h2
                                        exact h2
                                      sym => fsteps; ftactic =>
                                          apply wp_call_of_spec; refine hFree _ _ _ _ ?_
                                          dsimp only [c0MheapFreeSpec, vals, Arg.val]
                                          refine ⟨regs1, AllocMap.insert live raw newAllocCap,
                                            cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
                                            cell64 (s + 16#64) len ⋆ lkSlot24Array raw neC ⋆
                                            newTail ⋆ R, ?_⟩
                                          simp only [he0, ↓reduceIte]
                                          refine ⟨oldAllocCap,
                                            by rw [AllocMap.insert_ne _ (Ne.symm hneEntries)]
                                               exact hliveOld,
                                            by framecalc using hm3_reg,
                                            fun regs2 m4 hgeom2 hm4 => ?_⟩
                                          sym => fsteps; tactic =>
                                              refine ⟨regs2, neC,
                                                sameRegionsGeom_trans hgeom1 hgeom2, hnelen,
                                                by simp [he0, hcnt], hst,
                                                fun a b => by simp [he0, hmem a b], ?_⟩
                                              simp only [he0, h24, and_false, or_self,
                                                ↓reduceIte, sep_emp]
                                              framecalc using hm4

@[expose] def lkObjPsetContainsSpec : Spec [i64, i64, i64] [i32] :=
  lkPsetContainsSpec

@[expose] def lkObjPsetContainsSymSpec : Spec [i64, i64, i64] [i32] :=
  fun (s, a, b, ()) m Q X =>
    let lo := if a.toNat ≤ b.toNat then a else b
    let hi := if a.toNat ≤ b.toNat then b else a
    lkObjPsetContainsSpec (s, lo, hi, ()) m Q X

theorem lk_obj_pset_contains_wp (Γ : Env) (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec) :
    ∀ xs m Q X, lkObjPsetContainsSpec xs m Q X →
      Func.wp Γ lk_obj_pset_contains.body xs m Q X := by
  rintro ⟨s, a, b, ⟨⟩⟩ m Q X ⟨entries, cap, len, es, R, hlen, hm, hQ⟩
  dsimp only [Func.wp, lk_obj_pset_contains, lk_obj_pset_contains_body]
  unfold lkPsetHdrMem at hm
  by_cases hc0 : cap = 0#64
  · subst hc0; simp only [true_or, ↓reduceIte, Bool.false_eq_true] at hQ; sym => fsteps
  · by_cases he0 : entries = 0#64
    · subst he0; simp only [or_true, ↓reduceIte, Bool.false_eq_true] at hQ; sym => fsteps
    · have hne : ¬ (cap = 0#64 ∨ entries = 0#64) := fun h => h.elim hc0 he0
      simp only [hne, ↓reduceIte] at hm hQ
      have ⟨hesLen, hcapLt⟩ := hlen hc0 he0
      sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; refine hPair _ _ _ _ ?_; dsimp only [lkHashPairSpec, vals, Arg.val]
          sym => fsteps_nogrp; ftactic =>
              let target := lkPsetProbeAux es (cap - 1#64) a b
                (lkHashPair a b &&& (cap - 1#64)) cap.toNat
              refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                (fun st => (st.1, st.2, ())) (fun st => cap.toNat - st.2.toNat)
                (fun st => st.2.toNat ≤ cap.toNat ∧ st.1.toNat < cap.toNat ∧
                  lkPsetProbeAux es (cap - 1#64) a b st.1 (cap.toNat - st.2.toNat) = target)
                (fun _ hL => hL (lkHashPair a b &&& (cap - 1#64), 0#64)
                  ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc0, rfl⟩)
                fun _ ⟨idx, step⟩ ⟨hsle, hilt, hpr⟩ ih => ?_
              dsimp only [Blocks.get] at hsle hilt hpr ⊢
              by_cases hslt : step.toNat < cap.toNat
              · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
                have hidxB : idx.toNat < es.length := by omega
                obtain ⟨R', hslot, _⟩ := lkSlot24Array_focus_frame (m := m) hidxB
                  (F := cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆ R)
                  (by framecalc using hm)
                rw [bv64_mul24_eq idx (by omega)] at hslot; unfold lkSlot24Cell at hslot
                have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
                rw [hrem] at hpr; unfold lkPsetProbeAux at hpr; rw [getD_eq_getElem hidxB] at hpr
                by_cases hst0 : (es[idx.toNat]'hidxB).2.2 = 0#64
                · simp only [hst0, ↓reduceIte] at hpr
                  change Q (if target = true then 1#32 else 0#32, ()) m at hQ
                  rw [← hpr] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ; sym => fsteps
                · simp only [hst0, ↓reduceIte] at hpr
                  sym => fsteps_nogrp; ftactic =>
                      refine wp_join_group
                        (fun _ mJ => mJ = m ∧
                          lkPsetProbeAux es (cap - 1#64) a b ((idx + 1#64) &&& (cap - 1#64))
                            (cap.toNat - (step.toNat + 1)) = target)
                        (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J hJ => ?_)
                      · subst hmJ
                        have hs1 := bv64_add1_toNat (a := step) (by omega)
                        sym => fsteps; tactic =>
                            exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64)
                              (by dsimp only; omega)
                              ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc0,
                                by simpa [hs1] using hpr'⟩
                      · by_cases hst1 : (es[idx.toNat]'hidxB).2.2 = 1#64
                        · by_cases ha : (es[idx.toNat]'hidxB).1 = a
                          · by_cases hb : (es[idx.toNat]'hidxB).2.1 = b
                            · simp only [hst1, ha, hb, and_self, ↓reduceIte] at hpr
                              change Q (if target = true then 1#32 else 0#32, ()) m at hQ
                              rw [← hpr] at hQ; simp only [↓reduceIte] at hQ; sym => fsteps
                            · simp only [hst1, ha, hb, and_false, ↓reduceIte] at hpr
                              sym => fsteps; tactic => exact ⟨rfl, hpr⟩
                          · simp only [hst1, ha, false_and, and_false, ↓reduceIte] at hpr
                            sym => fsteps; tactic => exact ⟨rfl, hpr⟩
                        · simp only [hst1, false_and, ↓reduceIte] at hpr
                          sym => fsteps; tactic => exact ⟨rfl, hpr⟩
              · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
                have hzero : cap.toNat - step.toNat = 0 := by omega
                rw [hzero] at hpr; unfold lkPsetProbeAux at hpr
                change Q (if target = true then 1#32 else 0#32, ()) m at hQ
                rw [← hpr] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ; sym => fsteps

theorem lk_obj_pset_contains_sym_wp (Γ : Env)
    (hCont : Γ.Has "lk_obj_pset_contains" lkObjPsetContainsSpec) :
    ∀ xs m Q X, lkObjPsetContainsSymSpec xs m Q X →
      Func.wp Γ lk_obj_pset_contains_sym.body xs m Q X := by
  rintro ⟨s, a, b, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lk_obj_pset_contains_sym, lk_obj_pset_contains_sym_body]
  unfold lkObjPsetContainsSymSpec at hspec
  by_cases hle : a.toNat ≤ b.toNat
  · have hule : a.ule b = true := by simp [BitVec.ule, hle]
    simp only [hle, ↓reduceIte] at hspec
    sym => fsteps; ftactic =>
        apply wp_call_of_spec; refine hCont _ _ _ _ ?_; dsimp only [vals, Arg.val]; exact hspec
  · have hule : a.ule b = false := by simp [BitVec.ule, hle]
    simp only [hle, ↓reduceIte] at hspec
    sym => fsteps; ftactic =>
        apply wp_call_of_spec; refine hCont _ _ _ _ ?_; dsimp only [vals, Arg.val]; exact hspec

end

/-! ## 3. `LkTwoZoneExtInv` Helpers for `LkObjPtrPairSet` -/

private theorem lkObjPsetBufFoot_mem_base {s entries cap : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat}
    (he0 : entries ≠ 0#64) (h24 : entries ≠ s + 24#64)
    (hpos : 0 < allocCap) (hlen : es.length = cap.toNat) {mB : Mem 64}
    (hm : lkObjPsetBufFoot s entries cap es allocCap mB) : entries ∈ mB := by
  unfold lkObjPsetBufFoot at hm; rw [ite_eq_right he0, ite_eq_right h24] at hm
  by_cases hc : 0 < cap.toNat
  · exact sep_mem_of_left hm (fun _ => mem_dom_of_lkSlot24Array_pos (by omega))
  · have hc0 : cap.toNat = 0 := by omega
    rw [hc0, Nat.zero_mul, BitVec.add_zero, Nat.sub_zero] at hm
    exact sep_mem_of_left (sep_cast hm (sep_comm _ _)) (fun _ => mem_dom_of_region_pos hpos)

private theorem lkObjPsetExt_framed {s entries cap len : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat}
    {ext0 : AllocMap} {R : Mem 64 → Prop} (hfr : LkExtFramed ext0 R)
    (hpos : entries ≠ 0#64 → entries ≠ s + 24#64 → 0 < allocCap ∧ es.length = cap.toNat) :
    LkExtFramed (lkObjPsetExt s entries allocCap ext0)
      (lkPsetHdrMem s entries cap len ⋆ lkObjPsetBufFoot s entries cap es allocCap ⋆ R) := by
  unfold lkObjPsetExt
  by_cases h0 : entries = 0#64 ∨ entries = s + 24#64
  · rw [ite_eq_left h0]; exact lkExtFramed_sep_right hfr
  · rw [ite_eq_right h0]
    have he0 : entries ≠ 0#64 := fun h => h0 (Or.inl h)
    have h24 : entries ≠ s + 24#64 := fun h => h0 (Or.inr h)
    have ⟨hp, hl⟩ := hpos he0 h24
    intro q c hqc mF hmF
    have h1 : (lkObjPsetBufFoot s entries cap es allocCap ⋆
        (lkPsetHdrMem s entries cap len ⋆ R)) mF := sep_cast hmF (by ac_rfl)
    exact lkExtFramed_insert (cap := allocCap)
      (fun _ hm => lkObjPsetBufFoot_mem_base he0 h24 hp hl hm)
      (lkExtFramed_sep_right hfr) q c hqc mF h1

private theorem lkObjPsetRehashSpec_twoZoneExt {rt s newCap : BitVec 64}
    {H_heap : LkHeapMap} {H_persist : LkPersistMap} {ext0 : AllocMap}
    {entries cap len : BitVec 64} {es : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {oldAllocCap : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Qpost : Post [i64]} {X : XPost}
    (hfr : LkExtFramed ext0 R)
    (hes : entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
      lkSlot24CountUsed es ≤ len.toNat)
    (hold : entries ≠ 0#64 → entries ≠ s + 24#64 →
      0 < oldAllocCap ∧ cap.toNat * 24 ≤ oldAllocCap ∧ oldAllocCap ≤ 2 ^ 64)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist (lkObjPsetExt s entries oldAllocCap ext0) ⋆
      lkPsetHdrMem s entries cap len ⋆ lkObjPsetBufFoot s entries cap es oldAllocCap ⋆ R) m)
    (hQ : ∀ ok m',
      ((ok = 0#64 ∧
        (LkTwoZoneExtInv rt H_heap H_persist (lkObjPsetExt s entries oldAllocCap ext0) ⋆
         lkPsetHdrMem s entries cap len ⋆ lkObjPsetBufFoot s entries cap es oldAllocCap ⋆ R) m') ∨
       (ok = 1#64 ∧ newCap ≠ 0#64 ∧ newCap.toNat ≤ 0x08000000 ∧
        ∃ (ne : BitVec 64) (newEs : List (BitVec 64 × BitVec 64 × BitVec 64)) (newAllocCap : Nat),
          let oldPostFoot :=
            if entries ≠ 0#64 ∧ entries = s + 24#64 then lkSlot24Array entries es else emp
          ne ≠ 0#64 ∧ 0 < newAllocCap ∧ newCap.toNat * 24 ≤ newAllocCap ∧ newAllocCap ≤ 2 ^ 64 ∧
          newEs.length = newCap.toNat ∧
          (LkTwoZoneExtInv rt H_heap H_persist (AllocMap.insert ext0 ne newAllocCap) ⋆
           lkPsetHdrMem s ne newCap len ⋆ oldPostFoot ⋆ lkSlot24Array ne newEs ⋆
           region (ne + BitVec.ofNat 64 (newCap.toNat * 24))
             (newAllocCap - newCap.toNat * 24) ⋆ R) m')) →
      Qpost (ok, ()) m') :
    lkObjPsetRehashSpec (rt, s, newCap, ()) m Qpost X := by
  let ext := lkObjPsetExt s entries oldAllocCap ext0
  let oldFoot := lkObjPsetBufFoot s entries cap es oldAllocCap
  rcases sep_pure_l.mp (sep_cast hm (by dsimp only [ext, oldFoot]; ac_rfl) :
    (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ (lkPsetHdrMem s entries cap len ⋆ oldFoot ⋆ R)) m)
    with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem H_persist ⋆ lkPsetHdrMem s entries cap len ⋆ oldFoot ⋆ R)) m)
  let zRest := lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist
  have hliveOld : entries ≠ 0#64 → entries ≠ s + 24#64 → w.live entries = some oldAllocCap := by
    intro he0 h24
    have hnot : ¬ (entries = 0#64 ∨ entries = s + 24#64) := fun h => h.elim he0 h24
    exact w.extra entries oldAllocCap (by dsimp only [ext, lkObjPsetExt]; rw [ite_eq_right hnot]
                                          exact AllocMap.insert_self _ _ _)
  dsimp only [lkObjPsetRehashSpec]
  refine ⟨w.regs, w.live, entries, cap, len, es, oldAllocCap, zRest ⋆ R, hes,
    fun he0 h24 => ⟨(hold he0 h24).2.1, (hold he0 h24).2.2, hliveOld he0 h24⟩,
    by dsimp only [LkZoneCoreData.mem, zRest, oldFoot] at hmW ⊢; sep_ac hmW, fun ok m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨rfl, hnc0, _, hncLe, _, regs', ne, newEs, newAllocCap,
     _, hneNe, _, hneNone, hle', hfit', hlen', _, _, _, hm'⟩
  · have hmCore := lkZoneCore_pack (m := m') w
      (F := LkPersistMem H_persist ⋆ lkPsetHdrMem s entries cap len ⋆ oldFoot ⋆ R)
      (by dsimp only [LkZoneCoreData.mem, zRest, oldFoot] at hm' ⊢; sep_ac hm')
    have hm0' : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆
        (lkPsetHdrMem s entries cap len ⋆ oldFoot ⋆ R)) m' :=
      sep_pure_l.mpr ⟨hdisjHP, sep_cast hmCore (by ac_rfl)⟩
    exact hQ 0#64 m' (Or.inl ⟨rfl, sep_cast hm0' (by dsimp only [ext, oldFoot]; ac_rfl)⟩)
  · have hnePos : 0 < newAllocCap := by
      have : 0 < newCap.toNat := by
        have : newCap.toNat ≠ 0 := fun h => hnc0 (BitVec.eq_of_toNat_eq h); omega
      omega
    have hneNotA : ne ∉ w.addrs := fun h => by
      have ⟨_, h1⟩ := (w.domH ne).mpr h; have := (w.objWf ne _ (Or.inl h1)).2.2.2.2.1
      rw [hneNone] at this; nomatch this
    have hneNeDS : 0 < w.rm.delCap → ne ≠ w.rm.delStack := fun hpos heq => by
      subst heq; have := (w.capPos hpos).2.1; rw [hneNone] at this; nomatch this
    have hneNotMpz : ∀ q o lc, (H_heap q = some o ∨ LkHeapMap.empty q = some o) →
        o.pay.mpzBuf? = some (ne, lc) → False := fun q o lc hqo hmb => by
      have := ((w.objWf q o hqo).2.2.2.2.2.2 ne lc hmb).2.2; rw [hneNone] at this; nomatch this
    by_cases hkeep : entries = 0#64 ∨ entries = s + 24#64
    · rw [ite_eq_left hkeep] at hm'
      have hextEq : ext = ext0 := by dsimp only [ext, lkObjPsetExt]; rw [ite_eq_left hkeep]
      let w' : LkZoneCoreData rt H_heap [] LkHeapMap.empty 0
          (AllocMap.insert ext0 ne newAllocCap) 0 :=
        { w with
          regs := regs', live := AllocMap.insert w.live ne newAllocCap,
          capPos := fun hpos =>
            have ⟨a, b, c, d, e⟩ := w.capPos hpos
            ⟨a, by rw [AllocMap.insert_ne _ (Ne.symm (hneNeDS hpos))]; exact b, c, d, e⟩,
          extra := fun q c hqc => by
            by_cases hqn : q = ne
            · subst hqn; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
              exact AllocMap.insert_self _ _ _
            · rw [AllocMap.insert_ne _ hqn] at hqc ⊢; exact w.extra q c (hextEq ▸ hqc),
          objWf := fun q o hqo => by
            have hwf := w.objWf q o hqo
            have hqn : q ≠ ne := fun heq => by
              subst heq; rcases hqo with h1 | h2
              · exact hneNotA ((w.domH q).mp ⟨o, h1⟩)
              · simp [LkHeapMap.empty] at h2
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
              by rw [AllocMap.insert_ne _ hqn]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              fun d l hdl => ?_⟩
            have hd_ne : d ≠ ne := fun heq => hneNotMpz q o l hqo (heq ▸ hdl)
            have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2 d l hdl
            exact ⟨a, b, by rw [AllocMap.insert_ne _ hd_ne]; exact hl⟩,
          liveDom := fun q => by
            by_cases hqn : q = ne
            · subst hqn; simp [AllocMap.insert_self]
            · simp only [AllocMap.insert_ne _ hqn, w.liveDom q, hextEq] }
      let oldPostFoot :=
        if entries ≠ 0#64 ∧ entries = s + 24#64 then lkSlot24Array entries es else emp
      have hmCore := lkZoneCore_pack (m := m') w'
        (F := LkPersistMem H_persist ⋆ lkPsetHdrMem s ne newCap len ⋆ oldPostFoot ⋆
          lkSlot24Array ne newEs ⋆
          region (ne + BitVec.ofNat 64 (newCap.toNat * 24)) (newAllocCap - newCap.toNat * 24) ⋆ R)
        (by dsimp only [LkZoneCoreData.mem, zRest, oldPostFoot, w'] at hm' ⊢; sep_ac hm')
      have hm1' : (LkTwoZoneExtInv rt H_heap H_persist (AllocMap.insert ext0 ne newAllocCap) ⋆
          (lkPsetHdrMem s ne newCap len ⋆ oldPostFoot ⋆ lkSlot24Array ne newEs ⋆
           region (ne + BitVec.ofNat 64 (newCap.toNat * 24)) (newAllocCap - newCap.toNat * 24) ⋆
           R)) m' :=
        sep_pure_l.mpr ⟨hdisjHP, sep_cast hmCore (by ac_rfl)⟩
      exact hQ 1#64 m' (Or.inr ⟨rfl, hnc0, hncLe, ne, newEs, newAllocCap, hneNe, hnePos, hle',
        hfit', hlen', sep_cast hm1' (by dsimp only [oldPostFoot]; ac_rfl)⟩)
    · rw [ite_eq_right hkeep] at hm'
      have he0 : entries ≠ 0#64 := fun h => hkeep (Or.inl h)
      have h24 : entries ≠ s + 24#64 := fun h => hkeep (Or.inr h)
      have ⟨hposO, hleO, hfitO⟩ := hold he0 h24
      have ⟨hesLen, _, _⟩ := hes he0
      have hneEntries : ne ≠ entries := fun h => by
        subst h; rw [hneNone] at hliveOld; nomatch hliveOld he0 h24
      have hext0None : ext0 entries = none := by
        cases h : ext0 entries with
        | none => rfl
        | some c =>
          exact False.elim (sep_disjoint_mem_ne (a := entries) (b := entries)
            (sep_cast hmW (by ac_rfl) : (oldFoot ⋆ (R ⋆ w.mem ⋆ LkPersistMem H_persist ⋆
              lkPsetHdrMem s entries cap len)) m)
            (fun _ hmB => lkObjPsetBufFoot_mem_base he0 h24 hposO hesLen hmB)
            (fun _ hR => sep_mem_of_left
              (sep_cast hR (by ac_rfl) : (R ⋆ (w.mem ⋆ LkPersistMem H_persist ⋆
                lkPsetHdrMem s entries cap len)) _) (hfr entries c h)) rfl)
      have hmReg : (region entries oldAllocCap ⋆ w.mem ⋆ LkPersistMem H_persist ⋆
          lkPsetHdrMem s entries cap len ⋆ R) m := by
        dsimp only [oldFoot, lkObjPsetBufFoot] at hmW
        rw [ite_eq_right he0, ite_eq_right h24] at hmW
        have h1 := slot24Array_to_region entries es
          (region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (oldAllocCap - cap.toNat * 24) ⋆
           w.mem ⋆ LkPersistMem H_persist ⋆ lkPsetHdrMem s entries cap len ⋆ R) m (by omega)
          (by sep_ac hmW)
        rw [hesLen] at h1
        have h2 : ((region entries (cap.toNat * 24) ⋆
            region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (oldAllocCap - cap.toNat * 24)) ⋆
            (w.mem ⋆ LkPersistMem H_persist ⋆ lkPsetHdrMem s entries cap len ⋆ R)) m :=
          sep_cast h1 (by ac_rfl)
        rw [region_merge_off (n := oldAllocCap) rfl (by omega) hfitO] at h2
        exact sep_cast h2 (by ac_rfl)
      have ⟨hEnotA, _, hEneDS, hEnotMpz⟩ := lkZoneCore_disjoint_of_region
        (p := entries) (cap := oldAllocCap)
        (F := LkPersistMem H_persist ⋆ lkPsetHdrMem s entries cap len ⋆ R) w hposO
        (sep_cast hmReg (by ac_rfl))
      have hextEq : ext = AllocMap.insert ext0 entries oldAllocCap := by
        dsimp only [ext, lkObjPsetExt]; rw [ite_eq_right hkeep]
      let w' : LkZoneCoreData rt H_heap [] LkHeapMap.empty 0
          (AllocMap.insert ext0 ne newAllocCap) 0 :=
        { w with
          regs := regs', live := (AllocMap.insert w.live ne newAllocCap).erase entries,
          capPos := fun hpos =>
            have ⟨a, b, c, d, e⟩ := w.capPos hpos
            ⟨a, by rw [AllocMap.erase_ne _ (Ne.symm (hEneDS hpos)),
                       AllocMap.insert_ne _ (Ne.symm (hneNeDS hpos))]; exact b, c, d, e⟩,
          extra := fun q c hqc => by
            by_cases hqn : q = ne
            · subst hqn; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
              rw [AllocMap.erase_ne _ hneEntries, AllocMap.insert_self]
            · rw [AllocMap.insert_ne _ hqn] at hqc
              have hqE : q ≠ entries := fun h => by subst h; rw [hext0None] at hqc; nomatch hqc
              rw [AllocMap.erase_ne _ hqE, AllocMap.insert_ne _ hqn]
              exact w.extra q c (by rw [hextEq, AllocMap.insert_ne _ hqE]; exact hqc),
          objWf := fun q o hqo => by
            have hwf := w.objWf q o hqo
            have hqn : q ≠ ne := fun heq => by
              subst heq; rcases hqo with h1 | h2
              · exact hneNotA ((w.domH q).mp ⟨o, h1⟩)
              · simp [LkHeapMap.empty] at h2
            have hqE : q ≠ entries := fun heq => by
              subst heq; rcases hqo with h1 | h2
              · exact hEnotA ((w.domH q).mp ⟨o, h1⟩)
              · simp [LkHeapMap.empty] at h2
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
              by rw [AllocMap.erase_ne _ hqE, AllocMap.insert_ne _ hqn]; exact hwf.2.2.2.2.1,
              hwf.2.2.2.2.2.1, fun d l hdl => ?_⟩
            have hd_ne : d ≠ ne := fun heq => hneNotMpz q o l hqo (heq ▸ hdl)
            have hd_E : d ≠ entries := fun heq => hEnotMpz q o l hqo (heq ▸ hdl)
            have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2 d l hdl
            exact ⟨a, b, by rw [AllocMap.erase_ne _ hd_E, AllocMap.insert_ne _ hd_ne]; exact hl⟩,
          liveDom := fun q => by
            by_cases hqE : q = entries
            · subst hqE; refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, ?_⟩
              rintro (h1 | h2 | ⟨hp, h3⟩ | ⟨_, h4⟩ | ⟨r, o, lc, hro, hmb⟩)
              · exact absurd h1 hEnotA
              · simp at h2
              · exact absurd h3 (hEneDS hp)
              · rw [AllocMap.insert_ne _ (Ne.symm hneEntries), hext0None] at h4; nomatch h4
              · exact False.elim (hEnotMpz r o lc hro hmb)
            · rw [AllocMap.erase_ne _ hqE]
              by_cases hqn : q = ne
              · subst hqn; simp [AllocMap.insert_self]
              · simp only [AllocMap.insert_ne _ hqn, w.liveDom q, hextEq,
                  AllocMap.insert_ne _ hqE] }
      let oldPostFoot :=
        if entries ≠ 0#64 ∧ entries = s + 24#64 then lkSlot24Array entries es else emp
      have hmCore := lkZoneCore_pack (m := m') w'
        (F := LkPersistMem H_persist ⋆ lkPsetHdrMem s ne newCap len ⋆ oldPostFoot ⋆
          lkSlot24Array ne newEs ⋆
          region (ne + BitVec.ofNat 64 (newCap.toNat * 24)) (newAllocCap - newCap.toNat * 24) ⋆ R)
        (by dsimp only [LkZoneCoreData.mem, zRest, oldPostFoot, w'] at hm' ⊢; sep_ac hm')
      have hm1' : (LkTwoZoneExtInv rt H_heap H_persist (AllocMap.insert ext0 ne newAllocCap) ⋆
          (lkPsetHdrMem s ne newCap len ⋆ oldPostFoot ⋆ lkSlot24Array ne newEs ⋆
           region (ne + BitVec.ofNat 64 (newCap.toNat * 24)) (newAllocCap - newCap.toNat * 24) ⋆
           R)) m' :=
        sep_pure_l.mpr ⟨hdisjHP, sep_cast hmCore (by ac_rfl)⟩
      exact hQ 1#64 m' (Or.inr ⟨rfl, hnc0, hncLe, ne, newEs, newAllocCap, hneNe, hnePos, hle',
        hfit', hlen', sep_cast hm1' (by dsimp only [oldPostFoot]; ac_rfl)⟩)

/-! ## 4. Specifications & WP Proofs: `clear`, `destroy`, `insert_sym` -/

public section

@[expose] def lkObjPsetClearSpec : Spec [i64, i64] [] :=
  fun (rt, s, ()) m Q _ =>
    ∃ (H_heap H_heap' : LkHeapMap) (H_persist : LkPersistMap) (ext0 : AllocMap)
      (entries cap len : BitVec 64) (es : List (BitVec 64 × BitVec 64 × BitVec 64))
      (allocCap : Nat) (R : Mem 64 → Prop),
      LkExtFramed ext0 R ∧
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59) ∧
      (entries ≠ 0#64 → entries ≠ s + 24#64 → 0 < allocCap) ∧
      (if entries = 0#64 then H_heap' = H_heap
       else LkObjPsetClearRel rt H_persist es m cap.toNat H_heap H_heap') ∧
      let ext := lkObjPsetExt s entries allocCap ext0
      (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ lkPsetHdrMem s entries cap len ⋆
        lkObjPsetBufFoot s entries cap es allocCap ⋆ R) m ∧
      ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
        (LkTwoZoneExtInv rt H_heap' H_persist ext ⋆ lkPsetHdrMem s entries cap 0#64 ⋆
          lkObjPsetBufFoot s entries cap (lkObjPsetClearedSlots es) allocCap ⋆ R) m' →
        Q () m'

theorem lk_obj_pset_clear_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecExtSpec) :
    ∀ xs m Q X, lkObjPsetClearSpec xs m Q X → Func.wp Γ lk_obj_pset_clear.body xs m Q X := by
  rintro ⟨rt, s, ⟨⟩⟩ m Q X
    ⟨H_heap, H_heap', H_persist, ext0, entries, cap, len, es, allocCap, R,
     hfr, hes, hallocPos, hrel, hm, hQ⟩
  dsimp only [Func.wp, lk_obj_pset_clear, lk_obj_pset_clear_body]
  let ext := lkObjPsetExt s entries allocCap ext0
  unfold lkPsetHdrMem at hm
  by_cases he0 : entries = 0#64
  · subst he0; rw [ite_eq_left rfl] at hrel; subst H_heap'
    dsimp only [lkObjPsetBufFoot] at hm hQ; simp only [↓reduceIte, sep_emp] at hm hQ
    obtain ⟨mTZ, mRest, hmu, hd, hmTZ, hmRest⟩ := sep_iff.mp
      (sep_cast hm (by dsimp only [ext]; ac_rfl) : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆
        (cell64 s 0#64 ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆ R)) m)
    have hmEq : (Eq mTZ ⋆ cell64 s 0#64 ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆ R) m :=
      sep_cast (sep_iff.mpr ⟨mTZ, mRest, hmu, hd, rfl, hmRest⟩) (by ac_rfl)
    clear hm
    sym =>
      fsteps
      · tactic =>
          rename_i hm1
          exact lkTwoZoneExt_hasDelCap_of_eq_subheap hmTZ
            (sep_cast hmEq (by ac_rfl) : (Eq mTZ ⋆
              (cell64 s 0#64 ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆ R)) m)
            (sep_cast hm1 (by ac_rfl) : (Eq mTZ ⋆
              (cell64 s 0#64 ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) 0#64 ⋆ R)) _)
      · tactic =>
          rename_i hm1; unfold lkPsetHdrMem
          exact sep_cast (sep_mono (fun _ h => h ▸ hmTZ) (sep_cast hm1 (by ac_rfl) :
            (Eq mTZ ⋆ (cell64 s 0#64 ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) 0#64 ⋆ R)) _))
            (by dsimp only [ext]; ac_rfl)
  · rw [ite_eq_right he0] at hrel
    have ⟨hesLen, hcapLt⟩ := hes he0
    let tailFoot : Mem 64 → Prop :=
      if entries = s + 24#64 then emp
      else region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)
    have hBufEq : ∀ es', lkObjPsetBufFoot s entries cap es' allocCap =
        (lkSlot24Array entries es' ⋆ tailFoot) := fun es' => by
      unfold lkObjPsetBufFoot; rw [ite_eq_right he0]
      by_cases h24 : entries = s + 24#64
      · dsimp only [tailFoot]; rw [ite_eq_left h24, ite_eq_left h24]; funext _; rw [sep_emp]
      · dsimp only [tailFoot]; rw [ite_eq_right h24, ite_eq_right h24]
    rw [hBufEq es] at hm
    sym => fsteps_nogrp; ftactic =>
        refine wp_join_group
          (fun _ mJ => (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k mJ) ∧
            (LkTwoZoneExtInv rt H_heap' H_persist ext ⋆ cell64 s entries ⋆
             cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
             lkSlot24Array entries (lkObjPsetClearedSlots es) ⋆ tailFoot ⋆ R) mJ)
          (fun _ _ mJ ⟨hcapJ, hmJ⟩ => ?_) (fun J hJ => ?_)
        · obtain ⟨mTZ, mRest, hmu, hd, hmTZ, hmRest⟩ := sep_iff.mp
            (sep_cast hmJ (by ac_rfl) : (LkTwoZoneExtInv rt H_heap' H_persist ext ⋆
              (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
               lkSlot24Array entries (lkObjPsetClearedSlots es) ⋆ tailFoot ⋆ R)) mJ)
          have hmEq : (Eq mTZ ⋆ cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
              cell64 (s + 16#64) len ⋆ lkSlot24Array entries (lkObjPsetClearedSlots es) ⋆
              tailFoot ⋆ R) mJ :=
            sep_cast (sep_iff.mpr ⟨mTZ, mRest, hmu, hd, rfl, hmRest⟩) (by ac_rfl)
          clear hmJ
          sym =>
            fsteps
            · tactic =>
                rename_i hmEnd
                exact fun k hk => lkTwoZoneExt_hasDelCap_of_eq_subheap hmTZ
                  (sep_cast hmEq (by ac_rfl) : (Eq mTZ ⋆ (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
                    cell64 (s + 16#64) len ⋆ lkSlot24Array entries (lkObjPsetClearedSlots es) ⋆
                    tailFoot ⋆ R)) mJ)
                  (sep_cast hmEnd (by ac_rfl) : (Eq mTZ ⋆ (cell64 s entries ⋆
                    cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) 0#64 ⋆
                    lkSlot24Array entries (lkObjPsetClearedSlots es) ⋆ tailFoot ⋆ R)) _)
                  k (hcapJ k hk)
            · tactic =>
                rename_i hmEnd
                rw [hBufEq (lkObjPsetClearedSlots es)]; unfold lkPsetHdrMem
                exact sep_cast (sep_mono (fun _ h => h ▸ hmTZ) (sep_cast hmEnd (by ac_rfl) :
                  (Eq mTZ ⋆ (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) 0#64 ⋆
                    lkSlot24Array entries (lkObjPsetClearedSlots es) ⋆ tailFoot ⋆ R)) _))
                  (by dsimp only [ext]; ac_rfl)
        · sym => fsteps_nogrp; ftactic =>
              refine wp_while_record_mem (ts := [i64])
                (α := BitVec 64 × List (BitVec 64 × BitVec 64 × BitVec 64) × LkHeapMap)
                (fun st => (st.1, ())) (fun st => cap.toNat - st.1.toNat)
                (fun st ml => st.1.toNat ≤ cap.toNat ∧ st.2.1.length = cap.toNat ∧
                  (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k ml) ∧
                  LkObjPsetClearRel rt H_persist es m (cap.toNat - st.1.toNat) st.2.2 H_heap' ∧
                  (∀ j, j < st.1.toNat → st.2.1[j]? = (lkObjPsetClearedSlots es)[j]?) ∧
                  (∀ j, st.1.toNat ≤ j → j < cap.toNat → st.2.1[j]? = es[j]?) ∧
                  (LkTwoZoneExtInv rt st.2.2 H_persist ext ⋆ cell64 s entries ⋆
                   cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
                   lkSlot24Array entries st.2.1 ⋆ tailFoot ⋆ R) ml)
                (fun _ hL => hL (0#64, es, H_heap) m
                  ⟨Nat.zero_le _, hesLen, fun _ h => h, hrel,
                    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl,
                    by framecalc using hm⟩)
                fun _ ⟨i, es', Hcur⟩ m1 ⟨hile, helen, hcap, hrc, hpre, hsuf, hm1⟩ ih => ?_
              dsimp only [Blocks.get] at hile helen hcap hrc hpre hsuf hm1 ⊢
              by_cases hilt : i.toNat < cap.toNat
              · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
                have hi1 := bv64_add1_toNat (a := i) (by omega)
                have hiB : i.toNat < es.length := by omega
                have hi'B : i.toNat < es'.length := by omega
                have hEqSlot : es'[i.toNat]'hi'B = es[i.toNat]'hiB := by
                  have h0 := hsuf i.toNat (Nat.le_refl _) hilt
                  rw [List.getElem?_eq_getElem hi'B, List.getElem?_eq_getElem hiB] at h0
                  exact Option.some.inj h0
                have hrem : cap.toNat - i.toNat = (cap.toNat - (i.toNat + 1)) + 1 := by omega
                rw [hrem] at hrc; unfold LkObjPsetClearRel at hrc; dsimp only at hrc
                rw [show es.length - (cap.toNat - (i.toNat + 1) + 1) = i.toNat by omega,
                  getD_eq_getElem hiB] at hrc
                obtain ⟨mTZ, mRest, hmu1, hd1, hmTZ, hmRest⟩ := sep_iff.mp
                  (sep_cast hm1 (by ac_rfl) : (LkTwoZoneExtInv rt Hcur H_persist ext ⋆
                    (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
                     lkSlot24Array entries es' ⋆ tailFoot ⋆ R)) m1)
                have hm1eq : (Eq mTZ ⋆ cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
                    cell64 (s + 16#64) len ⋆ lkSlot24Array entries es' ⋆ tailFoot ⋆ R) m1 :=
                  sep_cast (sep_iff.mpr ⟨mTZ, mRest, hmu1, hd1, rfl, hmRest⟩) (by ac_rfl)
                obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m1) hi'B
                  (F := Eq mTZ ⋆ cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
                    cell64 (s + 16#64) len ⋆ tailFoot ⋆ R) (by framecalc using hm1eq)
                rw [bv64_mul24_eq i (by omega)] at hslot hClose; unfold lkSlot24Cell at hslot
                sym => fsteps_nogrp; ftactic =>
                    refine wp_join_group
                      (fun _ mN => ∃ esN HN, esN.length = cap.toNat ∧
                        (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k mN) ∧
                        LkObjPsetClearRel rt H_persist es m (cap.toNat - (i.toNat + 1)) HN H_heap' ∧
                        (∀ j, j < i.toNat + 1 → esN[j]? = (lkObjPsetClearedSlots es)[j]?) ∧
                        (∀ j, i.toNat + 1 ≤ j → j < cap.toNat → esN[j]? = es[j]?) ∧
                        (LkTwoZoneExtInv rt HN H_persist ext ⋆ cell64 s entries ⋆
                         cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
                         lkSlot24Array entries esN ⋆ tailFoot ⋆ R) mN)
                      (fun _ _ mN ⟨esN, HN, hlnN, hcN, hrcN, hprN, hsfN, hmN⟩ => ?_)
                      (fun JN hJN => ?_)
                    · sym => fsteps; tactic =>
                          exact ih (i + 1#64, esN, HN) mN (by dsimp only; omega)
                            ⟨by dsimp only; omega, hlnN, hcN, by simpa [hi1] using hrcN,
                              by simpa [hi1] using hprN, by simpa [hi1] using hsfN, hmN⟩
                    · by_cases hused : (es[i.toNat]'hiB).2.2 = 1#64
                      · rw [ite_eq_left hused] at hrc
                        rcases hrc with ⟨H1, H2, hrd1, hrd2, hrc2⟩
                        have hused' : (es'[i.toNat]'hi'B).2.2 = 1#64 := by rw [hEqSlot]; exact hused
                        sym => fsteps_nogrp; ftactic =>
                            rename_i m2 hm2
                            have hm2a := hClose (Eq mTZ ⋆ cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
                              cell64 (s + 16#64) len ⋆ tailFoot ⋆ R) (0#64, 0#64, 0#64) m2
                              (by unfold lkSlot24Cell; framecalc using hm2)
                            have hcap2 : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m2 :=
                              fun k hk => lkTwoZoneExt_hasDelCap_of_eq_subheap hmTZ
                                (sep_cast hm1eq (by ac_rfl) : (Eq mTZ ⋆ (cell64 s entries ⋆
                                  cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
                                  lkSlot24Array entries es' ⋆ tailFoot ⋆ R)) m1)
                                (sep_cast hm2a (by ac_rfl) : (Eq mTZ ⋆ (cell64 s entries ⋆
                                  cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
                                  lkSlot24Array entries (es'.set i.toNat (0#64, 0#64, 0#64)) ⋆
                                  tailFoot ⋆ R)) m2)
                                k (hcap k hk)
                            let esN := es'.set i.toNat (0#64, 0#64, 0#64)
                            have hesNLen : esN.length = cap.toNat := by simp [esN, helen]
                            have hExtFrN : LkExtFramed ext (lkPsetHdrMem s entries cap len ⋆
                                lkObjPsetBufFoot s entries cap esN allocCap ⋆ R) :=
                              lkObjPsetExt_framed hfr fun h1 h2 => ⟨hallocPos h1 h2, hesNLen⟩
                            have hm2TZ : (LkTwoZoneExtInv rt Hcur H_persist ext ⋆
                                (lkPsetHdrMem s entries cap len ⋆
                                 lkObjPsetBufFoot s entries cap esN allocCap ⋆ R)) m2 := by
                              rw [hBufEq esN]; unfold lkPsetHdrMem
                              exact sep_cast (sep_mono (fun _ h => h ▸ hmTZ)
                                (sep_cast hm2a (by ac_rfl) : (Eq mTZ ⋆ (cell64 s entries ⋆
                                  cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
                                  lkSlot24Array entries esN ⋆ tailFoot ⋆ R)) m2)) (by ac_rfl)
                            apply wp_call_of_spec; refine hDec _ _ _ _ ?_
                            dsimp only [vals, Arg.val]
                            rw [hEqSlot]
                            refine lkDecExtSpec_of_ready hExtFrN (lkDecReady_mono hcap2 hrd1) hm2TZ
                              fun _ m3 hc3 hm3 => ?_
                            have hcap3 : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m3 :=
                              fun k hk => hc3 k (hcap2 k hk)
                            sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; refine hDec _ _ _ _ ?_
                                dsimp only [vals, Arg.val]
                                refine lkDecExtSpec_of_ready hExtFrN (lkDecReady_mono hcap3 hrd2)
                                  hm3 fun _ m4 hc4 hm4 => ?_
                                sym => fsteps; tactic =>
                                    refine ⟨esN, H2, hesNLen, fun k hk => hc4 k (hcap3 k hk),
                                      hrc2, fun j hj => ?_, fun j hj1 hj2 => ?_, ?_⟩
                                    · by_cases hji : j = i.toNat
                                      · subst hji; simp [esN, lkObjPsetClearedSlots, helen, hesLen,
                                          hilt, hused]
                                      · rw [show esN[j]? = es'[j]? from
                                          List.getElem?_set_ne (Ne.symm hji)]
                                        exact hpre j (by omega)
                                    · rw [show esN[j]? = es'[j]? from
                                        List.getElem?_set_ne (by omega)]
                                      exact hsuf j (by omega) hj2
                                    · rw [hBufEq esN] at hm4; unfold lkPsetHdrMem at hm4
                                      framecalc using hm4
                      · rw [ite_eq_right hused] at hrc
                        have hused' : (es'[i.toNat]'hi'B).2.2 ≠ 1#64 := by
                          rw [hEqSlot]; exact hused
                        sym => fsteps; tactic =>
                            refine ⟨es', Hcur, helen, hcap, hrc, fun j hj => ?_,
                              fun j hj1 hj2 => hsuf j (by omega) hj2, hm1⟩
                            by_cases hji : j = i.toNat
                            · subst hji
                              rw [List.getElem?_eq_getElem hi'B, hEqSlot, lkObjPsetClearedSlots,
                                List.getElem?_map, List.getElem?_eq_getElem hiB]
                              simp [hused]
                            · exact hpre j (by omega)
              · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
                have hzero : cap.toNat - i.toNat = 0 := by omega
                rw [hzero] at hrc; unfold LkObjPsetClearRel at hrc; subst hrc
                have hesEq : es' = lkObjPsetClearedSlots es := by
                  apply List.ext_getElem
                  · rw [helen, lkObjPsetClearedSlots, List.length_map, hesLen]
                  · intro j hj1 hj2
                    have h := hpre j (by omega)
                    rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at h
                    exact Option.some.inj h
                sym => fsteps; tactic => rw [← hesEq]; exact ⟨hcap, hm1⟩

@[expose] def lkObjPsetDestroySpec : Spec [i64, i64] [] :=
  fun (rt, s, ()) m Q _ =>
    ∃ (H_heap H_heap' : LkHeapMap) (H_persist : LkPersistMap) (ext0 : AllocMap)
      (entries cap len : BitVec 64) (es : List (BitVec 64 × BitVec 64 × BitVec 64))
      (allocCap : Nat) (R : Mem 64 → Prop),
      LkExtFramed ext0 R ∧
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59) ∧
      (entries ≠ 0#64 → entries ≠ s + 24#64 →
        0 < allocCap ∧ cap.toNat * 24 ≤ allocCap ∧ allocCap ≤ 2 ^ 64) ∧
      (if entries = 0#64 then H_heap' = H_heap
       else LkObjPsetClearRel rt H_persist es m cap.toNat H_heap H_heap') ∧
      let ext := lkObjPsetExt s entries allocCap ext0
      let postInline :=
        if entries ≠ 0#64 ∧ entries = s + 24#64 then
          lkSlot24Array entries (lkObjPsetClearedSlots es)
        else emp
      (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ lkPsetHdrMem s entries cap len ⋆
        lkObjPsetBufFoot s entries cap es allocCap ⋆ R) m ∧
      ∀ m', (LkTwoZoneExtInv rt H_heap' H_persist ext0 ⋆
        lkPsetHdrMem s 0#64 0#64 0#64 ⋆ postInline ⋆ R) m' → Q () m'

theorem lk_obj_pset_destroy_wp (Γ : Env)
    (hClear : Γ.Has "lk_obj_pset_clear" lkObjPsetClearSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkObjPsetDestroySpec xs m Q X → Func.wp Γ lk_obj_pset_destroy.body xs m Q X := by
  rintro ⟨rt, s, ⟨⟩⟩ m Q X
    ⟨H_heap, H_heap', H_persist, ext0, entries, cap, len, es, allocCap, R,
     hfr, hes, hold, hrel, hm, hQ⟩
  dsimp only [Func.wp, lk_obj_pset_destroy, lk_obj_pset_destroy_body]
  sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hClear _ _ _ _ ?_
      dsimp only [lkObjPsetClearSpec, vals, Arg.val]
      refine ⟨H_heap, H_heap', H_persist, ext0, entries, cap, len, es, allocCap, R, hfr, hes,
        fun h1 h2 => (hold h1 h2).1, hrel, hm, fun m1 _ hm1 => ?_⟩
      unfold lkPsetHdrMem at hm1
      by_cases he0 : entries = 0#64
      · subst he0
        dsimp only [lkObjPsetExt, lkObjPsetBufFoot] at hm1
        simp only [true_or, ↓reduceIte, sep_emp] at hm1
        sym => fsteps; tactic =>
            simp only [not_true_eq_false, false_and, ↓reduceIte, sep_emp]
            unfold lkPsetHdrMem; framecalc
      · by_cases h24 : entries = s + 24#64
        · have hne24 : entries = 0#64 ∨ entries = s + 24#64 := Or.inr h24
          dsimp only [lkObjPsetExt, lkObjPsetBufFoot] at hm1
          rw [ite_eq_left hne24, ite_eq_right he0, ite_eq_left h24] at hm1
          sym => fsteps; tactic =>
              rw [ite_eq_left ⟨he0, h24⟩]; unfold lkPsetHdrMem; framecalc
        · have hne24 : ¬ (entries = 0#64 ∨ entries = s + 24#64) := fun h => h.elim he0 h24
          have ⟨hposO, hleO, hfitO⟩ := hold he0 h24
          have ⟨hesLen, _⟩ := hes he0
          have hclLen : (lkObjPsetClearedSlots es).length = cap.toNat := by
            simp [lkObjPsetClearedSlots, hesLen]
          dsimp only [lkObjPsetExt, lkObjPsetBufFoot] at hm1
          rw [ite_eq_right hne24, ite_eq_right he0, ite_eq_right h24] at hm1
          have hm1_reg : (LkTwoZoneExtInv rt H_heap' H_persist
              (AllocMap.insert ext0 entries allocCap) ⋆ region entries allocCap ⋆
              (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) 0#64 ⋆ R)) m1 := by
            have h1 := slot24Array_to_region entries (lkObjPsetClearedSlots es)
              (region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆
               LkTwoZoneExtInv rt H_heap' H_persist (AllocMap.insert ext0 entries allocCap) ⋆
               cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) 0#64 ⋆ R) m1
              (by omega) (by framecalc using hm1)
            rw [hclLen] at h1
            have h2 : ((region entries (cap.toNat * 24) ⋆
                region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)) ⋆
                (LkTwoZoneExtInv rt H_heap' H_persist (AllocMap.insert ext0 entries allocCap) ⋆
                 cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) 0#64 ⋆ R)) m1 :=
              sep_cast h1 (by ac_rfl)
            rw [region_merge_off (n := allocCap) rfl (by omega) hfitO] at h2
            exact sep_cast h2 (by ac_rfl)
          have hext0None : ext0 entries = none :=
            lkExtFramed_disj_region hposO hfr (sep_cast hm1_reg (by ac_rfl) :
              (region entries allocCap ⋆ (LkTwoZoneExtInv rt H_heap' H_persist
                (AllocMap.insert ext0 entries allocCap) ⋆ cell64 s entries ⋆
                cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) 0#64) ⋆ R) m1)
          have herase : AllocMap.erase (AllocMap.insert ext0 entries allocCap) entries = ext0 := by
            funext q; by_cases hq : q = entries
            · subst hq; rw [AllocMap.erase_self, hext0None]
            · rw [AllocMap.erase_ne _ hq, AllocMap.insert_ne _ hq]
          have hldS : loadVal m1 i64 s = some entries :=
            loadVal_cell64 (R := cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) 0#64 ⋆
              LkTwoZoneExtInv rt H_heap' H_persist (AllocMap.insert ext0 entries allocCap) ⋆
              region entries allocCap ⋆ R) (by sep_ac hm1_reg)
          clear hm1
          refine ⟨entries, hldS, ?_⟩
          sym => fsteps; ftactic =>
              apply wp_call_of_spec; refine hFree _ _ _ _ ?_; dsimp only [vals, Arg.val]
              refine lkTwoZoneExt_free he0 hposO (AllocMap.insert_self ext0 entries allocCap)
                hm1_reg fun m2 _ hm2 => ?_
              rw [herase] at hm2
              sym => fsteps; tactic =>
                  rw [ite_eq_right (fun h : entries ≠ 0#64 ∧ entries = s + 24#64 => h24 h.2)]
                  simp only [sep_emp]; unfold lkPsetHdrMem; framecalc

@[expose] def lkObjPsetInsertSymSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, s, a, b, ()) m Q _ =>
    let lo := if a.toNat ≤ b.toNat then a else b
    let hi := if a.toNat ≤ b.toNat then b else a
    ∃ (H_heap : LkHeapMap) (H_persist : LkPersistMap) (ext0 : AllocMap)
      (entries cap len : BitVec 64)
      (initEs es : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap : Nat) (R : Mem 64 → Prop),
      LkExtFramed ext0 R ∧
      initEs.length = 16 ∧
      (entries = 0#64 ↔ cap = 0#64) ∧
      (entries = s + 24#64 → cap = 16#64) ∧
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
        lkSlot24CountUsed es ≤ len.toNat) ∧
      (entries ≠ 0#64 → entries ≠ s + 24#64 →
        0 < allocCap ∧ cap.toNat * 24 ≤ allocCap ∧ allocCap ≤ 2 ^ 64) ∧
      LkTwoZoneWf H_persist H_heap lo ∧
      LkTwoZoneWf H_persist (lkTwoZoneShareStep H_heap lo) hi ∧
      let ext := lkObjPsetExt s entries allocCap ext0
      (LkTwoZoneExtInv rt H_heap H_persist ext ⋆
        lkObjPsetFullMem s entries cap len initEs es allocCap ⋆ R) m ∧
      if entries ≠ 0#64 ∧
          lkPsetProbeAux es (cap - 1#64) lo hi (lkHashPair lo hi &&& (cap - 1#64)) cap.toNat = true
      then Q (0#32, ()) m
      else
        ∀ r m',
          ((r = 2#32 ∧ entries ≠ 0#64 ∧ cap.ult ((len + 1#64) * 2#64) = true ∧
            (LkTwoZoneExtInv rt H_heap H_persist ext ⋆
             lkObjPsetFullMem s entries cap len initEs es allocCap ⋆ R) m') ∨
           (∃ (entries1 cap1 len1 : BitVec 64)
              (initEs1 es1 : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap1 : Nat),
              entries1 ≠ 0#64 ∧ cap1 ≠ 0#64 ∧ es1.length = cap1.toNat ∧
              cap1.toNat < 2 ^ 59 ∧ initEs1.length = 16 ∧
              (entries1 ≠ s + 24#64 →
                0 < allocCap1 ∧ cap1.toNat * 24 ≤ allocCap1 ∧ allocCap1 ≤ 2 ^ 64) ∧
              let ext1 := lkObjPsetExt s entries1 allocCap1 ext0
              match lkObjPsetInsProbe es1 cap1 lo hi with
              | some (some dst) =>
                  r = 1#32 ∧ dst.toNat < cap1.toNat ∧
                  let H' := lkTwoZoneShareStep (lkTwoZoneShareStep H_heap lo) hi
                  (LkTwoZoneExtInv rt H' H_persist ext1 ⋆
                   lkObjPsetFullMem s entries1 cap1 (len1 + 1#64) initEs1
                     (es1.set dst.toNat (lo, hi, 1#64)) allocCap1 ⋆ R) m'
              | some none =>
                  r = 0#32 ∧
                  (LkTwoZoneExtInv rt H_heap H_persist ext1 ⋆
                   lkObjPsetFullMem s entries1 cap1 len1 initEs1 es1 allocCap1 ⋆ R) m'
              | none =>
                  r = 2#32 ∧
                  (LkTwoZoneExtInv rt H_heap H_persist ext1 ⋆
                   lkObjPsetFullMem s entries1 cap1 len1 initEs1 es1 allocCap1 ⋆ R) m')) →
          Q (r, ()) m'

theorem lk_obj_pset_insert_sym_wp (Γ : Env)
    (hCont : Γ.Has "lk_obj_pset_contains" lkObjPsetContainsSpec)
    (hInit : Γ.Has "lk_obj_pset_init" lkObjPsetInitSpec)
    (hRehash : Γ.Has "lk_obj_pset_rehash" lkObjPsetRehashSpec)
    (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkObjPsetInsertSymSpec xs m Q X →
      Func.wp Γ lk_obj_pset_insert_sym.body xs m Q X := by
  rintro ⟨rt, s, a, b, ⟨⟩⟩ m Q X
    ⟨H_heap, H_persist, ext0, entries, cap, len, initEs, es, allocCap, R,
     hfr, hinitLen, hec, h24cap, hes, hold, hwfLo, hwfHi, hm, hPost⟩
  dsimp only [Func.wp, lk_obj_pset_insert_sym, lk_obj_pset_insert_sym_body]
  let lo := if a.toNat ≤ b.toNat then a else b
  let hi := if a.toNat ≤ b.toNat then b else a
  let ext := lkObjPsetExt s entries allocCap ext0
  have hContMem : ∃ Rcont : Mem 64 → Prop,
      (lkPsetHdrMem s entries cap len ⋆
        (if cap = 0#64 ∨ entries = 0#64 then emp else lkSlot24Array entries es) ⋆ Rcont) m := by
    unfold lkObjPsetFullMem at hm
    by_cases h24 : entries = s + 24#64
    · have hc16 := h24cap h24
      have hc0 : cap ≠ 0#64 := by rw [hc16]; decide
      have he0 : entries ≠ 0#64 := fun h => hc0 (hec.mp h)
      have hne : ¬ (cap = 0#64 ∨ entries = 0#64) := fun h => h.elim hc0 he0
      rw [ite_eq_left h24] at hm; rw [ite_eq_right hne, h24]
      exact ⟨LkTwoZoneExtInv rt H_heap H_persist ext ⋆ R, by framecalc using hm⟩
    · rw [ite_eq_right h24] at hm
      by_cases he0 : entries = 0#64
      · have hc0 := hec.mp he0; subst he0; subst hc0
        simp only [or_self, ↓reduceIte, sep_emp] at hm ⊢
        exact ⟨LkTwoZoneExtInv rt H_heap H_persist ext ⋆ lkSlot24Array (s + 24#64) initEs ⋆ R,
          by framecalc using hm⟩
      · have hc0 : cap ≠ 0#64 := fun h => he0 (hec.mpr h)
        have hne : ¬ (cap = 0#64 ∨ entries = 0#64) := fun h => h.elim hc0 he0
        rw [ite_eq_right he0] at hm; rw [ite_eq_right hne]
        exact ⟨LkTwoZoneExtInv rt H_heap H_persist ext ⋆ lkSlot24Array (s + 24#64) initEs ⋆
          region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆ R,
          by framecalc using hm⟩
  obtain ⟨Rcont, hContM⟩ := hContMem
  sym => fsteps_nogrp; ftactic =>
      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
        (fun v m0 => v = lo ∧ m0 = m) (fun _ v m0 ⟨hv, hm0⟩ => ?_) (fun Jl hJl => ?_)
      · subst v; subst m0
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
          (fun v m0 => v = hi ∧ m0 = m) (fun _ v m0 ⟨hv, hm0⟩ => ?_) (fun Jh hJh => ?_)
        · subst v; subst m0
          sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; refine hCont _ _ _ _ ?_
              dsimp only [lkObjPsetContainsSpec, lkPsetContainsSpec, vals, Arg.val]
              refine ⟨entries, cap, len, es, Rcont, fun _ he0 => ⟨(hes he0).1, (hes he0).2.1⟩,
                hContM, ?_⟩
              by_cases hhit : entries ≠ 0#64 ∧
                  lkPsetProbeAux es (cap - 1#64) lo hi (lkHashPair lo hi &&& (cap - 1#64))
                    cap.toNat = true
              · rw [ite_eq_left hhit] at hPost
                have hc0 : cap ≠ 0#64 := fun h => hhit.1 (hec.mpr h)
                have hne : ¬ (cap = 0#64 ∨ entries = 0#64) := fun h => h.elim hc0 hhit.1
                rw [ite_eq_right hne, hhit.2]; simp only [↓reduceIte]; sym => fsteps
              · rw [ite_eq_right hhit] at hPost
                have hhit0 : (if cap = 0#64 ∨ entries = 0#64 then false
                    else lkPsetProbeAux es (cap - 1#64) lo hi (lkHashPair lo hi &&& (cap - 1#64))
                      cap.toNat) = false := by
                  by_cases he0 : entries = 0#64
                  · simp [he0]
                  · have hc0 : cap ≠ 0#64 := fun h => he0 (hec.mpr h)
                    have hne : ¬ (cap = 0#64 ∨ entries = 0#64) := fun h => h.elim hc0 he0
                    rw [ite_eq_right hne]
                    cases hpr : lkPsetProbeAux es (cap - 1#64) lo hi
                        (lkHashPair lo hi &&& (cap - 1#64)) cap.toNat
                    · rfl
                    · exact absurd ⟨he0, hpr⟩ hhit
                rw [hhit0]; simp only [Bool.false_eq_true, ↓reduceIte]
                unfold lkObjPsetFullMem lkPsetHdrMem at hm
                sym => fsteps_nogrp; ftactic =>
                    refine wp_join_state1 (α := BitVec 64 × BitVec 64 × BitVec 64 ×
                        List (BitVec 64 × BitVec 64 × BitVec 64) ×
                        List (BitVec 64 × BitVec 64 × BitVec 64) × Nat) (t := i64)
                      (fun st => st.1)
                      (fun ⟨cap1, entries1, len1, initEs1, es1, allocCap1⟩ m1 =>
                        entries1 ≠ 0#64 ∧ cap1 ≠ 0#64 ∧ es1.length = cap1.toNat ∧
                        cap1.toNat < 2 ^ 59 ∧ initEs1.length = 16 ∧
                        (entries1 ≠ s + 24#64 →
                          0 < allocCap1 ∧ cap1.toNat * 24 ≤ allocCap1 ∧ allocCap1 ≤ 2 ^ 64) ∧
                        (LkTwoZoneExtInv rt H_heap H_persist
                          (lkObjPsetExt s entries1 allocCap1 ext0) ⋆
                         lkObjPsetFullMem s entries1 cap1 len1 initEs1 es1 allocCap1 ⋆ R) m1)
                      (fun _ ⟨cap1, entries1, len1, initEs1, es1, allocCap1⟩ m1
                          ⟨he1, hc1, hes1, hcapLt1, hinit1, hold1, hm1⟩ => ?_)
                      (fun Jmain hJmain => ?_)
                    · let ext1 := lkObjPsetExt s entries1 allocCap1 ext0
                      let rest1 : Mem 64 → Prop :=
                        if entries1 = s + 24#64 then emp
                        else lkSlot24Array (s + 24#64) initEs1 ⋆
                             region (entries1 + BitVec.ofNat 64 (cap1.toNat * 24))
                               (allocCap1 - cap1.toNat * 24)
                      have hFullEq : ∀ len' es',
                          lkObjPsetFullMem s entries1 cap1 len' initEs1 es' allocCap1 =
                          (lkPsetHdrMem s entries1 cap1 len' ⋆ lkSlot24Array entries1 es' ⋆
                            rest1) := fun len' es' => by
                        unfold lkObjPsetFullMem
                        by_cases h24' : entries1 = s + 24#64
                        · dsimp only [rest1]; rw [ite_eq_left h24', ite_eq_left h24', h24']
                          funext _; rw [sep_emp]
                        · dsimp only [rest1]
                          rw [ite_eq_right h24', ite_eq_right h24', ite_eq_right he1]
                          funext _; exact propext ⟨fun h => sep_cast h (by ac_rfl),
                            fun h => sep_cast h (by ac_rfl)⟩
                      rw [hFullEq len1 es1] at hm1; unfold lkPsetHdrMem at hm1
                      sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; refine hPair _ _ _ _ ?_
                          dsimp only [lkHashPairSpec, vals, Arg.val]
                          sym => fsteps_nogrp; ftactic =>
                              refine wp_while_record_pure (ts := [i64, i64])
                                (α := BitVec 64 × BitVec 64) (fun st => (st.1, st.2, ()))
                                (fun st => cap1.toNat - st.2.toNat)
                                (fun st => st.2.toNat ≤ cap1.toNat ∧ st.1.toNat < cap1.toNat ∧
                                  lkObjPsetInsProbeAux es1 (cap1 - 1#64) lo hi st.1
                                    (cap1.toNat - st.2.toNat) =
                                    lkObjPsetInsProbe es1 cap1 lo hi)
                                (fun _ hL => hL (lkHashPair lo hi &&& (cap1 - 1#64), 0#64)
                                  ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc1, rfl⟩)
                                fun _ ⟨idx, step⟩ ⟨hsle, hilt, hpr⟩ ih => ?_
                              dsimp only [Blocks.get] at hsle hilt hpr ⊢
                              by_cases hslt : step.toNat < cap1.toNat
                              · have hult : step.ult cap1 = true := by simp [BitVec.ult, hslt]
                                have hidxB : idx.toNat < es1.length := by omega
                                obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m1)
                                  hidxB (F := LkTwoZoneExtInv rt H_heap H_persist ext1 ⋆
                                    cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆
                                    cell64 (s + 16#64) len1 ⋆ rest1 ⋆ R) (by framecalc using hm1)
                                rw [bv64_mul24_eq idx (by omega)] at hslot hClose
                                unfold lkSlot24Cell at hslot
                                have hrem : cap1.toNat - step.toNat =
                                    (cap1.toNat - (step.toNat + 1)) + 1 := by omega
                                rw [hrem] at hpr; unfold lkObjPsetInsProbeAux at hpr
                                rw [getD_eq_getElem hidxB] at hpr
                                by_cases hst0 : (es1[idx.toNat]'hidxB).2.2 = 0#64
                                · simp only [hst0, ↓reduceIte] at hpr
                                  sym => fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; refine hInc _ _ _ _ ?_
                                      dsimp only [vals, Arg.val]
                                      refine lkIncSpec_twoZoneExt hwfLo
                                        (sep_cast hslot (by ac_rfl) :
                                          (LkTwoZoneExtInv rt H_heap H_persist ext1 ⋆
                                            (cell64 (entries1 + idx * 24#64)
                                               (es1[idx.toNat]'hidxB).1 ⋆
                                             cell64 (entries1 + idx * 24#64 + 8#64)
                                               (es1[idx.toNat]'hidxB).2.1 ⋆
                                             cell64 (entries1 + idx * 24#64 + 16#64)
                                               (es1[idx.toNat]'hidxB).2.2 ⋆ R' ⋆
                                             cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆
                                             cell64 (s + 16#64) len1 ⋆ rest1 ⋆ R)) m1)
                                        fun m2 _ hm2 => ?_
                                      sym => fsteps_nogrp; ftactic =>
                                          apply wp_call_of_spec; refine hInc _ _ _ _ ?_
                                          dsimp only [vals, Arg.val]
                                          refine lkIncSpec_twoZoneExt hwfHi hm2 fun m3 _ hm3 => ?_
                                          sym => fsteps; tactic =>
                                              rename_i m4 hm4
                                              have hm4' := hClose
                                                (LkTwoZoneExtInv rt
                                                  (lkTwoZoneShareStep
                                                    (lkTwoZoneShareStep H_heap lo) hi)
                                                  H_persist ext1 ⋆ cell64 s entries1 ⋆
                                                 cell64 (s + 8#64) cap1 ⋆
                                                 cell64 (s + 16#64) (len1 + 1#64) ⋆ rest1 ⋆ R)
                                                (lo, hi, 1#64) m4
                                                (by unfold lkSlot24Cell; framecalc using hm4)
                                              right; refine ⟨entries1, cap1, len1, initEs1, es1,
                                                allocCap1, he1, hc1, hes1, hcapLt1, hinit1, hold1,
                                                ?_⟩
                                              rw [← hpr]; refine ⟨rfl, hilt, ?_⟩
                                              rw [hFullEq (len1 + 1#64)
                                                (es1.set idx.toNat (lo, hi, 1#64))]
                                              unfold lkPsetHdrMem; framecalc using hm4'
                                · simp only [hst0, ↓reduceIte] at hpr
                                  sym => fsteps_nogrp; ftactic =>
                                      refine wp_join_group
                                        (fun _ mJ => mJ = m1 ∧
                                          lkObjPsetInsProbeAux es1 (cap1 - 1#64) lo hi
                                            ((idx + 1#64) &&& (cap1 - 1#64))
                                            (cap1.toNat - (step.toNat + 1)) =
                                          lkObjPsetInsProbe es1 cap1 lo hi)
                                        (fun _ _ _ ⟨rfl, hpr'⟩ => ?_) (fun J2 hJ2 => ?_)
                                      · have hs1 := bv64_add1_toNat (a := step) (by omega)
                                        sym => fsteps; tactic =>
                                            exact ih ((idx + 1#64) &&& (cap1 - 1#64), step + 1#64)
                                              (by dsimp only; omega)
                                              ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc1,
                                                by simpa [hs1] using hpr'⟩
                                      · by_cases hst1 : (es1[idx.toNat]'hidxB).2.2 = 1#64
                                        · by_cases ha : (es1[idx.toNat]'hidxB).1 = lo
                                          · by_cases hb : (es1[idx.toNat]'hidxB).2.1 = hi
                                            · simp only [hst1, ha, hb, and_self, ↓reduceIte] at hpr
                                              sym => fsteps; tactic =>
                                                  right; refine ⟨entries1, cap1, len1, initEs1,
                                                    es1, allocCap1, he1, hc1, hes1, hcapLt1, hinit1,
                                                    hold1, ?_⟩
                                                  rw [← hpr]; refine ⟨rfl, ?_⟩
                                                  rw [hFullEq len1 es1]; unfold lkPsetHdrMem
                                                  framecalc using hm1
                                            · simp only [hst1, ha, hb, and_false, ↓reduceIte] at hpr
                                              sym => fsteps; tactic => exact ⟨rfl, hpr⟩
                                          · simp only [hst1, ha, false_and, and_false,
                                              ↓reduceIte] at hpr
                                            sym => fsteps; tactic => exact ⟨rfl, hpr⟩
                                        · simp only [hst1, false_and, ↓reduceIte] at hpr
                                          sym => fsteps; tactic => exact ⟨rfl, hpr⟩
                              · have hult : step.ult cap1 = false := by simp [BitVec.ult, hslt]
                                have hzero : cap1.toNat - step.toNat = 0 := by omega
                                rw [hzero] at hpr; unfold lkObjPsetInsProbeAux at hpr
                                sym => fsteps; tactic =>
                                    right; refine ⟨entries1, cap1, len1, initEs1, es1, allocCap1,
                                      he1, hc1, hes1, hcapLt1, hinit1, hold1, ?_⟩
                                    rw [← hpr]; refine ⟨rfl, ?_⟩
                                    rw [hFullEq len1 es1]; unfold lkPsetHdrMem; framecalc using hm1
                    · refine wp_join_group (fun _ m0 => m0 = m ∧ cap = 0#64 ∧ entries = 0#64)
                        (fun _ _ m0 ⟨hm0, hc0, he0⟩ => ?_) (fun Jinit hJinit => ?_)
                      · subst m0; subst hc0; subst he0
                        have h0ne24 : (0#64 : BitVec 64) ≠ s + 24#64 := fun hEq =>
                          absurd (h24cap hEq).symm (by decide)
                        rw [ite_eq_right h0ne24] at hm; simp only [↓reduceIte, sep_emp] at hm
                        have hs24ne0 : s + 24#64 ≠ 0#64 := Ne.symm h0ne24
                        sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; refine hInit _ _ _ _ ?_
                            dsimp only [lkObjPsetInitSpec, vals, Arg.val]
                            refine ⟨0#64, 0#64, len, initEs,
                              LkTwoZoneExtInv rt H_heap H_persist ext ⋆ R, hinitLen,
                              by unfold lkPsetHdrMem; sep_ac hm, fun m1 hm1 => ?_⟩
                            unfold lkPsetHdrMem at hm1
                            sym => fsteps; tactic =>
                                refine hJmain (16#64, s + 24#64, 0#64, initEs,
                                  List.replicate 16 (0#64, 0#64, 0#64), 0) m1
                                  ⟨hs24ne0, by decide, List.length_replicate, by decide, hinitLen,
                                    fun h => absurd rfl h, ?_⟩
                                have hextEq : lkObjPsetExt s (s + 24#64) 0 ext0 = ext := by
                                  simp [ext, lkObjPsetExt]
                                rw [hextEq]; unfold lkObjPsetFullMem lkPsetHdrMem
                                rw [ite_eq_left rfl]; sep_ac hm1
                      · by_cases hc0 : cap = 0#64
                        · have he0 : entries = 0#64 := hec.mpr hc0
                          sym => fsteps; tactic => exact ⟨rfl, hc0, he0⟩
                        · have he0 : entries ≠ 0#64 := fun h => hc0 (hec.mp h)
                          sym => fsteps_nogrp; ftactic =>
                              refine wp_join_group (fun xs mJ => Jmain xs mJ)
                                (fun _ xs mJ h => by
                                  dsimp only [Blocks.get, wp, vals, Arg.val]; exact h)
                                (fun J2 hJ2 => ?_)
                              by_cases hgrow : cap.ult ((len + 1#64) * 2#64) = true
                              · let R' : Mem 64 → Prop :=
                                  if entries = s + 24#64 then R
                                  else lkSlot24Array (s + 24#64) initEs ⋆ R
                                have hfr' : LkExtFramed ext0 R' := by
                                  dsimp only [R']; split
                                  · exact hfr
                                  · exact lkExtFramed_sep_right hfr
                                have hmReh : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆
                                    lkPsetHdrMem s entries cap len ⋆
                                    lkObjPsetBufFoot s entries cap es allocCap ⋆ R') m := by
                                  unfold lkPsetHdrMem lkObjPsetBufFoot; rw [ite_eq_right he0]
                                  by_cases h24 : entries = s + 24#64
                                  · dsimp only [ext, R']
                                    rw [ite_eq_left h24] at hm ⊢; rw [ite_eq_left h24]
                                    rw [h24] at hm ⊢; sep_ac hm
                                  · dsimp only [ext, R']
                                    rw [ite_eq_right h24] at hm ⊢; rw [ite_eq_right h24]
                                    rw [ite_eq_right he0] at hm; sep_ac hm
                                sym => fsteps_nogrp; ftactic =>
                                    apply wp_call_of_spec; refine hRehash _ _ _ _ ?_
                                    dsimp only [vals, Arg.val]
                                    refine lkObjPsetRehashSpec_twoZoneExt hfr' hes hold hmReh
                                      fun ok m1 hres => ?_
                                    rcases hres with ⟨rfl, hm1⟩ |
                                      ⟨rfl, hnc0, hncLe, ne, newEs, newAllocCap,
                                       hneNe, hnePos, hle1, hfit1, hlen1, hm1⟩
                                    · sym => fsteps; tactic =>
                                          left; refine ⟨rfl, he0, hgrow, ?_⟩
                                          unfold lkObjPsetFullMem
                                          unfold lkObjPsetBufFoot at hm1
                                          rw [ite_eq_right he0] at hm1
                                          by_cases h24 : entries = s + 24#64
                                          · dsimp only [R'] at hm1
                                            rw [ite_eq_left h24] at hm1 ⊢
                                            rw [ite_eq_left h24] at hm1
                                            rw [h24] at hm1 ⊢; sep_ac hm1
                                          · dsimp only [R'] at hm1
                                            rw [ite_eq_right h24] at hm1 ⊢
                                            rw [ite_eq_right h24] at hm1
                                            rw [ite_eq_right he0]; sep_ac hm1
                                    · let initEs1 := if entries = s + 24#64 then es else initEs
                                      have hinit1 : initEs1.length = 16 := by
                                        dsimp only [initEs1]; split
                                        · rename_i h24; have := (hes he0).1; rw [h24cap h24] at this
                                          exact this
                                        · exact hinitLen
                                      have hm1Full : (LkTwoZoneExtInv rt H_heap H_persist
                                          (AllocMap.insert ext0 ne newAllocCap) ⋆
                                          lkPsetHdrMem s ne (cap <<< (1 : BitVec 64)) len ⋆
                                          lkSlot24Array (s + 24#64) initEs1 ⋆
                                          lkSlot24Array ne newEs ⋆
                                          region (ne + BitVec.ofNat 64
                                            ((cap <<< (1 : BitVec 64)).toNat * 24))
                                            (newAllocCap - (cap <<< (1 : BitVec 64)).toNat * 24) ⋆
                                          R) m1 := by
                                        by_cases h24 : entries = s + 24#64
                                        · dsimp only [R', initEs1] at hm1 ⊢
                                          rw [ite_eq_left h24] at hm1 ⊢
                                          rw [ite_eq_left ⟨he0, h24⟩, h24] at hm1; sep_ac hm1
                                        · dsimp only [R', initEs1] at hm1 ⊢
                                          rw [ite_eq_right h24] at hm1 ⊢
                                          rw [ite_eq_right (fun h : entries ≠ 0#64 ∧
                                            entries = s + 24#64 => h24 h.2)] at hm1
                                          simp only [sep_emp] at hm1; sep_ac hm1
                                      have hne24 : ne ≠ s + 24#64 := fun heq => by
                                        have h1 : (lkSlot24Array (s + 24#64) initEs1 ⋆
                                            (lkSlot24Array ne newEs ⋆
                                             (region (ne + BitVec.ofNat 64
                                               ((cap <<< (1 : BitVec 64)).toNat * 24))
                                               (newAllocCap -
                                                 (cap <<< (1 : BitVec 64)).toNat * 24) ⋆
                                              LkTwoZoneExtInv rt H_heap H_persist
                                                (AllocMap.insert ext0 ne newAllocCap) ⋆
                                              lkPsetHdrMem s ne (cap <<< (1 : BitVec 64)) len ⋆ R)))
                                            m1 := by sep_ac hm1Full
                                        exact sep_disjoint_mem_ne (a := s + 24#64) (b := ne) h1
                                          (fun _ => mem_dom_of_lkSlot24Array_pos (by omega))
                                          (fun _ hR => by
                                            have hncPos : 0 < (cap <<< (1 : BitVec 64)).toNat := by
                                              have : (cap <<< (1 : BitVec 64)).toNat ≠ 0 :=
                                                fun hz => hnc0 (BitVec.eq_of_toNat_eq hz)
                                              omega
                                            exact sep_mem_of_left hR
                                              (fun _ => mem_dom_of_lkSlot24Array_pos
                                                (by rw [hlen1]; exact hncPos)))
                                          heq.symm
                                      have hext1Eq : lkObjPsetExt s ne newAllocCap ext0 =
                                          AllocMap.insert ext0 ne newAllocCap := by
                                        unfold lkObjPsetExt
                                        rw [ite_eq_right (fun h => h.elim hneNe hne24)]
                                      unfold lkPsetHdrMem at hm1Full
                                      sym => fsteps; tactic =>
                                          refine hJmain (cap <<< (1 : BitVec 64), ne, len, initEs1,
                                            newEs, newAllocCap) m1
                                            ⟨hneNe, hnc0, hlen1,
                                              Nat.lt_of_le_of_lt hncLe (by decide),
                                              hinit1, fun _ => ⟨hnePos, hle1, hfit1⟩, ?_⟩
                                          rw [hext1Eq]; unfold lkObjPsetFullMem lkPsetHdrMem
                                          rw [ite_eq_right hne24, ite_eq_right hneNe]
                                          sep_ac hm1Full
                              · have hgrowF : cap.ult ((len + 1#64) * 2#64) = false :=
                                  Bool.eq_false_iff.mpr hgrow
                                have ⟨hesLen, hcapLt, _⟩ := hes he0
                                sym => fsteps; tactic =>
                                    refine hJmain (cap, entries, len, initEs, es, allocCap) m
                                      ⟨he0, hc0, hesLen, hcapLt, hinitLen, hold he0, ?_⟩
                                    unfold lkObjPsetFullMem lkPsetHdrMem; sep_ac hm
        · by_cases hle : a.toNat ≤ b.toNat
          · have hule : a.ule b = true := by simp [BitVec.ule, hle]
            sym => fsteps; tactic => exact ⟨by simp [hi, hle], rfl⟩
          · have hule : a.ule b = false := by simp [BitVec.ule, hle]
            sym => fsteps; tactic => exact ⟨by simp [hi, hle], rfl⟩
      · by_cases hle : a.toNat ≤ b.toNat
        · have hule : a.ule b = true := by simp [BitVec.ule, hle]
          sym => fsteps; tactic => exact ⟨by simp [lo, hle], rfl⟩
        · have hule : a.ule b = false := by simp [BitVec.ule, hle]
          sym => fsteps; tactic => exact ⟨by simp [lo, hle], rfl⟩

/-! ## 5. `XFree` Proofs for All `7` `LkObjPtrPairSet` Specifications -/

theorem lkObjPsetInitSpec_xfree : lkObjPsetInitSpec.XFree := by xfree
theorem lkObjPsetRehashSpec_xfree : lkObjPsetRehashSpec.XFree := by xfree
theorem lkObjPsetContainsSpec_xfree : lkObjPsetContainsSpec.XFree := lkPsetContainsSpec_xfree
theorem lkObjPsetContainsSymSpec_xfree : lkObjPsetContainsSymSpec.XFree := by xfree
theorem lkObjPsetClearSpec_xfree : lkObjPsetClearSpec.XFree := by xfree
theorem lkObjPsetDestroySpec_xfree : lkObjPsetDestroySpec.XFree := by xfree
theorem lkObjPsetInsertSymSpec_xfree : lkObjPsetInsertSymSpec.XFree := by xfree

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsObjPset
