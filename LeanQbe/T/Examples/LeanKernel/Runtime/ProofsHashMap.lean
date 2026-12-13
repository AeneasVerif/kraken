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
# Open-Addressed `LkHashMap` & `LkPtrPairSet` WP Soundness Proofs (`Runtime/ProofsHashMap.lean`)

`Γ`-parametric FrameCalc WP soundness proofs (`framecalc.check true`, `<= std3`)
for `7` hash-map and pointer-pair-set functions in `Runtime/HashMap.lean`:
- `lk_hmap_rehash_wp`, `lk_hmap_insert_wp`,
- `lk_obj_hmap_insert_wp`, `lk_obj_hmap_erase_wp`, `lk_obj_hmap_destroy_wp`,
- `lk_pset_rehash_wp`, `lk_pset_insert_wp`.
-/

set_option autoImplicit false
set_option Elab.async false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap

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

/-! ## 1. Pure Slot-Array, Probe & Spatial Helpers -/

public section

@[expose] def lkHmapCountUsed : List (BitVec 64 × BitVec 64 × BitVec 64) → Nat
  | [] => 0
  | e :: es => (if e.2.2 = 1#64 then 1 else 0) + lkHmapCountUsed es

@[expose] def lkSlot24BufFoot (entries cap : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap : Nat) : Mem 64 → Prop :=
  if entries = 0#64 then emp
  else lkSlot24Array entries es ⋆
       region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)

@[expose] def lkHmapExt (entries : BitVec 64) (allocCap : Nat) (ext0 : AllocMap) : AllocMap :=
  if entries = 0#64 then ext0 else AllocMap.insert ext0 entries allocCap

inductive LkHmapInsRes where
  | update (idx : BitVec 64) (oldVal : BitVec 64)
  | insertEmpty (idx : BitVec 64)
  | insertTomb (idx : BitVec 64)
  | full
  deriving DecidableEq, Repr

@[expose] def lkHmapInsProbeAux (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (cap mask key idx firstTomb : BitVec 64) : Nat → LkHmapInsRes
  | 0 => if firstTomb.toNat < cap.toNat then .insertTomb firstTomb else .full
  | rem + 1 =>
    let e := es.getD idx.toNat (0#64, 0#64, 0#64)
    if e.2.2 = 0#64 then
      if firstTomb.toNat < cap.toNat then .insertTomb firstTomb else .insertEmpty idx
    else if e.2.2 = 1#64 ∧ e.1 = key then .update idx e.2.1
    else
      let ft' := if e.2.2 = 2#64 ∧ firstTomb = cap then idx else firstTomb
      lkHmapInsProbeAux es cap mask key ((idx + 1#64) &&& mask) ft' rem

@[expose] def lkHmapInsProbe (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (cap key : BitVec 64) : LkHmapInsRes :=
  lkHmapInsProbeAux es cap (cap - 1#64) key (lkHashU64 key &&& (cap - 1#64)) cap cap.toNat

@[expose] def lkPsetInsProbeAux (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (mask a b idx : BitVec 64) : Nat → Option (Option (BitVec 64))
  | 0 => none
  | rem + 1 =>
    let e := es.getD idx.toNat (0#64, 0#64, 0#64)
    if e.2.2 = 0#64 then some (some idx)
    else if e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b then some none
    else lkPsetInsProbeAux es mask a b ((idx + 1#64) &&& mask) rem

@[expose] def lkPsetInsProbe (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (cap a b : BitVec 64) : Option (Option (BitVec 64)) :=
  lkPsetInsProbeAux es (cap - 1#64) a b (lkHashPair a b &&& (cap - 1#64)) cap.toNat

/-- Left-to-right RC drop relation across all `LK_SLOT_USED` values in `es`. -/
@[expose] def LkObjHmapDropRel (rt : BitVec 64) (H_persist : LkPersistMap)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (m : Mem 64) :
    Nat → LkHeapMap → LkHeapMap → Prop
  | 0, H, H' => H' = H
  | n + 1, H, H' =>
    let idx := es.length - (n + 1)
    let e := es.getD idx (0#64, 0#64, 0#64)
    if e.2.2 = 1#64 then
      ∃ H1, LkDecReady rt H_persist H e.2.1 H1 m ∧
        LkObjHmapDropRel rt H_persist es m n H1 H'
    else LkObjHmapDropRel rt H_persist es m n H H'

/-- Named postcondition for the miss/insert path of `lk_hmap_insert`. -/
@[expose] def LkHmapInsMissPost (mh p key val : BitVec 64)
    (regs : List RegionEntry) (live : AllocMap) (entries cap len tombs : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap : Nat) (R : Mem 64 → Prop)
    (ok : BitVec 64) (m' : Mem 64) : Prop :=
  (ok = 0#64 ∧ (cap = 0#64 ∨ (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = true) ∧
    (MultiHeapInv mh regs live ⋆ lkHmapHdrMem p entries cap len tombs ⋆
      lkSlot24BufFoot entries cap es allocCap ⋆ R) m') ∨
  (∃ (regs1 : List RegionEntry) (live1 : AllocMap) (entries1 cap1 tombs1 : BitVec 64)
     (es1 : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap1 : Nat),
     SameRegionsGeom regs regs1 ∧ entries1 ≠ 0#64 ∧ cap1 ≠ 0#64 ∧
     es1.length = cap1.toNat ∧ cap1.toNat < 2 ^ 59 ∧
     cap1.toNat * 24 ≤ allocCap1 ∧ allocCap1 ≤ 2 ^ 64 ∧ live1 entries1 = some allocCap1 ∧
     (cap ≠ 0#64 → (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = false →
       regs1 = regs ∧ live1 = live ∧ entries1 = entries ∧ cap1 = cap ∧
       tombs1 = tombs ∧ es1 = es ∧ allocCap1 = allocCap) ∧
     match lkHmapInsProbe es1 cap1 key with
     | .update dst _ => ok = 1#64 ∧ dst.toNat < cap1.toNat ∧
         (MultiHeapInv mh regs1 live1 ⋆ lkHmapHdrMem p entries1 cap1 len tombs1 ⋆
          lkSlot24BufFoot entries1 cap1 (es1.set dst.toNat (key, val, 1#64)) allocCap1 ⋆ R) m'
     | .insertEmpty dst => ok = 1#64 ∧ dst.toNat < cap1.toNat ∧
         (MultiHeapInv mh regs1 live1 ⋆ lkHmapHdrMem p entries1 cap1 (len + 1#64) tombs1 ⋆
          lkSlot24BufFoot entries1 cap1 (es1.set dst.toNat (key, val, 1#64)) allocCap1 ⋆ R) m'
     | .insertTomb dst => ok = 1#64 ∧ dst.toNat < cap1.toNat ∧
         (MultiHeapInv mh regs1 live1 ⋆ lkHmapHdrMem p entries1 cap1 (len + 1#64) (tombs1 - 1#64) ⋆
          lkSlot24BufFoot entries1 cap1 (es1.set dst.toNat (key, val, 1#64)) allocCap1 ⋆ R) m'
     | .full => ok = 0#64 ∧
         (MultiHeapInv mh regs1 live1 ⋆ lkHmapHdrMem p entries1 cap1 len tombs1 ⋆
          lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R) m')

end

private theorem sameRegionsGeom_refl (regs : List RegionEntry) : SameRegionsGeom regs regs :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem sameRegionsGeom_trans {r1 r2 r3 : List RegionEntry}
    (h1 : SameRegionsGeom r1 r2) (h2 : SameRegionsGeom r2 r3) : SameRegionsGeom r1 r3 := by
  refine ⟨h2.1.trans h1.1, fun k hk1 hk3 => ?_⟩
  have hk2 : k < r2.length := by have := h1.1; omega
  have a := h1.2 k hk1 hk2; have b := h2.2 k hk2 hk3
  exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

private theorem lkHmapCountUsed_replicate_empty :
    ∀ n : Nat, lkHmapCountUsed (List.replicate n (0#64, 0#64, 0#64)) = 0
  | 0 => rfl
  | n + 1 => by
      simp only [List.replicate_succ, lkHmapCountUsed, show (0#64 : BitVec 64) ≠ 1#64 by decide,
        ↓reduceIte, Nat.zero_add]; exact lkHmapCountUsed_replicate_empty n

private theorem lkHmapCountUsed_exists_not_used :
    ∀ (es : List (BitVec 64 × BitVec 64 × BitVec 64)), lkHmapCountUsed es < es.length →
      ∃ (j : Nat) (hj : j < es.length), (es[j]'hj).2.2 ≠ 1#64
  | [], h => by simp [lkHmapCountUsed] at h
  | e :: es, h => by
      simp only [lkHmapCountUsed, List.length_cons] at h
      by_cases he : e.2.2 = 1#64
      · simp only [he, ↓reduceIte] at h
        obtain ⟨j, hj, hne⟩ := lkHmapCountUsed_exists_not_used es (by omega)
        exact ⟨j + 1, by simp; omega, hne⟩
      · exact ⟨0, Nat.zero_lt_succ _, he⟩

private theorem lkHmapCountUsed_set :
    ∀ (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (i : Nat)
      (e' : BitVec 64 × BitVec 64 × BitVec 64) (hi : i < es.length),
      lkHmapCountUsed (es.set i e') + (if (es[i]'hi).2.2 = 1#64 then 1 else 0) =
      lkHmapCountUsed es + (if e'.2.2 = 1#64 then 1 else 0)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => by
      simp only [List.set_cons_zero, lkHmapCountUsed, List.getElem_cons_zero]; omega
  | _ :: es, i + 1, e', hi => by
      have ih := lkHmapCountUsed_set es i e' (by simp at hi; omega)
      simp only [List.set_cons_succ, lkHmapCountUsed, List.getElem_cons_succ]; omega

private theorem lkHmapCountUsed_append :
    ∀ (xs ys : List (BitVec 64 × BitVec 64 × BitVec 64)),
      lkHmapCountUsed (xs ++ ys) = lkHmapCountUsed xs + lkHmapCountUsed ys
  | [], _ => by simp [lkHmapCountUsed]
  | _ :: xs, ys => by simp [lkHmapCountUsed, lkHmapCountUsed_append xs ys, Nat.add_assoc]

private theorem lkHmapCountUsed_take_succ (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    {i : Nat} (hi : i < es.length) :
    lkHmapCountUsed (es.take (i + 1)) =
      lkHmapCountUsed (es.take i) + (if (es[i]'hi).2.2 = 1#64 then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, lkHmapCountUsed_append]
  simp [lkHmapCountUsed]

private theorem lkHmapCountUsed_take_le (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (i : Nat) : lkHmapCountUsed (es.take i) ≤ lkHmapCountUsed es := by
  have h := congrArg lkHmapCountUsed (List.take_append_drop i es)
  rw [lkHmapCountUsed_append] at h; omega

private theorem lkHmapCountUsed_take_lt_of_used {es : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {i : Nat} (hi : i < es.length) (hu : (es[i]'hi).2.2 = 1#64) :
    lkHmapCountUsed (es.take i) < lkHmapCountUsed es := by
  have h1 := lkHmapCountUsed_take_succ es hi; have h2 := lkHmapCountUsed_take_le es (i + 1)
  simp only [hu, ↓reduceIte] at h1; omega

private theorem nat_testBit_of_ne_zero (n : Nat) (hne : n ≠ 0) : ∃ i : Nat, n.testBit i = true :=
  Classical.byContradiction fun hall => hne <| Nat.eq_of_testBit_eq fun i => by
    rw [Nat.zero_testBit]; cases h : n.testBit i
    · rfl
    · exact absurd ⟨i, h⟩ hall

private theorem pow2_probe_dist_lt {n eIdx idx : Nat} (he : eIdx < n) (hi : idx < n)
    (hne : idx ≠ eIdx) : (eIdx + n - (idx + 1) % n) % n < (eIdx + n - idx) % n := by
  by_cases hlt : idx < eIdx
  · rw [Nat.mod_eq_of_lt (by omega : idx + 1 < n),
      show eIdx + n - (idx + 1) = (eIdx - idx - 1) + n by omega,
      show eIdx + n - idx = (eIdx - idx) + n by omega,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  by_cases htop : idx + 1 < n
  · rw [Nat.mod_eq_of_lt htop, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show idx + 1 = n by omega, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt (by omega)]; omega

private theorem nat_is_pow2_of_and_sub_one_eq_zero :
    ∀ n : Nat, 0 < n → n &&& (n - 1) = 0 → ∃ k : Nat, n = 2 ^ k := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos hand; by_cases h1 : n = 1; · exact ⟨0, by omega⟩
    by_cases hodd : n % 2 = 1
    · obtain ⟨i, hi⟩ := nat_testBit_of_ne_zero (n / 2) (by omega)
      have htbA : (n &&& (n - 1)).testBit (i + 1) = true := by
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ,
          show (n - 1) / 2 = n / 2 by omega, hi]; rfl
      rw [hand, Nat.zero_testBit] at htbA; cases htbA
    let m := n / 2
    have hm_and : m &&& (m - 1) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
      have h0 := congrArg (fun x => x.testBit (i + 1)) hand
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ,
        show (n - 1) / 2 = m - 1 by omega] at h0; exact h0
    obtain ⟨k, hk⟩ := ih m (by omega) (by omega) hm_and; exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩

private theorem bv64_and_sub1_eq_mod (x cap : BitVec 64)
    (hne : cap ≠ 0#64) (hpow : (cap &&& (cap - 1#64)) = 0#64) :
    (x &&& (cap - 1#64)).toNat = x.toNat % cap.toNat := by
  have hpos : 0 < cap.toNat := by
    have : cap.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := bv64_sub_toNat hpos
  have handNat : cap.toNat &&& (cap.toNat - 1) = 0 := by
    have h := congrArg BitVec.toNat hpow; rwa [BitVec.toNat_and, hsub] at h
  obtain ⟨k, hk⟩ := nat_is_pow2_of_and_sub_one_eq_zero cap.toNat hpos handNat
  rw [BitVec.toNat_and, hsub, hk, Nat.and_two_pow_sub_one_eq_mod]

private theorem pow2_bv64_probe_dist_lt {newCap idx : BitVec 64} {eIdx : Nat}
    (hnc0 : newCap ≠ 0#64) (hpow0 : (newCap &&& (newCap - 1#64)) = 0#64)
    (hncLe : newCap.toNat ≤ 0x08000000) (he : eIdx < newCap.toNat) (hi : idx.toNat < newCap.toNat)
    (hne : idx.toNat ≠ eIdx) :
    (eIdx + newCap.toNat - ((idx + 1#64) &&& (newCap - 1#64)).toNat) % newCap.toNat <
      (eIdx + newCap.toNat - idx.toNat) % newCap.toNat := by
  have hmod := bv64_and_sub1_eq_mod (idx + 1#64) newCap hnc0 hpow0
  rw [bv64_add1_toNat (by omega)] at hmod; rw [hmod]; exact pow2_probe_dist_lt he hi hne

private theorem region8_to_cell64 {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ F) m) : ∃ v : BitVec 64, (cell64 p v ⋆ F) m :=
  sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) hm)

private theorem region_to_slot24Array :
    ∀ (n : Nat) (p : BitVec 64) (cap : Nat) (F : Mem 64 → Prop) (m : Mem 64),
      n * 24 ≤ cap → cap ≤ 2 ^ 64 → (region p cap ⋆ F) m →
      ∃ es : List (BitVec 64 × BitVec 64 × BitVec 64), es.length = n ∧
        (lkSlot24Array p es ⋆ region (p + BitVec.ofNat 64 (n * 24)) (cap - n * 24) ⋆ F) m
  | 0, _, _, _, _, _, _, hm =>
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
      obtain ⟨v0, hm1⟩ := region8_to_cell64 (F := region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
        region (p + 24#64) (cap - 24) ⋆ F) (by sep_ac hm)
      obtain ⟨v1, hm2⟩ := region8_to_cell64 (F := cell64 p v0 ⋆ region (p + 16#64) 8 ⋆
        region (p + 24#64) (cap - 24) ⋆ F) (by sep_ac hm1)
      obtain ⟨v2, hm3⟩ := region8_to_cell64 (F := cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆
        region (p + 24#64) (cap - 24) ⋆ F) (by sep_ac hm2)
      obtain ⟨es, hes_len, hm4⟩ := region_to_slot24Array n (p + 24#64) (cap - 24)
        (lkSlot24Cell p (v0, v1, v2) ⋆ F) m (by omega) (by omega)
        (by unfold lkSlot24Cell; dsimp only; sep_ac hm3)
      refine ⟨(v0, v1, v2) :: es, by simp [hes_len], ?_⟩
      rw [lkSlot24Array,
        show p + BitVec.ofNat 64 ((n + 1) * 24) = p + 24#64 + BitVec.ofNat 64 (n * 24) by
          rw [addr_off_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul, Nat.add_comm],
        show cap - (n + 1) * 24 = cap - 24 - n * 24 by omega]; sep_ac hm4

private theorem slot24Array_to_region :
    ∀ (p : BitVec 64) (es : List (BitVec 64 × BitVec 64 × BitVec 64))
      (F : Mem 64 → Prop) (m : Mem 64), es.length * 24 ≤ 2 ^ 64 →
      (lkSlot24Array p es ⋆ F) m → (region p (es.length * 24) ⋆ F) m
  | _, [], _, _, _, hm => by
      simp only [List.length_nil, Nat.zero_mul, region_zero, lkSlot24Array] at hm ⊢; exact hm
  | p, e :: es, F, m, hfit, hm => by
      simp only [lkSlot24Array] at hm
      have hc : (region p 24 ⋆ (lkSlot24Array (p + 24#64) es ⋆ F)) m := by
        have h1 : ((region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8) ⋆
            (lkSlot24Array (p + 24#64) es ⋆ F)) m :=
          sep_mono (P := lkSlot24Cell p e) (fun _ hx => by
            unfold lkSlot24Cell at hx
            exact sep_mono2 (sep_mono2 (fun _ => cell64_to_region8) (fun _ => cell64_to_region8))
              (fun _ => cell64_to_region8) _ hx) (sep_cast hm (by ac_rfl))
        rw [region_merge_off (n := 16) (by bv_omega) rfl (by decide),
          region_merge_off (n := 24) (by bv_omega) rfl (by decide)] at h1; exact h1
      have h2 := slot24Array_to_region (p + 24#64) es (region p 24 ⋆ F) m
        (by simp at hfit; omega) (sep_cast hc (by ac_rfl))
      have h3 : ((region p 24 ⋆ region (p + 24#64) (es.length * 24)) ⋆ F) m :=
        sep_cast h2 (by ac_rfl)
      rw [region_merge_off (n := (e :: es).length * 24) rfl (by simp; omega) hfit] at h3; exact h3

private theorem slot24Buf_to_region {p cap : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (he0 : p ≠ 0#64) (hlen : es.length = cap.toNat)
    (hle : cap.toNat * 24 ≤ allocCap) (hfit : allocCap ≤ 2 ^ 64)
    (hm : (lkSlot24BufFoot p cap es allocCap ⋆ F) m) : (region p allocCap ⋆ F) m := by
  unfold lkSlot24BufFoot at hm; rw [ite_eq_right he0] at hm
  have h1 := slot24Array_to_region p es
    (region (p + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆ F) m
    (by omega) (sep_cast hm (by ac_rfl))
  rw [hlen] at h1
  have h2 : ((region p (cap.toNat * 24) ⋆
      region (p + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)) ⋆ F) m :=
    sep_cast h1 (by ac_rfl)
  rw [region_merge_off (n := allocCap) rfl (by omega) hfit] at h2; exact h2

private theorem mem_set_iff_used {es : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {idx : Nat} {a b : BitVec 64} (hi : idx < es.length) (hnu : (es[idx]'hi).2.2 ≠ 1#64)
    {x y : BitVec 64} :
    (∃ e ∈ es.set idx (a, b, 1#64), e.2.2 = 1#64 ∧ e.1 = x ∧ e.2.1 = y) ↔
    ((x = a ∧ y = b) ∨ ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = x ∧ e.2.1 = y) := by
  constructor
  · rintro ⟨e, he, hst, rfl, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [List.length_set] at hj; by_cases hji : j = idx
    · subst hji; rw [List.getElem_set_self] at *; exact Or.inl ⟨rfl, rfl⟩
    · rw [List.getElem_set_ne (Ne.symm hji)] at hst ⊢
      exact Or.inr ⟨es[j]'hj, List.getElem_mem hj, hst, rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨e, he, hst, rfl, rfl⟩)
    · exact ⟨(x, y, 1#64), by
        have h := List.getElem_mem (l := es.set idx (x, y, 1#64)) (n := idx) (by simp [hi])
        rw [List.getElem_set_self] at h; exact h, rfl, rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hji : j ≠ idx := fun heq => by subst heq; exact hnu hst
      exact ⟨es[j]'hj, by
        have h := List.getElem_mem (l := es.set idx (a, b, 1#64)) (n := j) (by simp [hj])
        rw [List.getElem_set_ne (Ne.symm hji)] at h; exact h, hst, rfl, rfl⟩

private theorem lkRehashInsertStep {es neC : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {newCap i idx : Nat} (hnelen : neC.length = newCap) (hiB : i < es.length)
    (hidxB : idx < neC.length) (hused : (es[i]'hiB).2.2 = 1#64) (hst1 : (neC[idx]'hidxB).2.2 ≠ 1#64)
    (hcnt : lkHmapCountUsed neC = lkHmapCountUsed (es.take i))
    (hst : ∀ e ∈ neC, e.2.2 = 0#64 ∨ e.2.2 = 1#64)
    (hmem : ∀ k v, (∃ e ∈ neC, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v) ↔
      (∃ e ∈ es.take i, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v)) :
    let ne' := neC.set idx ((es[i]'hiB).1, (es[i]'hiB).2.1, 1#64)
    ne'.length = newCap ∧ lkHmapCountUsed ne' = lkHmapCountUsed (es.take (i + 1)) ∧
    (∀ e ∈ ne', e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
    (∀ k v, (∃ e ∈ ne', e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v) ↔
      (∃ e ∈ es.take (i + 1), e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v)) := by
  have hcs := lkHmapCountUsed_set neC idx ((es[i]'hiB).1, (es[i]'hiB).2.1, 1#64) hidxB
  simp only [hst1, ↓reduceIte] at hcs
  have hts := lkHmapCountUsed_take_succ es hiB; simp only [hused, ↓reduceIte] at hts
  refine ⟨by simp [hnelen], by omega, fun e he => ?_, fun k v => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he; rw [List.length_set] at hj
    by_cases hji : j = idx; · subst hji; simp
    rw [List.getElem_set_ne (Ne.symm hji)]; exact hst _ (List.getElem_mem hj)
  · rw [mem_set_iff_used hidxB hst1, hmem k v, List.take_add_one,
      List.getElem?_eq_getElem hiB, Option.toList_some]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨e, he, h1, h2, h3⟩)
      · exact ⟨es[i]'hiB, List.mem_append_right _ List.mem_cons_self, hused, rfl, rfl⟩
      · exact ⟨e, List.mem_append_left _ he, h1, h2, h3⟩
    · rintro ⟨e, he, h1, h2, h3⟩; rcases List.mem_append.mp he with hL | hR
      · exact Or.inr ⟨e, hL, h1, h2, h3⟩
      · rw [List.mem_singleton] at hR; subst hR; exact Or.inl ⟨h2.symm, h3.symm⟩

private theorem lkRehashSkipStep {es neC : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {i : Nat} (hiB : i < es.length) (hnu : (es[i]'hiB).2.2 ≠ 1#64)
    (hcnt : lkHmapCountUsed neC = lkHmapCountUsed (es.take i))
    (hmem : ∀ k v, (∃ e ∈ neC, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v) ↔
      (∃ e ∈ es.take i, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v)) :
    lkHmapCountUsed neC = lkHmapCountUsed (es.take (i + 1)) ∧
    (∀ k v, (∃ e ∈ neC, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v) ↔
      (∃ e ∈ es.take (i + 1), e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v)) := by
  have hts := lkHmapCountUsed_take_succ es hiB; simp only [hnu, ↓reduceIte] at hts
  refine ⟨by omega, fun k v => ?_⟩
  rw [hmem k v, List.take_add_one, List.getElem?_eq_getElem hiB, Option.toList_some]
  constructor
  · rintro ⟨e, he, h1, h2, h3⟩; exact ⟨e, List.mem_append_left _ he, h1, h2, h3⟩
  · rintro ⟨e, he, h1, h2, h3⟩; rcases List.mem_append.mp he with hL | hR
    · exact ⟨e, hL, h1, h2, h3⟩
    · rw [List.mem_singleton] at hR; subst hR; exact absurd h1 hnu

private abbrev lkRehashLoopInv (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (newCap i : Nat) (ne : List (BitVec 64 × BitVec 64 × BitVec 64)) : Prop :=
  ne.length = newCap ∧ lkHmapCountUsed ne = lkHmapCountUsed (es.take i) ∧
  (∀ e ∈ ne, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
  (∀ k v, (∃ e ∈ ne, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v) ↔
    (∃ e ∈ es.take i, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v))

private theorem lkRehashInitProps (n : Nat) :
    let z := List.replicate n (0#64, 0#64, 0#64)
    z.length = n ∧ lkHmapCountUsed z = 0 ∧ (∀ e ∈ z, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
    (∀ k v, ¬ ∃ e ∈ z, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v) :=
  ⟨List.length_replicate, lkHmapCountUsed_replicate_empty n,
   fun _ he => Or.inl (by have := List.eq_of_mem_replicate he; subst this; rfl),
   fun _ _ ⟨_, he, hst, _⟩ => by
     have := List.eq_of_mem_replicate he; subst this; exact absurd hst (by decide)⟩

/-! ## 2. `lk_hmap_rehash` and `lk_pset_rehash` -/

public section

@[expose] def lkHmapRehashSpec : Spec [i64, i64, i64] [i64] :=
  fun (mh, p, newCap, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (entries cap len tombs : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (oldAllocCap : Nat) (R : Mem 64 → Prop),
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
        lkHmapCountUsed es ≤ len.toNat ∧
        cap.toNat * 24 ≤ oldAllocCap ∧ oldAllocCap ≤ 2 ^ 64 ∧ live entries = some oldAllocCap) ∧
      let oldFoot := lkSlot24BufFoot entries cap es oldAllocCap
      (MultiHeapInv mh regs live ⋆ lkHmapHdrMem p entries cap len tombs ⋆ oldFoot ⋆ R) m ∧
      ∀ ok m',
        ((ok = 0#64 ∧
          (newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
           0x08000000 < newCap.toNat ∨ newCap.toNat ≤ len.toNat ∨
           MultiMayOom regs (newCap.toNat * 24)) ∧
          (MultiHeapInv mh regs live ⋆ lkHmapHdrMem p entries cap len tombs ⋆ oldFoot ⋆ R) m') ∨
         (ok = 1#64 ∧ newCap ≠ 0#64 ∧ (newCap &&& (newCap - 1#64)) = 0#64 ∧
          newCap.toNat ≤ 0x08000000 ∧ len.toNat < newCap.toNat ∧
          ∃ (regs' : List RegionEntry) (ne : BitVec 64)
            (newEs : List (BitVec 64 × BitVec 64 × BitVec 64)) (newAllocCap : Nat),
            let live' :=
              if entries = 0#64 then AllocMap.insert live ne newAllocCap
              else (AllocMap.insert live ne newAllocCap).erase entries
            SameRegionsGeom regs regs' ∧ ne ≠ 0#64 ∧ ne.toNat % 16 = 0 ∧
            live ne = none ∧ newCap.toNat * 24 ≤ newAllocCap ∧ newAllocCap ≤ 2 ^ 64 ∧
            newEs.length = newCap.toNat ∧
            lkHmapCountUsed newEs = (if entries = 0#64 then 0 else lkHmapCountUsed es) ∧
            (∀ e ∈ newEs, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
            (∀ k v, (∃ e ∈ newEs, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v) ↔
              (entries ≠ 0#64 ∧ ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v)) ∧
            (MultiHeapInv mh regs' live' ⋆ lkHmapHdrMem p ne newCap len 0#64 ⋆
             lkSlot24BufFoot ne newCap newEs newAllocCap ⋆ R) m')) →
        Q (ok, ()) m'

theorem lk_hmap_rehash_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkHmapRehashSpec xs m Q X → Func.wp Γ lk_hmap_rehash.body xs m Q X := by
  rintro ⟨mh, p, newCap, ⟨⟩⟩ m Q X
    ⟨regs, live, entries, cap, len, tombs, es, oldAllocCap, R, hes, hm, hQ⟩
  dsimp only [Func.wp, lk_hmap_rehash, lk_hmap_rehash_body]
  let oldFoot := lkSlot24BufFoot entries cap es oldAllocCap; unfold lkHmapHdrMem at hm
  by_cases hnc0 : newCap = 0#64
  · subst hnc0; sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inl rfl, by unfold lkHmapHdrMem; sep_ac hm⟩
  by_cases hpow : (newCap &&& (newCap - 1#64)) ≠ 0#64
  · sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inl hpow), by unfold lkHmapHdrMem; sep_ac hm⟩
  have hpow0 : (newCap &&& (newCap - 1#64)) = 0#64 := Classical.not_not.mp hpow
  by_cases hbig : 0x08000000 < newCap.toNat
  · have hugt : (0x08000000#64 : BitVec 64).ult newCap = true := by simp [BitVec.ult, hbig]
    sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hbig)), by unfold lkHmapHdrMem; sep_ac hm⟩
  have hugt : (0x08000000#64 : BitVec 64).ult newCap = false := by simp [BitVec.ult, hbig]
  by_cases hle : newCap.toNat ≤ len.toNat
  · have hule : newCap.ule len = true := by simp [BitVec.ule, hle]
    sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hle))), by unfold lkHmapHdrMem; sep_ac hm⟩
  have hule : newCap.ule len = false := by simp [BitVec.ule, hle]
  have hnc_le : newCap.toNat ≤ 0x08000000 := by omega
  have hlen_lt : len.toNat < newCap.toNat := by omega
  have hmul24 : (newCap * (24 : BitVec 64)).toNat = newCap.toNat * 24 := by
    rw [BitVec.toNat_mul, show (24 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hMalloc _ _ _ _ ?_; dsimp only [c0MheapMallocSpec, vals, Arg.val]
  refine ⟨regs, live, cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
    cell64 (p + 24#64) tombs ⋆ oldFoot ⋆ R, by dsimp only [oldFoot]; sep_ac hm,
    fun raw m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
    ⟨regs1, newAllocCap, hgeom1, hrawNe, hrawAl, hrawLe, _, _, _, hrawFit, hrawNone, hm1⟩
  · rw [hmul24] at hoom; sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr hoom))),
        by unfold lkHmapHdrMem; dsimp only [oldFoot] at hm1; sep_ac hm1⟩
  rw [hmul24] at hrawLe
  let newTail := region (raw + BitVec.ofNat 64 (newCap.toNat * 24))
    (newAllocCap - newCap.toNat * 24)
  let F1 := MultiHeapInv mh regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 p entries ⋆
    cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆
    oldFoot ⋆ newTail ⋆ R
  obtain ⟨ne0, hne0_len, hm1a⟩ := region_to_slot24Array newCap.toNat raw newAllocCap
    (MultiHeapInv mh regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 p entries ⋆
     cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆ oldFoot ⋆ R)
    m1 hrawLe (by omega) (by sep_ac hm1)
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (BitVec 64 × BitVec 64 × BitVec 64))
    (fun st => (st.1, ())) (fun st => newCap.toNat - st.1.toNat)
    (fun st => st.1.toNat ≤ newCap.toNat ∧ st.2.length = newCap.toNat ∧
      ∀ j, j < st.1.toNat → st.2[j]? = some (0#64, 0#64, 0#64))
    (fun st => lkSlot24Array raw st.2) F1
    (fun _ hL => hL (0#64, ne0) m1 ⟨Nat.zero_le _, hne0_len, fun _ h => by simp at h⟩
      (by dsimp only [F1, newTail]; sep_ac hm1a))
    fun _ ⟨i, neCur⟩ m2 ⟨hile, hnelen, hall⟩ hm2 ih => ?_
  dsimp only [Blocks.get] at hile hnelen hall hm2 ⊢
  by_cases hilt : i.toNat < newCap.toNat
  · have hult : i.ult newCap = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_toNat (a := i) (by omega); have hiB : i.toNat < neCur.length := by omega
    obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m2) hiB hm2
    rw [bv64_mul24_eq i (by omega)] at hslot hClose; unfold lkSlot24Cell at hslot
    sym => fsteps; tactic =>
      rename_i hm3
      refine ih (i + 1#64, neCur.set i.toNat (0#64, 0#64, 0#64)) _ (by dsimp only; omega)
        ⟨by dsimp only; omega, by simp [hnelen], fun j hj => by
          dsimp only at hj ⊢; by_cases hji : j = i.toNat
          · subst hji; simp [hnelen, hilt]
          · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hall j (by omega)⟩
        (hClose F1 (0#64, 0#64, 0#64) _ (by unfold lkSlot24Cell; sep_ac hm3))
  have hult : i.ult newCap = false := by simp [BitVec.ult, hilt]
  have hneEq := list_eq_replicate_of_all hnelen (fun j hj => hall j (by omega)); subst hneEq
  obtain ⟨hziL, hziC, hziS, hziM⟩ := lkRehashInitProps newCap.toNat; dsimp only [F1] at hm2
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group
    (fun _ mJ => ∃ (regsJ : List RegionEntry) (neJ : List (BitVec 64 × BitVec 64 × BitVec 64)),
      let liveJ := if entries = 0#64 then AllocMap.insert live raw newAllocCap
        else (AllocMap.insert live raw newAllocCap).erase entries
      SameRegionsGeom regs regsJ ∧ neJ.length = newCap.toNat ∧
      lkHmapCountUsed neJ = (if entries = 0#64 then 0 else lkHmapCountUsed es) ∧
      (∀ e ∈ neJ, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
      (∀ k v, (∃ e ∈ neJ, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v) ↔
        (entries ≠ 0#64 ∧ ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v)) ∧
      (MultiHeapInv mh regsJ liveJ ⋆ cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
       cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆ lkSlot24Array raw neJ ⋆
       newTail ⋆ R) mJ)
    (fun _ _ mJ ⟨regsJ, neJ, hgeomJ, hlenJ, hcntJ, hstJ, hmemJ, hmJ⟩ => ?_) (fun J hJ => ?_)
  · sym => fsteps; tactic =>
      rename_i hmEnd
      refine Or.inr ⟨rfl, hnc0, hpow0, hnc_le, hlen_lt, regsJ, raw, neJ, newAllocCap, hgeomJ,
        hrawNe, hrawAl, hrawNone, hrawLe, by omega, hlenJ, hcntJ, hstJ, hmemJ, ?_⟩
      unfold lkHmapHdrMem lkSlot24BufFoot; rw [ite_eq_right hrawNe]
      dsimp only [newTail] at hmEnd; sep_ac hmEnd
  by_cases he0 : entries = 0#64
  · subst he0; dsimp only [oldFoot, lkSlot24BufFoot] at hm2; simp only [↓reduceIte, sep_emp] at hm2
    sym => fsteps; tactic =>
      refine ⟨regs1, _, hgeom1, hziL, hziC, hziS,
        fun k v => ⟨fun h => absurd h (hziM k v), fun ⟨hc, _⟩ => absurd rfl hc⟩, ?_⟩
      simp only [↓reduceIte]; sep_ac hm2
  have ⟨hesLen, hcapLt, hcntLe, hcapLe, holdFit, hliveOld⟩ := hes he0
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (BitVec 64 × BitVec 64 × BitVec 64))
    (fun st => (st.1, ())) (fun st => cap.toNat - st.1.toNat)
    (fun st => st.1.toNat ≤ cap.toNat ∧ lkRehashLoopInv es newCap.toNat st.1.toNat st.2)
    (fun st => lkSlot24Array raw st.2) F1
    (fun _ hL => hL (0#64, _) m2
      ⟨Nat.zero_le _, hziL, by simp [hziC, lkHmapCountUsed], hziS,
        fun k v => ⟨fun h => absurd h (hziM k v), fun ⟨_, he, _⟩ => by simp at he⟩⟩
      (by dsimp only [F1]; sep_ac hm2))
    fun _ ⟨i, neC⟩ m3 ⟨hile, hnelen, hcnt, hst, hmem⟩ hm3 ih => ?_
  dsimp only [Blocks.get] at hile hnelen hcnt hst hmem hm3 ⊢
  by_cases hilt : i.toNat < cap.toNat
  · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_toNat (a := i) (by omega); have hiB : i.toNat < es.length := by omega
    obtain ⟨Rold, hslotOld, _⟩ := lkSlot24Array_focus_frame (base := entries) (m := m3) hiB
      (F := lkSlot24Array raw neC ⋆ MultiHeapInv mh regs1 (AllocMap.insert live raw newAllocCap) ⋆
        cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        cell64 (p + 24#64) tombs ⋆ region (entries + BitVec.ofNat 64 (cap.toNat * 24))
          (oldAllocCap - cap.toNat * 24) ⋆ newTail ⋆ R)
      (by dsimp only [F1, oldFoot, lkSlot24BufFoot] at hm3
          rw [ite_eq_right he0] at hm3; sep_ac hm3)
    rw [bv64_mul24_eq i (by omega)] at hslotOld; unfold lkSlot24Cell at hslotOld
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_group
      (fun _ mN => ∃ neN, lkRehashLoopInv es newCap.toNat (i.toNat + 1) neN ∧
        (lkSlot24Array raw neN ⋆ F1) mN)
      (fun _ _ mN ⟨neN, hinvN, hmN⟩ => ?_) (fun JN hJN => ?_)
    · sym => fsteps; tactic =>
        exact ih (i + 1#64, neN) mN (by dsimp only; omega)
          ⟨by dsimp only; omega, by simpa [hi1] using hinvN⟩ hmN
    by_cases hused : (es[i.toNat]'hiB).2.2 = 1#64
    · have hcntLt : lkHmapCountUsed neC < neC.length := by
        have := lkHmapCountUsed_take_lt_of_used hiB hused; omega
      obtain ⟨eIdx, heIdx, hneU⟩ := lkHmapCountUsed_exists_not_used neC hcntLt
      have heIdxLt : eIdx < newCap.toNat := by omega
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
      sym => fsteps_nogrp; ftactic =>
      let kv := (es[i.toNat]'hiB).1; let vv := (es[i.toNat]'hiB).2.1
      refine wp_while_record_pure (ts := [i64]) (α := BitVec 64) (fun idx => (idx, ()))
        (fun idx => (eIdx + newCap.toNat - idx.toNat) % newCap.toNat)
        (fun idx => idx.toNat < newCap.toNat)
        (fun _ hL => hL (lkHashU64 kv &&& (newCap - 1#64)) (bv64_and_sub1_lt _ _ hnc0))
        fun _ idx hiltIdx ihIdx => ?_
      dsimp only [Blocks.get] at hiltIdx ⊢; have hidxB : idx.toNat < neC.length := by omega
      obtain ⟨Rne, hslotNe, hCloseNe⟩ := lkSlot24Array_focus_frame (m := m3) hidxB hm3
      rw [bv64_mul24_eq idx (by omega)] at hslotNe hCloseNe; unfold lkSlot24Cell at hslotNe
      by_cases hst1 : (neC[idx.toNat]'hidxB).2.2 = 1#64
      · have hdist := pow2_bv64_probe_dist_lt hnc0 hpow0 hnc_le heIdxLt hiltIdx
          (fun heq => by subst heq; exact hneU hst1)
        sym =>
          fsteps
          · tactic => exact hdist
          · tactic => exact bv64_and_sub1_lt _ _ hnc0
      sym => fsteps; tactic =>
        rename_i hm4
        exact ⟨_, lkRehashInsertStep hnelen hiB hidxB hused hst1 hcnt hst hmem,
          hCloseNe F1 (kv, vv, 1#64) _ (by unfold lkSlot24Cell; sep_ac hm4)⟩
    sym => fsteps; tactic =>
      obtain ⟨a, b⟩ := lkRehashSkipStep hiB hused hcnt hmem; exact ⟨neC, ⟨hnelen, a, hst, b⟩, hm3⟩
  have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
  rw [show es.take i.toNat = es by
    rw [show i.toNat = cap.toNat by omega, ← hesLen, List.take_length]] at hcnt hmem
  have hneEntries : raw ≠ entries := fun heq => by
    subst heq; rw [hrawNone] at hliveOld; nomatch hliveOld
  have hm3_reg := slot24Buf_to_region he0 hesLen hcapLe holdFit
    (F := MultiHeapInv mh regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 p entries ⋆
      cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆
      lkSlot24Array raw neC ⋆ newTail ⋆ R) (by dsimp only [F1, oldFoot] at hm3; sep_ac hm3)
  sym => fsteps; ftactic =>
  apply wp_call_of_spec; refine hFree _ _ _ _ ?_; dsimp only [c0MheapFreeSpec, vals, Arg.val]
  refine ⟨regs1, AllocMap.insert live raw newAllocCap, cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
    cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆ lkSlot24Array raw neC ⋆ newTail ⋆ R, ?_⟩
  rw [ite_eq_right he0]
  refine ⟨oldAllocCap, by rw [AllocMap.insert_ne _ (Ne.symm hneEntries)]; exact hliveOld,
    by sep_ac hm3_reg, fun regs2 m4 hgeom2 hm4 => ?_⟩
  sym => fsteps; tactic =>
    refine ⟨regs2, neC, sameRegionsGeom_trans hgeom1 hgeom2, hnelen, by simp [he0, hcnt], hst,
      fun k v => by simp [he0, hmem k v], ?_⟩
    rw [ite_eq_right he0]; sep_ac hm4

@[expose] def lkPsetRehashSpec : Spec [i64, i64, i64] [i64] :=
  fun (mh, s, newCap, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (entries cap len : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (oldAllocCap : Nat) (R : Mem 64 → Prop),
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
        lkHmapCountUsed es ≤ len.toNat ∧
        cap.toNat * 24 ≤ oldAllocCap ∧ oldAllocCap ≤ 2 ^ 64 ∧ live entries = some oldAllocCap) ∧
      let oldFoot := lkSlot24BufFoot entries cap es oldAllocCap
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
              if entries = 0#64 then AllocMap.insert live ne newAllocCap
              else (AllocMap.insert live ne newAllocCap).erase entries
            SameRegionsGeom regs regs' ∧ ne ≠ 0#64 ∧ ne.toNat % 16 = 0 ∧
            live ne = none ∧ newCap.toNat * 24 ≤ newAllocCap ∧ newAllocCap ≤ 2 ^ 64 ∧
            newEs.length = newCap.toNat ∧
            lkHmapCountUsed newEs = (if entries = 0#64 then 0 else lkHmapCountUsed es) ∧
            (∀ e ∈ newEs, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
            (∀ a b, (∃ e ∈ newEs, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b) ↔
              (entries ≠ 0#64 ∧ ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b)) ∧
            (MultiHeapInv mh regs' live' ⋆ lkPsetHdrMem s ne newCap len ⋆
             lkSlot24BufFoot ne newCap newEs newAllocCap ⋆ R) m')) →
        Q (ok, ()) m'

theorem lk_pset_rehash_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkPsetRehashSpec xs m Q X → Func.wp Γ lk_pset_rehash.body xs m Q X := by
  rintro ⟨mh, s, newCap, ⟨⟩⟩ m Q X
    ⟨regs, live, entries, cap, len, es, oldAllocCap, R, hes, hm, hQ⟩
  dsimp only [Func.wp, lk_pset_rehash, lk_pset_rehash_body]
  let oldFoot := lkSlot24BufFoot entries cap es oldAllocCap; unfold lkPsetHdrMem at hm
  by_cases hnc0 : newCap = 0#64
  · subst hnc0; sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inl rfl, by unfold lkPsetHdrMem; sep_ac hm⟩
  by_cases hpow : (newCap &&& (newCap - 1#64)) ≠ 0#64
  · sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inl hpow), by unfold lkPsetHdrMem; sep_ac hm⟩
  have hpow0 : (newCap &&& (newCap - 1#64)) = 0#64 := Classical.not_not.mp hpow
  by_cases hbig : 0x08000000 < newCap.toNat
  · have hugt : (0x08000000#64 : BitVec 64).ult newCap = true := by simp [BitVec.ult, hbig]
    sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hbig)), by unfold lkPsetHdrMem; sep_ac hm⟩
  have hugt : (0x08000000#64 : BitVec 64).ult newCap = false := by simp [BitVec.ult, hbig]
  by_cases hle : newCap.toNat ≤ len.toNat
  · have hule : newCap.ule len = true := by simp [BitVec.ule, hle]
    sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hle))), by unfold lkPsetHdrMem; sep_ac hm⟩
  have hule : newCap.ule len = false := by simp [BitVec.ule, hle]
  have hnc_le : newCap.toNat ≤ 0x08000000 := by omega
  have hlen_lt : len.toNat < newCap.toNat := by omega
  have hmul24 : (newCap * (24 : BitVec 64)).toNat = newCap.toNat * 24 := by
    rw [BitVec.toNat_mul, show (24 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hMalloc _ _ _ _ ?_; dsimp only [c0MheapMallocSpec, vals, Arg.val]
  refine ⟨regs, live, cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
    oldFoot ⋆ R, by dsimp only [oldFoot]; sep_ac hm, fun raw m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
    ⟨regs1, newAllocCap, hgeom1, hrawNe, hrawAl, hrawLe, _, _, _, hrawFit, hrawNone, hm1⟩
  · rw [hmul24] at hoom; sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr hoom))),
        by unfold lkPsetHdrMem; dsimp only [oldFoot] at hm1; sep_ac hm1⟩
  rw [hmul24] at hrawLe
  let newTail := region (raw + BitVec.ofNat 64 (newCap.toNat * 24))
    (newAllocCap - newCap.toNat * 24)
  let F1 := MultiHeapInv mh regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 s entries ⋆
    cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆ oldFoot ⋆ newTail ⋆ R
  obtain ⟨ne0, hne0_len, hm1a⟩ := region_to_slot24Array newCap.toNat raw newAllocCap
    (MultiHeapInv mh regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 s entries ⋆
     cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆ oldFoot ⋆ R)
    m1 hrawLe (by omega) (by sep_ac hm1)
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (BitVec 64 × BitVec 64 × BitVec 64))
    (fun st => (st.1, ())) (fun st => newCap.toNat - st.1.toNat)
    (fun st => st.1.toNat ≤ newCap.toNat ∧ st.2.length = newCap.toNat ∧
      ∀ j, j < st.1.toNat → st.2[j]? = some (0#64, 0#64, 0#64))
    (fun st => lkSlot24Array raw st.2) F1
    (fun _ hL => hL (0#64, ne0) m1 ⟨Nat.zero_le _, hne0_len, fun _ h => by simp at h⟩
      (by dsimp only [F1, newTail]; sep_ac hm1a))
    fun _ ⟨i, neCur⟩ m2 ⟨hile, hnelen, hall⟩ hm2 ih => ?_
  dsimp only [Blocks.get] at hile hnelen hall hm2 ⊢
  by_cases hilt : i.toNat < newCap.toNat
  · have hult : i.ult newCap = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_toNat (a := i) (by omega); have hiB : i.toNat < neCur.length := by omega
    obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m2) hiB hm2
    rw [bv64_mul24_eq i (by omega)] at hslot hClose; unfold lkSlot24Cell at hslot
    sym => fsteps; tactic =>
      rename_i hm3
      refine ih (i + 1#64, neCur.set i.toNat (0#64, 0#64, 0#64)) _ (by dsimp only; omega)
        ⟨by dsimp only; omega, by simp [hnelen], fun j hj => by
          dsimp only at hj ⊢; by_cases hji : j = i.toNat
          · subst hji; simp [hnelen, hilt]
          · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hall j (by omega)⟩
        (hClose F1 (0#64, 0#64, 0#64) _ (by unfold lkSlot24Cell; sep_ac hm3))
  have hult : i.ult newCap = false := by simp [BitVec.ult, hilt]
  have hneEq := list_eq_replicate_of_all hnelen (fun j hj => hall j (by omega)); subst hneEq
  obtain ⟨hziL, hziC, hziS, hziM⟩ := lkRehashInitProps newCap.toNat; dsimp only [F1] at hm2
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group
    (fun _ mJ => ∃ (regsJ : List RegionEntry) (neJ : List (BitVec 64 × BitVec 64 × BitVec 64)),
      let liveJ := if entries = 0#64 then AllocMap.insert live raw newAllocCap
        else (AllocMap.insert live raw newAllocCap).erase entries
      SameRegionsGeom regs regsJ ∧ neJ.length = newCap.toNat ∧
      lkHmapCountUsed neJ = (if entries = 0#64 then 0 else lkHmapCountUsed es) ∧
      (∀ e ∈ neJ, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
      (∀ a b, (∃ e ∈ neJ, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b) ↔
        (entries ≠ 0#64 ∧ ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b)) ∧
      (MultiHeapInv mh regsJ liveJ ⋆ cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
       cell64 (s + 16#64) len ⋆ lkSlot24Array raw neJ ⋆ newTail ⋆ R) mJ)
    (fun _ _ mJ ⟨regsJ, neJ, hgeomJ, hlenJ, hcntJ, hstJ, hmemJ, hmJ⟩ => ?_) (fun J hJ => ?_)
  · sym => fsteps; tactic =>
      rename_i hmEnd
      refine Or.inr ⟨rfl, hnc0, hpow0, hnc_le, hlen_lt, regsJ, raw, neJ, newAllocCap, hgeomJ,
        hrawNe, hrawAl, hrawNone, hrawLe, by omega, hlenJ, hcntJ, hstJ, hmemJ, ?_⟩
      unfold lkPsetHdrMem lkSlot24BufFoot; rw [ite_eq_right hrawNe]
      dsimp only [newTail] at hmEnd; sep_ac hmEnd
  by_cases he0 : entries = 0#64
  · subst he0; dsimp only [oldFoot, lkSlot24BufFoot] at hm2; simp only [↓reduceIte, sep_emp] at hm2
    sym => fsteps; tactic =>
      refine ⟨regs1, _, hgeom1, hziL, hziC, hziS,
        fun a b => ⟨fun h => absurd h (hziM a b), fun ⟨hc, _⟩ => absurd rfl hc⟩, ?_⟩
      simp only [↓reduceIte]; sep_ac hm2
  have ⟨hesLen, hcapLt, hcntLe, hcapLe, holdFit, hliveOld⟩ := hes he0
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (BitVec 64 × BitVec 64 × BitVec 64))
    (fun st => (st.1, ())) (fun st => cap.toNat - st.1.toNat)
    (fun st => st.1.toNat ≤ cap.toNat ∧ lkRehashLoopInv es newCap.toNat st.1.toNat st.2)
    (fun st => lkSlot24Array raw st.2) F1
    (fun _ hL => hL (0#64, _) m2
      ⟨Nat.zero_le _, hziL, by simp [hziC, lkHmapCountUsed], hziS,
        fun a b => ⟨fun h => absurd h (hziM a b), fun ⟨_, he, _⟩ => by simp at he⟩⟩
      (by dsimp only [F1]; sep_ac hm2))
    fun _ ⟨i, neC⟩ m3 ⟨hile, hnelen, hcnt, hst, hmem⟩ hm3 ih => ?_
  dsimp only [Blocks.get] at hile hnelen hcnt hst hmem hm3 ⊢
  by_cases hilt : i.toNat < cap.toNat
  · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_toNat (a := i) (by omega); have hiB : i.toNat < es.length := by omega
    obtain ⟨Rold, hslotOld, _⟩ := lkSlot24Array_focus_frame (base := entries) (m := m3) hiB
      (F := lkSlot24Array raw neC ⋆ MultiHeapInv mh regs1 (AllocMap.insert live raw newAllocCap) ⋆
        cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
        region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (oldAllocCap - cap.toNat * 24) ⋆
        newTail ⋆ R)
      (by dsimp only [F1, oldFoot, lkSlot24BufFoot] at hm3
          rw [ite_eq_right he0] at hm3; sep_ac hm3)
    rw [bv64_mul24_eq i (by omega)] at hslotOld; unfold lkSlot24Cell at hslotOld
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_group
      (fun _ mN => ∃ neN, lkRehashLoopInv es newCap.toNat (i.toNat + 1) neN ∧
        (lkSlot24Array raw neN ⋆ F1) mN)
      (fun _ _ mN ⟨neN, hinvN, hmN⟩ => ?_) (fun JN hJN => ?_)
    · sym => fsteps; tactic =>
        exact ih (i + 1#64, neN) mN (by dsimp only; omega)
          ⟨by dsimp only; omega, by simpa [hi1] using hinvN⟩ hmN
    by_cases hused : (es[i.toNat]'hiB).2.2 = 1#64
    · have hcntLt : lkHmapCountUsed neC < neC.length := by
        have := lkHmapCountUsed_take_lt_of_used hiB hused; omega
      obtain ⟨eIdx, heIdx, hneU⟩ := lkHmapCountUsed_exists_not_used neC hcntLt
      have heIdxLt : eIdx < newCap.toNat := by omega
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hPair _ _ _ _ ?_; dsimp only [lkHashPairSpec, vals, Arg.val]
      sym => fsteps_nogrp; ftactic =>
      let pa := (es[i.toNat]'hiB).1; let pb := (es[i.toNat]'hiB).2.1
      refine wp_while_record_pure (ts := [i64]) (α := BitVec 64) (fun idx => (idx, ()))
        (fun idx => (eIdx + newCap.toNat - idx.toNat) % newCap.toNat)
        (fun idx => idx.toNat < newCap.toNat)
        (fun _ hL => hL (lkHashPair pa pb &&& (newCap - 1#64)) (bv64_and_sub1_lt _ _ hnc0))
        fun _ idx hiltIdx ihIdx => ?_
      dsimp only [Blocks.get] at hiltIdx ⊢; have hidxB : idx.toNat < neC.length := by omega
      obtain ⟨Rne, hslotNe, hCloseNe⟩ := lkSlot24Array_focus_frame (m := m3) hidxB hm3
      rw [bv64_mul24_eq idx (by omega)] at hslotNe hCloseNe; unfold lkSlot24Cell at hslotNe
      by_cases hst1 : (neC[idx.toNat]'hidxB).2.2 = 1#64
      · have hdist := pow2_bv64_probe_dist_lt hnc0 hpow0 hnc_le heIdxLt hiltIdx
          (fun heq => by subst heq; exact hneU hst1)
        sym =>
          fsteps
          · tactic => exact hdist
          · tactic => exact bv64_and_sub1_lt _ _ hnc0
      sym => fsteps; tactic =>
        rename_i hm4
        exact ⟨_, lkRehashInsertStep hnelen hiB hidxB hused hst1 hcnt hst hmem,
          hCloseNe F1 (pa, pb, 1#64) _ (by unfold lkSlot24Cell; sep_ac hm4)⟩
    sym => fsteps; tactic =>
      obtain ⟨a, b⟩ := lkRehashSkipStep hiB hused hcnt hmem; exact ⟨neC, ⟨hnelen, a, hst, b⟩, hm3⟩
  have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
  rw [show es.take i.toNat = es by
    rw [show i.toNat = cap.toNat by omega, ← hesLen, List.take_length]] at hcnt hmem
  have hneEntries : raw ≠ entries := fun heq => by
    subst heq; rw [hrawNone] at hliveOld; nomatch hliveOld
  have hm3_reg := slot24Buf_to_region he0 hesLen hcapLe holdFit
    (F := MultiHeapInv mh regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 s entries ⋆
      cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆ lkSlot24Array raw neC ⋆ newTail ⋆ R)
    (by dsimp only [F1, oldFoot] at hm3; sep_ac hm3)
  sym => fsteps; ftactic =>
  apply wp_call_of_spec; refine hFree _ _ _ _ ?_; dsimp only [c0MheapFreeSpec, vals, Arg.val]
  refine ⟨regs1, AllocMap.insert live raw newAllocCap, cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆
    cell64 (s + 16#64) len ⋆ lkSlot24Array raw neC ⋆ newTail ⋆ R, ?_⟩
  rw [ite_eq_right he0]
  refine ⟨oldAllocCap, by rw [AllocMap.insert_ne _ (Ne.symm hneEntries)]; exact hliveOld,
    by sep_ac hm3_reg, fun regs2 m4 hgeom2 hm4 => ?_⟩
  sym => fsteps; tactic =>
    refine ⟨regs2, neC, sameRegionsGeom_trans hgeom1 hgeom2, hnelen, by simp [he0, hcnt], hst,
      fun a b => by simp [he0, hmem a b], ?_⟩
    rw [ite_eq_right he0]; sep_ac hm4

/-! ## 3. `lk_pset_insert` and `lk_hmap_insert` -/

@[expose] def lkPsetInsertSpec : Spec [i64, i64, i64, i64] [i32] :=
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
              (cap ≠ 0#64 → cap.ult ((len + 1#64) * 2#64) = false →
                regs1 = regs ∧ live1 = live ∧ entries1 = entries ∧ cap1 = cap ∧
                es1 = es ∧ allocCap1 = allocCap) ∧
              match lkPsetInsProbe es1 cap1 a b with
              | some (some dst) => r = 1#32 ∧ dst.toNat < cap1.toNat ∧
                  (MultiHeapInv mh regs1 live1 ⋆ lkPsetHdrMem s entries1 cap1 (len + 1#64) ⋆
                   lkSlot24BufFoot entries1 cap1 (es1.set dst.toNat (a, b, 1#64)) allocCap1 ⋆ R) m'
              | some none => r = 0#32 ∧
                  (MultiHeapInv mh regs1 live1 ⋆ lkPsetHdrMem s entries1 cap1 len ⋆
                   lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R) m'
              | none => r = 2#32 ∧
                  (MultiHeapInv mh regs1 live1 ⋆ lkPsetHdrMem s entries1 cap1 len ⋆
                   lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R) m')) →
          Q (r, ()) m'

theorem lk_pset_insert_wp (Γ : Env)
    (hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec)
    (hRehash : Γ.Has "lk_pset_rehash" lkPsetRehashSpec)
    (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec) :
    ∀ xs m Q X, lkPsetInsertSpec xs m Q X → Func.wp Γ lk_pset_insert.body xs m Q X := by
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
    (fun ⟨cap1, regs1, live1, entries1, es1, allocCap1⟩ m1 =>
      SameRegionsGeom regs regs1 ∧ entries1 ≠ 0#64 ∧ cap1 ≠ 0#64 ∧ es1.length = cap1.toNat ∧
      cap1.toNat < 2 ^ 59 ∧ cap1.toNat * 24 ≤ allocCap1 ∧ allocCap1 ≤ 2 ^ 64 ∧
      live1 entries1 = some allocCap1 ∧
      (cap ≠ 0#64 → cap.ult ((len + 1#64) * 2#64) = false →
        regs1 = regs ∧ live1 = live ∧ entries1 = entries ∧ cap1 = cap ∧
        es1 = es ∧ allocCap1 = allocCap) ∧
      (MultiHeapInv mh regs1 live1 ⋆ lkPsetHdrMem s entries1 cap1 len ⋆
       lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R) m1)
    (fun _ ⟨cap1, regs1, live1, entries1, es1, allocCap1⟩ m1
        ⟨hgeom1, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hnoReh, hm1⟩ => ?_)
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
            hcapLt1, hle1, hfit1, hlive1, hnoReh, by
              rw [← hpr]; refine ⟨rfl, hilt, ?_⟩; unfold lkPsetHdrMem lkSlot24BufFoot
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
                hcapLt1, hle1, hfit1, hlive1, hnoReh, by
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
        hle1, hfit1, hlive1, hnoReh, by
          rw [← hpr]; refine ⟨rfl, ?_⟩
          unfold lkPsetHdrMem lkSlot24BufFoot; rw [ite_eq_right he1]; sep_ac hm1⟩
  by_cases hc0 : cap = 0#64
  · subst hc0; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hRehash _ _ _ _ ?_; dsimp only [lkPsetRehashSpec, vals, Arg.val]
    refine ⟨regs, live, entries, 0#64, len, es, allocCap, R, hes,
      by unfold lkPsetHdrMem; sep_ac hm, fun ok m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨rfl, hnc0, _, _, _, regs1, ne, newEs, newAllocCap,
       hgeom1, hneNe, _, _, hle1, hfit1, hlen1, _, _, _, hm1⟩
    · sym => fsteps; tactic => exact Or.inl ⟨rfl, Or.inl rfl, hm1⟩
    have he0 : entries = 0#64 := hec.mpr rfl
    subst he0; simp only [↓reduceIte] at hm1; unfold lkPsetHdrMem at hm1
    sym => fsteps; tactic =>
      exact hJmain (16#64, regs1, AllocMap.insert live ne newAllocCap, ne, newEs, newAllocCap) m1
        ⟨hgeom1, hneNe, hnc0, hlen1, by decide, hle1, hfit1,
          AllocMap.insert_self live ne newAllocCap, fun hc _ => absurd rfl hc,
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
      ⟨rfl, hnc0, _, hncLe, _, regs1, ne, newEs, newAllocCap,
       hgeom1, hneNe, _, hneNone, hle1, hfit1, hlen1, _, _, _, hm1⟩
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
          fun _ hf => absurd (hgrow.symm.trans hf) (by decide), by unfold lkPsetHdrMem; sep_ac hm1⟩
  have hgrowF : cap.ult ((len + 1#64) * 2#64) = false := Bool.eq_false_iff.mpr hgrow
  have ⟨hesLen, hcapLt, _, hle, hfit, hlive⟩ := hes he0; sym => fsteps; tactic =>
    exact hJmain (cap, regs, live, entries, es, allocCap) m
      ⟨sameRegionsGeom_refl regs, he0, hc0, hesLen, hcapLt, hle, hfit, hlive,
        fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by unfold lkPsetHdrMem; sep_ac hm⟩

@[expose] def lkHmapInsertSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (mh, p, key, val, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (entries cap len tombs : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap : Nat) (R : Mem 64 → Prop),
      (entries = 0#64 ↔ cap = 0#64) ∧
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
        lkHmapCountUsed es ≤ len.toNat ∧
        cap.toNat * 24 ≤ allocCap ∧ allocCap ≤ 2 ^ 64 ∧ live entries = some allocCap) ∧
      (MultiHeapInv mh regs live ⋆ lkHmapHdrMem p entries cap len tombs ⋆
        lkSlot24BufFoot entries cap es allocCap ⋆ R) m ∧
      match (if entries = 0#64 then none else lkHmapLookup es cap key) with
      | some (slotIdx, _) =>
          ∀ m', (MultiHeapInv mh regs live ⋆ lkHmapHdrMem p entries cap len tombs ⋆
            lkSlot24BufFoot entries cap (es.set slotIdx.toNat (key, val, 1#64)) allocCap ⋆ R) m' →
            Q (1#64, ()) m'
      | none =>
          ∀ ok m', LkHmapInsMissPost mh p key val regs live entries cap len tombs es
            allocCap R ok m' → Q (ok, ()) m'

end

private theorem lk_hmap_insert_hit_wp {Γ : Env}
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    {mh p key val : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {regs : List RegionEntry} {live : AllocMap} {entries cap len tombs slotIdx oldVal : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat} {R : Mem 64 → Prop}
    (hec : entries = 0#64 ↔ cap = 0#64) (he0 : entries ≠ 0#64)
    (hes : es.length = cap.toNat ∧ cap.toNat < 2 ^ 59)
    (hlook : lkHmapLookup es cap key = some (slotIdx, oldVal))
    (hm : (MultiHeapInv mh regs live ⋆ lkHmapHdrMem p entries cap len tombs ⋆
      lkSlot24BufFoot entries cap es allocCap ⋆ R) m)
    (hPost : ∀ m', (MultiHeapInv mh regs live ⋆ lkHmapHdrMem p entries cap len tombs ⋆
      lkSlot24BufFoot entries cap (es.set slotIdx.toNat (key, val, 1#64)) allocCap ⋆ R) m' →
      Q (1#64, ()) m') :
    Func.wp Γ lk_hmap_insert.body (mh, p, key, val, ()) m Q X := by
  dsimp only [Func.wp, lk_hmap_insert, lk_hmap_insert_body]
  have hc0 : cap ≠ 0#64 := fun h => he0 (hec.mpr h)
  unfold lkHmapHdrMem lkSlot24BufFoot at hm; rw [ite_eq_right he0] at hm
  let tail0 := region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun J0 hJ0 => ?_)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun Jbrk hJbrk => ?_)
  refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => cap.toNat - st.2.toNat)
    (fun st => st.2.toNat ≤ cap.toNat ∧ st.1.toNat < cap.toNat ∧
      lkHmapProbeAux es (cap - 1#64) key st.1 (cap.toNat - st.2.toNat) = some (slotIdx, oldVal))
    (fun _ hL => hL (lkHashU64 key &&& (cap - 1#64), 0#64)
      ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc0, by simpa [lkHmapLookup, hc0] using hlook⟩)
    fun _ ⟨idx, step⟩ ⟨hsle, hilt, hpr⟩ ih => ?_
  dsimp only [Blocks.get] at hsle hilt hpr ⊢
  by_cases hslt : step.toNat < cap.toNat
  · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
    have hidxB : idx.toNat < es.length := by omega
    obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m) hidxB
      (F := MultiHeapInv mh regs live ⋆ cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
        cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆ tail0 ⋆ R)
      (by dsimp only [tail0]; sep_ac hm)
    rw [bv64_mul24_eq idx (by omega)] at hslot hClose; unfold lkSlot24Cell at hslot
    rw [show cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 by omega] at hpr
    unfold lkHmapProbeAux at hpr; rw [getD_eq_getElem hidxB] at hpr
    by_cases hst0 : (es[idx.toNat]'hidxB).2.2 = 0#64
    · simp only [hst0, ↓reduceIte] at hpr; nomatch hpr
    simp only [hst0, ↓reduceIte] at hpr; sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ mJ => mJ = m ∧
        lkHmapProbeAux es (cap - 1#64) key ((idx + 1#64) &&& (cap - 1#64))
          (cap.toNat - (step.toNat + 1)) = some (slotIdx, oldVal))
      (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J2 hJ2 => ?_)
    · subst mJ; have hs1 := bv64_add1_toNat (a := step) (by omega)
      sym => fsteps; tactic =>
        exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64) (by dsimp only; omega)
          ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc0, by simpa [hs1] using hpr'⟩
    by_cases hst1 : (es[idx.toNat]'hidxB).2.2 = 1#64
    · by_cases hkeq : (es[idx.toNat]'hidxB).1 = key
      · simp only [hst1, hkeq, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpr
        rcases hpr with ⟨rfl, _⟩; clear hm; sym => fsteps; tactic =>
          rename_i hm1
          have hm1' := hClose (MultiHeapInv mh regs live ⋆ cell64 p entries ⋆
            cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆
            tail0 ⋆ R) (key, val, 1#64) _ (by unfold lkSlot24Cell; rw [← hkeq, ← hst1]; sep_ac hm1)
          unfold lkHmapHdrMem lkSlot24BufFoot; rw [ite_eq_right he0]
          dsimp only [tail0] at hm1'; sep_ac hm1'
      · simp only [hst1, hkeq, and_false, ↓reduceIte] at hpr
        sym => fsteps; tactic => exact ⟨rfl, hpr⟩
    · simp only [hst1, false_and, ↓reduceIte] at hpr; sym => fsteps; tactic => exact ⟨rfl, hpr⟩
  rw [show cap.toNat - step.toNat = 0 by omega] at hpr; unfold lkHmapProbeAux at hpr; nomatch hpr

private theorem lk_hmap_insert_miss_wp {Γ : Env}
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hRehash : Γ.Has "lk_hmap_rehash" lkHmapRehashSpec)
    {mh p key val : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {regs : List RegionEntry} {live : AllocMap} {entries cap len tombs : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat} {R : Mem 64 → Prop}
    (hec : entries = 0#64 ↔ cap = 0#64)
    (hes : entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
      lkHmapCountUsed es ≤ len.toNat ∧ cap.toNat * 24 ≤ allocCap ∧ allocCap ≤ 2 ^ 64 ∧
      live entries = some allocCap)
    (hmiss : entries = 0#64 ∨ lkHmapLookup es cap key = none)
    (hm : (MultiHeapInv mh regs live ⋆ lkHmapHdrMem p entries cap len tombs ⋆
      lkSlot24BufFoot entries cap es allocCap ⋆ R) m)
    (hPost : ∀ ok m', LkHmapInsMissPost mh p key val regs live entries cap len tombs es allocCap R
      ok m' → Q (ok, ()) m') :
    Func.wp Γ lk_hmap_insert.body (mh, p, key, val, ()) m Q X := by
  dsimp only [Func.wp, lk_hmap_insert, lk_hmap_insert_body]; unfold lkHmapHdrMem at hm
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (fun _ m0 => m0 = m) (fun _ _ m0 hm0 => ?_) (fun J0 hJ0 => ?_)
  · subst m0
    refine wp_join_state1 (α := BitVec 64 × List RegionEntry × AllocMap × BitVec 64 ×
        BitVec 64 × List (BitVec 64 × BitVec 64 × BitVec 64) × Nat) (t := i64) (fun st => st.1)
      (fun ⟨cap1, regs1, live1, entries1, tombs1, es1, allocCap1⟩ m1 =>
        SameRegionsGeom regs regs1 ∧ entries1 ≠ 0#64 ∧ cap1 ≠ 0#64 ∧ es1.length = cap1.toNat ∧
        cap1.toNat < 2 ^ 59 ∧ cap1.toNat * 24 ≤ allocCap1 ∧ allocCap1 ≤ 2 ^ 64 ∧
        live1 entries1 = some allocCap1 ∧
        (cap ≠ 0#64 → (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = false →
          regs1 = regs ∧ live1 = live ∧ entries1 = entries ∧ cap1 = cap ∧
          tombs1 = tombs ∧ es1 = es ∧ allocCap1 = allocCap) ∧
        (MultiHeapInv mh regs1 live1 ⋆ lkHmapHdrMem p entries1 cap1 len tombs1 ⋆
         lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R) m1)
      (fun _ ⟨cap1, regs1, live1, entries1, tombs1, es1, allocCap1⟩ m1
          ⟨hgeom1, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hnoReh, hm1⟩ => ?_)
      (fun Jmain hJmain => ?_)
    · unfold lkHmapHdrMem lkSlot24BufFoot at hm1; rw [ite_eq_right he1] at hm1
      let tail1 := region (entries1 + BitVec.ofNat 64 (cap1.toNat * 24))
        (allocCap1 - cap1.toNat * 24)
      let Fbase := MultiHeapInv mh regs1 live1 ⋆ tail1 ⋆ R
      let Fhdr (l t : BitVec 64) :=
        cell64 p entries1 ⋆ cell64 (p + 8#64) cap1 ⋆ cell64 (p + 16#64) l ⋆ cell64 (p + 24#64) t
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
      sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_pure (ts := [i64, i64, i64])
        (α := BitVec 64 × BitVec 64 × BitVec 64) (fun st => (st.1, st.2.1, st.2.2, ()))
        (fun st => cap1.toNat - st.2.2.toNat)
        (fun st => st.2.2.toNat ≤ cap1.toNat ∧ st.1.toNat < cap1.toNat ∧
          (st.2.1 = cap1 ∨ st.2.1.toNat < cap1.toNat) ∧
          lkHmapInsProbeAux es1 cap1 (cap1 - 1#64) key st.1 st.2.1
            (cap1.toNat - st.2.2.toNat) = lkHmapInsProbe es1 cap1 key)
        (fun _ hL => hL (lkHashU64 key &&& (cap1 - 1#64), cap1, 0#64)
          ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc1, Or.inl rfl, rfl⟩)
        fun _ ⟨idx, ft, step⟩ ⟨hsle, hilt, hft, hpr⟩ ih => ?_
      dsimp only [Blocks.get] at hsle hilt hft hpr ⊢
      by_cases hslt : step.toNat < cap1.toNat
      · have hult : step.ult cap1 = true := by simp [BitVec.ult, hslt]
        have hidxB : idx.toNat < es1.length := by omega
        obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m1) hidxB
          (F := cell64 p entries1 ⋆ cell64 (p + 8#64) cap1 ⋆ cell64 (p + 16#64) len ⋆
            cell64 (p + 24#64) tombs1 ⋆ Fbase) (by dsimp only [Fbase, tail1]; sep_ac hm1)
        rw [bv64_mul24_eq idx (by omega)] at hslot hClose; unfold lkSlot24Cell at hslot
        rw [show cap1.toNat - step.toNat = (cap1.toNat - (step.toNat + 1)) + 1 by omega] at hpr
        unfold lkHmapInsProbeAux at hpr; rw [getD_eq_getElem hidxB] at hpr
        by_cases hst0 : (es1[idx.toNat]'hidxB).2.2 = 0#64
        · simp only [hst0, ↓reduceIte] at hpr
          by_cases hftLt : ft.toNat < cap1.toNat
          · have hftUlt : ft.ult cap1 = true := by simp [BitVec.ult, hftLt]
            simp only [hftLt, ↓reduceIte] at hpr; have hftB : ft.toNat < es1.length := by omega
            sym => fsteps_nogrp; ftactic =>
            clear hslot hClose
            obtain ⟨Rft, hslotFt, hCloseFt⟩ := lkSlot24Array_focus_frame (m := m1) hftB
              (F := cell64 p entries1 ⋆ cell64 (p + 8#64) cap1 ⋆ cell64 (p + 16#64) len ⋆
                cell64 (p + 24#64) tombs1 ⋆ Fbase) (by dsimp only [Fbase, tail1]; sep_ac hm1)
            clear hm1; rw [bv64_mul24_eq ft (by omega)] at hslotFt hCloseFt
            unfold lkSlot24Cell at hslotFt; sym => fsteps; tactic =>
              rename_i hm2
              have hm2' := hCloseFt (Fhdr (len + 1#64) (tombs1 - 1#64) ⋆ Fbase) (key, val, 1#64) _
                (by dsimp only [Fhdr]; unfold lkSlot24Cell; sep_ac hm2)
              exact Or.inr ⟨regs1, live1, entries1, cap1, tombs1, es1, allocCap1, hgeom1, he1, hc1,
                hes1, hcapLt1, hle1, hfit1, hlive1, hnoReh, by
                  rw [← hpr]; refine ⟨rfl, hftLt, ?_⟩; unfold lkHmapHdrMem lkSlot24BufFoot
                  rw [ite_eq_right he1]; dsimp only [Fhdr, Fbase, tail1] at hm2'; sep_ac hm2'⟩
          have hftUlt : ft.ult cap1 = false := by simp [BitVec.ult, hftLt]
          simp only [hftLt, ↓reduceIte] at hpr; clear hm1; sym => fsteps; tactic =>
            rename_i hm2
            have hm2' := hClose (Fhdr (len + 1#64) tombs1 ⋆ Fbase) (key, val, 1#64) _
              (by dsimp only [Fhdr]; unfold lkSlot24Cell; sep_ac hm2)
            exact Or.inr ⟨regs1, live1, entries1, cap1, tombs1, es1, allocCap1, hgeom1, he1, hc1,
              hes1, hcapLt1, hle1, hfit1, hlive1, hnoReh, by
                rw [← hpr]; refine ⟨rfl, hilt, ?_⟩; unfold lkHmapHdrMem lkSlot24BufFoot
                rw [ite_eq_right he1]; dsimp only [Fhdr, Fbase, tail1] at hm2'; sep_ac hm2'⟩
        simp only [hst0, ↓reduceIte] at hpr; sym => fsteps_nogrp; ftactic =>
        refine wp_join_group
          (fun _ mJ => mJ = m1 ∧ lkHmapInsProbeAux es1 cap1 (cap1 - 1#64) key
            ((idx + 1#64) &&& (cap1 - 1#64))
            (if (es1[idx.toNat]'hidxB).2.2 = 2#64 ∧ ft = cap1 then idx else ft)
            (cap1.toNat - (step.toNat + 1)) = lkHmapInsProbe es1 cap1 key)
          (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J2 hJ2 => ?_)
        · subst mJ
          let ftNext := if (es1[idx.toNat]'hidxB).2.2 = 2#64 ∧ ft = cap1 then idx else ft
          have hftNext : ftNext = cap1 ∨ ftNext.toNat < cap1.toNat := by
            dsimp only [ftNext]; split; exact Or.inr hilt; exact hft
          have hs1 := bv64_add1_toNat (a := step) (by omega)
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m2 => v = ftNext ∧ m2 = m1) (fun _ v m2 ⟨hv, hm2⟩ => ?_) (fun J3 hJ3 => ?_)
          · subst v; subst m2; sym => fsteps; tactic =>
              exact ih ((idx + 1#64) &&& (cap1 - 1#64), ftNext, step + 1#64) (by dsimp only; omega)
                ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc1, hftNext,
                  by simpa [hs1, ftNext] using hpr'⟩
          by_cases hst2 : (es1[idx.toNat]'hidxB).2.2 = 2#64
          · by_cases hftc : ft = cap1 <;>
              (sym => fsteps; tactic => exact ⟨by simp [ftNext, hst2, hftc], rfl⟩)
          · sym => fsteps; tactic => exact ⟨by simp [ftNext, hst2], rfl⟩
        by_cases hst1 : (es1[idx.toNat]'hidxB).2.2 = 1#64
        · by_cases hkeq : (es1[idx.toNat]'hidxB).1 = key
          · simp only [hst1, hkeq, and_self, ↓reduceIte] at hpr; clear hm1; sym => fsteps; tactic =>
              rename_i hm2
              have hm2' := hClose (Fhdr len tombs1 ⋆ Fbase) (key, val, 1#64) _
                (by dsimp only [Fhdr]; unfold lkSlot24Cell; rw [← hkeq, ← hst1]; sep_ac hm2)
              exact Or.inr ⟨regs1, live1, entries1, cap1, tombs1, es1, allocCap1, hgeom1, he1, hc1,
                hes1, hcapLt1, hle1, hfit1, hlive1, hnoReh, by
                  rw [← hpr]; refine ⟨rfl, hilt, ?_⟩; unfold lkHmapHdrMem lkSlot24BufFoot
                  rw [ite_eq_right he1]; dsimp only [Fhdr, Fbase, tail1] at hm2'; sep_ac hm2'⟩
          · simp only [hst1, hkeq, and_false, ↓reduceIte] at hpr
            sym => fsteps; tactic => exact ⟨rfl, by rw [hst1]; exact hpr⟩
        · simp only [hst1, false_and, ↓reduceIte] at hpr
          sym => fsteps; tactic => exact ⟨rfl, hpr⟩
      have hult : step.ult cap1 = false := by simp [BitVec.ult, hslt]
      rw [show cap1.toNat - step.toNat = 0 by omega] at hpr; unfold lkHmapInsProbeAux at hpr
      by_cases hftLt : ft.toNat < cap1.toNat
      · have hftUlt : ft.ult cap1 = true := by simp [BitVec.ult, hftLt]
        simp only [hftLt, ↓reduceIte] at hpr; have hftB : ft.toNat < es1.length := by omega
        obtain ⟨Rft, hslotFt, hCloseFt⟩ := lkSlot24Array_focus_frame (m := m1) hftB
          (F := cell64 p entries1 ⋆ cell64 (p + 8#64) cap1 ⋆ cell64 (p + 16#64) len ⋆
            cell64 (p + 24#64) tombs1 ⋆ Fbase) (by dsimp only [Fbase, tail1]; sep_ac hm1)
        clear hm1; rw [bv64_mul24_eq ft (by omega)] at hslotFt hCloseFt
        unfold lkSlot24Cell at hslotFt; sym => fsteps; tactic =>
          rename_i hm2
          have hm2' := hCloseFt (Fhdr (len + 1#64) (tombs1 - 1#64) ⋆ Fbase) (key, val, 1#64) _
            (by dsimp only [Fhdr]; unfold lkSlot24Cell; sep_ac hm2)
          exact Or.inr ⟨regs1, live1, entries1, cap1, tombs1, es1, allocCap1, hgeom1, he1, hc1,
            hes1, hcapLt1, hle1, hfit1, hlive1, hnoReh, by
              rw [← hpr]; refine ⟨rfl, hftLt, ?_⟩; unfold lkHmapHdrMem lkSlot24BufFoot
              rw [ite_eq_right he1]; dsimp only [Fhdr, Fbase, tail1] at hm2'; sep_ac hm2'⟩
      have hftUlt : ft.ult cap1 = false := by simp [BitVec.ult, hftLt]
      simp only [hftLt, ↓reduceIte] at hpr
      sym => fsteps; tactic =>
        exact Or.inr ⟨regs1, live1, entries1, cap1, tombs1, es1, allocCap1, hgeom1, he1, hc1, hes1,
          hcapLt1, hle1, hfit1, hlive1, hnoReh, by
            rw [← hpr]; refine ⟨rfl, ?_⟩
            unfold lkHmapHdrMem lkSlot24BufFoot; rw [ite_eq_right he1]; sep_ac hm1⟩
    by_cases hc0 : cap = 0#64
    · subst hc0; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hRehash _ _ _ _ ?_; dsimp only [lkHmapRehashSpec, vals, Arg.val]
      refine ⟨regs, live, entries, 0#64, len, tombs, es, allocCap, R, hes,
        by unfold lkHmapHdrMem; sep_ac hm, fun ok m1 hres => ?_⟩
      rcases hres with ⟨rfl, _, hm1⟩ |
        ⟨rfl, hnc0, _, _, _, regs1, ne, newEs, newAllocCap,
         hgeom1, hneNe, _, _, hle1, hfit1, hlen1, _, _, _, hm1⟩
      · sym => fsteps; tactic => exact Or.inl ⟨rfl, Or.inl rfl, hm1⟩
      have he0 : entries = 0#64 := hec.mpr rfl
      subst he0; simp only [↓reduceIte] at hm1; unfold lkHmapHdrMem at hm1
      sym => fsteps; tactic =>
        refine hJmain (16#64, regs1, AllocMap.insert live ne newAllocCap, ne, 0#64, newEs,
          newAllocCap) m1 ⟨hgeom1, hneNe, hnc0, hlen1, by decide, hle1, hfit1,
          AllocMap.insert_self live ne newAllocCap, fun hc _ => absurd rfl hc,
          by unfold lkHmapHdrMem; sep_ac hm1⟩
    have he0 : entries ≠ 0#64 := fun h => hc0 (hec.mp h)
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun xs mJ => Jmain xs mJ)
      (fun _ xs mJ h => by dsimp only [Blocks.get, wp, vals, Arg.val]; exact h) (fun J2 hJ2 => ?_)
    by_cases hgrow : (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = true
    · sym => fsteps_nogrp; ftactic =>
      let targetCap := if cap.ule (len * 2#64) then cap <<< (1 : Nat) else cap
      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
        (fun v m1 => v = targetCap ∧ m1 = m) (fun _ v m1 ⟨hv, hm1⟩ => ?_) (fun Jt hJt => ?_)
      · subst v; subst m1; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; refine hRehash _ _ _ _ ?_
        dsimp only [lkHmapRehashSpec, vals, Arg.val]
        refine ⟨regs, live, entries, cap, len, tombs, es, allocCap, R, hes,
          by unfold lkHmapHdrMem; sep_ac hm, fun ok m2 hres => ?_⟩
        rcases hres with ⟨rfl, _, hm2⟩ |
          ⟨rfl, hnc0, _, hncLe, _, regs1, ne, newEs, newAllocCap,
           hgeom1, hneNe, _, hneNone, hle1, hfit1, hlen1, _, _, _, hm2⟩
        · sym => fsteps; tactic => exact Or.inl ⟨rfl, Or.inr hgrow, hm2⟩
        rw [ite_eq_right he0] at hm2
        have hneOld : ne ≠ entries := fun h => by
          subst h; rw [hneNone] at hes; nomatch (hes he0).2.2.2.2.2
        have hlive1 : ((AllocMap.insert live ne newAllocCap).erase entries) ne =
            some newAllocCap := by rw [AllocMap.erase_ne _ hneOld, AllocMap.insert_self]
        unfold lkHmapHdrMem at hm2; sym => fsteps; tactic =>
          exact hJmain (targetCap, regs1, (AllocMap.insert live ne newAllocCap).erase entries, ne,
            0#64, newEs, newAllocCap) m2 ⟨hgeom1, hneNe, hnc0, hlen1,
            Nat.lt_of_le_of_lt hncLe (by decide), hle1, hfit1, hlive1,
            fun _ hf => absurd (hgrow.symm.trans hf) (by decide),
            by unfold lkHmapHdrMem; sep_ac hm2⟩
      by_cases hdbl : cap.ule (len * 2#64) = true
      · sym => fsteps; tactic => exact ⟨by simp [targetCap, hdbl], rfl⟩
      · have hdblF : cap.ule (len * 2#64) = false := Bool.eq_false_iff.mpr hdbl
        sym => fsteps; tactic => exact ⟨by simp [targetCap, hdblF], rfl⟩
    have hgrowF : (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = false :=
      Bool.eq_false_iff.mpr hgrow
    have ⟨hesLen, hcapLt, _, hle, hfit, hlive⟩ := hes he0; sym => fsteps; tactic =>
      exact hJmain (cap, regs, live, entries, tombs, es, allocCap) m
        ⟨sameRegionsGeom_refl regs, he0, hc0, hesLen, hcapLt, hle, hfit, hlive,
          fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by unfold lkHmapHdrMem; sep_ac hm⟩
  by_cases hc0 : cap = 0#64; · subst hc0; sym => fsteps; tactic => rfl
  have he0 : entries ≠ 0#64 := fun h => hc0 (hec.mp h)
  have hlNone : lkHmapLookup es cap key = none := hmiss.resolve_left he0
  have ⟨hesLen, hcapLt, _, _, _, _⟩ := hes he0
  unfold lkSlot24BufFoot at hm; rw [ite_eq_right he0] at hm
  let tail0 := region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (fun _ mB => mB = m) (fun _ _ mB hB => hJ0 () mB hB) (fun Jbrk hJbrk => ?_)
  refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => cap.toNat - st.2.toNat)
    (fun st => st.2.toNat ≤ cap.toNat ∧ st.1.toNat < cap.toNat ∧
      lkHmapProbeAux es (cap - 1#64) key st.1 (cap.toNat - st.2.toNat) = none)
    (fun _ hL => hL (lkHashU64 key &&& (cap - 1#64), 0#64)
      ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc0, by simpa [lkHmapLookup, hc0] using hlNone⟩)
    fun _ ⟨idx, step⟩ ⟨hsle, hilt, hpr⟩ ih => ?_
  dsimp only [Blocks.get] at hsle hilt hpr ⊢
  by_cases hslt : step.toNat < cap.toNat
  · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
    have hidxB : idx.toNat < es.length := by omega
    obtain ⟨R', hslot, _⟩ := lkSlot24Array_focus_frame (m := m) hidxB
      (F := MultiHeapInv mh regs live ⋆ cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
        cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆ tail0 ⋆ R)
      (by dsimp only [tail0]; sep_ac hm)
    rw [bv64_mul24_eq idx (by omega)] at hslot; unfold lkSlot24Cell at hslot
    rw [show cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 by omega] at hpr
    unfold lkHmapProbeAux at hpr; rw [getD_eq_getElem hidxB] at hpr
    by_cases hst0 : (es[idx.toNat]'hidxB).2.2 = 0#64; · sym => fsteps; tactic => rfl
    simp only [hst0, ↓reduceIte] at hpr; sym => fsteps_nogrp; ftactic =>
    refine wp_join_group
      (fun _ mJ => mJ = m ∧ lkHmapProbeAux es (cap - 1#64) key ((idx + 1#64) &&& (cap - 1#64))
        (cap.toNat - (step.toNat + 1)) = none) (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J2 hJ2 => ?_)
    · subst mJ; have hs1 := bv64_add1_toNat (a := step) (by omega)
      sym => fsteps; tactic =>
        exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64) (by dsimp only; omega)
          ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc0, by simpa [hs1] using hpr'⟩
    by_cases hst1 : (es[idx.toNat]'hidxB).2.2 = 1#64
    · by_cases hkeq : (es[idx.toNat]'hidxB).1 = key
      · simp only [hst1, hkeq, and_self, ↓reduceIte] at hpr; nomatch hpr
      · simp only [hst1, hkeq, and_false, ↓reduceIte] at hpr
        sym => fsteps; tactic => exact ⟨rfl, hpr⟩
    · simp only [hst1, false_and, ↓reduceIte] at hpr; sym => fsteps; tactic => exact ⟨rfl, hpr⟩
  have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
  sym => fsteps; tactic => rfl

public section

theorem lk_hmap_insert_wp (Γ : Env)
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hRehash : Γ.Has "lk_hmap_rehash" lkHmapRehashSpec) :
    ∀ xs m Q X, lkHmapInsertSpec xs m Q X → Func.wp Γ lk_hmap_insert.body xs m Q X := by
  rintro ⟨mh, p, key, val, ⟨⟩⟩ m Q X
    ⟨regs, live, entries, cap, len, tombs, es, allocCap, R, hec, hes, hm, hPost⟩
  by_cases he0 : entries = 0#64
  · rw [ite_eq_left he0] at hPost
    exact lk_hmap_insert_miss_wp hHash hRehash hec hes (Or.inl he0) hm hPost
  · rw [ite_eq_right he0] at hPost; cases hlook : lkHmapLookup es cap key with
    | none =>
      rw [hlook] at hPost
      exact lk_hmap_insert_miss_wp hHash hRehash hec hes (Or.inr hlook) hm hPost
    | some pr =>
      rcases pr with ⟨slotIdx, oldVal⟩; rw [hlook] at hPost
      exact lk_hmap_insert_hit_wp hHash hec he0 ⟨(hes he0).1, (hes he0).2.1⟩ hlook hm hPost

end

/-! ## 4. `LkTwoZoneExtInv` Helpers for RC-Owning `LkHashMap` -/

private theorem lkSlot24BufFoot_mem_base {entries cap : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat}
    (he0 : entries ≠ 0#64) (hpos : 0 < allocCap) (hlen : es.length = cap.toNat) {mB : Mem 64}
    (hm : lkSlot24BufFoot entries cap es allocCap mB) : entries ∈ mB := by
  unfold lkSlot24BufFoot at hm; rw [ite_eq_right he0] at hm
  by_cases hc : 0 < cap.toNat
  · exact sep_mem_of_left hm (fun _ => mem_dom_of_lkSlot24Array_pos (by omega))
  rw [show cap.toNat = 0 by omega, Nat.zero_mul, BitVec.add_zero, Nat.sub_zero] at hm
  exact sep_mem_of_left (sep_cast hm (sep_comm _ _)) (fun _ => mem_dom_of_region_pos hpos)

private theorem lkHmapExt_framed {p entries cap len tombs : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat}
    {ext0 : AllocMap} {R : Mem 64 → Prop} (hfr : LkExtFramed ext0 R)
    (hpos : entries ≠ 0#64 → 0 < allocCap ∧ es.length = cap.toNat) :
    LkExtFramed (lkHmapExt entries allocCap ext0)
      (lkHmapHdrMem p entries cap len tombs ⋆ lkSlot24BufFoot entries cap es allocCap ⋆ R) := by
  unfold lkHmapExt
  by_cases he0 : entries = 0#64
  · rw [ite_eq_left he0]; exact lkExtFramed_sep_right hfr
  · rw [ite_eq_right he0]; have ⟨hp, hl⟩ := hpos he0
    intro q c hqc mF hmF
    exact lkExtFramed_insert (cap := allocCap)
      (fun _ hm => lkSlot24BufFoot_mem_base he0 hp hl hm) (lkExtFramed_sep_right hfr) q c hqc mF
      (sep_cast hmF (by ac_rfl) :
        (lkSlot24BufFoot entries cap es allocCap ⋆ (lkHmapHdrMem p entries cap len tombs ⋆ R)) mF)

private theorem lkRcBandOk_inc_cancel {h : LeanObjHdr} (hok : lkRcBandOk h 1) :
    lkRcIsLastRef (lkIncRcN h 1).rc = false ∧ lkDecRc1 (lkIncRcN h 1) = h := by
  have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
  have hsk : lkRcSticky.toNat = 0x90000000 := rfl
  have notLast : ∀ x : BitVec 32, x.toNat ≠ 1 → x.toNat ≠ 0xFFFFFFFF → lkRcIsLastRef x = false := by
    intro x h1 h2; unfold lkRcIsLastRef lkRcLastMt
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨fun he => h1 (by rw [he]; rfl), fun he => h2 (by rw [he]; rfl)⟩
  rcases hok with h0 | hsf | hst | hmt
  · rw [lkIncRcN_persistent_noop h 1 h0, lkDecRc1_persistent_noop h h0]
    exact ⟨by rw [h0]; decide, rfl⟩
  · unfold lkRcIsStickyFrozen at hsf; simp only [decide_eq_true_eq] at hsf
    rw [lkIncRcN_sticky_frozen h 1 hsf.1 hsf.2, lkDecRc1_stickyDrop_frozen h hsf.1 (by omega)]
    exact ⟨notLast _ (by omega) (by omega), rfl⟩
  · refine ⟨?_, lkDecRc1_incRc1_cancel h hst⟩
    by_cases h0 : h.rc = 0#32; · rw [lkIncRcN_persistent_noop h 1 h0, h0]; decide
    have hpos : 0 < h.rc.toNat := by
      have : h.rc.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq hz); omega
    have hnot1 : ¬ (1 = 0 ∨ h.rc = 0#32) := fun hc => hc.elim (by decide) h0
    have hlt1 : h.rc.toNat < 2 ^ 31 := by omega
    unfold lkIncRcN; simp only [hnot1, hlt1, hst, ↓reduceIte]
    have htn : (BitVec.ofNat 32 (h.rc.toNat + 1)).toNat = h.rc.toNat + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact notLast _ (by omega) (by omega)
  · refine ⟨?_, lkDecRc1_incRc1_cancel_mt h hmt⟩; have hlt32 := h.rc.isLt
    have hne0 : h.rc ≠ 0#32 := fun hz => by rw [hz] at hmt; simp [hsd] at hmt
    have hnot1 : ¬ (1 = 0 ∨ h.rc = 0#32) := fun hc => hc.elim (by decide) hne0
    have h1 : ¬ (h.rc.toNat < 2 ^ 31) := by omega
    have h2 : ¬ (h.rc.toNat ≤ lkRcSticky.toNat) := by omega
    have h3 : 1 < h.rc.toNat - lkRcSticky.toNat := by omega
    unfold lkIncRcN; simp only [hnot1, h1, h2, h3, ↓reduceIte]
    have htn : (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat = h.rc.toNat - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact notLast _ (by omega) (by omega)

private theorem lkDecReady_share_cancel {rt v : BitVec 64} {H_persist : LkPersistMap}
    {H_heap : LkHeapMap} (hwf : LkTwoZoneWf H_persist H_heap v) (m0 : Mem 64) :
    LkDecReady rt H_persist (lkTwoZoneShareStep H_heap v) v H_heap m0 := by
  unfold LkDecReady
  by_cases hskip : v = 0#64 ∨ isTaggedScalar v = true; · simp [lkTwoZoneShareStep, hskip]
  simp only [hskip, ↓reduceIte]
  rcases hwf with rfl | hsc | ⟨hnone, po, hPp⟩ | ⟨eo, hHp, hok⟩
  · exact absurd (Or.inl rfl) hskip
  · exact absurd (Or.inr hsc) hskip
  · simp [lkTwoZoneShareStep, hskip, LkHeapMap.incAtN, hnone]; exact ⟨po, hPp⟩
  · have ⟨hnl, hcan⟩ := lkRcBandOk_inc_cancel hok
    have hsh : lkTwoZoneShareStep H_heap v =
        H_heap.insert v { eo with hdr := lkIncRcN eo.hdr 1 } := by
      simp [lkTwoZoneShareStep, hskip, LkHeapMap.incAtN, hHp]
    rw [hsh, lkHeapMap_insert_self]; dsimp only; rw [ite_eq_right (by simp [hnl])]
    unfold LkHeapMap.decSharedAt; rw [lkHeapMap_insert_self]; dsimp only; rw [hcan]
    funext q; by_cases hq : q = v <;> simp [LkHeapMap.insert, hq, hHp]

private def lkZoneCore_insert {rt : BitVec 64} {H : LkHeapMap} {ext ext0 : AllocMap}
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0) {regs' : List RegionEntry}
    {ne : BitVec 64} {nc : Nat} (hext : ext = ext0) (hneNone : w.live ne = none) :
    LkZoneCoreData rt H [] LkHeapMap.empty 0 (AllocMap.insert ext0 ne nc) 0 :=
  { w with
    regs := regs', live := AllocMap.insert w.live ne nc,
    capPos := fun hpos =>
      have ⟨a, b, c, d, e⟩ := w.capPos hpos
      have hne : w.rm.delStack ≠ ne := fun h => by rw [h, hneNone] at b; nomatch b
      ⟨a, by rw [AllocMap.insert_ne _ hne]; exact b, c, d, e⟩,
    extra := fun q c hqc => by
      by_cases hqn : q = ne
      · subst hqn; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
        exact AllocMap.insert_self _ _ _
      · rw [AllocMap.insert_ne _ hqn] at hqc ⊢; exact w.extra q c (by rw [hext]; exact hqc),
    objWf := fun q o hqo =>
      have hwf := w.objWf q o hqo
      have hqn : q ≠ ne := fun h => by rw [h, hneNone] at hwf; nomatch hwf.2.2.2.2.1
      ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
       by rw [AllocMap.insert_ne _ hqn]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, fun d l hdl =>
        have hd := hwf.2.2.2.2.2.2 d l hdl
        have hdn : d ≠ ne := fun h => by rw [h, hneNone] at hd; nomatch hd.2.2
        ⟨hd.1, hd.2.1, by rw [AllocMap.insert_ne _ hdn]; exact hd.2.2⟩⟩,
    liveDom := fun q => by
      by_cases hqn : q = ne; · subst hqn; simp [AllocMap.insert_self]
      simp only [AllocMap.insert_ne _ hqn, w.liveDom q, hext] }

private def lkZoneCore_erase {rt : BitVec 64} {H : LkHeapMap} {ext ext0 : AllocMap}
    {entries : BitVec 64} {cap : Nat}
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0) {regs' : List RegionEntry}
    (hext : ext = AllocMap.insert ext0 entries cap) (hext0None : ext0 entries = none)
    (hEnotA : entries ∉ w.addrs) (hEneDS : 0 < w.rm.delCap → entries ≠ w.rm.delStack)
    (hEnotMpz : ∀ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) →
      o.pay.mpzBuf? = some (entries, lc) → False) :
    LkZoneCoreData rt H [] LkHeapMap.empty 0 ext0 0 :=
  { w with
    regs := regs', live := w.live.erase entries,
    capPos := fun hpos =>
      have ⟨a, b, c, d, e⟩ := w.capPos hpos
      ⟨a, by rw [AllocMap.erase_ne _ (Ne.symm (hEneDS hpos))]; exact b, c, d, e⟩,
    extra := fun q c hqc => by
      have hqE : q ≠ entries := fun h => by subst h; rw [hext0None] at hqc; nomatch hqc
      rw [AllocMap.erase_ne _ hqE]
      exact w.extra q c (by rw [hext, AllocMap.insert_ne _ hqE]; exact hqc),
    objWf := fun q o hqo =>
      have hwf := w.objWf q o hqo
      have hqE : q ≠ entries := fun h => by
        subst h; rcases hqo with h1 | h2
        · exact hEnotA ((w.domH q).mp ⟨o, h1⟩)
        · simp [LkHeapMap.empty] at h2
      ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
       by rw [AllocMap.erase_ne _ hqE]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, fun d l hdl =>
        have hd := hwf.2.2.2.2.2.2 d l hdl
        have hdE : d ≠ entries := fun h => hEnotMpz q o l hqo (h ▸ hdl)
        ⟨hd.1, hd.2.1, by rw [AllocMap.erase_ne _ hdE]; exact hd.2.2⟩⟩,
    liveDom := fun q => by
      by_cases hqE : q = entries
      · subst hqE; refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, ?_⟩
        rintro (h1 | h2 | ⟨hp, h3⟩ | ⟨_, h4⟩ | ⟨r, o, lc, hro, hmb⟩)
        · exact absurd h1 hEnotA
        · simp at h2
        · exact absurd h3 (hEneDS hp)
        · rw [hext0None] at h4; nomatch h4
        · exact False.elim (hEnotMpz r o lc hro hmb)
      simp only [AllocMap.erase_ne _ hqE, w.liveDom q, hext, AllocMap.insert_ne _ hqE] }

private theorem lkTwoZoneExt_pack_core {rt : BitVec 64} {H : LkHeapMap} {Hp : LkPersistMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hdisjHP : ∀ p, H p = none ∨ Hp p = none)
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0)
    (hm : (w.mem ⋆ LkPersistMem Hp ⋆ F) m) : (LkTwoZoneExtInv rt H Hp ext ⋆ F) m :=
  sep_pure_l.mpr ⟨hdisjHP,
    sep_cast (lkZoneCore_pack w (F := LkPersistMem Hp ⋆ F) (sep_cast hm (by ac_rfl))) (by ac_rfl)⟩

private theorem lkTwoZoneExt_split_eq {rt : BitVec 64} {H : LkHeapMap} {Hp : LkPersistMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H Hp ext ⋆ F) m) :
    ∃ mTZ, (Eq mTZ ⋆ F) m ∧ ∀ (F' : Mem 64 → Prop) (m' : Mem 64), (Eq mTZ ⋆ F') m' →
      (LkTwoZoneExtInv rt H Hp ext ⋆ F') m' ∧ ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m' := by
  obtain ⟨mTZ, mRest, hmu, hd, hmTZ, hmRest⟩ := sep_iff.mp hm
  have hmEq : (Eq mTZ ⋆ F) m := sep_iff.mpr ⟨mTZ, mRest, hmu, hd, rfl, hmRest⟩
  exact ⟨mTZ, hmEq, fun _ _ h' =>
    ⟨sep_mono (fun _ h => h ▸ hmTZ) h', lkTwoZoneExt_hasDelCap_of_eq_subheap hmTZ hmEq h'⟩⟩

private theorem lkZoneCore_buf_disj {rt p entries cap len tombs : BitVec 64}
    {H : LkHeapMap} {Hp : LkPersistMap} {ext ext0 : AllocMap}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0)
    (hfr : LkExtFramed ext0 R) (he0 : entries ≠ 0#64) (hesLen : es.length = cap.toNat)
    (hposO : 0 < allocCap) (hleO : cap.toNat * 24 ≤ allocCap) (hfitO : allocCap ≤ 2 ^ 64)
    (hmW : (w.mem ⋆ (LkPersistMem Hp ⋆ lkHmapHdrMem p entries cap len tombs ⋆
      lkSlot24BufFoot entries cap es allocCap ⋆ R)) m) :
    (region entries allocCap ⋆ w.mem ⋆ LkPersistMem Hp ⋆
      lkHmapHdrMem p entries cap len tombs ⋆ R) m ∧
    entries ∉ w.addrs ∧ (0 < w.rm.delCap → entries ≠ w.rm.delStack) ∧
    (∀ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) →
      o.pay.mpzBuf? = some (entries, lc) → False) ∧ ext0 entries = none := by
  have hmReg := slot24Buf_to_region he0 hesLen hleO hfitO
    (F := w.mem ⋆ LkPersistMem Hp ⋆ lkHmapHdrMem p entries cap len tombs ⋆ R) (by sep_ac hmW)
  have ⟨hA, _, hDS, hM⟩ := lkZoneCore_disjoint_of_region (p := entries) (cap := allocCap)
    (F := LkPersistMem Hp ⋆ lkHmapHdrMem p entries cap len tombs ⋆ R) w hposO
    (sep_cast hmReg (by ac_rfl))
  exact ⟨sep_cast hmReg (by ac_rfl), hA, hDS, hM, lkExtFramed_disj_region hposO hfr
    (sep_cast hmReg (by ac_rfl) : (region entries allocCap ⋆
      (w.mem ⋆ LkPersistMem Hp ⋆ lkHmapHdrMem p entries cap len tombs) ⋆ R) m)⟩

private theorem lkHmapRehashSpec_twoZoneExt {rt p newCap : BitVec 64}
    {H_heap : LkHeapMap} {H_persist : LkPersistMap} {ext0 : AllocMap}
    {entries cap len tombs : BitVec 64} {es : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {oldAllocCap : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Qpost : Post [i64]} {X : XPost}
    (hfr : LkExtFramed ext0 R)
    (hes : entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
      lkHmapCountUsed es ≤ len.toNat ∧ 0 < oldAllocCap ∧
      cap.toNat * 24 ≤ oldAllocCap ∧ oldAllocCap ≤ 2 ^ 64)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist (lkHmapExt entries oldAllocCap ext0) ⋆
      lkHmapHdrMem p entries cap len tombs ⋆ lkSlot24BufFoot entries cap es oldAllocCap ⋆ R) m)
    (hQ : ∀ ok m',
      ((ok = 0#64 ∧
        (LkTwoZoneExtInv rt H_heap H_persist (lkHmapExt entries oldAllocCap ext0) ⋆
         lkHmapHdrMem p entries cap len tombs ⋆
         lkSlot24BufFoot entries cap es oldAllocCap ⋆ R) m') ∨
       (ok = 1#64 ∧ newCap ≠ 0#64 ∧ newCap.toNat ≤ 0x08000000 ∧
        ∃ (ne : BitVec 64) (newEs : List (BitVec 64 × BitVec 64 × BitVec 64)) (newAllocCap : Nat),
          ne ≠ 0#64 ∧ 0 < newAllocCap ∧ newCap.toNat * 24 ≤ newAllocCap ∧ newAllocCap ≤ 2 ^ 64 ∧
          newEs.length = newCap.toNat ∧
          (∀ k v, (∃ e ∈ newEs, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v) ↔
            (entries ≠ 0#64 ∧ ∃ e ∈ es, e.2.2 = 1#64 ∧ e.1 = k ∧ e.2.1 = v)) ∧
          (LkTwoZoneExtInv rt H_heap H_persist (lkHmapExt ne newAllocCap ext0) ⋆
           lkHmapHdrMem p ne newCap len 0#64 ⋆
           lkSlot24BufFoot ne newCap newEs newAllocCap ⋆ R) m')) →
      Qpost (ok, ()) m') :
    lkHmapRehashSpec (rt, p, newCap, ()) m Qpost X := by
  let ext := lkHmapExt entries oldAllocCap ext0
  let oldFoot := lkSlot24BufFoot entries cap es oldAllocCap
  rcases sep_pure_l.mp (sep_cast hm (by dsimp only [ext, oldFoot]; ac_rfl) :
    (LkTwoZoneExtInv rt H_heap H_persist ext ⋆
      (lkHmapHdrMem p entries cap len tombs ⋆ oldFoot ⋆ R)) m) with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem H_persist ⋆ lkHmapHdrMem p entries cap len tombs ⋆ oldFoot ⋆ R)) m)
  let zRest := lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist
  have hliveOld : entries ≠ 0#64 → w.live entries = some oldAllocCap := fun he0 =>
    w.extra entries oldAllocCap (by dsimp only [ext, lkHmapExt]; rw [ite_eq_right he0]
                                    exact AllocMap.insert_self _ _ _)
  dsimp only [lkHmapRehashSpec]
  refine ⟨w.regs, w.live, entries, cap, len, tombs, es, oldAllocCap, zRest ⋆ R,
    fun he0 => have ⟨a, b, c, _, d, e⟩ := hes he0; ⟨a, b, c, d, e, hliveOld he0⟩,
    by dsimp only [LkZoneCoreData.mem, zRest, oldFoot] at hmW ⊢; sep_ac hmW, fun ok m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨rfl, hnc0, _, hncLe, _, regs', ne, newEs, newAllocCap,
     _, hneNe, _, hneNone, hle', hfit', hlen', _, _, hmem', hm'⟩
  · have hm0' := lkTwoZoneExt_pack_core hdisjHP w
      (F := lkHmapHdrMem p entries cap len tombs ⋆ oldFoot ⋆ R)
      (by dsimp only [LkZoneCoreData.mem, zRest, oldFoot] at hm' ⊢; sep_ac hm')
    exact hQ 0#64 m' (Or.inl ⟨rfl, sep_cast hm0' (by dsimp only [ext, oldFoot]; ac_rfl)⟩)
  · have hnePos : 0 < newAllocCap := by
      have : newCap.toNat ≠ 0 := fun h => hnc0 (BitVec.eq_of_toNat_eq h); omega
    have hextNe : lkHmapExt ne newAllocCap ext0 = AllocMap.insert ext0 ne newAllocCap := by
      unfold lkHmapExt; rw [ite_eq_right hneNe]
    by_cases he0 : entries = 0#64
    · rw [ite_eq_left he0] at hm'
      have hextEq : ext = ext0 := by dsimp only [ext, lkHmapExt]; rw [ite_eq_left he0]
      let w1 := lkZoneCore_insert w (regs' := regs') (nc := newAllocCap) hextEq hneNone
      have hm1' := lkTwoZoneExt_pack_core hdisjHP w1
        (F := lkHmapHdrMem p ne newCap len 0#64 ⋆ lkSlot24BufFoot ne newCap newEs newAllocCap ⋆ R)
        (by dsimp only [w1, lkZoneCore_insert, LkZoneCoreData.mem, zRest] at hm' ⊢; sep_ac hm')
      exact hQ 1#64 m' (Or.inr ⟨rfl, hnc0, hncLe, ne, newEs, newAllocCap, hneNe, hnePos, hle',
        hfit', hlen', hmem', by rw [hextNe]; sep_ac hm1'⟩)
    rw [ite_eq_right he0] at hm'; have ⟨hesLen, _, _, hposO, hleO, hfitO⟩ := hes he0
    have hneEntries : ne ≠ entries := fun h => by
      subst h; rw [hneNone] at hliveOld; nomatch hliveOld he0
    have ⟨_, hEnotA, hEneDS, hEnotMpz, hext0None⟩ :=
      lkZoneCore_buf_disj w hfr he0 hesLen hposO hleO hfitO hmW
    have hextEq : ext = AllocMap.insert ext0 entries oldAllocCap := by
      dsimp only [ext, lkHmapExt]; rw [ite_eq_right he0]
    let w1 := lkZoneCore_erase w (regs' := regs') hextEq hext0None hEnotA hEneDS hEnotMpz
    have hneNone1 : w1.live ne = none := by
      dsimp only [w1, lkZoneCore_erase]; rw [AllocMap.erase_ne _ hneEntries, hneNone]
    let w2 := lkZoneCore_insert w1 (regs' := regs') (nc := newAllocCap) rfl hneNone1
    have hliveEq : (AllocMap.insert w.live ne newAllocCap).erase entries = w2.live := by
      funext q; dsimp only [w2, w1, lkZoneCore_insert, lkZoneCore_erase]
      by_cases hqe : q = entries <;> by_cases hqn : q = ne <;>
        simp [AllocMap.erase, AllocMap.insert, hqe, hqn, hneEntries, Ne.symm hneEntries]
    rw [hliveEq] at hm'
    have hm1' := lkTwoZoneExt_pack_core hdisjHP w2
      (F := lkHmapHdrMem p ne newCap len 0#64 ⋆ lkSlot24BufFoot ne newCap newEs newAllocCap ⋆ R)
      (by dsimp only [w2, w1, lkZoneCore_insert, lkZoneCore_erase, LkZoneCoreData.mem, zRest]
            at hm' ⊢; sep_ac hm')
    exact hQ 1#64 m' (Or.inr ⟨rfl, hnc0, hncLe, ne, newEs, newAllocCap, hneNe, hnePos, hle',
      hfit', hlen', hmem', by rw [hextNe]; sep_ac hm1'⟩)

private theorem lkHmapDestroySpec_twoZoneExt {rt p : BitVec 64}
    {H_heap : LkHeapMap} {H_persist : LkPersistMap} {ext0 : AllocMap}
    {entries cap len tombs : BitVec 64} {es : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {allocCap : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Qpost : Post []} {X : XPost}
    (hfr : LkExtFramed ext0 R)
    (hes : entries ≠ 0#64 → es.length = cap.toNat ∧ 0 < allocCap ∧
      cap.toNat * 24 ≤ allocCap ∧ allocCap ≤ 2 ^ 64)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist (lkHmapExt entries allocCap ext0) ⋆
      lkHmapHdrMem p entries cap len tombs ⋆ lkSlot24BufFoot entries cap es allocCap ⋆ R) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H_heap H_persist ext0 ⋆
      lkHmapHdrMem p 0#64 0#64 0#64 0#64 ⋆ R) m' → Qpost () m') :
    lkHmapDestroySpec (rt, p, ()) m Qpost X := by
  let ext := lkHmapExt entries allocCap ext0
  rcases sep_pure_l.mp (sep_cast hm (by dsimp only [ext]; ac_rfl) :
    (LkTwoZoneExtInv rt H_heap H_persist ext ⋆
      (lkHmapHdrMem p entries cap len tombs ⋆ lkSlot24BufFoot entries cap es allocCap ⋆ R)) m)
    with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆
      lkHmapHdrMem p entries cap len tombs ⋆ lkSlot24BufFoot entries cap es allocCap ⋆ R)) m)
  let zRest := lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist
  dsimp only [lkHmapDestroySpec]; refine ⟨w.regs, w.live, entries, cap, len, tombs, zRest ⋆ R, ?_⟩
  by_cases he0 : entries = 0#64
  · subst he0; simp only [↓reduceIte]; unfold lkSlot24BufFoot at hmW
    simp only [↓reduceIte, sep_emp] at hmW
    have hextEq : ext = ext0 := by dsimp only [ext, lkHmapExt]; simp
    refine ⟨by dsimp only [LkZoneCoreData.mem, zRest] at hmW ⊢; sep_ac hmW, fun m' hm' => ?_⟩
    have hm0' := lkTwoZoneExt_pack_core hdisjHP w (F := lkHmapHdrMem p 0#64 0#64 0#64 0#64 ⋆ R)
      (by dsimp only [LkZoneCoreData.mem, zRest] at hm' ⊢; sep_ac hm')
    rw [hextEq] at hm0'; exact hQ m' (by sep_ac hm0')
  · rw [ite_eq_right he0]; have ⟨hesLen, hposO, hleO, hfitO⟩ := hes he0
    have hextEq : ext = AllocMap.insert ext0 entries allocCap := by
      dsimp only [ext, lkHmapExt]; rw [ite_eq_right he0]
    have hliveE : w.live entries = some allocCap :=
      w.extra entries allocCap (by rw [hextEq]; exact AllocMap.insert_self _ _ _)
    have ⟨hmReg, hEnotA, hEneDS, hEnotMpz, hext0None⟩ :=
      lkZoneCore_buf_disj w hfr he0 hesLen hposO hleO hfitO hmW
    refine ⟨allocCap, hliveE, by dsimp only [LkZoneCoreData.mem, zRest] at hmReg ⊢; sep_ac hmReg,
      fun regs' m' _ hm' => ?_⟩
    let w1 := lkZoneCore_erase w (regs' := regs') hextEq hext0None hEnotA hEneDS hEnotMpz
    have hm1' := lkTwoZoneExt_pack_core hdisjHP w1 (F := lkHmapHdrMem p 0#64 0#64 0#64 0#64 ⋆ R)
      (by dsimp only [w1, lkZoneCore_erase, LkZoneCoreData.mem, zRest] at hm' ⊢; sep_ac hm')
    exact hQ m' (by sep_ac hm1')

/-! ## 5. `lk_obj_hmap_erase`, `lk_obj_hmap_destroy`, and `lk_obj_hmap_insert` -/

public section

@[expose] def lkObjHmapEraseSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, p, key, ()) m Q _ =>
    ∃ (H_heap H_heap' : LkHeapMap) (H_persist : LkPersistMap) (ext0 : AllocMap)
      (entries cap len tombs : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap : Nat) (R : Mem 64 → Prop),
      LkExtFramed ext0 R ∧
      (entries ≠ 0#64 → cap ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧ 0 < allocCap) ∧
      let ext := lkHmapExt entries allocCap ext0
      (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ lkHmapHdrMem p entries cap len tombs ⋆
        lkSlot24BufFoot entries cap es allocCap ⋆ R) m ∧
      match (if cap = 0#64 ∨ entries = 0#64 then none else lkHmapLookup es cap key) with
      | none => Q (0#32, ()) m
      | some (slotIdx, oldVal) =>
          LkDecReady rt H_persist H_heap oldVal H_heap' m ∧
          ∀ m', (LkTwoZoneExtInv rt H_heap' H_persist ext ⋆
            lkHmapHdrMem p entries cap (len - 1#64) (tombs + 1#64) ⋆
            lkSlot24BufFoot entries cap (es.set slotIdx.toNat (0#64, 0#64, 2#64)) allocCap ⋆ R) m' →
            Q (1#32, ()) m'

theorem lk_obj_hmap_erase_wp (Γ : Env)
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec) (hDec : Γ.Has "lk_dec" lkDecExtSpec) :
    ∀ xs m Q X, lkObjHmapEraseSpec xs m Q X → Func.wp Γ lk_obj_hmap_erase.body xs m Q X := by
  rintro ⟨rt, p, key, ⟨⟩⟩ m Q X
    ⟨H_heap, H_heap', H_persist, ext0, entries, cap, len, tombs, es, allocCap, R,
     hfr, hes, hm, hPost⟩
  dsimp only [Func.wp, lk_obj_hmap_erase, lk_obj_hmap_erase_body]
  let ext := lkHmapExt entries allocCap ext0; unfold lkHmapHdrMem at hm
  by_cases hc0 : cap = 0#64; · subst hc0; simp only [true_or, ↓reduceIte] at hPost; sym => fsteps
  by_cases he0 : entries = 0#64
  · subst he0; simp only [or_true, ↓reduceIte] at hPost; sym => fsteps
  rw [ite_eq_right (fun h : cap = 0#64 ∨ entries = 0#64 => h.elim hc0 he0)] at hPost
  have ⟨hesLen, hcapLt, hposA⟩ := hes he0 hc0
  unfold lkSlot24BufFoot at hm; rw [ite_eq_right he0] at hm
  let tail0 := region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => cap.toNat - st.2.toNat)
    (fun st => st.2.toNat ≤ cap.toNat ∧ st.1.toNat < cap.toNat ∧
      lkHmapProbeAux es (cap - 1#64) key st.1 (cap.toNat - st.2.toNat) = lkHmapLookup es cap key)
    (fun _ hL => hL (lkHashU64 key &&& (cap - 1#64), 0#64)
      ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc0, by simp [lkHmapLookup, hc0]⟩)
    fun _ ⟨idx, step⟩ ⟨hsle, hilt, hpr⟩ ih => ?_
  dsimp only [Blocks.get] at hsle hilt hpr ⊢
  by_cases hslt : step.toNat < cap.toNat
  · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
    have hidxB : idx.toNat < es.length := by omega
    obtain ⟨mTZ, hmEq, hReTZ⟩ := lkTwoZoneExt_split_eq
      (sep_cast hm (by dsimp only [ext, tail0]; ac_rfl) :
        (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
          cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆ lkSlot24Array entries es ⋆
          tail0 ⋆ R)) m)
    obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m) hidxB
      (F := Eq mTZ ⋆ cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        cell64 (p + 24#64) tombs ⋆ tail0 ⋆ R) (by sep_ac hmEq)
    rw [bv64_mul24_eq idx (by omega)] at hslot hClose; unfold lkSlot24Cell at hslot
    rw [show cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 by omega] at hpr
    unfold lkHmapProbeAux at hpr; rw [getD_eq_getElem hidxB] at hpr
    by_cases hst0 : (es[idx.toNat]'hidxB).2.2 = 0#64
    · simp only [hst0, ↓reduceIte] at hpr; rw [← hpr] at hPost; dsimp only at hPost; sym => fsteps
    simp only [hst0, ↓reduceIte] at hpr; sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ mJ => mJ = m ∧
        lkHmapProbeAux es (cap - 1#64) key ((idx + 1#64) &&& (cap - 1#64))
          (cap.toNat - (step.toNat + 1)) = lkHmapLookup es cap key)
      (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J2 hJ2 => ?_)
    · subst mJ; have hs1 := bv64_add1_toNat (a := step) (by omega)
      sym => fsteps; tactic =>
        exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64) (by dsimp only; omega)
          ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc0, by simpa [hs1] using hpr'⟩
    by_cases hst1 : (es[idx.toNat]'hidxB).2.2 = 1#64
    · by_cases hkeq : (es[idx.toNat]'hidxB).1 = key
      · simp only [hst1, hkeq, and_self, ↓reduceIte] at hpr
        rw [← hpr] at hPost; dsimp only at hPost; rcases hPost with ⟨hready, hQ⟩
        clear hm hmEq; sym => fsteps_nogrp; ftactic =>
        rename_i m1 hm1
        have hm1a := hClose (Eq mTZ ⋆ cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
          cell64 (p + 16#64) (len - 1#64) ⋆ cell64 (p + 24#64) (tombs + 1#64) ⋆ tail0 ⋆ R)
          (0#64, 0#64, 2#64) m1 (by unfold lkSlot24Cell; sep_ac hm1)
        let es' := es.set idx.toNat (0#64, 0#64, 2#64)
        obtain ⟨hm1TZ, hcap1⟩ := hReTZ (lkHmapHdrMem p entries cap (len - 1#64) (tombs + 1#64) ⋆
          lkSlot24BufFoot entries cap es' allocCap ⋆ R) m1
          (by unfold lkHmapHdrMem lkSlot24BufFoot; rw [ite_eq_right he0]
              dsimp only [tail0] at hm1a; sep_ac hm1a)
        have hExtFr' := lkHmapExt_framed (p := p) (entries := entries) (cap := cap)
          (len := len - 1#64) (tombs := tombs + 1#64) (es := es') (allocCap := allocCap) hfr
          fun _ => ⟨hposA, by simp [es', hesLen]⟩
        apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
        refine lkDecExtSpec_of_ready hExtFr' (lkDecReady_mono hcap1 hready) hm1TZ
          fun _ m2 _ hm2 => ?_
        sym => fsteps; tactic => sep_ac hm2
      · simp only [hst1, hkeq, and_false, ↓reduceIte] at hpr
        sym => fsteps; tactic => exact ⟨rfl, hpr⟩
    · simp only [hst1, false_and, ↓reduceIte] at hpr; sym => fsteps; tactic => exact ⟨rfl, hpr⟩
  have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
  rw [show cap.toNat - step.toNat = 0 by omega] at hpr; unfold lkHmapProbeAux at hpr
  rw [← hpr] at hPost; dsimp only at hPost; sym => fsteps

@[expose] def lkObjHmapDestroySpec : Spec [i64, i64] [] :=
  fun (rt, p, ()) m Q _ =>
    ∃ (H_heap H_heap' : LkHeapMap) (H_persist : LkPersistMap) (ext0 : AllocMap)
      (entries cap len tombs : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap : Nat) (R : Mem 64 → Prop),
      LkExtFramed ext0 R ∧
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧ 0 < allocCap ∧
        cap.toNat * 24 ≤ allocCap ∧ allocCap ≤ 2 ^ 64) ∧
      (if entries = 0#64 then H_heap' = H_heap
       else LkObjHmapDropRel rt H_persist es m cap.toNat H_heap H_heap') ∧
      let ext := lkHmapExt entries allocCap ext0
      (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ lkHmapHdrMem p entries cap len tombs ⋆
        lkSlot24BufFoot entries cap es allocCap ⋆ R) m ∧
      ∀ m', (LkTwoZoneExtInv rt H_heap' H_persist ext0 ⋆
        lkHmapHdrMem p 0#64 0#64 0#64 0#64 ⋆ R) m' → Q () m'

theorem lk_obj_hmap_destroy_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtSpec) (hDestroy : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec) :
    ∀ xs m Q X, lkObjHmapDestroySpec xs m Q X → Func.wp Γ lk_obj_hmap_destroy.body xs m Q X := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q X
    ⟨H_heap, H_heap', H_persist, ext0, entries, cap, len, tombs, es, allocCap, R, hfr, hes, hrel,
     hm, hQ⟩
  dsimp only [Func.wp, lk_obj_hmap_destroy, lk_obj_hmap_destroy_body]
  let ext := lkHmapExt entries allocCap ext0; unfold lkHmapHdrMem at hm
  by_cases he0 : entries = 0#64
  · subst he0; rw [ite_eq_left rfl] at hrel; subst H_heap'
    sym => fsteps; ftactic =>
    apply wp_call_of_spec; refine hDestroy _ _ _ _ ?_; dsimp only [vals, Arg.val]
    exact lkHmapDestroySpec_twoZoneExt (es := es) (cap := cap) (allocCap := allocCap)
      hfr (fun h => absurd rfl h) (by unfold lkHmapHdrMem; sep_ac hm) hQ
  rw [ite_eq_right he0] at hrel; have ⟨hesLen, hcapLt, hposA, hleA, hfitA⟩ := hes he0
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group
    (fun _ mJ => (LkTwoZoneExtInv rt H_heap' H_persist ext ⋆ lkHmapHdrMem p entries cap len tombs ⋆
      lkSlot24BufFoot entries cap es allocCap ⋆ R) mJ)
    (fun _ _ mJ hmJ => ?_) (fun J hJ => ?_)
  · apply wp_call_of_spec; refine hDestroy _ _ _ _ ?_; dsimp only [vals, Arg.val]
    exact lkHmapDestroySpec_twoZoneExt hfr (fun _ => ⟨hesLen, hposA, hleA, hfitA⟩) hmJ hQ
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64 × LkHeapMap) (fun st => (st.1, ()))
    (fun st => cap.toNat - st.1.toNat)
    (fun st ml => st.1.toNat ≤ cap.toNat ∧ (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k ml) ∧
      LkObjHmapDropRel rt H_persist es m (cap.toNat - st.1.toNat) st.2 H_heap' ∧
      (LkTwoZoneExtInv rt st.2 H_persist ext ⋆ lkHmapHdrMem p entries cap len tombs ⋆
        lkSlot24BufFoot entries cap es allocCap ⋆ R) ml)
    (fun _ hL => hL (0#64, H_heap) m ⟨Nat.zero_le _, fun _ h => h, hrel,
      by unfold lkHmapHdrMem; dsimp only [ext]; sep_ac hm⟩)
    fun _ ⟨i, Hcur⟩ m1 ⟨hile, hcap, hrc, hm1⟩ ih => ?_
  dsimp only [Blocks.get] at hile hcap hrc hm1 ⊢
  by_cases hilt : i.toNat < cap.toNat
  · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_toNat (a := i) (by omega); have hiB : i.toNat < es.length := by omega
    rw [show cap.toNat - i.toNat = (cap.toNat - (i.toNat + 1)) + 1 by omega] at hrc
    unfold LkObjHmapDropRel at hrc; dsimp only at hrc
    rw [show es.length - (cap.toNat - (i.toNat + 1) + 1) = i.toNat by omega,
      getD_eq_getElem hiB] at hrc
    obtain ⟨R', hslot, _⟩ := lkSlot24Array_focus_frame (base := entries) (m := m1) hiB
      (F := LkTwoZoneExtInv rt Hcur H_persist ext ⋆ lkHmapHdrMem p entries cap len tombs ⋆
        region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆ R)
      (by unfold lkSlot24BufFoot at hm1; rw [ite_eq_right he0] at hm1; sep_ac hm1)
    rw [bv64_mul24_eq i (by omega)] at hslot; unfold lkSlot24Cell at hslot
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_group
      (fun _ mN => ∃ HN, (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k mN) ∧
        LkObjHmapDropRel rt H_persist es m (cap.toNat - (i.toNat + 1)) HN H_heap' ∧
        (LkTwoZoneExtInv rt HN H_persist ext ⋆ lkHmapHdrMem p entries cap len tombs ⋆
          lkSlot24BufFoot entries cap es allocCap ⋆ R) mN)
      (fun _ _ mN ⟨HN, hcN, hrcN, hmN⟩ => ?_) (fun JN hJN => ?_)
    · sym => fsteps; tactic =>
        exact ih (i + 1#64, HN) mN (by dsimp only; omega)
          ⟨by dsimp only; omega, hcN, by simpa [hi1] using hrcN, hmN⟩
    by_cases hused : (es[i.toNat]'hiB).2.2 = 1#64
    · rw [ite_eq_left hused] at hrc; rcases hrc with ⟨H1, hready, hrc1⟩
      have hExtFr := lkHmapExt_framed (p := p) (entries := entries) (len := len) (tombs := tombs)
        (es := es) (cap := cap) (allocCap := allocCap) hfr fun _ => ⟨hposA, hesLen⟩
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
      refine lkDecExtSpec_of_ready hExtFr (lkDecReady_mono hcap hready)
        (sep_cast hm1 (by dsimp only [ext]; ac_rfl)) fun _ m2 hc2 hm2 => ?_
      sym => fsteps; tactic =>
        exact ⟨H1, fun k hk => hc2 k (hcap k hk), hrc1, sep_cast hm2 (by dsimp only [ext]; ac_rfl)⟩
    · rw [ite_eq_right hused] at hrc; sym => fsteps; tactic => exact ⟨Hcur, hcap, hrc, hm1⟩
  have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
  rw [show cap.toNat - i.toNat = 0 by omega] at hrc; unfold LkObjHmapDropRel at hrc; subst hrc
  sym => fsteps; tactic => exact hm1

/-- Named postcondition for the miss/insert path of `lk_obj_hmap_insert`. -/
@[expose] def LkObjHmapInsMissPost (rt p key val : BitVec 64)
    (H_heap : LkHeapMap) (H_persist : LkPersistMap) (ext0 : AllocMap)
    (entries cap len tombs : BitVec 64) (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (allocCap : Nat) (R : Mem 64 → Prop) (ok : BitVec 64) (m' : Mem 64) : Prop :=
  (ok = 0#64 ∧ (cap = 0#64 ∨ (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = true) ∧
    (LkTwoZoneExtInv rt H_heap H_persist (lkHmapExt entries allocCap ext0) ⋆
     lkHmapHdrMem p entries cap len tombs ⋆ lkSlot24BufFoot entries cap es allocCap ⋆ R) m') ∨
  (∃ (entries1 cap1 tombs1 : BitVec 64) (es1 : List (BitVec 64 × BitVec 64 × BitVec 64))
     (allocCap1 : Nat),
     entries1 ≠ 0#64 ∧ cap1 ≠ 0#64 ∧ es1.length = cap1.toNat ∧ cap1.toNat < 2 ^ 59 ∧
     0 < allocCap1 ∧ cap1.toNat * 24 ≤ allocCap1 ∧ allocCap1 ≤ 2 ^ 64 ∧
     let ext1 := lkHmapExt entries1 allocCap1 ext0
     let H1 := lkTwoZoneShareStep H_heap val
     match lkHmapInsProbe es1 cap1 key with
     | .insertEmpty dst => ok = 1#64 ∧ dst.toNat < cap1.toNat ∧
         (LkTwoZoneExtInv rt H1 H_persist ext1 ⋆ lkHmapHdrMem p entries1 cap1 (len + 1#64) tombs1 ⋆
          lkSlot24BufFoot entries1 cap1 (es1.set dst.toNat (key, val, 1#64)) allocCap1 ⋆ R) m'
     | .insertTomb dst => ok = 1#64 ∧ dst.toNat < cap1.toNat ∧
         (LkTwoZoneExtInv rt H1 H_persist ext1 ⋆
          lkHmapHdrMem p entries1 cap1 (len + 1#64) (tombs1 - 1#64) ⋆
          lkSlot24BufFoot entries1 cap1 (es1.set dst.toNat (key, val, 1#64)) allocCap1 ⋆ R) m'
     | .full => ok = 0#64 ∧
         (LkTwoZoneExtInv rt H_heap H_persist ext1 ⋆ lkHmapHdrMem p entries1 cap1 len tombs1 ⋆
          lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R) m'
     | .update _ _ => False)

@[expose] def lkObjHmapInsertSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, p, key, val, ()) m Q _ =>
    ∃ (H_heap H_upd : LkHeapMap) (H_persist : LkPersistMap) (ext0 : AllocMap)
      (entries cap len tombs : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap : Nat) (R : Mem 64 → Prop),
      LkExtFramed ext0 R ∧
      LkTwoZoneWf H_persist H_heap val ∧
      (entries = 0#64 ↔ cap = 0#64) ∧
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
        lkHmapCountUsed es ≤ len.toNat ∧ 0 < allocCap ∧
        cap.toNat * 24 ≤ allocCap ∧ allocCap ≤ 2 ^ 64) ∧
      let ext := lkHmapExt entries allocCap ext0
      (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ lkHmapHdrMem p entries cap len tombs ⋆
        lkSlot24BufFoot entries cap es allocCap ⋆ R) m ∧
      match (if entries = 0#64 then none else lkHmapLookup es cap key) with
      | some (slotIdx, oldVal) =>
          LkDecReady rt H_persist (lkTwoZoneShareStep H_heap val) oldVal H_upd m ∧
          ∀ m', (LkTwoZoneExtInv rt H_upd H_persist ext ⋆ lkHmapHdrMem p entries cap len tombs ⋆
            lkSlot24BufFoot entries cap (es.set slotIdx.toNat (key, val, 1#64)) allocCap ⋆ R) m' →
            Q (1#64, ()) m'
      | none =>
          (entries ≠ 0#64 → ∀ e ∈ es, e.2.2 = 1#64 → e.1 ≠ key) ∧
          ∀ ok m', LkObjHmapInsMissPost rt p key val H_heap H_persist ext0
            entries cap len tombs es allocCap R ok m' → Q (ok, ()) m'

end

private theorem lk_obj_hmap_insert_hit_wp {Γ : Env}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hDec : Γ.Has "lk_dec" lkDecExtSpec)
    {rt p key val : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {H_heap H_upd : LkHeapMap} {H_persist : LkPersistMap} {ext0 : AllocMap}
    {entries cap len tombs slotIdx oldVal : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat} {R : Mem 64 → Prop}
    (hfr : LkExtFramed ext0 R) (hwfVal : LkTwoZoneWf H_persist H_heap val)
    (hec : entries = 0#64 ↔ cap = 0#64) (he0 : entries ≠ 0#64)
    (hes : es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧ 0 < allocCap)
    (hlook : lkHmapLookup es cap key = some (slotIdx, oldVal))
    (hready : LkDecReady rt H_persist (lkTwoZoneShareStep H_heap val) oldVal H_upd m)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist (lkHmapExt entries allocCap ext0) ⋆
      lkHmapHdrMem p entries cap len tombs ⋆ lkSlot24BufFoot entries cap es allocCap ⋆ R) m)
    (hPost : ∀ m', (LkTwoZoneExtInv rt H_upd H_persist (lkHmapExt entries allocCap ext0) ⋆
      lkHmapHdrMem p entries cap len tombs ⋆
      lkSlot24BufFoot entries cap (es.set slotIdx.toNat (key, val, 1#64)) allocCap ⋆ R) m' →
      Q (1#64, ()) m') :
    Func.wp Γ lk_obj_hmap_insert.body (rt, p, key, val, ()) m Q X := by
  dsimp only [Func.wp, lk_obj_hmap_insert, lk_obj_hmap_insert_body]
  have hc0 : cap ≠ 0#64 := fun h => he0 (hec.mpr h)
  let ext := lkHmapExt entries allocCap ext0; let H1 := lkTwoZoneShareStep H_heap val
  apply wp_call_of_spec; refine hInc _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine lkIncSpec_twoZoneExt hwfVal (sep_cast hm (by dsimp only [ext]; ac_rfl) :
    (LkTwoZoneExtInv rt H_heap H_persist ext ⋆
      (lkHmapHdrMem p entries cap len tombs ⋆ lkSlot24BufFoot entries cap es allocCap ⋆ R)) m)
    fun m1 hc1 hm1 => ?_
  unfold lkHmapHdrMem lkSlot24BufFoot at hm1; rw [ite_eq_right he0] at hm1
  let tail0 := region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun J0 hJ0 => ?_)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun Jbrk hJbrk => ?_)
  refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => cap.toNat - st.2.toNat)
    (fun st => st.2.toNat ≤ cap.toNat ∧ st.1.toNat < cap.toNat ∧
      lkHmapProbeAux es (cap - 1#64) key st.1 (cap.toNat - st.2.toNat) = some (slotIdx, oldVal))
    (fun _ hL => hL (lkHashU64 key &&& (cap - 1#64), 0#64)
      ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc0, by simpa [lkHmapLookup, hc0] using hlook⟩)
    fun _ ⟨idx, step⟩ ⟨hsle, hilt, hpr⟩ ih => ?_
  dsimp only [Blocks.get] at hsle hilt hpr ⊢
  by_cases hslt : step.toNat < cap.toNat
  · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
    have hidxB : idx.toNat < es.length := by omega
    obtain ⟨mTZ, hm1Eq, hReTZ⟩ := lkTwoZoneExt_split_eq
      (sep_cast hm1 (by dsimp only [H1, tail0]; ac_rfl) : (LkTwoZoneExtInv rt H1 H_persist ext ⋆
        (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
         cell64 (p + 24#64) tombs ⋆ lkSlot24Array entries es ⋆ tail0 ⋆ R)) m1)
    obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m1) hidxB
      (F := Eq mTZ ⋆ cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        cell64 (p + 24#64) tombs ⋆ tail0 ⋆ R) (by sep_ac hm1Eq)
    rw [bv64_mul24_eq idx (by omega)] at hslot hClose; unfold lkSlot24Cell at hslot
    rw [show cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 by omega] at hpr
    unfold lkHmapProbeAux at hpr; rw [getD_eq_getElem hidxB] at hpr
    by_cases hst0 : (es[idx.toNat]'hidxB).2.2 = 0#64
    · simp only [hst0, ↓reduceIte] at hpr; nomatch hpr
    simp only [hst0, ↓reduceIte] at hpr; sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ mJ => mJ = m1 ∧
        lkHmapProbeAux es (cap - 1#64) key ((idx + 1#64) &&& (cap - 1#64))
          (cap.toNat - (step.toNat + 1)) = some (slotIdx, oldVal))
      (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J2 hJ2 => ?_)
    · subst mJ; have hs1 := bv64_add1_toNat (a := step) (by omega)
      sym => fsteps; tactic =>
        exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64) (by dsimp only; omega)
          ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc0, by simpa [hs1] using hpr'⟩
    by_cases hst1 : (es[idx.toNat]'hidxB).2.2 = 1#64
    · by_cases hkeq : (es[idx.toNat]'hidxB).1 = key
      · simp only [hst1, hkeq, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpr
        rcases hpr with ⟨rfl, hvalEq⟩; clear hm1 hm1Eq; sym => fsteps_nogrp; ftactic =>
        rename_i m2 hm2
        have hm2a := hClose (Eq mTZ ⋆ cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
          cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆ tail0 ⋆ R) (key, val, 1#64) m2
          (by unfold lkSlot24Cell; rw [← hkeq, ← hst1]; sep_ac hm2)
        let es' := es.set idx.toNat (key, val, 1#64)
        obtain ⟨hm2TZ, hcap2⟩ := hReTZ (lkHmapHdrMem p entries cap len tombs ⋆
          lkSlot24BufFoot entries cap es' allocCap ⋆ R) m2
          (by unfold lkHmapHdrMem lkSlot24BufFoot; rw [ite_eq_right he0]
              dsimp only [tail0] at hm2a; sep_ac hm2a)
        have hExtFr' := lkHmapExt_framed (p := p) (entries := entries) (cap := cap) (len := len)
          (tombs := tombs) (es := es') (allocCap := allocCap) hfr
          fun _ => ⟨hes.2.2, by simp [es', hes.1]⟩
        apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]; rw [hvalEq]
        refine lkDecExtSpec_of_ready hExtFr'
          (lkDecReady_mono (fun k hk => hcap2 k (hc1 k hk)) hready) hm2TZ fun _ m3 _ hm3 => ?_
        sym => fsteps; tactic => sep_ac hm3
      · simp only [hst1, hkeq, and_false, ↓reduceIte] at hpr
        sym => fsteps; tactic => exact ⟨rfl, hpr⟩
    · simp only [hst1, false_and, ↓reduceIte] at hpr; sym => fsteps; tactic => exact ⟨rfl, hpr⟩
  rw [show cap.toNat - step.toNat = 0 by omega] at hpr; unfold lkHmapProbeAux at hpr; nomatch hpr

private theorem lk_obj_hmap_insert_miss_wp {Γ : Env}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hDec : Γ.Has "lk_dec" lkDecExtSpec) (hRehash : Γ.Has "lk_hmap_rehash" lkHmapRehashSpec)
    {rt p key val : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {H_heap : LkHeapMap} {H_persist : LkPersistMap} {ext0 : AllocMap}
    {entries cap len tombs : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat} {R : Mem 64 → Prop}
    (hfr : LkExtFramed ext0 R) (hwfVal : LkTwoZoneWf H_persist H_heap val)
    (hec : entries = 0#64 ↔ cap = 0#64)
    (hes : entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
      lkHmapCountUsed es ≤ len.toNat ∧ 0 < allocCap ∧
      cap.toNat * 24 ≤ allocCap ∧ allocCap ≤ 2 ^ 64)
    (hmiss : entries = 0#64 ∨ lkHmapLookup es cap key = none)
    (hNoKey : entries ≠ 0#64 → ∀ e ∈ es, e.2.2 = 1#64 → e.1 ≠ key)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist (lkHmapExt entries allocCap ext0) ⋆
      lkHmapHdrMem p entries cap len tombs ⋆ lkSlot24BufFoot entries cap es allocCap ⋆ R) m)
    (hPost : ∀ ok m', LkObjHmapInsMissPost rt p key val H_heap H_persist ext0
      entries cap len tombs es allocCap R ok m' → Q (ok, ()) m') :
    Func.wp Γ lk_obj_hmap_insert.body (rt, p, key, val, ()) m Q X := by
  dsimp only [Func.wp, lk_obj_hmap_insert, lk_obj_hmap_insert_body]
  let ext := lkHmapExt entries allocCap ext0; let H1 := lkTwoZoneShareStep H_heap val
  apply wp_call_of_spec; refine hInc _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine lkIncSpec_twoZoneExt hwfVal (sep_cast hm (by dsimp only [ext]; ac_rfl) :
    (LkTwoZoneExtInv rt H_heap H_persist ext ⋆
      (lkHmapHdrMem p entries cap len tombs ⋆ lkSlot24BufFoot entries cap es allocCap ⋆ R)) m)
    fun m0 _ hm0 => ?_
  have hExtFr0 : LkExtFramed ext (lkHmapHdrMem p entries cap len tombs ⋆
      lkSlot24BufFoot entries cap es allocCap ⋆ R) :=
    lkHmapExt_framed hfr fun he0 => ⟨(hes he0).2.2.2.1, (hes he0).1⟩
  unfold lkHmapHdrMem at hm0
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (fun _ mJ => mJ = m0) (fun _ _ mJ hmJ => ?_) (fun J0 hJ0 => ?_)
  · subst mJ
    refine wp_join_state1 (α := BitVec 64 × BitVec 64 × BitVec 64 ×
        List (BitVec 64 × BitVec 64 × BitVec 64) × Nat) (t := i64) (fun st => st.1)
      (fun ⟨cap1, entries1, tombs1, es1, allocCap1⟩ m1 =>
        entries1 ≠ 0#64 ∧ cap1 ≠ 0#64 ∧ es1.length = cap1.toNat ∧ cap1.toNat < 2 ^ 59 ∧
        0 < allocCap1 ∧ cap1.toNat * 24 ≤ allocCap1 ∧ allocCap1 ≤ 2 ^ 64 ∧
        (∀ e ∈ es1, e.2.2 = 1#64 → e.1 ≠ key) ∧
        (LkTwoZoneExtInv rt H1 H_persist (lkHmapExt entries1 allocCap1 ext0) ⋆
         lkHmapHdrMem p entries1 cap1 len tombs1 ⋆ lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R)
          m1)
      (fun _ ⟨cap1, entries1, tombs1, es1, allocCap1⟩ m1
          ⟨he1, hc1, hes1, hcapLt1, hpos1, hle1, hfit1, hnk1, hm1⟩ => ?_)
      (fun Jmain hJmain => ?_)
    · let ext1 := lkHmapExt entries1 allocCap1 ext0
      have hExtFr1 : LkExtFramed ext1 (lkHmapHdrMem p entries1 cap1 len tombs1 ⋆
          lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R) :=
        lkHmapExt_framed hfr fun _ => ⟨hpos1, hes1⟩
      unfold lkHmapHdrMem lkSlot24BufFoot at hm1; rw [ite_eq_right he1] at hm1
      let tail1 := region (entries1 + BitVec.ofNat 64 (cap1.toNat * 24))
        (allocCap1 - cap1.toNat * 24)
      let Fbase := LkTwoZoneExtInv rt H1 H_persist ext1 ⋆ tail1 ⋆ R
      let Fhdr (l t : BitVec 64) :=
        cell64 p entries1 ⋆ cell64 (p + 8#64) cap1 ⋆ cell64 (p + 16#64) l ⋆ cell64 (p + 24#64) t
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
      sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_pure (ts := [i64, i64, i64])
        (α := BitVec 64 × BitVec 64 × BitVec 64) (fun st => (st.1, st.2.1, st.2.2, ()))
        (fun st => cap1.toNat - st.2.2.toNat)
        (fun st => st.2.2.toNat ≤ cap1.toNat ∧ st.1.toNat < cap1.toNat ∧
          (st.2.1 = cap1 ∨ st.2.1.toNat < cap1.toNat) ∧
          lkHmapInsProbeAux es1 cap1 (cap1 - 1#64) key st.1 st.2.1
            (cap1.toNat - st.2.2.toNat) = lkHmapInsProbe es1 cap1 key)
        (fun _ hL => hL (lkHashU64 key &&& (cap1 - 1#64), cap1, 0#64)
          ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc1, Or.inl rfl, rfl⟩)
        fun _ ⟨idx, ft, step⟩ ⟨hsle, hilt, hft, hpr⟩ ih => ?_
      dsimp only [Blocks.get] at hsle hilt hft hpr ⊢
      by_cases hslt : step.toNat < cap1.toNat
      · have hult : step.ult cap1 = true := by simp [BitVec.ult, hslt]
        have hidxB : idx.toNat < es1.length := by omega
        obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m1) hidxB
          (F := cell64 p entries1 ⋆ cell64 (p + 8#64) cap1 ⋆ cell64 (p + 16#64) len ⋆
            cell64 (p + 24#64) tombs1 ⋆ Fbase) (by dsimp only [Fbase, tail1, ext1]; sep_ac hm1)
        rw [bv64_mul24_eq idx (by omega)] at hslot hClose; unfold lkSlot24Cell at hslot
        rw [show cap1.toNat - step.toNat = (cap1.toNat - (step.toNat + 1)) + 1 by omega] at hpr
        unfold lkHmapInsProbeAux at hpr; rw [getD_eq_getElem hidxB] at hpr
        by_cases hst0 : (es1[idx.toNat]'hidxB).2.2 = 0#64
        · simp only [hst0, ↓reduceIte] at hpr
          by_cases hftLt : ft.toNat < cap1.toNat
          · have hftUlt : ft.ult cap1 = true := by simp [BitVec.ult, hftLt]
            simp only [hftLt, ↓reduceIte] at hpr; have hftB : ft.toNat < es1.length := by omega
            sym => fsteps_nogrp; ftactic =>
            clear hslot hClose
            obtain ⟨Rft, hslotFt, hCloseFt⟩ := lkSlot24Array_focus_frame (m := m1) hftB
              (F := cell64 p entries1 ⋆ cell64 (p + 8#64) cap1 ⋆ cell64 (p + 16#64) len ⋆
                cell64 (p + 24#64) tombs1 ⋆ Fbase) (by dsimp only [Fbase, tail1, ext1]; sep_ac hm1)
            clear hm1; rw [bv64_mul24_eq ft (by omega)] at hslotFt hCloseFt
            unfold lkSlot24Cell at hslotFt; sym => fsteps; tactic =>
              rename_i hm2
              have hm2' := hCloseFt (Fhdr (len + 1#64) (tombs1 - 1#64) ⋆ Fbase) (key, val, 1#64) _
                (by dsimp only [Fhdr]; unfold lkSlot24Cell; sep_ac hm2)
              exact Or.inr ⟨entries1, cap1, tombs1, es1, allocCap1, he1, hc1, hes1, hcapLt1, hpos1,
                hle1, hfit1, by
                  rw [← hpr]; refine ⟨rfl, hftLt, ?_⟩; unfold lkHmapHdrMem lkSlot24BufFoot
                  rw [ite_eq_right he1]; dsimp only [Fhdr, Fbase, tail1, ext1, H1] at hm2'
                  sep_ac hm2'⟩
          have hftUlt : ft.ult cap1 = false := by simp [BitVec.ult, hftLt]
          simp only [hftLt, ↓reduceIte] at hpr; clear hm1; sym => fsteps; tactic =>
            rename_i hm2
            have hm2' := hClose (Fhdr (len + 1#64) tombs1 ⋆ Fbase) (key, val, 1#64) _
              (by dsimp only [Fhdr]; unfold lkSlot24Cell; sep_ac hm2)
            exact Or.inr ⟨entries1, cap1, tombs1, es1, allocCap1, he1, hc1, hes1, hcapLt1, hpos1,
              hle1, hfit1, by
                rw [← hpr]; refine ⟨rfl, hilt, ?_⟩; unfold lkHmapHdrMem lkSlot24BufFoot
                rw [ite_eq_right he1]; dsimp only [Fhdr, Fbase, tail1, ext1, H1] at hm2'
                sep_ac hm2'⟩
        simp only [hst0, ↓reduceIte] at hpr; sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun _ mJ => mJ = m1 ∧
            lkHmapInsProbeAux es1 cap1 (cap1 - 1#64) key ((idx + 1#64) &&& (cap1 - 1#64))
              (if (es1[idx.toNat]'hidxB).2.2 = 2#64 ∧ ft = cap1 then idx else ft)
              (cap1.toNat - (step.toNat + 1)) = lkHmapInsProbe es1 cap1 key)
          (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J2 hJ2 => ?_)
        · subst mJ
          let ftNext := if (es1[idx.toNat]'hidxB).2.2 = 2#64 ∧ ft = cap1 then idx else ft
          have hftNext : ftNext = cap1 ∨ ftNext.toNat < cap1.toNat := by
            dsimp only [ftNext]; split; exact Or.inr hilt; exact hft
          have hs1 := bv64_add1_toNat (a := step) (by omega)
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m2 => v = ftNext ∧ m2 = m1) (fun _ v m2 ⟨hv, hm2⟩ => ?_) (fun J3 hJ3 => ?_)
          · subst v; subst m2; sym => fsteps; tactic =>
              exact ih ((idx + 1#64) &&& (cap1 - 1#64), ftNext, step + 1#64) (by dsimp only; omega)
                ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc1, hftNext,
                  by simpa [hs1, ftNext] using hpr'⟩
          by_cases hst2 : (es1[idx.toNat]'hidxB).2.2 = 2#64
          · by_cases hftc : ft = cap1 <;>
              (sym => fsteps; tactic => exact ⟨by simp [ftNext, hst2, hftc], rfl⟩)
          · sym => fsteps; tactic => exact ⟨by simp [ftNext, hst2], rfl⟩
        by_cases hst1 : (es1[idx.toNat]'hidxB).2.2 = 1#64
        · have hkeq : (es1[idx.toNat]'hidxB).1 ≠ key := hnk1 _ (List.getElem_mem hidxB) hst1
          simp only [hst1, hkeq, and_false, ↓reduceIte] at hpr
          sym => fsteps; tactic => exact ⟨rfl, by rw [hst1]; exact hpr⟩
        · simp only [hst1, false_and, ↓reduceIte] at hpr; sym => fsteps; tactic => exact ⟨rfl, hpr⟩
      have hult : step.ult cap1 = false := by simp [BitVec.ult, hslt]
      rw [show cap1.toNat - step.toNat = 0 by omega] at hpr; unfold lkHmapInsProbeAux at hpr
      by_cases hftLt : ft.toNat < cap1.toNat
      · have hftUlt : ft.ult cap1 = true := by simp [BitVec.ult, hftLt]
        simp only [hftLt, ↓reduceIte] at hpr; have hftB : ft.toNat < es1.length := by omega
        obtain ⟨Rft, hslotFt, hCloseFt⟩ := lkSlot24Array_focus_frame (m := m1) hftB
          (F := cell64 p entries1 ⋆ cell64 (p + 8#64) cap1 ⋆ cell64 (p + 16#64) len ⋆
            cell64 (p + 24#64) tombs1 ⋆ Fbase) (by dsimp only [Fbase, tail1, ext1]; sep_ac hm1)
        clear hm1; rw [bv64_mul24_eq ft (by omega)] at hslotFt hCloseFt
        unfold lkSlot24Cell at hslotFt; sym => fsteps; tactic =>
          rename_i hm2
          have hm2' := hCloseFt (Fhdr (len + 1#64) (tombs1 - 1#64) ⋆ Fbase) (key, val, 1#64) _
            (by dsimp only [Fhdr]; unfold lkSlot24Cell; sep_ac hm2)
          exact Or.inr ⟨entries1, cap1, tombs1, es1, allocCap1, he1, hc1, hes1, hcapLt1, hpos1,
            hle1, hfit1, by
              rw [← hpr]; refine ⟨rfl, hftLt, ?_⟩; unfold lkHmapHdrMem lkSlot24BufFoot
              rw [ite_eq_right he1]; dsimp only [Fhdr, Fbase, tail1, ext1, H1] at hm2'; sep_ac hm2'⟩
      have hftUlt : ft.ult cap1 = false := by simp [BitVec.ult, hftLt]
      simp only [hftLt, ↓reduceIte] at hpr
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
      refine lkDecExtSpec_of_ready hExtFr1 (lkDecReady_share_cancel hwfVal m1)
        (by unfold lkHmapHdrMem lkSlot24BufFoot; rw [ite_eq_right he1]
            dsimp only [ext1, H1] at hm1 ⊢; sep_ac hm1) fun _ m2 _ hm2 => ?_
      sym => fsteps; tactic =>
        exact Or.inr ⟨entries1, cap1, tombs1, es1, allocCap1, he1, hc1, hes1, hcapLt1, hpos1, hle1,
          hfit1, by rw [← hpr]; exact ⟨rfl, by dsimp only [ext1] at hm2; sep_ac hm2⟩⟩
    by_cases hc0 : cap = 0#64
    · subst hc0; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hRehash _ _ _ _ ?_; dsimp only [vals, Arg.val]
      refine lkHmapRehashSpec_twoZoneExt hfr hes
        (by unfold lkHmapHdrMem; dsimp only [ext, H1] at hm0 ⊢; sep_ac hm0) fun ok m1 hres => ?_
      rcases hres with ⟨rfl, hm1⟩ |
        ⟨rfl, hnc0, _, ne, newEs, newAllocCap, hneNe, hnePos, hle1, hfit1, hlen1, hmem1, hm1⟩
      · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
        refine lkDecExtSpec_of_ready hExtFr0 (lkDecReady_share_cancel hwfVal m1)
          (sep_cast hm1 (by dsimp only [ext, H1]; ac_rfl)) fun _ m2 _ hm2 => ?_
        sym => fsteps; tactic =>
          exact Or.inl ⟨rfl, Or.inl rfl, sep_cast hm2 (by dsimp only [ext]; ac_rfl)⟩
      have hnk1 : ∀ e ∈ newEs, e.2.2 = 1#64 → e.1 ≠ key := fun e he hst hkeq =>
        ((hmem1 e.1 e.2.1).mp ⟨e, he, hst, rfl, rfl⟩).1 (hec.mpr rfl)
      unfold lkHmapHdrMem at hm1
      sym => fsteps; tactic =>
        refine hJmain (16#64, ne, 0#64, newEs, newAllocCap) m1
          ⟨hneNe, hnc0, hlen1, by decide, hnePos, hle1, hfit1, hnk1,
            by unfold lkHmapHdrMem; sep_ac hm1⟩
    have he0 : entries ≠ 0#64 := fun h => hc0 (hec.mp h)
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun xs mJ => Jmain xs mJ)
      (fun _ xs mJ h => by dsimp only [Blocks.get, wp, vals, Arg.val]; exact h) (fun J2 hJ2 => ?_)
    by_cases hgrow : (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = true
    · sym => fsteps_nogrp; ftactic =>
      let targetCap := if cap.ule (len * 2#64) then cap <<< (1 : Nat) else cap
      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
        (fun v m1 => v = targetCap ∧ m1 = m0) (fun _ v m1 ⟨hv, hm1⟩ => ?_) (fun Jt hJt => ?_)
      · subst v; subst m1; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; refine hRehash _ _ _ _ ?_; dsimp only [vals, Arg.val]
        refine lkHmapRehashSpec_twoZoneExt hfr hes
          (by unfold lkHmapHdrMem; dsimp only [ext, H1] at hm0 ⊢; sep_ac hm0) fun ok m2 hres => ?_
        rcases hres with ⟨rfl, hm2⟩ |
          ⟨rfl, hnc0, hncLe, ne, newEs, newAllocCap, hneNe, hnePos, hle1, hfit1, hlen1, hmem1, hm2⟩
        · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
          refine lkDecExtSpec_of_ready hExtFr0 (lkDecReady_share_cancel hwfVal m2)
            (sep_cast hm2 (by dsimp only [ext, H1]; ac_rfl)) fun _ m3 _ hm3 => ?_
          sym => fsteps; tactic =>
            exact Or.inl ⟨rfl, Or.inr hgrow, sep_cast hm3 (by dsimp only [ext]; ac_rfl)⟩
        have hnk1 : ∀ e ∈ newEs, e.2.2 = 1#64 → e.1 ≠ key := fun e he hst hkeq => by
          have ⟨_, e', he', h1', h2', _⟩ := (hmem1 e.1 e.2.1).mp ⟨e, he, hst, rfl, rfl⟩
          exact hNoKey he0 e' he' h1' (h2'.trans hkeq)
        unfold lkHmapHdrMem at hm2; sym => fsteps; tactic =>
          exact hJmain (targetCap, ne, 0#64, newEs, newAllocCap) m2
            ⟨hneNe, hnc0, hlen1, Nat.lt_of_le_of_lt hncLe (by decide), hnePos, hle1, hfit1, hnk1,
              by unfold lkHmapHdrMem; sep_ac hm2⟩
      by_cases hdbl : cap.ule (len * 2#64) = true
      · sym => fsteps; tactic => exact ⟨by simp [targetCap, hdbl], rfl⟩
      · have hdblF : cap.ule (len * 2#64) = false := Bool.eq_false_iff.mpr hdbl
        sym => fsteps; tactic => exact ⟨by simp [targetCap, hdblF], rfl⟩
    have hgrowF : (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = false :=
      Bool.eq_false_iff.mpr hgrow
    have ⟨hesLen, hcapLt, _, hpos, hle, hfit⟩ := hes he0; sym => fsteps; tactic =>
      exact hJmain (cap, entries, tombs, es, allocCap) m0
        ⟨he0, hc0, hesLen, hcapLt, hpos, hle, hfit, hNoKey he0,
          by unfold lkHmapHdrMem; dsimp only [ext, H1] at hm0 ⊢; sep_ac hm0⟩
  by_cases hc0 : cap = 0#64; · subst hc0; sym => fsteps; tactic => rfl
  have he0 : entries ≠ 0#64 := fun h => hc0 (hec.mp h)
  have hlNone : lkHmapLookup es cap key = none := hmiss.resolve_left he0
  have ⟨hesLen, hcapLt, _, _, _, _⟩ := hes he0
  unfold lkSlot24BufFoot at hm0; rw [ite_eq_right he0] at hm0
  let tail0 := region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (fun _ mB => mB = m0) (fun _ _ mB hB => hJ0 () mB hB) (fun Jbrk hJbrk => ?_)
  refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => cap.toNat - st.2.toNat)
    (fun st => st.2.toNat ≤ cap.toNat ∧ st.1.toNat < cap.toNat ∧
      lkHmapProbeAux es (cap - 1#64) key st.1 (cap.toNat - st.2.toNat) = none)
    (fun _ hL => hL (lkHashU64 key &&& (cap - 1#64), 0#64)
      ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc0, by simpa [lkHmapLookup, hc0] using hlNone⟩)
    fun _ ⟨idx, step⟩ ⟨hsle, hilt, hpr⟩ ih => ?_
  dsimp only [Blocks.get] at hsle hilt hpr ⊢
  by_cases hslt : step.toNat < cap.toNat
  · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
    have hidxB : idx.toNat < es.length := by omega
    obtain ⟨R', hslot, _⟩ := lkSlot24Array_focus_frame (m := m0) hidxB
      (F := LkTwoZoneExtInv rt H1 H_persist ext ⋆ cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
        cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆ tail0 ⋆ R)
      (by dsimp only [tail0, ext, H1] at hm0 ⊢; sep_ac hm0)
    rw [bv64_mul24_eq idx (by omega)] at hslot; unfold lkSlot24Cell at hslot
    rw [show cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 by omega] at hpr
    unfold lkHmapProbeAux at hpr; rw [getD_eq_getElem hidxB] at hpr
    by_cases hst0 : (es[idx.toNat]'hidxB).2.2 = 0#64; · sym => fsteps; tactic => rfl
    simp only [hst0, ↓reduceIte] at hpr; sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ mJ => mJ = m0 ∧
        lkHmapProbeAux es (cap - 1#64) key ((idx + 1#64) &&& (cap - 1#64))
          (cap.toNat - (step.toNat + 1)) = none) (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J2 hJ2 => ?_)
    · subst mJ; have hs1 := bv64_add1_toNat (a := step) (by omega)
      sym => fsteps; tactic =>
        exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64) (by dsimp only; omega)
          ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc0, by simpa [hs1] using hpr'⟩
    by_cases hst1 : (es[idx.toNat]'hidxB).2.2 = 1#64
    · by_cases hkeq : (es[idx.toNat]'hidxB).1 = key
      · simp only [hst1, hkeq, and_self, ↓reduceIte] at hpr; nomatch hpr
      · simp only [hst1, hkeq, and_false, ↓reduceIte] at hpr
        sym => fsteps; tactic => exact ⟨rfl, hpr⟩
    · simp only [hst1, false_and, ↓reduceIte] at hpr; sym => fsteps; tactic => exact ⟨rfl, hpr⟩
  have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
  sym => fsteps; tactic => rfl

public section

theorem lk_obj_hmap_insert_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hDec : Γ.Has "lk_dec" lkDecExtSpec) (hRehash : Γ.Has "lk_hmap_rehash" lkHmapRehashSpec) :
    ∀ xs m Q X, lkObjHmapInsertSpec xs m Q X → Func.wp Γ lk_obj_hmap_insert.body xs m Q X := by
  rintro ⟨rt, p, key, val, ⟨⟩⟩ m Q X
    ⟨H_heap, H_upd, H_persist, ext0, entries, cap, len, tombs, es, allocCap, R,
     hfr, hwfVal, hec, hes, hm, hPost⟩
  by_cases he0 : entries = 0#64
  · rw [ite_eq_left he0] at hPost
    exact lk_obj_hmap_insert_miss_wp hInc hHash hDec hRehash hfr hwfVal hec hes (Or.inl he0)
      hPost.1 hm hPost.2
  · rw [ite_eq_right he0] at hPost; cases hlook : lkHmapLookup es cap key with
    | none =>
      rw [hlook] at hPost
      exact lk_obj_hmap_insert_miss_wp hInc hHash hDec hRehash hfr hwfVal hec hes (Or.inr hlook)
        hPost.1 hm hPost.2
    | some pr =>
      rcases pr with ⟨slotIdx, oldVal⟩; rw [hlook] at hPost
      exact lk_obj_hmap_insert_hit_wp hInc hHash hDec hfr hwfVal hec he0
        ⟨(hes he0).1, (hes he0).2.1, (hes he0).2.2.2.1⟩ hlook hPost.1 hm hPost.2

/-! ## 6. `XFree` Proofs for All `7` HashMap & PtrPairSet Specifications -/

theorem lkHmapRehashSpec_xfree : lkHmapRehashSpec.XFree := by xfree
theorem lkHmapInsertSpec_xfree : lkHmapInsertSpec.XFree := by xfree
theorem lkObjHmapInsertSpec_xfree : lkObjHmapInsertSpec.XFree := by xfree
theorem lkObjHmapEraseSpec_xfree : lkObjHmapEraseSpec.XFree := by xfree
theorem lkObjHmapDestroySpec_xfree : lkObjHmapDestroySpec.XFree := by xfree
theorem lkPsetRehashSpec_xfree : lkPsetRehashSpec.XFree := by xfree
theorem lkPsetInsertSpec_xfree : lkPsetInsertSpec.XFree := by xfree

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
