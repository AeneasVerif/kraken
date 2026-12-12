/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocBoundary
public import LeanQbe.T.Det.Frame
public import LeanQbe.T.Det.FlatInterpDet
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.Join
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import Kraken.Mem
import Kraken.Separation

/-!
# Shared `DetReloc` Boundary Proof Kit (`LeanQbe.T.Det.BoundaryKit`)

Suite-parametric (`Kissat`, `Bitblast`, `Vibesat`, future solvers) boundary-proof library
(`0` `C0HeadStep`/`C0Step`/`ProofKit`/`ControlComb` imports, `0` `public meta import`, `<= std3`):
1. **BitVec 64 alignment & offset algebra**: `bv64_mod8_0`, `bv64_add_right_comm`,
   `bv64_add_sub_cancel`, `bv64_sub_add_cancel`, `bv64_add_sub_cancel_left`, `bv64_delta_sub_base`.
2. **`Mem 64` filter / partition / disjointness / separation**: `mem_filter_iff`, `get?_filter_eq`,
   `getElem?_filter_eq`, `mem_filter_partition_union`, `mem_filter_partition_inter`,
   `sep_filter_of_dom`, `bytes_At_inter_empty`, `bytes_At_inter_empty_of_le`,
   `bytes_disjoint_intervals`, `solveBytesSpec_mem`.
3. **`Placement`, `inRegion`, `regionPart`, `ValRel` & `W2-BLD-E` fast size equality**:
   `inRegion_iff_sub_toNat_lt`, `{bytes,region,array,array64}_subset_inRegion`, `regionPart`,
   `regionPart_getElem?`, `regionPart_3way_eq`, `valRel_regionBase_{eq,mk}`,
   `placement_size_eq_3`, `placement_size_eq_5`.
4. **Scalar masking & `checkCallsOk` monotonicity**: `maskScalars`, `maskScalars_length`,
   `scalarBytesEq_iff_mask`, `scalarBytesEq_mask_self`, `{expr,blocks}_checkCallsOk_mono`,
   `checkFnsCallsOk_{mono_left,append}`.
5. **`FrameCalc.C0Stepper` early-return automation**: `wp_jnz_{iff,true,false}`,
   `detOutcome_eq_of_wp`, and `det_early_ret_wp` replacing legacy `c0_hstraight`/`c0_hsplit` chains.
-/

set_option autoImplicit false

namespace LeanQbe.T.Det.BoundaryKit

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

public section

/-! ## 1. BitVec 64 Alignment & Offset Algebra -/

theorem bv64_mod8_0 {w : BitVec 64} (hw : w.toNat % 8 = 0) :
    ((8 - (w &&& 7) &&& 7 : BitVec 64)) = 0 := by
  have h0 : (w &&& 7 : BitVec 64) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0 : BitVec 64).toNat = 0 from rfl]
    omega
  rw [h0]
  decide

theorem bv64_add_right_comm (a b c : BitVec 64) : a + b + c = a + c + b := by
  rw [BitVec.add_assoc, BitVec.add_comm b c, ← BitVec.add_assoc]

theorem bv64_add_sub_cancel (a b : BitVec 64) : a + b - b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

theorem bv64_sub_add_cancel (a b : BitVec 64) : a - b + b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero]

theorem bv64_add_sub_cancel_left (a b : BitVec 64) : a + b - a = b := by
  rw [BitVec.add_comm, bv64_add_sub_cancel]

theorem bv64_delta_sub_base (a b p : BitVec 64) : p + (b - a) - b = p - a := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.add_comm b (-a), ← BitVec.add_assoc p (-a) b, BitVec.add_assoc (p + -a) b (-b),
    BitVec.add_right_neg, BitVec.add_zero]

/-! ## 2. `Mem 64` Filter, Partition, Disjointness & Separation Helpers -/

theorem mem_filter_iff {m : Mem 64} {pred : BitVec 64 → Bool} {a : BitVec 64} :
    a ∈ (m.filter fun k _ => pred k) ↔ a ∈ m ∧ pred a = true := by
  simp only [Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.getElem?_filter,
    Std.ExtHashMap.getKey_eq]
  cases m[a]? with
  | none => simp
  | some _ => cases pred a <;> simp

theorem getElem?_filter_eq {m : Mem 64} {pred : BitVec 64 → Bool} {a : BitVec 64} :
    (m.filter fun k _ => pred k)[a]? = if pred a then m[a]? else none := by
  simp only [Std.ExtHashMap.getElem?_filter, Std.ExtHashMap.getKey_eq]
  cases m[a]? with
  | none => simp
  | some _ => cases pred a <;> simp

theorem get?_filter_eq {m : Mem 64} {pred : BitVec 64 → Bool} {a : BitVec 64} :
    (m.filter fun k _ => pred k).get? a = if pred a then m.get? a else none := by
  simp only [Std.ExtHashMap.get?_eq_getElem?, getElem?_filter_eq]

theorem mem_filter_partition_union {m : Mem 64} {pred : BitVec 64 → Bool} :
    (m.filter fun p _ => pred p).union (m.filter fun p _ => !pred p) = m := by
  apply Std.ExtHashMap.ext_getElem?; intro a
  simp only [union_eq, getElem?_union, Std.ExtHashMap.getElem?_filter, Std.ExtHashMap.getKey_eq]
  cases m[a]? with
  | none => simp
  | some _ => cases pred a <;> simp

theorem mem_filter_partition_inter {m : Mem 64} {pred : BitVec 64 → Bool} :
    (m.filter fun p _ => pred p).inter (m.filter fun p _ => !pred p) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a ha
  rw [inter_eq, mem_inter_iff] at ha
  have h1 := (mem_filter_iff.mp ha.1).2
  have h2 := (mem_filter_iff.mp ha.2).2
  simp [h1] at h2

/-- Lift a separating conjunction `(P ⋆ R) m` through `m.filter pred` whenever `P`'s domain is
contained in `pred`. -/
theorem sep_filter_of_dom {pred : BitVec 64 → Bool} {P R : Mem 64 → Prop} {m : Mem 64}
    (hP_dom : ∀ mp, P mp → ∀ a ∈ mp, pred a = true)
    (h1 : (P ⋆ R) m) :
    (P ⋆ fun x => ∃ mr, R mr ∧ x = mr.filter fun p _ => pred p)
      (m.filter fun p _ => pred p) := by
  rcases sep_iff.mp h1 with ⟨mp, mr, hu, hdj, hmp, hmr⟩
  have hmp_p : ∀ a ∈ mp, pred a = true := hP_dom mp hmp
  have hm_eq : m.filter (fun p _ => pred p) =
      mp.union (mr.filter fun p _ => pred p) := by
    apply Std.ExtHashMap.ext_getElem?; intro a
    rw [getElem?_filter_eq, ← hu, union_eq, getElem?_union, union_eq, getElem?_union,
      getElem?_filter_eq]
    by_cases ha : a ∈ mp
    · have ht := hmp_p a ha
      have hnot : a ∉ mr := fun hm =>
        eq_empty_iff_forall_not_mem.mp hdj a (by rw [inter_eq, mem_inter_iff]; exact ⟨ha, hm⟩)
      simp [ht, Std.ExtHashMap.getElem?_eq_none hnot]
    · rw [Std.ExtHashMap.getElem?_eq_none ha]
      cases pred a <;> rfl
  have hdj' : mp.inter (mr.filter fun p _ => pred p) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    exact eq_empty_iff_forall_not_mem.mp hdj a
      (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.1, (mem_filter_iff.mp ha.2).1⟩)
  exact sep_iff.mpr ⟨mp, mr.filter fun p _ => pred p, hm_eq.symm, hdj', hmp, ⟨mr, hmr, rfl⟩⟩

theorem bytes_At_inter_empty {p₁ p₂ : BitVec 64} {bs₁ bs₂ : List UInt8}
    (h1 : p₁.toNat + bs₁.length < 2 ^ 64) (h2 : p₂.toNat + bs₂.length < 2 ^ 64)
    (hdj : bs₁.length = 0 ∨ bs₂.length = 0 ∨
      p₁.toNat + bs₁.length ≤ p₂.toNat ∨ p₂.toNat + bs₂.length ≤ p₁.toNat) :
    (bs₁.At p₁).inter (bs₂.At p₂) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]
  intro a ha
  rw [inter_eq, mem_inter_iff, mem_At_iff, mem_At_iff] at ha
  rcases ha with ⟨⟨i, hi, rfl⟩, ⟨j, hj, hij⟩⟩
  have hnat := congrArg BitVec.toNat hij
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  rcases hdj with h0 | h0 | hlt | hlt <;> omega

theorem bytes_At_inter_empty_of_le (bs₁ bs₂ : List UInt8) (a₁ a₂ : BitVec 64)
    (h1 : a₁.toNat + bs₁.length ≤ a₂.toNat) (h2 : a₂.toNat + bs₂.length < 2 ^ 64) :
    (bs₁.At a₁).inter (bs₂.At a₂) = ∅ :=
  bytes_At_inter_empty (by omega) h2 (Or.inr (Or.inr (Or.inl h1)))

theorem bytes_disjoint_intervals {a b : BitVec 64} {xs ys : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a xs ⋆ bytes b ys ⋆ R) m) :
    ∀ p, (∃ o < xs.length, p = a + BitVec.ofNat 64 o) →
      ¬ (∃ o < ys.length, p = b + BitVec.ofNat 64 o) := by
  obtain ⟨m12, _, _, _, hm12, _⟩ := sep_iff.mp hm
  obtain ⟨m1, m2, _, hd12, h1, h2⟩ := sep_iff.mp hm12
  change xs.At a = m1 at h1; change ys.At b = m2 at h2
  subst h1; subst h2
  rintro p ⟨o1, ho1, rfl⟩ ⟨o2, ho2, heq⟩
  have hm1 : a + BitVec.ofNat 64 o1 ∈ xs.At a :=
    (mem_At_iff xs a _).mpr ⟨o1, ho1, rfl⟩
  have hm2 : a + BitVec.ofNat 64 o1 ∈ ys.At b := by
    rw [heq]; exact (mem_At_iff ys b _).mpr ⟨o2, ho2, rfl⟩
  have hbot := eq_empty_iff_forall_not_mem.mp hd12 (a + BitVec.ofNat 64 o1)
  rw [inter_eq, mem_inter_iff] at hbot
  exact hbot ⟨hm1, hm2⟩

theorem solveBytesSpec_mem {inPtr workPtr : BitVec 64}
    {inBytes w : List UInt8} {wlen : Nat}
    (hwl : w.length = wlen)
    (hin_fit : inPtr.toNat + inBytes.length < 2 ^ 64)
    (hw_fit : workPtr.toNat + wlen < 2 ^ 64)
    (hdj : inBytes.length = 0 ∨ wlen = 0 ∨
      inPtr.toNat + inBytes.length ≤ workPtr.toNat ∨
      workPtr.toNat + wlen ≤ inPtr.toNat) :
    (bytes inPtr inBytes ⋆ region workPtr wlen ⋆ emp)
      ((inBytes.At inPtr).union (w.At workPtr)) := by
  subst hwl
  have hdisj := bytes_At_inter_empty hin_fit hw_fit hdj
  have hm_b : (bytes inPtr inBytes ⋆ bytes workPtr w) ((inBytes.At inPtr).union (w.At workPtr)) :=
    sep_iff.mpr ⟨inBytes.At inPtr, w.At workPtr, rfl, hdisj, rfl, rfl⟩
  have hreg : (bytes inPtr inBytes ⋆ region workPtr w.length)
      ((inBytes.At inPtr).union (w.At workPtr)) :=
    sep_mono_r (fun _ hb => bytes_to_region hb) hm_b
  rwa [sep_emp]

/-! ## 3. `Placement`, `inRegion`, `regionPart`, `ValRel` & Fast Size Equality (`W2-BLD-E`) -/

theorem inRegion_iff_sub_toNat_lt {cfg : RelocCfg} {ρ : Placement} (hV : ValidPlacement cfg ρ)
    {r : RegionId} (hr : r < cfg.numRegions) (p : BitVec 64) :
    inRegion ρ r p ↔ (p - ρ.base r).toNat < ρ.size r := by
  have hfit := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV.fits r hr)
  constructor
  · rintro ⟨off, hoff, rfl⟩
    rw [bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hoff
  · intro hlt
    refine ⟨(p - ρ.base r).toNat, hlt, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, bv64_sub_add_cancel]

theorem bytes_subset_inRegion {ρ : Placement} {r : RegionId} {a : BitVec 64}
    {bs : List UInt8}
    (hbase : ∃ o, o + bs.length ≤ ρ.size r ∧ a = ρ.base r + BitVec.ofNat 64 o)
    {m : Mem 64} (hm : bytes a bs m) : ∀ p ∈ m, inRegion ρ r p := by
  change bs.At a = m at hm; subst hm
  rcases hbase with ⟨o, ho, rfl⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs (ρ.base r + BitVec.ofNat 64 o) p).mp hp
  refine ⟨o + i, by omega, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem region_subset_inRegion {ρ : Placement} {r : RegionId} {a : BitVec 64}
    {n : Nat} (hbase : ∃ o, o + n ≤ ρ.size r ∧ a = ρ.base r + BitVec.ofNat 64 o)
    {m : Mem 64} (hm : region a n m) : ∀ p ∈ m, inRegion ρ r p := by
  obtain ⟨bs, rfl, hbs⟩ := hm
  exact bytes_subset_inRegion hbase hbs.symm

theorem array_subset_inRegion {t : Ty} {ρ : Placement} {r : RegionId} {a : BitVec 64}
    {xs : List (Val t)}
    (hbase : ∃ o, o + t.bytes * xs.length ≤ ρ.size r ∧ a = ρ.base r + BitVec.ofNat 64 o)
    (hfit : t.bytes * xs.length ≤ 2 ^ 64) {m : Mem 64} (hm : array a xs m) :
    ∀ p ∈ m, inRegion ρ r p := by
  have hb := array_eq_bytesOf a xs hfit hm
  rw [← bytesOf_length (t := t) xs] at hbase
  exact bytes_subset_inRegion hbase hb.symm

theorem array64_subset_inRegion {ρ : Placement} {r : RegionId} {a : BitVec 64}
    {xs : List (BitVec 64)}
    (hbase : ∃ o, o + 8 * xs.length ≤ ρ.size r ∧ a = ρ.base r + BitVec.ofNat 64 o)
    (hfit : 8 * xs.length ≤ 2 ^ 64) {m : Mem 64} (hm : array64 a xs m) :
    ∀ p ∈ m, inRegion ρ r p := by
  rw [array64_eq_array] at hm
  exact array_subset_inRegion (t := i64) hbase hfit hm

/-- Restrict `m : Mem 64` to addresses belonging to region `r` of placement `ρ`. -/
@[expose] def regionPart (ρ : Placement) (r : RegionId) (m : Mem 64) : Mem 64 :=
  m.filter fun k _ => decide ((k - ρ.base r).toNat < ρ.size r)

theorem regionPart_getElem? (ρ : Placement) (r : RegionId) (m : Mem 64) (p : BitVec 64) :
    (regionPart ρ r m)[p]? = if (p - ρ.base r).toNat < ρ.size r then m[p]? else none := by
  rw [regionPart, getElem?_filter_eq]
  by_cases h : (p - ρ.base r).toNat < ρ.size r
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem regionPart_extract_of_disj {cfg : RelocCfg} {ρ : Placement}
    (hV : ValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions)
    {mR mOther : Mem 64} (hdj : mR.inter mOther = ∅)
    (hIn : ∀ p ∈ mR, inRegion ρ r p)
    (hOut : ∀ p ∈ mOther, ¬ inRegion ρ r p) :
    regionPart ρ r (mR.union mOther) = mR := by
  apply Std.ExtHashMap.ext_getElem?; intro p
  rw [regionPart_getElem?, union_eq, getElem?_union]
  by_cases hp : p ∈ mR
  · have hlt := (inRegion_iff_sub_toNat_lt hV hr p).mp (hIn p hp)
    have hno : p ∉ mOther := fun hm =>
      eq_empty_iff_forall_not_mem.mp hdj p (by rw [inter_eq, mem_inter_iff]; exact ⟨hp, hm⟩)
    simp only [hlt, ↓reduceIte, getElem?_eq_none hno, Option.none_or]
  · by_cases hlt : (p - ρ.base r).toNat < ρ.size r
    · have hin := (inRegion_iff_sub_toNat_lt hV hr p).mpr hlt
      have hno : p ∉ mOther := fun hm => hOut p hm hin
      simp only [hlt, ↓reduceIte, getElem?_eq_none hp, getElem?_eq_none hno, Option.none_or]
    · simp only [hlt, ↓reduceIte, getElem?_eq_none hp]

/-- Generic 3-region separation-logic decomposition into `regionPart ρ 0/1/2 m`. -/
theorem regionPart_3way_eq {cfg : RelocCfg} {ρ : Placement} (hV : ValidPlacement cfg ρ)
    (hN : cfg.numRegions = 3) {A B C : Mem 64 → Prop} {m : Mem 64}
    (hA : ∀ mA, A mA → ∀ p ∈ mA, inRegion ρ 0 p)
    (hB : ∀ mB, B mB → ∀ p ∈ mB, inRegion ρ 1 p)
    (hC : ∀ mC, C mC → ∀ p ∈ mC, inRegion ρ 2 p)
    (hm : (A ⋆ B ⋆ C) m) :
    A (regionPart ρ 0 m) ∧ B (regionPart ρ 1 m) ∧ C (regionPart ρ 2 m) ∧
    (m = regionPart ρ 0 m ∪ (regionPart ρ 1 m ∪ regionPart ρ 2 m)) ∧
    (regionPart ρ 0 m ∩ (regionPart ρ 1 m ∪ regionPart ρ 2 m) = ∅) ∧
    (regionPart ρ 1 m ∩ regionPart ρ 2 m = ∅) := by
  rw [sep_assoc, sep_iff] at hm
  obtain ⟨m0, m12, rfl, hd0, hm0, hm12⟩ := hm
  obtain ⟨m1, m2, rfl, hd12, hm1, hm2⟩ := sep_iff.mp hm12
  have h0 : 0 < cfg.numRegions := hN ▸ by decide
  have h1 : 1 < cfg.numRegions := hN ▸ by decide
  have h2 : 2 < cfg.numRegions := hN ▸ by decide
  have hp0 : regionPart ρ 0 (m0.union (m1.union m2)) = m0 :=
    regionPart_extract_of_disj hV h0 hd0 (hA m0 hm0) fun p hp hin0 => by
      rw [union_eq, mem_union_iff] at hp
      rcases hp with hp1 | hp2
      · exact hV.disjoint 0 h0 1 h1 (by decide) p hin0 (hB m1 hm1 p hp1)
      · exact hV.disjoint 0 h0 2 h2 (by decide) p hin0 (hC m2 hm2 p hp2)
  have hcomm1 : m0.union (m1.union m2) = m1.union (m0.union m2) := by
    apply Std.ExtHashMap.ext_getElem?; intro p
    simp only [union_eq, getElem?_union]
    by_cases h0p : p ∈ m0
    · have hn1 : p ∉ m1 := fun h =>
        eq_empty_iff_forall_not_mem.mp hd0 p
          (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨h0p, .inl h⟩)
      have hn2 : p ∉ m2 := fun h =>
        eq_empty_iff_forall_not_mem.mp hd0 p
          (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨h0p, .inr h⟩)
      simp [getElem?_eq_none hn1, getElem?_eq_none hn2]
    · simp [getElem?_eq_none h0p]
  have hd1 : m1.inter (m0.union m2) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hp
    rcases hp.2 with h0p | h2p
    · exact eq_empty_iff_forall_not_mem.mp hd0 p
        (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨h0p, .inl hp.1⟩)
    · exact eq_empty_iff_forall_not_mem.mp hd12 p
        (by rw [inter_eq, mem_inter_iff]; exact ⟨hp.1, h2p⟩)
  have hp1 : regionPart ρ 1 (m0.union (m1.union m2)) = m1 := by
    rw [hcomm1]
    exact regionPart_extract_of_disj hV h1 hd1 (hB m1 hm1) fun p hp hin1 => by
      rw [union_eq, mem_union_iff] at hp
      rcases hp with hp0' | hp2'
      · exact hV.disjoint 0 h0 1 h1 (by decide) p (hA m0 hm0 p hp0') hin1
      · exact hV.disjoint 1 h1 2 h2 (by decide) p hin1 (hC m2 hm2 p hp2')
  have hcomm2 : m0.union (m1.union m2) = m2.union (m0.union m1) := by
    apply Std.ExtHashMap.ext_getElem?; intro p
    simp only [union_eq, getElem?_union]
    by_cases h2p : p ∈ m2
    · have hn0 : p ∉ m0 := fun h =>
        eq_empty_iff_forall_not_mem.mp hd0 p
          (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨h, .inr h2p⟩)
      have hn1 : p ∉ m1 := fun h =>
        eq_empty_iff_forall_not_mem.mp hd12 p
          (by rw [inter_eq, mem_inter_iff]; exact ⟨h, h2p⟩)
      simp [getElem?_eq_none hn0, getElem?_eq_none hn1]
    · simp [getElem?_eq_none h2p]
  have hd2 : m2.inter (m0.union m1) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hp
    rcases hp.2 with h0p | h1p
    · exact eq_empty_iff_forall_not_mem.mp hd0 p
        (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨h0p, .inr hp.1⟩)
    · exact eq_empty_iff_forall_not_mem.mp hd12 p
        (by rw [inter_eq, mem_inter_iff]; exact ⟨h1p, hp.1⟩)
  have hp2 : regionPart ρ 2 (m0.union (m1.union m2)) = m2 := by
    rw [hcomm2]
    exact regionPart_extract_of_disj hV h2 hd2 (hC m2 hm2) fun p hp hin2 => by
      rw [union_eq, mem_union_iff] at hp
      rcases hp with hp0' | hp1'
      · exact hV.disjoint 0 h0 2 h2 (by decide) p (hA m0 hm0 p hp0') hin2
      · exact hV.disjoint 1 h1 2 h2 (by decide) p (hB m1 hm1 p hp1') hin2
  rw [hp0, hp1, hp2]
  exact ⟨hm0, hm1, hm2, rfl, hd0, hd12⟩

/-- Exact zero-offset `.hdr r 0 0 s` `ValRel` pins `p₂ = ρ₂.base r`. -/
theorem valRel_regionBase_eq {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {r : RegionId} {step : Nat} {p₂ : BitVec 64}
    (h : ValRel cfg ρ₁ ρ₂ (.hdr r 0 0 step) i64 (ρ₁.base r) p₂) : p₂ = ρ₂.base r := by
  simp only [ValRel] at h
  obtain ⟨_, off, _, hle0, _, _, _, h2⟩ := h
  have hoff0 : off = 0 := Nat.le_zero.mp hle0
  subst hoff0
  simpa using h2

/-- Construct zero-offset `.hdr r 0 0 step` `ValRel` at `(ρ₁.base r, ρ₂.base r)`. -/
theorem valRel_regionBase_mk {cfg : RelocCfg} {r : RegionId} {step : Nat}
    (hr : r < cfg.numRegions) (ρ₁ ρ₂ : Placement) :
    ValRel cfg ρ₁ ρ₂ (.hdr r 0 0 step) i64 (ρ₁.base r) (ρ₂.base r) := by
  simp only [ValRel]
  refine ⟨hr, 0, Nat.le_refl 0, Nat.le_refl 0, ⟨0, rfl⟩, Nat.zero_le _, ?_, ?_⟩ <;> simp

/-- `W2-BLD-E` kernel-fast region-size equality for 3-region `RelocCfg`s, avoiding structural
`Placement` comparison inside Lean's kernel. -/
theorem placement_size_eq_3 {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hN : cfg.numRegions = 3)
    (h0 : ρ₁.size 0 = ρ₂.size 0) (h1 : ρ₁.size 1 = ρ₂.size 1) (h2 : ρ₁.size 2 = ρ₂.size 2) :
    ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r := by
  intro r hr; rw [hN] at hr
  match r with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

/-- `W2-BLD-E` kernel-fast region-size equality for 5-region `RelocCfg`s. -/
theorem placement_size_eq_5 {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hN : cfg.numRegions = 5)
    (h0 : ρ₁.size 0 = ρ₂.size 0) (h1 : ρ₁.size 1 = ρ₂.size 1)
    (h2 : ρ₁.size 2 = ρ₂.size 2) (h3 : ρ₁.size 3 = ρ₂.size 3)
    (h4 : ρ₁.size 4 = ρ₂.size 4) :
    ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r := by
  intro r hr; rw [hN] at hr
  match r with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | _ + 5 => omega

/-! ## 4. Parametric Scalar Masking & `checkCallsOk` Monotonicity -/

/-- Project a byte buffer onto its scalar-byte equivalence class (`0` outside `isScalar`). -/
@[expose] def maskScalars (isScalar : Nat → Nat → Bool) (w : List UInt8) : List UInt8 :=
  w.mapIdx fun off b => if isScalar w.length off then b else 0

theorem maskScalars_length (isScalar : Nat → Nat → Bool) (w : List UInt8) :
    (maskScalars isScalar w).length = w.length := by
  simp [maskScalars, List.length_mapIdx]

theorem scalarBytesEq_iff_mask (isScalar : Nat → Nat → Bool) {w₁ w₂ : List UInt8} :
    (w₁.length = w₂.length ∧
      ∀ off < w₁.length, isScalar w₁.length off = true → w₁[off]? = w₂[off]?) ↔
    maskScalars isScalar w₁ = maskScalars isScalar w₂ := by
  constructor
  · rintro ⟨hlen, hsc⟩
    apply List.ext_getElem?; intro i
    by_cases hi : i < w₁.length
    · rw [List.getElem?_eq_getElem (by rw [maskScalars_length]; exact hi),
        List.getElem?_eq_getElem (by rw [maskScalars_length]; omega)]
      simp only [maskScalars, List.getElem_mapIdx, hlen]
      cases hc : isScalar w₂.length i
      · simp
      · simp only [↓reduceIte]
        have heq := hsc i hi (hlen ▸ hc)
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at heq
        exact heq
    · rw [List.getElem?_eq_none (by rw [maskScalars_length]; omega),
        List.getElem?_eq_none (by rw [maskScalars_length]; omega)]
  · intro heq
    have hlen : w₁.length = w₂.length := by
      have := congrArg List.length heq
      rwa [maskScalars_length, maskScalars_length] at this
    refine ⟨hlen, fun off hoff hsc => ?_⟩
    have hget := congrArg (fun xs : List UInt8 => xs[off]?) heq
    rw [List.getElem?_eq_getElem (by rw [maskScalars_length]; exact hoff),
      List.getElem?_eq_getElem (by rw [maskScalars_length]; omega)] at hget
    simp only [maskScalars, List.getElem_mapIdx, hsc, ← hlen, ↓reduceIte,
      Option.some.injEq] at hget
    rw [List.getElem?_eq_getElem hoff, List.getElem?_eq_getElem (by omega), hget]

theorem scalarBytesEq_mask_self (isScalar : Nat → Nat → Bool) (w : List UInt8) :
    w.length = (maskScalars isScalar w).length ∧
    ∀ off < w.length, isScalar w.length off = true → w[off]? = (maskScalars isScalar w)[off]? := by
  rw [scalarBytesEq_iff_mask]
  apply List.ext_getElem?; intro i
  by_cases hi : i < w.length
  · rw [List.getElem?_eq_getElem (by rw [maskScalars_length]; exact hi),
      List.getElem?_eq_getElem
        (by rw [maskScalars_length, maskScalars_length]; exact hi)]
    simp only [maskScalars, List.getElem_mapIdx, List.length_mapIdx]
    cases isScalar w.length i <;> simp
  · rw [List.getElem?_eq_none (by rw [maskScalars_length]; omega),
      List.getElem?_eq_none (by rw [maskScalars_length, maskScalars_length]; omega)]

mutual
theorem expr_checkCallsOk_mono {al₁ al₂ : List SigEntry} {exits : List Sym}
    (hmono : ∀ s, s ∈ al₁ → s ∈ al₂) {rs : List Ty} :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    e.checkCallsOk al₁ exits = true → e.checkCallsOk al₂ exits = true
  | .let_ _ k, h => expr_checkCallsOk_mono hmono (k (Tup.units _)) h
  | .roAddr _ k, h => expr_checkCallsOk_mono hmono (k ()) h
  | .fnAddr _ k, h => expr_checkCallsOk_mono hmono (k ()) h
  | .load _ _ k, h => expr_checkCallsOk_mono hmono (k ()) h
  | .store _ _ k, h => expr_checkCallsOk_mono hmono k h
  | .call f (as := as) (bs := bs) _ k _, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true, List.any_eq_true, SigEntry.beq_iff_eq] at h ⊢
    rcases h with ⟨⟨s, hs, rfl⟩, hk⟩
    exact ⟨⟨(f, as, bs), hmono _ hs, rfl⟩, expr_checkCallsOk_mono hmono (k (Tup.units bs)) hk⟩
  | .callTable tbl (as := as) (bs := bs) _ _ k, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      SigEntry.beq_iff_eq] at h ⊢
    refine ⟨fun f hf => ?_, expr_checkCallsOk_mono hmono (k (Tup.units bs)) h.2⟩
    rcases h.1 f hf with ⟨s, hs, rfl⟩
    exact ⟨(f, as, bs), hmono _ hs, rfl⟩
  | .callInd _ (bs := bs) _ k, h => expr_checkCallsOk_mono hmono (k (Tup.units bs)) h
  | .stackalloc _ _ (ts := ts) body k, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨expr_checkCallsOk_mono hmono (body () ()) h.1,
      expr_checkCallsOk_mono hmono (k (Tup.units ts)) h.2⟩
  | .jnz _ t e, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨expr_checkCallsOk_mono hmono t h.1, expr_checkCallsOk_mono hmono e h.2⟩
  | .jump _ _, h | .ret _, h | .exit _ _, h | .hlt, h => h
  | .group (sig := sig) bodies k, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨blocks_checkCallsOk_mono hmono (bodies (Tup.units sig)) h.1,
      expr_checkCallsOk_mono hmono (k (Tup.units sig)) h.2⟩

theorem blocks_checkCallsOk_mono {al₁ al₂ : List SigEntry} {exits : List Sym}
    (hmono : ∀ s, s ∈ al₁ → s ∈ al₂) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.checkCallsOk al₁ exits = true → bs.checkCallsOk al₂ exits = true
  | _, .nil, h => h
  | _, .cons b bs, h => by
    simp only [Blocks.checkCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨expr_checkCallsOk_mono hmono (b (Tup.units _)) h.1,
      blocks_checkCallsOk_mono hmono bs h.2⟩
end

theorem checkFnsCallsOk_mono_left {extSigs : List SigEntry} :
    ∀ (fns : List Fn) {al₁ al₂ : List SigEntry},
      (∀ s, s ∈ al₁ ++ extSigs → s ∈ al₂) →
      Module.checkFnsCallsOk [] extSigs al₁ fns = true →
      Module.checkFnsCallsOk [] [] al₂ fns = true
  | [], _, _, _, _ => rfl
  | fn :: rest, al₁, al₂, hmono, h => by
    simp only [Module.checkFnsCallsOk, Bool.and_eq_true, List.append_nil] at h ⊢
    refine ⟨expr_checkCallsOk_mono hmono _ h.1,
      checkFnsCallsOk_mono_left rest (fun s hs => ?_) h.2⟩
    rcases List.mem_append.mp hs with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact List.mem_append_left _ (hmono s (List.mem_append_left _ h1a))
      · exact List.mem_append_right _ h1b
    · exact List.mem_append_left _ (hmono s (List.mem_append_right _ h2))

theorem checkFnsCallsOk_append :
    ∀ (fns₁ fns₂ : List Fn) (al : List SigEntry),
      Module.checkFnsCallsOk [] [] al fns₁ = true →
      Module.checkFnsCallsOk [] [] (al ++ fns₁.map Fn.sig) fns₂ = true →
      Module.checkFnsCallsOk [] [] al (fns₁ ++ fns₂) = true
  | [], _, _, _, h2 => by simpa using h2
  | fn :: rest, fns₂, al, h1, h2 => by
    simp only [List.cons_append, Module.checkFnsCallsOk, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, checkFnsCallsOk_append rest fns₂ (al ++ [fn.sig]) h1.2 ?_⟩
    simpa [List.map_cons, List.append_assoc] using h2

/-! ## 5. `FrameCalc.C0Stepper`-Based Early-Return WP Automation (`det_early_ret_wp`) -/

theorem jnz_true {b : Bool} {A B : Prop} (hb : b = true) (ht : A) :
    (b = true → A) ∧ (b = false → B) :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hb.symm.trans h)⟩

theorem jnz_false {b : Bool} {A B : Prop} (hb : b = false) (hf : B) :
    (b = true → A) ∧ (b = false → B) :=
  ⟨fun h => Bool.noConfusion (hb.symm.trans h), fun _ => hf⟩

theorem wp_jnz_iff {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} {m : Mem 64}
    (P : Prop) (hiff : c.val = true ↔ P)
    (ht : P → wp Γ Q X t m) (he : ¬ P → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => ht (hiff.mp h),
   fun h => he (fun hp => by have := hiff.mpr hp; rw [h] at this; cases this)⟩

theorem wp_jnz_true {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} {m : Mem 64}
    (hc : c.val = true) (ht : wp Γ Q X t m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => by rw [hc] at h; cases h⟩

theorem wp_jnz_false {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} {m : Mem 64}
    (hc : c.val = false) (he : wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => (by rw [hc] at h; cases h), fun _ => he⟩

/-- Convert a deterministic WP witness into an exact `detOutcome` equality in 1 step. -/
theorem detOutcome_eq_of_wp {M : Module} [ModuleNoStackAlloc M] {Γ : Env} {fn : Fn}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hmem : fn ∈ M.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {rv : Tup Val fn.rs} {m' : Mem 64}
    (hwp : Func.wp (Env.ofModule M Γ) fn.body xs m
      (fun r m₁ => r = rv ∧ m₁ = m') (fun _ _ _ _ => False)) :
    detOutcome M fn xs m = (rv, m') := by
  obtain ⟨_, _, _, hrun, hr, hm'⟩ := interpFn_terminates_of_wp hM hext hmem hwp
  rw [detOutcome_eq_of_interpFn hrun, hr, hm']

/-- Close straight-line / branch-guarded early-return `wp` goals using `FrameCalc.C0Stepper`
(`sym => fsteps_nogrp`), replacing legacy `C0HeadStep` `c0_hstraight`/`c0_hsplit` chains. -/
macro "det_early_ret_wp" : tactic =>
  `(tactic| (sym =>
    fsteps_nogrp
    all_goals tactic => first | assumption | exact ⟨rfl, rfl⟩ | omega | decide))

/-- Close a single straight-line `wp` branch via `FrameCalc.C0Stepper` (`sym => fsteps_nogrp`)
applying `h` to every terminal return subgoal. -/
macro "det_early_ret_wp" " using " h:term : tactic =>
  `(tactic| (sym =>
    fsteps_nogrp
    all_goals tactic => first | exact $h | omega | decide))

end

end LeanQbe.T.Det.BoundaryKit
