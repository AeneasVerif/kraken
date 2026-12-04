/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.DetReloc.Placement
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.FlatLemmas
import Kraken.Separation
import Kraken.Mem

/-!
# Bitblast 3-Region `MemRel` Transfer & Upgrade Lemmas (`Bitblast.DetReloc.HdrReloc`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

public section
private theorem bvHdrDesc_slotKind_ge10 (mc : CellKind) (q : Nat) (hq : 10 ≤ q) :
    (bvHdrDesc mc).slotKind q = .scal := by
  unfold StructDesc.slotKind bvHdrDesc
  split
  · next h =>
    dsimp only at h
    rcases (by omega : q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl

theorem bytes_subset_inRegion {ρ : Placement} {r : RegionId} {a : BitVec 64}
    {bs : List UInt8} (hbase : ∃ o, o + bs.length ≤ ρ.size r ∧ a = ρ.base r + BitVec.ofNat 64 o)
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

theorem bvHdrMem_subset_inRegion {ρ : Placement} {s : BVHdrState}
    (hsz1 : 128 ≤ ρ.size 1) {m : Mem 64} (hm : bvHdrMem (ρ.base 1) s m) :
    ∀ p ∈ m, inRegion ρ 1 p := by
  rw [bvHdrMem_iff_bytes] at hm
  exact bytes_subset_inRegion ⟨0, by rw [bvHdrBytes_length]; exact hsz1, by simp⟩ hm

private theorem regionPart_getElem? (ρ : Placement) (r : RegionId) (m : Mem 64) (p : BitVec 64) :
    (regionPart ρ r m)[p]? = if (p - ρ.base r).toNat < ρ.size r then m[p]? else none := by
  simp only [regionPart, getElem?_filter, getKey_eq]
  by_cases h : (p - ρ.base r).toNat < ρ.size r
  · simp only [h, ite_true, Option.pfilter]
    cases m[p]? <;> rfl
  · simp only [h, ite_false, Option.pfilter]
    cases m[p]? <;> rfl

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
  have hin_lt : ∀ r, r < 3 → ∀ p, inRegion ρ r p → (p - ρ.base r).toNat < ρ.size r := by
    rintro r hr p ⟨off, hoff, rfl⟩
    have hfit := hV.fits r (hN ▸ hr)
    rw [bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hoff
  have hpart0 : regionPart ρ 0 (m0.union (m1.union m2)) = m0 := by
    apply ExtHashMap.ext_getElem?; intro p
    rw [regionPart_getElem?, union_eq, union_eq, getElem?_union, getElem?_union]
    by_cases hp0 : p ∈ m0
    · have hlt := hin_lt 0 (by decide) p (hA m0 hm0 p hp0)
      have hn12 : p ∉ m1 ∪ m2 := fun h =>
        (eq_empty_iff_forall_not_mem.mp hd0 p)
          (by rw [inter_eq, mem_inter_iff, union_eq]; exact ⟨hp0, h⟩)
      have hn1 : p ∉ m1 := fun h => hn12 (mem_union_iff.mpr (Or.inl h))
      have hn2 : p ∉ m2 := fun h => hn12 (mem_union_iff.mpr (Or.inr h))
      simp only [hlt, ite_true, getElem?_eq_none hn1, getElem?_eq_none hn2,
        Option.none_or, Option.or_none]
    · by_cases hlt : (p - ρ.base 0).toNat < ρ.size 0
      · have hnot12 : p ∉ m1 ∪ m2 := by
          rw [mem_union_iff]; rintro (hp1 | hp2)
          · have hin1 := hB m1 hm1 p hp1
            have hin0 : inRegion ρ 0 p := by
              refine ⟨(p - ρ.base 0).toNat, hlt, ?_⟩
              rw [show BitVec.ofNat 64 (p - ρ.base 0).toNat = p - ρ.base 0 from
                BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (p - ρ.base 0).isLt])]
              rw [BitVec.add_comm, bv64_sub_add_cancel]
            exact hV.disjoint 0 (hN ▸ by decide) 1 (hN ▸ by decide) (by decide) p hin0 hin1
          · have hin2 := hC m2 hm2 p hp2
            have hin0 : inRegion ρ 0 p := by
              refine ⟨(p - ρ.base 0).toNat, hlt, ?_⟩
              rw [show BitVec.ofNat 64 (p - ρ.base 0).toNat = p - ρ.base 0 from
                BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (p - ρ.base 0).isLt])]
              rw [BitVec.add_comm, bv64_sub_add_cancel]
            exact hV.disjoint 0 (hN ▸ by decide) 2 (hN ▸ by decide) (by decide) p hin0 hin2
        have hn1 : p ∉ m1 := fun h => hnot12 (mem_union_iff.mpr (Or.inl h))
        have hn2 : p ∉ m2 := fun h => hnot12 (mem_union_iff.mpr (Or.inr h))
        simp only [hlt, ite_true, getElem?_eq_none hp0, getElem?_eq_none hn1, getElem?_eq_none hn2]
        rfl
      · simp only [hlt, ite_false, getElem?_eq_none hp0]
  have hpart1 : regionPart ρ 1 (m0.union (m1.union m2)) = m1 := by
    apply ExtHashMap.ext_getElem?; intro p
    rw [regionPart_getElem?, union_eq, union_eq, getElem?_union, getElem?_union]
    by_cases hp1 : p ∈ m1
    · have hlt := hin_lt 1 (by decide) p (hB m1 hm1 p hp1)
      have hn0 : p ∉ m0 := fun h =>
        (eq_empty_iff_forall_not_mem.mp hd0 p) (by
          rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨h, Or.inl hp1⟩)
      have hn2 : p ∉ m2 := fun h =>
        (eq_empty_iff_forall_not_mem.mp hd12 p) (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, h⟩)
      simp only [hlt, ite_true, getElem?_eq_none hn0, getElem?_eq_none hn2,
        Option.none_or, Option.or_none]
    · by_cases hlt : (p - ρ.base 1).toNat < ρ.size 1
      · have hin1 : inRegion ρ 1 p := by
          refine ⟨(p - ρ.base 1).toNat, hlt, ?_⟩
          rw [show BitVec.ofNat 64 (p - ρ.base 1).toNat = p - ρ.base 1 from
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (p - ρ.base 1).isLt])]
          rw [BitVec.add_comm, bv64_sub_add_cancel]
        have hn0 : p ∉ m0 := fun h =>
          hV.disjoint 0 (hN ▸ by decide) 1 (hN ▸ by decide) (by decide) p (hA m0 hm0 p h) hin1
        have hn2 : p ∉ m2 := fun h =>
          hV.disjoint 1 (hN ▸ by decide) 2 (hN ▸ by decide) (by decide) p hin1 (hC m2 hm2 p h)
        simp only [hlt, ite_true, getElem?_eq_none hn0, getElem?_eq_none hp1, getElem?_eq_none hn2]
        rfl
      · simp only [hlt, ite_false, getElem?_eq_none hp1]
  have hpart2 : regionPart ρ 2 (m0.union (m1.union m2)) = m2 := by
    apply ExtHashMap.ext_getElem?; intro p
    rw [regionPart_getElem?, union_eq, union_eq, getElem?_union, getElem?_union]
    by_cases hp2 : p ∈ m2
    · have hlt := hin_lt 2 (by decide) p (hC m2 hm2 p hp2)
      have hn0 : p ∉ m0 := fun h =>
        (eq_empty_iff_forall_not_mem.mp hd0 p) (by
          rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨h, Or.inr hp2⟩)
      have hn1 : p ∉ m1 := fun h =>
        (eq_empty_iff_forall_not_mem.mp hd12 p) (by rw [inter_eq, mem_inter_iff]; exact ⟨h, hp2⟩)
      simp only [hlt, ite_true, getElem?_eq_none hn0, getElem?_eq_none hn1, Option.or_none]
    · by_cases hlt : (p - ρ.base 2).toNat < ρ.size 2
      · have hin2 : inRegion ρ 2 p := by
          refine ⟨(p - ρ.base 2).toNat, hlt, ?_⟩
          rw [show BitVec.ofNat 64 (p - ρ.base 2).toNat = p - ρ.base 2 from
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (p - ρ.base 2).isLt])]
          rw [BitVec.add_comm, bv64_sub_add_cancel]
        have hn0 : p ∉ m0 := fun h =>
          hV.disjoint 0 (hN ▸ by decide) 2 (hN ▸ by decide) (by decide) p (hA m0 hm0 p h) hin2
        have hn1 : p ∉ m1 := fun h =>
          hV.disjoint 1 (hN ▸ by decide) 2 (hN ▸ by decide) (by decide) p (hB m1 hm1 p h) hin2
        simp only [hlt, ite_true, getElem?_eq_none hn0, getElem?_eq_none hn1, getElem?_eq_none hp2]
        rfl
      · simp only [hlt, ite_false, getElem?_eq_none hp2]
  rw [hpart0, hpart1, hpart2]
  exact ⟨hm0, hm1, hm2, by simp only [union_eq], hd0, hd12⟩

theorem memRel_mk_3region {mc : CellKind} (hmc : mc = .optPtr 2 true ∨ mc = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair (mkBvRelocCfg mc) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {P₁ P₂ D₁ D₂ m₁ m₂ : Mem 64} {hdr₁ : BVHdrState}
    (hP1_dom : ∀ p ∈ P₁, inRegion ρ₁ 0 p) (hP2_dom : ∀ p ∈ P₂, inRegion ρ₂ 0 p)
    (hD1_dom : ∀ p ∈ D₁, inRegion ρ₁ 2 p) (hD2_dom : ∀ p ∈ D₂, inRegion ρ₂ 2 p)
    (hP_sh : MemShift (ρ₁.delta ρ₂ 0) P₁ P₂) (hD_sh : MemShift (ρ₁.delta ρ₂ 2) D₁ D₂)
    (hptrs : BVHdrPtrsValid mc ρ₁ hdr₁)
    (hm₁ : (Eq P₁ ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ Eq D₁) m₁)
    (hm₂ : (Eq P₂ ⋆
      bvHdrMem (ρ₂.base 1) (relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ⋆
      Eq D₂) m₂) :
    MemRel (mkBvRelocCfg mc) ρ₁ ρ₂ m₁ m₂ := by
  let hdr₂ := relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)
  have hN : (mkBvRelocCfg mc).numRegions = 3 := rfl
  have hr0 : 0 < (mkBvRelocCfg mc).numRegions := by rw [hN]; decide
  have hr1 : 1 < (mkBvRelocCfg mc).numRegions := by rw [hN]; decide
  have hr2 : 2 < (mkBvRelocCfg mc).numRegions := by rw [hN]; decide
  have hsz2 : ρ₂.size 1 = 128 := by rw [← hvp.sameSize 1 hr1, hsz1]
  have hsp1 := regionPart_3way_eq hvp.valid₁ hN
    (fun _ h p hp => hP1_dom p (by change P₁ = _ at h; rw [h]; exact hp))
    (fun _ h p hp => bvHdrMem_subset_inRegion (by omega) h p hp)
    (fun _ h p hp => hD1_dom p (by change D₁ = _ at h; rw [h]; exact hp)) hm₁
  have hsp2 := regionPart_3way_eq hvp.valid₂ hN
    (fun _ h p hp => hP2_dom p (by change P₂ = _ at h; rw [h]; exact hp))
    (fun _ h p hp => bvHdrMem_subset_inRegion (by omega) h p hp)
    (fun _ h p hp => hD2_dom p (by change D₂ = _ at h; rw [h]; exact hp)) hm₂
  rcases hsp1 with ⟨hP1_eq, hH1_mem, hD1_eq, hm1_u, _, _⟩
  rcases hsp2 with ⟨hP2_eq, hH2_mem, hD2_eq, hm2_u, _, _⟩
  rw [hP1_eq] at hP1_dom hP_sh
  rw [hP2_eq] at hP2_dom hP_sh
  rw [hD1_eq] at hD1_dom hD_sh
  rw [hD2_eq] at hD2_dom hD_sh
  have hH1_dom : ∀ p ∈ regionPart ρ₁ 1 m₁, inRegion ρ₁ 1 p :=
    bvHdrMem_subset_inRegion (by omega) hH1_mem
  have hH2_dom : ∀ p ∈ regionPart ρ₂ 1 m₂, inRegion ρ₂ 1 p :=
    bvHdrMem_subset_inRegion (by omega) hH2_mem
  have hH1_bytes := (bvHdrMem_iff_bytes (ρ₁.base 1) hdr₁ _).mp hH1_mem
  have hH2_bytes := (bvHdrMem_iff_bytes (ρ₂.base 1) hdr₂ _).mp hH2_mem
  have hH1_at : regionPart ρ₁ 1 m₁ = (bvHdrBytes hdr₁).At (ρ₁.base 1) := hH1_bytes.symm
  have hH2_at : regionPart ρ₂ 1 m₂ = (bvHdrBytes hdr₂).At (ρ₂.base 1) := hH2_bytes.symm
  have hm1_get : ∀ p, m₁.get? p =
      (((regionPart ρ₁ 2 m₁).get? p).or ((regionPart ρ₁ 1 m₁).get? p)).or
        ((regionPart ρ₁ 0 m₁).get? p) := fun p => by
    rw [show m₁.get? p =
        (regionPart ρ₁ 0 m₁ ∪ (regionPart ρ₁ 1 m₁ ∪ regionPart ρ₁ 2 m₁)).get? p from
      congrArg (fun m => m.get? p) hm1_u]
    simp only [get?_eq_getElem?, getElem?_union]
  have hm2_get : ∀ p, m₂.get? p =
      (((regionPart ρ₂ 2 m₂).get? p).or ((regionPart ρ₂ 1 m₂).get? p)).or
        ((regionPart ρ₂ 0 m₂).get? p) := fun p => by
    rw [show m₂.get? p =
        (regionPart ρ₂ 0 m₂ ∪ (regionPart ρ₂ 1 m₂ ∪ regionPart ρ₂ 2 m₂)).get? p from
      congrArg (fun m => m.get? p) hm2_u]
    simp only [get?_eq_getElem?, getElem?_union]
  have not_in_other1 : ∀ r r' (m' : Mem 64), r < 3 → r' < 3 → r ≠ r' →
      (∀ p ∈ m', inRegion ρ₁ r' p) → ∀ off < ρ₁.size r,
      m'.get? (ρ₁.base r + BitVec.ofNat 64 off) = none := by
    intro r r' m' hr hr' hne hm' off hoff
    rw [get?_eq_getElem?, getElem?_eq_none]
    intro hmem
    exact hvp.valid₁.disjoint r (by rw [hN]; exact hr) r' (by rw [hN]; exact hr') hne _
      ⟨off, hoff, rfl⟩ (hm' _ hmem)
  have not_in_other2 : ∀ r r' (m' : Mem 64), r < 3 → r' < 3 → r ≠ r' →
      (∀ p ∈ m', inRegion ρ₂ r' p) → ∀ off < ρ₂.size r,
      m'.get? (ρ₂.base r + BitVec.ofNat 64 off) = none := by
    intro r r' m' hr hr' hne hm' off hoff
    rw [get?_eq_getElem?, getElem?_eq_none]
    intro hmem
    exact hvp.valid₂.disjoint r (by rw [hN]; exact hr) r' (by rw [hN]; exact hr') hne _
      ⟨off, hoff, rfl⟩ (hm' _ hmem)
  refine {
    dom₁ := fun p hp => by
      rw [hm1_u] at hp
      have hm_in : p ∈ regionPart ρ₁ 0 m₁ ∪ (regionPart ρ₁ 1 m₁ ∪ regionPart ρ₁ 2 m₁) := by
        rw [get?_eq_getElem?] at hp; exact mem_iff_isSome_getElem?.mpr hp
      rw [mem_union_iff, mem_union_iff] at hm_in
      rcases hm_in with h0 | h1 | h2
      · exact ⟨0, by rw [hN]; omega, hP1_dom p h0⟩
      · exact ⟨1, by rw [hN]; omega, hH1_dom p h1⟩
      · exact ⟨2, by rw [hN]; omega, hD1_dom p h2⟩
    dom₂ := fun p hp => by
      rw [hm2_u] at hp
      have hm_in : p ∈ regionPart ρ₂ 0 m₂ ∪ (regionPart ρ₂ 1 m₂ ∪ regionPart ρ₂ 2 m₂) := by
        rw [get?_eq_getElem?] at hp; exact mem_iff_isSome_getElem?.mpr hp
      rw [mem_union_iff, mem_union_iff] at hm_in
      rcases hm_in with h0 | h1 | h2
      · exact ⟨0, by rw [hN]; omega, hP2_dom p h0⟩
      · exact ⟨1, by rw [hN]; omega, hH2_dom p h1⟩
      · exact ⟨2, by rw [hN]; omega, hD2_dom p h2⟩
    mappedEq := fun r hr off hoff => by
      have hoff2 : off < ρ₂.size r := by rw [← hvp.sameSize r hr]; exact hoff
      rw [hN] at hr
      match r with
      | 0 =>
        have hd := Placement.base_add_delta ρ₁ ρ₂ 0
        have hp1 := hm1_get (ρ₁.base 0 + BitVec.ofNat 64 off)
        have hp2 := hm2_get (ρ₂.base 0 + BitVec.ofNat 64 off)
        rw [not_in_other1 0 1 _ (by decide) (by decide) (by decide) hH1_dom off hoff,
          not_in_other1 0 2 _ (by decide) (by decide) (by decide) hD1_dom off hoff,
          Option.none_or, Option.none_or] at hp1
        rw [not_in_other2 0 1 _ (by decide) (by decide) (by decide) hH2_dom off hoff2,
          not_in_other2 0 2 _ (by decide) (by decide) (by decide) hD2_dom off hoff2,
          Option.none_or, Option.none_or] at hp2
        have hsh := hP_sh (ρ₁.base 0 + BitVec.ofNat 64 off)
        rw [bv64_add_right_comm, hd] at hsh
        rw [hp1, hp2, hsh]
      | 1 =>
        have hoff128 : off < 128 := by omega
        have hm1_in : ρ₁.base 1 + BitVec.ofNat 64 off ∈ regionPart ρ₁ 1 m₁ := by
          rw [hH1_at]
          exact (mem_At_iff _ _ _).mpr ⟨off, by rw [bvHdrBytes_length]; exact hoff128, rfl⟩
        have hm2_in : ρ₂.base 1 + BitVec.ofNat 64 off ∈ regionPart ρ₂ 1 m₂ := by
          rw [hH2_at]
          exact (mem_At_iff _ _ _).mpr ⟨off, by rw [bvHdrBytes_length]; exact hoff128, rfl⟩
        have hp1 := hm1_get (ρ₁.base 1 + BitVec.ofNat 64 off)
        have hp2 := hm2_get (ρ₂.base 1 + BitVec.ofNat 64 off)
        rw [not_in_other1 1 0 _ (by decide) (by decide) (by decide) hP1_dom off hoff,
          not_in_other1 1 2 _ (by decide) (by decide) (by decide) hD1_dom off hoff,
          Option.none_or, Option.or_none] at hp1
        rw [not_in_other2 1 0 _ (by decide) (by decide) (by decide) hP2_dom off hoff2,
          not_in_other2 1 2 _ (by decide) (by decide) (by decide) hD2_dom off hoff2,
          Option.none_or, Option.or_none] at hp2
        rw [hp1, hp2]
        have hs1 : ((regionPart ρ₁ 1 m₁).get? (ρ₁.base 1 + BitVec.ofNat 64 off)).isSome = true := by
          rw [get?_eq_getElem?]; exact mem_iff_isSome_getElem?.mp hm1_in
        have hs2 : ((regionPart ρ₂ 1 m₂).get? (ρ₂.base 1 + BitVec.ofNat 64 off)).isSome = true := by
          rw [get?_eq_getElem?]; exact mem_iff_isSome_getElem?.mp hm2_in
        rw [hs1, hs2]
      | 2 =>
        have hd := Placement.base_add_delta ρ₁ ρ₂ 2
        have hp1 := hm1_get (ρ₁.base 2 + BitVec.ofNat 64 off)
        have hp2 := hm2_get (ρ₂.base 2 + BitVec.ofNat 64 off)
        rw [not_in_other1 2 0 _ (by decide) (by decide) (by decide) hP1_dom off hoff,
          not_in_other1 2 1 _ (by decide) (by decide) (by decide) hH1_dom off hoff,
          Option.or_none, Option.or_none] at hp1
        rw [not_in_other2 2 0 _ (by decide) (by decide) (by decide) hP2_dom off hoff2,
          not_in_other2 2 1 _ (by decide) (by decide) (by decide) hH2_dom off hoff2,
          Option.or_none, Option.or_none] at hp2
        have hsh := hD_sh (ρ₁.base 2 + BitVec.ofNat 64 off)
        rw [bv64_add_right_comm, hd] at hsh
        rw [hp1, hp2, hsh]
    scalarBytes := fun r hr off hoff hsc => by
      have hoff2 : off < ρ₂.size r := by rw [← hvp.sameSize r hr]; exact hoff
      rw [hN] at hr
      match r with
      | 0 =>
        have hd := Placement.base_add_delta ρ₁ ρ₂ 0
        have hp1 := hm1_get (ρ₁.base 0 + BitVec.ofNat 64 off)
        have hp2 := hm2_get (ρ₂.base 0 + BitVec.ofNat 64 off)
        rw [not_in_other1 0 1 _ (by decide) (by decide) (by decide) hH1_dom off hoff,
          not_in_other1 0 2 _ (by decide) (by decide) (by decide) hD1_dom off hoff,
          Option.none_or, Option.none_or] at hp1
        rw [not_in_other2 0 1 _ (by decide) (by decide) (by decide) hH2_dom off hoff2,
          not_in_other2 0 2 _ (by decide) (by decide) (by decide) hD2_dom off hoff2,
          Option.none_or, Option.none_or] at hp2
        have hsh := hP_sh (ρ₁.base 0 + BitVec.ofNat 64 off)
        rw [bv64_add_right_comm, hd] at hsh
        rw [hp1, hp2, hsh]
      | 1 =>
        have hoff128 : off < 128 := by omega
        have hge80 : 80 ≤ off := match Nat.lt_or_ge off 80 with
          | .inr h => h
          | .inl hoff80 => by
            have hq : off / 8 < 10 := by omega
            have : (mkBvRelocCfg mc).isScalarByte 1 off = false := by
              simp only [RelocCfg.isScalarByte, mkBvRelocCfg, RelocCfg.struct?,
                RelocCfg.regionSpec, listGet?, Option.getD_some]
              have hsk : (bvHdrDesc mc).slotKind (off / 8) ≠ .scal := by
                rcases hmc with rfl | rfl <;>
                  match hqn : off / 8 with
                  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact by decide
                  | _ + 10 => omega
              cases hc : (bvHdrDesc mc).slotKind (off / 8) with
              | scal => exact absurd hc hsk
              | _ =>
                simp only [StructDesc.isScalarByte, StructDesc.isScalarSlot,
                  show off < (bvHdrDesc mc).size by simp [bvHdrDesc]; omega, ite_true, hc]
                rfl
            rw [this] at hsc; cases hsc
        have hp1 := hm1_get (ρ₁.base 1 + BitVec.ofNat 64 off)
        have hp2 := hm2_get (ρ₂.base 1 + BitVec.ofNat 64 off)
        rw [not_in_other1 1 0 _ (by decide) (by decide) (by decide) hP1_dom off hoff,
          not_in_other1 1 2 _ (by decide) (by decide) (by decide) hD1_dom off hoff,
          Option.none_or, Option.or_none] at hp1
        rw [not_in_other2 1 0 _ (by decide) (by decide) (by decide) hP2_dom off hoff2,
          not_in_other2 1 2 _ (by decide) (by decide) (by decide) hD2_dom off hoff2,
          Option.none_or, Option.or_none] at hp2
        rw [hp1, hp2, hH1_at, hH2_at,
          get?_At_idx _ _ _ (by omega) (by rw [bvHdrBytes_length]; omega),
          get?_At_idx _ _ _ (by omega) (by rw [bvHdrBytes_length]; omega),
          bvHdrBytes_getElem?_ge80 hdr₁ hge80 hoff128,
          bvHdrBytes_getElem?_ge80 hdr₂ hge80 hoff128,
          relocateBVHdr_u32s]
      | 2 =>
        have hd := Placement.base_add_delta ρ₁ ρ₂ 2
        have hp1 := hm1_get (ρ₁.base 2 + BitVec.ofNat 64 off)
        have hp2 := hm2_get (ρ₂.base 2 + BitVec.ofNat 64 off)
        rw [not_in_other1 2 0 _ (by decide) (by decide) (by decide) hP1_dom off hoff,
          not_in_other1 2 1 _ (by decide) (by decide) (by decide) hH1_dom off hoff,
          Option.or_none, Option.or_none] at hp1
        rw [not_in_other2 2 0 _ (by decide) (by decide) (by decide) hP2_dom off hoff2,
          not_in_other2 2 1 _ (by decide) (by decide) (by decide) hH2_dom off hoff2,
          Option.or_none, Option.or_none] at hp2
        have hsh := hD_sh (ρ₁.base 2 + BitVec.ofNat 64 off)
        rw [bv64_add_right_comm, hd] at hsh
        rw [hp1, hp2, hsh]
    ptrSlots := fun r hr sd hsd q hq v₁ v₂ hl₁ hl₂ => by
      rw [hN] at hr
      have hr1 : r = 1 := by
        match r with
        | 0 => simp [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
        | 1 => rfl
        | 2 => simp [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
      subst hr1
      simp only [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?,
        Option.getD_some, Option.some.injEq] at hsd
      subst hsd
      have hq10 : q < 10 := match Nat.lt_or_ge q 10 with
        | .inl h => h
        | .inr hge => absurd (bvHdrDesc_slotKind_ge10 mc q hge) hq
      have hm1_sep : (array64 (ρ₁.base 1) hdr₁.u64s ⋆
          (array (t := i32) (ρ₁.base 1 + 80#64) hdr₁.u32s ⋆ (Eq P₁ ⋆ Eq D₁))) m₁ := by
        rw [bvHdrMem] at hm₁; framecalc using hm₁
      have hm2_sep : (array64 (ρ₂.base 1) hdr₂.u64s ⋆
          (array (t := i32) (ρ₂.base 1 + 80#64) hdr₂.u32s ⋆ (Eq P₂ ⋆ Eq D₂))) m₂ := by
        rw [bvHdrMem] at hm₂; framecalc using hm₂
      have hv1_eq : v₁ = hdr₁.u64s[q]'(by simp [BVHdrState.u64s]; exact hq10) := by
        have hx := loadVal_array64 (xs := hdr₁.u64s) (by simp [BVHdrState.u64s]; exact hq10) hm1_sep
        rw [hx, Option.some.injEq] at hl₁; exact hl₁.symm
      have hv2_eq : v₂ = hdr₂.u64s[q]'(by simp [BVHdrState.u64s]; exact hq10) := by
        have hx := loadVal_array64 (xs := hdr₂.u64s) (by simp [BVHdrState.u64s]; exact hq10) hm2_sep
        rw [hx, Option.some.injEq] at hl₂; exact hl₂.symm
      subst hv1_eq; subst hv2_eq
      match q with
      | 0 =>
        obtain ⟨o, ho, heq⟩ := hptrs.wb
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind,
          List.getElem_cons_zero, BVHdrState.u64s, ValRel, PtrBndRel]
        refine ⟨hr1, by unfold relocSlack; omega, o, Nat.zero_le _,
          Nat.le_trans ho (Nat.le_add_right _ _), heq, ?_⟩
        dsimp only [hdr₂, relocateBVHdr]
        rw [heq, bv64_add_right_comm, Placement.base_add_delta]
      | 1 =>
        obtain ⟨o, ho, heq⟩ := hptrs.we
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind,
          BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero,
          ValRel, PtrBndRel]
        refine ⟨hr2, by unfold relocSlack; omega, o, Nat.zero_le _,
          Nat.le_trans ho (Nat.le_add_right _ _), heq, ?_⟩
        dsimp only [hdr₂, relocateBVHdr]
        rw [heq, bv64_add_right_comm, Placement.base_add_delta]
      | 2 =>
        obtain ⟨o, ho, heq⟩ := hptrs.pp
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind,
          BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero,
          ValRel, PtrBndRel]
        refine ⟨hr0, by unfold relocSlack; omega, o, Nat.zero_le _,
          Nat.le_trans ho (Nat.le_add_right _ _), heq, ?_⟩
        dsimp only [hdr₂, relocateBVHdr]
        rw [heq, bv64_add_right_comm, Placement.base_add_delta]
      | 3 =>
        obtain ⟨o, ho, heq⟩ := hptrs.aig
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind,
          BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero,
          ValRel, PtrBndRel]
        refine ⟨hr2, by unfold relocSlack; omega, o, Nat.zero_le _,
          Nat.le_trans ho (Nat.le_add_right _ _), heq, ?_⟩
        dsimp only [hdr₂, relocateBVHdr]
        rw [heq, bv64_add_right_comm, Placement.base_add_delta]
      | 4 =>
        obtain ⟨o, ho, heq⟩ := hptrs.ht
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind,
          BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero,
          ValRel, PtrBndRel]
        refine ⟨hr2, by unfold relocSlack; omega, o, Nat.zero_le _,
          Nat.le_trans ho (Nat.le_add_right _ _), heq, ?_⟩
        dsimp only [hdr₂, relocateBVHdr]
        rw [heq, bv64_add_right_comm, Placement.base_add_delta]
      | 5 =>
        obtain ⟨o, ho, heq⟩ := hptrs.ab
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind,
          BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero,
          ValRel, PtrBndRel]
        refine ⟨hr2, by unfold relocSlack; omega, o, Nat.zero_le _,
          Nat.le_trans ho (Nat.le_add_right _ _), heq, ?_⟩
        dsimp only [hdr₂, relocateBVHdr]
        rw [heq, bv64_add_right_comm, Placement.base_add_delta]
      | 6 =>
        obtain ⟨o, ho, heq⟩ := hptrs.so
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind,
          BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero,
          ValRel, PtrBndRel]
        refine ⟨hr2, by unfold relocSlack; omega, o, Nat.zero_le _,
          Nat.le_trans ho (Nat.le_add_right _ _), heq, ?_⟩
        dsimp only [hdr₂, relocateBVHdr]
        rw [heq, bv64_add_right_comm, Placement.base_add_delta]
      | 7 =>
        obtain ⟨o, ho, heq⟩ := hptrs.lp
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind,
          BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero,
          ValRel, PtrBndRel]
        refine ⟨hr2, by unfold relocSlack; omega, o, Nat.zero_le _,
          Nat.le_trans ho (Nat.le_add_right _ _), heq, ?_⟩
        dsimp only [hdr₂, relocateBVHdr]
        rw [heq, bv64_add_right_comm, Placement.base_add_delta]
      | 8 =>
        rcases hmc with rfl | rfl
        · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind,
            BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero, ValRel]
          dsimp only [hdr₂, relocateBVHdr]
          refine ⟨hr2, ?_⟩
          rcases hptrs.mp with ⟨_, h0⟩ | ⟨o, ho, heq⟩
          · rw [h0]; exact Or.inl ⟨rfl, rfl⟩
          · have hne : hdr₁.marks_ptr ≠ 0#64 := by
              rw [heq]; exact hvp.valid₁.add_ofNat_ne_zero (r := 2) hr2
                (Nat.le_trans ho (Nat.le_add_right _ _))
            rw [beq_false_of_ne hne]; simp only [Bool.false_eq_true, ite_false]
            refine Or.inr ⟨o, Nat.le_trans ho (Nat.le_add_right _ _), heq, ?_⟩
            rw [heq, bv64_add_right_comm, Placement.base_add_delta]
        · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind,
            BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero, ValRel, PtrBndRel]
          dsimp only [hdr₂, relocateBVHdr]
          rcases hptrs.mp with ⟨hc, _⟩ | ⟨o, ho, heq⟩
          · cases hc
          · have hne : hdr₁.marks_ptr ≠ 0#64 := by
              rw [heq]; exact hvp.valid₁.add_ofNat_ne_zero (r := 2) hr2
                (Nat.le_trans ho (Nat.le_add_right _ _))
            rw [beq_false_of_ne hne]; simp only [Bool.false_eq_true, ite_false]
            refine ⟨hr2, by unfold relocSlack; omega, o, Nat.zero_le _,
              Nat.le_trans ho (Nat.le_add_right _ _), heq, ?_⟩
            rw [heq, bv64_add_right_comm, Placement.base_add_delta]
      | 9 =>
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind,
          BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero, ValRel]
        dsimp only [hdr₂, relocateBVHdr]
        refine ⟨hr2, ?_⟩
        rcases hptrs.ds with h0 | ⟨o, ho, heq⟩
        · rw [h0]; exact Or.inl ⟨rfl, rfl⟩
        · have hne : hdr₁.dimacs_start ≠ 0#64 := by
            rw [heq]; exact hvp.valid₁.add_ofNat_ne_zero (r := 2) hr2
              (Nat.le_trans ho (Nat.le_add_right _ _))
          rw [beq_false_of_ne hne]; simp only [Bool.false_eq_true, ite_false]
          refine Or.inr ⟨o, Nat.le_trans ho (Nat.le_add_right _ _), heq, ?_⟩
          rw [heq, bv64_add_right_comm, Placement.base_add_delta]
    fieldRanges₁ := fun r hr sd hsd => by
      rw [hN] at hr
      have : sd = bvHdrDesc mc := by
        match r with
        | 0 => simp [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
        | 1 =>
          simp [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
          exact hsd.symm
        | 2 => simp [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
      subst this; intro fr hfr; cases hfr
    fieldRanges₂ := fun r hr sd hsd => by
      rw [hN] at hr
      have : sd = bvHdrDesc mc := by
        match r with
        | 0 => simp [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
        | 1 =>
          simp [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
          exact hsd.symm
        | 2 => simp [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
      subst this; intro fr hfr; cases hfr }

private theorem bvHdrDesc_slotKind_ne8 (q : Nat) (hq : q ≠ 8) :
    (bvHdrDesc (.ptr 2 true)).slotKind q = (bvHdrDesc (.optPtr 2 true)).slotKind q := by
  by_cases h10 : 10 ≤ q
  · rw [bvHdrDesc_slotKind_ge10 _ q h10, bvHdrDesc_slotKind_ge10 _ q h10]
  · rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨
        q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem memRel_upgrade_marksPtr {ρ₁ ρ₂ : Placement} (_hvp : ValidPair bvPreMarkCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel bvPreMarkCfg ρ₁ ρ₂ m₁ m₂)
    {hdr₁ : BVHdrState} {R₁ : Mem 64 → Prop}
    (hm1 : (bvHdrMem (ρ₁.base 1) hdr₁ ⋆ R₁) m₁) (hne : hdr₁.marks_ptr ≠ 0#64) :
    MemRel bvPostMarkCfg ρ₁ ρ₂ m₁ m₂ := by
  have hsc : ∀ r off, bvPostMarkCfg.isScalarByte r off = true →
      bvPreMarkCfg.isScalarByte r off = true := fun r off h => by
    match r with
    | 0 => exact h
    | 1 =>
      by_cases hq8 : off / 8 = 8
      · simp only [bvPostMarkCfg, RelocCfg.isScalarByte, mkBvRelocCfg, RelocCfg.struct?,
          RelocCfg.regionSpec, listGet?, Option.getD_some,
          StructDesc.isScalarByte, StructDesc.isScalarSlot] at h
        split at h
        · have hk8 : (bvHdrDesc (.ptr 2 true)).slotKind (off / 8) = .ptr 2 true := by
            rw [hq8]; rfl
          rw [hk8] at h; cases h
        · next hge =>
          exact absurd (show off < (bvHdrDesc (.ptr 2 true)).size by simp [bvHdrDesc]; omega) hge
      · simp only [bvPostMarkCfg, bvPreMarkCfg, RelocCfg.isScalarByte, mkBvRelocCfg,
          RelocCfg.struct?, RelocCfg.regionSpec, listGet?, Option.getD_some,
          StructDesc.isScalarByte, StructDesc.isScalarSlot,
          bvHdrDesc_slotKind_ne8 _ hq8] at h ⊢
        exact h
    | _ + 2 => exact h
  refine {
    dom₁ := hm.dom₁
    dom₂ := hm.dom₂
    mappedEq := hm.mappedEq
    scalarBytes := fun r hr off hoff hs => hm.scalarBytes r hr off hoff (hsc r off hs)
    ptrSlots := fun r hr sd hsd q hq v₁ v₂ hl₁ hl₂ => by
      have hN : bvPostMarkCfg.numRegions = 3 := rfl
      rw [hN] at hr
      have hr1 : r = 1 := by
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
        · simp [bvPostMarkCfg, mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
        · rfl
        · simp [bvPostMarkCfg, mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
      subst hr1
      simp only [bvPostMarkCfg, mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?,
        Option.getD_some, Option.some.injEq] at hsd
      subst hsd
      have hpre := hm.ptrSlots 1 (by simp [bvPreMarkCfg, mkBvRelocCfg, RelocCfg.numRegions])
        (bvHdrDesc (.optPtr 2 true)) rfl q
      by_cases hq8 : q = 8
      · subst hq8
        have hp8 := hpre (by decide) v₁ v₂ hl₁ hl₂
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel] at hp8 ⊢
        rcases hp8 with ⟨_, ⟨h0, _⟩ | ⟨o, ho, hv1, hv2⟩⟩
        · have hm1' : (array64 (ρ₁.base 1) hdr₁.u64s ⋆
              (array (t := i32) (ρ₁.base 1 + 80#64) hdr₁.u32s ⋆ R₁)) m₁ := by
            rw [bvHdrMem, sep_assoc] at hm1; exact hm1
          have h8 : 8 < hdr₁.u64s.length := by simp [BVHdrState.u64s]
          have hl_mp : loadVal m₁ i64 (ρ₁.base 1 + BitVec.ofNat 64 (8 * 8)) =
              some hdr₁.marks_ptr := by
            simpa [BVHdrState.u64s] using loadVal_array64 (xs := hdr₁.u64s) h8 hm1'
          rw [hl_mp, Option.some.injEq] at hl₁
          exact absurd (hl₁.symm ▸ h0) hne
        · refine ⟨by decide, by unfold relocSlack; omega, o, Nat.zero_le _, by simpa using ho,
            hv1, hv2⟩
      · rw [bvHdrDesc_slotKind_ne8 q hq8] at hq ⊢
        exact hpre hq v₁ v₂ hl₁ hl₂
    fieldRanges₁ := fun r hr sd hsd => by
      have hN : bvPostMarkCfg.numRegions = 3 := rfl
      rw [hN] at hr
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · simp [bvPostMarkCfg, mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
      · simp only [bvPostMarkCfg, mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?,
          Option.getD_some, Option.some.injEq] at hsd
        subst hsd; intro fr hfr; cases hfr
      · simp [bvPostMarkCfg, mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
    fieldRanges₂ := fun r hr sd hsd => by
      have hN : bvPostMarkCfg.numRegions = 3 := rfl
      rw [hN] at hr
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · simp [bvPostMarkCfg, mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
      · simp only [bvPostMarkCfg, mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?,
          Option.getD_some, Option.some.injEq] at hsd
        subst hsd; intro fr hfr; cases hfr
      · simp [bvPostMarkCfg, mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd }

theorem memRel_bvHdr_extract {mc : CellKind} (hmc : mc = .optPtr 2 true ∨ mc = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair (mkBvRelocCfg mc) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : MemRel (mkBvRelocCfg mc) ρ₁ ρ₂ m₁ m₂)
    {hdr₁ : BVHdrState} {R₁ : Mem 64 → Prop}
    (hm1 : (bvHdrMem (ρ₁.base 1) hdr₁ ⋆ R₁) m₁) :
    BVHdrPtrsValid mc ρ₁ hdr₁ ∧
    bvHdrMem (ρ₂.base 1) (relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2))
      (regionPart ρ₂ 1 m₂) ∧
    regionPart ρ₁ 1 m₁ = (bvHdrBytes hdr₁).At (ρ₁.base 1) := by
  let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
  let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
  have hN : (mkBvRelocCfg mc).numRegions = 3 := rfl
  have hr2 : 2 < (mkBvRelocCfg mc).numRegions := by rw [hN]; decide
  have hsz2 : ρ₂.size 1 = 128 := by rw [← hvp.sameSize 1 (by rw [hN]; omega), hsz1]
  have hm1_u64 : (array64 (ρ₁.base 1) hdr₁.u64s ⋆
      (array (t := i32) (ρ₁.base 1 + 80#64) hdr₁.u32s ⋆ R₁)) m₁ := by
    rw [bvHdrMem] at hm1; framecalc using hm1
  have hm1_bytes : (bytes (ρ₁.base 1) (bvHdrBytes hdr₁) ⋆ R₁) m₁ :=
    sep_mono (fun _ => (bvHdrMem_iff_bytes (ρ₁.base 1) hdr₁ _).mp) hm1
  have hm1_bytes_eq : (Eq ((bvHdrBytes hdr₁).At (ρ₁.base 1)) ⋆ R₁) m₁ := hm1_bytes
  have hpart1 : regionPart ρ₁ 1 m₁ = (bvHdrBytes hdr₁).At (ρ₁.base 1) := by
    obtain ⟨m1a, m1b, rfl, hd1, rfl, hm1b⟩ := sep_iff.mp hm1_bytes_eq
    apply ExtHashMap.ext_getElem?; intro p
    rw [regionPart_getElem?, union_eq, getElem?_union]
    by_cases hp1 : p ∈ (bvHdrBytes hdr₁).At (ρ₁.base 1)
    · obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp1
      rw [bvHdrBytes_length] at hi
      have hlt : ((ρ₁.base 1 + BitVec.ofNat 64 i) - ρ₁.base 1).toNat < ρ₁.size 1 := by
        rw [bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hnotb : ρ₁.base 1 + BitVec.ofNat 64 i ∉ m1b := fun hb =>
        (eq_empty_iff_forall_not_mem.mp hd1 _) (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hb⟩)
      simp only [hlt, ite_true, getElem?_eq_none hnotb, Option.none_or]
    · by_cases hlt : (p - ρ₁.base 1).toNat < ρ₁.size 1
      · have hin1 : inRegion ρ₁ 1 p := by
          refine ⟨(p - ρ₁.base 1).toNat, hlt, ?_⟩
          rw [show BitVec.ofNat 64 (p - ρ₁.base 1).toNat = p - ρ₁.base 1 from
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (p - ρ₁.base 1).isLt])]
          rw [BitVec.add_comm, bv64_sub_add_cancel]
        obtain ⟨off, hoff, rfl⟩ := hin1
        exact absurd ((mem_At_iff _ _ _).mpr ⟨off, by rw [bvHdrBytes_length]; omega, rfl⟩) hp1
      · simp only [hlt, ite_false, getElem?_eq_none hp1]
  have hm2_bytes : ∀ off < 128,
      (m₂.get? (ρ₂.base 1 + BitVec.ofNat 64 off)).isSome := fun off hoff => by
    have h1 : (m₁.get? (ρ₁.base 1 + BitVec.ofNat 64 off)).isSome := by
      have hm1_at : (bytes (ρ₁.base 1) (bvHdrBytes hdr₁) ⋆ R₁) m₁ := hm1_bytes
      obtain ⟨ma, mb, rfl, hd, rfl, _⟩ := sep_iff.mp hm1_at
      have hin : ρ₁.base 1 + BitVec.ofNat 64 off ∈ (bvHdrBytes hdr₁).At (ρ₁.base 1) :=
        (mem_At_iff _ _ _).mpr ⟨off, by rw [bvHdrBytes_length]; exact hoff, rfl⟩
      rw [get?_eq_getElem?, union_eq, getElem?_union]
      have hpos : ((bvHdrBytes hdr₁).At (ρ₁.base 1))[ρ₁.base 1 + BitVec.ofNat 64 off]? =
          some (((bvHdrBytes hdr₁).At (ρ₁.base 1))[ρ₁.base 1 + BitVec.ofNat 64 off]'hin) := by
        simp [hin]
      rw [hpos]; cases mb[ρ₁.base 1 + BitVec.ofNat 64 off]? <;> rfl
    exact (hm.mappedEq 1 (by rw [hN]; omega) off (by omega)).mp h1
  have hload2 : ∀ (q : Nat) (hq : q < 10), ∃ v₂ : BitVec 64,
      loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) = some v₂ ∧
      (∀ j < 8,
        m₂.get? ((ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) + BitVec.ofNat 64 j) =
          (Int.toBytes 8 v₂.toInt)[j]?) ∧
      ValRel (mkBvRelocCfg mc) ρ₁ ρ₂ (RKind.ofCellKind ((bvHdrDesc mc).slotKind q)) i64
        (hdr₁.u64s[q]'(by simp [BVHdrState.u64s]; omega)) v₂ := by
    intro q hq
    have hget2 : ∀ j < 8,
        (m₂.get? ((ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) + BitVec.ofNat 64 j)).isSome := by
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm2_bytes (8 * q + j) (by omega)
    obtain ⟨v₂, hl₂, hbytes₂⟩ := loadVal64_of_bytes_get? hget2
    have hq_len : q < hdr₁.u64s.length := by simp [BVHdrState.u64s]; exact hq
    have hl₁ : loadVal m₁ i64 (ρ₁.base 1 + BitVec.ofNat 64 (8 * q)) = some hdr₁.u64s[q] :=
      loadVal_array64 (xs := hdr₁.u64s) hq_len hm1_u64
    have hsk : (bvHdrDesc mc).slotKind q ≠ .scal := by
      rcases hmc with rfl | rfl <;>
        rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨
            q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact by decide
    exact ⟨v₂, hl₂, hbytes₂,
      hm.ptrSlots 1 (by rw [hN]; omega) (bvHdrDesc mc) rfl q hsk _ v₂ hl₁ hl₂⟩
  have hslot : ∀ q (hq : q < 10),
      ∃ v₂ : BitVec 64,
        loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) = some v₂ ∧
        (∀ j < 8,
          m₂.get? ((ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) + BitVec.ofNat 64 j) =
            (Int.toBytes 8 v₂.toInt)[j]?) ∧
        v₂ = hdr₂.u64s[q]'(by simp [BVHdrState.u64s]; omega) := fun q hq => by
    obtain ⟨v₂, hl₂, hbytes₂, hrel⟩ := hload2 q hq
    refine ⟨v₂, hl₂, hbytes₂, ?_⟩
    have hfit1_0 := hvp.valid₁.fits 0 (by rw [hN]; omega)
    have hfit1_2 := hvp.valid₁.fits 2 (by rw [hN]; omega)
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨
        q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel, PtrBndRel,
        BVHdrState.u64s, List.getElem_cons_zero] at hrel ⊢
      rcases hrel with ⟨_, _, o, _, _, ho1, ho2⟩
      have hd : hdr₁.work_base + δ₁ = v₂ := by
        rw [ho1, bv64_add_right_comm, show (δ₁ : BitVec 64) = ρ₁.delta ρ₂ 1 from rfl,
          Placement.base_add_delta, ← ho2]
      simpa [hdr₂, relocateBVHdr] using hd.symm
    · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel, PtrBndRel,
        BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at hrel ⊢
      rcases hrel with ⟨_, _, o, _, _, ho1, ho2⟩
      have hd : hdr₁.work_end + δ₂ = v₂ := by
        rw [ho1, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
          Placement.base_add_delta, ← ho2]
      simpa [hdr₂, relocateBVHdr] using hd.symm
    · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel, PtrBndRel,
        BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at hrel ⊢
      rcases hrel with ⟨_, _, o, _, _, ho1, ho2⟩
      have hd : hdr₁.prog_ptr + δ₀ = v₂ := by
        rw [ho1, bv64_add_right_comm, show (δ₀ : BitVec 64) = ρ₁.delta ρ₂ 0 from rfl,
          Placement.base_add_delta, ← ho2]
      simpa [hdr₂, relocateBVHdr] using hd.symm
    · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel, PtrBndRel,
        BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at hrel ⊢
      rcases hrel with ⟨_, _, o, _, _, ho1, ho2⟩
      have hd : hdr₁.aig_ptr + δ₂ = v₂ := by
        rw [ho1, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
          Placement.base_add_delta, ← ho2]
      simpa [hdr₂, relocateBVHdr] using hd.symm
    · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel, PtrBndRel,
        BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at hrel ⊢
      rcases hrel with ⟨_, _, o, _, _, ho1, ho2⟩
      have hd : hdr₁.ht_ptr + δ₂ = v₂ := by
        rw [ho1, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
          Placement.base_add_delta, ← ho2]
      simpa [hdr₂, relocateBVHdr] using hd.symm
    · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel, PtrBndRel,
        BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at hrel ⊢
      rcases hrel with ⟨_, _, o, _, _, ho1, ho2⟩
      have hd : hdr₁.atom_base_ptr + δ₂ = v₂ := by
        rw [ho1, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
          Placement.base_add_delta, ← ho2]
      simpa [hdr₂, relocateBVHdr] using hd.symm
    · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel, PtrBndRel,
        BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at hrel ⊢
      rcases hrel with ⟨_, _, o, _, _, ho1, ho2⟩
      have hd : hdr₁.slice_off_ptr + δ₂ = v₂ := by
        rw [ho1, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
          Placement.base_add_delta, ← ho2]
      simpa [hdr₂, relocateBVHdr] using hd.symm
    · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel, PtrBndRel,
        BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at hrel ⊢
      rcases hrel with ⟨_, _, o, _, _, ho1, ho2⟩
      have hd : hdr₁.lits_ptr + δ₂ = v₂ := by
        rw [ho1, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
          Placement.base_add_delta, ← ho2]
      simpa [hdr₂, relocateBVHdr] using hd.symm
    · rcases hmc with rfl | rfl
      · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
          BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at hrel ⊢
        rcases hrel with ⟨_, ⟨h0, h02⟩ | ⟨o, ho, ho1, ho2⟩⟩
        · simp [hdr₂, relocateBVHdr, h0, h02]
        · have hne : hdr₁.marks_ptr ≠ 0#64 := by
            have ho' : o ≤ ρ₁.size 2 := by simpa using ho
            rw [ho1]; exact hvp.valid₁.add_ofNat_ne_zero (r := 2) hr2
              (Nat.le_trans ho' (Nat.le_add_right _ _))
          have h2 : hdr₁.marks_ptr + δ₂ = v₂ := by
            rw [ho1, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
              Placement.base_add_delta, ← ho2]
          simpa [hdr₂, relocateBVHdr, beq_false_of_ne hne] using h2.symm
      · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
          PtrBndRel, BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at hrel ⊢
        rcases hrel with ⟨_, _, o, _, ho, ho1, ho2⟩
        have hne : hdr₁.marks_ptr ≠ 0#64 := by
          rw [ho1]; exact hvp.valid₁.add_ofNat_ne_zero (r := 2) hr2
            (Nat.le_trans ho (Nat.le_add_right _ _))
        have h2 : hdr₁.marks_ptr + δ₂ = v₂ := by
          rw [ho1, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
            Placement.base_add_delta, ← ho2]
        simpa [hdr₂, relocateBVHdr, beq_false_of_ne hne] using h2.symm
    · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
        BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at hrel ⊢
      rcases hrel with ⟨_, ⟨h0, h02⟩ | ⟨o, ho, ho1, ho2⟩⟩
      · simp [hdr₂, relocateBVHdr, h0, h02]
      · have hne : hdr₁.dimacs_start ≠ 0#64 := by
          have ho' : o ≤ ρ₁.size 2 := by simpa using ho
          rw [ho1]; exact hvp.valid₁.add_ofNat_ne_zero (r := 2) hr2
            (Nat.le_trans ho' (Nat.le_add_right _ _))
        have h2 : hdr₁.dimacs_start + δ₂ = v₂ := by
          rw [ho1, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
            Placement.base_add_delta, ← ho2]
        simpa [hdr₂, relocateBVHdr, beq_false_of_ne hne] using h2.symm
  have hptrs : BVHdrPtrsValid mc ρ₁ hdr₁ := by
    have hslot_rel : ∀ q (hq : q < 10),
        ValRel (mkBvRelocCfg mc) ρ₁ ρ₂ (RKind.ofCellKind ((bvHdrDesc mc).slotKind q)) i64
          (hdr₁.u64s[q]'(by simp [BVHdrState.u64s]; omega))
          (hdr₂.u64s[q]'(by simp [BVHdrState.u64s]; omega)) := fun q hq => by
      obtain ⟨v₂, hl₂, _, hv₂⟩ := hload2 q hq
      obtain ⟨v₂', hl₂', _, hv₂'⟩ := hslot q hq
      rw [hl₂', Option.some.injEq] at hl₂; subst hl₂; rw [← hv₂']; exact hv₂
    refine {
      wb := by
        have h0 := hslot_rel 0 (by decide)
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
          PtrBndRel, BVHdrState.u64s, List.getElem_cons_zero] at h0
        rcases h0 with ⟨_, _, o, _, ho, ho1, _⟩
        exact ⟨o, by simpa using ho, ho1⟩
      we := by
        have h1 := hslot_rel 1 (by decide)
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
          PtrBndRel, BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at h1
        rcases h1 with ⟨_, _, o, _, ho, ho1, _⟩
        exact ⟨o, by simpa using ho, ho1⟩
      pp := by
        have h2 := hslot_rel 2 (by decide)
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
          PtrBndRel, BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at h2
        rcases h2 with ⟨_, _, o, _, ho, ho1, _⟩
        exact ⟨o, by simpa using ho, ho1⟩
      aig := by
        have h3 := hslot_rel 3 (by decide)
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
          PtrBndRel, BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at h3
        rcases h3 with ⟨_, _, o, _, ho, ho1, _⟩
        exact ⟨o, by simpa using ho, ho1⟩
      ht := by
        have h4 := hslot_rel 4 (by decide)
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
          PtrBndRel, BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at h4
        rcases h4 with ⟨_, _, o, _, ho, ho1, _⟩
        exact ⟨o, by simpa using ho, ho1⟩
      ab := by
        have h5 := hslot_rel 5 (by decide)
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
          PtrBndRel, BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at h5
        rcases h5 with ⟨_, _, o, _, ho, ho1, _⟩
        exact ⟨o, by simpa using ho, ho1⟩
      so := by
        have h6 := hslot_rel 6 (by decide)
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
          PtrBndRel, BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at h6
        rcases h6 with ⟨_, _, o, _, ho, ho1, _⟩
        exact ⟨o, by simpa using ho, ho1⟩
      lp := by
        have h7 := hslot_rel 7 (by decide)
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
          PtrBndRel, BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at h7
        rcases h7 with ⟨_, _, o, _, ho, ho1, _⟩
        exact ⟨o, by simpa using ho, ho1⟩
      mp := by
        have h8 := hslot_rel 8 (by decide)
        rcases hmc with rfl | rfl
        · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
            BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at h8
          rcases h8 with ⟨_, ⟨h0, _⟩ | ⟨o, ho, ho1, _⟩⟩
          · exact Or.inl ⟨rfl, h0⟩
          · exact Or.inr ⟨o, by simpa using ho, ho1⟩
        · simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
            PtrBndRel, BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at h8
          rcases h8 with ⟨_, _, o, _, ho, ho1, _⟩
          exact Or.inr ⟨o, by simpa using ho, ho1⟩
      ds := by
        have h9 := hslot_rel 9 (by decide)
        simp only [StructDesc.slotKind, bvHdrDesc, bvHdrPtrCells, RKind.ofCellKind, ValRel,
          BVHdrState.u64s, List.getElem_cons_succ, List.getElem_cons_zero] at h9
        rcases h9 with ⟨_, ⟨h0, _⟩ | ⟨o, ho, ho1, _⟩⟩
        · exact Or.inl h0
        · exact Or.inr ⟨o, by simpa using ho, ho1⟩ }
  have hpart2 : regionPart ρ₂ 1 m₂ = (bvHdrBytes hdr₂).At (ρ₂.base 1) := by
    apply ExtHashMap.ext_getElem?; intro p
    rw [regionPart_getElem?]
    by_cases hp : (p - ρ₂.base 1).toNat < ρ₂.size 1
    · have hp128 : (p - ρ₂.base 1).toNat < 128 := by omega
      let off := (p - ρ₂.base 1).toNat
      have hp_eq : p = ρ₂.base 1 + BitVec.ofNat 64 off := by
        dsimp only [off]
        rw [show BitVec.ofNat 64 (p - ρ₂.base 1).toNat = p - ρ₂.base 1 from
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (p - ρ₂.base 1).isLt])]
        rw [BitVec.add_comm, bv64_sub_add_cancel]
      simp only [hp, ite_true]
      rw [hp_eq, ← get?_eq_getElem?, ← get?_eq_getElem?,
        get?_At_idx _ _ _ (by omega) (by rw [bvHdrBytes_length]; omega)]
      by_cases h80 : off < 80
      · have hq : off / 8 < 10 := by omega
        obtain ⟨v₂, _, hbytes₂, hv₂⟩ := hslot (off / 8) hq
        have hdiv : 8 * (off / 8) + off % 8 = off := Nat.div_add_mod off 8
        have hadd : ρ₂.base 1 + BitVec.ofNat 64 off =
            (ρ₂.base 1 + BitVec.ofNat 64 (8 * (off / 8))) + BitVec.ofNat 64 (off % 8) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, hdiv]
        rw [hadd, hbytes₂ (off % 8) (Nat.mod_lt _ (by decide)), hv₂,
          bvHdrBytes_getElem?_lt80 hdr₂ h80]
      · have hge80 : 80 ≤ off := by omega
        have hsc : (mkBvRelocCfg mc).isScalarByte 1 off = true := by
          simp only [RelocCfg.isScalarByte, mkBvRelocCfg, RelocCfg.struct?,
            RelocCfg.regionSpec, listGet?, Option.getD_some,
            StructDesc.isScalarByte, StructDesc.isScalarSlot]
          have h128' : off < (bvHdrDesc mc).size := by simp [bvHdrDesc]; exact hp128
          simp only [h128', ite_true, bvHdrDesc_slotKind_ge10 mc (off / 8) (by omega)]
          decide
        have hs := hm.scalarBytes 1 (by rw [hN]; omega) off (by omega) hsc
        rw [← hs]
        have hm1_in : regionPart ρ₁ 1 m₁ = (bvHdrBytes hdr₁).At (ρ₁.base 1) := hpart1
        have h1_get : m₁.get? (ρ₁.base 1 + BitVec.ofNat 64 off) =
            (regionPart ρ₁ 1 m₁).get? (ρ₁.base 1 + BitVec.ofNat 64 off) := by
          have hlt1 : ((ρ₁.base 1 + BitVec.ofNat 64 off) - ρ₁.base 1).toNat < ρ₁.size 1 := by
            rw [bv64_add_sub_cancel_left, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]; omega
          rw [get?_eq_getElem?, get?_eq_getElem?, regionPart_getElem?]
          simp only [hlt1, ite_true]
        rw [h1_get, hm1_in,
          get?_At_idx _ _ _ (by omega) (by rw [bvHdrBytes_length]; omega),
          bvHdrBytes_getElem?_ge80 hdr₁ hge80 hp128,
          bvHdrBytes_getElem?_ge80 hdr₂ hge80 hp128,
          relocateBVHdr_u32s]
    · simp only [hp, ite_false]
      symm
      rw [getElem?_eq_none]
      intro hmem
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hmem
      rw [bvHdrBytes_length] at hi
      apply hp
      rw [bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨hptrs, ?_, hpart1⟩
  rw [bvHdrMem_iff_bytes]
  exact hpart2.symm

theorem memRel_3region_transfer {mc : CellKind} (hmc : mc = .optPtr 2 true ∨ mc = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair (mkBvRelocCfg mc) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : MemRel (mkBvRelocCfg mc) ρ₁ ρ₂ m₁ m₂)
    {hdr₁ : BVHdrState} {P₁ P₂ D₁ D₂ : Mem 64 → Prop}
    (hP1_dom : ∀ mP, P₁ mP → ∀ p ∈ mP, inRegion ρ₁ 0 p)
    (hD1_dom : ∀ mD, D₁ mD → ∀ p ∈ mD, inRegion ρ₁ 2 p)
    (hP_sh : ∀ a₁ a₂, MemShift (ρ₁.delta ρ₂ 0) a₁ a₂ → P₁ a₁ → P₂ a₂)
    (hD_sh : ∀ b₁ b₂, MemShift (ρ₁.delta ρ₂ 2) b₁ b₂ → D₁ b₁ → D₂ b₂)
    (hm1 : (P₁ ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ D₁) m₁) :
    (P₂ ⋆
      bvHdrMem (ρ₂.base 1) (relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ⋆
      D₂) m₂ := by
  have hN : (mkBvRelocCfg mc).numRegions = 3 := rfl
  have hsz2 : ρ₂.size 1 = 128 := by rw [← hvp.sameSize 1 (by rw [hN]; omega), hsz1]
  have hsp1 := regionPart_3way_eq hvp.valid₁ hN hP1_dom
    (fun _ h p hp => bvHdrMem_subset_inRegion (by omega) h p hp) hD1_dom hm1
  obtain ⟨hP1, hH1, hD1, hm1_u, _, _⟩ := hsp1
  have hm1_sep : (bvHdrMem (ρ₁.base 1) hdr₁ ⋆ (P₁ ⋆ D₁)) m₁ := by framecalc using hm1
  obtain ⟨_, hH2, _⟩ := memRel_bvHdr_extract hmc hvp hsz1 hm hm1_sep
  have hsp2 := mem_inRegion_of_inDom hvp.valid₂ hN hm.dom₂
  obtain ⟨hm2_u, hd2_012, hd2_12, _⟩ := hsp2
  have hsh0 := memRel_regionPart_shift hvp hm (Or.inl rfl)
  have hsh2 := memRel_regionPart_shift hvp hm (Or.inr rfl)
  have hP2 := hP_sh _ _ hsh0 hP1
  have hD2 := hD_sh _ _ hsh2 hD1
  have hres : (P₂ ⋆ (bvHdrMem (ρ₂.base 1)
      (relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ⋆ D₂)) m₂ :=
    sep_iff.mpr ⟨regionPart ρ₂ 0 m₂, regionPart ρ₂ 1 m₂ ∪ regionPart ρ₂ 2 m₂,
      hm2_u.symm, hd2_012, hP2,
      sep_iff.mpr ⟨regionPart ρ₂ 1 m₂, regionPart ρ₂ 2 m₂, rfl, hd2_12, hH2, hD2⟩⟩
  framecalc using hres

theorem memRel_bvHdr_replace {mc₁ mc₂ : CellKind}
    (_hmc1 : mc₁ = .optPtr 2 true ∨ mc₁ = .ptr 2 true)
    (hmc2 : mc₂ = .optPtr 2 true ∨ mc₂ = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair (mkBvRelocCfg mc₁) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ m₁' m₂' : Mem 64} (hm : MemRel (mkBvRelocCfg mc₁) ρ₁ ρ₂ m₁ m₂)
    {hdr₁ hdr₁' : BVHdrState}
    (hptrs : BVHdrPtrsValid mc₂ ρ₁ hdr₁')
    (_hm1 : (bvHdrMem (ρ₁.base 1) hdr₁ ⋆
      (Eq (regionPart ρ₁ 0 m₁) ⋆ Eq (regionPart ρ₁ 2 m₁))) m₁)
    (hm1' : (Eq (regionPart ρ₁ 0 m₁) ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆
      Eq (regionPart ρ₁ 2 m₁)) m₁')
    (hm2' : (Eq (regionPart ρ₂ 0 m₂) ⋆
      bvHdrMem (ρ₂.base 1) (relocateBVHdr hdr₁' (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ⋆
      Eq (regionPart ρ₂ 2 m₂)) m₂') :
    MemRel (mkBvRelocCfg mc₂) ρ₁ ρ₂ m₁' m₂' := by
  have hN1 : (mkBvRelocCfg mc₁).numRegions = 3 := rfl
  have hvp2 : ValidPair (mkBvRelocCfg mc₂) ρ₁ ρ₂ := by
    have hv : ∀ ρ, ValidPlacement (mkBvRelocCfg mc₁) ρ → ValidPlacement (mkBvRelocCfg mc₂) ρ :=
      fun ρ hV => {
        nonnull := hV.nonnull
        alignBound := fun r hr => by
          match r with | 0 | 1 | 2 => simp [mkBvRelocCfg, RelocCfg.alignLog2, RelocCfg.regionSpec,
            listGet?]
        aligned := fun r hr => by
          have ha := hV.aligned r hr
          match r with
          | 0 => simp [mkBvRelocCfg, RelocCfg.alignLog2, RelocCfg.regionSpec, listGet?] at ha ⊢
          | 1 | 2 =>
            simp [mkBvRelocCfg, RelocCfg.alignLog2, RelocCfg.regionSpec, listGet?] at ha ⊢
            exact ha
        structSize := fun r hr sd hsd => by
          match r with
          | 0 | 2 => simp [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
          | 1 =>
            have h1 := hV.structSize 1 hr _ rfl
            simp [mkBvRelocCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
            subst hsd; simpa [bvHdrDesc] using h1
        fits := hV.fits
        totalSize := by
          simpa [totalRegionSize, mkBvRelocCfg, RelocCfg.numRegions] using hV.totalSize
        disjoint := hV.disjoint }
    exact ⟨hv ρ₁ hvp.valid₁, hv ρ₂ hvp.valid₂, hvp.sameSize⟩
  have hsp1 := mem_inRegion_of_inDom hvp.valid₁ hN1 hm.dom₁
  have hsp2 := mem_inRegion_of_inDom hvp.valid₂ hN1 hm.dom₂
  have hsh0 := memRel_regionPart_shift hvp hm (Or.inl rfl)
  have hsh2 := memRel_regionPart_shift hvp hm (Or.inr rfl)
  exact memRel_mk_3region hmc2 hvp2 hsz1
    (fun p hp => hsp1.2.2.2 0 (by decide) p hp)
    (fun p hp => hsp2.2.2.2 0 (by decide) p hp)
    (fun p hp => hsp1.2.2.2 2 (by decide) p hp)
    (fun p hp => hsp2.2.2.2 2 (by decide) p hp)
    hsh0 hsh2 hptrs hm1' hm2'

theorem memRel_bvBlast_transfer {mc : CellKind} (hmc : mc = .optPtr 2 true ∨ mc = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair (mkBvRelocCfg mc) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : MemRel (mkBvRelocCfg mc) ρ₁ ρ₂ m₁ m₂)
    {cfg₁ : BVWorkspaceCfg} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {hdr₁ : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)} {k : Nat}
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hc1_wb : cfg₁.work_base + 128#64 = ρ₁.base 2) (hc1_av : 128 ≤ cfg₁.avail)
    (hc1_le : cfg₁.avail - 128 ≤ ρ₁.size 2)
    (hinv1 : BlastEvalInvGen false cfg₁ (ρ₁.base 0) progBytes vars cwords nodes prog hdr₁ g
      ab so aw ht lp k)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆
      bvBlastMemAt (ρ₁.base 1) cfg₁ hdr₁ ab so aw ht lp) m₁) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
    let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
    BlastEvalInvGen false cfg₂ (ρ₂.base 0) progBytes vars cwords nodes prog hdr₂ g
      ab so aw ht lp k ∧
    (bytes (ρ₂.base 0) progBytes ⋆ bvBlastMemAt (ρ₂.base 1) cfg₂ hdr₂ ab so aw ht lp) m₂ := by
  intro δ₀ δ₁ δ₂ cfg₂ hdr₂
  have hN : (mkBvRelocCfg mc).numRegions = 3 := rfl
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 (by rw [hN]; omega)).symm
  have hok1 := hinv1.ws_ok
  have htot := hok1.total_eq
  have hfit1_2 := hvp.valid₁.fits 2 (by rw [hN]; omega)
  have hfit2_2 := hvp.valid₂.fits 2 (by rw [hN]; omega)
  have hc2_wb : cfg₂.work_base + 128#64 = ρ₂.base 2 := by
    dsimp only [cfg₂, relocateBVWorkspaceCfg]
    rw [bv64_add_right_comm, hc1_wb, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
      Placement.base_add_delta]
  have hc2_wb_nat : (cfg₂.work_base + 128#64).toNat = (ρ₂.base 2).toNat :=
    congrArg BitVec.toNat hc2_wb
  have hok2 : BVWorkspaceOkGen false cfg₂ hdr₂ ab so aw ht lp := {
    fit := ⟨hc1_av, by
      rw [show (cfg₂.work_base + 128).toNat = (cfg₂.work_base + 128#64).toNat from rfl, hc2_wb_nat]
      dsimp only [cfg₂, relocateBVWorkspaceCfg]
      omega⟩
    hdr_wb := trivial
    hdr_we := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_we, bv64_add_right_comm]
    hdr_ab := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_ab, bv64_add_right_comm]
    hdr_so := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_so, bv64_add_right_comm]
    hdr_aig := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_aig]
    hdr_ht := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_ht]
    hdr_lits := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_lits]
    hdr_nv := hok1.hdr_nv
    hdr_nn := hok1.hdr_nn
    hdr_acap := hok1.hdr_acap
    hdr_htmask := hok1.hdr_htmask
    hdr_lcap := hok1.hdr_lcap
    atom_align := hok1.atom_align
    slice_align := hok1.slice_align
    aig_ptr_eq := by
      dsimp only [cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.aig_ptr_eq, bv64_add_right_comm]
    ht_ptr_eq := by
      dsimp only [cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.ht_ptr_eq, bv64_add_right_comm]
    lits_ptr_eq := by
      dsimp only [cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.lits_ptr_eq, bv64_add_right_comm]
    lits_fit := hok1.lits_fit
    total_eq := htot
    nv_lt := hok1.nv_lt
    nn_lt := hok1.nn_lt
    acap_lt := hok1.acap_lt
    ht_pos := hok1.ht_pos
    ht_lt := hok1.ht_lt
    ht_mask_lt := hok1.ht_mask_lt
    lcap_lt := hok1.lcap_lt
    ab_len := hok1.ab_len
    so_len := hok1.so_len
    aig_len_eq := hok1.aig_len_eq
    ht_len := hok1.ht_len
    lits_len := hok1.lits_len }
  have hfit2_0 := hvp.valid₂.fits 0 (by rw [hN]; omega)
  have hsz0 : ρ₂.size 0 = ρ₁.size 0 := (hvp.sameSize 0 (by rw [hN]; omega)).symm
  have hinv2 : BlastEvalInvGen false cfg₂ (ρ₂.base 0) progBytes vars cwords nodes prog hdr₂ g
      ab so aw ht lp k := {
    ws_ok := hok2
    parsed := hinv1.parsed
    prog_ptr_eq := by
      dsimp only [hdr₂, relocateBVHdr]
      rw [hinv1.prog_ptr_eq, show (δ₀ : BitVec 64) = ρ₁.delta ρ₂ 0 from rfl,
        Placement.base_add_delta]
    prog_fit := by omega
    nv_eq := hinv1.nv_eq
    nn_eq := hinv1.nn_eq
    nc_eq := hinv1.nc_eq
    root_eq := hinv1.root_eq
    lits_le_cap := hinv1.lits_le_cap
    aig_inv := {
      wf := hinv1.aig_inv.wf
      num_atoms_eq := hinv1.aig_inv.num_atoms_eq
      aig_len_eq := hinv1.aig_inv.aig_len_eq
      aig_len_le_cap := hinv1.aig_inv.aig_len_le_cap
      aig_cap_eq := hinv1.aig_inv.aig_cap_eq
      aig_cap_lt := hinv1.aig_inv.aig_cap_lt
      gates_bound := hinv1.aig_inv.gates_bound
      words_match := hinv1.aig_inv.words_match
      ht_len := hinv1.aig_inv.ht_len
      ht_mask_lt := hinv1.aig_inv.ht_mask_lt
      ht_pos := hinv1.aig_inv.ht_pos
      ht_bound := hinv1.aig_inv.ht_bound }
    atoms_eq := hinv1.atoms_eq
    atom_bases_eq := hinv1.atom_bases_eq
    k_le := hinv1.k_le
    prefix_ok := hinv1.prefix_ok }
  refine ⟨hinv2, ?_⟩
  let D : BVWorkspaceCfg → Mem 64 → Prop := fun c =>
    array (t := i32) (c.work_base + 128) ab ⋆
    (region (c.work_base + BitVec.ofNat 64 (128 + 4 * c.n_vars)) (c.atom_bytes - 4 * c.n_vars) ⋆
    (array (t := i32) (c.work_base + BitVec.ofNat 64 (128 + c.atom_bytes)) so ⋆
    (region (c.work_base + BitVec.ofNat 64 (128 + c.atom_bytes + 4 * c.n_nodes))
      (c.slice_bytes - 4 * c.n_nodes) ⋆
    (array64 c.aig_ptr aw ⋆
    (array (t := i32) c.ht_ptr ht ⋆
    (array (t := i32) c.lits_ptr lp ⋆
    region (c.lits_ptr + BitVec.ofNat 64 (4 * c.lits_cap)) (c.lits_bytes - 4 * c.lits_cap)))))))
  have hm1_d : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ D cfg₁) m₁ := by
    unfold bvBlastMemAt at hm1; dsimp only [D]; framecalc using hm1
  have htr : (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂ ⋆ D cfg₂) m₂ := by
    have hbytes32 : i32.bytes = 4 := rfl
    have hfit1_2_64 : ρ₁.size 2 ≤ 2 ^ 64 := by omega
    have hfit1_0 := hvp.valid₁.fits 0 (by rw [hN]; omega)
    have hfit1_0_64 : progBytes.length ≤ 2 ^ 64 := by omega
    have hD_dom : ∀ mD, D cfg₁ mD → ∀ p ∈ mD, inRegion ρ₁ 2 p := by
      intro mD hmD
      have hwb1 : cfg₁.work_base + BitVec.ofNat 64 (128 + 4 * cfg₁.n_vars) =
          ρ₁.base 2 + BitVec.ofNat 64 (4 * cfg₁.n_vars) := by
        rw [← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hwb2 : cfg₁.work_base + BitVec.ofNat 64 (128 + cfg₁.atom_bytes) =
          ρ₁.base 2 + BitVec.ofNat 64 cfg₁.atom_bytes := by
        rw [← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hwb3 : cfg₁.work_base + BitVec.ofNat 64 (128 + cfg₁.atom_bytes + 4 * cfg₁.n_nodes) =
          ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + 4 * cfg₁.n_nodes) := by
        rw [← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      have hwb4 : cfg₁.aig_ptr =
          ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + cfg₁.slice_bytes) := by
        rw [hok1.aig_ptr_eq, ← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      have hwb5 : cfg₁.ht_ptr =
          ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap) := by
        rw [hok1.ht_ptr_eq, hwb4, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hwb6 : cfg₁.lits_ptr = ρ₁.base 2 + BitVec.ofNat 64
          (cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots) := by
        rw [hok1.lits_ptr_eq, hwb5, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hwb7 : cfg₁.lits_ptr + BitVec.ofNat 64 (4 * cfg₁.lits_cap) = ρ₁.base 2 + BitVec.ofNat 64
          (cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots +
            4 * cfg₁.lits_cap) := by
        rw [hwb6, BitVec.add_assoc, ← BitVec.ofNat_add]
      have ha_aa := hok1.atom_align
      have hs_aa := hok1.slice_align
      have hl_aa := hok1.lits_fit
      have hab_l := hok1.ab_len
      have hso_l := hok1.so_len
      have haw_l := hok1.aig_len_eq
      have hht_l := hok1.ht_len
      have hlp_l := hok1.lits_len
      dsimp only [D] at hmD
      simp only [sep_iff] at hmD
      rcases hmD with ⟨m_ab, m_rest1, rfl, _, hm_ab, m_ap, m_rest2, rfl, _, hm_ap,
        m_so, m_rest3, rfl, _, hm_so, m_sp, m_rest4, rfl, _, hm_sp,
        m_aw, m_rest5, rfl, _, hm_aw, m_ht, m_rest6, rfl, _, hm_ht,
        m_lp, m_lpad, rfl, _, hm_lp, hm_lpad⟩
      intro p hp
      simp only [union_eq, mem_union_iff] at hp
      rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
      · exact array_subset_inRegion (t := i32) ⟨0, by rw [hbytes32, hab_l]; omega, by simp [hc1_wb]⟩
          (by rw [hbytes32, hab_l]; omega) hm_ab p hp
      · exact region_subset_inRegion ⟨4 * cfg₁.n_vars, by omega, hwb1⟩ hm_ap p hp
      · exact array_subset_inRegion (t := i32)
          ⟨cfg₁.atom_bytes, by rw [hbytes32, hso_l]; omega, hwb2⟩
          (by rw [hbytes32, hso_l]; omega) hm_so p hp
      · exact region_subset_inRegion ⟨cfg₁.atom_bytes + 4 * cfg₁.n_nodes, by omega, hwb3⟩ hm_sp p hp
      · exact array64_subset_inRegion
          ⟨cfg₁.atom_bytes + cfg₁.slice_bytes, by rw [haw_l]; omega, hwb4⟩
          (by rw [haw_l]; omega) hm_aw p hp
      · exact array_subset_inRegion (t := i32)
          ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap,
            by rw [hbytes32, hht_l]; omega, hwb5⟩
          (by rw [hbytes32, hht_l]; omega) hm_ht p hp
      · exact array_subset_inRegion (t := i32)
          ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots,
            by rw [hbytes32, hlp_l]; omega, hwb6⟩ (by rw [hbytes32, hlp_l]; omega) hm_lp p hp
      · exact region_subset_inRegion
          ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots +
            4 * cfg₁.lits_cap, by omega, hwb7⟩ hm_lpad p hp
    have hD_sh : ∀ b₁ b₂, MemShift δ₂ b₁ b₂ → D cfg₁ b₁ → D cfg₂ b₂ := fun b₁ b₂ hsh hb1 => by
      dsimp only [D] at hb1 ⊢
      have haa := hok1.atom_align; have hsa := hok1.slice_align; have hla := hok1.lits_fit
      have hab_l := hok1.ab_len; have hso_l := hok1.so_len; have haw_l := hok1.aig_len_eq
      have hht_l := hok1.ht_len; have hlp_l := hok1.lits_len
      have hd1 := MemShift.sep hsh
        (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hab_l]; omega))
        (fun _ _ h => MemShift.sep h
          (fun _ _ h => h.region (by omega))
          (fun _ _ h => MemShift.sep h
            (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hso_l]; omega))
            (fun _ _ h => MemShift.sep h
              (fun _ _ h => h.region (by omega))
              (fun _ _ h => MemShift.sep h
                (fun _ _ h => h.array64 (by rw [haw_l]; omega))
                (fun _ _ h => MemShift.sep h
                  (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hht_l]; omega))
                  (fun _ _ h => MemShift.sep h
                    (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hlp_l]; omega))
                    (fun _ _ h => h.region (by omega)))))))) hb1
      simpa only [cfg₂, relocateBVWorkspaceCfg, bv64_add_right_comm] using hd1
    exact memRel_3region_transfer hmc hvp hsz1 hm
      (fun _ h p hp => bytes_subset_inRegion ⟨0, by simpa using hp_len, by simp⟩ h p hp)
      hD_dom
      (fun _ _ h hb => by
        simpa [Placement.base_add_delta] using h.bytes_shift hfit1_0_64 hb)
      hD_sh hm1_d
  unfold bvBlastMemAt; dsimp only [D] at htr; framecalc using htr

theorem memRel_bvCoiBytes_transfer {mc : CellKind} (hmc : mc = .optPtr 2 true ∨ mc = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair (mkBvRelocCfg mc) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : MemRel (mkBvRelocCfg mc) ρ₁ ρ₂ m₁ m₂)
    {progBytes preBs marks tailBs : List UInt8} {aigUsed : List (BitVec 64)}
    {aigPtr₁ marksPtr₁ : BitVec 64} {hdr₁ : BVHdrState}
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hpre_len : preBs.length = aigPtr₁.toNat - (ρ₁.base 2).toNat)
    (haig_ge : (ρ₁.base 2).toNat ≤ aigPtr₁.toNat)
    (hmptr : marksPtr₁ = aigPtr₁ + BitVec.ofNat 64 (8 * aigUsed.length))
    (htail_len : tailBs.length = (ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length))
    (haig_end : aigPtr₁.toNat + 8 * aigUsed.length + marks.length ≤ (ρ₁.base 2).toNat + ρ₁.size 2)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆
      bytes (ρ₁.base 2) preBs ⋆ array64 aigPtr₁ aigUsed ⋆
      bytes marksPtr₁ marks ⋆ bytes (marksPtr₁ + BitVec.ofNat 64 marks.length) tailBs) m₁) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
    (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂ ⋆
      bytes (ρ₂.base 2) preBs ⋆ array64 (aigPtr₁ + δ₂) aigUsed ⋆
      bytes (marksPtr₁ + δ₂) marks ⋆
      bytes ((marksPtr₁ + δ₂) + BitVec.ofNat 64 marks.length) tailBs) m₂ := by
  intro δ₀ δ₁ δ₂ hdr₂
  have hN : (mkBvRelocCfg mc).numRegions = 3 := rfl
  have hr2 : 2 < (mkBvRelocCfg mc).numRegions := by rw [hN]; decide
  have hfit1_2 := hvp.valid₁.fits 2 hr2
  have hfit1_0 := hvp.valid₁.fits 0 (by rw [hN]; omega)
  have hfit2_0 := hvp.valid₂.fits 0 (by rw [hN]; omega)
  have hsz0 : ρ₂.size 0 = ρ₁.size 0 := (hvp.sameSize 0 (by rw [hN]; omega)).symm
  have hlen_p64 : progBytes.length ≤ 2 ^ 64 := by omega
  let oA := aigPtr₁.toNat - (ρ₁.base 2).toNat
  have haig1_eq : aigPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oA := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  let oM := oA + 8 * aigUsed.length
  have hmptr1_eq : marksPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oM := by
    rw [hmptr, haig1_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hoM_le : oM ≤ ρ₁.size 2 := by dsimp only [oM, oA]; omega
  have hmptr1_toNat : marksPtr₁.toNat = (ρ₁.base 2).toNat + oM := by
    rw [hmptr1_eq]
    exact hvp.valid₁.add_ofNat_toNat (r := 2) hr2 (Nat.le_trans hoM_le (Nat.le_add_right _ _))
  let oT := oM + marks.length
  have htail1_eq : marksPtr₁ + BitVec.ofNat 64 marks.length = ρ₁.base 2 + BitVec.ofNat 64 oT := by
    rw [hmptr1_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpre64 : preBs.length ≤ 2 ^ 64 := by omega
  have haig64 : 8 * aigUsed.length ≤ 2 ^ 64 := by omega
  have hmks64 : marks.length ≤ 2 ^ 64 := by omega
  have htl64 : tailBs.length ≤ 2 ^ 64 := by omega
  let D : BitVec 64 → Mem 64 → Prop := fun off =>
    bytes (ρ₁.base 2 + off) preBs ⋆
    (array64 (aigPtr₁ + off) aigUsed ⋆
    (bytes (marksPtr₁ + off) marks ⋆
    bytes ((marksPtr₁ + off) + BitVec.ofNat 64 marks.length) tailBs))
  have hm1_d : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ D 0#64) m₁ := by
    dsimp only [D]; simp only [BitVec.add_zero]; framecalc using hm1
  have htr : (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂ ⋆ D δ₂) m₂ := by
    have hD_dom : ∀ mD, D 0#64 mD → ∀ p ∈ mD, inRegion ρ₁ 2 p := by
      intro mD hmD
      dsimp only [D] at hmD; simp only [BitVec.add_zero, sep_iff] at hmD
      rcases hmD with ⟨m_pre, m_r1, rfl, _, hm_pre, m_aig, m_r2, rfl, _, hm_aig,
        m_mk, m_tl, rfl, _, hm_mk, hm_tl⟩
      intro p hp
      simp only [union_eq, mem_union_iff] at hp
      rcases hp with hp | hp | hp | hp
      · exact bytes_subset_inRegion ⟨0, by rw [hpre_len]; omega, by simp⟩ hm_pre p hp
      · exact array64_subset_inRegion ⟨oA, by omega, haig1_eq⟩ haig64 hm_aig p hp
      · exact bytes_subset_inRegion ⟨oM, by omega, hmptr1_eq⟩ hm_mk p hp
      · exact bytes_subset_inRegion ⟨oT, by omega, htail1_eq⟩ hm_tl p hp
    have hD_sh : ∀ b₁ b₂, MemShift δ₂ b₁ b₂ → D 0#64 b₁ → D δ₂ b₂ := fun b₁ b₂ hsh hb1 => by
      dsimp only [D] at hb1 ⊢; simp only [BitVec.add_zero] at hb1
      have hd1 := MemShift.sep hsh
        (fun _ _ h => h.bytes_shift hpre64)
        (fun _ _ h => MemShift.sep h
          (fun _ _ h => h.array64 haig64)
          (fun _ _ h => MemShift.sep h
            (fun _ _ h => h.bytes_shift hmks64)
            (fun _ _ h => h.bytes_shift htl64))) hb1
      simpa only [bv64_add_right_comm] using hd1
    exact memRel_3region_transfer hmc hvp hsz1 hm
      (fun _ h p hp => bytes_subset_inRegion ⟨0, by simpa using hp_len, by simp⟩ h p hp)
      hD_dom
      (fun _ _ h hb => by
        simpa [Placement.base_add_delta] using h.bytes_shift hlen_p64 hb)
      hD_sh hm1_d
  dsimp only [D] at htr
  rw [show ρ₁.base 2 + δ₂ = ρ₂.base 2 from by
    rw [show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl, Placement.base_add_delta]] at htr
  framecalc using htr

theorem memRel_bvCoi_transfer {mc : CellKind} (hmc : mc = .optPtr 2 true ∨ mc = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair (mkBvRelocCfg mc) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : MemRel (mkBvRelocCfg mc) ρ₁ ρ₂ m₁ m₂)
    {progBytes marks : List UInt8} {aigUsed : List (BitVec 64)}
    {aigPtr₁ marksPtr₁ : BitVec 64} {hdr₁ : BVHdrState}
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (haig_ge : (ρ₁.base 2).toNat ≤ aigPtr₁.toNat)
    (hmptr : marksPtr₁ = aigPtr₁ + BitVec.ofNat 64 (8 * aigUsed.length))
    (haig_end : aigPtr₁.toNat + 8 * aigUsed.length + marks.length ≤ (ρ₁.base 2).toNat + ρ₁.size 2)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆
      bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) aigPtr₁ marksPtr₁ (ρ₁.size 2)
        hdr₁ aigUsed marks) m₁) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
    (bytes (ρ₂.base 0) progBytes ⋆
      bvCoiMemDataAt (ρ₂.base 1) (ρ₂.base 2) (aigPtr₁ + δ₂) (marksPtr₁ + δ₂) (ρ₂.size 2)
        hdr₂ aigUsed marks) m₂ := by
  intro δ₀ δ₁ δ₂ hdr₂
  unfold bvCoiMemDataAt at hm1 ⊢
  have hN : (mkBvRelocCfg mc).numRegions = 3 := rfl
  have hr2 : 2 < (mkBvRelocCfg mc).numRegions := by rw [hN]; decide
  have hfit1_2 := hvp.valid₁.fits 2 hr2
  have hfit2_2 := hvp.valid₂.fits 2 hr2
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 hr2).symm
  have hm1_sep : (bytes (ρ₁.base 0) progBytes ⋆
      (region (ρ₁.base 2) (aigPtr₁.toNat - (ρ₁.base 2).toNat) ⋆
        (bvHdrMem (ρ₁.base 1) hdr₁ ⋆ array64 aigPtr₁ aigUsed ⋆ bytes marksPtr₁ marks ⋆
          region (marksPtr₁ + BitVec.ofNat 64 marks.length)
            ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length))))) m₁ := by
    framecalc using hm1
  have hm1_r1 : (region (ρ₁.base 2) (aigPtr₁.toNat - (ρ₁.base 2).toNat) ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ array64 aigPtr₁ aigUsed ⋆
        bytes marksPtr₁ marks ⋆
        region (marksPtr₁ + BitVec.ofNat 64 marks.length)
          ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length)))) m₁ := by
    framecalc using hm1_sep
  obtain ⟨preBs, hpre_len, hm1_r2⟩ := region_sep_elim hm1_r1
  have hm1_r3 : (region (marksPtr₁ + BitVec.ofNat 64 marks.length)
        ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length)) ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ bytes (ρ₁.base 2) preBs ⋆
        array64 aigPtr₁ aigUsed ⋆ bytes marksPtr₁ marks)) m₁ := by
    framecalc using hm1_r2
  obtain ⟨tailBs, htail_len, hm1_r4⟩ := region_sep_elim hm1_r3
  have htr := memRel_bvCoiBytes_transfer hmc hvp hsz1 hm hp_len hpre_len haig_ge hmptr
    htail_len haig_end (by framecalc using hm1_r4)
  dsimp only at htr
  let oA := aigPtr₁.toNat - (ρ₁.base 2).toNat
  have hoA_le : oA ≤ ρ₁.size 2 := by dsimp only [oA]; omega
  have haig1_eq : aigPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oA := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have haig2_eq : aigPtr₁ + δ₂ = ρ₂.base 2 + BitVec.ofNat 64 oA := by
    rw [haig1_eq, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
      Placement.base_add_delta]
  have hlen1 : (aigPtr₁ + δ₂).toNat - (ρ₂.base 2).toNat = preBs.length := by
    rw [haig2_eq, hvp.valid₂.add_ofNat_toNat (r := 2) hr2
      (Nat.le_trans (hsz2 ▸ hoA_le) (Nat.le_add_right _ _))]
    omega
  have hlen2 : (ρ₂.base 2).toNat + ρ₂.size 2 - ((marksPtr₁ + δ₂).toNat + marks.length) =
      tailBs.length := by
    let oM := oA + 8 * aigUsed.length
    have hoM_le : oM ≤ ρ₁.size 2 := by dsimp only [oM, oA]; omega
    have hm1_eq : marksPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oM := by
      rw [hmptr, haig1_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hm2_eq : marksPtr₁ + δ₂ = ρ₂.base 2 + BitVec.ofNat 64 oM := by
      rw [hm1_eq, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
        Placement.base_add_delta]
    have hm1_nat : marksPtr₁.toNat = (ρ₁.base 2).toNat + oM := by
      rw [hm1_eq]
      exact hvp.valid₁.add_ofNat_toNat (r := 2) hr2 (Nat.le_trans hoM_le (Nat.le_add_right _ _))
    have hm2_nat : (marksPtr₁ + δ₂).toNat = (ρ₂.base 2).toNat + oM := by
      rw [hm2_eq]
      exact hvp.valid₂.add_ofNat_toNat (r := 2) hr2
        (Nat.le_trans (hsz2 ▸ hoM_le) (Nat.le_add_right _ _))
    rw [hm2_nat, hsz2, htail_len, hm1_nat]; omega
  have htr_re : (bytes (ρ₂.base 2) preBs ⋆
      (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂ ⋆
        array64 (aigPtr₁ + δ₂) aigUsed ⋆ bytes (marksPtr₁ + δ₂) marks ⋆
        bytes ((marksPtr₁ + δ₂) + BitVec.ofNat 64 marks.length) tailBs)) m₂ := by
    framecalc using htr
  have htr1 := sep_mono (P := bytes (ρ₂.base 2) preBs)
    (P' := region (ρ₂.base 2) ((aigPtr₁ + δ₂).toNat - (ρ₂.base 2).toNat))
    (fun _ h => hlen1 ▸ bytes_to_region h) htr_re
  have htr1_re : (bytes ((marksPtr₁ + δ₂) + BitVec.ofNat 64 marks.length) tailBs ⋆
      (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂ ⋆
        region (ρ₂.base 2) ((aigPtr₁ + δ₂).toNat - (ρ₂.base 2).toNat) ⋆
        array64 (aigPtr₁ + δ₂) aigUsed ⋆ bytes (marksPtr₁ + δ₂) marks)) m₂ := by
    framecalc using htr1
  have htr2 := sep_mono (P := bytes ((marksPtr₁ + δ₂) + BitVec.ofNat 64 marks.length) tailBs)
    (P' := region ((marksPtr₁ + δ₂) + BitVec.ofNat 64 marks.length)
      ((ρ₂.base 2).toNat + ρ₂.size 2 - ((marksPtr₁ + δ₂).toNat + marks.length)))
    (fun _ h => hlen2 ▸ bytes_to_region h) htr1_re
  framecalc using htr2

end

end LeanQbe.T.Examples.Bitblast.DetReloc
