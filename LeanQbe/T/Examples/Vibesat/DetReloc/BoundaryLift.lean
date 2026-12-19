/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.Placement
public import LeanQbe.T.Examples.Kissat.DetReloc.BoundaryHelpers
public import LeanQbe.T.Wasm.Contract
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# 5-Region <-> 3-Region `MemRel` Lifting & `WasmMemInv` Stripping (`Vibesat.DetReloc.BoundaryLift`)

Provides:
- `memRel_vibesat_lift012`: projects `MemRel vibesatRelocCfg` to `MemRel kissatRelocCfg` on regions
  `{0, 1, 2}` (`inDom012B`), invokes Kissat's existing strip lemmas (`memRel_m6Mem_strip`,
  `memRel_bytes_in_strip`, `memRel_dimacs_strip`, `memRel_fullHdr_strip`, `memRel_arrSet_strip`,
  `memRel_wmMem_false_strip`, `memRel_bytes_rdata_strip`), and re-attaches regions `{3, 4}`.
- `memRel_wasmMemInv_strip`: strips `WasmMemInv` (`cell64 vmCtx[0..2]` in region `4` + linear
  `region memBase memCap` in region `3` when `vmCtx ≠ 0#64`) under `MemRel vibesatRelocCfg`.

Zero `Kissat.Proof.*`, `Vibesat.Proofs.*`, `Amd64`, or `Arm64` imports (`module`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Det.BoundaryKit
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.DetReloc

private theorem lt3_lt5 {r : Nat} (hr : r < kissatRelocCfg.numRegions) :
    r < vibesatRelocCfg.numRegions :=
  Nat.lt_trans hr (by decide)

private theorem eq_0_1_2_of_lt3 {r : Nat} (hr : r < 3) : r = 0 ∨ r = 1 ∨ r = 2 := by
  match r with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr rfl)
  | n + 3 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 n) hr)

private theorem eq_0_1_2_3_4_of_lt5 {r : Nat} (hr : r < 5) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  match r with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr (.inl rfl))
  | 3 => exact .inr (.inr (.inr (.inl rfl)))
  | 4 => exact .inr (.inr (.inr (.inr rfl)))
  | n + 5 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 5 n) hr)

private theorem slot_byte_lt {q k sz : Nat} (hk : k < 8) (hbd : 8 * q + 8 ≤ sz) :
    8 * q + k < sz :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (8 * q)) hbd

private theorem lt3_of_mul8_add8_le24 {q : Nat} (h : 8 * q + 8 ≤ 24) : q < 3 := by
  match q with
  | 0 | 1 | 2 => decide
  | n + 3 =>
    have hge : 32 ≤ 8 * (n + 3) + 8 := by
      rw [Nat.mul_add, Nat.add_assoc]; exact Nat.le_add_left 32 (8 * n)
    exact False.elim (Nat.not_le_of_gt (by decide : 24 < 32) (Nat.le_trans hge h))

private theorem bv64_toNat_add_ofNat {b : BitVec 64} {n : Nat}
    (h : b.toNat + n < 2 ^ 64) : (b + BitVec.ofNat 64 n).toNat = b.toNat + n := by
  have hn : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h]

private theorem region_fit {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {r : RegionId} (hr : r < 5) : (ρ.base r).toNat + ρ.size r < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV.fits r hr)

private theorem vibesat_struct_lt3 {r : RegionId} (hr : r < 3) :
    vibesatRelocCfg.struct? r = kissatRelocCfg.struct? r := by
  rcases eq_0_1_2_of_lt3 hr with rfl | rfl | rfl <;> rfl

private theorem vibesat_isScalarByte_lt3 {r : RegionId} (hr : r < 3) (off : Nat) :
    vibesatRelocCfg.isScalarByte r off = kissatRelocCfg.isScalarByte r off := by
  rcases eq_0_1_2_of_lt3 hr with rfl | rfl | rfl <;> rfl

private theorem kissat_fieldRanges_absurd {r : RegionId} (hr : r < kissatRelocCfg.numRegions)
    {sd : StructDesc} (hsd : kissatRelocCfg.struct? r = some sd)
    {fr : FieldRange} (hfr : fr ∈ sd.fieldRanges) {P : Prop} : P := by
  rcases eq_0_1_2_of_lt3 hr with rfl | rfl | rfl
  · cases hsd
  · cases hsd; cases hfr
  · cases hsd

private theorem vibesat_fieldRanges_absurd {r : RegionId} (hr : r < vibesatRelocCfg.numRegions)
    {sd : StructDesc} (hsd : vibesatRelocCfg.struct? r = some sd)
    {fr : FieldRange} (hfr : fr ∈ sd.fieldRanges) {P : Prop} : P := by
  rcases eq_0_1_2_3_4_of_lt5 hr with rfl | rfl | rfl | rfl | rfl
  · cases hsd
  · cases hsd; cases hfr
  · cases hsd
  · cases hsd
  · cases hsd; cases hfr

private theorem get?_union_eq (ma mb : Mem 64) (p : BitVec 64) :
    (ma.union mb).get? p = (mb.get? p).or (ma.get? p) := by
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union]

private theorem get?_eq_none_of_not_mem {m : Mem 64} {p : BitVec 64} (h : p ∉ m) :
    m.get? p = none := by
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none h]

private theorem not_mem_of_disj {ma mb : Mem 64} (hdj : ma.inter mb = ∅)
    {p : BitVec 64} (ha : p ∈ ma) : p ∉ mb := fun hb =>
  eq_empty_iff_forall_not_mem.mp hdj p (by rw [inter_eq, mem_inter_iff]; exact ⟨ha, hb⟩)

private theorem mem_of_isSome_get? {m : Mem 64} {p : BitVec 64}
    (hp : (m.get? p).isSome = true) : p ∈ m := by
  rw [Std.ExtHashMap.mem_iff_isSome_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  exact hp

private theorem isSome_of_filter_isSome {m : Mem 64} {f : BitVec 64 → Bool} {p : BitVec 64}
    (hp : ((m.filter fun k _ => f k).get? p).isSome = true) :
    (m.get? p).isSome = true := by
  rw [get?_filter_eq] at hp
  cases hf : f p
  · rw [hf] at hp; cases hp
  · rw [hf] at hp; exact hp

private theorem get?_At_of_sep {bs : List UInt8} {base : BitVec 64} {Q : Mem 64 → Prop}
    {m : Mem 64} (hsep : (Eq (bs.At base) ⋆ Q) m) (hfit : bs.length ≤ 2 ^ 64)
    {i : Nat} (hi : i < bs.length) :
    m.get? (base + BitVec.ofNat 64 i) = some bs[i] := by
  rcases sep_iff.mp hsep with ⟨_, rf, hu, hdj, hm, _⟩
  subst hm
  have hnot : base + BitVec.ofNat 64 i ∉ rf :=
    not_mem_of_disj hdj ((mem_At_iff bs base _).mpr ⟨i, hi, rfl⟩)
  rw [← hu, get?_union_eq, get?_eq_none_of_not_mem hnot, Option.none_or,
    get?_At_idx bs base i (Nat.lt_of_lt_of_le hi hfit) hfit, List.getElem?_eq_getElem hi]

private theorem cell64_add0_eq (a v : BitVec 64) :
    cell64 (a + BitVec.ofNat 64 0) v = cell64 a v := by
  change cell64 (a + 0#64) v = cell64 a v; rw [BitVec.add_zero]

private theorem at_add0_eq (bs : List UInt8) (a : BitVec 64) :
    bs.At (a + BitVec.ofNat 64 0) = bs.At a := by
  change bs.At (a + 0#64) = bs.At a; rw [BitVec.add_zero]

private theorem sep_assoc5_l {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : ((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m := by
  rw [sep_assoc, sep_assoc, sep_assoc] at h; exact h

private theorem sep_assoc5_r {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : ((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) m := by
  rw [sep_assoc, sep_assoc, sep_assoc]; exact h

private theorem valRel_kissat_to_vibesat_cell {ρ₁ ρ₂ : Placement} {v₁ v₂ : BitVec 64}
    (ck : CellKind)
    (hv : ValRel kissatRelocCfg ρ₁ ρ₂ (RKind.ofCellKind ck) i64 v₁ v₂) :
    ValRel vibesatRelocCfg ρ₁ ρ₂ (RKind.ofCellKind ck) i64 v₁ v₂ := by
  cases ck with
  | scal | codePtr _ _ _ | optCodePtr _ _ _ => exact hv
  | ptr rr b => cases b <;> exact ⟨lt3_lt5 hv.1, hv.2⟩
  | ptrSlack rr sl => exact ⟨lt3_lt5 hv.1, hv.2⟩
  | optPtr rr bnd => exact ⟨lt3_lt5 hv.1, hv.2⟩

public section

private theorem vibesat_totalRegionSize_ge (ρ : Placement) :
    totalRegionSize kissatRelocCfg ρ ≤ totalRegionSize vibesatRelocCfg ρ := by
  have hrk : List.range kissatRelocCfg.numRegions = [0, 1, 2] := rfl
  have hrv : List.range vibesatRelocCfg.numRegions = [0, 1, 2, 3, 4] := rfl
  simp only [totalRegionSize, hrk, hrv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.zero_le _) _) _) _

theorem validPlacement_vibesat_to_kissat {ρ : Placement}
    (hV : ValidPlacement vibesatRelocCfg ρ) :
    ValidPlacement kissatRelocCfg ρ :=
  { nonnull := fun r hr => hV.nonnull r (lt3_lt5 hr)
    alignBound := fun r hr => by
      rcases eq_0_1_2_of_lt3 hr with rfl | rfl | rfl <;> exact hV.alignBound _ (lt3_lt5 hr)
    aligned := fun r hr => by
      rcases eq_0_1_2_of_lt3 hr with rfl | rfl | rfl <;> exact hV.aligned _ (lt3_lt5 hr)
    structSize := fun r hr sd hsd =>
      hV.structSize r (lt3_lt5 hr) sd ((vibesat_struct_lt3 hr).trans hsd)
    fits := fun r hr => hV.fits r (lt3_lt5 hr)
    totalSize := Nat.lt_of_le_of_lt (vibesat_totalRegionSize_ge ρ) hV.totalSize
    disjoint := fun r1 hr1 r2 hr2 hne =>
      hV.disjoint r1 (lt3_lt5 hr1) r2 (lt3_lt5 hr2) hne }

theorem validPair_vibesat_to_kissat {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) :
    ValidPair kissatRelocCfg ρ₁ ρ₂ :=
  ⟨validPlacement_vibesat_to_kissat hvp.valid₁, validPlacement_vibesat_to_kissat hvp.valid₂,
    fun r hr => hvp.sameSize r (lt3_lt5 hr)⟩

/-! ## 1. Region-`{0, 1, 2}` Projection & Unprojection (`memRel_vibesat_lift012`) -/

/-- Decidable membership predicate for regions `{0, 1, 2}` under `ρ`. -/
@[expose] public def inDom012B (ρ : Placement) (p : BitVec 64) : Bool :=
  decide ((p - ρ.base 0).toNat < ρ.size 0) ||
  decide ((p - ρ.base 1).toNat < ρ.size 1) ||
  decide ((p - ρ.base 2).toNat < ρ.size 2)

theorem inDom012B_iff {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ) (p : BitVec 64) :
    inDom012B ρ p = true ↔ inDom kissatRelocCfg ρ p := by
  simp only [inDom012B, Bool.or_eq_true, decide_eq_true_eq, inDom]
  constructor
  · rintro ((h0 | h1) | h2)
    · exact ⟨0, by decide,
        (inRegion_iff_sub_toNat_lt hV (vibesat_lt_numRegions (by decide)) p).mpr h0⟩
    · exact ⟨1, by decide,
        (inRegion_iff_sub_toNat_lt hV (vibesat_lt_numRegions (by decide)) p).mpr h1⟩
    · exact ⟨2, by decide,
        (inRegion_iff_sub_toNat_lt hV (vibesat_lt_numRegions (by decide)) p).mpr h2⟩
  · rintro ⟨r, hr, hin⟩
    rcases eq_0_1_2_of_lt3 hr with rfl | rfl | rfl
    · exact .inl (.inl
        ((inRegion_iff_sub_toNat_lt hV (vibesat_lt_numRegions (by decide)) p).mp hin))
    · exact .inl (.inr
        ((inRegion_iff_sub_toNat_lt hV (vibesat_lt_numRegions (by decide)) p).mp hin))
    · exact .inr
        ((inRegion_iff_sub_toNat_lt hV (vibesat_lt_numRegions (by decide)) p).mp hin)

private theorem inDom012B_of_inRegion012 {ρ : Placement}
    (hV : ValidPlacement vibesatRelocCfg ρ) {r : RegionId} (hr : r < 3)
    {off : Nat} (hoff : off < ρ.size r) :
    inDom012B ρ (ρ.base r + BitVec.ofNat 64 off) = true :=
  (inDom012B_iff hV _).mpr ⟨r, hr, off, hoff, rfl⟩

private theorem inDom012B_false_of_inRegion34 {ρ : Placement}
    (hV : ValidPlacement vibesatRelocCfg ρ) {r : RegionId} (hr3 : 3 ≤ r) (hr5 : r < 5)
    {off : Nat} (hoff : off < ρ.size r) :
    inDom012B ρ (ρ.base r + BitVec.ofNat 64 off) = false := by
  cases h : inDom012B ρ (ρ.base r + BitVec.ofNat 64 off) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨r', hr', hin⟩ := (inDom012B_iff hV _).mp h
    have hr'3 : r' < 3 := hr'
    have hne : r ≠ r' := fun heq => Nat.not_lt_of_ge hr3 (heq ▸ hr'3)
    exact hV.disjoint r (vibesat_lt_numRegions hr5) r' (lt3_lt5 hr')
      hne _ ⟨off, hoff, rfl⟩ hin

private theorem get?_eq_none_of_inDom012B_false {ρ : Placement}
    (hV : ValidPlacement vibesatRelocCfg ρ) {m : Mem 64}
    (hdom : ∀ p, (m.get? p).isSome = true → inDom kissatRelocCfg ρ p)
    {a : BitVec 64} (ha : inDom012B ρ a = false) : m.get? a = none := by
  apply get?_eq_none_of_not_mem; intro hmem
  have hs : (m.get? a).isSome = true := by
    rw [Std.ExtHashMap.get?_eq_getElem?]
    exact Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmem
  have htrue := (inDom012B_iff hV a).mpr (hdom a hs)
  rw [htrue] at ha; cases ha

private theorem sep_filter012 {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {P : Mem 64 → Prop} {mp1 rq1 m₁ : Mem 64}
    (hu1 : mp1.union rq1 = m₁) (hdj1 : mp1.inter rq1 = ∅) (hmp1 : P mp1)
    (hp1_dom : ∀ a ∈ mp1, inDom kissatRelocCfg ρ a) :
    (P ⋆ fun x => x = rq1.filter fun p _ => inDom012B ρ p)
      (m₁.filter fun p _ => inDom012B ρ p) := by
  have hmp1_012 : ∀ a ∈ mp1, inDom012B ρ a = true := fun a ha =>
    (inDom012B_iff hV a).mpr (hp1_dom a ha)
  refine sep_iff.mpr ⟨mp1, rq1.filter fun p _ => inDom012B ρ p, ?_, ?_, hmp1, rfl⟩
  · apply Std.ExtHashMap.ext_getElem?; intro a
    change (mp1.union (rq1.filter fun p _ => inDom012B ρ p)).get? a =
      (m₁.filter fun p _ => inDom012B ρ p).get? a
    rw [get?_filter_eq, ← hu1, get?_union_eq, get?_union_eq, get?_filter_eq]
    by_cases ha : a ∈ mp1
    · rw [hmp1_012 a ha, get?_eq_none_of_not_mem (not_mem_of_disj hdj1 ha)]; rfl
    · rw [get?_eq_none_of_not_mem ha]; cases inDom012B ρ a <;> rfl
  · rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    exact not_mem_of_disj hdj1 ha.1 (mem_filter_iff.mp ha.2).1

private theorem loadVal_of_filter_agree {m₁ m₂ : Mem 64} {a : BitVec 64} {v : BitVec 64}
    (hagree : ∀ k < 8, m₁.get? (a + BitVec.ofNat 64 k) = m₂.get? (a + BitVec.ofNat 64 k))
    (hl : loadVal m₁ i64 a = some v) :
    loadVal m₂ i64 a = some v := by
  obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hl
  have h1 := loadBytes_eq_some_iff.mp hbs
  have hbs2 : m₂.loadBytes a 8 = some bs := by
    rw [loadBytes_eq_some_iff]
    refine ⟨h1.1, fun k hk => ?_⟩
    rw [← hagree k hk]; exact h1.2 k hk
  have hl2 := loadVal_i64_of_loadBytes hbs2
  have hl1 := loadVal_i64_of_loadBytes hbs
  rw [hl1, Option.some.injEq] at hl; rwa [← hl]

private theorem ptrBndRel_kissat_to_vibesat {ρ₁ ρ₂ : Placement} {r : RegionId} {bnd : PtrBnd}
    {v₁ v₂ : BitVec 64} (h : PtrBndRel kissatRelocCfg ρ₁ ρ₂ r bnd v₁ v₂) :
    PtrBndRel vibesatRelocCfg ρ₁ ρ₂ r bnd v₁ v₂ := by
  cases bnd with
  | unbnd => exact ⟨lt3_lt5 h.1, h.2⟩
  | bnd lo sl => exact ⟨lt3_lt5 h.1, h.2⟩
  | strictInReg => exact ⟨lt3_lt5 h.1, h.2⟩

private theorem valRel_kissat_ptr0_to_vibesat {ρ₁ ρ₂ : Placement} (bnd : PtrBnd)
    {v₁ v₂ : BitVec 64} (h : ValRel kissatRelocCfg ρ₁ ρ₂ (.ptr 0 bnd) i64 v₁ v₂) :
    ValRel vibesatRelocCfg ρ₁ ρ₂ (.ptr 0 bnd) i64 v₁ v₂ :=
  ptrBndRel_kissat_to_vibesat h

private theorem ptrBndRel_vibesat_to_kissat {ρ₁ ρ₂ : Placement} {r : RegionId} {bnd : PtrBnd}
    (hr : r < 3) {v₁ v₂ : BitVec 64} (h : PtrBndRel vibesatRelocCfg ρ₁ ρ₂ r bnd v₁ v₂) :
    PtrBndRel kissatRelocCfg ρ₁ ρ₂ r bnd v₁ v₂ := by
  cases bnd with
  | unbnd => exact ⟨hr, h.2⟩
  | bnd lo sl => exact ⟨hr, h.2⟩
  | strictInReg => exact ⟨hr, h.2⟩

private theorem fullM6HdrDesc_slot_lt3 (q : Nat) :
    match fullM6HdrDesc.slotKind q with
    | .ptr r _ | .optPtr r _ | .ptrSlack r _ => r < 3
    | .scal | .codePtr _ _ _ | .optCodePtr _ _ _ => True := by
  by_cases hq : q < 432
  · have hall : (List.range 432).all (fun i =>
        match fullM6HdrDesc.slotKind i with
        | .ptr r _ | .optPtr r _ | .ptrSlack r _ => decide (r < 3)
        | .scal | .codePtr _ _ _ | .optCodePtr _ _ _ => true) = true := by t_kernel_rfl
    have hmem := List.all_eq_true.mp hall q (List.mem_range.mpr hq)
    cases hsk : fullM6HdrDesc.slotKind q with
    | scal | codePtr _ _ _ | optCodePtr _ _ _ => trivial
    | ptr r _ | optPtr r _ | ptrSlack r _ =>
      rw [hsk] at hmem; exact decide_eq_true_eq.mp hmem
  · have hscal : fullM6HdrDesc.slotKind q = .scal := by
      unfold StructDesc.slotKind
      have hgt : fullM6HdrDesc.size < 8 * q + 8 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_of_not_lt hq))
          (Nat.lt_add_of_pos_right (by decide))
      rw [ite_eq_right (Nat.not_le_of_gt hgt)]
    rw [hscal]; trivial

theorem memRel_vibesat_project012 {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) {m₁ m₂ : Mem 64}
    (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂) :
    MemRel kissatRelocCfg ρ₁ ρ₂
      (m₁.filter fun p _ => inDom012B ρ₁ p)
      (m₂.filter fun p _ => inDom012B ρ₂ p) :=
  { dom₁ := fun p hp =>
      (inDom012B_iff hvp.valid₁ p).mp (mem_filter_iff.mp (mem_of_isSome_get? hp)).2
    dom₂ := fun p hp =>
      (inDom012B_iff hvp.valid₂ p).mp (mem_filter_iff.mp (mem_of_isSome_get? hp)).2
    mappedEq := fun r hr off hoff => by
      have hsz := hvp.sameSize r (lt3_lt5 hr)
      rw [get?_filter_eq, get?_filter_eq,
        inDom012B_of_inRegion012 hvp.valid₁ hr hoff,
        inDom012B_of_inRegion012 hvp.valid₂ hr (hsz ▸ hoff)]
      exact hm.mappedEq r (lt3_lt5 hr) off hoff
    scalarBytes := fun r hr off hoff hsc => by
      have hsz := hvp.sameSize r (lt3_lt5 hr)
      rw [get?_filter_eq, get?_filter_eq,
        inDom012B_of_inRegion012 hvp.valid₁ hr hoff,
        inDom012B_of_inRegion012 hvp.valid₂ hr (hsz ▸ hoff)]
      exact hm.scalarBytes r (lt3_lt5 hr) off hoff ((vibesat_isScalarByte_lt3 hr off).trans hsc)
    ptrSlots := fun r hr sd hsd q hq v₁ v₂ hl1 hl2 => by
      have h1_eq : r = 1 := by
        rcases eq_0_1_2_of_lt3 hr with rfl | rfl | rfl
        · cases hsd
        · rfl
        · cases hsd
      subst h1_eq
      cases hsd
      have hbd := StructDesc.slotKind_ne_scal_bounds hq
      have hsz_1 : ρ₁.size 1 = ρ₂.size 1 := hvp.sameSize 1 (by decide)
      have hsz_bd := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
      have hl1' : loadVal m₁ i64 (ρ₁.base 1 + BitVec.ofNat 64 (8 * q)) = some v₁ :=
        loadVal_of_filter_agree (fun k hk => by
          rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, get?_filter_eq,
            inDom012B_of_inRegion012 hvp.valid₁ (by decide)
              (slot_byte_lt hk (Nat.le_trans hbd hsz_bd))]
          rfl) hl1
      have hl2' : loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) = some v₂ :=
        loadVal_of_filter_agree (fun k hk => by
          rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, get?_filter_eq,
            inDom012B_of_inRegion012 hvp.valid₂ (by decide)
              (slot_byte_lt hk (Nat.le_trans hbd (hsz_1 ▸ hsz_bd)))]
          rfl) hl2
      have hv5 := hm.ptrSlots 1 (by decide) fullM6HdrDesc rfl q hq v₁ v₂ hl1' hl2'
      have hlt := fullM6HdrDesc_slot_lt3 q
      cases hsk : fullM6HdrDesc.slotKind q with
      | scal | codePtr _ _ _ | optCodePtr _ _ _ => rw [hsk] at hv5; exact hv5
      | ptr rr b => rw [hsk] at hlt hv5; cases b <;> exact ⟨hlt, hv5.2⟩
      | ptrSlack rr sl => rw [hsk] at hlt hv5; exact ⟨hlt, hv5.2⟩
      | optPtr rr bnd => rw [hsk] at hlt hv5; exact ⟨hlt, hv5.2⟩
    fieldRanges₁ := fun _ hr _ hsd _ hfr => kissat_fieldRanges_absurd hr hsd hfr
    fieldRanges₂ := fun _ hr _ hsd _ hfr => kissat_fieldRanges_absurd hr hsd hfr }

theorem memRel_vibesat_unproject {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) {m₁ m₂ rf1_0 rf2_0 : Mem 64}
    (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂)
    (hrel0 : MemRel kissatRelocCfg ρ₁ ρ₂ rf1_0 rf2_0) :
    let m1_34 := m₁.filter fun p _ => !inDom012B ρ₁ p
    let m2_34 := m₂.filter fun p _ => !inDom012B ρ₂ p
    MemRel vibesatRelocCfg ρ₁ ρ₂ (rf1_0.union m1_34) (rf2_0.union m2_34) := by
  intro m1_34 m2_34
  have h1_out : ∀ a, inDom012B ρ₁ a = true → m1_34.get? a = none := fun a ha => by
    dsimp only [m1_34]; rw [get?_filter_eq, ha]; rfl
  have h2_out : ∀ a, inDom012B ρ₂ a = true → m2_34.get? a = none := fun a ha => by
    dsimp only [m2_34]; rw [get?_filter_eq, ha]; rfl
  have h1_in : ∀ a, inDom012B ρ₁ a = false → rf1_0.get? a = none := fun _ =>
    get?_eq_none_of_inDom012B_false hvp.valid₁ hrel0.dom₁
  have h2_in : ∀ a, inDom012B ρ₂ a = false → rf2_0.get? a = none := fun _ =>
    get?_eq_none_of_inDom012B_false hvp.valid₂ hrel0.dom₂
  have hget012 : ∀ {r : RegionId} (hr3 : r < 3) {off : Nat} (hoff : off < ρ₁.size r),
      (rf1_0.union m1_34).get? (ρ₁.base r + BitVec.ofNat 64 off) =
        rf1_0.get? (ρ₁.base r + BitVec.ofNat 64 off) ∧
      (rf2_0.union m2_34).get? (ρ₂.base r + BitVec.ofNat 64 off) =
        rf2_0.get? (ρ₂.base r + BitVec.ofNat 64 off) := fun {r} hr3 {off} hoff => by
    have hsz := hvp.sameSize r (lt3_lt5 hr3)
    rw [get?_union_eq, get?_union_eq,
      h1_out _ (inDom012B_of_inRegion012 hvp.valid₁ hr3 hoff),
      h2_out _ (inDom012B_of_inRegion012 hvp.valid₂ hr3 (hsz ▸ hoff)),
      Option.none_or, Option.none_or]
    exact ⟨rfl, rfl⟩
  have hget34 : ∀ {r : RegionId} (hge3 : 3 ≤ r) (hr5 : r < 5) {off : Nat} (hoff : off < ρ₁.size r),
      (rf1_0.union m1_34).get? (ρ₁.base r + BitVec.ofNat 64 off) =
        m₁.get? (ρ₁.base r + BitVec.ofNat 64 off) ∧
      (rf2_0.union m2_34).get? (ρ₂.base r + BitVec.ofNat 64 off) =
        m₂.get? (ρ₂.base r + BitVec.ofNat 64 off) := fun {r} hge3 hr5 {off} hoff => by
    have hsz := hvp.sameSize r hr5
    have hf1 := inDom012B_false_of_inRegion34 hvp.valid₁ hge3 hr5 hoff
    have hf2 := inDom012B_false_of_inRegion34 hvp.valid₂ hge3 hr5 (hsz ▸ hoff)
    rw [get?_union_eq, get?_union_eq, h1_in _ hf1, h2_in _ hf2, Option.or_none, Option.or_none]
    dsimp only [m1_34, m2_34]; rw [get?_filter_eq, get?_filter_eq, hf1, hf2]
    exact ⟨rfl, rfl⟩
  refine
    { dom₁ := fun p hp => by
        rw [get?_union_eq] at hp
        cases h0 : rf1_0.get? p with
        | some v =>
          obtain ⟨r, hr, hin⟩ := hrel0.dom₁ p (by rw [h0]; rfl)
          exact ⟨r, lt3_lt5 hr, hin⟩
        | none =>
          rw [h0, Option.or_none] at hp
          exact hm.dom₁ p (isSome_of_filter_isSome hp)
      dom₂ := fun p hp => by
        rw [get?_union_eq] at hp
        cases h0 : rf2_0.get? p with
        | some v =>
          obtain ⟨r, hr, hin⟩ := hrel0.dom₂ p (by rw [h0]; rfl)
          exact ⟨r, lt3_lt5 hr, hin⟩
        | none =>
          rw [h0, Option.or_none] at hp
          exact hm.dom₂ p (isSome_of_filter_isSome hp)
      mappedEq := fun r hr off hoff => by
        by_cases hr3 : r < 3
        · obtain ⟨h1, h2⟩ := hget012 hr3 hoff
          rw [h1, h2]; exact hrel0.mappedEq r hr3 off hoff
        · obtain ⟨h1, h2⟩ := hget34 (Nat.le_of_not_lt hr3) hr hoff
          rw [h1, h2]; exact hm.mappedEq r hr off hoff
      scalarBytes := fun r hr off hoff hsc => by
        by_cases hr3 : r < 3
        · obtain ⟨h1, h2⟩ := hget012 hr3 hoff
          rw [h1, h2]
          exact hrel0.scalarBytes r hr3 off hoff ((vibesat_isScalarByte_lt3 hr3 off).symm.trans hsc)
        · obtain ⟨h1, h2⟩ := hget34 (Nat.le_of_not_lt hr3) hr hoff
          rw [h1, h2]; exact hm.scalarBytes r hr off hoff hsc
      ptrSlots := fun r hr sd hsd q hq v₁ v₂ hl1 hl2 => by
        rcases eq_0_1_2_3_4_of_lt5 hr with rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · cases hsd
          have hbd := Nat.le_trans (StructDesc.slotKind_ne_scal_bounds hq)
            (hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl)
          have hl1' := loadVal_of_filter_agree (m₂ := rf1_0) (fun k hk => by
            rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc]
            exact (hget012 (r := 1) (by decide) (slot_byte_lt hk hbd)).1) hl1
          have hl2' := loadVal_of_filter_agree (m₂ := rf2_0) (fun k hk => by
            rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc]
            exact (hget012 (r := 1) (by decide) (slot_byte_lt hk hbd)).2) hl2
          exact valRel_kissat_to_vibesat_cell _
            (hrel0.ptrSlots 1 (by decide) fullM6HdrDesc rfl q hq v₁ v₂ hl1' hl2')
        · cases hsd
        · cases hsd
        · cases hsd
          have hbd := Nat.le_trans (StructDesc.slotKind_ne_scal_bounds hq)
            (hvp.valid₁.structSize 4 (by decide) vmCtxDesc rfl)
          have hl1' := loadVal_of_filter_agree (m₂ := m₁) (fun k hk => by
            rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc]
            exact (hget34 (r := 4) (by decide) (by decide) (slot_byte_lt hk hbd)).1) hl1
          have hl2' := loadVal_of_filter_agree (m₂ := m₂) (fun k hk => by
            rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc]
            exact (hget34 (r := 4) (by decide) (by decide) (slot_byte_lt hk hbd)).2) hl2
          exact hm.ptrSlots 4 hr vmCtxDesc rfl q hq v₁ v₂ hl1' hl2'
      fieldRanges₁ := fun _ hr _ hsd _ hfr => vibesat_fieldRanges_absurd hr hsd hfr
      fieldRanges₂ := fun _ hr _ hsd _ hfr => vibesat_fieldRanges_absurd hr hsd hfr }

/-- Lift ANY 3-region `{0, 1, 2}`-supported strip lemma (`P₁ ⋆ Q_rem → P₂ ⋆ Eq rf₂`) from
`MemRel kissatRelocCfg` to `MemRel vibesatRelocCfg`, preserving regions `{3, 4}` verbatim. -/
theorem memRel_vibesat_lift012 {ρ₁ ρ₂ : Placement} (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {P₁ P₂ : Mem 64 → Prop}
    (hp1_dom : ∀ mp, P₁ mp → ∀ a ∈ mp, inDom kissatRelocCfg ρ₁ a)
    (hp2_dom : ∀ mp, P₂ mp → ∀ a ∈ mp, inDom kissatRelocCfg ρ₂ a)
    (hstrip : ∀ {m₁_0 m₂_0 : Mem 64} {Q_0 : Mem 64 → Prop},
      MemRel kissatRelocCfg ρ₁ ρ₂ m₁_0 m₂_0 → (P₁ ⋆ Q_0) m₁_0 →
      ∃ rf1_0 rf2_0 : Mem 64,
        Q_0 rf1_0 ∧ (P₂ ⋆ Eq rf2_0) m₂_0 ∧ MemRel kissatRelocCfg ρ₁ ρ₂ rf1_0 rf2_0)
    {Q_rem : Mem 64 → Prop} (h1 : (P₁ ⋆ Q_rem) m₁) :
    ∃ rf₁ rf₂ : Mem 64,
      Q_rem rf₁ ∧ (P₂ ⋆ Eq rf₂) m₂ ∧ MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  let m1_34 := m₁.filter fun p _ => !inDom012B ρ₁ p
  let m2_0 := m₂.filter fun p _ => inDom012B ρ₂ p
  let m2_34 := m₂.filter fun p _ => !inDom012B ρ₂ p
  have hm0 := memRel_vibesat_project012 hvp hm
  rcases sep_iff.mp h1 with ⟨mp1, rq1, hu1, hdj1, hmp1, hrq1⟩
  have hmp1_012 : ∀ a ∈ mp1, inDom012B ρ₁ a = true := fun a ha =>
    (inDom012B_iff hvp.valid₁ a).mpr (hp1_dom mp1 hmp1 a ha)
  have hrq1_34 : rq1.filter (fun p _ => !inDom012B ρ₁ p) = m1_34 := by
    apply Std.ExtHashMap.ext_getElem?; intro a
    change (rq1.filter fun p _ => !inDom012B ρ₁ p).get? a = m1_34.get? a
    dsimp only [m1_34]
    rw [get?_filter_eq, get?_filter_eq, ← hu1, get?_union_eq]
    by_cases ha : a ∈ mp1
    · rw [hmp1_012 a ha, get?_eq_none_of_not_mem (not_mem_of_disj hdj1 ha)]; rfl
    · rw [get?_eq_none_of_not_mem ha, Option.or_none]
  have h1_0 := sep_filter012 hvp.valid₁ hu1 hdj1 hmp1 (hp1_dom mp1 hmp1)
  obtain ⟨rf1_0, rf2_0, hrf1_eq, hm2_0, hrel0⟩ := hstrip hm0 h1_0
  subst hrf1_eq
  have hrf1_full : (rq1.filter fun p _ => inDom012B ρ₁ p).union m1_34 = rq1 := by
    rw [← hrq1_34]; exact mem_filter_partition_union
  rcases sep_iff.mp hm2_0 with ⟨mp2, rf2', hu2', hdj2', hmp2, hr_eq⟩
  subst hr_eq
  have hmp2_dj34 : mp2.inter m2_34 = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    have h1t := (inDom012B_iff hvp.valid₂ a).mpr (hp2_dom mp2 hmp2 a ha.1)
    have h2f := (mem_filter_iff.mp ha.2).2
    rw [h1t] at h2f; cases h2f
  have hm2_u : m₂ = mp2.union (rf2_0.union m2_34) := by
    rw [← (mem_filter_partition_union (m := m₂) (pred := inDom012B ρ₂))]
    change m2_0.union m2_34 = _
    dsimp only [m2_0]
    rw [← hu2']
    apply Std.ExtHashMap.ext_getElem?; intro a
    rw [union_eq, union_eq, union_eq, union_eq, getElem?_union, getElem?_union,
      getElem?_union, getElem?_union]
    exact Option.or_assoc.symm
  have hdj2_full : mp2.inter (rf2_0.union m2_34) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at ha
    rcases ha.2 with hrf | hm34
    · exact not_mem_of_disj hdj2' ha.1 hrf
    · exact not_mem_of_disj hmp2_dj34 ha.1 hm34
  refine ⟨rq1, rf2_0.union m2_34, hrq1,
    sep_iff.mpr ⟨mp2, rf2_0.union m2_34, hm2_u.symm, hdj2_full, hmp2, rfl⟩, ?_⟩
  rw [← hrf1_full]
  exact memRel_vibesat_unproject hvp hm hrel0

/-! ## 2. Lifted `{0, 1, 2}` Strip Helpers -/

private theorem dom_bytes_of_inRegion {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {r : RegionId} (hr : r < 3) {p : BitVec 64} {bs : List UInt8}
    (hlo : (ρ.base r).toNat ≤ p.toNat) (hhi : p.toNat + bs.length ≤ (ρ.base r).toNat + ρ.size r)
    {mp : Mem 64} (hmp : bytes p bs mp) : ∀ a ∈ mp, inDom kissatRelocCfg ρ a := by
  intro a ha
  subst hmp
  rw [mem_At_iff] at ha
  rcases ha with ⟨i, hi, rfl⟩
  have hfit := region_fit hV (lt3_lt5 hr)
  have h1 : (ρ.base r).toNat + (p.toNat - (ρ.base r).toNat + i) = p.toNat + i := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hlo]
  have h2 : p.toNat + i < (ρ.base r).toNat + ρ.size r :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi p.toNat) hhi
  have hoff : p.toNat - (ρ.base r).toNat + i < ρ.size r :=
    Nat.lt_of_add_lt_add_left (h1.symm ▸ h2)
  have hlt_pi : p.toNat + i < 2 ^ 64 := Nat.lt_trans h2 hfit
  refine ⟨r, hr, p.toNat - (ρ.base r).toNat + i, hoff, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [bv64_toNat_add_ofNat hlt_pi, bv64_toNat_add_ofNat (h1.symm ▸ hlt_pi), h1]

private theorem dom_bytes_region1 {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {off : Nat} {bs : List UInt8} (hbound : off + bs.length ≤ 3456)
    {mp : Mem 64} (hmp : bytes (ρ.base 1 + BitVec.ofNat 64 off) bs mp) :
    ∀ a ∈ mp, inDom kissatRelocCfg ρ a := by
  have hsz1 : 3456 ≤ ρ.size 1 := hV.structSize 1 (by decide) fullM6HdrDesc rfl
  have hfit1 := region_fit hV (r := 1) (by decide)
  have hoff_le : off ≤ ρ.size 1 :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right off bs.length) hbound) hsz1
  have hnat : (ρ.base 1 + BitVec.ofNat 64 off).toNat = (ρ.base 1).toNat + off :=
    bv64_toNat_add_ofNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hoff_le _) hfit1)
  refine dom_bytes_of_inRegion hV (r := 1) (by decide) ?_ ?_ hmp
  · rw [hnat]; exact Nat.le_add_right _ _
  · rw [hnat, Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans hbound hsz1) _

private theorem region_reloc_bounds {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) {r : RegionId} (hr : r < 5)
    {p₁ : BitVec 64} {len : Nat}
    (hlo : (ρ₁.base r).toNat ≤ p₁.toNat)
    (hhi : p₁.toNat + len ≤ (ρ₁.base r).toNat + ρ₁.size r) :
    let off := p₁.toNat - (ρ₁.base r).toNat
    off + len ≤ ρ₁.size r ∧
    p₁ = ρ₁.base r + BitVec.ofNat 64 off ∧
    p₁ + ρ₁.delta ρ₂ r = ρ₂.base r + BitVec.ofNat 64 off ∧
    (ρ₂.base r).toNat ≤ (p₁ + ρ₁.delta ρ₂ r).toNat ∧
    (p₁ + ρ₁.delta ρ₂ r).toNat + len ≤ (ρ₂.base r).toNat + ρ₂.size r := by
  intro off
  have hadd : (ρ₁.base r).toNat + off = p₁.toNat := Nat.add_sub_of_le hlo
  have hoff : off + len ≤ ρ₁.size r := by
    apply Nat.le_of_add_le_add_left (a := (ρ₁.base r).toNat)
    rw [← Nat.add_assoc, hadd]; exact hhi
  have hoff_le : off ≤ ρ₁.size r := Nat.le_trans (Nat.le_add_right off len) hoff
  have hfit1 := region_fit hvp.valid₁ hr
  have hfit2 := region_fit hvp.valid₂ hr
  have hsz := hvp.sameSize r hr
  have hp1 : p₁ = ρ₁.base r + BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_toNat_add_ofNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hoff_le _) hfit1), hadd]
  have hsh : p₁ + ρ₁.delta ρ₂ r = ρ₂.base r + BitVec.ofNat 64 off := by
    rw [hp1, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
      Placement.base_add_delta]
  have hsh_nat : (p₁ + ρ₁.delta ρ₂ r).toNat = (ρ₂.base r).toNat + off := by
    rw [hsh, bv64_toNat_add_ofNat (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (hsz ▸ hoff_le) _) hfit2)]
  refine ⟨hoff, hp1, hsh, ?_, ?_⟩
  · rw [hsh_nat]; exact Nat.le_add_right _ _
  · rw [hsh_nat, Nat.add_assoc]; exact Nat.add_le_add_left (hsz ▸ hoff) _

private theorem dom_fullHdr {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {hd : FullHdr} {mp : Mem 64} (hmp : Eq (hd.At (ρ.base 1 + 2304#64)) mp) :
    ∀ a ∈ mp, inDom kissatRelocCfg ρ a :=
  dom_bytes_region1 hV (off := 2304) (by rw [FullHdr.toBytes_length]; decide) hmp

private theorem dom_dimacs {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {d : KissatDimacs} {mp : Mem 64} (hmp : Eq (d.At (ρ.base 1 + 2304#64)) mp) :
    ∀ a ∈ mp, inDom kissatRelocCfg ρ a :=
  dom_bytes_region1 hV (off := 2304) (by rw [KissatDimacs.toBytes_length]; decide) hmp

private theorem dom_array64_m6ext {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {ext : List (BitVec 64)} (hext : ext.length = 288)
    {mp : Mem 64} (hmp : array64 (ρ.base 1) ext mp) :
    ∀ a ∈ mp, inDom kissatRelocCfg ρ a := by
  have hsz1 : 3456 ≤ ρ.size 1 := hV.structSize 1 (by decide) fullM6HdrDesc rfl
  have hlen_fit : i64.bytes * ext.length ≤ 2 ^ 64 := by rw [hext]; decide
  have hb : bytes (ρ.base 1) (bytesOf (t := i64) ext) mp := by
    rw [array64_eq_array] at hmp
    exact (array_eq_bytesOf (t := i64) (ρ.base 1) ext hlen_fit hmp).symm
  have hbs_len : (bytesOf (t := i64) ext).length = 2304 := by
    rw [bytesOf_length, hext]; decide
  exact dom_bytes_of_inRegion hV (r := 1) (by decide) (Nat.le_refl _)
    (by rw [hbs_len]; exact Nat.add_le_add_left (Nat.le_trans (by decide : 2304 ≤ 3456) hsz1) _) hb

private theorem dom_arrSet {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {h : FullHdr} {vs : ArrVals} :
    ∀ {as : List ArrayFieldTag}, (∀ a ∈ as, DataArrInRData ρ h a) → ArrLensOk h as vs →
      ∀ {mp : Mem 64}, ArrSet h as vs mp → ∀ p ∈ mp, inDom kissatRelocCfg ρ p
  | [], _, _, mp, hmp, p, hp => by
      rw [ArrSet.nil, emp_iff] at hmp; subst hmp; exact absurd hp Std.ExtHashMap.not_mem_empty
  | a :: as, hrdata, hl, mp, hmp, p, hp => by
      rw [ArrSet.cons, arrAtom_eq_array] at hmp
      rcases sep_iff.mp hmp with ⟨ma, mas, hu, _, hma, hmas⟩
      have had := hrdata a List.mem_cons_self
      have hal : (vs a).length = expectedArrLen h a := hl a List.mem_cons_self
      have hcomm : expectedArrLen h a * a.elemTy.bytes = a.elemTy.bytes * expectedArrLen h a :=
        Nat.mul_comm _ _
      have hlen_fit : a.elemTy.bytes * (vs a).length ≤ 2 ^ 64 := by
        have h2 := had.2; rw [hcomm, ← hal] at h2
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_add_left _ _) h2) (region_fit hV (by decide)))
      have hb : bytes (a.ptr h) (bytesOf (t := a.elemTy) (vs a)) ma :=
        (array_eq_bytesOf (a.ptr h) (vs a) hlen_fit hma).symm
      rw [← hu, union_eq, mem_union_iff] at hp
      rcases hp with hpa | hpas
      · refine dom_bytes_of_inRegion hV (r := 2) (by decide) had.1 ?_ hb p hpa
        rw [bytesOf_length, hal, ← hcomm]; exact had.2
      · exact dom_arrSet hV (fun b hb => hrdata b (List.mem_cons_of_mem _ hb))
          (fun b hb => hl b (List.mem_cons_of_mem _ hb)) hmas p hpas

private theorem dom_m6Mem {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {as : List ArrayFieldTag}
    (hext : ext.length = 288) (hl : ArrLensOk h as vs)
    (hrdata : ∀ a ∈ as, DataArrInRData ρ h a) {mp : Mem 64}
    (hmp : ((Eq (h.At (ρ.base 1 + 2304#64)) ⋆
      array64 ((ρ.base 1 + 2304#64) - 2304#64) ext) ⋆ ArrSet h as vs) mp) :
    ∀ a ∈ mp, inDom kissatRelocCfg ρ a := by
  intro a ha
  have hsub : (ρ.base 1 + 2304#64) - 2304#64 = ρ.base 1 :=
    Det.BoundaryKit.bv64_add_sub_cancel (ρ.base 1) 2304#64
  rw [hsub] at hmp
  rcases sep_iff.mp hmp with ⟨mhe, mas, hu1, _, hmhe, hmas⟩
  rcases sep_iff.mp hmhe with ⟨mh, me, hu2, _, hmh, hme⟩
  rw [← hu1, union_eq, mem_union_iff, ← hu2, union_eq, mem_union_iff] at ha
  rcases ha with (hah | hae) | haa
  · exact dom_fullHdr hV hmh a hah
  · exact dom_array64_m6ext hV hext hme a hae
  · exact dom_arrSet hV hrdata hl hmas a haa

theorem memRel_vibesat_bytes_in_strip {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {p₁ : BitVec 64} {bs : List UInt8}
    (hlo : (ρ₁.base 0).toNat ≤ p₁.toNat)
    (hhi : p₁.toNat + bs.length ≤ (ρ₁.base 0).toNat + ρ₁.size 0)
    {Q_rem : Mem 64 → Prop} (h1 : (bytes p₁ bs ⋆ Q_rem) m₁) :
    ∃ rf₁ rf₂ : Mem 64,
      Q_rem rf₁ ∧
      (bytes (p₁ + ρ₁.delta ρ₂ 0) bs ⋆ Eq rf₂) m₂ ∧
      MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hvp3 := validPair_vibesat_to_kissat hvp
  obtain ⟨_, _, _, hlo2, hhi2⟩ := region_reloc_bounds hvp (r := 0) (by decide) hlo hhi
  exact memRel_vibesat_lift012 hvp hm
    (fun _ hmp => dom_bytes_of_inRegion hvp.valid₁ (r := 0) (by decide) hlo hhi hmp)
    (fun _ hmp => dom_bytes_of_inRegion hvp.valid₂ (r := 0) (by decide) hlo2 hhi2 hmp)
    (fun hm0 h1_0 => memRel_bytes_in_strip hvp3 hm0 hlo hhi h1_0) h1

theorem memRel_vibesat_bytes_rdata_strip {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {p₁ : BitVec 64} {bs : List UInt8} (hin : InRData ρ₁ p₁ bs.length)
    {Q_rem : Mem 64 → Prop} (h1 : (bytes p₁ bs ⋆ Q_rem) m₁) :
    ∃ rf₁ rf₂ : Mem 64,
      Q_rem rf₁ ∧
      (bytes (p₁ + ρ₁.delta ρ₂ 2) bs ⋆ Eq rf₂) m₂ ∧
      MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hvp3 := validPair_vibesat_to_kissat hvp
  obtain ⟨hoff, hp1, hsh, hlo2, hhi2⟩ := region_reloc_bounds hvp (r := 2) (by decide) hin.1 hin.2
  exact memRel_vibesat_lift012 hvp hm
    (fun _ hmp => dom_bytes_of_inRegion hvp.valid₁ (r := 2) (by decide) hin.1 hin.2 hmp)
    (fun _ hmp => dom_bytes_of_inRegion hvp.valid₂ (r := 2) (by decide) hlo2 hhi2 hmp)
    (fun hm0 h1_0 => by
      rw [hsh]
      exact memRel_bytesAt_strip hvp3 hm0 (by decide) hoff (fun _ _ => rfl)
        (fun h => by cases h) (hp1 ▸ h1_0)) h1

theorem memRel_vibesat_fullHdr_strip {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {hd₁ : FullHdr} {Q_rem : Mem 64 → Prop}
    (h1 : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ Q_rem) m₁) :
    let hd₂ := relocateFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    ValRel vibesatRelocCfg ρ₁ ρ₂ (.ptr 0 (.bnd 0 8)) i64 hd₁.d.cur
      (hd₁.d.cur + ρ₁.delta ρ₂ 0) ∧
    ∃ rf₁ rf₂ : Mem 64,
      Q_rem rf₁ ∧
      (Eq (hd₂.At (ρ₂.base 1 + 2304#64)) ⋆ Eq rf₂) m₂ ∧
      MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  intro hd₂
  have hvp3 := validPair_vibesat_to_kissat hvp
  have hm0 := memRel_vibesat_project012 hvp hm
  have hcur : ValRel vibesatRelocCfg ρ₁ ρ₂ (.ptr 0 (.bnd 0 8)) i64 hd₁.d.cur
      (hd₁.d.cur + ρ₁.delta ρ₂ 0) := by
    rcases sep_iff.mp h1 with ⟨mp1, rq1, hu1, hdj1, hmp1, _⟩
    have h1_0 := sep_filter012 hvp.valid₁ hu1 hdj1 hmp1 (dom_fullHdr hvp.valid₁ hmp1)
    exact valRel_kissat_ptr0_to_vibesat (.bnd 0 8) (memRel_fullHdr_strip hvp3 hm0 h1_0).1
  refine ⟨hcur, memRel_vibesat_lift012 hvp hm
    (fun _ hmp => dom_fullHdr hvp.valid₁ hmp)
    (fun _ hmp => dom_fullHdr hvp.valid₂ hmp)
    (fun hm0' h1_0' => (memRel_fullHdr_strip hvp3 hm0' h1_0').2) h1⟩

theorem memRel_vibesat_dimacs_strip {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {d₁ : KissatDimacs} {Q_rem : Mem 64 → Prop}
    (h1 : (Eq (d₁.At (ρ₁.base 1 + 2304#64)) ⋆ Q_rem) m₁) :
    let d₂ := { d₁ with cur := d₁.cur + ρ₁.delta ρ₂ 0 }
    ValRel vibesatRelocCfg ρ₁ ρ₂ (.ptr 0 (.bnd 0 8)) i64 d₁.cur d₂.cur ∧
    ∃ rf₁ rf₂ : Mem 64,
      Q_rem rf₁ ∧
      (Eq (d₂.At (ρ₂.base 1 + 2304#64)) ⋆ Eq rf₂) m₂ ∧
      MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  intro d₂
  have hvp3 := validPair_vibesat_to_kissat hvp
  have hm0 := memRel_vibesat_project012 hvp hm
  have hcur : ValRel vibesatRelocCfg ρ₁ ρ₂ (.ptr 0 (.bnd 0 8)) i64 d₁.cur d₂.cur := by
    rcases sep_iff.mp h1 with ⟨mp1, rq1, hu1, hdj1, hmp1, _⟩
    have h1_0 := sep_filter012 hvp.valid₁ hu1 hdj1 hmp1 (dom_dimacs hvp.valid₁ hmp1)
    exact valRel_kissat_ptr0_to_vibesat (.bnd 0 8) (memRel_dimacs_strip hvp3 hm0 h1_0).1
  refine ⟨hcur, memRel_vibesat_lift012 hvp hm
    (fun _ hmp => dom_dimacs hvp.valid₁ hmp)
    (fun _ hmp => dom_dimacs hvp.valid₂ hmp)
    (fun hm0' h1_0' => (memRel_dimacs_strip hvp3 hm0' h1_0').2) h1⟩

theorem memRel_vibesat_arrSet_strip {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    {h₁ : FullHdr} {vs : ArrVals}
    (as : List ArrayFieldTag) {m₁ m₂ : Mem 64} {Q_rem : Mem 64 → Prop}
    (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂)
    (hl : ArrLensOk h₁ as vs)
    (hrdata : ∀ a ∈ as, DataArrInRData ρ₁ h₁ a)
    (h1 : (ArrSet h₁ as vs ⋆ Q_rem) m₁) :
    let h₂ := relocateFullHdr h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    ∃ rf₁ rf₂ : Mem 64,
      Q_rem rf₁ ∧
      (ArrSet h₂ as vs ⋆ Eq rf₂) m₂ ∧
      MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hvp3 := validPair_vibesat_to_kissat hvp
  have hl2 : ArrLensOk (relocateFullHdr h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) as vs :=
    arrLensOk_relocate h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2) hl
  have hd2 : ∀ a ∈ as,
      DataArrInRData ρ₂ (relocateFullHdr h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) a := fun a ha =>
    DataArrInRData.relocate hvp3 (hrdata a ha)
  exact memRel_vibesat_lift012 hvp hm
    (fun _ hmp => dom_arrSet hvp.valid₁ hrdata hl hmp)
    (fun _ hmp => dom_arrSet hvp.valid₂ hd2 hl2 hmp)
    (fun hm0' h1_0' => memRel_arrSet_strip hvp3 as hm0' hl hrdata h1_0') h1

theorem memRel_vibesat_m6Mem_strip {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {h₁ : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {as : List ArrayFieldTag}
    (hext : ext.length = 288)
    (hl : ArrLensOk h₁ as vs) (hrdata : ∀ a ∈ as, DataArrInRData ρ₁ h₁ a)
    {Q_rem : Mem 64 → Prop}
    (h1 : ((Eq (h₁.At (ρ₁.base 1 + 2304#64)) ⋆
      array64 ((ρ₁.base 1 + 2304#64) - 2304#64) ext ⋆ ArrSet h₁ as vs) ⋆ Q_rem) m₁) :
    let h₂ := relocateFullHdr h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    ∃ rf₁ rf₂ : Mem 64,
      Q_rem rf₁ ∧
      ((Eq (h₂.At (ρ₂.base 1 + 2304#64)) ⋆
        array64 ((ρ₂.base 1 + 2304#64) - 2304#64) ext ⋆ ArrSet h₂ as vs) ⋆ Eq rf₂) m₂ ∧
      MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hvp3 := validPair_vibesat_to_kissat hvp
  have hl2 : ArrLensOk (relocateFullHdr h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) as vs :=
    arrLensOk_relocate h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2) hl
  have hd2 : ∀ a ∈ as,
      DataArrInRData ρ₂ (relocateFullHdr h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) a := fun a ha =>
    DataArrInRData.relocate hvp3 (hrdata a ha)
  exact memRel_vibesat_lift012 hvp hm
    (fun _ hmp => dom_m6Mem hvp.valid₁ hext hl hrdata hmp)
    (fun _ hmp => dom_m6Mem hvp.valid₂ hext hl2 hd2 hmp)
    (fun hm0' h1_0' => memRel_m6Mem_strip hvp3 hm0' hext hl hrdata h1_0') h1

private theorem dom_swpSched {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {h : FullHdr} (hswp : SwpSchedInRData ρ h) {mp : Mem 64}
    (hmp : swpSchedRegion h mp) : ∀ a ∈ mp, inDom kissatRelocCfg ρ a := by
  obtain ⟨bs, hbs_len, hbs⟩ := hmp
  exact dom_bytes_of_inRegion hV (r := 2) (by decide) hswp.1 (hbs_len ▸ hswp.2) hbs.symm

private theorem dom_m6SwpMem {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {as : List ArrayFieldTag}
    (hext : ext.length = 288) (hl : ArrLensOk h as vs)
    (hrdata : ∀ a ∈ as, DataArrInRData ρ h a) (hswp : SwpSchedInRData ρ h) {mp : Mem 64}
    (hmp : (Eq (h.At (ρ.base 1 + 2304#64)) ⋆
      array64 ((ρ.base 1 + 2304#64) - 2304#64) ext ⋆ ArrSet h as vs ⋆
      swpSchedRegion h) mp) :
    ∀ a ∈ mp, inDom kissatRelocCfg ρ a := by
  intro a ha
  rcases sep_iff.mp hmp with ⟨mm6, mswp, hu, _, hmm6, hmswp⟩
  rw [← hu, union_eq, mem_union_iff] at ha
  rcases ha with ha | ha
  · exact dom_m6Mem hV hext hl hrdata hmm6 a ha
  · exact dom_swpSched hV hswp hmswp a ha

theorem memRel_vibesat_m6SwpMem_strip {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {h₁ : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {as : List ArrayFieldTag}
    (hext : ext.length = 288)
    (hl : ArrLensOk h₁ as vs) (hrdata : ∀ a ∈ as, DataArrInRData ρ₁ h₁ a)
    (hswp : SwpSchedInRData ρ₁ h₁)
    {Q_rem : Mem 64 → Prop}
    (h1 : ((Eq (h₁.At (ρ₁.base 1 + 2304#64)) ⋆
      array64 ((ρ₁.base 1 + 2304#64) - 2304#64) ext ⋆ ArrSet h₁ as vs ⋆
      swpSchedRegion h₁) ⋆ Q_rem) m₁) :
    let h₂ := relocateFullHdr h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    ∃ rf₁ rf₂ : Mem 64,
      Q_rem rf₁ ∧
      ((Eq (h₂.At (ρ₂.base 1 + 2304#64)) ⋆
        array64 ((ρ₂.base 1 + 2304#64) - 2304#64) ext ⋆ ArrSet h₂ as vs ⋆
        swpSchedRegion h₂) ⋆ Eq rf₂) m₂ ∧
      MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hvp3 := validPair_vibesat_to_kissat hvp
  have hl2 : ArrLensOk (relocateFullHdr h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) as vs :=
    arrLensOk_relocate h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2) hl
  have hd2 : ∀ a ∈ as,
      DataArrInRData ρ₂ (relocateFullHdr h₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) a := fun a ha =>
    DataArrInRData.relocate hvp3 (hrdata a ha)
  have hswp2 := SwpSchedInRData.relocate hvp3 hswp
  exact memRel_vibesat_lift012 hvp hm
    (fun _ hmp => dom_m6SwpMem hvp.valid₁ hext hl hrdata hswp hmp)
    (fun _ hmp => dom_m6SwpMem hvp.valid₂ hext hl2 hd2 hswp2 hmp)
    (fun hm0' h1_0' => memRel_m6SwpMem_strip hvp3 hm0' hext hl hrdata hswp h1_0') h1

theorem memRel_vibesat_wmMem_false_strip {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {sw : BitVec 64} {ext : List (BitVec 64)} (hext : ext.length = 288)
    {Q_rem : Mem 64 → Prop}
    (h1 : (wmMem false (ρ₁.base 1 + 2304#64) sw ext ⋆ Q_rem) m₁) :
    ∃ rf₁ rf₂ : Mem 64,
      Q_rem rf₁ ∧
      (wmMem false (ρ₂.base 1 + 2304#64) sw ext ⋆ Eq rf₂) m₂ ∧
      MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hvp3 := validPair_vibesat_to_kissat hvp
  have dom_wm : ∀ ρ : Placement, ValidPlacement vibesatRelocCfg ρ → ∀ mp,
      wmMem false (ρ.base 1 + 2304#64) sw ext mp →
      ∀ a ∈ mp, inDom kissatRelocCfg ρ a := by
    intro ρ hV mp hmp a ha
    have hsub : (ρ.base 1 + 2304#64) - BitVec.ofNat 64 m6ExtBytes = ρ.base 1 := by
      change (ρ.base 1 + 2304#64) - 2304#64 = ρ.base 1
      exact Det.BoundaryKit.bv64_add_sub_cancel (ρ.base 1) 2304#64
    have hadd : (ρ.base 1 + 2304#64) + m6SwitchedOff =
        ρ.base 1 + BitVec.ofNat 64 2864 := by
      change (ρ.base 1 + 2304#64) + 560#64 = ρ.base 1 + 2864#64
      rw [BitVec.add_assoc]; rfl
    simp only [wmMem, Bool.false_eq_true, ↓reduceIte, hsub, hadd] at hmp
    rcases sep_iff.mp hmp with ⟨ma, mc, hu, _, hma, hmc⟩
    rw [← hu, union_eq, mem_union_iff] at ha
    rcases ha with ha_e | ha_s
    · exact dom_array64_m6ext hV hext hma a ha_e
    · exact dom_bytes_region1 hV (off := 2864) (by rw [Int.toBytes_length]; decide) hmc a ha_s
  exact memRel_vibesat_lift012 hvp hm (dom_wm ρ₁ hvp.valid₁) (dom_wm ρ₂ hvp.valid₂)
    (fun hm0' h1_0' => memRel_wmMem_false_strip hvp3 hm0' hext h1_0') h1

/-! ## 3. Region-`{3, 4}` Erasure & `WasmMemInv` Stripping (`memRel_wasmMemInv_strip`) -/

private theorem mem_At_erase_union {m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (hfit : bs.length ≤ 2 ^ 64)
    (hget : ∀ (i : Nat) (hi : i < bs.length), m.get? (p + BitVec.ofNat 64 i) = some bs[i]) :
    (bs.At p).union (m.filter fun k _ => decide (k ∉ bs.At p)) = m := by
  apply Std.ExtHashMap.ext_getElem?; intro a
  rw [union_eq, getElem?_union]
  by_cases ha : a ∈ bs.At p
  · rw [mem_At_iff] at ha; rcases ha with ⟨i, hi, rfl⟩
    have hga : (bs.At p)[p + BitVec.ofNat 64 i]? = some bs[i] := by
      rw [← Std.ExtHashMap.get?_eq_getElem?,
        get?_At_idx bs p i (Nat.lt_of_lt_of_le hi hfit) hfit, List.getElem?_eq_getElem hi]
    have hnot : p + BitVec.ofNat 64 i ∉ m.filter fun k _ => decide (k ∉ bs.At p) := fun hmem =>
      (decide_eq_true_eq.mp (mem_filter_iff.mp hmem).2) ((mem_At_iff bs p _).mpr ⟨i, hi, rfl⟩)
    rw [hga, Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or]
    exact (hget i hi).symm
  · rw [Std.ExtHashMap.getElem?_eq_none ha, Option.or_none]
    change (m.filter fun k _ => decide (k ∉ bs.At p)).get? a = m.get? a
    rw [get?_filter_eq, decide_eq_true ha]; rfl

private theorem mem_At_erase_disj (m : Mem 64) (p : BitVec 64) (bs : List UInt8) :
    (bs.At p).inter (m.filter fun k _ => decide (k ∉ bs.At p)) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]
  intro a; rw [inter_eq, mem_inter_iff]; rintro ⟨h1, h2⟩
  exact decide_eq_true_eq.mp (mem_filter_iff.mp h2).2 h1

private theorem in_At_region_iff {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {r : RegionId} (hr5 : r < 5) {off : Nat} {bs : List UInt8}
    (hsz_r : off + bs.length ≤ ρ.size r)
    {r' : RegionId} (hr' : r' < vibesatRelocCfg.numRegions)
    {off' : Nat} (hoff' : off' < ρ.size r') :
    ρ.base r' + BitVec.ofNat 64 off' ∈ bs.At (ρ.base r + BitVec.ofNat 64 off) ↔
      (r' = r ∧ off ≤ off' ∧ off' < off + bs.length) := by
  rw [mem_At_iff]; constructor
  · rintro ⟨i, hi, heq⟩; rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at heq
    have hoff_i : off + i < ρ.size r := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hsz_r
    by_cases hreq : r' = r
    · subst hreq
      have hinj := hV.add_ofNat_inj hr'
        (Nat.le_trans (Nat.le_of_lt hoff') (Nat.le_add_right _ _))
        (Nat.le_trans (Nat.le_of_lt hoff_i) (Nat.le_add_right _ _)) heq
      exact ⟨rfl, hinj.symm ▸ Nat.le_add_right off i, hinj.symm ▸ Nat.add_lt_add_left hi off⟩
    · exact False.elim (hV.disjoint r' hr' r hr5 hreq (ρ.base r' + BitVec.ofNat 64 off')
        ⟨off', hoff', rfl⟩ ⟨off + i, hoff_i, heq⟩)
  · rintro ⟨rfl, hlo, hhi⟩
    exact ⟨off' - off, Nat.sub_lt_left_of_lt_add hlo hhi, by
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, Nat.add_sub_of_le hlo]⟩

private theorem memRel_erase_vibesat34 {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr3 : 3 ≤ r) (hr5 : r < 5)
    {off : Nat} {bs₁ bs₂ : List UInt8}
    (hlen : bs₁.length = bs₂.length) (hoff : off + bs₁.length ≤ ρ₁.size r)
    (hget2 : ∀ (i : Nat) (hi : i < bs₂.length),
      m₂.get? ((ρ₂.base r + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) = some bs₂[i])
    (hptr34 : r = 4 → (off = 0 ∧ bs₁.length = 8) ∨ 8 ≤ off)
    {Q_rem : Mem 64 → Prop}
    (h1 : (Eq (bs₁.At (ρ₁.base r + BitVec.ofNat 64 off)) ⋆ Q_rem) m₁) :
    ∃ rf₁ rf₂ : Mem 64,
      Q_rem rf₁ ∧
      (Eq (bs₂.At (ρ₂.base r + BitVec.ofNat 64 off)) ⋆ Eq rf₂) m₂ ∧
      MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  let p₁ := ρ₁.base r + BitVec.ofNat 64 off
  let p₂ := ρ₂.base r + BitVec.ofNat 64 off
  rw [sep_iff] at h1
  rcases h1 with ⟨_, rf₁, hu1, hdj1, hm1_at, hqrem⟩
  subst hm1_at
  have hfit₁ : bs₁.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hoff) (Nat.le_add_left _ _))
      (region_fit hvp.valid₁ hr5))
  have hsz := hvp.sameSize r hr5
  have hsz2r : off + bs₂.length ≤ ρ₂.size r := by rw [← hlen, ← hsz]; exact hoff
  let rf₂ : Mem 64 := m₂.filter fun k _ => decide (k ∉ bs₂.At p₂)
  have hr1_out : ∀ p, p ∉ bs₁.At p₁ → rf₁.get? p = m₁.get? p := fun p hp => by
    rw [← hu1, get?_union_eq, get?_eq_none_of_not_mem hp, Option.or_none]
  have hr1_in : ∀ p, p ∈ bs₁.At p₁ → rf₁.get? p = none := fun p hp =>
    get?_eq_none_of_not_mem (not_mem_of_disj hdj1 hp)
  have hr2_out : ∀ p, p ∉ bs₂.At p₂ → rf₂.get? p = m₂.get? p := fun p hp => by
    dsimp only [rf₂]; rw [get?_filter_eq, decide_eq_true hp]; rfl
  have hr2_in : ∀ p, p ∈ bs₂.At p₂ → rf₂.get? p = none := fun p hp =>
    get?_eq_none_of_not_mem (fun hmem => decide_eq_true_eq.mp (mem_filter_iff.mp hmem).2 hp)
  have hband_cases : ∀ {r' : RegionId} (hr' : r' < vibesatRelocCfg.numRegions)
      {off' : Nat} (hoff' : off' < ρ₁.size r'),
      (rf₁.get? (ρ₁.base r' + BitVec.ofNat 64 off') = none ∧
       rf₂.get? (ρ₂.base r' + BitVec.ofNat 64 off') = none) ∨
      (rf₁.get? (ρ₁.base r' + BitVec.ofNat 64 off') =
         m₁.get? (ρ₁.base r' + BitVec.ofNat 64 off') ∧
       rf₂.get? (ρ₂.base r' + BitVec.ofNat 64 off') =
         m₂.get? (ρ₂.base r' + BitVec.ofNat 64 off')) := by
    intro r' hr' off' hoff'
    have hsz' := hvp.sameSize r' hr'
    by_cases hband : r' = r ∧ off ≤ off' ∧ off' < off + bs₁.length
    · exact .inl ⟨hr1_in _ ((in_At_region_iff hvp.valid₁ hr5 hoff hr' hoff').mpr hband),
        hr2_in _ ((in_At_region_iff hvp.valid₂ hr5 hsz2r hr' (hsz' ▸ hoff')).mpr (hlen ▸ hband))⟩
    · refine .inr ⟨hr1_out _ fun h => hband ((in_At_region_iff hvp.valid₁ hr5 hoff hr' hoff').mp h),
        hr2_out _ fun h => ?_⟩
      exact hband (hlen.symm ▸ (in_At_region_iff hvp.valid₂ hr5 hsz2r hr' (hsz' ▸ hoff')).mp h)
  have hmem_rel : MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ :=
    { dom₁ := fun p hp => by
        by_cases h : p ∈ bs₁.At p₁
        · rw [hr1_in p h] at hp; cases hp
        · rw [hr1_out p h] at hp; exact hm.dom₁ p hp
      dom₂ := fun p hp => by
        by_cases h : p ∈ bs₂.At p₂
        · rw [hr2_in p h] at hp; cases hp
        · rw [hr2_out p h] at hp; exact hm.dom₂ p hp
      mappedEq := fun r' hr' off' hoff' => by
        rcases hband_cases hr' hoff' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact hm.mappedEq r' hr' off' hoff'
      scalarBytes := fun r' hr' off' hoff' hsc => by
        rcases hband_cases hr' hoff' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact hm.scalarBytes r' hr' off' hoff' hsc
      ptrSlots := fun r' hr' sd hsd q hq v₁ v₂ hl1 hl2 => by
        have hr_disj_load : ∀ hne : r' ≠ r, ∀ hbd : 8 * q + 8 ≤ ρ₁.size r',
            ValRel vibesatRelocCfg ρ₁ ρ₂ (.ofCellKind (sd.slotKind q)) i64 v₁ v₂ := by
          intro hne hbd
          have hsz' := hvp.sameSize r' hr'
          have hl1' : loadVal m₁ i64 (ρ₁.base r' + BitVec.ofNat 64 (8 * q)) = some v₁ :=
            (loadVal_congr fun k hk => by
              refine hr1_out _ fun hmem => ?_
              rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at hmem
              exact hne ((in_At_region_iff hvp.valid₁ hr5 hoff hr'
                (slot_byte_lt hk hbd)).mp hmem).1).symm.trans hl1
          have hl2' : loadVal m₂ i64 (ρ₂.base r' + BitVec.ofNat 64 (8 * q)) = some v₂ :=
            (loadVal_congr fun k hk => by
              refine hr2_out _ fun hmem => ?_
              rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at hmem
              exact hne ((in_At_region_iff hvp.valid₂ hr5 hsz2r hr'
                (slot_byte_lt hk (hsz' ▸ hbd))).mp hmem).1).symm.trans hl2
          exact hm.ptrSlots r' hr' sd hsd q hq v₁ v₂ hl1' hl2'
        rcases eq_0_1_2_3_4_of_lt5 hr' with rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · cases hsd
          exact hr_disj_load (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr3))
            (Nat.le_trans (StructDesc.slotKind_ne_scal_bounds hq)
              (hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl))
        · cases hsd
        · cases hsd
        · cases hsd
          have hq0 : q = 0 := by
            rcases eq_0_1_2_of_lt3
                (lt3_of_mul8_add8_le24 (StructDesc.slotKind_ne_scal_bounds hq)) with
              rfl | rfl | rfl
            · rfl
            · exact absurd rfl hq
            · exact absurd rfl hq
          subst hq0
          have hsz4 : 24 ≤ ρ₁.size 4 := hvp.valid₁.structSize 4 (by decide) vmCtxDesc rfl
          by_cases hreq : 4 = r
          · have hr4 : r = 4 := hreq.symm
            rcases hptr34 hr4 with ⟨hoff0, hbs8⟩ | hge8
            · subst hr4; subst hoff0
              have hin1 : ρ₁.base 4 + BitVec.ofNat 64 0 ∈ bs₁.At p₁ :=
                (in_At_region_iff hvp.valid₁ hr5 hoff (by decide)
                  (off' := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 24) hsz4)).mpr
                  ⟨rfl, Nat.le_refl _, by rw [Nat.zero_add, hbs8]; decide⟩
              obtain ⟨bsl, hlb⟩ := loadVal_some_loadBytes hl1
              have hget := (loadBytes_eq_some_iff.mp hlb).2 0 (by decide)
              rw [Nat.mul_zero, BitVec.add_zero, BitVec.add_zero] at hget
              change rf₁.get? (ρ₁.base 4) = _ at hget
              have hin1' : ρ₁.base 4 ∈ bs₁.At p₁ := by
                rw [← BitVec.add_zero (ρ₁.base 4)]; exact hin1
              rw [hr1_in _ hin1', List.getElem?_eq_getElem (by
                rw [(loadBytes_eq_some_iff.mp hlb).1]; decide)] at hget
              exact (Option.some_ne_none _ hget.symm).elim
            · have hsz4' := hvp.sameSize 4 (by decide)
              have h8le : 8 * 0 + 8 ≤ ρ₁.size 4 := Nat.le_trans (by decide : 8 * 0 + 8 ≤ 24) hsz4
              have hl1' : loadVal m₁ i64 (ρ₁.base 4 + BitVec.ofNat 64 (8 * 0)) = some v₁ :=
                (loadVal_congr fun k hk => by
                  refine hr1_out _ fun hmem => ?_
                  rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at hmem
                  have hm' := (in_At_region_iff hvp.valid₁ hr5 hoff (by decide)
                    (off' := 8 * 0 + k) (slot_byte_lt hk h8le)).mp hmem
                  exact Nat.not_lt_of_ge (Nat.le_trans hge8 hm'.2.1)
                    (by rw [Nat.mul_zero, Nat.zero_add]; exact hk)).symm.trans hl1
              have hl2' : loadVal m₂ i64 (ρ₂.base 4 + BitVec.ofNat 64 (8 * 0)) = some v₂ :=
                (loadVal_congr fun k hk => by
                  refine hr2_out _ fun hmem => ?_
                  rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at hmem
                  have hm' := (in_At_region_iff hvp.valid₂ hr5 hsz2r (by decide)
                    (off' := 8 * 0 + k) (slot_byte_lt hk (hsz4' ▸ h8le))).mp hmem
                  exact Nat.not_lt_of_ge (Nat.le_trans hge8 hm'.2.1)
                    (by rw [Nat.mul_zero, Nat.zero_add]; exact hk)).symm.trans hl2
              exact hm.ptrSlots 4 hr' vmCtxDesc rfl 0 hq v₁ v₂ hl1' hl2'
          · exact hr_disj_load hreq (Nat.le_trans (by decide : 8 * 0 + 8 ≤ 24) hsz4)
      fieldRanges₁ := fun _ hr' _ hsd _ hfr => vibesat_fieldRanges_absurd hr' hsd hfr
      fieldRanges₂ := fun _ hr' _ hsd _ hfr => vibesat_fieldRanges_absurd hr' hsd hfr }
  exact ⟨rf₁, rf₂, hqrem, sep_iff.mpr ⟨bs₂.At p₂, rf₂,
    mem_At_erase_union (hlen ▸ hfit₁) hget2, mem_At_erase_disj m₂ p₂ bs₂, rfl, rfl⟩, hmem_rel⟩

private theorem toBytes8_ofBytes_ofInt_bl {bs : List UInt8} (hlen : bs.length = 8) :
    Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt = bs := by
  have h1 : Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt =
      Int.toBytes 8 (Int.ofBytes bs) := by
    rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := Int.ofBytes bs)]
    congr 1
    simp only [Int.take, BitVec.toInt_eq_msb_cond]
    have hpos : (0 : Int) < 2 ^ 64 := by decide
    have hx : ((BitVec.ofInt 64 (Int.ofBytes bs)).toNat : Int) =
        Int.ofBytes bs % (2 ^ 64 : Int) := by
      rw [BitVec.toNat_ofInt]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
    rw [hx]
    have hpow : (2 : Int) ^ (8 * 8) = (2 : Int) ^ 64 := rfl
    rw [hpow]
    cases (BitVec.ofInt 64 (Int.ofBytes bs)).msb
    · exact Int.emod_emod _ _
    · change (Int.ofBytes bs % 2 ^ 64 - ((2 ^ 64 : Nat) : Int)) % 2 ^ 64 = _
      rw [Int.natCast_pow]
      change (Int.ofBytes bs % 2 ^ 64 - 2 ^ 64) % 2 ^ 64 = _
      rw [Int.sub_emod_right, Int.emod_emod]
  rw [h1, ← hlen, Int.toBytes_ofBytes_all]

private theorem vmCtxDesc_isScalarByte_ge8 {off : Nat} (hlo : 8 ≤ off) (hhi : off < 24) :
    vibesatRelocCfg.isScalarByte 4 off = true := by
  have hall : (List.range 24).all
      (fun k => decide (k < 8) || vibesatRelocCfg.isScalarByte 4 k) = true := rfl
  have hk := List.all_eq_true.mp hall off (List.mem_range.mpr hhi)
  have hlt : decide (off < 8) = false := decide_eq_false (Nat.not_lt_of_ge hlo)
  rw [hlt, Bool.false_or] at hk
  exact hk

private theorem memRel_cell64_vibesat4 {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {off : Nat} {v₁ v₂ : BitVec 64}
    (hoff : off + 8 ≤ 24)
    (hcas : (off = 0 ∧ v₁ = ρ₁.base 3 ∧ v₂ = ρ₂.base 3) ∨ (8 ≤ off ∧ v₂ = v₁))
    {Q_rem : Mem 64 → Prop} (h1 : (cell64 (ρ₁.base 4 + BitVec.ofNat 64 off) v₁ ⋆ Q_rem) m₁) :
    ∃ rf₁ rf₂ : Mem 64,
      Q_rem rf₁ ∧
      (cell64 (ρ₂.base 4 + BitVec.ofNat 64 off) v₂ ⋆ Eq rf₂) m₂ ∧
      MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hsz4₁ : 24 ≤ ρ₁.size 4 := hvp.valid₁.structSize 4 (by decide) vmCtxDesc rfl
  have hlen1 : (Int.toBytes 8 v₁.toInt).length = 8 := Int.toBytes_length 8 v₁.toInt
  have hlen2 : (Int.toBytes 8 v₂.toInt).length = 8 := Int.toBytes_length 8 v₂.toInt
  have hfit1 : (Int.toBytes 8 v₁.toInt).length ≤ 2 ^ 64 := by rw [hlen1]; decide
  have hm1_get : ∀ (i : Nat) (hi : i < 8),
      m₁.get? ((ρ₁.base 4 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) =
        some ((Int.toBytes 8 v₁.toInt)[i]'(hlen1.symm ▸ hi)) :=
    fun i hi => get?_At_of_sep h1 hfit1 (hlen1.symm ▸ hi)
  have hget2 : ∀ (i : Nat) (hi : i < (Int.toBytes 8 v₂.toInt).length),
      m₂.get? ((ρ₂.base 4 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) =
        some (Int.toBytes 8 v₂.toInt)[i] := by
    rcases hcas with ⟨rfl, rfl, rfl⟩ | ⟨h8, rfl⟩
    · have h1_load : loadVal m₁ i64 (ρ₁.base 4 + BitVec.ofNat 64 (8 * 0)) = some (ρ₁.base 3) := by
        rw [Nat.mul_zero, BitVec.add_zero]
        exact loadVal_cell64 (cell64_add0_eq (ρ₁.base 4) (ρ₁.base 3) ▸ h1)
      have hm2_some : (m₂.loadBytes (ρ₂.base 4 + BitVec.ofNat 64 (8 * 0)) 8).isSome := by
        rw [loadBytes_isSome_iff]; intro k hk
        rw [Nat.mul_zero, BitVec.add_zero]
        have h1k := hm1_get k hk
        change m₁.get? ((ρ₁.base 4 + 0#64) + BitVec.ofNat 64 k) = _ at h1k
        rw [BitVec.add_zero] at h1k
        exact (hm.mappedEq 4 (by decide) k
          (Nat.lt_of_lt_of_le hk (Nat.le_trans (by decide : 8 ≤ 24) hsz4₁))).mp
          (by rw [h1k]; rfl)
      rcases Option.isSome_iff_exists.mp hm2_some with ⟨bs2, hbs2⟩
      let w₂ := BitVec.ofInt 64 (Int.ofBytes bs2)
      have h2_load : loadVal m₂ i64 (ρ₂.base 4 + BitVec.ofNat 64 (8 * 0)) = some w₂ :=
        loadVal_i64_of_loadBytes hbs2
      have hq0 : vmCtxDesc.slotKind 0 ≠ .scal := by decide
      have hvr := hm.ptrSlots 4 (by decide) vmCtxDesc rfl 0 hq0 (ρ₁.base 3) w₂ h1_load h2_load
      have hsk0 : vmCtxDesc.slotKind 0 = .ptr 3 true := rfl
      rw [hsk0] at hvr
      obtain ⟨_, _, moff, _, hmoff_le, hbase1, hbase2⟩ := hvr
      have hmoff_bv : BitVec.ofNat 64 moff = 0#64 := by
        rw [← Det.BoundaryKit.bv64_add_sub_cancel_left (ρ₁.base 3) (BitVec.ofNat 64 moff),
          ← hbase1, BitVec.sub_self]
      have hw2_eq : w₂ = ρ₂.base 3 := by rw [hbase2, hmoff_bv, BitVec.add_zero]
      have hbs2_info := loadBytes_eq_some_iff.mp hbs2
      have hbs2_eq : Int.toBytes 8 (ρ₂.base 3).toInt = bs2 := by
        rw [← hw2_eq]; exact toBytes8_ofBytes_ofInt_bl hbs2_info.1
      intro i hi
      have hg := hbs2_info.2 i (hlen2 ▸ hi)
      rw [Nat.mul_zero, BitVec.add_zero, ← hbs2_eq, List.getElem?_eq_getElem hi] at hg
      change m₂.get? ((ρ₂.base 4 + 0#64) + BitVec.ofNat 64 i) = _
      rw [BitVec.add_zero]; exact hg
    · intro i hi
      have hi8 : i < 8 := hlen2 ▸ hi
      have hlt24 : off + i < 24 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi8 off) hoff
      have hsc := vmCtxDesc_isScalarByte_ge8 (Nat.le_trans h8 (Nat.le_add_right off i)) hlt24
      have hm_eq := hm.scalarBytes 4 (by decide) (off + i) (Nat.lt_of_lt_of_le hlt24 hsz4₁) hsc
      rw [← LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
        ← LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at hm_eq
      rw [← hm_eq, hm1_get i hi8]
  refine memRel_erase_vibesat34 hvp hm (by decide) (by decide)
    (by rw [hlen1, hlen2]) (by rw [hlen1]; exact Nat.le_trans hoff hsz4₁) hget2
    (fun _ => by
      rcases hcas with ⟨rfl, _⟩ | ⟨h8, _⟩
      · exact .inl ⟨rfl, hlen1⟩
      · exact .inr h8) h1

theorem memRel_wasmMemInv_strip {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {vmCtx₁ vmCtx₂ memBase₁ memLen memCap : BitVec 64}
    (hvr : ValRel vibesatRelocCfg ρ₁ ρ₂ (.optHdr 4 0) i64 vmCtx₁ vmCtx₂)
    (hmb : vmCtx₁ ≠ 0#64 → memBase₁ = ρ₁.base 3 ∧ memCap.toNat ≤ ρ₁.size 3)
    {Q_rem : Mem 64 → Prop}
    (h1 : WasmMemInv (vmCtx₁ != 0#64) vmCtx₁ memBase₁ memLen memCap Q_rem m₁) :
    ∃ rf₁ rf₂ : Mem 64,
      Q_rem rf₁ ∧
      WasmMemInv (vmCtx₂ != 0#64) vmCtx₂
        (if vmCtx₁ = 0#64 then memBase₁ else ρ₂.base 3) memLen memCap (Eq rf₂) m₂ ∧
      MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  by_cases hv : vmCtx₁ = 0#64
  · have hv2 : vmCtx₂ = 0#64 := by
      rcases hvr with ⟨_, ⟨_, hv2_0⟩ | ⟨_, h1nz, _⟩⟩
      · exact hv2_0
      · exfalso; rw [hv, BitVec.add_zero] at h1nz
        exact hvp.valid₁.nonnull 4 (by decide) h1nz.symm
    have hb1 : (vmCtx₁ != 0#64) = false := bne_eq_false_iff_eq.mpr hv
    have hb2 : (vmCtx₂ != 0#64) = false := bne_eq_false_iff_eq.mpr hv2
    rw [hb1] at h1
    rw [hb2]
    simp only [hv, ↓reduceIte]
    exact ⟨m₁, m₂, h1, rfl, hm⟩
  · obtain ⟨rfl, hcap⟩ := hmb hv
    have hv12 : vmCtx₁ = ρ₁.base 4 ∧ vmCtx₂ = ρ₂.base 4 := by
      rcases hvr with ⟨_, ⟨h10, _⟩ | ⟨_, h1e, h2e⟩⟩
      · exact absurd h10 hv
      · rw [BitVec.add_zero] at h1e h2e; exact ⟨h1e, h2e⟩
    rcases hv12 with ⟨rfl, rfl⟩
    have hb1 : (ρ₁.base 4 != 0#64) = true := bne_iff_ne.mpr (hvp.valid₁.nonnull 4 (by decide))
    have hb2 : (ρ₂.base 4 != 0#64) = true := bne_iff_ne.mpr (hvp.valid₂.nonnull 4 (by decide))
    simp only [WasmMemInv, hb1, hb2, ↓reduceIte, hv] at h1 ⊢
    rcases h1 with ⟨hle, hsep⟩
    have hsep0 := sep_assoc5_l hsep
    rw [← cell64_add0_eq (ρ₁.base 4) (ρ₁.base 3)] at hsep0
    obtain ⟨rf1a, rf2a, hrem_a, hm2a, hma⟩ :=
      memRel_cell64_vibesat4 hvp hm (off := 0) (v₁ := ρ₁.base 3) (v₂ := ρ₂.base 3)
        (by decide) (.inl ⟨rfl, rfl, rfl⟩) hsep0
    obtain ⟨rf1b, rf2b, hrem_b, hm2b, hmb_r⟩ :=
      memRel_cell64_vibesat4 hvp hma (off := 8) (v₁ := memLen) (v₂ := memLen)
        (by decide) (.inr ⟨by decide, rfl⟩) hrem_a
    obtain ⟨rf1c, rf2c, hrem_c, hm2c, hmc_r⟩ :=
      memRel_cell64_vibesat4 hvp hmb_r (off := 16) (v₁ := memCap) (v₂ := memCap)
        (by decide) (.inr ⟨by decide, rfl⟩) hrem_b
    obtain ⟨bs1, hbl1, hrem_bs⟩ := region_sep_elim hrem_c
    have hfit1 : bs1.length ≤ 2 ^ 64 :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt
        (Nat.le_trans (hbl1 ▸ hcap) (Nat.le_add_left _ _)) (region_fit hvp.valid₁ (by decide)))
    have hm2_some : (rf2c.loadBytes (ρ₂.base 3) memCap.toNat).isSome := by
      rw [loadBytes_isSome_iff]; intro k hk
      have hget1 := get?_At_of_sep hrem_bs hfit1 (hbl1.symm ▸ hk)
      exact (hmc_r.mappedEq 3 (by decide) k (Nat.lt_of_lt_of_le hk hcap)).mp (by rw [hget1]; rfl)
    rcases Option.isSome_iff_exists.mp hm2_some with ⟨bs2, hbs2⟩
    have hbs2_info := loadBytes_eq_some_iff.mp hbs2
    rw [← at_add0_eq bs1 (ρ₁.base 3)] at hrem_bs
    obtain ⟨rf1, rf2, hQ, hrf2c, hm_fin⟩ :=
      memRel_erase_vibesat34 hvp hmc_r (r := 3) (by decide) (by decide) (off := 0)
        (bs₁ := bs1) (bs₂ := bs2) (hbl1.trans hbs2_info.1.symm)
        (by rw [Nat.zero_add, hbl1]; exact hcap)
        (fun i hi => by
          have hg := hbs2_info.2 i (hbs2_info.1 ▸ hi)
          rw [List.getElem?_eq_getElem hi] at hg
          change rf2c.get? ((ρ₂.base 3 + 0#64) + BitVec.ofNat 64 i) = _
          rw [BitVec.add_zero]; exact hg)
        (fun h4 => by cases h4) hrem_bs
    rw [at_add0_eq bs2 (ρ₂.base 3)] at hrf2c
    have hreg2 : (region (ρ₂.base 3) memCap.toNat ⋆ Eq rf2) rf2c :=
      sep_mono (fun _ hf => ⟨bs2, hbs2_info.1, hf.symm⟩) hrf2c
    have hm2c' := sep_mono_r (fun _ (hx : rf2c = _) => hx ▸ hreg2) hm2c
    have hm2b' := sep_mono_r (fun _ (hx : rf2b = _) => hx ▸ hm2c') hm2b
    rw [cell64_add0_eq (ρ₂.base 4) (ρ₂.base 3)] at hm2a
    have hm2a' := sep_mono_r (fun _ (hx : rf2a = _) => hx ▸ hm2b') hm2a
    exact ⟨rf1, rf2, hQ, ⟨hle, sep_assoc5_r hm2a'⟩, hm_fin⟩

end

end LeanQbe.T.Examples.Vibesat.DetReloc
