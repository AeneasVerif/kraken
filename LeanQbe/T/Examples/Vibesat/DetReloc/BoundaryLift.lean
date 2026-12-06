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
import LeanQbe.T.Logic.ProofKit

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

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.ProofKit
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.DetReloc

@[expose] public section

private theorem vibesat_totalRegionSize_ge (ρ : Placement) :
    totalRegionSize kissatRelocCfg ρ ≤ totalRegionSize vibesatRelocCfg ρ := by
  have hrk : List.range kissatRelocCfg.numRegions = [0, 1, 2] := rfl
  have hrv : List.range vibesatRelocCfg.numRegions = [0, 1, 2, 3, 4] := rfl
  simp only [totalRegionSize, hrk, hrv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem validPlacement_vibesat_to_kissat {ρ : Placement}
    (hV : ValidPlacement vibesatRelocCfg ρ) :
    ValidPlacement kissatRelocCfg ρ :=
  { nonnull := fun r hr => hV.nonnull r (by change r < 3 at hr; change r < 5; omega)
    alignBound := fun r hr => by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by change r < 3 at hr; omega) with rfl | rfl | rfl
      · exact hV.alignBound 0 (by decide)
      · exact hV.alignBound 1 (by decide)
      · exact hV.alignBound 2 (by decide)
    aligned := fun r hr => by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by change r < 3 at hr; omega) with rfl | rfl | rfl
      · exact hV.aligned 0 (by decide)
      · exact hV.aligned 1 (by decide)
      · exact hV.aligned 2 (by decide)
    structSize := fun r hr sd hsd => by
      have hr5 : r < vibesatRelocCfg.numRegions := by change r < 3 at hr; change r < 5; omega
      have hsd5 : vibesatRelocCfg.struct? r = some sd := by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by change r < 3 at hr; omega) with rfl | rfl | rfl <;>
          exact hsd
      exact hV.structSize r hr5 sd hsd5
    fits := fun r hr => hV.fits r (by change r < 3 at hr; change r < 5; omega)
    totalSize := Nat.lt_of_le_of_lt (vibesat_totalRegionSize_ge ρ) hV.totalSize
    disjoint := fun r1 hr1 r2 hr2 hne =>
      hV.disjoint r1 (by change r1 < 3 at hr1; change r1 < 5; omega)
        r2 (by change r2 < 3 at hr2; change r2 < 5; omega) hne }

theorem validPair_vibesat_to_kissat {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) :
    ValidPair kissatRelocCfg ρ₁ ρ₂ :=
  ⟨validPlacement_vibesat_to_kissat hvp.valid₁, validPlacement_vibesat_to_kissat hvp.valid₂,
    fun r hr => hvp.sameSize r (by change r < 3 at hr; change r < 5; omega)⟩

/-! ## 1. Region-`{0, 1, 2}` Projection & Unprojection (`memRel_vibesat_lift012`) -/

/-- Decidable membership predicate for regions `{0, 1, 2}` under `ρ`. -/
def inDom012B (ρ : Placement) (p : BitVec 64) : Bool :=
  decide ((p - ρ.base 0).toNat < ρ.size 0) ||
  decide ((p - ρ.base 1).toNat < ρ.size 1) ||
  decide ((p - ρ.base 2).toNat < ρ.size 2)

private theorem inRegion_iff_sub_toNat_lt {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {r : RegionId} (hr : r < 5) (p : BitVec 64) :
    inRegion ρ r p ↔ (p - ρ.base r).toNat < ρ.size r := by
  have hfit := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV.fits r hr)
  constructor
  · rintro ⟨off, hoff, rfl⟩
    have hsub : (ρ.base r + BitVec.ofNat 64 off) - ρ.base r = BitVec.ofNat 64 off := by
      bv_omega
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hoff
  · intro hlt
    refine ⟨(p - ρ.base r).toNat, hlt, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem inDom012B_iff {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ) (p : BitVec 64) :
    inDom012B ρ p = true ↔ inDom kissatRelocCfg ρ p := by
  simp only [inDom012B, Bool.or_eq_true, decide_eq_true_eq, inDom]
  constructor
  · rintro ((h0 | h1) | h2)
    · exact ⟨0, by decide, (inRegion_iff_sub_toNat_lt hV (by decide) p).mpr h0⟩
    · exact ⟨1, by decide, (inRegion_iff_sub_toNat_lt hV (by decide) p).mpr h1⟩
    · exact ⟨2, by decide, (inRegion_iff_sub_toNat_lt hV (by decide) p).mpr h2⟩
  · rintro ⟨r, hr, hin⟩
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · exact .inl (.inl ((inRegion_iff_sub_toNat_lt hV (by decide) p).mp hin))
    · exact .inl (.inr ((inRegion_iff_sub_toNat_lt hV (by decide) p).mp hin))
    · exact .inr ((inRegion_iff_sub_toNat_lt hV (by decide) p).mp hin)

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
    have hr'5 : r' < 5 := Nat.lt_trans hr'3 (by decide)
    have hne : r ≠ r' := fun heq => Nat.not_lt_of_ge hr3 (heq ▸ hr'3)
    exact hV.disjoint r hr5 r' hr'5 hne _ ⟨off, hoff, rfl⟩ hin

private theorem mem_filter_iff {m : Mem 64} {pred : BitVec 64 → Bool} {a : BitVec 64} :
    a ∈ (m.filter fun k _ => pred k) ↔ a ∈ m ∧ pred a = true := by
  simp only [Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.getElem?_filter,
    Std.ExtHashMap.getKey_eq]
  cases m[a]? with
  | none => simp
  | some v => cases pred a <;> simp

private theorem get?_filter_eq {m : Mem 64} {pred : BitVec 64 → Bool} {a : BitVec 64} :
    (m.filter fun k _ => pred k).get? a = if pred a then m.get? a else none := by
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_filter,
    Std.ExtHashMap.getKey_eq]
  cases m[a]? with
  | none => simp
  | some v => cases pred a <;> simp

private theorem partition012_union {m : Mem 64} {pred : BitVec 64 → Bool} :
    (m.filter fun k _ => pred k).union (m.filter fun k _ => !pred k) = m := by
  apply Std.ExtHashMap.ext_getElem?; intro a
  rw [union_eq, getElem?_union, ← Std.ExtHashMap.get?_eq_getElem?,
    ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
    get?_filter_eq, get?_filter_eq]
  cases pred a <;> cases m[a]? <;> simp

private theorem partition012_disjoint {m : Mem 64} {pred : BitVec 64 → Bool} :
    (m.filter fun k _ => pred k).inter (m.filter fun k _ => !pred k) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a ha
  rw [inter_eq, mem_inter_iff, mem_filter_iff, mem_filter_iff] at ha
  simp [ha.1.2] at ha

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
  | unbnd => exact ⟨Nat.lt_of_lt_of_le h.1 (by decide), h.2⟩
  | bnd lo sl => exact ⟨Nat.lt_of_lt_of_le h.1 (by decide), h.2⟩
  | strictInReg => exact ⟨Nat.lt_of_lt_of_le h.1 (by decide), h.2⟩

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
    | .scal => True := by
  by_cases hq : q < 432
  · have hall : (List.range 432).all (fun i =>
        match fullM6HdrDesc.slotKind i with
        | .ptr r _ | .optPtr r _ | .ptrSlack r _ => decide (r < 3)
        | .scal => true) = true := by t_kernel_rfl
    have hmem := List.all_eq_true.mp hall q (List.mem_range.mpr hq)
    cases hsk : fullM6HdrDesc.slotKind q with
    | scal => trivial
    | ptr r _ | optPtr r _ | ptrSlack r _ =>
      rw [hsk] at hmem; exact decide_eq_true_eq.mp hmem
  · have hscal : fullM6HdrDesc.slotKind q = .scal := by
      unfold StructDesc.slotKind
      have : ¬ (8 * q + 8 ≤ fullM6HdrDesc.size) := by dsimp [fullM6HdrDesc]; omega
      simp [this]
    rw [hscal]; trivial

theorem memRel_vibesat_project012 {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) {m₁ m₂ : Mem 64}
    (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂) :
    MemRel kissatRelocCfg ρ₁ ρ₂
      (m₁.filter fun p _ => inDom012B ρ₁ p)
      (m₂.filter fun p _ => inDom012B ρ₂ p) :=
  { dom₁ := fun p hp => by
      have hp' : p ∈ m₁.filter fun k _ => inDom012B ρ₁ k :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr
          (by simpa [Std.ExtHashMap.get?_eq_getElem?] using hp)
      exact (inDom012B_iff hvp.valid₁ p).mp (mem_filter_iff.mp hp').2
    dom₂ := fun p hp => by
      have hp' : p ∈ m₂.filter fun k _ => inDom012B ρ₂ k :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr
          (by simpa [Std.ExtHashMap.get?_eq_getElem?] using hp)
      exact (inDom012B_iff hvp.valid₂ p).mp (mem_filter_iff.mp hp').2
    mappedEq := fun r hr off hoff => by
      have hsz := hvp.sameSize r (by change r < 3 at hr; change r < 5; omega)
      rw [get?_filter_eq, get?_filter_eq,
        inDom012B_of_inRegion012 hvp.valid₁ hr hoff,
        inDom012B_of_inRegion012 hvp.valid₂ hr (hsz ▸ hoff)]
      exact hm.mappedEq r (by change r < 3 at hr; change r < 5; omega) off hoff
    scalarBytes := fun r hr off hoff hsc => by
      have hsz := hvp.sameSize r (by change r < 3 at hr; change r < 5; omega)
      rw [get?_filter_eq, get?_filter_eq,
        inDom012B_of_inRegion012 hvp.valid₁ hr hoff,
        inDom012B_of_inRegion012 hvp.valid₂ hr (hsz ▸ hoff)]
      have hsc5 : vibesatRelocCfg.isScalarByte r off = true := by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by change r < 3 at hr; omega) with rfl | rfl | rfl <;>
          exact hsc
      exact hm.scalarBytes r (by change r < 3 at hr; change r < 5; omega) off hoff hsc5
    ptrSlots := fun r hr sd hsd q hq v₁ v₂ hl1 hl2 => by
      have hrl : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
      have h1_eq : r = 1 := by
        rcases hrl with rfl | rfl | rfl
        · cases hsd
        · rfl
        · cases hsd
      subst h1_eq
      have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
      rw [hsd1, Option.some.injEq] at hsd; subst hsd
      have hbd := StructDesc.slotKind_ne_scal_bounds hq
      have hsz_1 : ρ₁.size 1 = ρ₂.size 1 := hvp.sameSize 1 (by decide)
      have hsz_bd := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
      have hl1' : loadVal m₁ i64 (ρ₁.base 1 + BitVec.ofNat 64 (8 * q)) = some v₁ :=
        loadVal_of_filter_agree (fun k hk => by
          rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, get?_filter_eq,
            inDom012B_of_inRegion012 hvp.valid₁ (by decide)
              (by dsimp [fullM6HdrDesc] at hbd hsz_bd; omega)]
          simp) hl1
      have hl2' : loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) = some v₂ :=
        loadVal_of_filter_agree (fun k hk => by
          rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, get?_filter_eq,
            inDom012B_of_inRegion012 hvp.valid₂ (by decide)
              (by dsimp [fullM6HdrDesc] at hbd hsz_bd; omega)]
          simp) hl2
      have hv5 := hm.ptrSlots 1 (by decide) fullM6HdrDesc rfl q hq v₁ v₂ hl1' hl2'
      have hvk : ∀ (ck : CellKind),
          (match ck with | .ptr r _ | .optPtr r _ | .ptrSlack r _ => r < 3 | .scal => True) →
          ValRel vibesatRelocCfg ρ₁ ρ₂ (RKind.ofCellKind ck) i64 v₁ v₂ →
          ValRel kissatRelocCfg ρ₁ ρ₂ (RKind.ofCellKind ck) i64 v₁ v₂ := by
        rintro (_ | ⟨rr, _ | _⟩ | ⟨rr, sl⟩ | ⟨rr, bnd⟩) hlt' hv <;>
          dsimp only [RKind.ofCellKind, ValRel] at hv ⊢
        · exact hv
        · exact ptrBndRel_vibesat_to_kissat hlt' hv
        · exact ptrBndRel_vibesat_to_kissat hlt' hv
        · exact ptrBndRel_vibesat_to_kissat hlt' hv
        · exact ⟨hlt', hv.2⟩
      exact hvk _ (fullM6HdrDesc_slot_lt3 q) hv5
    fieldRanges₁ := fun r hr sd hsd fr hfr => by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by change r < 3 at hr; omega) with rfl | rfl | rfl
      · cases hsd
      · have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
        rw [hsd1, Option.some.injEq] at hsd; subst hsd; cases hfr
      · cases hsd
    fieldRanges₂ := fun r hr sd hsd fr hfr => by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by change r < 3 at hr; omega) with rfl | rfl | rfl
      · cases hsd
      · have hsd1 : kissatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
        rw [hsd1, Option.some.injEq] at hsd; subst hsd; cases hfr
      · cases hsd }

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
  have h1_in : ∀ a, inDom012B ρ₁ a = false → rf1_0.get? a = none := fun a ha => by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none]
    intro hmem
    have hs : (rf1_0.get? a).isSome = true := by
      simpa [Std.ExtHashMap.get?_eq_getElem?] using
        Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmem
    have htrue := (inDom012B_iff hvp.valid₁ a).mpr (hrel0.dom₁ a hs)
    rw [htrue] at ha; cases ha
  have h2_in : ∀ a, inDom012B ρ₂ a = false → rf2_0.get? a = none := fun a ha => by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none]
    intro hmem
    have hs : (rf2_0.get? a).isSome = true := by
      simpa [Std.ExtHashMap.get?_eq_getElem?] using
        Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmem
    have htrue := (inDom012B_iff hvp.valid₂ a).mpr (hrel0.dom₂ a hs)
    rw [htrue] at ha; cases ha
  have hu_get : ∀ (ma mb : Mem 64) (p : BitVec 64),
      (ma.union mb).get? p = (mb.get? p).or (ma.get? p) := fun ma mb p => by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
      Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union]
  refine
    { dom₁ := fun p hp => by
        rw [hu_get] at hp
        cases h0 : rf1_0.get? p with
        | some v =>
          obtain ⟨r, hr, hin⟩ := hrel0.dom₁ p (by rw [h0]; rfl)
          exact ⟨r, by change r < 3 at hr; change r < 5; omega, hin⟩
        | none =>
          rw [h0, Option.or_none] at hp
          have hm1s : (m₁.get? p).isSome = true := by
            dsimp only [m1_34] at hp; rw [get?_filter_eq] at hp
            split at hp <;> simp_all
          exact hm.dom₁ p hm1s
      dom₂ := fun p hp => by
        rw [hu_get] at hp
        cases h0 : rf2_0.get? p with
        | some v =>
          obtain ⟨r, hr, hin⟩ := hrel0.dom₂ p (by rw [h0]; rfl)
          exact ⟨r, by change r < 3 at hr; change r < 5; omega, hin⟩
        | none =>
          rw [h0, Option.or_none] at hp
          have hm2s : (m₂.get? p).isSome = true := by
            dsimp only [m2_34] at hp; rw [get?_filter_eq] at hp
            split at hp <;> simp_all
          exact hm.dom₂ p hm2s
      mappedEq := fun r hr off hoff => by
        have hsz := hvp.sameSize r hr
        have hlt5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
          change r < 5 at hr; omega
        rcases hlt5 with rfl | rfl | rfl | rfl | rfl
        · rw [hu_get, hu_get, h1_out _ (inDom012B_of_inRegion012 hvp.valid₁ (by decide) hoff),
            h2_out _ (inDom012B_of_inRegion012 hvp.valid₂ (by decide) (hsz ▸ hoff)),
            Option.none_or, Option.none_or]
          exact hrel0.mappedEq 0 (by decide) off hoff
        · rw [hu_get, hu_get, h1_out _ (inDom012B_of_inRegion012 hvp.valid₁ (by decide) hoff),
            h2_out _ (inDom012B_of_inRegion012 hvp.valid₂ (by decide) (hsz ▸ hoff)),
            Option.none_or, Option.none_or]
          exact hrel0.mappedEq 1 (by decide) off hoff
        · rw [hu_get, hu_get, h1_out _ (inDom012B_of_inRegion012 hvp.valid₁ (by decide) hoff),
            h2_out _ (inDom012B_of_inRegion012 hvp.valid₂ (by decide) (hsz ▸ hoff)),
            Option.none_or, Option.none_or]
          exact hrel0.mappedEq 2 (by decide) off hoff
        · rw [hu_get, hu_get,
            h1_in _ (inDom012B_false_of_inRegion34 hvp.valid₁ (by decide) (by decide) hoff),
            h2_in _ (inDom012B_false_of_inRegion34 hvp.valid₂ (by decide) (by decide) (hsz ▸ hoff)),
            Option.or_none, Option.or_none]
          dsimp only [m1_34, m2_34]; rw [get?_filter_eq, get?_filter_eq,
            inDom012B_false_of_inRegion34 hvp.valid₁ (by decide) (by decide) hoff,
            inDom012B_false_of_inRegion34 hvp.valid₂ (by decide) (by decide) (hsz ▸ hoff)]
          exact hm.mappedEq 3 hr off hoff
        · rw [hu_get, hu_get,
            h1_in _ (inDom012B_false_of_inRegion34 hvp.valid₁ (by decide) (by decide) hoff),
            h2_in _ (inDom012B_false_of_inRegion34 hvp.valid₂ (by decide) (by decide) (hsz ▸ hoff)),
            Option.or_none, Option.or_none]
          dsimp only [m1_34, m2_34]; rw [get?_filter_eq, get?_filter_eq,
            inDom012B_false_of_inRegion34 hvp.valid₁ (by decide) (by decide) hoff,
            inDom012B_false_of_inRegion34 hvp.valid₂ (by decide) (by decide) (hsz ▸ hoff)]
          exact hm.mappedEq 4 hr off hoff
      scalarBytes := fun r hr off hoff hsc => by
        have hsz := hvp.sameSize r hr
        have hlt5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
          change r < 5 at hr; omega
        rcases hlt5 with rfl | rfl | rfl | rfl | rfl
        · rw [hu_get, hu_get, h1_out _ (inDom012B_of_inRegion012 hvp.valid₁ (by decide) hoff),
            h2_out _ (inDom012B_of_inRegion012 hvp.valid₂ (by decide) (hsz ▸ hoff)),
            Option.none_or, Option.none_or]
          exact hrel0.scalarBytes 0 (by decide) off hoff rfl
        · rw [hu_get, hu_get, h1_out _ (inDom012B_of_inRegion012 hvp.valid₁ (by decide) hoff),
            h2_out _ (inDom012B_of_inRegion012 hvp.valid₂ (by decide) (hsz ▸ hoff)),
            Option.none_or, Option.none_or]
          have hsc3 : kissatRelocCfg.isScalarByte 1 off = true := by
            have : vibesatRelocCfg.struct? 1 = kissatRelocCfg.struct? 1 := rfl
            simpa [RelocCfg.isScalarByte, this] using hsc
          exact hrel0.scalarBytes 1 (by decide) off hoff hsc3
        · rw [hu_get, hu_get, h1_out _ (inDom012B_of_inRegion012 hvp.valid₁ (by decide) hoff),
            h2_out _ (inDom012B_of_inRegion012 hvp.valid₂ (by decide) (hsz ▸ hoff)),
            Option.none_or, Option.none_or]
          exact hrel0.scalarBytes 2 (by decide) off hoff rfl
        · rw [hu_get, hu_get,
            h1_in _ (inDom012B_false_of_inRegion34 hvp.valid₁ (by decide) (by decide) hoff),
            h2_in _ (inDom012B_false_of_inRegion34 hvp.valid₂ (by decide) (by decide) (hsz ▸ hoff)),
            Option.or_none, Option.or_none]
          dsimp only [m1_34, m2_34]; rw [get?_filter_eq, get?_filter_eq,
            inDom012B_false_of_inRegion34 hvp.valid₁ (by decide) (by decide) hoff,
            inDom012B_false_of_inRegion34 hvp.valid₂ (by decide) (by decide) (hsz ▸ hoff)]
          exact hm.scalarBytes 3 hr off hoff hsc
        · rw [hu_get, hu_get,
            h1_in _ (inDom012B_false_of_inRegion34 hvp.valid₁ (by decide) (by decide) hoff),
            h2_in _ (inDom012B_false_of_inRegion34 hvp.valid₂ (by decide) (by decide) (hsz ▸ hoff)),
            Option.or_none, Option.or_none]
          dsimp only [m1_34, m2_34]; rw [get?_filter_eq, get?_filter_eq,
            inDom012B_false_of_inRegion34 hvp.valid₁ (by decide) (by decide) hoff,
            inDom012B_false_of_inRegion34 hvp.valid₂ (by decide) (by decide) (hsz ▸ hoff)]
          exact hm.scalarBytes 4 hr off hoff hsc
      ptrSlots := fun r hr sd hsd q hq v₁ v₂ hl1 hl2 => by
        have hlt5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
          change r < 5 at hr; omega
        rcases hlt5 with rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · have hsd1 : vibesatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
          rw [hsd1, Option.some.injEq] at hsd; subst hsd
          have hbd := StructDesc.slotKind_ne_scal_bounds hq
          have hsz_1 : ρ₁.size 1 = ρ₂.size 1 := hvp.sameSize 1 (by decide)
          have hsz_bd := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
          have hl1' : loadVal rf1_0 i64 (ρ₁.base 1 + BitVec.ofNat 64 (8 * q)) = some v₁ :=
            loadVal_of_filter_agree (fun k hk => by
              rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, hu_get,
                h1_out _ (inDom012B_of_inRegion012 hvp.valid₁ (by decide)
                  (by dsimp [fullM6HdrDesc] at hbd hsz_bd; omega)),
                Option.none_or]) hl1
          have hl2' : loadVal rf2_0 i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) = some v₂ :=
            loadVal_of_filter_agree (fun k hk => by
              rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, hu_get,
                h2_out _ (inDom012B_of_inRegion012 hvp.valid₂ (by decide)
                  (by dsimp [fullM6HdrDesc] at hbd hsz_bd; omega)),
                Option.none_or]) hl2
          have hv3 := hrel0.ptrSlots 1 (by decide) fullM6HdrDesc rfl q hq v₁ v₂ hl1' hl2'
          have hvk : ∀ (ck : CellKind),
              ValRel kissatRelocCfg ρ₁ ρ₂ (RKind.ofCellKind ck) i64 v₁ v₂ →
              ValRel vibesatRelocCfg ρ₁ ρ₂ (RKind.ofCellKind ck) i64 v₁ v₂ := by
            rintro (_ | ⟨rr, _ | _⟩ | ⟨rr, sl⟩ | ⟨rr, bnd⟩) hv <;>
              dsimp only [RKind.ofCellKind, ValRel] at hv ⊢
            · exact hv
            · exact ptrBndRel_kissat_to_vibesat hv
            · exact ptrBndRel_kissat_to_vibesat hv
            · exact ptrBndRel_kissat_to_vibesat hv
            · exact ⟨Nat.lt_of_lt_of_le hv.1 (by decide), hv.2⟩
          exact hvk _ hv3
        · cases hsd
        · cases hsd
        · have hsd4 : vibesatRelocCfg.struct? 4 = some vmCtxDesc := rfl
          rw [hsd4, Option.some.injEq] at hsd; subst hsd
          have hbd := StructDesc.slotKind_ne_scal_bounds hq
          have hsz_4 : ρ₁.size 4 = ρ₂.size 4 := hvp.sameSize 4 (by decide)
          have hsz_bd := hvp.valid₁.structSize 4 (by decide) vmCtxDesc rfl
          have h24 : vmCtxDesc.size = 24 := rfl
          have hl1' : loadVal m₁ i64 (ρ₁.base 4 + BitVec.ofNat 64 (8 * q)) = some v₁ :=
            loadVal_of_filter_agree (fun k hk => by
              have hlt4 : 8 * q + k < ρ₁.size 4 := by omega
              have hfa := inDom012B_false_of_inRegion34 hvp.valid₁ (r := 4) (by decide)
                (by decide) hlt4
              rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, hu_get, h1_in _ hfa, Option.or_none]
              dsimp only [m1_34]; rw [get?_filter_eq, hfa]; simp) hl1
          have hl2' : loadVal m₂ i64 (ρ₂.base 4 + BitVec.ofNat 64 (8 * q)) = some v₂ :=
            loadVal_of_filter_agree (fun k hk => by
              have hlt4 : 8 * q + k < ρ₂.size 4 := by omega
              have hfa := inDom012B_false_of_inRegion34 hvp.valid₂ (r := 4) (by decide)
                (by decide) hlt4
              rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, hu_get, h2_in _ hfa, Option.or_none]
              dsimp only [m2_34]; rw [get?_filter_eq, hfa]; simp) hl2
          exact hm.ptrSlots 4 hr vmCtxDesc rfl q hq v₁ v₂ hl1' hl2'
      fieldRanges₁ := fun r hr sd hsd fr hfr => by
        have hlt5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
          change r < 5 at hr; omega
        rcases hlt5 with rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · have hsd1 : vibesatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
          rw [hsd1, Option.some.injEq] at hsd; subst hsd; cases hfr
        · cases hsd
        · cases hsd
        · have hsd4 : vibesatRelocCfg.struct? 4 = some vmCtxDesc := rfl
          rw [hsd4, Option.some.injEq] at hsd; subst hsd; cases hfr
      fieldRanges₂ := fun r hr sd hsd fr hfr => by
        have hlt5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
          change r < 5 at hr; omega
        rcases hlt5 with rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · have hsd1 : vibesatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
          rw [hsd1, Option.some.injEq] at hsd; subst hsd; cases hfr
        · cases hsd
        · cases hsd
        · have hsd4 : vibesatRelocCfg.struct? 4 = some vmCtxDesc := rfl
          rw [hsd4, Option.some.injEq] at hsd; subst hsd; cases hfr }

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
  let m1_0 := m₁.filter fun p _ => inDom012B ρ₁ p
  let m1_34 := m₁.filter fun p _ => !inDom012B ρ₁ p
  let m2_0 := m₂.filter fun p _ => inDom012B ρ₂ p
  let m2_34 := m₂.filter fun p _ => !inDom012B ρ₂ p
  have hm0 := memRel_vibesat_project012 hvp hm
  rcases sep_iff.mp h1 with ⟨mp1, rq1, hu1, hdj1, hmp1, hrq1⟩
  have hmp1_012 : ∀ a ∈ mp1, inDom012B ρ₁ a = true := fun a ha =>
    (inDom012B_iff hvp.valid₁ a).mpr (hp1_dom mp1 hmp1 a ha)
  have hm1_0_eq : m1_0 = mp1.union (rq1.filter fun p _ => inDom012B ρ₁ p) := by
    apply Std.ExtHashMap.ext_getElem?; intro a
    change m1_0.get? a = (mp1.union (rq1.filter fun p _ => inDom012B ρ₁ p)).get? a
    dsimp only [m1_0]
    rw [get?_filter_eq, ← hu1, Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
      Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
      ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
      ← Std.ExtHashMap.get?_eq_getElem?, get?_filter_eq]
    by_cases ha : a ∈ mp1
    · have ht := hmp1_012 a ha
      have hnot : a ∉ rq1 := fun hmr =>
        eq_empty_iff_forall_not_mem.mp hdj1 a (by rw [inter_eq, mem_inter_iff]; exact ⟨ha, hmr⟩)
      simp [ht, Std.ExtHashMap.getElem?_eq_none hnot]
    · have hmp_none : mp1.get? a = none := by
        rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none ha]
      rw [hmp_none]; cases inDom012B ρ₁ a <;> rfl
  have hdj_rq0 : mp1.inter (rq1.filter fun p _ => inDom012B ρ₁ p) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    exact eq_empty_iff_forall_not_mem.mp hdj1 a
      (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.1, (mem_filter_iff.mp ha.2).1⟩)
  have hrq1_34 : rq1.filter (fun p _ => !inDom012B ρ₁ p) = m1_34 := by
    apply Std.ExtHashMap.ext_getElem?; intro a
    change (rq1.filter fun p _ => !inDom012B ρ₁ p).get? a = m1_34.get? a
    dsimp only [m1_34]
    have hu_get' : (mp1.union rq1).get? a = (rq1.get? a).or (mp1.get? a) := by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
        Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union]
    rw [get?_filter_eq, get?_filter_eq, ← hu1, hu_get']
    by_cases ha : a ∈ mp1
    · have ht := hmp1_012 a ha
      have hnot : a ∉ rq1 := fun hmr =>
        eq_empty_iff_forall_not_mem.mp hdj1 a (by rw [inter_eq, mem_inter_iff]; exact ⟨ha, hmr⟩)
      have hrq_none : rq1.get? a = none := by
        rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none hnot]
      rw [ht, hrq_none]; simp
    · have hmp_none : mp1.get? a = none := by
        rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none ha]
      rw [hmp_none, Option.or_none]
  have h1_0 : (P₁ ⋆ fun x => x = rq1.filter fun p _ => inDom012B ρ₁ p) m1_0 :=
    sep_iff.mpr ⟨mp1, rq1.filter fun p _ => inDom012B ρ₁ p, hm1_0_eq.symm, hdj_rq0, hmp1, rfl⟩
  obtain ⟨rf1_0, rf2_0, hrf1_eq, hm2_0, hrel0⟩ := hstrip hm0 h1_0
  subst hrf1_eq
  have hrf1_full : (rq1.filter fun p _ => inDom012B ρ₁ p).union m1_34 = rq1 := by
    rw [← hrq1_34]; exact partition012_union
  rcases sep_iff.mp hm2_0 with ⟨mp2, rf2', hu2', hdj2', hmp2, hr_eq⟩
  subst hr_eq
  have hmp2_012 : ∀ a ∈ mp2, inDom012B ρ₂ a = true := fun a ha =>
    (inDom012B_iff hvp.valid₂ a).mpr (hp2_dom mp2 hmp2 a ha)
  have hmp2_dj34 : mp2.inter m2_34 = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    have h1t := hmp2_012 a ha.1
    have h2f := (mem_filter_iff.mp ha.2).2
    simp [h1t] at h2f
  have hm2_u : m₂ = mp2.union (rf2_0.union m2_34) := by
    rw [← (partition012_union (m := m₂) (pred := inDom012B ρ₂))]
    change m2_0.union m2_34 = _
    dsimp only [m2_0]
    rw [← hu2']
    apply Std.ExtHashMap.ext_getElem?; intro a
    simp only [union_eq, getElem?_union]
    cases m2_34[a]? <;> cases rf2_0[a]? <;> cases mp2[a]? <;> rfl
  have hdj2_full : mp2.inter (rf2_0.union m2_34) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at ha
    rcases ha.2 with hrf | hm34
    · exact eq_empty_iff_forall_not_mem.mp hdj2' a
        (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.1, hrf⟩)
    · exact eq_empty_iff_forall_not_mem.mp hmp2_dj34 a
        (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.1, hm34⟩)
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
  have hr5 : r < vibesatRelocCfg.numRegions := Nat.lt_trans hr (by decide)
  have hfit := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV.fits r hr5)
  have hplt := p.isLt; have hblt := (ρ.base r).isLt
  have hi_lt : i < bs.length := hi
  refine ⟨r, hr, p.toNat - (ρ.base r).toNat + i, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dom_fullHdr {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {hd : FullHdr} {mp : Mem 64} (hmp : Eq (hd.At (ρ.base 1 + 2304#64)) mp) :
    ∀ a ∈ mp, inDom kissatRelocCfg ρ a := by
  intro a ha
  have hlen : hd.toBytes.length = 1152 := FullHdr.toBytes_length hd
  have hsz1 := hV.structSize 1 (by decide) fullM6HdrDesc rfl
  have hfit1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV.fits 1 (by decide))
  change Eq (hd.toBytes.At (ρ.base 1 + 2304#64)) mp at hmp
  have h2304 : (ρ.base 1 + 2304#64).toNat = (ρ.base 1).toNat + 2304 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt2304 : 2304 % 2 ^ 64 = 2304 := by decide
    dsimp [fullM6HdrDesc] at hsz1; rw [hlt2304, Nat.mod_eq_of_lt (by omega)]
  exact dom_bytes_of_inRegion hV (r := 1) (by decide) (by omega)
    (by dsimp [fullM6HdrDesc] at hsz1; omega) hmp a ha

private theorem dom_dimacs {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {d : KissatDimacs} {mp : Mem 64} (hmp : Eq (d.At (ρ.base 1 + 2304#64)) mp) :
    ∀ a ∈ mp, inDom kissatRelocCfg ρ a := by
  intro a ha
  have hlen : d.toBytes.length = 32 := KissatDimacs.toBytes_length d
  have hsz1 := hV.structSize 1 (by decide) fullM6HdrDesc rfl
  have hfit1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV.fits 1 (by decide))
  change Eq (d.toBytes.At (ρ.base 1 + 2304#64)) mp at hmp
  have h2304 : (ρ.base 1 + 2304#64).toNat = (ρ.base 1).toNat + 2304 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt2304 : 2304 % 2 ^ 64 = 2304 := by decide
    dsimp [fullM6HdrDesc] at hsz1; rw [hlt2304, Nat.mod_eq_of_lt (by omega)]
  exact dom_bytes_of_inRegion hV (r := 1) (by decide) (by omega)
    (by dsimp [fullM6HdrDesc] at hsz1; omega) hmp a ha

private theorem dom_array64_m6ext {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {ext : List (BitVec 64)} (hext : ext.length = 288)
    {mp : Mem 64} (hmp : array64 (ρ.base 1) ext mp) :
    ∀ a ∈ mp, inDom kissatRelocCfg ρ a := by
  intro a ha
  have hsz1 := hV.structSize 1 (by decide) fullM6HdrDesc rfl
  have hfit1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV.fits 1 (by decide))
  have hlen_fit : i64.bytes * ext.length ≤ 2 ^ 64 := by
    rw [hext]; simp [Ty.bytes, Ty.size]
  have hb : bytes (ρ.base 1) (bytesOf (t := i64) ext) mp := by
    rw [array64_eq_array] at hmp
    exact (array_eq_bytesOf (t := i64) (ρ.base 1) ext hlen_fit hmp).symm
  have hbs_len : (bytesOf (t := i64) ext).length = 2304 := by
    rw [bytesOf_length, hext]; decide
  exact dom_bytes_of_inRegion hV (r := 1) (by decide) (Nat.le_refl _)
    (by dsimp [fullM6HdrDesc] at hsz1; omega) hb a ha

private theorem dom_arrSet {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {h : FullHdr} {vs : ArrVals} :
    ∀ {as : List ArrayFieldTag}, (∀ a ∈ as, DataArrInRData ρ h a) → ArrLensOk h as vs →
      ∀ {mp : Mem 64}, ArrSet h as vs mp → ∀ p ∈ mp, inDom kissatRelocCfg ρ p
  | [], _, _, mp, hmp, p, hp => by
      rw [ArrSet.nil, emp_iff] at hmp; subst hmp; simp at hp
  | a :: as, hrdata, hl, mp, hmp, p, hp => by
      rw [ArrSet.cons, arrAtom_eq_array] at hmp
      rcases sep_iff.mp hmp with ⟨ma, mas, hu, _, hma, hmas⟩
      have had := hrdata a List.mem_cons_self
      have hal : (vs a).length = expectedArrLen h a := hl a List.mem_cons_self
      have hcomm : expectedArrLen h a * a.elemTy.bytes = a.elemTy.bytes * expectedArrLen h a :=
        Nat.mul_comm _ _
      have hlen_fit : a.elemTy.bytes * (vs a).length ≤ 2 ^ 64 := by
        have hfit2 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV.fits 2 (by decide))
        have h1 := had.1; have h2 := had.2; rw [hcomm, ← hal] at h2; omega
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
  have hsub : (ρ.base 1 + 2304#64) - 2304#64 = ρ.base 1 := by bv_omega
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
  have hs0 := hvp.sameSize 0 (by decide)
  have hfit1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hvp.valid₁.fits 0 (by decide))
  have hfit2 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hvp.valid₂.fits 0 (by decide))
  obtain ⟨off, hoff, hp1_eq⟩ : ∃ off, off + bs.length ≤ ρ₁.size 0 ∧
      p₁ = ρ₁.base 0 + BitVec.ofNat 64 off :=
    ⟨p₁.toNat - (ρ₁.base 0).toNat, by omega, by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega⟩
  have hsh : p₁ + ρ₁.delta ρ₂ 0 = ρ₂.base 0 + BitVec.ofNat 64 off := by
    rw [hp1_eq, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
      Placement.base_add_delta]
  have hsh_toNat : (p₁ + ρ₁.delta ρ₂ 0).toNat = (ρ₂.base 0).toNat + off := by
    rw [hsh, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hlo2 : (ρ₂.base 0).toNat ≤ (p₁ + ρ₁.delta ρ₂ 0).toNat := by omega
  have hhi2 : (p₁ + ρ₁.delta ρ₂ 0).toNat + bs.length ≤ (ρ₂.base 0).toNat + ρ₂.size 0 := by omega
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
  have hs2 := hvp.sameSize 2 (by decide)
  have hfit1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hvp.valid₁.fits 2 (by decide))
  have hfit2 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hvp.valid₂.fits 2 (by decide))
  have hlo := hin.1; have hhi := hin.2
  have hplt := p₁.isLt; have hb2lt := (ρ₁.base 2).isLt
  obtain ⟨off, hoff, hp1_eq⟩ :
      ∃ off : Nat, off + bs.length ≤ ρ₁.size 2 ∧ p₁ = ρ₁.base 2 + BitVec.ofNat 64 off :=
    ⟨p₁.toNat - (ρ₁.base 2).toNat, by omega, by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega⟩
  subst hp1_eq
  have hshift : (ρ₁.base 2 + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ 2 =
      ρ₂.base 2 + BitVec.ofNat 64 off := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
      Placement.base_add_delta]
  rw [hshift]
  have hlo1 : (ρ₁.base 2).toNat ≤ (ρ₁.base 2 + BitVec.ofNat 64 off).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hhi1 : (ρ₁.base 2 + BitVec.ofNat 64 off).toNat + bs.length ≤
      (ρ₁.base 2).toNat + ρ₁.size 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlo2 : (ρ₂.base 2).toNat ≤ (ρ₂.base 2 + BitVec.ofNat 64 off).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hhi2 : (ρ₂.base 2 + BitVec.ofNat 64 off).toNat + bs.length ≤
      (ρ₂.base 2).toNat + ρ₂.size 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact memRel_vibesat_lift012 hvp hm
    (fun _ hmp => dom_bytes_of_inRegion hvp.valid₁ (r := 2) (by decide) hlo1 hhi1 hmp)
    (fun _ hmp => dom_bytes_of_inRegion hvp.valid₂ (r := 2) (by decide) hlo2 hhi2 hmp)
    (fun hm0 h1_0 => memRel_bytesAt_strip hvp3 hm0 (by decide) hoff (fun _ _ => rfl)
      (fun h => by cases h) h1_0)
    h1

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
    have hmp1_012 : ∀ a ∈ mp1, inDom012B ρ₁ a = true := fun a ha =>
      (inDom012B_iff hvp.valid₁ a).mpr (dom_fullHdr hvp.valid₁ hmp1 a ha)
    have h1_0 : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆
        fun x => x = rq1.filter fun p _ => inDom012B ρ₁ p)
        (m₁.filter fun p _ => inDom012B ρ₁ p) := by
      refine sep_iff.mpr ⟨mp1, rq1.filter fun p _ => inDom012B ρ₁ p, ?_, ?_, hmp1, rfl⟩
      · apply Std.ExtHashMap.ext_getElem?; intro a
        change (mp1.union (rq1.filter fun p _ => inDom012B ρ₁ p)).get? a =
          (m₁.filter fun p _ => inDom012B ρ₁ p).get? a
        rw [get?_filter_eq, ← hu1, Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
          Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
          ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
          ← Std.ExtHashMap.get?_eq_getElem?, get?_filter_eq]
        by_cases ha : a ∈ mp1
        · have ht := hmp1_012 a ha
          have hnot : a ∉ rq1 := fun hmr =>
            eq_empty_iff_forall_not_mem.mp hdj1 a
              (by rw [inter_eq, mem_inter_iff]; exact ⟨ha, hmr⟩)
          simp [ht, Std.ExtHashMap.getElem?_eq_none hnot]
        · have hmp_none : mp1.get? a = none := by
            rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none ha]
          rw [hmp_none]; cases inDom012B ρ₁ a <;> rfl
      · rw [eq_empty_iff_forall_not_mem]; intro a ha
        rw [inter_eq, mem_inter_iff] at ha
        exact eq_empty_iff_forall_not_mem.mp hdj1 a
          (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.1, (mem_filter_iff.mp ha.2).1⟩)
    obtain ⟨hc3, _⟩ := memRel_fullHdr_strip hvp3 hm0 h1_0
    exact valRel_kissat_ptr0_to_vibesat (.bnd 0 8) hc3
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
    have hmp1_012 : ∀ a ∈ mp1, inDom012B ρ₁ a = true := fun a ha =>
      (inDom012B_iff hvp.valid₁ a).mpr (dom_dimacs hvp.valid₁ hmp1 a ha)
    have h1_0 : (Eq (d₁.At (ρ₁.base 1 + 2304#64)) ⋆
        fun x => x = rq1.filter fun p _ => inDom012B ρ₁ p)
        (m₁.filter fun p _ => inDom012B ρ₁ p) := by
      refine sep_iff.mpr ⟨mp1, rq1.filter fun p _ => inDom012B ρ₁ p, ?_, ?_, hmp1, rfl⟩
      · apply Std.ExtHashMap.ext_getElem?; intro a
        change (mp1.union (rq1.filter fun p _ => inDom012B ρ₁ p)).get? a =
          (m₁.filter fun p _ => inDom012B ρ₁ p).get? a
        rw [get?_filter_eq, ← hu1, Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
          Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
          ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
          ← Std.ExtHashMap.get?_eq_getElem?, get?_filter_eq]
        by_cases ha : a ∈ mp1
        · have ht := hmp1_012 a ha
          have hnot : a ∉ rq1 := fun hmr =>
            eq_empty_iff_forall_not_mem.mp hdj1 a
              (by rw [inter_eq, mem_inter_iff]; exact ⟨ha, hmr⟩)
          simp [ht, Std.ExtHashMap.getElem?_eq_none hnot]
        · have hmp_none : mp1.get? a = none := by
            rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none ha]
          rw [hmp_none]; cases inDom012B ρ₁ a <;> rfl
      · rw [eq_empty_iff_forall_not_mem]; intro a ha
        rw [inter_eq, mem_inter_iff] at ha
        exact eq_empty_iff_forall_not_mem.mp hdj1 a
          (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.1, (mem_filter_iff.mp ha.2).1⟩)
    obtain ⟨hc3, _⟩ := memRel_dimacs_strip hvp3 hm0 h1_0
    exact valRel_kissat_ptr0_to_vibesat (.bnd 0 8) hc3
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
      dsimp [m6ExtBytes]; bv_omega
    have hadd : (ρ.base 1 + 2304#64) + m6SwitchedOff =
        ρ.base 1 + BitVec.ofNat 64 2864 := by
      dsimp [m6SwitchedOff]; bv_omega
    simp only [wmMem, Bool.false_eq_true, ↓reduceIte, hsub, hadd] at hmp
    rcases sep_iff.mp hmp with ⟨ma, mc, hu, _, hma, hmc⟩
    rw [← hu, union_eq, mem_union_iff] at ha
    rcases ha with ha_e | ha_s
    · exact dom_array64_m6ext hV hext hma a ha_e
    · have hsz1 := hV.structSize 1 (by decide) fullM6HdrDesc rfl
      have hfit1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV.fits 1 (by decide))
      have hcell : bytes (ρ.base 1 + BitVec.ofNat 64 2864) (Int.toBytes 8 sw.toInt) mc := hmc
      have hb_nat : (ρ.base 1 + BitVec.ofNat 64 2864).toNat = (ρ.base 1).toNat + 2864 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hlt2864 : 2864 % 2 ^ 64 = 2864 := by decide
        dsimp [fullM6HdrDesc] at hsz1; rw [hlt2864, Nat.mod_eq_of_lt (by omega)]
      exact dom_bytes_of_inRegion hV (r := 1) (by decide) (by omega)
        (by rw [Int.toBytes_length]; dsimp [fullM6HdrDesc] at hsz1; omega) hcell a ha_s
  exact memRel_vibesat_lift012 hvp hm (dom_wm ρ₁ hvp.valid₁) (dom_wm ρ₂ hvp.valid₂)
    (fun hm0' h1_0' => memRel_wmMem_false_strip hvp3 hm0' hext h1_0') h1

/-! ## 3. Region-`{3, 4}` Erasure & `WasmMemInv` Stripping (`memRel_wasmMemInv_strip`) -/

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
  have hfit₁ : bs₁.length ≤ 2 ^ 64 := by
    have := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hvp.valid₁.fits r hr5); omega
  have hfit₂ : bs₂.length ≤ 2 ^ 64 := hlen ▸ hfit₁
  have hsz := hvp.sameSize r hr5
  let rf₂ : Mem 64 := m₂.filter fun k _ => decide (k ∉ bs₂.At p₂)
  have hu2 : (bs₂.At p₂).union rf₂ = m₂ := by
    apply Std.ExtHashMap.ext_getElem?
    intro p; rw [union_eq, getElem?_union]
    by_cases hp : p ∈ bs₂.At p₂
    · rw [mem_At_iff] at hp; rcases hp with ⟨i, hi, rfl⟩
      have hga : (bs₂.At p₂)[p₂ + BitVec.ofNat 64 i]? = some bs₂[i] := by
        rw [← Std.ExtHashMap.get?_eq_getElem?, get?_At_idx bs₂ p₂ i (by omega) hfit₂,
          List.getElem?_eq_getElem hi]
      have hnot : p₂ + BitVec.ofNat 64 i ∉ rf₂ := by
        intro hmem
        simp only [rf₂, mem_filter_iff, decide_eq_true_eq] at hmem
        exact hmem.2 ((mem_At_iff bs₂ p₂ _).mpr ⟨i, hi, rfl⟩)
      rw [hga, Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or]
      exact (hget2 i hi).symm
    · rw [Std.ExtHashMap.getElem?_eq_none hp, Option.or_none]
      change rf₂.get? p = m₂.get? p
      dsimp only [rf₂]
      rw [get?_filter_eq, decide_eq_true hp]
      rfl
  have hdj2 : (bs₂.At p₂).inter rf₂ = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro p; rw [inter_eq, mem_inter_iff]; rintro ⟨h1p, h2p⟩
    simp only [rf₂, mem_filter_iff, decide_eq_true_eq] at h2p
    exact h2p.2 h1p
  have hr1_out : ∀ p, p ∉ bs₁.At p₁ → rf₁.get? p = m₁.get? p := by
    intro p hp
    rw [← hu1, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
      union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none hp, Option.or_none]
  have hr1_in : ∀ p, p ∈ bs₁.At p₁ → rf₁.get? p = none := by
    intro p hp; apply Std.ExtHashMap.getElem?_eq_none; intro hmr
    have hbot := eq_empty_iff_forall_not_mem.mp hdj1 p
    rw [inter_eq, mem_inter_iff] at hbot; exact hbot ⟨hp, hmr⟩
  have hr2_out : ∀ p, p ∉ bs₂.At p₂ → rf₂.get? p = m₂.get? p := by
    intro p hp; dsimp only [rf₂]; rw [get?_filter_eq, decide_eq_true hp]; rfl
  have hr2_in : ∀ p, p ∈ bs₂.At p₂ → rf₂.get? p = none := by
    intro p hp; apply Std.ExtHashMap.getElem?_eq_none; intro hmem
    simp only [rf₂, mem_filter_iff, decide_eq_true_eq] at hmem
    exact hmem.2 hp
  have hin_at_iff : ∀ (ρ : Placement) (hV : ValidPlacement vibesatRelocCfg ρ)
      (bs : List UInt8) (hsz_r : off + bs.length ≤ ρ.size r)
      {r' : RegionId} (hr' : r' < vibesatRelocCfg.numRegions)
      {off' : Nat} (hoff' : off' < ρ.size r'),
      ρ.base r' + BitVec.ofNat 64 off' ∈ bs.At (ρ.base r + BitVec.ofNat 64 off) ↔
        (r' = r ∧ off ≤ off' ∧ off' < off + bs.length) := by
    intro ρ hV bs hsz_r r' hr' off' hoff'
    rw [mem_At_iff]; constructor
    · rintro ⟨i, hi, heq⟩; rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at heq
      by_cases hreq : r' = r
      · subst hreq; have hinj := hV.add_ofNat_inj hr' (by omega) (by omega) heq
        exact ⟨rfl, by omega, by omega⟩
      · exact False.elim (hV.disjoint r' hr' r hr5 hreq (ρ.base r' + BitVec.ofNat 64 off')
          ⟨off', hoff', rfl⟩ ⟨off + i, by omega, heq⟩)
    · rintro ⟨rfl, hlo, hhi⟩
      exact ⟨off' - off, by omega, by
        rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show off + (off' - off) = off' by omega]⟩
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
        have hsz' := hvp.sameSize r' hr'
        by_cases hband : r' = r ∧ off ≤ off' ∧ off' < off + bs₁.length
        · have h1i := (hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff hr' hoff').mpr hband
          have h2i := (hin_at_iff ρ₂ hvp.valid₂ bs₂ (by rw [← hlen, ← hsz]; exact hoff) hr'
            (hsz' ▸ hoff')).mpr (by rw [← hlen]; exact hband)
          rw [hr1_in _ h1i, hr2_in _ h2i]
        · have h1n : ρ₁.base r' + BitVec.ofNat 64 off' ∉ bs₁.At p₁ :=
            fun h => hband ((hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff hr' hoff').mp h)
          have h2n : ρ₂.base r' + BitVec.ofNat 64 off' ∉ bs₂.At p₂ := fun h => by
            have := (hin_at_iff ρ₂ hvp.valid₂ bs₂ (by rw [← hlen, ← hsz]; exact hoff) hr'
              (hsz' ▸ hoff')).mp h
            rw [← hlen] at this; exact hband this
          rw [hr1_out _ h1n, hr2_out _ h2n]; exact hm.mappedEq r' hr' off' hoff'
      scalarBytes := fun r' hr' off' hoff' hsc => by
        have hsz' := hvp.sameSize r' hr'
        by_cases hband : r' = r ∧ off ≤ off' ∧ off' < off + bs₁.length
        · have h1i := (hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff hr' hoff').mpr hband
          have h2i := (hin_at_iff ρ₂ hvp.valid₂ bs₂ (by rw [← hlen, ← hsz]; exact hoff) hr'
            (hsz' ▸ hoff')).mpr (by rw [← hlen]; exact hband)
          rw [hr1_in _ h1i, hr2_in _ h2i]
        · have h1n : ρ₁.base r' + BitVec.ofNat 64 off' ∉ bs₁.At p₁ :=
            fun h => hband ((hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff hr' hoff').mp h)
          have h2n : ρ₂.base r' + BitVec.ofNat 64 off' ∉ bs₂.At p₂ := fun h => by
            have := (hin_at_iff ρ₂ hvp.valid₂ bs₂ (by rw [← hlen, ← hsz]; exact hoff) hr'
              (hsz' ▸ hoff')).mp h
            rw [← hlen] at this; exact hband this
          rw [hr1_out _ h1n, hr2_out _ h2n]; exact hm.scalarBytes r' hr' off' hoff' hsc
      ptrSlots := fun r' hr' sd hsd q hq v₁ v₂ hl1 hl2 => by
        have hr_disj_load : ∀ hne : r' ≠ r, ∀ hbd : 8 * q + 8 ≤ ρ₁.size r',
            ValRel vibesatRelocCfg ρ₁ ρ₂ (.ofCellKind (sd.slotKind q)) i64 v₁ v₂ := by
          intro hne hbd
          have hsz' := hvp.sameSize r' hr'
          have hsz2r : off + bs₂.length ≤ ρ₂.size r := by rw [← hlen, ← hsz]; exact hoff
          have h8 : i64.bytes = 8 := rfl
          have hl1' : loadVal m₁ i64 (ρ₁.base r' + BitVec.ofNat 64 (8 * q)) = some v₁ :=
            (loadVal_congr fun k hk => by
              refine hr1_out _ fun hmem => ?_
              rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at hmem
              have hlt' : 8 * q + k < ρ₁.size r' := by omega
              exact hne ((hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff hr' hlt').mp hmem).1).symm.trans hl1
          have hl2' : loadVal m₂ i64 (ρ₂.base r' + BitVec.ofNat 64 (8 * q)) = some v₂ :=
            (loadVal_congr fun k hk => by
              refine hr2_out _ fun hmem => ?_
              rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at hmem
              have hlt' : 8 * q + k < ρ₂.size r' := by omega
              exact hne ((hin_at_iff ρ₂ hvp.valid₂ bs₂ hsz2r hr' hlt').mp hmem).1).symm.trans hl2
          exact hm.ptrSlots r' hr' sd hsd q hq v₁ v₂ hl1' hl2'
        have hlt5 : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 := by
          change r' < 5 at hr'; omega
        rcases hlt5 with rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · have hsd1 : vibesatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
          rw [hsd1, Option.some.injEq] at hsd; subst hsd
          have hsz1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
          have hbd := StructDesc.slotKind_ne_scal_bounds hq
          have h3456 : fullM6HdrDesc.size = 3456 := rfl
          exact hr_disj_load (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr3))
            (by rw [h3456] at hsz1 hbd; omega)
        · cases hsd
        · cases hsd
        · have hsd4 : vibesatRelocCfg.struct? 4 = some vmCtxDesc := rfl
          rw [hsd4, Option.some.injEq] at hsd; subst hsd
          have hq0 : q = 0 := by
            have hbd := StructDesc.slotKind_ne_scal_bounds hq
            have h24 : vmCtxDesc.size = 24 := rfl
            rw [h24] at hbd
            rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
            · rfl
            · exact absurd rfl hq
            · exact absurd rfl hq
          subst hq0
          have hsz4 := hvp.valid₁.structSize 4 (by decide) vmCtxDesc rfl
          have h24 : vmCtxDesc.size = 24 := rfl
          by_cases hreq : 4 = r
          · have hr4 : r = 4 := hreq.symm
            rcases hptr34 hr4 with ⟨hoff0, hbs8⟩ | hge8
            · subst hr4; subst hoff0
              have hin1 : ρ₁.base 4 + BitVec.ofNat 64 0 ∈ bs₁.At p₁ :=
                (hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff (by decide)
                  (off' := 0) (by omega)).mpr ⟨rfl, Nat.le_refl _, by omega⟩
              obtain ⟨bsl, hlb⟩ := loadVal_some_loadBytes hl1
              have hget := (loadBytes_eq_some_iff.mp hlb).2 0 (by decide)
              simp only [Nat.mul_zero, BitVec.add_zero] at hget
              change rf₁.get? (ρ₁.base 4) = _ at hget
              have hin1' : ρ₁.base 4 ∈ bs₁.At p₁ := by
                simpa [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl] using hin1
              rw [hr1_in _ hin1', List.getElem?_eq_getElem (by
                rw [(loadBytes_eq_some_iff.mp hlb).1]; decide)] at hget
              exact (Option.some_ne_none _ hget.symm).elim
            · have hsz2r : off + bs₂.length ≤ ρ₂.size r := by rw [← hlen, ← hsz]; exact hoff
              have h8 : i64.bytes = 8 := rfl
              have hsz4' := hvp.sameSize 4 (by decide)
              have hl1' : loadVal m₁ i64 (ρ₁.base 4 + BitVec.ofNat 64 (8 * 0)) = some v₁ :=
                (loadVal_congr fun k hk => by
                  refine hr1_out _ fun hmem => ?_
                  rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at hmem
                  have hm' := (hin_at_iff ρ₁ hvp.valid₁ bs₁ hoff (by decide)
                    (off' := 8 * 0 + k) (by omega)).mp hmem
                  omega).symm.trans hl1
              have hl2' : loadVal m₂ i64 (ρ₂.base 4 + BitVec.ofNat 64 (8 * 0)) = some v₂ :=
                (loadVal_congr fun k hk => by
                  refine hr2_out _ fun hmem => ?_
                  rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at hmem
                  have hm' := (hin_at_iff ρ₂ hvp.valid₂ bs₂ hsz2r (by decide)
                    (off' := 8 * 0 + k) (by omega)).mp hmem
                  rw [← hlen] at hm'; omega).symm.trans hl2
              exact hm.ptrSlots 4 hr' vmCtxDesc rfl 0 hq v₁ v₂ hl1' hl2'
          · exact hr_disj_load hreq (by omega)
      fieldRanges₁ := fun r' hr' sd hsd fr hfr => by
        have hlt5 : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 := by
          change r' < 5 at hr'; omega
        rcases hlt5 with rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · have hsd1 : vibesatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
          rw [hsd1, Option.some.injEq] at hsd; subst hsd; cases hfr
        · cases hsd
        · cases hsd
        · have hsd4 : vibesatRelocCfg.struct? 4 = some vmCtxDesc := rfl
          rw [hsd4, Option.some.injEq] at hsd; subst hsd; cases hfr
      fieldRanges₂ := fun r' hr' sd hsd fr hfr => by
        have hlt5 : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 := by
          change r' < 5 at hr'; omega
        rcases hlt5 with rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · have hsd1 : vibesatRelocCfg.struct? 1 = some fullM6HdrDesc := rfl
          rw [hsd1, Option.some.injEq] at hsd; subst hsd; cases hfr
        · cases hsd
        · cases hsd
        · have hsd4 : vibesatRelocCfg.struct? 4 = some vmCtxDesc := rfl
          rw [hsd4, Option.some.injEq] at hsd; subst hsd; cases hfr }
  exact ⟨rf₁, rf₂, hqrem, sep_iff.mpr ⟨bs₂.At p₂, rf₂, hu2, hdj2, rfl, rfl⟩, hmem_rel⟩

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
    cases (BitVec.ofInt 64 (Int.ofBytes bs)).msb <;> omega
  rw [h1, ← hlen, Int.toBytes_ofBytes_all]

private theorem vmCtxDesc_isScalarByte_ge8 {off : Nat} (hlo : 8 ≤ off) (hhi : off < 24) :
    vibesatRelocCfg.isScalarByte 4 off = true := by
  have hall : (List.range 24).all
      (fun k => decide (k < 8) || vibesatRelocCfg.isScalarByte 4 k) = true := by decide
  have hk := List.all_eq_true.mp hall off (List.mem_range.mpr hhi)
  have hlt : decide (off < 8) = false := decide_eq_false (by omega)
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
  have hsz4₁ := hvp.valid₁.structSize 4 (by decide) vmCtxDesc rfl
  have hlen1 : (Int.toBytes 8 v₁.toInt).length = 8 := Int.toBytes_length 8 v₁.toInt
  have hlen2 : (Int.toBytes 8 v₂.toInt).length = 8 := Int.toBytes_length 8 v₂.toInt
  have hfit1 : (Int.toBytes 8 v₁.toInt).length ≤ 2 ^ 64 := by rw [hlen1]; decide
  have hm1_get : ∀ (i : Nat) (hi : i < 8),
      m₁.get? ((ρ₁.base 4 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) =
        some (Int.toBytes 8 v₁.toInt)[i] := by
    intro i hi
    rcases sep_iff.mp h1 with ⟨_, rf1, hu1, hdj1, hm1c, _⟩
    have hc : ((Int.toBytes 8 v₁.toInt).At (ρ₁.base 4 + BitVec.ofNat 64 off)).get?
        ((ρ₁.base 4 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) =
        some (Int.toBytes 8 v₁.toInt)[i] := by
      rw [get?_At_idx (Int.toBytes 8 v₁.toInt) (ρ₁.base 4 + BitVec.ofNat 64 off) i
        (by omega) hfit1, List.getElem?_eq_getElem (by omega)]
      rfl
    have hnot : (ρ₁.base 4 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i ∉ rf1 := fun hmr =>
      eq_empty_iff_forall_not_mem.mp hdj1 _ (by
        rw [inter_eq, mem_inter_iff]
        exact ⟨hm1c ▸ (mem_At_iff _ _ _).mpr ⟨i, by omega, rfl⟩, hmr⟩)
    rw [← hu1, Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
      Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or,
      ← Std.ExtHashMap.get?_eq_getElem?]
    change ((Int.toBytes 8 v₁.toInt).At (ρ₁.base 4 + BitVec.ofNat 64 off)).get? _ = _ at hc
    rw [← hm1c]
    simpa [hlen1] using hc
  have hget2 : ∀ (i : Nat) (hi : i < (Int.toBytes 8 v₂.toInt).length),
      m₂.get? ((ρ₂.base 4 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) =
        some (Int.toBytes 8 v₂.toInt)[i] := by
    rcases hcas with ⟨rfl, rfl, rfl⟩ | ⟨h8, rfl⟩
    · have h1_load : loadVal m₁ i64 (ρ₁.base 4 + BitVec.ofNat 64 (8 * 0)) = some (ρ₁.base 3) := by
        rw [Nat.mul_zero, BitVec.add_zero]
        exact loadVal_cell64 (by simpa using h1)
      have hm2_some : (m₂.loadBytes (ρ₂.base 4 + BitVec.ofNat 64 (8 * 0)) 8).isSome := by
        rw [loadBytes_isSome_iff]; intro k hk
        rw [Nat.mul_zero, BitVec.add_zero]
        simp only [BitVec.add_zero] at hm1_get
        have hmp := (hm.mappedEq 4 (by decide) k
          (by dsimp [vmCtxDesc] at hsz4₁; omega)).mp (by rw [hm1_get k hk]; rfl)
        simpa using hmp
      rcases Option.isSome_iff_exists.mp hm2_some with ⟨bs2, hbs2⟩
      let w₂ := BitVec.ofInt 64 (Int.ofBytes bs2)
      have h2_load : loadVal m₂ i64 (ρ₂.base 4 + BitVec.ofNat 64 (8 * 0)) = some w₂ :=
        loadVal_i64_of_loadBytes hbs2
      have hq0 : vmCtxDesc.slotKind 0 ≠ .scal := by decide
      have hvr := hm.ptrSlots 4 (by decide) vmCtxDesc rfl 0 hq0 (ρ₁.base 3) w₂ h1_load h2_load
      have hsk0 : vmCtxDesc.slotKind 0 = .ptr 3 true := rfl
      rw [hsk0] at hvr
      obtain ⟨_, _, moff, _, hmoff_le, hbase1, hbase2⟩ := hvr
      have hmoff_bv : BitVec.ofNat 64 moff = 0#64 := by bv_omega
      have hw2_eq : w₂ = ρ₂.base 3 := by rw [hbase2, hmoff_bv, BitVec.add_zero]
      have hbs2_info := loadBytes_eq_some_iff.mp hbs2
      have hbs2_eq : Int.toBytes 8 (ρ₂.base 3).toInt = bs2 := by
        rw [← hw2_eq]; exact toBytes8_ofBytes_ofInt_bl hbs2_info.1
      intro i hi
      have hi' : i < 8 := by rw [← hlen2]; exact hi
      have hg := hbs2_info.2 i hi'
      simp only [Nat.mul_zero, BitVec.add_zero] at hg
      rw [← hbs2_eq, List.getElem?_eq_getElem hi] at hg
      simpa [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl] using hg
    · intro i hi
      have hi8 : i < 8 := by rw [hlen2] at hi; exact hi
      have hsc := vmCtxDesc_isScalarByte_ge8 (off := off + i) (by omega) (by omega)
      have hm_eq := hm.scalarBytes 4 (by decide) (off + i)
        (by dsimp [vmCtxDesc] at hsz4₁; omega) hsc
      rw [← LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
        ← LeanQbe.T.DetGrind.bv64_add_ofNat_assoc] at hm_eq
      rw [← hm_eq, hm1_get i hi8]
      rfl
  refine memRel_erase_vibesat34 hvp hm (by decide) (by decide)
    (by rw [hlen1, hlen2]) (by rw [hlen1]; dsimp [vmCtxDesc] at hsz4₁; omega) hget2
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
    have hsep0 : (cell64 (ρ₁.base 4 + BitVec.ofNat 64 0) (ρ₁.base 3) ⋆
        (cell64 (ρ₁.base 4 + 8#64) memLen ⋆
          (cell64 (ρ₁.base 4 + 16#64) memCap ⋆
            (region (ρ₁.base 3) memCap.toNat ⋆ Q_rem)))) m₁ := by
      simpa [sep_assoc] using hsep
    obtain ⟨rf1a, rf2a, hrem_a, hm2a, hma⟩ :=
      memRel_cell64_vibesat4 hvp hm (off := 0) (v₁ := ρ₁.base 3) (v₂ := ρ₂.base 3)
        (by decide) (.inl ⟨rfl, rfl, rfl⟩)
        (Q_rem := cell64 (ρ₁.base 4 + 8#64) memLen ⋆
          (cell64 (ρ₁.base 4 + 16#64) memCap ⋆ (region (ρ₁.base 3) memCap.toNat ⋆ Q_rem))) hsep0
    obtain ⟨rf1b, rf2b, hrem_b, hm2b, hmb_r⟩ :=
      memRel_cell64_vibesat4 hvp hma (off := 8) (v₁ := memLen) (v₂ := memLen)
        (by decide) (.inr ⟨by decide, rfl⟩)
        (Q_rem := cell64 (ρ₁.base 4 + 16#64) memCap ⋆ (region (ρ₁.base 3) memCap.toNat ⋆ Q_rem))
        hrem_a
    obtain ⟨rf1c, rf2c, hrem_c, hm2c, hmc_r⟩ :=
      memRel_cell64_vibesat4 hvp hmb_r (off := 16) (v₁ := memCap) (v₂ := memCap)
        (by decide) (.inr ⟨by decide, rfl⟩)
        (Q_rem := region (ρ₁.base 3) memCap.toNat ⋆ Q_rem) hrem_b
    obtain ⟨bs1, hbl1, hrem_bs⟩ := region_sep_elim hrem_c
    have hfit1 : bs1.length ≤ 2 ^ 64 := by
      have := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hvp.valid₁.fits 3 (by decide)); omega
    have hm2_some : (rf2c.loadBytes (ρ₂.base 3) memCap.toNat).isSome := by
      rw [loadBytes_isSome_iff]; intro k hk
      rcases sep_iff.mp hrem_bs with ⟨_, rf_k, hu_k, hdj_k, hm_k, _⟩
      have hget1 : rf1c.get? (ρ₁.base 3 + BitVec.ofNat 64 k) = some (bs1[k]'(by omega)) := by
        have hc : (bs1.At (ρ₁.base 3)).get? (ρ₁.base 3 + BitVec.ofNat 64 k) =
            some (bs1[k]'(by omega)) := by
          rw [get?_At_idx _ _ _ (by omega) hfit1, List.getElem?_eq_getElem (by omega)]
        have hnot : ρ₁.base 3 + BitVec.ofNat 64 k ∉ rf_k := fun hmr =>
          eq_empty_iff_forall_not_mem.mp hdj_k _ (by
            rw [inter_eq, mem_inter_iff]
            exact ⟨hm_k ▸ (mem_At_iff _ _ _).mpr ⟨k, by omega, rfl⟩, hmr⟩)
        rw [← hu_k, Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or,
          ← Std.ExtHashMap.get?_eq_getElem?, ← hm_k]
        exact hc
      exact (hmc_r.mappedEq 3 (by decide) k (by omega)).mp (by rw [hget1]; rfl)
    rcases Option.isSome_iff_exists.mp hm2_some with ⟨bs2, hbs2⟩
    have hbs2_info := loadBytes_eq_some_iff.mp hbs2
    have hrem_bs0 : (Eq (bs1.At (ρ₁.base 3 + BitVec.ofNat 64 0)) ⋆ Q_rem) rf1c := by
      simpa using hrem_bs
    obtain ⟨rf1, rf2, hQ, hrf2c, hm_fin⟩ :=
      memRel_erase_vibesat34 hvp hmc_r (r := 3) (by decide) (by decide) (off := 0)
        (bs₁ := bs1) (bs₂ := bs2) (by omega) (by omega)
        (fun i hi => by
          have hg := hbs2_info.2 i (hbs2_info.1 ▸ hi)
          rw [List.getElem?_eq_getElem hi] at hg
          simpa [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl] using hg)
        (fun h4 => by cases h4) hrem_bs0
    have hreg2 : (region (ρ₂.base 3) memCap.toNat ⋆ Eq rf2) rf2c := by
      refine sep_mono (fun f hf => ?_) (by simpa using hrf2c)
      exact ⟨bs2, hbs2_info.1, hf.symm⟩
    have hm2c' : (cell64 (ρ₂.base 4 + 16#64) memCap ⋆
        (region (ρ₂.base 3) memCap.toNat ⋆ Eq rf2)) rf2b :=
      sep_mono_r (fun x (hx : rf2c = x) => hx ▸ hreg2) hm2c
    have hm2b' : (cell64 (ρ₂.base 4 + 8#64) memLen ⋆
        (cell64 (ρ₂.base 4 + 16#64) memCap ⋆
          (region (ρ₂.base 3) memCap.toNat ⋆ Eq rf2))) rf2a :=
      sep_mono_r (fun x (hx : rf2b = x) => hx ▸ hm2c') hm2b
    have hm2a' : (cell64 (ρ₂.base 4) (ρ₂.base 3) ⋆
        (cell64 (ρ₂.base 4 + 8#64) memLen ⋆
          (cell64 (ρ₂.base 4 + 16#64) memCap ⋆
            (region (ρ₂.base 3) memCap.toNat ⋆ Eq rf2)))) m₂ :=
      sep_mono_r (fun x (hx : rf2a = x) => hx ▸ hm2b') (by simpa using hm2a)
    exact ⟨rf1, rf2, hQ, ⟨hle, by simpa [sep_assoc] using hm2a'⟩, hm_fin⟩

end

end LeanQbe.T.Examples.Vibesat.DetReloc
