/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstepRo
import LeanQbe.T.Det.Reloc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Non-Vacuous `RoCodeRel` & `StackAllocStepOk` Constructors (`RelocLockstepRoArena`)

Constructive builders discharging `RoCodeRel.roMemRel` (for arbitrary `.rodata`/`.data.rel.ro`
regions including `.codePtr`/`.ptr` slots) and `StackAllocStepOk` from a geometric `StackArena`
invariant on non-null, disjoint, shift-coherent stack arenas `[spLo₁, sp₁)` and `[spLo₂, sp₂)`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap

public section

/-! ## 1. General `RoCodeRel.roMemRel` Builder (`roMemRel_of_regionSplit`) -/

private theorem get?_roLoadMem_of_disj {ro m : Mem 64} {a : BitVec 64}
    (hdisj : m.inter ro = ∅) (hro : (ro.get? a).isSome) :
    (roLoadMem ro m).get? a = ro.get? a := by
  have hmemRo : a ∈ ro := by
    cases h : ro.get? a with
    | none => rw [h] at hro; cases hro
    | some v =>
      rw [Std.ExtHashMap.get?_eq_getElem?] at h
      exact (Std.ExtHashMap.getElem?_eq_some_iff.mp h).1
  have hnotM : a ∉ m := by
    intro hm
    have hmem : a ∈ m.inter ro := by
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hm, hmemRo⟩
    rw [hdisj] at hmem; exact Std.ExtHashMap.not_mem_empty hmem
  unfold roLoadMem
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_eq_none hnotM, Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?]

private theorem get?_roLoadMem_of_roNone {ro m : Mem 64} {a : BitVec 64}
    (hnone : ro.get? a = none) :
    (roLoadMem ro m).get? a = m.get? a := by
  unfold roLoadMem
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.get?_eq_getElem?]
  cases hm : m[a]? with
  | some v => rfl
  | none =>
    rw [Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?, hnone]

private theorem loadBytes_congr_mem {m₁ m₂ : Mem 64} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, m₁.get? (a + BitVec.ofNat 64 i) = m₂.get? (a + BitVec.ofNat 64 i)) :
    m₁.loadBytes a n = m₂.loadBytes a n := by
  cases h1 : m₁.loadBytes a n with
  | none =>
    cases h2 : m₂.loadBytes a n with
    | none => rfl
    | some bs =>
      have ⟨hlen, hget⟩ := loadBytes_eq_some_iff.mp h2
      have : m₁.loadBytes a n = some bs :=
        loadBytes_eq_some_iff.mpr ⟨hlen, fun i hi => by rw [h i hi]; exact hget i hi⟩
      rw [this] at h1; cases h1
  | some bs =>
    have ⟨hlen, hget⟩ := loadBytes_eq_some_iff.mp h1
    symm
    exact loadBytes_eq_some_iff.mpr ⟨hlen, fun i hi => by rw [← h i hi]; exact hget i hi⟩

private theorem loadVal_i64_congr_mem {m₁ m₂ : Mem 64} {a : BitVec 64}
    (h : ∀ i < 8, m₁.get? (a + BitVec.ofNat 64 i) = m₂.get? (a + BitVec.ofNat 64 i)) :
    loadVal m₁ i64 a = loadVal m₂ i64 a := by
  unfold loadVal
  have hb : i64.bytes = 8 := rfl
  rw [mem_loadInt_def, mem_loadInt_def, hb, loadBytes_congr_mem h]

/-- Build `RoCodeRel.roMemRel` for any `(ro₁, ro₂)` satisfying `MemRel` where each region
`r < cfg.numRegions` is either completely mapped by `ro₁.mem` (a `.rodata` region) or completely
unmapped by `ro₁.mem` (a mutable data region). -/
theorem roMemRel_of_regionSplit {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {ro₁ ro₂ : RoState}
    (hvp : ValidPair cfg ρ₁ ρ₂)
    (hroMem : MemRel cfg ρ₁ ρ₂ ro₁.mem ro₂.mem)
    (hsplit : ∀ r < cfg.numRegions,
      (∀ off < ρ₁.size r, (ro₁.mem.get? (ρ₁.base r + BitVec.ofNat 64 off)).isSome) ∨
      (∀ off < ρ₁.size r, ro₁.mem.get? (ρ₁.base r + BitVec.ofNat 64 off) = none)) :
    ∀ m₁ m₂, m₁.inter ro₁.mem = ∅ → m₂.inter ro₂.mem = ∅ →
      MemRel cfg ρ₁ ρ₂ m₁ m₂ →
      MemRel cfg ρ₁ ρ₂ (roLoadMem ro₁.mem m₁) (roLoadMem ro₂.mem m₂) := by
  intro m₁ m₂ hd1 hd2 hm
  have hregEq : ∀ r < cfg.numRegions,
      (∀ off < ρ₁.size r,
        (roLoadMem ro₁.mem m₁).get? (ρ₁.base r + BitVec.ofNat 64 off) =
          ro₁.mem.get? (ρ₁.base r + BitVec.ofNat 64 off) ∧
        (roLoadMem ro₂.mem m₂).get? (ρ₂.base r + BitVec.ofNat 64 off) =
          ro₂.mem.get? (ρ₂.base r + BitVec.ofNat 64 off)) ∨
      (∀ off < ρ₁.size r,
        (roLoadMem ro₁.mem m₁).get? (ρ₁.base r + BitVec.ofNat 64 off) =
          m₁.get? (ρ₁.base r + BitVec.ofNat 64 off) ∧
        (roLoadMem ro₂.mem m₂).get? (ρ₂.base r + BitVec.ofNat 64 off) =
          m₂.get? (ρ₂.base r + BitVec.ofNat 64 off)) := by
    intro r hr
    rcases hsplit r hr with hfull | hempty
    · left; intro off hoff
      have hro1 := hfull off hoff
      have hro2 := (hroMem.mappedEq r hr off hoff).mp hro1
      exact ⟨get?_roLoadMem_of_disj hd1 hro1, get?_roLoadMem_of_disj hd2 hro2⟩
    · right; intro off hoff
      have hnone1 := hempty off hoff
      have hnone2 : ro₂.mem.get? (ρ₂.base r + BitVec.ofNat 64 off) = none := by
        cases h2 : ro₂.mem.get? (ρ₂.base r + BitVec.ofNat 64 off) with
        | none => rfl
        | some _ =>
          have h1 := (hroMem.mappedEq r hr off hoff).mpr (by rw [h2]; rfl)
          rw [hnone1] at h1; cases h1
      exact ⟨get?_roLoadMem_of_roNone hnone1, get?_roLoadMem_of_roNone hnone2⟩
  refine {
    dom₁ := fun p hp => by
      unfold roLoadMem at hp
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union] at hp
      cases hm1 : m₁[p]? with
      | some _ =>
        exact hm.dom₁ p (by rw [Std.ExtHashMap.get?_eq_getElem?, hm1]; rfl)
      | none =>
        rw [hm1, Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?] at hp
        exact hroMem.dom₁ p hp
    dom₂ := fun p hp => by
      unfold roLoadMem at hp
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union] at hp
      cases hm2 : m₂[p]? with
      | some _ =>
        exact hm.dom₂ p (by rw [Std.ExtHashMap.get?_eq_getElem?, hm2]; rfl)
      | none =>
        rw [hm2, Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?] at hp
        exact hroMem.dom₂ p hp
    mappedEq := fun r hr off hoff => by
      rcases hregEq r hr with hfull | hempty
      · rw [(hfull off hoff).1, (hfull off hoff).2]; exact hroMem.mappedEq r hr off hoff
      · rw [(hempty off hoff).1, (hempty off hoff).2]; exact hm.mappedEq r hr off hoff
    scalarBytes := fun r hr off hoff hsc => by
      rcases hregEq r hr with hfull | hempty
      · rw [(hfull off hoff).1, (hfull off hoff).2]; exact hroMem.scalarBytes r hr off hoff hsc
      · rw [(hempty off hoff).1, (hempty off hoff).2]; exact hm.scalarBytes r hr off hoff hsc
    ptrSlots := fun r hr sd hsd q hq v₁ v₂ hl₁ hl₂ => by
      have hsdLe := hvp.valid₁.structSize r hr sd hsd
      have hqBd := StructDesc.slotKind_ne_scal_bounds hq
      rcases hregEq r hr with hfull | hempty
      · have h1 : loadVal (roLoadMem ro₁.mem m₁) i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) =
            loadVal ro₁.mem i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) :=
          loadVal_i64_congr_mem fun i hi => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hfull (8 * q + i) (by omega)).1
        have h2 : loadVal (roLoadMem ro₂.mem m₂) i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) =
            loadVal ro₂.mem i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) :=
          loadVal_i64_congr_mem fun i hi => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hfull (8 * q + i) (by omega)).2
        rw [h1] at hl₁; rw [h2] at hl₂
        exact hroMem.ptrSlots r hr sd hsd q hq v₁ v₂ hl₁ hl₂
      · have h1 : loadVal (roLoadMem ro₁.mem m₁) i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) =
            loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) :=
          loadVal_i64_congr_mem fun i hi => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hempty (8 * q + i) (by omega)).1
        have h2 : loadVal (roLoadMem ro₂.mem m₂) i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) =
            loadVal m₂ i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) :=
          loadVal_i64_congr_mem fun i hi => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hempty (8 * q + i) (by omega)).2
        rw [h1] at hl₁; rw [h2] at hl₂
        exact hm.ptrSlots r hr sd hsd q hq v₁ v₂ hl₁ hl₂
    fieldRanges₁ := fun r hr sd hsd fr hfr hbd bs hbs => by
      have hsdLe := hvp.valid₁.structSize r hr sd hsd
      rcases hregEq r hr with hfull | hempty
      · have h1 : (roLoadMem ro₁.mem m₁).loadBytes (ρ₁.base r + BitVec.ofNat 64 fr.off) fr.width =
            ro₁.mem.loadBytes (ρ₁.base r + BitVec.ofNat 64 fr.off) fr.width :=
          loadBytes_congr_mem fun i hi => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hfull (fr.off + i) (by omega)).1
        rw [h1] at hbs; exact hroMem.fieldRanges₁ r hr sd hsd fr hfr hbd bs hbs
      · have h1 : (roLoadMem ro₁.mem m₁).loadBytes (ρ₁.base r + BitVec.ofNat 64 fr.off) fr.width =
            m₁.loadBytes (ρ₁.base r + BitVec.ofNat 64 fr.off) fr.width :=
          loadBytes_congr_mem fun i hi => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hempty (fr.off + i) (by omega)).1
        rw [h1] at hbs; exact hm.fieldRanges₁ r hr sd hsd fr hfr hbd bs hbs
    fieldRanges₂ := fun r hr sd hsd fr hfr hbd bs hbs => by
      have hsdLe := hvp.valid₁.structSize r hr sd hsd
      rcases hregEq r hr with hfull | hempty
      · have h2 : (roLoadMem ro₂.mem m₂).loadBytes (ρ₂.base r + BitVec.ofNat 64 fr.off) fr.width =
            ro₂.mem.loadBytes (ρ₂.base r + BitVec.ofNat 64 fr.off) fr.width :=
          loadBytes_congr_mem fun i hi => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hfull (fr.off + i) (by omega)).2
        rw [h2] at hbs; exact hroMem.fieldRanges₂ r hr sd hsd fr hfr hbd bs hbs
      · have h2 : (roLoadMem ro₂.mem m₂).loadBytes (ρ₂.base r + BitVec.ofNat 64 fr.off) fr.width =
            m₂.loadBytes (ρ₂.base r + BitVec.ofNat 64 fr.off) fr.width :=
          loadBytes_congr_mem fun i hi => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hempty (fr.off + i) (by omega)).2
        rw [h2] at hbs; exact hm.fieldRanges₂ r hr sd hsd fr hfr hbd bs hbs
  }

/-! ## 2. Lifting `RoCodeRel` Across `pushStack` -/

/-- Lift `RoCodeRel` across pushing a fresh scalar stack region `[p₁, p₁ + sz)` / `[p₂, p₂ + sz)`
disjoint from `.rodata` memory. -/
theorem RoCodeRel.pushStack {rc : RoRelocCfg} {sigs : SigLookup} {fnSigs : FnSigLookup}
    {ρ₁ ρ₂ : Placement} {ro₁ ro₂ : RoState} {cm₁ cm₂ : RoCodeMap}
    {p₁ p₂ : BitVec 64} {sz : Nat}
    (hg : GoodPair rc.cfg ρ₁ ρ₂)
    (hg' : GoodPair rc.pushStack.cfg
      (ρ₁.pushStack rc.cfg.numRegions p₁ sz) (ρ₂.pushStack rc.cfg.numRegions p₂ sz))
    (hslots : rc.cfg.slotsInBounds)
    (hp1 : p₁.toNat + totalRegionSize rc.cfg ρ₁ + 1 < 2 ^ 64)
    (hp2 : p₂.toNat + totalRegionSize rc.cfg ρ₂ + 1 < 2 ^ 64)
    (hro : RoCodeRel rc sigs fnSigs ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂)
    (hroDisj1 : ∀ off < sz, ro₁.mem.get? (p₁ + BitVec.ofNat 64 off) = none)
    (hroDisj2 : ∀ off < sz, ro₂.mem.get? (p₂ + BitVec.ofNat 64 off) = none) :
    RoCodeRel rc.pushStack sigs fnSigs
      (ρ₁.pushStack rc.cfg.numRegions p₁ sz) (ρ₂.pushStack rc.cfg.numRegions p₂ sz)
      ro₁ ro₂ cm₁ cm₂ := by
  let cfg' := rc.pushStack.cfg
  let ρ₁' := ρ₁.pushStack rc.cfg.numRegions p₁ sz
  let ρ₂' := ρ₂.pushStack rc.cfg.numRegions p₂ sz
  have hnum : cfg'.numRegions = rc.cfg.numRegions + 1 := by
    simp [cfg', RoRelocCfg.pushStack, RelocCfg.numRegions]
  refine {
    roSymAddr := fun sym r off hlk => by
      obtain ⟨hr, h1, h2, hoff⟩ := hro.roSymAddr sym r off hlk
      refine ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, ?_, ?_, ?_⟩ <;>
        simpa [ρ₁', ρ₂', Placement.pushStack, Nat.ne_of_lt hr]
    roMemRel := fun m₁ m₂ hd1 hd2 hm => by
      let m₁_old := freeMemRange m₁ p₁ sz
      let m₂_old := freeMemRange m₂ p₂ sz
      have hm_old : MemRel rc.cfg ρ₁ ρ₂ m₁_old m₂_old :=
        memRel_freeStack hg' hslots hm
      have hcomb_old : MemRel rc.cfg ρ₁ ρ₂ (roLoadMem ro₁.mem m₁_old) (roLoadMem ro₂.mem m₂_old) :=
        hro.roMemRel m₁_old m₂_old (freeMemRange_inter_empty hd1) (freeMemRange_inter_empty hd2)
          hm_old
      have holdEq : ∀ {m roMem : Mem 64} {ρ : Placement} {p : BitVec 64}
          (hV' : ValidPlacement cfg' (ρ.pushStack rc.cfg.numRegions p sz))
          (r : RegionId) (hr : r < rc.cfg.numRegions) (off : Nat) (hoff : off < ρ.size r),
          (roLoadMem roMem m).get? (ρ.base r + BitVec.ofNat 64 off) =
            (roLoadMem roMem (freeMemRange m p sz)).get? (ρ.base r + BitVec.ofNat 64 off) := by
        intro m roMem ρ p hV' r hr off hoff
        have hnex : ¬∃ i < sz, ρ.base r + BitVec.ofNat 64 off = p + BitVec.ofNat 64 i := by
          rintro ⟨i, hi, heq⟩
          have h1 : inRegion (ρ.pushStack rc.cfg.numRegions p sz) r
              (ρ.base r + BitVec.ofNat 64 off) :=
            ⟨off, by simpa [Placement.pushStack, Nat.ne_of_lt hr] using hoff,
              by simp [Placement.pushStack, Nat.ne_of_lt hr]⟩
          have h2 : inRegion (ρ.pushStack rc.cfg.numRegions p sz) rc.cfg.numRegions
              (ρ.base r + BitVec.ofNat 64 off) :=
            ⟨i, by simp [Placement.pushStack, hi], by simp [Placement.pushStack, heq]⟩
          exact hV'.disjoint r (by rw [hnum]; exact Nat.lt_succ_of_lt hr) rc.cfg.numRegions
            (by rw [hnum]; exact Nat.lt_succ_self _) (Nat.ne_of_lt hr) _ h1 h2
        have hfr : (freeMemRange m p sz).get? (ρ.base r + BitVec.ofNat 64 off) =
            m.get? (ρ.base r + BitVec.ofNat 64 off) := by
          rw [get?_freeMemRange_eq]; simp only [hnex, ↓reduceIte]
        unfold roLoadMem
        simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
          Std.ExtHashMap.getElem?_union]
        simp only [← Std.ExtHashMap.get?_eq_getElem?, hfr]
      refine {
        dom₁ := fun q hq => by
          unfold roLoadMem at hq
          rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
            Std.ExtHashMap.getElem?_union] at hq
          cases hm1 : m₁[q]? with
          | some _ =>
            exact hm.dom₁ q (by rw [Std.ExtHashMap.get?_eq_getElem?, hm1]; rfl)
          | none =>
            rw [hm1, Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?] at hq
            have hqOld : ((roLoadMem ro₁.mem m₁_old).get? q).isSome := by
              unfold roLoadMem
              rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
                Std.ExtHashMap.getElem?_union]
              cases hmo : m₁_old[q]? with
              | some _ => rfl
              | none =>
                rw [Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?]
                exact hq
            obtain ⟨r, hr, off, hoff, rfl⟩ := hcomb_old.dom₁ q hqOld
            exact ⟨r, by rw [hnum]; exact Nat.lt_succ_of_lt hr, off,
              by simpa [Placement.pushStack, Nat.ne_of_lt hr] using hoff,
              by simp [Placement.pushStack, Nat.ne_of_lt hr]⟩
        dom₂ := fun q hq => by
          unfold roLoadMem at hq
          rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
            Std.ExtHashMap.getElem?_union] at hq
          cases hm2 : m₂[q]? with
          | some _ =>
            exact hm.dom₂ q (by rw [Std.ExtHashMap.get?_eq_getElem?, hm2]; rfl)
          | none =>
            rw [hm2, Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?] at hq
            have hqOld : ((roLoadMem ro₂.mem m₂_old).get? q).isSome := by
              unfold roLoadMem
              rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
                Std.ExtHashMap.getElem?_union]
              cases hmo : m₂_old[q]? with
              | some _ => rfl
              | none =>
                rw [Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?]
                exact hq
            obtain ⟨r, hr, off, hoff, rfl⟩ := hcomb_old.dom₂ q hqOld
            exact ⟨r, by rw [hnum]; exact Nat.lt_succ_of_lt hr, off,
              by simpa [Placement.pushStack, Nat.ne_of_lt hr] using hoff,
              by simp [Placement.pushStack, Nat.ne_of_lt hr]⟩
        mappedEq := fun r hr off hoff => by
          rw [hnum] at hr
          by_cases hlt : r < rc.cfg.numRegions
          · simp only [Placement.pushStack, Nat.ne_of_lt hlt, ↓reduceIte] at hoff ⊢
            rw [holdEq hg'.valid₁ r hlt off hoff,
              holdEq hg'.valid₂ r hlt off ((hg.sameSize r hlt) ▸ hoff)]
            exact hcomb_old.mappedEq r hlt off hoff
          · have rfl_r : r = rc.cfg.numRegions := by omega
            subst rfl_r
            simp only [Placement.pushStack, ↓reduceIte] at hoff ⊢
            rw [get?_roLoadMem_of_roNone (hroDisj1 off hoff),
              get?_roLoadMem_of_roNone (hroDisj2 off hoff)]
            have hme := hm.mappedEq rc.cfg.numRegions (by rw [hnum]; omega) off
              (by simp [Placement.pushStack, hoff])
            simpa [Placement.pushStack] using hme
        scalarBytes := fun r hr off hoff hsc => by
          rw [hnum] at hr
          by_cases hlt : r < rc.cfg.numRegions
          · simp only [Placement.pushStack, Nat.ne_of_lt hlt, ↓reduceIte] at hoff ⊢
            dsimp only [RoRelocCfg.pushStack] at hsc
            rw [isScalarByte_pushStack_lt hlt] at hsc
            rw [holdEq hg'.valid₁ r hlt off hoff,
              holdEq hg'.valid₂ r hlt off ((hg.sameSize r hlt) ▸ hoff)]
            exact hcomb_old.scalarBytes r hlt off hoff hsc
          · have rfl_r : r = rc.cfg.numRegions := by omega
            subst rfl_r
            simp only [Placement.pushStack, ↓reduceIte] at hoff ⊢
            rw [get?_roLoadMem_of_roNone (hroDisj1 off hoff),
              get?_roLoadMem_of_roNone (hroDisj2 off hoff)]
            have hsb := hm.scalarBytes rc.cfg.numRegions (by rw [hnum]; omega) off
              (by simp [Placement.pushStack, hoff]) hsc
            simpa [Placement.pushStack] using hsb
        ptrSlots := fun r hr sd hsd q hq v₁ v₂ hl₁ hl₂ => by
          rw [hnum] at hr
          dsimp only [RoRelocCfg.pushStack] at hsd
          by_cases hlt : r < rc.cfg.numRegions
          · rw [struct?_pushStack_lt hlt] at hsd
            simp only [Placement.pushStack, Nat.ne_of_lt hlt, ↓reduceIte] at hl₁ hl₂
            have hsdLe := hg.valid₁.structSize r hlt sd hsd
            have hqBd := StructDesc.slotKind_ne_scal_bounds hq
            have h1 : loadVal (roLoadMem ro₁.mem m₁) i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) =
                loadVal (roLoadMem ro₁.mem m₁_old) i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) :=
              loadVal_i64_congr_mem fun i hi => by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                exact holdEq hg'.valid₁ r hlt (8 * q + i) (by omega)
            have h2 : loadVal (roLoadMem ro₂.mem m₂) i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) =
                loadVal (roLoadMem ro₂.mem m₂_old) i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) :=
              loadVal_i64_congr_mem fun i hi => by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                exact holdEq hg'.valid₂ r hlt (8 * q + i) (by rw [← hg.sameSize r hlt]; omega)
            rw [h1] at hl₁; rw [h2] at hl₂
            exact valRel_pushStack hg.sameSize hp1 hp2
              (hcomb_old.ptrSlots r hlt sd hsd q hq v₁ v₂ hl₁ hl₂)
          · have rfl_r : r = rc.cfg.numRegions := by omega
            subst rfl_r; rw [struct?_pushStack_eq] at hsd; cases hsd
        fieldRanges₁ := fun r hr sd hsd fr hfr hbd bs hbs => by
          rw [hnum] at hr
          dsimp only [RoRelocCfg.pushStack] at hsd
          by_cases hlt : r < rc.cfg.numRegions
          · rw [struct?_pushStack_lt hlt] at hsd
            simp only [Placement.pushStack, Nat.ne_of_lt hlt, ↓reduceIte] at hbs
            have hsdLe := hg.valid₁.structSize r hlt sd hsd
            have h1 :
                (roLoadMem ro₁.mem m₁).loadBytes (ρ₁.base r + BitVec.ofNat 64 fr.off) fr.width =
                (roLoadMem ro₁.mem m₁_old).loadBytes
                  (ρ₁.base r + BitVec.ofNat 64 fr.off) fr.width :=
              loadBytes_congr_mem fun i hi => by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                exact holdEq hg'.valid₁ r hlt (fr.off + i) (by omega)
            rw [h1] at hbs
            exact hcomb_old.fieldRanges₁ r hlt sd hsd fr hfr hbd bs hbs
          · have rfl_r : r = rc.cfg.numRegions := by omega
            subst rfl_r; rw [struct?_pushStack_eq] at hsd; cases hsd
        fieldRanges₂ := fun r hr sd hsd fr hfr hbd bs hbs => by
          rw [hnum] at hr
          dsimp only [RoRelocCfg.pushStack] at hsd
          by_cases hlt : r < rc.cfg.numRegions
          · rw [struct?_pushStack_lt hlt] at hsd
            simp only [Placement.pushStack, Nat.ne_of_lt hlt, ↓reduceIte] at hbs
            have hsdLe := hg.valid₂.structSize r hlt sd hsd
            have h2 :
                (roLoadMem ro₂.mem m₂).loadBytes (ρ₂.base r + BitVec.ofNat 64 fr.off) fr.width =
                (roLoadMem ro₂.mem m₂_old).loadBytes
                  (ρ₂.base r + BitVec.ofNat 64 fr.off) fr.width :=
              loadBytes_congr_mem fun i hi => by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                exact holdEq hg'.valid₂ r hlt (fr.off + i) (by omega)
            rw [h2] at hbs
            exact hcomb_old.fieldRanges₂ r hlt sd hsd fr hfr hbd bs hbs
          · have rfl_r : r = rc.cfg.numRegions := by omega
            subst rfl_r; rw [struct?_pushStack_eq] at hsd; cases hsd
      }
    fnAddrAgree := hro.fnAddrAgree
    symOfAddrAgree₁ := hro.symOfAddrAgree₁
    symOfAddrAgree₂ := hro.symOfAddrAgree₂
    codeSigAgree := hro.codeSigAgree
  }

/-! ## 3. Geometric `StackArena` Invariant & Non-Vacuous `StackAllocStepOk` Constructor -/

/-- Geometric stack-arena invariant on `[spLo₁, sp₁)` and `[spLo₂, sp₂)` guaranteeing
`StackAllocStepOk` for every `size < 2 ^ 31` allocation whose aligned bump lands in-arena. -/
structure StackArena (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (ro₁ ro₂ : RoState)
    (spLo₁ sp₁ spLo₂ sp₂ : Nat) : Prop where
  lo₁_pos : 0 < spLo₁
  lo₂_pos : 0 < spLo₂
  lo₁_le : spLo₁ ≤ sp₁
  lo₂_le : spLo₂ ≤ sp₂
  align₁ : 16 ∣ sp₁
  align₂ : 16 ∣ sp₂
  fits₁ : sp₁ + relocSlack < 2 ^ 64
  fits₂ : sp₂ + relocSlack < 2 ^ 64
  total₁ : totalRegionSize cfg ρ₁ + (sp₁ - spLo₁) < relocMaxTotalSize
  total₂ : totalRegionSize cfg ρ₂ + (sp₂ - spLo₂) < relocMaxTotalSize
  headroom₁ : sp₁ + totalRegionSize cfg ρ₁ + 1 < 2 ^ 64
  headroom₂ : sp₂ + totalRegionSize cfg ρ₂ + 1 < 2 ^ 64
  disjReg₁ : ∀ r < cfg.numRegions, ∀ a, spLo₁ ≤ a → a < sp₁ →
    ¬ inRegion ρ₁ r (BitVec.ofNat 64 a)
  disjReg₂ : ∀ r < cfg.numRegions, ∀ a, spLo₂ ≤ a → a < sp₂ →
    ¬ inRegion ρ₂ r (BitVec.ofNat 64 a)
  disjRo₁ : ∀ a, spLo₁ ≤ a → a < sp₁ → ro₁.mem.get? (BitVec.ofNat 64 a) = none
  disjRo₂ : ∀ a, spLo₂ ≤ a → a < sp₂ → ro₂.mem.get? (BitVec.ofNat 64 a) = none
  disjCross :
    (∀ a, spLo₁ ≤ a → a < sp₁ → ¬ (spLo₂ ≤ a ∧ a < sp₂)) ∧
    (∀ r < cfg.numRegions, ∀ a, spLo₁ ≤ a → a < sp₁ → ¬ inRegion ρ₂ r (BitVec.ofNat 64 a)) ∧
    (∀ r < cfg.numRegions, ∀ a, spLo₂ ≤ a → a < sp₂ → ¬ inRegion ρ₁ r (BitVec.ofNat 64 a)) ∧
    (BitVec.ofNat 64 sp₂ - BitVec.ofNat 64 sp₁ ≠ 0#64 →
      ∀ p, inDom cfg ρ₁ p → ¬ inDom cfg ρ₂ p)
  shiftStkReg :
    let δs := BitVec.ofNat 64 sp₂ - BitVec.ofNat 64 sp₁
    (∀ r < cfg.numRegions, ∀ a, spLo₁ ≤ a → a < sp₁ →
      let p₂ := BitVec.ofNat 64 a + ρ₁.delta ρ₂ r
      ¬ (∃ b, spLo₂ ≤ b ∧ b < sp₂ ∧ p₂ = BitVec.ofNat 64 b) ∧
      ∀ r₂ < cfg.numRegions, ¬ inRegion ρ₂ r₂ p₂) ∧
    (∀ r < cfg.numRegions, ∀ r₁ < cfg.numRegions, ∀ p,
      inRegion ρ₁ r₁ p →
      ¬ (∃ b, spLo₂ ≤ b ∧ b < sp₂ ∧ p + ρ₁.delta ρ₂ r = BitVec.ofNat 64 b)) ∧
    (∀ r₁ < cfg.numRegions, ∀ p,
      inRegion ρ₁ r₁ p →
      ¬ (∃ b, spLo₂ ≤ b ∧ b < sp₂ ∧ p + δs = BitVec.ofNat 64 b) ∧
      ∀ r₂ < cfg.numRegions, ¬ inRegion ρ₂ r₂ (p + δs))

private theorem nextGuestSp_props {sp size sp' : Nat} {p : BitVec 64}
    (h : nextGuestSp sp size = some (sp', p)) :
    size ≤ sp ∧ sp ≤ 0xFFFFFFFFFFFFFFFF ∧
    sp' = ((sp - size) / 16) * 16 ∧ p = BitVec.ofNat 64 sp' ∧
    16 ∣ sp' ∧ sp' + size ≤ sp ∧ p.toNat = sp' := by
  unfold nextGuestSp at h
  split at h
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hle : ((sp - size) / 16) * 16 ≤ sp - size := Nat.div_mul_le_self _ 16
    refine ⟨hcond.1, hcond.2, rfl, rfl, ⟨(sp - size) / 16, by omega⟩, by omega, ?_⟩
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · cases h

private theorem nextGuestSp_delta_eq {sp₁ sp₂ size sp₁' sp₂' : Nat} {p₁ p₂ : BitVec 64}
    (hal1 : 16 ∣ sp₁) (hal2 : 16 ∣ sp₂)
    (h1 : nextGuestSp sp₁ size = some (sp₁', p₁))
    (h2 : nextGuestSp sp₂ size = some (sp₂', p₂)) :
    p₂ - p₁ = BitVec.ofNat 64 sp₂ - BitVec.ofNat 64 sp₁ := by
  obtain ⟨hle1, _, rsp1, rp1, _, _, _⟩ := nextGuestSp_props h1
  obtain ⟨hle2, _, rsp2, rp2, _, _, _⟩ := nextGuestSp_props h2
  obtain ⟨a, rfl⟩ := hal1
  obtain ⟨b, rfl⟩ := hal2
  have hsub : ∀ (k : Nat), size ≤ 16 * k →
      ((16 * k - size) / 16) * 16 + ((size + 15) / 16) * 16 = 16 * k := by
    intro k hk; omega
  have heq1 := hsub a hle1
  have heq2 := hsub b hle2
  subst rp1; subst rp2; subst rsp1; subst rsp2
  let k : BitVec 64 := BitVec.ofNat 64 (((size + 15) / 16) * 16)
  have hbv1 : BitVec.ofNat 64 (((16 * a - size) / 16) * 16) + k = BitVec.ofNat 64 (16 * a) := by
    rw [← BitVec.ofNat_add, heq1]
  have hbv2 : BitVec.ofNat 64 (((16 * b - size) / 16) * 16) + k = BitVec.ofNat 64 (16 * b) := by
    rw [← BitVec.ofNat_add, heq2]
  have hp1' : BitVec.ofNat 64 (((16 * a - size) / 16) * 16) = BitVec.ofNat 64 (16 * a) - k := by
    rw [← hbv1, BitVec.add_sub_cancel]
  have hp2' : BitVec.ofNat 64 (((16 * b - size) / 16) * 16) = BitVec.ofNat 64 (16 * b) - k := by
    rw [← hbv2, BitVec.add_sub_cancel]
  rw [hp1', hp2']; wnf_omega

private theorem validPlacement_pushStack {cfg : RelocCfg} {ρ : Placement}
    {spLo sp size sp' : Nat} {p : BitVec 64}
    (hV : ValidPlacement cfg ρ)
    (hloPos : 0 < spLo) (hloLe : spLo ≤ sp') (hfits : sp + relocSlack < 2 ^ 64)
    (htot : totalRegionSize cfg ρ + (sp - spLo) < relocMaxTotalSize)
    (hdisj : ∀ r < cfg.numRegions, ∀ a, spLo ≤ a → a < sp → ¬ inRegion ρ r (BitVec.ofNat 64 a))
    (hsp : nextGuestSp sp size = some (sp', p)) :
    ValidPlacement ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
      (ρ.pushStack cfg.numRegions p size) := by
  obtain ⟨_, _, _, _, hdvd16, haddLe, hpNat⟩ := nextGuestSp_props hsp
  let cfg' : RelocCfg := ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
  let ρ' := ρ.pushStack cfg.numRegions p size
  have hnum : cfg'.numRegions = cfg.numRegions + 1 := by simp [cfg', RelocCfg.numRegions]
  have hspecLt : ∀ r < cfg.numRegions, cfg'.regionSpec r = cfg.regionSpec r := fun r hr => by
    unfold RelocCfg.regionSpec; rw [listGet?_append_left cfg.regions _ r hr]
  have hspecEq : cfg'.regionSpec cfg.numRegions = { alignLog2 := 4, struct? := none } := by
    unfold RelocCfg.regionSpec
    rw [listGet?_append_right cfg.regions _ cfg.numRegions (Nat.le_refl _)]
    simp [RelocCfg.numRegions, listGet?]
  refine {
    nonnull := fun r hr => by
      rw [hnum] at hr
      by_cases hlt : r < cfg.numRegions
      · simpa [Placement.pushStack, Nat.ne_of_lt hlt] using hV.nonnull r hlt
      · have rfl_r : r = cfg.numRegions := by omega
        subst rfl_r; simp only [Placement.pushStack, ↓reduceIte]
        intro h0
        have : p.toNat = 0 := congrArg BitVec.toNat h0
        omega
    alignBound := fun r hr => by
      rw [hnum] at hr
      by_cases hlt : r < cfg.numRegions
      · unfold RelocCfg.alignLog2; rw [hspecLt r hlt]; exact hV.alignBound r hlt
      · have rfl_r : r = cfg.numRegions := by omega
        subst rfl_r; unfold RelocCfg.alignLog2; rw [hspecEq]; decide
    aligned := fun r hr => by
      rw [hnum] at hr
      by_cases hlt : r < cfg.numRegions
      · have hal : cfg'.alignLog2 r = cfg.alignLog2 r := by
          unfold RelocCfg.alignLog2; rw [hspecLt r hlt]
        rw [hal]
        simpa [Placement.pushStack, Nat.ne_of_lt hlt] using hV.aligned r hlt
      · have rfl_r : r = cfg.numRegions := by omega
        subst rfl_r; unfold RelocCfg.alignLog2; rw [hspecEq]
        simp only [Placement.pushStack, ↓reduceIte]; rw [hpNat]; exact hdvd16
    structSize := fun r hr sd hsd => by
      rw [hnum] at hr
      by_cases hlt : r < cfg.numRegions
      · rw [struct?_pushStack_lt hlt] at hsd
        simpa [Placement.pushStack, Nat.ne_of_lt hlt] using hV.structSize r hlt sd hsd
      · have rfl_r : r = cfg.numRegions := by omega
        subst rfl_r; rw [struct?_pushStack_eq] at hsd; cases hsd
    fits := fun r hr => by
      rw [hnum] at hr
      by_cases hlt : r < cfg.numRegions
      · simpa [Placement.pushStack, Nat.ne_of_lt hlt] using hV.fits r hlt
      · have rfl_r : r = cfg.numRegions := by omega
        subst rfl_r; simp only [Placement.pushStack, ↓reduceIte]; omega
    totalSize := by
      rw [totalRegionSize_pushStack]; omega
    disjoint := fun r₁ hr₁ r₂ hr₂ hne q hq1 hq2 => by
      rw [hnum] at hr₁ hr₂
      have hinStk : ∀ {q : BitVec 64}, inRegion ρ' cfg.numRegions q →
          ∃ a, spLo ≤ a ∧ a < sp ∧ q = BitVec.ofNat 64 a := by
        rintro q ⟨off, hoff, rfl⟩
        simp only [ρ', Placement.pushStack, ↓reduceIte] at hoff ⊢
        refine ⟨sp' + off, by omega, by omega, ?_⟩
        have hpEq : p = BitVec.ofNat 64 sp' := by
          apply BitVec.eq_of_toNat_eq; simp [hpNat, Nat.mod_eq_of_lt (by omega : sp' < 2 ^ 64)]
        rw [hpEq, BitVec.ofNat_add]
      have hinOld : ∀ {r : RegionId} (hr : r < cfg.numRegions) {q : BitVec 64},
          inRegion ρ' r q → inRegion ρ r q := by
        rintro r hr q ⟨off, hoff, hq⟩
        exact ⟨off, by simpa [ρ', Placement.pushStack, Nat.ne_of_lt hr] using hoff,
          by simpa [ρ', Placement.pushStack, Nat.ne_of_lt hr] using hq⟩
      by_cases h1 : r₁ < cfg.numRegions <;> by_cases h2 : r₂ < cfg.numRegions
      · exact hV.disjoint r₁ h1 r₂ h2 hne q (hinOld h1 hq1) (hinOld h2 hq2)
      · have rfl_2 : r₂ = cfg.numRegions := by omega
        subst rfl_2
        obtain ⟨a, ha1, ha2, rfl⟩ := hinStk hq2
        exact hdisj r₁ h1 a ha1 ha2 (hinOld h1 hq1)
      · have rfl_1 : r₁ = cfg.numRegions := by omega
        subst rfl_1
        obtain ⟨a, ha1, ha2, rfl⟩ := hinStk hq1
        exact hdisj r₂ h2 a ha1 ha2 (hinOld h2 hq2)
      · omega
  }

/-- Non-vacuous constructor proving `StackAllocStepOk` from a geometric `StackArena` invariant. -/
theorem StackAllocStepOk.ofStackArena {rc : RoRelocCfg} {sigs : SigLookup} {fnSigs : FnSigLookup}
    {M : Module} {ρ₁ ρ₂ : Placement} {ro₁ ro₂ : RoState} {cm₁ cm₂ : RoCodeMap}
    {spLo₁ sp₁ spLo₂ sp₂ : Nat}
    (hg : GoodPair rc.cfg ρ₁ ρ₂)
    (hro : RoCodeRel rc sigs fnSigs ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂)
    (hslots : rc.cfg.slotsInBounds)
    (hcal' : CalleeRelocCheckedRo rc.pushStack sigs fnSigs M)
    (harena : StackArena rc.cfg ρ₁ ρ₂ ro₁ ro₂ spLo₁ sp₁ spLo₂ sp₂) :
    StackAllocStepOk rc sigs fnSigs M ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ spLo₁ sp₁ spLo₂ sp₂ := by
  refine ⟨hslots, fun size sp₁' sp₂' p₁ p₂ _ hsp1 hsp2 hlo1 hlo2 => ?_⟩
  let rStk := rc.cfg.numRegions
  let rc' := rc.pushStack
  let ρ₁' := ρ₁.pushStack rStk p₁ size
  let ρ₂' := ρ₂.pushStack rStk p₂ size
  have hnum : rc'.cfg.numRegions = rc.cfg.numRegions + 1 := by
    simp [rc', RoRelocCfg.pushStack, RelocCfg.numRegions]
  obtain ⟨_, _, _, rp1, _, hadd1, hp1Nat⟩ := nextGuestSp_props hsp1
  obtain ⟨_, _, _, rp2, _, hadd2, hp2Nat⟩ := nextGuestSp_props hsp2
  have hV1' : ValidPlacement rc'.cfg ρ₁' :=
    validPlacement_pushStack hg.valid₁ harena.lo₁_pos hlo1 harena.fits₁ harena.total₁
      harena.disjReg₁ hsp1
  have hV2' : ValidPlacement rc'.cfg ρ₂' :=
    validPlacement_pushStack hg.valid₂ harena.lo₂_pos hlo2 harena.fits₂ harena.total₂
      harena.disjReg₂ hsp2
  have hsame' : ∀ r < rc'.cfg.numRegions, ρ₁'.size r = ρ₂'.size r := fun r hr => by
    rw [hnum] at hr
    by_cases hlt : r < rc.cfg.numRegions
    · simpa [ρ₁', ρ₂', rStk, Placement.pushStack, Nat.ne_of_lt hlt] using hg.sameSize r hlt
    · have rfl_r : r = rStk := by omega
      subst rfl_r; simp [ρ₁', ρ₂', Placement.pushStack]
  have hδstk : ρ₁'.delta ρ₂' rStk = BitVec.ofNat 64 sp₂ - BitVec.ofNat 64 sp₁ := by
    unfold Placement.delta
    simp only [ρ₁', ρ₂', Placement.pushStack, ↓reduceIte]
    exact nextGuestSp_delta_eq harena.align₁ harena.align₂ hsp1 hsp2
  have hδold : ∀ r < rc.cfg.numRegions, ρ₁'.delta ρ₂' r = ρ₁.delta ρ₂ r := fun r hr => by
    unfold Placement.delta
    simp [ρ₁', ρ₂', rStk, Placement.pushStack, Nat.ne_of_lt hr]
  have hinOld₁ : ∀ {r : RegionId} (hr : r < rc.cfg.numRegions) {q : BitVec 64},
      inRegion ρ₁' r q → inRegion ρ₁ r q := by
    rintro r hr q ⟨off, hoff, hq⟩
    exact ⟨off, by simpa [ρ₁', rStk, Placement.pushStack, Nat.ne_of_lt hr] using hoff,
      by simpa [ρ₁', rStk, Placement.pushStack, Nat.ne_of_lt hr] using hq⟩
  have hinOld₂ : ∀ {r : RegionId} (hr : r < rc.cfg.numRegions) {q : BitVec 64},
      inRegion ρ₂' r q → inRegion ρ₂ r q := by
    rintro r hr q ⟨off, hoff, hq⟩
    exact ⟨off, by simpa [ρ₂', rStk, Placement.pushStack, Nat.ne_of_lt hr] using hoff,
      by simpa [ρ₂', rStk, Placement.pushStack, Nat.ne_of_lt hr] using hq⟩
  have hinStk₁ : ∀ {q : BitVec 64}, inRegion ρ₁' rStk q →
      ∃ a, spLo₁ ≤ a ∧ a < sp₁ ∧ q = BitVec.ofNat 64 a := by
    rintro q ⟨off, hoff, rfl⟩
    simp only [ρ₁', Placement.pushStack, ↓reduceIte] at hoff ⊢
    exact ⟨sp₁' + off, by omega, by omega, by rw [rp1, BitVec.ofNat_add]⟩
  have hinStk₂ : ∀ {q : BitVec 64}, inRegion ρ₂' rStk q →
      ∃ b, spLo₂ ≤ b ∧ b < sp₂ ∧ q = BitVec.ofNat 64 b := by
    rintro q ⟨off, hoff, rfl⟩
    simp only [ρ₂', Placement.pushStack, ↓reduceIte] at hoff ⊢
    exact ⟨sp₂' + off, by omega, by omega, by rw [rp2, BitVec.ofNat_add]⟩
  have hcoh1 : ∀ r < rc'.cfg.numRegions, ∀ r₁ < rc'.cfg.numRegions, ∀ r₂ < rc'.cfg.numRegions,
      ∀ q : BitVec 64, inRegion ρ₁' r₁ q → inRegion ρ₂' r₂ (q + ρ₁'.delta ρ₂' r) →
      r₁ = r ∧ r₂ = r := by
    intro r hr r₁ hr₁ r₂ hr₂ q hq1 hq2
    rw [hnum] at hr hr₁ hr₂
    rcases harena.shiftStkReg with ⟨hShA, hShB, hShC⟩
    by_cases hrL : r < rc.cfg.numRegions
    · rw [hδold r hrL] at hq2
      by_cases h1L : r₁ < rc.cfg.numRegions <;> by_cases h2L : r₂ < rc.cfg.numRegions
      · exact hg.shift_coh₁ r hrL r₁ h1L r₂ h2L q (hinOld₁ h1L hq1) (hinOld₂ h2L hq2)
      · have rfl_2 : r₂ = rStk := by omega
        subst rfl_2
        exact absurd (hinStk₂ hq2) (hShB r hrL r₁ h1L q (hinOld₁ h1L hq1))
      · have rfl_1 : r₁ = rStk := by omega
        subst rfl_1
        obtain ⟨a, ha1, ha2, rfl⟩ := hinStk₁ hq1
        exact absurd (hinOld₂ h2L hq2) ((hShA r hrL a ha1 ha2).2 r₂ h2L)
      · have rfl_1 : r₁ = rStk := by omega
        have rfl_2 : r₂ = rStk := by omega
        subst rfl_1; subst rfl_2
        obtain ⟨a, ha1, ha2, rfl⟩ := hinStk₁ hq1
        exact absurd (hinStk₂ hq2) (hShA r hrL a ha1 ha2).1
    · have rfl_r : r = rStk := by omega
      subst rfl_r; rw [hδstk] at hq2
      by_cases h1L : r₁ < rc.cfg.numRegions <;> by_cases h2L : r₂ < rc.cfg.numRegions
      · exact absurd (hinOld₂ h2L hq2) ((hShC r₁ h1L q (hinOld₁ h1L hq1)).2 r₂ h2L)
      · have rfl_2 : r₂ = rStk := by omega
        subst rfl_2
        exact absurd (hinStk₂ hq2) (hShC r₁ h1L q (hinOld₁ h1L hq1)).1
      · have rfl_1 : r₁ = rStk := by omega
        subst rfl_1
        obtain ⟨off, hoff, rfl⟩ := hq1
        simp only [ρ₁', Placement.pushStack, ↓reduceIte] at hoff hq2
        have hq2' : p₁ + BitVec.ofNat 64 off + (BitVec.ofNat 64 sp₂ - BitVec.ofNat 64 sp₁) =
            BitVec.ofNat 64 (sp₂' + off) := by
          have hd := nextGuestSp_delta_eq harena.align₁ harena.align₂ hsp1 hsp2
          rw [← hd, rp2, BitVec.ofNat_add]; wnf_omega
        rw [hq2'] at hq2
        exact absurd (hinOld₂ h2L hq2) (harena.disjReg₂ r₂ h2L (sp₂' + off) (by omega) (by omega))
      · exact ⟨by omega, by omega⟩
  have hg' : GoodPair rc'.cfg ρ₁' ρ₂' := by
    refine {
      valid₁ := hV1'
      valid₂ := hV2'
      sameSize := hsame'
      shift_coh₁ := hcoh1
      shift_coh₂ := fun r hr r₁ hr₁ r₂ hr₂ q hq2 hq1 => by
        have hadd : (q - ρ₁'.delta ρ₂' r) + ρ₁'.delta ρ₂' r = q := BitVec.sub_add_cancel _ _
        exact hcoh1 r hr r₁ hr₁ r₂ hr₂ (q - ρ₁'.delta ρ₂' r) hq1 (hadd.symm ▸ hq2)
      null_disj := fun r hr hne q ⟨r₁, hr₁, hq1⟩ ⟨r₂, hr₂, hq2⟩ => by
        rw [hnum] at hr hr₁ hr₂
        rcases harena.disjCross with ⟨hC1, hC2, hC3, hC4⟩
        by_cases h1L : r₁ < rc.cfg.numRegions <;> by_cases h2L : r₂ < rc.cfg.numRegions
        · by_cases hrL : r < rc.cfg.numRegions
          · rw [hδold r hrL] at hne
            exact hg.null_disj r hrL hne q ⟨r₁, h1L, hinOld₁ h1L hq1⟩ ⟨r₂, h2L, hinOld₂ h2L hq2⟩
          · have rfl_r : r = rStk := by omega
            subst rfl_r; rw [hδstk] at hne
            exact hC4 hne q ⟨r₁, h1L, hinOld₁ h1L hq1⟩ ⟨r₂, h2L, hinOld₂ h2L hq2⟩
        · have rfl_2 : r₂ = rStk := by omega
          subst rfl_2
          obtain ⟨b, hb1, hb2, rfl⟩ := hinStk₂ hq2
          exact hC3 r₁ h1L b hb1 hb2 (hinOld₁ h1L hq1)
        · have rfl_1 : r₁ = rStk := by omega
          subst rfl_1
          obtain ⟨a, ha1, ha2, rfl⟩ := hinStk₁ hq1
          exact hC2 r₂ h2L a ha1 ha2 (hinOld₂ h2L hq2)
        · have rfl_1 : r₁ = rStk := by omega
          have rfl_2 : r₂ = rStk := by omega
          subst rfl_1; subst rfl_2
          obtain ⟨a, ha1, ha2, rfl⟩ := hinStk₁ hq1
          obtain ⟨b, hb1, hb2, heq⟩ := hinStk₂ hq2
          have hab : a = b := by
            have h := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at h
            have hlt1 : a < 2 ^ 64 := by have := harena.fits₁; omega
            have hlt2 : b < 2 ^ 64 := by have := harena.fits₂; omega
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h
            exact h
          subst hab
          exact hC1 a ha1 ha2 ⟨hb1, hb2⟩
    }
  have hp1Head : p₁.toNat + totalRegionSize rc.cfg ρ₁ + 1 < 2 ^ 64 := by
    have := harena.headroom₁; omega
  have hp2Head : p₂.toNat + totalRegionSize rc.cfg ρ₂ + 1 < 2 ^ 64 := by
    have := harena.headroom₂; omega
  have hro' : RoCodeRel rc' sigs fnSigs ρ₁' ρ₂' ro₁ ro₂ cm₁ cm₂ :=
    hro.pushStack hg hg' hslots hp1Head hp2Head
      (fun off hoff => by
        rw [rp1, ← BitVec.ofNat_add]
        exact harena.disjRo₁ (sp₁' + off) (by omega) (by omega))
      (fun off hoff => by
        rw [rp2, ← BitVec.ofNat_add]
        exact harena.disjRo₂ (sp₂' + off) (by omega) (by omega))
  exact ⟨hg', hp1Head, hp2Head, hro', hcal'⟩

end

end LeanQbe.T
