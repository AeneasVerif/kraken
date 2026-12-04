/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocValLemmas
import LeanQbe.T.OpsLemmas

/-!
# Memory Relocation Algebra, `V_mid` State Relocation, and Load/Store Soundness (`RelocMemLemmas`)

Proves symmetry, transitivity, explicit `relocMem` construction into `V_mid`, and `Kraken.Mem 64`
soundness of `checkLoadAddr` (`load_reloc_sound`) and `checkStoreAddr` (`store_reloc_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std
open Std.ExtHashMap

public section

/-! ## 3. Symmetry & Transitivity of `ValRel`, `TupValRel`, and `MemRel` -/

theorem ValRel.symm {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    {k : RKind} {t : Ty} {v₁ v₂ : Val t}
    (h : ValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    ValRel cfg ρ₂ ρ₁ k t v₂ v₁ := by
  cases k with
  | scal s =>
    rcases h with ⟨rfl, hs⟩
    refine ⟨rfl, ?_⟩
    cases s with
    | any | range _ _ _ => cases t <;> exact hs
    | regCap r lo =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases hs with ⟨hr, hlo, hhi⟩
          exact ⟨hr, hlo, (hsz r hr) ▸ hhi⟩
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₂ (.regCap r lo) (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
  | ptr r bnd =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    cases bnd with
    | unbnd =>
      rcases h with ⟨hr, rfl⟩
      refine ⟨hr, ?_⟩
      rw [Placement.delta_symm, ← BitVec.sub_eq_add_neg, BitVec.sub_add_cancel]
    | bnd lo sl =>
      rcases h with ⟨hr, hsl, off, hlo, hhi, rfl, rfl⟩
      exact ⟨hr, hsl, off, hlo, (hsz r hr) ▸ hhi, rfl, rfl⟩
    | strictInReg =>
      rcases h with ⟨hr, off, hoff, rfl, rfl⟩
      exact ⟨hr, off, (hsz r hr) ▸ hoff, rfl, rfl⟩
  | hdr r lo hi step =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, off, hlo, hhi, hdvd, hsl, rfl, rfl⟩
    exact ⟨hr, off, hlo, hhi, hdvd, (hsz r hr) ▸ hsl, rfl, rfl⟩
  | optPtr r bnd =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, ⟨rfl, rfl⟩ | ⟨off, hoff, rfl, rfl⟩⟩
    · exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hr, Or.inr ⟨off, (hsz r hr) ▸ hoff, rfl, rfl⟩⟩
  | optPtrOff r =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, rfl | rfl⟩
    · exact ⟨hr, Or.inl rfl⟩
    · refine ⟨hr, Or.inr ?_⟩
      rw [Placement.delta_symm, ← BitVec.sub_eq_add_neg, BitVec.sub_add_cancel]
  | wrapLimit r =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    exact ⟨h.1, h.2.2, h.2.1⟩

theorem ValRel.trans {cfg : RelocCfg} {ρ₁ ρm ρ₂ : Placement}
    (hVm : ValidPlacement cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    {k : RKind} (htr : k.isTransitive = true) {t : Ty} {v₁ vm v₂ : Val t}
    (h1 : ValRel cfg ρ₁ ρm k t v₁ vm) (h2 : ValRel cfg ρm ρ₂ k t vm v₂) :
    ValRel cfg ρ₁ ρ₂ k t v₁ v₂ := by
  cases k with
  | scal s =>
    rcases h1 with ⟨rfl, hs⟩
    exact ⟨h2.1, hs⟩
  | ptr r bnd =>
    have ht := valRel_bits64_of_nonScal rfl h1; subst ht
    cases bnd with
    | unbnd =>
      rcases h1 with ⟨hr, rfl⟩
      rcases h2 with ⟨_, rfl⟩
      exact ⟨hr, by rw [BitVec.add_assoc, Placement.delta_add]⟩
    | bnd lo sl =>
      rcases h1 with ⟨hr, hsl, o1, hlo1, hhi1, rfl, hvm1⟩
      rcases h2 with ⟨_, _, o2, _, hhi2, hvm2, rfl⟩
      have ho : o1 = o2 := hVm.add_ofNat_inj hr
        (by rw [← hsz1m r hr]; omega) (by omega) (hvm1.symm.trans hvm2)
      subst ho
      exact ⟨hr, hsl, o1, hlo1, hhi1, rfl, rfl⟩
    | strictInReg =>
      rcases h1 with ⟨hr, o1, ho1, rfl, hvm1⟩
      rcases h2 with ⟨_, o2, ho2, hvm2, rfl⟩
      have ho : o1 = o2 := hVm.add_ofNat_inj hr
        (by rw [← hsz1m r hr]; omega) (by omega) (hvm1.symm.trans hvm2)
      subst ho
      exact ⟨hr, o1, ho1, rfl, rfl⟩
  | hdr r lo hi step =>
    have ht := valRel_bits64_of_nonScal rfl h1; subst ht
    rcases h1 with ⟨hr, o1, hlo1, hhi1, hd1, hsl1, rfl, hvm1⟩
    rcases h2 with ⟨_, o2, _, _, _, hsl2, hvm2, rfl⟩
    have ho : o1 = o2 := hVm.add_ofNat_inj hr
      (by rw [← hsz1m r hr]; exact hsl1) hsl2 (hvm1.symm.trans hvm2)
    subst ho
    exact ⟨hr, o1, hlo1, hhi1, hd1, hsl1, rfl, rfl⟩
  | optPtr r bnd =>
    have ht := valRel_bits64_of_nonScal rfl h1; subst ht
    rcases h1 with ⟨hr, ⟨rfl, rfl⟩ | ⟨o1, ho1, rfl, hvm1⟩⟩
    · rcases h2 with ⟨_, ⟨_, rfl⟩ | ⟨o2, ho2, hvm2, rfl⟩⟩
      · exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
      · exfalso
        exact hVm.add_ofNat_ne_zero hr (by cases bnd <;> simp at ho2 <;> omega) hvm2.symm
    · rcases h2 with ⟨_, ⟨hvm2, _⟩ | ⟨o2, ho2, hvm2, rfl⟩⟩
      · exfalso
        have ho1' : o1 ≤ ρm.size r + relocSlack := by
          rw [← hsz1m r hr]; cases bnd <;> simp at ho1 <;> omega
        exact hVm.add_ofNat_ne_zero hr ho1' (hvm1.symm.trans hvm2)
      · have ho1' : o1 ≤ ρm.size r + relocSlack := by
          rw [← hsz1m r hr]; cases bnd <;> simp at ho1 <;> omega
        have ho2' : o2 ≤ ρm.size r + relocSlack := by
          cases bnd <;> simp at ho2 <;> omega
        have ho : o1 = o2 := hVm.add_ofNat_inj hr ho1' ho2' (hvm1.symm.trans hvm2)
        subst ho
        exact ⟨hr, Or.inr ⟨o1, ho1, rfl, rfl⟩⟩
  | optPtrOff _ => cases htr
  | wrapLimit r =>
    have ht := valRel_bits64_of_nonScal rfl h1; subst ht
    exact ⟨h1.1, h1.2.1, h2.2.2⟩

theorem TupValRel.symm {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r) :
    ∀ {ks : List RKind} {ts : List Ty} {xs₁ xs₂ : Tup Val ts},
      TupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ → TupValRel cfg ρ₂ ρ₁ ks ts xs₂ xs₁
  | [], [], (), (), _ => trivial
  | _ :: _, _ :: _, (_, _), (_, _), ⟨hv, htl⟩ =>
      ⟨ValRel.symm hsz hv, TupValRel.symm hsz htl⟩

theorem TupValRel.trans {cfg : RelocCfg} {ρ₁ ρm ρ₂ : Placement}
    (hVm : ValidPlacement cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r) :
    ∀ {ks : List RKind} {ts : List Ty} {xs₁ xsm xs₂ : Tup Val ts},
      ks.all RKind.isTransitive = true →
      TupValRel cfg ρ₁ ρm ks ts xs₁ xsm → TupValRel cfg ρm ρ₂ ks ts xsm xs₂ →
      TupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂
  | [], [], (), (), (), _, _, _ => trivial
  | _ :: _, _ :: _, (_, _), (_, _), (_, _), htr, ⟨h1, ht1⟩, ⟨h2, ht2⟩ => by
      simp only [List.all_cons, Bool.and_eq_true] at htr
      exact ⟨ValRel.trans hVm hsz1m htr.1 h1 h2, TupValRel.trans hVm hsz1m htr.2 ht1 ht2⟩

theorem MemRel.symm {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    {m₁ m₂ : Mem 64} (h : MemRel cfg ρ₁ ρ₂ m₁ m₂) :
    MemRel cfg ρ₂ ρ₁ m₂ m₁ where
  dom₁ := h.dom₂
  dom₂ := h.dom₁
  mappedEq := fun r hr off hoff => (h.mappedEq r hr off ((hsz r hr).symm ▸ hoff)).symm
  scalarBytes := fun r hr off hoff hsc =>
    (h.scalarBytes r hr off ((hsz r hr).symm ▸ hoff) hsc).symm
  ptrSlots := fun r hr sd hsd q hq v₂ v₁ hl₂ hl₁ =>
    ValRel.symm hsz (h.ptrSlots r hr sd hsd q hq v₁ v₂ hl₁ hl₂)
  fieldRanges₁ := h.fieldRanges₂
  fieldRanges₂ := h.fieldRanges₁

theorem MemRel.trans {cfg : RelocCfg} {ρ₁ ρm ρ₂ : Placement}
    (hVm : ValidPlacement cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    {m₁ mm m₂ : Mem 64}
    (h1 : MemRel cfg ρ₁ ρm m₁ mm) (h2 : MemRel cfg ρm ρ₂ mm m₂) :
    MemRel cfg ρ₁ ρ₂ m₁ m₂ where
  dom₁ := h1.dom₁
  dom₂ := h2.dom₂
  mappedEq := fun r hr off hoff =>
    (h1.mappedEq r hr off hoff).trans (h2.mappedEq r hr off ((hsz1m r hr) ▸ hoff))
  scalarBytes := fun r hr off hoff hsc =>
    (h1.scalarBytes r hr off hoff hsc).trans (h2.scalarBytes r hr off ((hsz1m r hr) ▸ hoff) hsc)
  ptrSlots := fun r hr sd hsd q hq v₁ v₂ hl₁ hl₂ => by
    have hq_bd := StructDesc.slotKind_ne_scal_bounds hq
    have hsd_le := hVm.structSize r hr sd hsd
    have h1b := loadVal_some_loadBytes hl₁
    rcases h1b with ⟨bs₁, hbs₁⟩
    have hm_some : (mm.loadBytes (ρm.base r + BitVec.ofNat 64 (8 * q)) 8).isSome := by
      rw [loadBytes_isSome_iff]
      intro i hi
      have h1i : (m₁.get? (ρ₁.base r + BitVec.ofNat 64 (8 * q + i))).isSome := by
        obtain ⟨hbs1_len, hget⟩ := loadBytes_eq_some_iff.mp hbs₁
        have hi64 : i64.bytes = 8 := rfl
        have heq : ρ₁.base r + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 i =
            ρ₁.base r + BitVec.ofNat 64 (8 * q + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [← heq, hget i hi, List.getElem?_eq_getElem (by omega)]; rfl
      have hmi := (h1.mappedEq r hr (8 * q + i) (by rw [hsz1m r hr]; omega)).mp h1i
      have heq2 : ρm.base r + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 i =
          ρm.base r + BitVec.ofNat 64 (8 * q + i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [heq2]; exact hmi
    rcases Option.isSome_iff_exists.mp hm_some with ⟨bsm, hbsm⟩
    let vm := BitVec.ofInt 64 (Int.ofBytes bsm)
    have hlm : loadVal mm i64 (ρm.base r + BitVec.ofNat 64 (8 * q)) = some vm :=
      loadVal_i64_of_loadBytes hbsm
    have htr : (RKind.ofCellKind (sd.slotKind q)).isTransitive = true := by
      cases sd.slotKind q with
      | scal => rfl
      | ptr _ b => cases b <;> rfl
      | optPtr _ _ => rfl
    exact ValRel.trans hVm hsz1m htr
      (h1.ptrSlots r hr sd hsd q hq v₁ vm hl₁ hlm)
      (h2.ptrSlots r hr sd hsd q hq vm v₂ hlm hl₂)
  fieldRanges₁ := h1.fieldRanges₁
  fieldRanges₂ := h2.fieldRanges₂

/-! ## 4. Explicit State Relocation (`relocVal`, `relocTup`, `relocMem`) into `V_mid` -/

theorem relocVal_rel {cfg : RelocCfg} {ρ₁ ρ₂ ρm : Placement}
    (hV₁ : ValidPlacement cfg ρ₁)
    {k : RKind} (htr : k.isTransitive = true) {t : Ty} {v₁ v₂ : Val t}
    (h : ValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    ValRel cfg ρ₁ ρm k t v₁ (relocVal ρ₁ ρm k t v₁) := by
  cases k with
  | scal s => exact ⟨rfl, h.2⟩
  | ptr r bnd =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    cases bnd with
    | unbnd => exact ⟨h.1, rfl⟩
    | bnd lo sl =>
      rcases h with ⟨hr, hsl, off, hlo, hhi, rfl, _⟩
      exact ⟨hr, hsl, off, hlo, hhi, rfl,
        bv64_shift_add (ρ₁.base r) (ρm.base r) (BitVec.ofNat 64 off)⟩
    | strictInReg =>
      rcases h with ⟨hr, off, hoff, rfl, _⟩
      exact ⟨hr, off, hoff, rfl,
        bv64_shift_add (ρ₁.base r) (ρm.base r) (BitVec.ofNat 64 off)⟩
  | hdr r lo hi step =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, off, hlo, hhi, hdvd, hsl, rfl, _⟩
    exact ⟨hr, off, hlo, hhi, hdvd, hsl, rfl,
      bv64_shift_add (ρ₁.base r) (ρm.base r) (BitVec.ofNat 64 off)⟩
  | optPtr r bnd =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, ⟨rfl, _⟩ | ⟨off, hoff, rfl, _⟩⟩
    · exact ⟨hr, Or.inl ⟨rfl, by simp [relocVal]⟩⟩
    · have hne : ρ₁.base r + BitVec.ofNat 64 off ≠ 0#64 :=
        hV₁.add_ofNat_ne_zero hr (by cases bnd <;> simp at hoff <;> omega)
      have hbeq : (ρ₁.base r + BitVec.ofNat 64 off == 0#64) = false := beq_false_of_ne hne
      refine ⟨hr, Or.inr ⟨off, hoff, rfl, ?_⟩⟩
      simp only [relocVal, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact bv64_shift_add (ρ₁.base r) (ρm.base r) (BitVec.ofNat 64 off)
  | optPtrOff _ => cases htr
  | wrapLimit r =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    exact ⟨h.1, h.2.1, rfl⟩

theorem relocTup_rel {cfg : RelocCfg} {ρ₁ ρ₂ ρm : Placement}
    (hV₁ : ValidPlacement cfg ρ₁) :
    ∀ {ks : List RKind} {ts : List Ty} {xs₁ xs₂ : Tup Val ts},
      ks.all RKind.isTransitive = true →
      TupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ →
      TupValRel cfg ρ₁ ρm ks ts xs₁ (relocTup ρ₁ ρm ks ts xs₁)
  | [], [], (), (), _, _ => trivial
  | _ :: _, _ :: _, (_, _), (_, _), htr, ⟨hv, htl⟩ => by
      simp only [List.all_cons, Bool.and_eq_true] at htr
      exact ⟨relocVal_rel hV₁ htr.1 hv, relocTup_rel hV₁ htr.2 htl⟩

private theorem getElem?_ofList_unique {α : Type} {xs : List (BitVec 64 × α)}
    (hpw : xs.Pairwise fun a b => (a.1 == b.1) = false)
    {k : BitVec 64} {v : α} (hmem : (k, v) ∈ xs) :
    (Std.ExtHashMap.ofList xs).get? k = some v := by
  rw [ExtHashMap.get?_eq_getElem?]
  exact ExtHashMap.getElem?_ofList_of_mem (k_beq := by simp) hpw hmem

private theorem relocRegionEntries_mem {cfg : RelocCfg} {ρ₁ ρm : Placement} {m₁ : Mem 64}
    {r : RegionId} {p : BitVec 64} {b : UInt8} :
    (p, b) ∈ relocRegionEntries cfg ρ₁ ρm m₁ r ↔
      ∃ off < ρ₁.size r,
        relocByteAt cfg ρ₁ ρm m₁ r off = some b ∧ p = ρm.base r + BitVec.ofNat 64 off := by
  unfold relocRegionEntries
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨off, hoff, hmap⟩
    rw [List.mem_range] at hoff
    cases hb : relocByteAt cfg ρ₁ ρm m₁ r off with
    | none => rw [hb] at hmap; cases hmap
    | some b' =>
      rw [hb] at hmap; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      rcases hmap with ⟨rfl, rfl⟩
      exact ⟨off, hoff, hb, rfl⟩
  · rintro ⟨off, hoff, hb, rfl⟩
    exact ⟨off, List.mem_range.mpr hoff, by simp [hb]⟩

private theorem relocMem_get?_spec {cfg : RelocCfg} {ρ₁ ρm : Placement}
    (hVm : ValidPlacement cfg ρm)
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    (m₁ : Mem 64) :
    ∀ p : BitVec 64,
      (∀ r < cfg.numRegions, ∀ off < ρ₁.size r, p = ρm.base r + BitVec.ofNat 64 off →
        (relocMem cfg ρ₁ ρm m₁).get? p = relocByteAt cfg ρ₁ ρm m₁ r off) ∧
      (¬ inDom cfg ρm p → (relocMem cfg ρ₁ ρm m₁).get? p = none) := by
  let entries := (List.range cfg.numRegions).flatMap (relocRegionEntries cfg ρ₁ ρm m₁)
  have hmem_iff : ∀ (p : BitVec 64) (b : UInt8), (p, b) ∈ entries ↔
      ∃ r < cfg.numRegions, ∃ off < ρ₁.size r,
        relocByteAt cfg ρ₁ ρm m₁ r off = some b ∧ p = ρm.base r + BitVec.ofNat 64 off := by
    intro p b
    simp only [entries, List.mem_flatMap, List.mem_range, relocRegionEntries_mem]
  have hnodup_keys : entries.Pairwise fun a b => (a.1 == b.1) = false := by
    -- Prove pairwise distinct keys across regions and offsets.
    have hreg_pw : ∀ r < cfg.numRegions,
        (relocRegionEntries cfg ρ₁ ρm m₁ r).Pairwise fun a b => (a.1 == b.1) = false := by
      intro r hr
      unfold relocRegionEntries
      have hpw_range : (List.range (ρ₁.size r)).Pairwise (· < ·) := List.pairwise_lt_range
      have haux : ∀ (offs : List Nat),
          (∀ o ∈ offs, o < ρ₁.size r) → offs.Pairwise (· < ·) →
          (offs.filterMap fun off =>
            (relocByteAt cfg ρ₁ ρm m₁ r off).map fun b =>
              (ρm.base r + BitVec.ofNat 64 off, b)).Pairwise fun a b => (a.1 == b.1) = false := by
        intro offs
        induction offs with
        | nil => intros; exact .nil
        | cons o os ih =>
          intro hbd hpw
          rcases List.pairwise_cons.mp hpw with ⟨hlt, hpw_os⟩
          have hbd_o : o < ρ₁.size r := hbd o List.mem_cons_self
          have hbd_os : ∀ o' ∈ os, o' < ρ₁.size r :=
            fun o' ho' => hbd o' (List.mem_cons_of_mem _ ho')
          simp only [List.filterMap_cons]
          cases hb : relocByteAt cfg ρ₁ ρm m₁ r o with
          | none => exact ih hbd_os hpw_os
          | some b =>
            refine List.pairwise_cons.mpr ⟨?_, ih hbd_os hpw_os⟩
            intro q hq
            rw [List.mem_filterMap] at hq
            obtain ⟨o', ho', hm'⟩ := hq
            cases hb' : relocByteAt cfg ρ₁ ρm m₁ r o' with
            | none => rw [hb'] at hm'; cases hm'
            | some b' =>
              rw [hb'] at hm'; simp only [Option.map_some, Option.some.injEq] at hm'
              subst hm'
              refine beq_false_of_ne fun heq => ?_
              have ho_eq := hVm.add_ofNat_inj hr
                (by rw [← hsz r hr]; omega) (by rw [← hsz r hr]; have := hbd_os o' ho'; omega) heq
              have := hlt o' ho'
              omega
      exact haux (List.range (ρ₁.size r)) (fun _ ho => List.mem_range.mp ho) hpw_range
    have hflat_pw : ∀ (rs : List Nat),
        (∀ r ∈ rs, r < cfg.numRegions) → rs.Pairwise (· ≠ ·) →
        (rs.flatMap (relocRegionEntries cfg ρ₁ ρm m₁)).Pairwise
          fun a b => (a.1 == b.1) = false := by
      intro rs
      induction rs with
      | nil => intros; exact .nil
      | cons r rs ih =>
        intro hbd hpw
        rcases List.pairwise_cons.mp hpw with ⟨hne, hpw_rs⟩
        have hr : r < cfg.numRegions := hbd r List.mem_cons_self
        have hbd_rs : ∀ r' ∈ rs, r' < cfg.numRegions := fun r' hr' =>
          hbd r' (List.mem_cons_of_mem _ hr')
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨hreg_pw r hr, ih hbd_rs hpw_rs, fun a ha b hb => ?_⟩
        rcases a with ⟨pa, ba⟩; rcases b with ⟨pb, bb⟩
        obtain ⟨oa, hoa, _, rfl⟩ := relocRegionEntries_mem.mp ha
        rw [List.mem_flatMap] at hb
        obtain ⟨r', hr', hb'⟩ := hb
        obtain ⟨ob, hob, _, rfl⟩ := relocRegionEntries_mem.mp hb'
        refine beq_false_of_ne fun heq => ?_
        have hin1 : inRegion ρm r (ρm.base r + BitVec.ofNat 64 oa) :=
          ⟨oa, (hsz r hr) ▸ hoa, rfl⟩
        have hin2 : inRegion ρm r' (ρm.base r + BitVec.ofNat 64 oa) :=
          ⟨ob, (hsz r' (hbd_rs r' hr')) ▸ hob, heq⟩
        exact hVm.disjoint r hr r' (hbd_rs r' hr') (hne r' hr') _ hin1 hin2
    exact hflat_pw (List.range cfg.numRegions) (fun _ hr => List.mem_range.mp hr)
      (List.pairwise_lt_range.imp fun h => Nat.ne_of_lt h)
  intro p
  constructor
  · intro r hr off hoff hp
    cases hb : relocByteAt cfg ρ₁ ρm m₁ r off with
    | some b =>
      exact getElem?_ofList_unique hnodup_keys ((hmem_iff p b).mpr ⟨r, hr, off, hoff, hb, hp⟩)
    | none =>
      rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_eq_none]
      intro hmem
      unfold relocMem at hmem
      rw [ExtHashMap.mem_ofList] at hmem
      have hex : ∃ b, (p, b) ∈ entries := by
        rw [List.contains_iff_exists_mem_beq] at hmem
        obtain ⟨x, hx, hbeq⟩ := hmem
        simp only [List.mem_map] at hx
        obtain ⟨⟨px, bx⟩, hpx, rfl⟩ := hx
        simp only [beq_iff_eq] at hbeq
        subst hbeq
        exact ⟨bx, hpx⟩
      obtain ⟨b, hb'⟩ := hex
      obtain ⟨r', hr', off', hoff', hrb', hp'⟩ := (hmem_iff p b).mp hb'
      by_cases hrr : r = r'
      · subst hrr
        have ho := hVm.add_ofNat_inj hr
          (by rw [← hsz r hr]; omega) (by rw [← hsz r hr]; omega) (hp.symm.trans hp')
        subst ho
        rw [hb] at hrb'; cases hrb'
      · exact hVm.disjoint r hr r' hr' hrr p
          ⟨off, (hsz r hr) ▸ hoff, hp⟩ ⟨off', (hsz r' hr') ▸ hoff', hp'⟩
  · intro hnot
    rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_eq_none]
    intro hmem
    unfold relocMem at hmem
    rw [ExtHashMap.mem_ofList, List.contains_iff_exists_mem_beq] at hmem
    obtain ⟨x, hx, hbeq⟩ := hmem
    rw [List.mem_map] at hx
    obtain ⟨⟨px, bx⟩, hpx, rfl⟩ := hx
    simp only [beq_iff_eq] at hbeq; subst hbeq
    obtain ⟨r, hr, off, hoff, _, hp⟩ := (hmem_iff p bx).mp hpx
    exact hnot ⟨r, hr, off, (hsz r hr) ▸ hoff, hp⟩

theorem checkScalarSpan_sound {sd : StructDesc} {lo hi w : Nat}
    (h : sd.checkScalarSpan lo hi w = true) :
    lo ≤ hi ∧ 0 < w ∧ hi + w ≤ sd.size ∧
      ∀ off, lo ≤ off → off < hi + w → sd.isScalarByte off = true := by
  unfold StructDesc.checkScalarSpan at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hall : ∀ count q, sd.allScalarSlotsAux count q = true →
        ∀ k < count, sd.isScalarSlot (q + k) = true := by
      intro count; induction count with
      | zero => intro _ _ _ hk; cases hk
      | succ c ihc =>
        intro q hall k hk
        dsimp only [StructDesc.allScalarSlotsAux] at hall
        simp only [Bool.and_eq_true] at hall
        cases k with
        | zero => simpa using hall.1
        | succ k' =>
          have := ihc (q + 1) hall.2 k' (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 k'] using this
    refine ⟨hc.1.1, hc.1.2, hc.2, fun off hlo hhi => ?_⟩
    unfold StructDesc.isScalarByte
    have hlt : off < sd.size := by omega
    simp only [hlt, ↓reduceIte]
    have hq_ge : lo / 8 ≤ off / 8 := Nat.div_le_div_right hlo
    have hq_le : off / 8 ≤ (hi + w - 1) / 8 := Nat.div_le_div_right (by omega)
    have hres := hall ((hi + w - 1) / 8 - lo / 8 + 1) (lo / 8) h
      (off / 8 - lo / 8) (by omega)
    simpa [Nat.add_sub_of_le hq_ge] using hres
  · cases h

/-- Explicit relocated memory `relocMem cfg ρ₁ ρm m₁` satisfies `MemRel cfg ρ₁ ρm` whenever `m₁`
participates in some valid `MemRel cfg ρ₁ ρ₂ m₁ m₂` and `cfg.fieldRangesScalar = true`. -/
theorem relocMem_rel {cfg : RelocCfg} {ρ₁ ρ₂ ρm : Placement}
    (hV₁ : ValidPlacement cfg ρ₁) (hVm : ValidPlacement cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    (hfrs : cfg.fieldRangesScalar = true)
    {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂) :
    MemRel cfg ρ₁ ρm m₁ (relocMem cfg ρ₁ ρm m₁) := by
  have hspec := relocMem_get?_spec hVm hsz1m m₁
  have hget : ∀ r < cfg.numRegions, ∀ off < ρ₁.size r,
      (relocMem cfg ρ₁ ρm m₁).get? (ρm.base r + BitVec.ofNat 64 off) =
        relocByteAt cfg ρ₁ ρm m₁ r off := fun r hr off hoff =>
    (hspec _).1 r hr off hoff rfl
  have hsc_byte : ∀ r < cfg.numRegions, ∀ off < ρ₁.size r,
      cfg.isScalarByte r off = true →
      relocByteAt cfg ρ₁ ρm m₁ r off = m₁.get? (ρ₁.base r + BitVec.ofNat 64 off) := by
    intro r hr off hoff hsc
    unfold RelocCfg.isScalarByte at hsc
    unfold relocByteAt
    cases hst : cfg.struct? r with
    | none => rfl
    | some sd =>
      rw [hst] at hsc
      unfold StructDesc.isScalarByte StructDesc.isScalarSlot at hsc
      dsimp only
      by_cases hlt : off < sd.size
      · simp only [hlt, ↓reduceIte, beq_iff_eq] at hsc
        rw [hsc]
      · have hslot : sd.slotKind (off / 8) = .scal := by
          unfold StructDesc.slotKind
          have : ¬ (8 * (off / 8) + 8 ≤ sd.size) := by omega
          simp [this]
        rw [hslot]
  refine {
    dom₁ := hm.dom₁
    dom₂ := fun p hp => by
      by_cases hd : inDom cfg ρm p
      · exact hd
      · rw [(hspec p).2 hd] at hp; cases hp
    mappedEq := fun r hr off hoff => by
      rw [hget r hr off hoff]
      unfold relocByteAt
      cases hst : cfg.struct? r with
      | none => exact Iff.rfl
      | some sd =>
        dsimp only
        cases hsk : sd.slotKind (off / 8) with
        | scal => exact Iff.rfl
        | ptr r_c b_c | optPtr r_c b_c =>
          cases hlv : loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * (off / 8))) with
          | none => exact Iff.rfl
          | some v₁ =>
            dsimp only
            have hrem : off % 8 < 8 := Nat.mod_lt off (by decide)
            have hi64 : i64.bytes = 8 := rfl
            rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hrem)]
            obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hlv
            obtain ⟨hbs_len, hget_bs⟩ := loadBytes_eq_some_iff.mp hbs
            have heq : ρ₁.base r + BitVec.ofNat 64 (8 * (off / 8)) + BitVec.ofNat 64 (off % 8) =
                ρ₁.base r + BitVec.ofNat 64 off := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]
            have hm1 := hget_bs (off % 8) hrem
            rw [heq] at hm1
            rw [hm1, List.getElem?_eq_getElem (by omega)]; simp
    scalarBytes := fun r hr off hoff hsc => by
      rw [hget r hr off hoff, hsc_byte r hr off hoff hsc]
    ptrSlots := fun r hr sd hsd q hq v₁ vm hl₁ hlm => by
      have hq_bd := StructDesc.slotKind_ne_scal_bounds hq
      have hsd_le := hV₁.structSize r hr sd hsd
      have hbs_m : (relocMem cfg ρ₁ ρm m₁).loadBytes (ρm.base r + BitVec.ofNat 64 (8 * q)) 8 =
          some (Int.toBytes 8
            (relocVal ρ₁ ρm (RKind.ofCellKind (sd.slotKind q)) i64 v₁).toInt) := by
        rw [loadBytes_eq_some_iff]
        refine ⟨Int.toBytes_length _ _, fun i hi => ?_⟩
        have heq : ρm.base r + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 i =
            ρm.base r + BitVec.ofNat 64 (8 * q + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [heq, hget r hr (8 * q + i) (by omega)]
        unfold relocByteAt
        rw [hsd]; dsimp only
        have hdiv : (8 * q + i) / 8 = q := by omega
        have hmod : (8 * q + i) % 8 = i := by omega
        rw [hdiv, hmod]
        cases hsk : sd.slotKind q with
        | scal => exact absurd hsk hq
        | ptr _ _ | optPtr _ _ => rw [hl₁]
      have hlm' := loadVal_i64_of_loadBytes hbs_m
      rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl _] at hlm'
      rw [hlm'] at hlm; cases hlm
      obtain ⟨bs₁, hbs₁⟩ := loadVal_some_loadBytes hl₁
      have h2_some : (m₂.loadBytes (ρ₂.base r + BitVec.ofNat 64 (8 * q)) 8).isSome := by
        rw [loadBytes_isSome_iff]
        intro i hi
        have h1i : (m₁.get? (ρ₁.base r + BitVec.ofNat 64 (8 * q + i))).isSome := by
          obtain ⟨hbs1_len, hget1⟩ := loadBytes_eq_some_iff.mp hbs₁
          have hi64 : i64.bytes = 8 := rfl
          have heq : ρ₁.base r + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 i =
              ρ₁.base r + BitVec.ofNat 64 (8 * q + i) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [← heq, hget1 i hi, List.getElem?_eq_getElem (by omega)]; rfl
        have heq2 : ρ₂.base r + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 i =
            ρ₂.base r + BitVec.ofNat 64 (8 * q + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [heq2]
        exact (hm.mappedEq r hr (8 * q + i) (by omega)).mp h1i
      rcases Option.isSome_iff_exists.mp h2_some with ⟨bs₂, hbs₂⟩
      let v₂ := BitVec.ofInt 64 (Int.ofBytes bs₂)
      have hl₂ : loadVal m₂ i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) = some v₂ :=
        loadVal_i64_of_loadBytes hbs₂
      have hv12 := hm.ptrSlots r hr sd hsd q hq v₁ v₂ hl₁ hl₂
      have htr : (RKind.ofCellKind (sd.slotKind q)).isTransitive = true := by
        cases sd.slotKind q with
        | scal => rfl
        | ptr _ b => cases b <;> rfl
        | optPtr _ _ => rfl
      exact relocVal_rel hV₁ htr hv12
    fieldRanges₁ := hm.fieldRanges₁
    fieldRanges₂ := fun r hr sd hsd fr hfr hfr_bd bs hbs => by
      -- Every byte in `fr` is scalar by `hfrs`, so `m_mid` has identical bytes to `m₁`.
      have hreg_mem : cfg.regionSpec r ∈ cfg.regions := by
        unfold RelocCfg.regionSpec
        have : ∀ (xs : List RegionSpec) (i : Nat), i < xs.length →
            ∃ x, listGet? xs i = some x ∧ x ∈ xs := by
          intro xs
          induction xs with
          | nil => intro _ hi; cases hi
          | cons a as ih =>
            intro i hi
            cases i with
            | zero => exact ⟨a, rfl, List.mem_cons_self⟩
            | succ j =>
              obtain ⟨x, hx, hxm⟩ := ih j (Nat.lt_of_succ_lt_succ hi)
              exact ⟨x, hx, List.mem_cons_of_mem _ hxm⟩
        obtain ⟨x, hx, hxm⟩ := this cfg.regions r hr
        rw [hx]; exact hxm
      have hfr_sc := List.all_eq_true.mp hfrs (cfg.regionSpec r) hreg_mem
      dsimp only [RelocCfg.struct?] at hsd
      rw [hsd] at hfr_sc
      have hspan := List.all_eq_true.mp hfr_sc fr hfr
      have hsd_le := hV₁.structSize r hr sd hsd
      obtain ⟨_, _, hfr_sz, hfr_sc_all⟩ := checkScalarSpan_sound hspan
      have hbs1 : m₁.loadBytes (ρ₁.base r + BitVec.ofNat 64 fr.off) fr.width = some bs := by
        rw [← hbs]
        apply loadBytes_congr
        intro i hi
        have heq1 : ρ₁.base r + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i =
            ρ₁.base r + BitVec.ofNat 64 (fr.off + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have heqm : ρm.base r + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i =
            ρm.base r + BitVec.ofNat 64 (fr.off + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [heq1, heqm, hget r hr (fr.off + i) (by omega)]
        have hsb : cfg.isScalarByte r (fr.off + i) = true := by
          unfold RelocCfg.isScalarByte
          rw [show cfg.struct? r = some sd from hsd]
          exact hfr_sc_all (fr.off + i) (by omega) (by omega)
        exact (hsc_byte r hr (fr.off + i) (by omega) hsb).symm
      exact hm.fieldRanges₁ r hr sd hsd fr hfr hfr_bd bs hbs1
  }

/-! ## 5. Span Helpers & `load_reloc_sound` / `store_reloc_sound` -/

theorem checkHomogPtrSpan_sound {sd : StructDesc} {lo hi step : Nat} {ck : CellKind}
    (h : sd.checkHomogPtrSpan lo hi step = some ck) :
    ck ≠ .scal ∧ lo ≤ hi ∧ lo % 8 = 0 ∧ hi + 8 ≤ sd.size ∧
      ∀ off, lo ≤ off → off ≤ hi → step ∣ (off - lo) →
        off % 8 = 0 ∧ sd.slotKind (off / 8) = ck := by
  unfold StructDesc.checkHomogPtrSpan at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨hlo_hi, hlo8⟩, hhi_sz⟩
    dsimp only at h
    cases hck0 : sd.slotKind (lo / 8) with
    | scal => rw [hck0] at h; cases h
    | ptr _ _ | optPtr _ _ =>
      rw [hck0] at h; dsimp only at h
      split at h
      · next heq =>
        simp only [beq_iff_eq] at heq; cases h
        refine ⟨(by intro h'; cases h'), hlo_hi, hlo8, hhi_sz, fun off h1 h2 _ => ?_⟩
        have : off = lo := by omega
        subst this
        exact ⟨hlo8, hck0⟩
      · split at h
        · next hst =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
          rcases hst with ⟨hst_pos, hst8⟩
          split at h
          · next hall =>
            cases h
            have hloop : ∀ count q,
                sd.allSameSlotAux (sd.slotKind (lo / 8)) (step / 8) count q = true →
                ∀ k < count, sd.slotKind (q + k * (step / 8)) = sd.slotKind (lo / 8) := by
              intro count
              induction count with
              | zero => intro _ _ _ hk; cases hk
              | succ c ihc =>
                intro q ha k hk
                dsimp only [StructDesc.allSameSlotAux] at ha
                simp only [Bool.and_eq_true, beq_iff_eq] at ha
                cases k with
                | zero => simpa using ha.1
                | succ k' =>
                  have := ihc (q + step / 8) ha.2 k' (by omega)
                  have heq : q + step / 8 + k' * (step / 8) = q + (k' + 1) * (step / 8) := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  rw [heq] at this; exact this
            refine ⟨(by intro h'; cases h'), hlo_hi, hlo8, hhi_sz, fun off h1 h2 hdvd => ?_⟩
            rcases hdvd with ⟨k, hk⟩
            have hoff_eq : off = lo + k * step := by rw [Nat.mul_comm]; omega
            have hks : k * step = 8 * (k * (step / 8)) := by
              have hst_eq : step = 8 * (step / 8) := by omega
              calc k * step = k * (8 * (step / 8)) := congrArg (k * ·) hst_eq
                _ = 8 * (k * (step / 8)) := by ac_rfl
            have hoff8 : off % 8 = 0 := by omega
            have hq_eq : off / 8 = lo / 8 + k * (step / 8) := by omega
            have hk_lt : k < (hi - lo) / step + 1 := by
              have hkdiv : k ≤ (hi - lo) / step :=
                (Nat.le_div_iff_mul_le hst_pos).mpr (by omega)
              omega
            have hslot := hloop ((hi - lo) / step + 1) (lo / 8) (by rw [hck0]; exact hall) k hk_lt
            rw [hck0] at hslot
            exact ⟨hoff8, by rw [hq_eq]; exact hslot⟩
          · cases h
        · cases h
  · cases h

private theorem loadScalInfo_sound {cfg : RelocCfg} {ρ₁ : Placement} (t : Ty) (v : Val t) :
    ScalRel cfg ρ₁ (loadScalInfo t) t v := by
  cases t with
  | bits n =>
    match n with
    | 8 =>
      exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
    | 16 =>
      exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
    | 32 =>
      exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
    | n' =>
      by_cases h8 : n' = 8
      · subst h8; exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
      · by_cases h16 : n' = 16
        · subst h16; exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
        · by_cases h32 : n' = 32
          · subst h32; exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
          · unfold loadScalInfo
            split
            · next heq => cases heq; exact absurd rfl h8
            · next heq => cases heq; exact absurd rfl h16
            · next heq => cases heq; exact absurd rfl h32
            · trivial
  | bool | float _ | pair _ _ => trivial

/-- Key `GoodPair` disambiguation helper for a two-sided mapped access through `ptr`/`optPtr`/
`optPtrOff` into a scalar region `r`: both addresses lie at the exact same offset `< size r`. -/
theorem goodPair_access_inRegion {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < cfg.numRegions) {a₁ a₂ : BitVec 64}
    (hrel : a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r)
    {n : Nat} (hn : 0 < n)
    (hl1 : (m₁.loadBytes a₁ n).isSome) (hl2 : (m₂.loadBytes a₂ n).isSome) :
    a₂ = a₁ + ρ₁.delta ρ₂ r ∧
      (∀ i < n, ∃ off < ρ₁.size r,
        a₁ + BitVec.ofNat 64 i = ρ₁.base r + BitVec.ofNat 64 off ∧
        a₂ + BitVec.ofNat 64 i = ρ₂.base r + BitVec.ofNat 64 off) := by
  have hm1_i : ∀ i < n, (m₁.get? (a₁ + BitVec.ofNat 64 i)).isSome :=
    loadBytes_isSome_iff.mp hl1
  have hm2_i : ∀ i < n, (m₂.get? (a₂ + BitVec.ofNat 64 i)).isSome :=
    loadBytes_isSome_iff.mp hl2
  have hshift : a₂ = a₁ + ρ₁.delta ρ₂ r := by
    rcases hrel with rfl | hsh
    · by_cases hd : ρ₁.delta ρ₂ r = 0#64
      · rw [hd, BitVec.add_zero]
      · exfalso
        have hdom1 := hm.dom₁ (a₁ + BitVec.ofNat 64 0) (hm1_i 0 hn)
        have hdom2 := hm.dom₂ (a₁ + BitVec.ofNat 64 0) (hm2_i 0 hn)
        exact hg.null_disj r hr hd _ hdom1 hdom2
    · exact hsh
  refine ⟨hshift, fun i hi => ?_⟩
  obtain ⟨r₁, hr₁, hin₁⟩ := hm.dom₁ (a₁ + BitVec.ofNat 64 i) (hm1_i i hi)
  obtain ⟨r₂, hr₂, hin₂⟩ := hm.dom₂ (a₂ + BitVec.ofNat 64 i) (hm2_i i hi)
  have hsh_i : a₂ + BitVec.ofNat 64 i = (a₁ + BitVec.ofNat 64 i) + ρ₁.delta ρ₂ r := by
    rw [hshift]; ac_rfl
  obtain ⟨hrr1, hrr2⟩ := hg.shift_coh₁ r hr r₁ hr₁ r₂ hr₂ (a₁ + BitVec.ofNat 64 i) hin₁
    (hsh_i ▸ hin₂)
  subst r₁; subst r₂
  rcases hin₁ with ⟨off, hoff, ha1⟩
  refine ⟨off, hoff, ha1, ?_⟩
  rw [hsh_i, ha1]
  exact bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)

private theorem rel_of_ptrLike {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : RegionId} {ak : RKind}
    {a₁ a₂ : BitVec 64} (h : ValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    (hk : (∃ b, ak = .ptr r b) ∨ (∃ b, ak = .optPtr r b) ∨ ak = .optPtrOff r) :
    a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r := by
  rcases hk with ⟨b, rfl⟩ | ⟨b, rfl⟩ | rfl
  · exact Or.inr (PtrBndRel.le_sound (pb₂ := .unbnd) rfl h).2
  · rcases h with ⟨_, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
  · exact h.2

/-- Soundness of `checkLoadAddr`: preserves `ValRel` on the loaded value and any post-dereference
address refinement (`strictInReg`). -/
theorem load_reloc_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {ak resK : RKind} {refK? : Option RKind}
    (hchk : checkLoadAddr cfg t ak = some (resK, refK?))
    {a₁ a₂ : BitVec 64} (ha : ValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {v₁ v₂ : Val t} (hl₁ : loadVal m₁ t a₁ = some v₁) (hl₂ : loadVal m₂ t a₂ = some v₂) :
    ValRel cfg ρ₁ ρ₂ resK t v₁ v₂ ∧
      ∀ rk, refK? = some rk → ValRel cfg ρ₁ ρ₂ rk i64 a₁ a₂ := by
  cases ak with
  | hdr r lo hi step =>
    dsimp only [checkLoadAddr] at hchk
    split at hchk
    · next hr =>
      rcases ha with ⟨_, off, hlo, hhi, hdvd, hoff_sl, rfl, rfl⟩
      cases hst : cfg.struct? r with
      | none =>
        rw [hst] at hchk; dsimp only at hchk
        split at hchk
        · next htb =>
          cases hchk
          obtain ⟨bs₁, hbs₁⟩ := loadVal_some_loadBytes hl₁
          obtain ⟨bs₂, hbs₂⟩ := loadVal_some_loadBytes hl₂
          have heq_lv : loadVal m₁ t (ρ₁.base r + BitVec.ofNat 64 off) =
              loadVal m₂ t (ρ₂.base r + BitVec.ofNat 64 off) := by
            apply loadVal_congr
            intro i hi
            have hsh_base : ρ₂.base r + BitVec.ofNat 64 off =
                (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r :=
              (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
            obtain ⟨_, hin⟩ := goodPair_access_inRegion hg hm hr (Or.inr hsh_base) htb
              (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
            obtain ⟨off', hoff', ha1, ha2⟩ := hin i hi
            rw [ha1, ha2]
            exact hm.scalarBytes r hr off' hoff' (by unfold RelocCfg.isScalarByte; rw [hst])
          rw [hl₁, hl₂, Option.some.injEq] at heq_lv
          subst heq_lv
          exact ⟨⟨rfl, loadScalInfo_sound t v₁⟩, fun _ h => by cases h⟩
        · cases hchk
      | some sd =>
        rw [hst] at hchk; dsimp only at hchk
        have hsd_le := hg.valid₁.structSize r hr sd hst
        split at hchk
        · next hspan =>
          cases hchk
          obtain ⟨_, htb, hhi_sz, hsc_all⟩ := checkScalarSpan_sound hspan
          have heq_lv : loadVal m₁ t (ρ₁.base r + BitVec.ofNat 64 off) =
              loadVal m₂ t (ρ₂.base r + BitVec.ofNat 64 off) := by
            apply loadVal_congr
            intro i hi
            have h1 : ρ₁.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
                ρ₁.base r + BitVec.ofNat 64 (off + i) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            have h2 : ρ₂.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
                ρ₂.base r + BitVec.ofNat 64 (off + i) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rw [h1, h2]
            have hsb : cfg.isScalarByte r (off + i) = true := by
              unfold RelocCfg.isScalarByte; rw [hst]
              exact hsc_all (off + i) (by omega) (by omega)
            exact hm.scalarBytes r hr (off + i) (by omega) hsb
          rw [hl₁, hl₂, Option.some.injEq] at heq_lv
          subst heq_lv
          refine ⟨⟨rfl, ?_⟩, fun _ h => by cases h⟩
          cases t with
          | bits n =>
            dsimp only
            split
            · next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨rfl, hn8⟩
              have hoff_eq : off = lo := by omega
              subst hoff_eq
              cases hfr : sd.findFieldRange off (Ty.bits n).bytes with
              | none => exact loadScalInfo_sound (.bits n) v₁
              | some fr =>
                dsimp only
                unfold StructDesc.findFieldRange at hfr
                have hmem := List.mem_of_find?_eq_some hfr
                have hpred := List.find?_some hfr
                simp only [Bool.and_eq_true, beq_iff_eq] at hpred
                rcases hpred with ⟨hfo, hfw⟩
                obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hl₁
                have hfr_ok := hm.fieldRanges₁ r hr sd hst fr hmem (by omega) bs
                  (by rw [hfo, hfw]; exact hbs)
                have hv_eq : v₁ = BitVec.ofInt n (Int.ofBytes bs) := by
                  unfold loadVal at hl₁
                  rw [mem_loadInt_def, hbs] at hl₁
                  simp only [Option.map_some, Option.bind_some, ofBits,
                    Option.some.injEq] at hl₁
                  exact hl₁.symm
                have hv_nat : v₁.toNat = Nat.ofBytes bs := by
                  rw [hv_eq, int_ofBytes_eq_nat]
                  have hbs_len : bs.length = (Ty.bits n).bytes := (loadBytes_eq_some_iff.mp hbs).1
                  have hlt_bs : Nat.ofBytes bs < 2 ^ n := by
                    have hlt_i := Int.ofBytes_lt bs
                    rw [int_ofBytes_eq_nat, hbs_len] at hlt_i
                    have hpow_nat : 256 ^ (Ty.bits n).bytes = 2 ^ n := by
                      calc 256 ^ (Ty.bits n).bytes
                          = (2 ^ 8) ^ (Ty.bits n).bytes := rfl
                        _ = 2 ^ (8 * (Ty.bits n).bytes) := (Nat.pow_mul 2 8 _).symm
                        _ = 2 ^ n := by rw [← hn8]
                    have hpow : (256 : Int) ^ (Ty.bits n).bytes = ((2 ^ n : Nat) : Int) := by
                      rw [← hpow_nat]; simp [Int.natCast_pow]
                    rw [hpow] at hlt_i
                    exact Int.ofNat_lt.mp hlt_i
                  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_bs]
                dsimp only [ScalRel]
                rw [hv_nat]
                exact ⟨hfr_ok.1, hfr_ok.2, Nat.one_dvd _⟩
            · exact loadScalInfo_sound (.bits n) v₁
          | bool | float _ | pair _ _ => exact loadScalInfo_sound _ v₁
        · split at hchk
          · next hti64 =>
            simp only [beq_iff_eq] at hti64; subst hti64
            cases hhom : sd.checkHomogPtrSpan lo hi step with
            | none => rw [hhom] at hchk; cases hchk
            | some ck =>
              rw [hhom] at hchk; cases hchk
              obtain ⟨_, _, _, _, hslot_all⟩ := checkHomogPtrSpan_sound hhom
              obtain ⟨hoff8, hslot_eq⟩ := hslot_all off hlo hhi hdvd
              have hq_mul : 8 * (off / 8) = off := by omega
              have hslot_ne : sd.slotKind (off / 8) ≠ .scal := by
                rw [hslot_eq]; exact (checkHomogPtrSpan_sound hhom).1
              have hrel := hm.ptrSlots r hr sd hst (off / 8) hslot_ne v₁ v₂
                (by rw [hq_mul]; exact hl₁) (by rw [hq_mul]; exact hl₂)
              rw [hslot_eq] at hrel
              exact ⟨hrel, fun _ h => by cases h⟩
          · cases hchk
    · cases hchk
  | ptr r b | optPtr r b | optPtrOff r =>
    dsimp only [checkLoadAddr] at hchk
    split at hchk
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hr, hsc_reg⟩, htb⟩
      cases hchk
      obtain ⟨bs₁, hbs₁⟩ := loadVal_some_loadBytes hl₁
      obtain ⟨bs₂, hbs₂⟩ := loadVal_some_loadBytes hl₂
      have hptr_rel : a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r :=
        rel_of_ptrLike ha (by
          first
          | exact Or.inl ⟨_, rfl⟩
          | exact Or.inr (Or.inl ⟨_, rfl⟩)
          | exact Or.inr (Or.inr rfl))
      obtain ⟨_, hin⟩ := goodPair_access_inRegion hg hm hr hptr_rel htb
        (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
      have heq_lv : loadVal m₁ t a₁ = loadVal m₂ t a₂ := by
        apply loadVal_congr
        intro i hi
        obtain ⟨off, hoff, ha1, ha2⟩ := hin i hi
        rw [ha1, ha2]
        have hsb : cfg.isScalarByte r off = true := by
          unfold RelocCfg.isScalarByte
          unfold RelocCfg.isScalarRegion at hsc_reg
          cases hst : cfg.struct? r with
          | none => rfl
          | some _ => rw [hst] at hsc_reg; cases hsc_reg
        exact hm.scalarBytes r hr off hoff hsb
      rw [hl₁, hl₂, Option.some.injEq] at heq_lv
      subst heq_lv
      refine ⟨⟨rfl, loadScalInfo_sound t v₁⟩, fun rk hrk => ?_⟩
      cases hrk
      obtain ⟨off, hoff, ha1, ha2⟩ := hin 0 htb
      simp only [BitVec.add_zero] at ha1 ha2
      exact ⟨hr, off, hoff, ha1, ha2⟩
    · cases hchk
  | scal _ | wrapLimit _ => cases hchk

private theorem store_fieldRanges_other_region {cfg : RelocCfg} {ρ : Placement}
    (hV : ValidPlacement cfg ρ) {r r' : RegionId} (hr : r < cfg.numRegions)
    (hr' : r' < cfg.numRegions) (hne : r' ≠ r) {sd : StructDesc}
    (hsd : cfg.struct? r' = some sd) {t : Ty} (htb : t.bytes ≤ 2 ^ 64)
    {m : Mem 64} {a : BitVec 64} {v : Val t}
    (hbytes : ∀ i < t.bytes, inRegion ρ r (a + BitVec.ofNat 64 i))
    (hfr_old : FieldRangeOk ρ r' sd m) :
    FieldRangeOk ρ r' sd (storeMem m t a v) := by
  intro fr hfr hbd bs hbs
  have hsd_le := hV.structSize r' hr' sd hsd
  have hbs_old : m.loadBytes (ρ.base r' + BitVec.ofNat 64 fr.off) fr.width = some bs := by
    rw [← hbs]
    apply loadBytes_congr
    intro i hi
    rw [storeMem_get? htb]
    have hnot : ¬ ((ρ.base r' + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i - a).toNat <
        t.bytes) := by
      intro hlt
      obtain ⟨o, ho, ha_eq⟩ := hbytes _ hlt
      have hself : BitVec.ofNat 64
          (ρ.base r' + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i - a).toNat =
          ρ.base r' + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i - a :=
        BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
      rw [hself, BitVec.add_comm, BitVec.sub_add_cancel] at ha_eq
      have hin1 : inRegion ρ r' (ρ.base r' + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i) :=
        ⟨fr.off + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
      exact hV.disjoint r' hr' r hr hne _ hin1 ⟨o, ho, ha_eq⟩
    rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or]
  exact hfr_old fr hfr hbd bs hbs_old

private theorem store_fieldRange_same_disjoint {cfg : RelocCfg} {ρ : Placement}
    (hV : ValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions)
    {sd : StructDesc} (hsd : cfg.struct? r = some sd) {t : Ty} (htb : t.bytes ≤ 2 ^ 64)
    {lo hi off : Nat} (hlo : lo ≤ off) (hhi : off ≤ hi) (hsz : hi + t.bytes ≤ sd.size)
    {fr : FieldRange} (hfr : fr ∈ sd.fieldRanges) (hbd : fr.off + fr.width ≤ sd.size)
    (hnov : fr.overlaps lo hi t.bytes = false)
    {m : Mem 64} {v : Val t} (hfr_old : FieldRangeOk ρ r sd m)
    {bs : List UInt8}
    (hbs : (storeMem m t (ρ.base r + BitVec.ofNat 64 off) v).loadBytes
      (ρ.base r + BitVec.ofNat 64 fr.off) fr.width = some bs) :
    fr.lo ≤ Nat.ofBytes bs ∧ Nat.ofBytes bs ≤ fr.hi := by
  have hsd_le := hV.structSize r hr sd hsd
  have hbs_old : m.loadBytes (ρ.base r + BitVec.ofNat 64 fr.off) fr.width = some bs := by
    rw [← hbs]
    apply loadBytes_congr
    intro i hi_i
    rw [storeMem_get? htb]
    have hnot : ¬ ((ρ.base r + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i -
        (ρ.base r + BitVec.ofNat 64 off)).toNat < t.bytes) := by
      intro hlt
      let k := (ρ.base r + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i -
        (ρ.base r + BitVec.ofNat 64 off)).toNat
      have hk : k < t.bytes := hlt
      have hself : BitVec.ofNat 64 k =
          ρ.base r + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i -
            (ρ.base r + BitVec.ofNat 64 off) :=
        BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
      have heq : ρ.base r + BitVec.ofNat 64 (off + k) =
          ρ.base r + BitVec.ofNat 64 (fr.off + i) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hself, BitVec.add_comm (ρ.base r + _),
          BitVec.sub_add_cancel, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hidx := hV.add_ofNat_inj hr (by omega) (by omega) heq
      unfold FieldRange.overlaps at hnov
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnov
      omega
    rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or]
  exact hfr_old fr hfr hbd bs hbs_old

private theorem store_fieldRanges_same_scal {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {sd : StructDesc} (hsd : cfg.struct? r = some sd) {t : Ty} (htb : t.bytes < 2 ^ 64)
    {lo hi off : Nat} (hlo : lo ≤ off) (hhi : off ≤ hi) (hsz : hi + t.bytes ≤ sd.size)
    {vk : RKind} (hchk : sd.checkFieldRangesOnStore t lo hi vk = true)
    {v₁ v₂ : Val t} (hv : ValRel cfg ρ₁ ρ₂ vk t v₁ v₂)
    {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂) :
    FieldRangeOk ρ₁ r sd (storeMem m₁ t (ρ₁.base r + BitVec.ofNat 64 off) v₁) ∧
    FieldRangeOk ρ₂ r sd (storeMem m₂ t (ρ₂.base r + BitVec.ofNat 64 off) v₂) := by
  have h1 : ∀ (ρ : Placement) (hV : ValidPlacement cfg ρ) (m : Mem 64) (v : Val t),
      FieldRangeOk ρ r sd m →
      (∀ n (h : t = .bits n) vlo vhi st, vk = .scal (.range vlo vhi st) →
        vlo ≤ (h ▸ v).toNat ∧ (h ▸ v).toNat ≤ vhi) →
      FieldRangeOk ρ r sd (storeMem m t (ρ.base r + BitVec.ofNat 64 off) v) := by
    intro ρ hV m v hfr_old hv_rng fr hfr hbd bs hbs
    have hcs := List.all_eq_true.mp hchk fr hfr
    unfold FieldRange.checkStore at hcs
    by_cases hov : fr.overlaps lo hi t.bytes = true
    · simp only [hov, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcs
      split at hcs
      · next heq_span =>
        simp only [Bool.and_eq_true, beq_iff_eq] at heq_span
        rcases heq_span with ⟨⟨hlo_eq, hhi_eq⟩, hbw⟩
        have hoff_eq : off = fr.off := by omega
        subst hoff_eq
        cases t with
        | bits n =>
          cases vk with
          | scal s =>
            cases s with
            | range vlo vhi st =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
              have ⟨hvlo, hvhi⟩ := hv_rng n rfl vlo vhi st rfl
              dsimp only at hvlo hvhi
              have hbs_self : (storeMem m (.bits n) (ρ.base r + BitVec.ofNat 64 fr.off) v).loadBytes
                  (ρ.base r + BitVec.ofNat 64 fr.off) fr.width =
                  some (Int.toBytes (Ty.bits n).bytes
                    ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toInt) := by
                unfold storeMem
                rw [mem_storeInt_def, ← hbw]
                have hlen : (Int.toBytes (Ty.bits n).bytes
                    ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toInt).length =
                    (Ty.bits n).bytes := Int.toBytes_length _ _
                have h := loadBytes_storeBytes_self (m := m)
                  (a := ρ.base r + BitVec.ofNat 64 fr.off)
                  (bs := Int.toBytes (Ty.bits n).bytes
                    ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toInt)
                  (by rw [hlen]; exact htb)
                rw [hlen] at h; exact h
              rw [hbs_self, Option.some.injEq] at hbs
              subst hbs
              rw [nat_ofBytes_toBytes_bits]
              omega
            | any | regCap _ _ => cases hcs
          | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases hcs
        | bool | float _ | pair _ _ => cases hcs
      · cases hcs
    · have hnov : fr.overlaps lo hi t.bytes = false := Bool.eq_false_iff.mpr hov
      exact store_fieldRange_same_disjoint hV hr hsd (Nat.le_of_lt htb) hlo hhi hsz
        hfr hbd hnov hfr_old hbs
  refine ⟨h1 ρ₁ hg.valid₁ m₁ v₁ (hm.fieldRanges₁ r hr sd hsd) ?_,
    h1 ρ₂ hg.valid₂ m₂ v₂ (hm.fieldRanges₂ r hr sd hsd) ?_⟩
  · intro n ht vlo vhi st hvk; subst ht; subst hvk; exact ⟨hv.2.1, hv.2.2.1⟩
  · intro n ht vlo vhi st hvk; subst ht; subst hvk
    rw [← hv.1]; exact ⟨hv.2.1, hv.2.2.1⟩

private theorem store_scal_core {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} (htb_le64 : t.bytes ≤ 2 ^ 64) {v₁ v₂ : Val t} {a₁ a₂ : BitVec 64}
    {i₁ i₂ : Int} (hs₁ : m₁.loadInt a₁ t.bytes = some i₁)
    (hs₂ : m₂.loadInt a₂ t.bytes = some i₂)
    {r : RegionId} (hr : r < cfg.numRegions)
    (hv_eq : v₁ = v₂) (hshift : a₂ = a₁ + ρ₁.delta ρ₂ r)
    (hbytes : ∀ i < t.bytes, ∃ off < ρ₁.size r,
      a₁ + BitVec.ofNat 64 i = ρ₁.base r + BitVec.ofNat 64 off ∧
      a₂ + BitVec.ofNat 64 i = ρ₂.base r + BitVec.ofNat 64 off ∧
      cfg.isScalarByte r off = true)
    (hfr_r : ∀ sd, cfg.struct? r = some sd →
      FieldRangeOk ρ₁ r sd (storeMem m₁ t a₁ v₁) ∧
      FieldRangeOk ρ₂ r sd (storeMem m₂ t a₂ v₂)) :
    MemRel cfg ρ₁ ρ₂ (storeMem m₁ t a₁ v₁) (storeMem m₂ t a₂ v₂) := by
  subst hv_eq
  let wbs := Int.toBytes t.bytes ((toBits t v₁).setWidth (8 * t.bytes)).toInt
  have htouch : ∀ (r' : RegionId) (hr' : r' < cfg.numRegions) (off : Nat) (hoff : off < ρ₁.size r'),
      (storeMem m₁ t a₁ v₁).get? (ρ₁.base r' + BitVec.ofNat 64 off) =
        (if r' = r then
          (wbs[(ρ₁.base r' + BitVec.ofNat 64 off - a₁).toNat]?).or
            (m₁.get? (ρ₁.base r' + BitVec.ofNat 64 off))
         else m₁.get? (ρ₁.base r' + BitVec.ofNat 64 off)) ∧
      (storeMem m₂ t a₂ v₁).get? (ρ₂.base r' + BitVec.ofNat 64 off) =
        (if r' = r then
          (wbs[(ρ₁.base r' + BitVec.ofNat 64 off - a₁).toNat]?).or
            (m₂.get? (ρ₂.base r' + BitVec.ofNat 64 off))
         else m₂.get? (ρ₂.base r' + BitVec.ofNat 64 off)) := by
    intro r' hr' off hoff
    rw [storeMem_get? htb_le64, storeMem_get? htb_le64]
    by_cases hrr : r' = r
    · subst r'
      simp only [↓reduceIte]
      have hdiff : ρ₂.base r + BitVec.ofNat 64 off - a₂ =
          ρ₁.base r + BitVec.ofNat 64 off - a₁ := by
        rw [hshift, ← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]
        let d := ρ₁.delta ρ₂ r
        let x := ρ₁.base r + BitVec.ofNat 64 off
        change (x + d) - (a₁ + d) = x - a₁
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
        calc x + d + (-a₁ + -d) = (d + -d) + (x + -a₁) := by ac_rfl
          _ = 0#64 + (x + -a₁) := by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
          _ = x + -a₁ := BitVec.zero_add _
      rw [hdiff]; exact ⟨rfl, rfl⟩
    · simp only [hrr, ↓reduceIte]
      have hnot1 : ¬ ((ρ₁.base r' + BitVec.ofNat 64 off - a₁).toNat < t.bytes) := by
        intro hlt
        obtain ⟨o, ho, ha1_eq, _, _⟩ := hbytes _ hlt
        have hself : BitVec.ofNat 64 (ρ₁.base r' + BitVec.ofNat 64 off - a₁).toNat =
            ρ₁.base r' + BitVec.ofNat 64 off - a₁ :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
        rw [hself, BitVec.add_comm, BitVec.sub_add_cancel] at ha1_eq
        exact hg.valid₁.disjoint r' hr' r hr hrr _ ⟨off, hoff, rfl⟩ ⟨o, ho, ha1_eq⟩
      have hnot2 : ¬ ((ρ₂.base r' + BitVec.ofNat 64 off - a₂).toNat < t.bytes) := by
        intro hlt
        obtain ⟨o, ho, _, ha2_eq, _⟩ := hbytes _ hlt
        have hself : BitVec.ofNat 64 (ρ₂.base r' + BitVec.ofNat 64 off - a₂).toNat =
            ρ₂.base r' + BitVec.ofNat 64 off - a₂ :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
        rw [hself, BitVec.add_comm, BitVec.sub_add_cancel] at ha2_eq
        exact hg.valid₂.disjoint r' hr' r hr hrr _
          ⟨off, (hg.sameSize r' hr') ▸ hoff, rfl⟩ ⟨o, (hg.sameSize r hr) ▸ ho, ha2_eq⟩
      have hlen_w : (Int.toBytes t.bytes ((toBits t v₁).setWidth (8 * t.bytes)).toInt).length =
          t.bytes := Int.toBytes_length _ _
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega),
        Option.none_or, Option.none_or]
      exact ⟨rfl, rfl⟩
  have hslot_unmod : ∀ (r' : RegionId) (hr' : r' < cfg.numRegions) (sd : StructDesc)
      (_ : cfg.struct? r' = some sd) (q : Nat) (_ : sd.slotKind q ≠ .scal)
      (i : Nat) (_ : i < 8), r' = r →
      ¬ ((ρ₁.base r' + BitVec.ofNat 64 (8 * q + i) - a₁).toNat < t.bytes) := by
    intro r' hr' sd hsd q hq i hi hrr hlt
    subst hrr
    have hq_bd := StructDesc.slotKind_ne_scal_bounds hq
    have hsd_le := hg.valid₁.structSize r' hr' sd hsd
    obtain ⟨o, ho, ha1_eq, _, hsc_o⟩ := hbytes _ hlt
    have hself : BitVec.ofNat 64 (ρ₁.base r' + BitVec.ofNat 64 (8 * q + i) - a₁).toNat =
        ρ₁.base r' + BitVec.ofNat 64 (8 * q + i) - a₁ :=
      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
    rw [hself, BitVec.add_comm, BitVec.sub_add_cancel] at ha1_eq
    have hoeq := hg.valid₁.add_ofNat_inj hr' (by omega) (by omega) ha1_eq
    subst hoeq
    unfold RelocCfg.isScalarByte at hsc_o
    rw [hsd] at hsc_o
    unfold StructDesc.isScalarByte StructDesc.isScalarSlot at hsc_o
    have hlt_s : 8 * q + i < sd.size := by omega
    have hdiv : (8 * q + i) / 8 = q := by omega
    simp only [hlt_s, ↓reduceIte, hdiv, beq_iff_eq] at hsc_o
    exact hq hsc_o
  refine {
    dom₁ := fun p hp => hm.dom₁ p ((storeMem_preserves_isSome hs₁ htb_le64).mp hp)
    dom₂ := fun p hp => hm.dom₂ p ((storeMem_preserves_isSome hs₂ htb_le64).mp hp)
    mappedEq := fun r' hr' off hoff =>
      (storeMem_preserves_isSome hs₁ htb_le64).trans <|
        (hm.mappedEq r' hr' off hoff).trans
          (storeMem_preserves_isSome hs₂ htb_le64).symm
    scalarBytes := fun r' hr' off hoff hsc => by
      have ⟨h1, h2⟩ := htouch r' hr' off hoff
      rw [h1, h2, hm.scalarBytes r' hr' off hoff hsc]
    ptrSlots := fun r' hr' sd hsd q hq pv₁ pv₂ hpl₁ hpl₂ => by
      have hi64 : i64.bytes = 8 := rfl
      have hq_bd := StructDesc.slotKind_ne_scal_bounds hq
      have hsd_le := hg.valid₁.structSize r' hr' sd hsd
      have hu1 : loadVal (storeMem m₁ t a₁ v₁) i64 (ρ₁.base r' + BitVec.ofNat 64 (8 * q)) =
          loadVal m₁ i64 (ρ₁.base r' + BitVec.ofNat 64 (8 * q)) := by
        apply loadVal_congr; intro i hi
        have heq : ρ₁.base r' + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 i =
            ρ₁.base r' + BitVec.ofNat 64 (8 * q + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [heq, (htouch r' hr' (8 * q + i) (by omega)).1]
        split
        · next hrr =>
          have hnot := hslot_unmod r' hr' sd hsd q hq i hi hrr
          rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or]
        · rfl
      have hu2 : loadVal (storeMem m₂ t a₂ v₁) i64 (ρ₂.base r' + BitVec.ofNat 64 (8 * q)) =
          loadVal m₂ i64 (ρ₂.base r' + BitVec.ofNat 64 (8 * q)) := by
        apply loadVal_congr; intro i hi
        have heq : ρ₂.base r' + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 i =
            ρ₂.base r' + BitVec.ofNat 64 (8 * q + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [heq, (htouch r' hr' (8 * q + i) (by omega)).2]
        split
        · next hrr =>
          have hnot := hslot_unmod r' hr' sd hsd q hq i hi hrr
          rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or]
        · rfl
      rw [hu1] at hpl₁; rw [hu2] at hpl₂
      exact hm.ptrSlots r' hr' sd hsd q hq pv₁ pv₂ hpl₁ hpl₂
    fieldRanges₁ := fun r' hr' sd hsd => by
      by_cases hrr : r' = r
      · subst hrr; exact (hfr_r sd hsd).1
      · exact store_fieldRanges_other_region hg.valid₁ hr hr' hrr hsd htb_le64
          (fun i hi => let ⟨o, ho, ha1, _, _⟩ := hbytes i hi; ⟨o, ho, ha1⟩)
          (hm.fieldRanges₁ r' hr' sd hsd)
    fieldRanges₂ := fun r' hr' sd hsd => by
      by_cases hrr : r' = r
      · subst hrr; exact (hfr_r sd hsd).2
      · exact store_fieldRanges_other_region hg.valid₂ hr hr' hrr hsd htb_le64
          (fun i hi =>
            let ⟨o, ho, _, ha2, _⟩ := hbytes i hi; ⟨o, (hg.sameSize r hr) ▸ ho, ha2⟩)
          (hm.fieldRanges₂ r' hr' sd hsd)
  }

private theorem store_hdr_ptr_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < cfg.numRegions) {sd : StructDesc} (hsd : cfg.struct? r = some sd)
    {lo hi step off : Nat} {ck : CellKind} {vk : RKind}
    (hhom : sd.checkHomogPtrSpan lo hi step = some ck)
    (hlo : lo ≤ off) (hhi : off ≤ hi) (hdvd : step ∣ (off - lo))
    (hle : vk.le cfg i64 (RKind.ofCellKind ck) = true)
    (hfr_nov : sd.fieldRanges.all (fun fr => !fr.overlaps lo hi 8) = true)
    {v₁ v₂ : BitVec 64} (hv : ValRel cfg ρ₁ ρ₂ vk i64 v₁ v₂)
    {i₁ i₂ : Int}
    (hs₁ : m₁.loadInt (ρ₁.base r + BitVec.ofNat 64 off) i64.bytes = some i₁)
    (hs₂ : m₂.loadInt (ρ₂.base r + BitVec.ofNat 64 off) i64.bytes = some i₂) :
    MemRel cfg ρ₁ ρ₂
      (storeMem m₁ i64 (ρ₁.base r + BitVec.ofNat 64 off) v₁)
      (storeMem m₂ i64 (ρ₂.base r + BitVec.ofNat 64 off) v₂) := by
  have hsd_le := hg.valid₁.structSize r hr sd hsd
  obtain ⟨hck_ne, _, _, hhi_sz, hslot_all⟩ := checkHomogPtrSpan_sound hhom
  obtain ⟨hoff8, hslot_eq⟩ := hslot_all off hlo hhi hdvd
  have hi64 : i64.bytes = 8 := rfl
  have h8le : i64.bytes ≤ 2 ^ 64 := by decide
  have hnot_other : ∀ (ρ : Placement) (hV : ValidPlacement cfg ρ)
      (hsz_r : sd.size ≤ ρ.size r)
      (r' : RegionId) (hr' : r' < cfg.numRegions) (off' : Nat) (hoff' : off' < ρ.size r')
      (hdiff : r' ≠ r ∨ off' / 8 ≠ off / 8 ∨ sd.size ≤ off'),
      ¬ ((ρ.base r' + BitVec.ofNat 64 off' - (ρ.base r + BitVec.ofNat 64 off)).toNat <
          i64.bytes) := by
    intro ρ hV hsz_r r' hr' off' hoff' hdiff hlt
    let k := (ρ.base r' + BitVec.ofNat 64 off' - (ρ.base r + BitVec.ofNat 64 off)).toNat
    have hk : k < 8 := by omega
    have hself : BitVec.ofNat 64 k =
        ρ.base r' + BitVec.ofNat 64 off' - (ρ.base r + BitVec.ofNat 64 off) :=
      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
    have heq : ρ.base r + BitVec.ofNat 64 (off + k) = ρ.base r' + BitVec.ofNat 64 off' := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hself, BitVec.add_comm (ρ.base r + _),
        BitVec.sub_add_cancel]
    by_cases hrr : r' = r
    · subst r'
      have hidx := hV.add_ofNat_inj hr (by omega) (by omega) heq
      rcases hdiff with hne | hqne | hge
      · exact hne rfl
      · omega
      · omega
    · exact hV.disjoint r' hr' r hr hrr _ ⟨off', hoff', rfl⟩ ⟨off + k, by omega, heq.symm⟩
  have hbytes : ∀ (ρ : Placement), sd.size ≤ ρ.size r → ∀ i < i64.bytes,
      inRegion ρ r (ρ.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := fun ρ hsz_r i hi =>
    ⟨off + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
  have hslot_unmod : ∀ (ρ : Placement) (hV : ValidPlacement cfg ρ) (hsz_r : sd.size ≤ ρ.size r)
      (m : Mem 64) (v : BitVec 64) (r' : RegionId) (hr' : r' < cfg.numRegions) (sd' : StructDesc)
      (hsd' : cfg.struct? r' = some sd') (q : Nat) (hq : sd'.slotKind q ≠ .scal)
      (hsame : ¬ (r' = r ∧ q = off / 8)),
      loadVal (storeMem m i64 (ρ.base r + BitVec.ofNat 64 off) v) i64
        (ρ.base r' + BitVec.ofNat 64 (8 * q)) =
      loadVal m i64 (ρ.base r' + BitVec.ofNat 64 (8 * q)) := by
    intro ρ hV hsz_r m v r' hr' sd' hsd' q hq hsame
    have hq_bd := StructDesc.slotKind_ne_scal_bounds hq
    have hsd'_le := hV.structSize r' hr' sd' hsd'
    apply loadVal_congr; intro i hi
    have hdiff : r' ≠ r ∨ (8 * q + i) / 8 ≠ off / 8 ∨ sd.size ≤ 8 * q + i := by
      by_cases hrr : r' = r
      · subst hrr; have : q ≠ off / 8 := fun h => hsame ⟨rfl, h⟩; exact Or.inr (Or.inl (by omega))
      · exact Or.inl hrr
    have heq : ρ.base r' + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 i =
        ρ.base r' + BitVec.ofNat 64 (8 * q + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [heq, storeMem_get? h8le]
    have hnot := hnot_other ρ hV hsz_r r' hr' (8 * q + i) (by omega) hdiff
    rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; exact Nat.le_of_not_lt hnot),
      Option.none_or]
  have hfr_step : ∀ (ρ : Placement) (hV : ValidPlacement cfg ρ) (hsz_r : sd.size ≤ ρ.size r)
      (m : Mem 64) (v : BitVec 64)
      (hfr_old : ∀ r' < cfg.numRegions, ∀ sd', cfg.struct? r' = some sd' → FieldRangeOk ρ r' sd' m)
      (r' : RegionId) (hr' : r' < cfg.numRegions) (sd' : StructDesc)
      (hsd' : cfg.struct? r' = some sd'),
      FieldRangeOk ρ r' sd' (storeMem m i64 (ρ.base r + BitVec.ofNat 64 off) v) := by
    intro ρ hV hsz_r m v hfr_old r' hr' sd' hsd'
    by_cases hrr : r' = r
    · subst r'; rw [hsd] at hsd'; cases hsd'
      intro fr hfr hbd bs hbs
      have hnov : fr.overlaps lo hi 8 = false := by
        simpa [Bool.not_eq_true'] using List.all_eq_true.mp hfr_nov fr hfr
      exact store_fieldRange_same_disjoint hV hr hsd h8le hlo hhi hhi_sz
        hfr hbd hnov (hfr_old r hr sd hsd) hbs
    · exact store_fieldRanges_other_region hV hr hr' hrr hsd' h8le (hbytes ρ hsz_r)
        (hfr_old r' hr' sd' hsd')
  refine {
    dom₁ := fun p hp => hm.dom₁ p ((storeMem_preserves_isSome hs₁ h8le).mp hp)
    dom₂ := fun p hp => hm.dom₂ p ((storeMem_preserves_isSome hs₂ h8le).mp hp)
    mappedEq := fun r' hr' off' hoff' =>
      (storeMem_preserves_isSome hs₁ h8le).trans <|
        (hm.mappedEq r' hr' off' hoff').trans
          (storeMem_preserves_isSome hs₂ h8le).symm
    scalarBytes := fun r' hr' off' hoff' hsc => by
      have hdiff : r' ≠ r ∨ off' / 8 ≠ off / 8 ∨ sd.size ≤ off' := by
        by_cases hrr : r' = r
        · subst r'
          by_cases hlt : off' < sd.size
          · refine Or.inr (Or.inl fun hdiv => ?_)
            unfold RelocCfg.isScalarByte at hsc; rw [hsd] at hsc
            unfold StructDesc.isScalarByte StructDesc.isScalarSlot at hsc
            simp only [hlt, ↓reduceIte, hdiv, hslot_eq, beq_iff_eq] at hsc
            exact hck_ne hsc
          · exact Or.inr (Or.inr (Nat.le_of_not_lt hlt))
        · exact Or.inl hrr
      have hnot1 := hnot_other ρ₁ hg.valid₁ hsd_le r' hr' off' hoff' hdiff
      have hnot2 := hnot_other ρ₂ hg.valid₂ ((hg.sameSize r hr) ▸ hsd_le) r' hr' off'
        ((hg.sameSize r' hr') ▸ hoff') hdiff
      rw [storeMem_get? h8le, storeMem_get? h8le,
        List.getElem?_eq_none (by rw [Int.toBytes_length]; exact Nat.le_of_not_lt hnot1),
        List.getElem?_eq_none (by rw [Int.toBytes_length]; exact Nat.le_of_not_lt hnot2),
        Option.none_or, Option.none_or]
      exact hm.scalarBytes r' hr' off' hoff' hsc
    ptrSlots := fun r' hr' sd' hsd' q hq pv₁ pv₂ hpl₁ hpl₂ => by
      by_cases hsame : r' = r ∧ q = off / 8
      · rcases hsame with ⟨rfl, rfl⟩
        rw [hsd] at hsd'; cases hsd'
        have hq_mul : 8 * (off / 8) = off := by omega
        rw [hq_mul, loadVal_storeMem_self_i64, Option.some.injEq] at hpl₁ hpl₂
        subst hpl₁; subst hpl₂; rw [hslot_eq]
        exact ValRel.le_sound hle hv
      · rw [hslot_unmod ρ₁ hg.valid₁ hsd_le m₁ v₁ r' hr' sd' hsd' q hq hsame] at hpl₁
        rw [hslot_unmod ρ₂ hg.valid₂ ((hg.sameSize r hr) ▸ hsd_le) m₂ v₂
          r' hr' sd' hsd' q hq hsame] at hpl₂
        exact hm.ptrSlots r' hr' sd' hsd' q hq pv₁ pv₂ hpl₁ hpl₂
    fieldRanges₁ := hfr_step ρ₁ hg.valid₁ hsd_le m₁ v₁ hm.fieldRanges₁
    fieldRanges₂ := hfr_step ρ₂ hg.valid₂ ((hg.sameSize r hr) ▸ hsd_le) m₂ v₂ hm.fieldRanges₂
  }

/-- Soundness of `checkStoreAddr`: preserves `MemRel` across `storeMem` in both runs and proves
any post-dereference address refinement (`strictInReg`). -/
theorem store_reloc_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {vk ak : RKind} {refK? : Option RKind}
    (hchk : checkStoreAddr cfg t vk ak = some refK?)
    {v₁ v₂ : Val t} (hv : ValRel cfg ρ₁ ρ₂ vk t v₁ v₂)
    {a₁ a₂ : BitVec 64} (ha : ValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {i₁ i₂ : Int} (hs₁ : m₁.loadInt a₁ t.bytes = some i₁)
    (hs₂ : m₂.loadInt a₂ t.bytes = some i₂) :
    MemRel cfg ρ₁ ρ₂ (storeMem m₁ t a₁ v₁) (storeMem m₂ t a₂ v₂) ∧
      ∀ rk, refK? = some rk → ValRel cfg ρ₁ ρ₂ rk i64 a₁ a₂ := by
  have hbs_of_li : ∀ {m : Mem 64} {a : BitVec 64} {i : Int},
      m.loadInt a t.bytes = some i → ∃ bs, m.loadBytes a t.bytes = some bs := by
    intro m a i h
    rw [mem_loadInt_def] at h
    cases hbs : m.loadBytes a t.bytes with
    | none => rw [hbs] at h; cases h
    | some bs => exact ⟨bs, rfl⟩
  obtain ⟨bs₁, hbs₁⟩ := hbs_of_li hs₁
  obtain ⟨bs₂, hbs₂⟩ := hbs_of_li hs₂
  have htb_lt64 : t.bytes < 2 ^ 64 := by
    by_cases hlt : t.bytes < 2 ^ 64
    · exact hlt
    · exfalso
      have hge : 2 ^ 64 ≤ t.bytes := Nat.le_of_not_lt hlt
      let k := (0#64 - a₁).toNat
      have hk : k < t.bytes := Nat.lt_of_lt_of_le (BitVec.isLt _) hge
      obtain ⟨hbs1_len, hget⟩ := loadBytes_eq_some_iff.mp hbs₁
      have hzero_addr : a₁ + BitVec.ofNat 64 k = 0#64 := by
        have hself : BitVec.ofNat 64 k = 0#64 - a₁ :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
        rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]
      have hmap0 : (m₁.get? 0#64).isSome := by
        rw [← hzero_addr, hget k hk, List.getElem?_eq_getElem (by omega)]; rfl
      obtain ⟨r0, hr0, o0, ho0, h0eq⟩ := hm.dom₁ 0#64 hmap0
      exact hg.valid₁.add_ofNat_ne_zero hr0 (by omega) h0eq.symm
  have htb_le64 : t.bytes ≤ 2 ^ 64 := Nat.le_of_lt htb_lt64
  have hv_eq_of_scal : vk.isScal = true → v₁ = v₂ := by
    intro hsc; cases vk <;> simp [RKind.isScal] at hsc; exact hv.1
  cases ak with
  | hdr r lo hi step =>
    dsimp only [checkStoreAddr] at hchk
    split at hchk
    · next hr =>
      rcases ha with ⟨_, off, hlo, hhi, hdvd, hoff_sl, rfl, rfl⟩
      cases hst : cfg.struct? r with
      | none =>
        rw [hst] at hchk; dsimp only at hchk
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          cases hchk
          have hsh : ρ₂.base r + BitVec.ofNat 64 off =
              (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r :=
            (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
          obtain ⟨_, hin⟩ := goodPair_access_inRegion hg hm hr (Or.inr hsh) hcond.1
            (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
          refine ⟨store_scal_core hg hm htb_le64 hs₁ hs₂ hr (hv_eq_of_scal hcond.2) hsh ?_ ?_,
            fun _ h => by cases h⟩
          · intro i hi
            obtain ⟨o, ho, h1, h2⟩ := hin i hi
            exact ⟨o, ho, h1, h2, by unfold RelocCfg.isScalarByte; rw [hst]⟩
          · intro sd hsd; rw [hst] at hsd; cases hsd
        · cases hchk
      | some sd =>
        rw [hst] at hchk; dsimp only at hchk
        have hsd_le := hg.valid₁.structSize r hr sd hst
        split at hchk
        · next hspan =>
          split at hchk
          · next hcond =>
            simp only [Bool.and_eq_true] at hcond
            cases hchk
            obtain ⟨_, htb, hhi_sz, hsc_all⟩ := checkScalarSpan_sound hspan
            have hsh : ρ₂.base r + BitVec.ofNat 64 off =
                (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r :=
              (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
            refine ⟨store_scal_core hg hm htb_le64 hs₁ hs₂ hr (hv_eq_of_scal hcond.1) hsh ?_ ?_,
              fun _ h => by cases h⟩
            · intro i hi
              refine ⟨off + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
                by rw [BitVec.add_assoc, ← BitVec.ofNat_add], ?_⟩
              unfold RelocCfg.isScalarByte; rw [hst]
              exact hsc_all (off + i) (by omega) (by omega)
            · intro sd' hsd'; rw [hst] at hsd'; cases hsd'
              exact store_fieldRanges_same_scal hg hr hst htb_lt64 hlo hhi hhi_sz hcond.2 hv hm
          · cases hchk
        · split at hchk
          · next hti64 =>
            simp only [beq_iff_eq] at hti64; subst hti64
            cases hhom : sd.checkHomogPtrSpan lo hi step with
            | none => rw [hhom] at hchk; cases hchk
            | some ck =>
              rw [hhom] at hchk; dsimp only at hchk
              split at hchk
              · next hcond =>
                simp only [Bool.and_eq_true] at hcond
                cases hchk
                exact ⟨store_hdr_ptr_sound hg hm hr hst hhom hlo hhi hdvd hcond.1 hcond.2 hv
                  hs₁ hs₂, fun _ h => by cases h⟩
              · cases hchk
          · cases hchk
    · cases hchk
  | ptr r b | optPtr r b | optPtrOff r =>
    dsimp only [checkStoreAddr] at hchk
    split at hchk
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hr, hsc_reg⟩, htb⟩, hvsc⟩
      cases hchk
      have hptr_rel : a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r :=
        rel_of_ptrLike ha (by
          first
          | exact Or.inl ⟨_, rfl⟩
          | exact Or.inr (Or.inl ⟨_, rfl⟩)
          | exact Or.inr (Or.inr rfl))
      obtain ⟨hsh, hin⟩ := goodPair_access_inRegion hg hm hr hptr_rel htb
        (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
      have hst_none : cfg.struct? r = none := by
        unfold RelocCfg.isScalarRegion at hsc_reg
        cases hst : cfg.struct? r with
        | none => rfl
        | some _ => rw [hst] at hsc_reg; cases hsc_reg
      refine ⟨store_scal_core hg hm htb_le64 hs₁ hs₂ hr (hv_eq_of_scal hvsc) hsh ?_ ?_,
        fun rk hrk => ?_⟩
      · intro i hi
        obtain ⟨o, ho, h1, h2⟩ := hin i hi
        exact ⟨o, ho, h1, h2, by unfold RelocCfg.isScalarByte; rw [hst_none]⟩
      · intro sd hsd; rw [hst_none] at hsd; cases hsd
      · cases hrk
        obtain ⟨off, hoff, ha1, ha2⟩ := hin 0 htb
        simp only [BitVec.add_zero] at ha1 ha2
        exact ⟨hr, off, hoff, ha1, ha2⟩
    · cases hchk
  | scal _ | wrapLimit _ => cases hchk

end

end LeanQbe.T
