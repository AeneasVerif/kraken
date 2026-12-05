/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocValLemmas
import LeanQbe.T.OpsLemmas

/-!
# Symmetry, Transitivity, and `V_mid` State Relocation (`RelocMemBase`)

Proves symmetry and transitivity of `ValRel`, `TupValRel`, and `MemRel`, plus explicit
state-relocation lemmas (`relocVal_rel`, `relocTup_rel`, `relocMem_rel`) into `V_mid`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std
open Std.ExtHashMap

public section

/-! ## 1. Symmetry & Transitivity of `ValRel`, `TupValRel`, and `MemRel` -/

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
            have : ScalRel cfg ρ₂ ρ₁ (.regCap r lo) (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
    | totalCap lo =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases hs with ⟨hlo, hhi, hf1, hf2⟩
          exact ⟨hlo, (totalRegionSize_eq_of_sameSize hsz) ▸ hhi, hf2, hf1⟩
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₂ ρ₁ (.totalCap lo) (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
    | invTotalCap =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases hs with ⟨x, hx, hv, hf1, hf2⟩
          exact ⟨x, (totalRegionSize_eq_of_sameSize hsz) ▸ hx, hv, hf2, hf1⟩
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₂ ρ₁ .invTotalCap (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
    | baseCap r lo =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases hs with ⟨hr, hlo, hhi, hf1, hf2⟩
          exact ⟨hr, hlo, (totalRegionSize_eq_of_sameSize hsz) ▸ hhi, hf2, hf1⟩
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₂ ρ₁ (.baseCap r lo) (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
    | invBaseCap r =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases hs with ⟨hr, x, hx, hv, hf1, hf2⟩
          exact ⟨hr, x, (totalRegionSize_eq_of_sameSize hsz) ▸ hx, hv, hf2, hf1⟩
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₂ ρ₁ (.invBaseCap r) (.bits (m + 1)) v₁ = True := by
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
  | optHdr r off =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, ⟨rfl, rfl⟩ | ⟨hoff, rfl, rfl⟩⟩
    · exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hr, Or.inr ⟨(hsz r hr) ▸ hoff, rfl, rfl⟩⟩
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
    rcases h1 with ⟨rfl, hs1⟩
    rcases h2 with ⟨rfl, hs2⟩
    refine ⟨rfl, ?_⟩
    cases s with
    | any | range _ _ _ => cases t <;> exact hs1
    | regCap r lo =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn; exact hs1
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₁ ρ₂ (.regCap r lo) (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
    | totalCap lo =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn; exact ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs2.2.2.2⟩
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₁ ρ₂ (.totalCap lo) (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
    | invTotalCap =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases hs1 with ⟨x₁, hx1, hv1, hf1, _⟩
          rcases hs2 with ⟨x₂, hx2, hv2, _, hf2⟩
          have htot : totalRegionSize cfg ρm < relocMaxTotalSize := hVm.totalSize
          have htot_eq : totalRegionSize cfg ρ₁ = totalRegionSize cfg ρm :=
            totalRegionSize_eq_of_sameSize hsz1m
          have hmax : relocMaxTotalSize < 2 ^ 64 := by decide
          have hxeq : x₁ = x₂ := by omega
          subst hxeq
          exact ⟨x₁, hx1, hv1, hf1, hf2⟩
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₁ ρ₂ .invTotalCap (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
    | baseCap r lo =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn; exact ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs2.2.2.2.2⟩
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₁ ρ₂ (.baseCap r lo) (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
    | invBaseCap r =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases hs1 with ⟨hr, x₁, hx1, hv1, hf1, _⟩
          rcases hs2 with ⟨_, x₂, hx2, hv2, _, hf2⟩
          have htot : totalRegionSize cfg ρm < relocMaxTotalSize := hVm.totalSize
          have htot_eq : totalRegionSize cfg ρ₁ = totalRegionSize cfg ρm :=
            totalRegionSize_eq_of_sameSize hsz1m
          have hmax : relocMaxTotalSize < 2 ^ 64 := by decide
          have hxeq : x₁ = x₂ := by omega
          subst hxeq
          exact ⟨hr, x₁, hx1, hv1, hf1, hf2⟩
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₁ ρ₂ (.invBaseCap r) (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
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
  | optHdr r off =>
    have ht := valRel_bits64_of_nonScal rfl h1; subst ht
    rcases h1 with ⟨hr, ⟨rfl, rfl⟩ | ⟨ho1, rfl, hvm1⟩⟩
    · rcases h2 with ⟨_, ⟨_, rfl⟩ | ⟨ho2, hvm2, rfl⟩⟩
      · exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
      · exact absurd hvm2.symm (hVm.add_ofNat_ne_zero hr ho2)
    · rcases h2 with ⟨_, ⟨hvm2, _⟩ | ⟨_, _, rfl⟩⟩
      · exact absurd (hvm1.symm.trans hvm2) (hVm.add_ofNat_ne_zero hr ((hsz1m r hr) ▸ ho1))
      · exact ⟨hr, Or.inr ⟨ho1, rfl, rfl⟩⟩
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
      | ptrSlack _ _ => rfl
      | optPtr _ _ => rfl
    exact ValRel.trans hVm hsz1m htr
      (h1.ptrSlots r hr sd hsd q hq v₁ vm hl₁ hlm)
      (h2.ptrSlots r hr sd hsd q hq vm v₂ hlm hl₂)
  fieldRanges₁ := h1.fieldRanges₁
  fieldRanges₂ := h2.fieldRanges₂

/-! ## 2. Explicit State Relocation (`relocVal`, `relocTup`, `relocMem`) into `V_mid` -/

theorem relocVal_rel {cfg : RelocCfg} {ρ₁ ρ₂ ρm : Placement}
    (hV₁ : ValidPlacement cfg ρ₁) (hTotm : TotalFit cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    {k : RKind} (htr : k.isTransitive = true) {t : Ty} {v₁ v₂ : Val t}
    (h : ValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    ValRel cfg ρ₁ ρm k t v₁ (relocVal ρ₁ ρm k t v₁) := by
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
        · subst hn; exact hs
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₁ ρm (.regCap r lo) (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
    | totalCap lo =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases hs with ⟨hlo, hhi, hf1, _⟩
          refine ⟨hlo, hhi, hf1, fun r hr => ?_⟩
          have htm := hTotm r hr
          rw [← totalRegionSize_eq_of_sameSize hsz1m] at htm
          have h1 : 1 < relocSlack := by decide
          omega
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₁ ρm (.totalCap lo) (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
    | invTotalCap =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases hs with ⟨x, hx, hv, hf1, _⟩
          refine ⟨x, hx, hv, hf1, fun r hr => ?_⟩
          have htm := hTotm r hr
          rw [← totalRegionSize_eq_of_sameSize hsz1m] at htm
          have h1 : 1 < relocSlack := by decide
          omega
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₁ ρm .invTotalCap (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
    | baseCap r lo =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases hs with ⟨hr, hlo, hhi, hf1, _⟩
          refine ⟨hr, hlo, hhi, hf1, ?_⟩
          have htm := hTotm r hr
          rw [← totalRegionSize_eq_of_sameSize hsz1m] at htm
          have h1 : 1 < relocSlack := by decide
          omega
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₁ ρm (.baseCap r lo) (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
    | invBaseCap r =>
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases hs with ⟨hr, x, hx, hv, hf1, _⟩
          refine ⟨hr, x, hx, hv, hf1, ?_⟩
          have htm := hTotm r hr
          rw [← totalRegionSize_eq_of_sameSize hsz1m] at htm
          have h1 : 1 < relocSlack := by decide
          omega
        · cases n with
          | zero => trivial
          | succ m =>
            have : ScalRel cfg ρ₁ ρm (.invBaseCap r) (.bits (m + 1)) v₁ = True := by
              unfold ScalRel; split <;> simp_all
            rw [this]; trivial
      | bool | float _ | pair _ _ => trivial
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
  | optHdr r off =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, ⟨rfl, _⟩ | ⟨hoff, rfl, _⟩⟩
    · exact ⟨hr, Or.inl ⟨rfl, by simp [relocVal]⟩⟩
    · have hne : ρ₁.base r + BitVec.ofNat 64 off ≠ 0#64 :=
        hV₁.add_ofNat_ne_zero hr hoff
      have hbeq : (ρ₁.base r + BitVec.ofNat 64 off == 0#64) = false := beq_false_of_ne hne
      refine ⟨hr, Or.inr ⟨hoff, rfl, ?_⟩⟩
      simp only [relocVal, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact bv64_shift_add (ρ₁.base r) (ρm.base r) (BitVec.ofNat 64 off)
  | optPtrOff _ => cases htr
  | wrapLimit r =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    exact ⟨h.1, h.2.1, rfl⟩

private theorem relocVal_rel_ofCellKind {cfg : RelocCfg} {ρ₁ ρ₂ ρm : Placement}
    (hV₁ : ValidPlacement cfg ρ₁) (ck : CellKind) {v₁ v₂ : BitVec 64}
    (h : ValRel cfg ρ₁ ρ₂ (RKind.ofCellKind ck) i64 v₁ v₂) :
    ValRel cfg ρ₁ ρm (RKind.ofCellKind ck) i64 v₁
      (relocVal ρ₁ ρm (RKind.ofCellKind ck) i64 v₁) := by
  cases ck with
  | scal => exact ⟨rfl, trivial⟩
  | ptr r b =>
    cases b with
    | false => exact ⟨h.1, rfl⟩
    | true =>
      rcases h with ⟨hr, hsl, off, hlo, hhi, rfl, _⟩
      exact ⟨hr, hsl, off, hlo, hhi, rfl,
        bv64_shift_add (ρ₁.base r) (ρm.base r) (BitVec.ofNat 64 off)⟩
  | ptrSlack r _ =>
    rcases h with ⟨hr, hsl, off, hlo, hhi, rfl, _⟩
    exact ⟨hr, hsl, off, hlo, hhi, rfl,
      bv64_shift_add (ρ₁.base r) (ρm.base r) (BitVec.ofNat 64 off)⟩
  | optPtr r b =>
    rcases h with ⟨hr, ⟨rfl, _⟩ | ⟨off, hoff, rfl, _⟩⟩
    · exact ⟨hr, Or.inl ⟨rfl, by simp [RKind.ofCellKind, relocVal]⟩⟩
    · have hne : ρ₁.base r + BitVec.ofNat 64 off ≠ 0#64 :=
        hV₁.add_ofNat_ne_zero hr (by cases b <;> simp at hoff <;> omega)
      have hbeq : (ρ₁.base r + BitVec.ofNat 64 off == 0#64) = false := beq_false_of_ne hne
      refine ⟨hr, Or.inr ⟨off, hoff, rfl, ?_⟩⟩
      simp only [RKind.ofCellKind, relocVal, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact bv64_shift_add (ρ₁.base r) (ρm.base r) (BitVec.ofNat 64 off)

theorem relocTup_rel {cfg : RelocCfg} {ρ₁ ρ₂ ρm : Placement}
    (hV₁ : ValidPlacement cfg ρ₁) (hTotm : TotalFit cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r) :
    ∀ {ks : List RKind} {ts : List Ty} {xs₁ xs₂ : Tup Val ts},
      ks.all RKind.isTransitive = true →
      TupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ →
      TupValRel cfg ρ₁ ρm ks ts xs₁ (relocTup ρ₁ ρm ks ts xs₁)
  | [], [], (), (), _, _ => trivial
  | _ :: _, _ :: _, (_, _), (_, _), htr, ⟨hv, htl⟩ => by
      simp only [List.all_cons, Bool.and_eq_true] at htr
      exact ⟨relocVal_rel hV₁ hTotm hsz1m htr.1 hv, relocTup_rel hV₁ hTotm hsz1m htr.2 htl⟩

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
        | ptr r_c b_c | ptrSlack r_c _ | optPtr r_c b_c =>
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
        | ptr _ _ | ptrSlack _ _ | optPtr _ _ => rw [hl₁]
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
      exact relocVal_rel_ofCellKind hV₁ (sd.slotKind q) hv12
    fieldRanges₁ := hm.fieldRanges₁
    fieldRanges₂ := fun r hr sd hsd fr hfr hfr_bd bs hbs => by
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

end

end LeanQbe.T
