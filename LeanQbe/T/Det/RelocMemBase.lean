/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocValLemmas
import LeanQbe.T.Det.DetTactics

/-!
# Symmetry, Transitivity, and `V_mid` State Relocation (`RelocMemBase`)

Proves symmetry and transitivity of `ValRel`, `TupValRel`, and `MemRel`, plus explicit
state-relocation lemmas (`relocVal_rel`, `relocTup_rel`, `relocMem_rel`) into `V_mid`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std
open Std.ExtHashMap

/-! ## 1. Symmetry & Transitivity of `ValRel`, `TupValRel`, and `MemRel` -/

private theorem scalRel_of_ne_i64 {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {s : ScalInfo} {t : Ty} (ht : t ≠ i64) {v : Val t}
    (hs : ScalRel cfg ρ₁ ρ₂ s t v) (ρ₁' ρ₂' : Placement) :
    ScalRel cfg ρ₁' ρ₂' s t v := by
  cases t with
  | bool | float _ | pair _ _ => cases s <;> exact hs
  | bits n =>
    have hn : n ≠ 64 := fun h => ht (h ▸ rfl)
    cases s with
    | any | range _ _ _ => exact hs
    | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
      delta ScalRel ScalRel.match_1 ScalRel._sparseCasesOn_1
      dsimp only; simp only [hn, ↓reduceDIte]

private theorem scalRel_regCap_iff {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r lo : Nat}
    {v : BitVec 64} :
    ScalRel cfg ρ₁ ρ₂ (.regCap r lo) i64 v ↔
      r < cfg.numRegions ∧ lo ≤ v.toNat ∧ v.toNat ≤ ρ₁.size r := Iff.rfl

private theorem scalRel_totalCap_iff {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {lo : Nat}
    {v : BitVec 64} :
    ScalRel cfg ρ₁ ρ₂ (.totalCap lo) i64 v ↔
      lo ≤ v.toNat ∧ v.toNat ≤ totalRegionSize cfg ρ₁ ∧
      (∀ r < cfg.numRegions, (ρ₁.base r).toNat + v.toNat + 1 < 2 ^ 64) ∧
      (∀ r < cfg.numRegions, (ρ₂.base r).toNat + v.toNat + 1 < 2 ^ 64) := Iff.rfl

private theorem scalRel_invTotalCap_iff {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {v : BitVec 64} :
    ScalRel cfg ρ₁ ρ₂ .invTotalCap i64 v ↔
      ∃ x : Nat, x ≤ totalRegionSize cfg ρ₁ ∧ v.toNat = 2 ^ 64 - 1 - x ∧
        (∀ r < cfg.numRegions, (ρ₁.base r).toNat + x + 1 < 2 ^ 64) ∧
        (∀ r < cfg.numRegions, (ρ₂.base r).toNat + x + 1 < 2 ^ 64) := Iff.rfl

private theorem scalRel_baseCap_iff {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r lo : Nat}
    {v : BitVec 64} :
    ScalRel cfg ρ₁ ρ₂ (.baseCap r lo) i64 v ↔
      r < cfg.numRegions ∧ lo ≤ v.toNat ∧ v.toNat ≤ totalRegionSize cfg ρ₁ ∧
      (ρ₁.base r).toNat + v.toNat + 1 < 2 ^ 64 ∧
      (ρ₂.base r).toNat + v.toNat + 1 < 2 ^ 64 := Iff.rfl

private theorem scalRel_invBaseCap_iff {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : Nat}
    {v : BitVec 64} :
    ScalRel cfg ρ₁ ρ₂ (.invBaseCap r) i64 v ↔
      r < cfg.numRegions ∧
      ∃ x : Nat, x ≤ totalRegionSize cfg ρ₁ ∧ v.toNat = 2 ^ 64 - 1 - x ∧
        (ρ₁.base r).toNat + x + 1 < 2 ^ 64 ∧
        (ρ₂.base r).toNat + x + 1 < 2 ^ 64 := Iff.rfl

private theorem scalRel_symm {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    {s : ScalInfo} {t : Ty} {v : Val t}
    (hs : ScalRel cfg ρ₁ ρ₂ s t v) :
    ScalRel cfg ρ₂ ρ₁ s t v := by
  by_cases ht : t = i64
  · subst ht
    cases s with
    | any | range _ _ _ => exact hs
    | regCap r lo =>
      rw [scalRel_regCap_iff] at hs ⊢
      exact ⟨hs.1, hs.2.1, (hsz _ hs.1) ▸ hs.2.2⟩
    | totalCap lo =>
      rw [scalRel_totalCap_iff] at hs ⊢
      exact ⟨hs.1, (totalRegionSize_eq_of_sameSize hsz) ▸ hs.2.1, hs.2.2.2, hs.2.2.1⟩
    | invTotalCap =>
      rw [scalRel_invTotalCap_iff] at hs ⊢
      rcases hs with ⟨x, hx, hv, hf1, hf2⟩
      exact ⟨x, (totalRegionSize_eq_of_sameSize hsz) ▸ hx, hv, hf2, hf1⟩
    | baseCap r lo =>
      rw [scalRel_baseCap_iff] at hs ⊢
      rcases hs with ⟨hr, hlo, hhi, hf1, hf2⟩
      exact ⟨hr, hlo, (totalRegionSize_eq_of_sameSize hsz) ▸ hhi, hf2, hf1⟩
    | invBaseCap r =>
      rw [scalRel_invBaseCap_iff] at hs ⊢
      rcases hs with ⟨hr, x, hx, hv, hf1, hf2⟩
      exact ⟨hr, x, (totalRegionSize_eq_of_sameSize hsz) ▸ hx, hv, hf2, hf1⟩
  · exact scalRel_of_ne_i64 ht hs ρ₂ ρ₁

private theorem sub_eq_inj_of_lt {a m x₁ x₂ : Nat}
    (hx1 : x₁ ≤ a) (hx2 : x₂ ≤ a) (ha : a < m) (hm : m < 2 ^ 64)
    (heq : 2 ^ 64 - 1 - x₁ = 2 ^ 64 - 1 - x₂) : x₁ = x₂ := by
  have h1 : x₁ ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_lt hx1 (Nat.lt_trans ha hm))
  have h2 : x₂ ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_lt hx2 (Nat.lt_trans ha hm))
  exact (Nat.sub_sub_self h1).symm.trans
    ((congrArg (2 ^ 64 - 1 - ·) heq).trans (Nat.sub_sub_self h2))

private theorem base_add_le_lt {b v T s M : Nat} (hv : v ≤ T) (h1 : 1 < s)
    (htot : b + T + s < M) : b + v + 1 < M :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hv b) (Nat.le_of_lt h1)) htot

private theorem scalRel_trans {cfg : RelocCfg} {ρ₁ ρm ρ₂ : Placement}
    (hVm : ValidPlacement cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    {s : ScalInfo} {t : Ty} {v : Val t}
    (hs1 : ScalRel cfg ρ₁ ρm s t v) (hs2 : ScalRel cfg ρm ρ₂ s t v) :
    ScalRel cfg ρ₁ ρ₂ s t v := by
  by_cases ht : t = i64
  · subst ht
    have hmax : relocMaxTotalSize < 2 ^ 64 := by decide
    have htot : totalRegionSize cfg ρm < relocMaxTotalSize := hVm.totalSize
    have htot_eq : totalRegionSize cfg ρ₁ = totalRegionSize cfg ρm :=
      totalRegionSize_eq_of_sameSize hsz1m
    cases s with
    | any | range _ _ _ | regCap _ _ => exact hs1
    | totalCap lo =>
      rw [scalRel_totalCap_iff] at hs1 hs2 ⊢
      exact ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs2.2.2.2⟩
    | invTotalCap =>
      rw [scalRel_invTotalCap_iff] at hs1 hs2 ⊢
      rcases hs1 with ⟨x₁, hx1, hv1, hf1, _⟩; rcases hs2 with ⟨x₂, hx2, hv2, _, hf2⟩
      obtain rfl : x₁ = x₂ := sub_eq_inj_of_lt (htot_eq ▸ hx1) hx2 htot hmax (hv1.symm.trans hv2)
      exact ⟨x₁, hx1, hv1, hf1, hf2⟩
    | baseCap r lo =>
      rw [scalRel_baseCap_iff] at hs1 hs2 ⊢
      exact ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs2.2.2.2.2⟩
    | invBaseCap r =>
      rw [scalRel_invBaseCap_iff] at hs1 hs2 ⊢
      rcases hs1 with ⟨hr, x₁, hx1, hv1, hf1, _⟩; rcases hs2 with ⟨_, x₂, hx2, hv2, _, hf2⟩
      obtain rfl : x₁ = x₂ := sub_eq_inj_of_lt (htot_eq ▸ hx1) hx2 htot hmax (hv1.symm.trans hv2)
      exact ⟨hr, x₁, hx1, hv1, hf1, hf2⟩
  · exact scalRel_of_ne_i64 ht hs1 ρ₁ ρ₂

private theorem scalRel_relocVal {cfg : RelocCfg} {ρ₁ ρ₂ ρm : Placement}
    (hTotm : TotalFit cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    {s : ScalInfo} {t : Ty} {v₁ : Val t}
    (hs : ScalRel cfg ρ₁ ρ₂ s t v₁) :
    ScalRel cfg ρ₁ ρm s t v₁ := by
  by_cases ht : t = i64
  · subst ht
    have h1 : 1 < relocSlack := by decide
    have hteq := totalRegionSize_eq_of_sameSize hsz1m
    cases s with
    | any | range _ _ _ | regCap _ _ => exact hs
    | totalCap lo =>
      rw [scalRel_totalCap_iff] at hs ⊢
      exact ⟨hs.1, hs.2.1, hs.2.2.1, fun r hr => base_add_le_lt (hteq ▸ hs.2.1) h1 (hTotm r hr)⟩
    | invTotalCap =>
      rw [scalRel_invTotalCap_iff] at hs ⊢
      rcases hs with ⟨x, hx, hv, hf1, _⟩
      exact ⟨x, hx, hv, hf1, fun r hr => base_add_le_lt (hteq ▸ hx) h1 (hTotm r hr)⟩
    | baseCap r lo =>
      rw [scalRel_baseCap_iff] at hs ⊢
      rcases hs with ⟨hr, hlo, hhi, hf1, _⟩
      exact ⟨hr, hlo, hhi, hf1, base_add_le_lt (hteq ▸ hhi) h1 (hTotm _ hr)⟩
    | invBaseCap r =>
      rw [scalRel_invBaseCap_iff] at hs ⊢
      rcases hs with ⟨hr, x, hx, hv, hf1, _⟩
      exact ⟨hr, x, hx, hv, hf1, base_add_le_lt (hteq ▸ hx) h1 (hTotm _ hr)⟩
  · exact scalRel_of_ne_i64 ht hs ρ₁ ρm

public theorem ValRel.symm {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    {k : RKind} {t : Ty} {v₁ v₂ : Val t}
    (h : ValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    ValRel cfg ρ₂ ρ₁ k t v₂ v₁ := by
  cases k with
  | scal s => exact ⟨h.1.symm, scalRel_symm hsz (h.1 ▸ h.2)⟩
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
  | codePtr _ _ _ _ =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨f, h1, h2, hs1, hs2⟩
    exact ⟨f, h2, h1, hs2, hs1⟩
  | optCodePtr _ _ _ _ =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨rfl, rfl⟩ | ⟨f, h1, h2, hs1, hs2⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨f, h2, h1, hs2, hs1⟩

private theorem le_add_slack_of_if {o sz : Nat} {bnd : Bool}
    (ho : o ≤ sz + (if bnd then 0 else relocSlack)) : o ≤ sz + relocSlack :=
  Nat.le_trans ho (Nat.add_le_add_left
    (by cases bnd with | false => exact Nat.le_refl _ | true => exact Nat.zero_le _) sz)

private theorem lt_sz_le_add_slack {a sz1 sz2 : Nat} (ha : a < sz1) (heq : sz1 = sz2) :
    a ≤ sz2 + relocSlack :=
  Nat.le_trans (Nat.le_of_lt (heq ▸ ha)) (Nat.le_add_right sz2 relocSlack)

private theorem not_slot_end_le_of_not_lt {off sz : Nat} (hn : ¬ off < sz) :
    ¬ (8 * (off / 8) + 8 ≤ sz) := fun h =>
  hn (Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.div_add_mod off 8).symm)
      (Nat.add_lt_add_left (Nat.mod_lt off (Nat.zero_lt_succ 7)) _)) h)

public theorem ValRel.trans {cfg : RelocCfg} {ρ₁ ρm ρ₂ : Placement}
    (hVm : ValidPlacement cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    {k : RKind} (htr : k.isTransitive = true) {t : Ty} {v₁ vm v₂ : Val t}
    (h1 : ValRel cfg ρ₁ ρm k t v₁ vm) (h2 : ValRel cfg ρm ρ₂ k t vm v₂) :
    ValRel cfg ρ₁ ρ₂ k t v₁ v₂ := by
  cases k with
  | scal s =>
    rcases h1 with ⟨rfl, hs1⟩; rcases h2 with ⟨rfl, hs2⟩
    exact ⟨rfl, scalRel_trans hVm hsz1m hs1 hs2⟩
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
        (Nat.le_trans ((hsz1m r hr) ▸ hhi1) (Nat.add_le_add_left hsl _))
        (Nat.le_trans hhi2 (Nat.add_le_add_left hsl _)) (hvm1.symm.trans hvm2)
      subst ho
      exact ⟨hr, hsl, o1, hlo1, hhi1, rfl, rfl⟩
    | strictInReg =>
      rcases h1 with ⟨hr, o1, ho1, rfl, hvm1⟩
      rcases h2 with ⟨_, o2, ho2, hvm2, rfl⟩
      have ho : o1 = o2 := hVm.add_ofNat_inj hr
        (Nat.le_trans (Nat.le_of_lt ((hsz1m r hr) ▸ ho1)) (Nat.le_add_right _ _))
        (Nat.le_trans (Nat.le_of_lt ho2) (Nat.le_add_right _ _)) (hvm1.symm.trans hvm2)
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
        exact hVm.add_ofNat_ne_zero hr (le_add_slack_of_if ho2) hvm2.symm
    · rcases h2 with ⟨_, ⟨hvm2, _⟩ | ⟨o2, ho2, hvm2, rfl⟩⟩
      · exfalso
        exact hVm.add_ofNat_ne_zero hr (le_add_slack_of_if ((hsz1m r hr) ▸ ho1))
          (hvm1.symm.trans hvm2)
      · have ho1' : o1 ≤ ρm.size r + relocSlack := le_add_slack_of_if ((hsz1m r hr) ▸ ho1)
        have ho2' : o2 ≤ ρm.size r + relocSlack := le_add_slack_of_if ho2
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
  | codePtr _ _ _ _ =>
    have ht := valRel_bits64_of_nonScal rfl h1; subst ht
    rcases h1 with ⟨f1, h1a, h1m, hs1a, _⟩
    rcases h2 with ⟨f2, h2m, h2b, _, hs2b⟩
    have hf : f1 = f2 := ρm.code.fnInj f1 f2 vm h1m h2m
    subst hf
    exact ⟨f1, h1a, h2b, hs1a, hs2b⟩
  | optCodePtr _ _ _ _ =>
    have ht := valRel_bits64_of_nonScal rfl h1; subst ht
    rcases h1 with ⟨rfl, rfl⟩ | ⟨f1, h1a, h1m, hs1a, _⟩
    · rcases h2 with ⟨_, rfl⟩ | ⟨f2, h2m, _, _, _⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd rfl (ρm.code.fnNonNull f2 0#64 h2m)
    · rcases h2 with ⟨hvm, _⟩ | ⟨f2, h2m, h2b, _, hs2b⟩
      · exact absurd hvm (ρm.code.fnNonNull f1 vm h1m)
      · have hf : f1 = f2 := ρm.code.fnInj f1 f2 vm h1m h2m
        subst hf
        exact Or.inr ⟨f1, h1a, h2b, hs1a, hs2b⟩

public theorem TupValRel.symm {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r) :
    ∀ {ks : List RKind} {ts : List Ty} {xs₁ xs₂ : Tup Val ts},
      TupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ → TupValRel cfg ρ₂ ρ₁ ks ts xs₂ xs₁
  | [], [], (), (), _ => trivial
  | _ :: _, _ :: _, (_, _), (_, _), ⟨hv, htl⟩ =>
      ⟨ValRel.symm hsz hv, TupValRel.symm hsz htl⟩

public theorem TupValRel.trans {cfg : RelocCfg} {ρ₁ ρm ρ₂ : Placement}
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

public theorem MemRel.symm {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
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

public theorem loadBytes_mapped_isSome {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < cfg.numRegions) {off n : Nat} (hbd : off + n ≤ ρ₁.size r)
    {bs₁ : List UInt8} (hbs₁ : m₁.loadBytes (ρ₁.base r + BitVec.ofNat 64 off) n = some bs₁) :
    ∃ bs₂, m₂.loadBytes (ρ₂.base r + BitVec.ofNat 64 off) n = some bs₂ := by
  obtain ⟨hlen, hget⟩ := loadBytes_eq_some_iff.mp hbs₁
  apply Option.isSome_iff_exists.mp
  rw [loadBytes_isSome_iff]
  intro i hi
  have h1i : (m₁.get? (ρ₁.base r + BitVec.ofNat 64 (off + i))).isSome := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, hget i hi, List.getElem?_eq_getElem (hlen ▸ hi)]
    rfl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (hm.mappedEq r hr (off + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hbd)).mp h1i

public theorem MemRel.trans {cfg : RelocCfg} {ρ₁ ρm ρ₂ : Placement}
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
    obtain ⟨bs₁, hbs₁⟩ := loadVal_some_loadBytes hl₁
    obtain ⟨bsm, hbsm⟩ := loadBytes_mapped_isSome h1 hr
      ((hsz1m r hr) ▸ Nat.le_trans hq_bd hsd_le) hbs₁
    let vm := BitVec.ofInt 64 (Int.ofBytes bsm)
    have hlm : loadVal mm i64 (ρm.base r + BitVec.ofNat 64 (8 * q)) = some vm :=
      loadVal_i64_of_loadBytes hbsm
    have htr : (RKind.ofCellKind (sd.slotKind q)).isTransitive = true := by
      cases sd.slotKind q <;> (try cases ‹Bool›) <;> rfl
    exact ValRel.trans hVm hsz1m htr
      (h1.ptrSlots r hr sd hsd q hq v₁ vm hl₁ hlm)
      (h2.ptrSlots r hr sd hsd q hq vm v₂ hlm hl₂)
  fieldRanges₁ := h1.fieldRanges₁
  fieldRanges₂ := h2.fieldRanges₂

/-! ## 2. Explicit State Relocation (`relocVal`, `relocTup`, `relocMem`) into `V_mid` -/

private theorem ite_beq_zero_shift (b1 b2 off : BitVec 64) (hne : b1 + off ≠ 0#64) :
    (if (b1 + off == 0#64) = true then 0#64 else (b1 + off) + (b2 - b1)) = b2 + off := by
  rw [ite_eq_right (fun hc => absurd (beq_iff_eq.mp hc) hne)]
  exact bv64_shift_add b1 b2 off

private theorem relocVal_rel {cfg : RelocCfg} {ρ₁ ρ₂ ρm : Placement}
    (hV₁ : ValidPlacement cfg ρ₁) (hTotm : TotalFit cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    (hcode : ρm.code = ρ₁.code)
    {k : RKind} (htr : k.isTransitive = true) {t : Ty} {v₁ v₂ : Val t}
    (h : ValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    ValRel cfg ρ₁ ρm k t v₁ (relocVal ρ₁ ρm k t v₁) := by
  cases k with
  | scal s =>
    rcases h with ⟨rfl, hs⟩
    exact ⟨rfl, scalRel_relocVal hTotm hsz1m hs⟩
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
    · exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
    · have hne : ρ₁.base r + BitVec.ofNat 64 off ≠ 0#64 :=
        hV₁.add_ofNat_ne_zero hr (le_add_slack_of_if hoff)
      exact ⟨hr, Or.inr ⟨off, hoff, rfl,
        ite_beq_zero_shift (ρ₁.base r) (ρm.base r) (BitVec.ofNat 64 off) hne⟩⟩
  | optHdr r off =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, ⟨rfl, _⟩ | ⟨hoff, rfl, _⟩⟩
    · exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
    · have hne : ρ₁.base r + BitVec.ofNat 64 off ≠ 0#64 :=
        hV₁.add_ofNat_ne_zero hr hoff
      exact ⟨hr, Or.inr ⟨hoff, rfl,
        ite_beq_zero_shift (ρ₁.base r) (ρm.base r) (BitVec.ofNat 64 off) hne⟩⟩
  | optPtrOff _ => cases htr
  | wrapLimit r =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    exact ⟨h.1, h.2.1, rfl⟩
  | codePtr _ _ _ _ =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨f, h1, _, hs1, _⟩
    have hinv := ρ₁.code.fnOfAddr_of_fnAddr f v₁ h1
    refine ⟨f, h1, ?_, hs1, hcode ▸ hs1⟩
    dsimp only [Placement.fnAddr] at h1
    change ρm.code.fnAddr f = some (match ρ₁.code.fnOfAddr v₁ with
      | some f => (ρm.code.fnAddr f).getD v₁ | none => v₁)
    rw [hinv, hcode]; dsimp only; rw [h1]; rfl
  | optCodePtr _ _ _ _ =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨rfl, _⟩ | ⟨f, h1, _, hs1, _⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · have hne : v₁ ≠ 0#64 := ρ₁.code.fnNonNull f v₁ h1
      have hinv := ρ₁.code.fnOfAddr_of_fnAddr f v₁ h1
      refine Or.inr ⟨f, h1, ?_, hs1, hcode ▸ hs1⟩
      dsimp only [Placement.fnAddr] at h1
      change ρm.code.fnAddr f = some (if (v₁ == 0#64) = true then 0#64
        else match ρ₁.code.fnOfAddr v₁ with
          | some f => (ρm.code.fnAddr f).getD v₁ | none => v₁)
      rw [ite_eq_right (fun hc => absurd (beq_iff_eq.mp hc) hne), hinv, hcode]
      dsimp only; rw [h1]; rfl

private theorem relocVal_rel_ofCellKind {cfg : RelocCfg} {ρ₁ ρ₂ ρm : Placement}
    (hV₁ : ValidPlacement cfg ρ₁) (hcode : ρm.code = ρ₁.code)
    (ck : CellKind) {v₁ v₂ : BitVec 64}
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
    · exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
    · have hne : ρ₁.base r + BitVec.ofNat 64 off ≠ 0#64 :=
        hV₁.add_ofNat_ne_zero hr (le_add_slack_of_if hoff)
      exact ⟨hr, Or.inr ⟨off, hoff, rfl,
        ite_beq_zero_shift (ρ₁.base r) (ρm.base r) (BitVec.ofNat 64 off) hne⟩⟩
  | codePtr _ _ _ =>
    rcases h with ⟨f, h1, _, hs1, _⟩
    have hinv := ρ₁.code.fnOfAddr_of_fnAddr f v₁ h1
    refine ⟨f, h1, ?_, hs1, hcode ▸ hs1⟩
    dsimp only [Placement.fnAddr] at h1
    change ρm.code.fnAddr f = some (match ρ₁.code.fnOfAddr v₁ with
      | some f => (ρm.code.fnAddr f).getD v₁ | none => v₁)
    rw [hinv, hcode]; dsimp only; rw [h1]; rfl
  | optCodePtr _ _ _ =>
    rcases h with ⟨rfl, _⟩ | ⟨f, h1, _, hs1, _⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · have hne : v₁ ≠ 0#64 := ρ₁.code.fnNonNull f v₁ h1
      have hinv := ρ₁.code.fnOfAddr_of_fnAddr f v₁ h1
      refine Or.inr ⟨f, h1, ?_, hs1, hcode ▸ hs1⟩
      dsimp only [Placement.fnAddr] at h1
      change ρm.code.fnAddr f = some (if (v₁ == 0#64) = true then 0#64
        else match ρ₁.code.fnOfAddr v₁ with
          | some f => (ρm.code.fnAddr f).getD v₁ | none => v₁)
      rw [ite_eq_right (fun hc => absurd (beq_iff_eq.mp hc) hne), hinv, hcode]
      dsimp only; rw [h1]; rfl

public theorem relocTup_rel {cfg : RelocCfg} {ρ₁ ρ₂ ρm : Placement}
    (hV₁ : ValidPlacement cfg ρ₁) (hTotm : TotalFit cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    (hcode : ρm.code = ρ₁.code) :
    ∀ {ks : List RKind} {ts : List Ty} {xs₁ xs₂ : Tup Val ts},
      ks.all RKind.isTransitive = true →
      TupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ →
      TupValRel cfg ρ₁ ρm ks ts xs₁ (relocTup ρ₁ ρm ks ts xs₁)
  | [], [], (), (), _, _ => trivial
  | _ :: _, _ :: _, (_, _), (_, _), htr, ⟨hv, htl⟩ => by
      simp only [List.all_cons, Bool.and_eq_true] at htr
      exact ⟨relocVal_rel hV₁ hTotm hsz1m hcode htr.1 hv,
        relocTup_rel hV₁ hTotm hsz1m hcode htr.2 htl⟩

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
                (lt_sz_le_add_slack hbd_o (hsz r hr))
                (lt_sz_le_add_slack (hbd_os o' ho') (hsz r hr)) heq
              exact Nat.ne_of_lt (hlt o' ho') ho_eq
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
          (lt_sz_le_add_slack hoff (hsz r hr)) (lt_sz_le_add_slack hoff' (hsz r hr))
          (hp.symm.trans hp')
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

public theorem checkScalarSpan_sound {sd : StructDesc} {lo hi w : Nat}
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
          have := ihc (q + 1) hall.2 k' (Nat.lt_of_succ_lt_succ hk)
          simpa [Nat.add_assoc, Nat.add_comm 1 k'] using this
    refine ⟨hc.1.1, hc.1.2, hc.2, fun off hlo hhi => ?_⟩
    unfold StructDesc.isScalarByte
    have hlt : off < sd.size := Nat.lt_of_lt_of_le hhi hc.2
    simp only [hlt, ↓reduceIte]
    have hq_ge : lo / 8 ≤ off / 8 := Nat.div_le_div_right hlo
    have hq_le : off / 8 ≤ (hi + w - 1) / 8 := Nat.div_le_div_right (Nat.le_sub_one_of_lt hhi)
    have hres := hall ((hi + w - 1) / 8 - lo / 8 + 1) (lo / 8) h
      (off / 8 - lo / 8) (Nat.lt_succ_of_le (Nat.sub_le_sub_right hq_le (lo / 8)))
    simpa [Nat.add_sub_of_le hq_ge] using hres
  · cases h

/-- Explicit relocated memory `relocMem cfg ρ₁ ρm m₁` satisfies `MemRel cfg ρ₁ ρm` whenever `m₁`
participates in some valid `MemRel cfg ρ₁ ρ₂ m₁ m₂` and `cfg.fieldRangesScalar = true`. -/
public theorem relocMem_rel {cfg : RelocCfg} {ρ₁ ρ₂ ρm : Placement}
    (hV₁ : ValidPlacement cfg ρ₁) (hVm : ValidPlacement cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    (hcode : ρm.code = ρ₁.code)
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
          exact dite_eq_right (not_slot_end_le_of_not_lt hlt)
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
        | ptr r_c b_c | ptrSlack r_c _ | optPtr r_c b_c
        | codePtr _ _ _ | optCodePtr _ _ _ =>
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
            rw [hm1, List.getElem?_eq_getElem (hbs_len ▸ hrem)]; rfl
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
        rw [heq, hget r hr (8 * q + i)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (8 * q)) (Nat.le_trans hq_bd hsd_le))]
        unfold relocByteAt
        rw [hsd]; dsimp only
        have hdiv : (8 * q + i) / 8 = q := by
          rw [Nat.mul_add_div (Nat.zero_lt_succ 7) q i, Nat.div_eq_of_lt hi, Nat.add_zero]
        have hmod : (8 * q + i) % 8 = i := by
          rw [Nat.mul_add_mod 8 q i, Nat.mod_eq_of_lt hi]
        rw [hdiv, hmod]
        cases hsk : sd.slotKind q with
        | scal => exact absurd hsk hq
        | ptr _ _ | ptrSlack _ _ | optPtr _ _ | codePtr _ _ _ | optCodePtr _ _ _ => rw [hl₁]
      have hlm' := loadVal_i64_of_loadBytes hbs_m
      rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl _] at hlm'
      rw [hlm'] at hlm; cases hlm
      obtain ⟨bs₁, hbs₁⟩ := loadVal_some_loadBytes hl₁
      obtain ⟨bs₂, hbs₂⟩ := loadBytes_mapped_isSome hm hr (Nat.le_trans hq_bd hsd_le) hbs₁
      let v₂ := BitVec.ofInt 64 (Int.ofBytes bs₂)
      have hl₂ : loadVal m₂ i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) = some v₂ :=
        loadVal_i64_of_loadBytes hbs₂
      have hv12 := hm.ptrSlots r hr sd hsd q hq v₁ v₂ hl₁ hl₂
      exact relocVal_rel_ofCellKind hV₁ hcode (sd.slotKind q) hv12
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
        have hfi_lt : fr.off + i < ρ₁.size r :=
          Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hfr_sz) hsd_le
        rw [heq1, heqm, hget r hr (fr.off + i) hfi_lt]
        have hsb : cfg.isScalarByte r (fr.off + i) = true := by
          unfold RelocCfg.isScalarByte
          rw [show cfg.struct? r = some sd from hsd]
          exact hfr_sc_all (fr.off + i) (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)
        exact (hsc_byte r hr (fr.off + i) hfi_lt hsb).symm
      exact hm.fieldRanges₁ r hr sd hsd fr hfr hfr_bd bs hbs1
  }

end LeanQbe.T
