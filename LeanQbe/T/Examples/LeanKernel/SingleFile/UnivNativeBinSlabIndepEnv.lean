/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Subtyping, Join, & Environment Refinement Soundness
(`SingleFile/UnivNativeBinSlabIndepEnv`)

100% architecture-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`) soundness of `ZSScalInfo.le`, `ZSPtrBnd.le`, `ZSValRel.le`, `ZSRKind.join`,
`ZSEnvRel`, `zs_refineKind_sound`, and `ZSEnvRel.applyBranchRefs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.NvKit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivNativeBinSlabIndepEnv leaked arch imports: {arch.toList}"

/-! ## 4. Soundness of Subtyping, Join, Environment, & Load/Store -/

public section

theorem zsFnsRelocChecked_append {cfg : ZSCfg} {tbl : ZSSigTable}
    {hintsOf : Sym → ZSBlockHints} {xs ys : List Fn}
    (hx : zsFnsRelocChecked cfg tbl hintsOf xs = true)
    (hy : zsFnsRelocChecked cfg tbl hintsOf ys = true) :
    zsFnsRelocChecked cfg tbl hintsOf (xs ++ ys) = true := by
  simp only [zsFnsRelocChecked] at hx hy ⊢
  rw [List.all_append, hx, hy]; rfl

theorem zsFnsRelocChecked_take_drop {cfg : ZSCfg} {tbl : ZSSigTable}
    {hintsOf : Sym → ZSBlockHints} (n : Nat) {xs : List Fn}
    (h1 : zsFnsRelocChecked cfg tbl hintsOf (xs.take n) = true)
    (h2 : zsFnsRelocChecked cfg tbl hintsOf (xs.drop n) = true) :
    zsFnsRelocChecked cfg tbl hintsOf xs = true := by
  rw [← List.take_append_drop n xs]
  exact zsFnsRelocChecked_append h1 h2

private theorem zs_dvd_step_sub {lo₁ lo₂ s₁ s₂ v : Nat}
    (hlo : lo₂ ≤ lo₁) (hv : lo₁ ≤ v) (hs1 : s₁ ∣ v - lo₁)
    (hcond : s₂ = 1 ∨ (s₂ = 0 ∧ lo₁ = lo₂ ∧ (s₁ = 0 ∨ lo₁ = v)) ∨
      (0 < s₂ ∧ s₁ % s₂ = 0 ∧ (lo₁ - lo₂) % s₂ = 0)) :
    s₂ ∣ v - lo₂ := by
  rcases hcond with rfl | ⟨rfl, rfl, h0 | h0⟩ | ⟨_, h1, h2⟩
  · exact Nat.one_dvd _
  · exact h0 ▸ hs1
  · rw [← h0, Nat.sub_self]; exact Nat.dvd_refl 0
  · have hsplit : v - lo₂ = (v - lo₁) + (lo₁ - lo₂) := by omega
    rw [hsplit]
    exact Nat.dvd_add (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h1) hs1) (Nat.dvd_of_mod_eq_zero h2)

theorem ZSScalInfo.le_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂)
    {s₁ s₂ : ZSScalInfo} (hle : s₁.le s₂ = true) {t : Ty} {v : Val t}
    (hs : ZSScalRel cfg ρ₁ ρ₂ s₁ t v) : ZSScalRel cfg ρ₁ ρ₂ s₂ t v := by
  cases s₁ <;> cases s₂ <;> first | trivial | cases hle | skip
  · simp only [ZSScalInfo.le, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hle
    cases t with
    | bits _ =>
      rcases hs with ⟨h1, h2, h3⟩
      refine ⟨by omega, by omega, zs_dvd_step_sub hle.1.1 h1 h3 ?_⟩
      rcases hle.2 with (h | ⟨⟨h0, he⟩, h0' | h0'⟩) | h
      · exact .inl h
      · exact .inr (.inl ⟨h0, he, .inl h0'⟩)
      · exact .inr (.inl ⟨h0, he, .inr (by omega)⟩)
      · exact .inr (.inr ⟨h.1.1, h.1.2, h.2⟩)
    | _ => trivial
  · simp only [ZSScalInfo.le, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hle
    rcases hle with ⟨rfl, hlo⟩
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rcases hs with ⟨hr, hlo1, hhi1⟩; exact ⟨hr, by omega, hhi1⟩
      · unfold ZSScalRel at hs ⊢; simp [h64]
    | _ => trivial
  · simp only [ZSScalInfo.le, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hle
    rcases hle with ⟨rfl, hlo⟩
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64
        rcases hs with ⟨hr, hlo1, hhi1⟩
        have hf1 := hvp.valid₁.fits _ hr
        have hf2 := hvp.valid₂.fits _ hr
        have hsz := hvp.sameSize _ hr
        exact ⟨hr, by omega, by omega, by omega⟩
      · unfold ZSScalRel at hs ⊢; simp [h64]
    | _ => trivial
  · simp only [ZSScalInfo.le, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hle
    rcases hle with ⟨⟨rfl, rfl⟩, hlo⟩
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rcases hs with ⟨hr, hlo1, hhi1⟩; exact ⟨hr, by omega, hhi1⟩
      · unfold ZSScalRel at hs ⊢; simp [h64]
    | _ => trivial
  · simp only [ZSScalInfo.le, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hle
    rcases hle with ⟨rfl, hlo⟩
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rcases hs with ⟨hr, hlo1, h1, h2⟩; exact ⟨hr, by omega, h1, h2⟩
      · unfold ZSScalRel at hs ⊢; simp [h64]
    | _ => trivial
  · simp only [ZSScalInfo.le, beq_iff_eq] at hle; subst hle; exact hs

private theorem base_add_delta_eq_zs {ρ₁ ρ₂ : Placement} {r : RegionId} {off : Nat} :
    ρ₂.base r + BitVec.ofNat 64 off = ρ₁.base r + BitVec.ofNat 64 off + ρ₁.delta ρ₂ r := by
  simp only [Placement.delta]; wnf_omega

theorem ZSPtrBnd.le_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) {r : RegionId}
    {b₁ b₂ : ZSPtrBnd} (hle : b₁.le b₂ = true) {v₁ v₂ : BitVec 64}
    (h : ZSPtrBndRel cfg ρ₁ ρ₂ r b₁ v₁ v₂) : ZSPtrBndRel cfg ρ₁ ρ₂ r b₂ v₁ v₂ := by
  cases b₁ <;> cases b₂ <;> first | cases hle | skip
  · exact h
  · rcases h with ⟨hr, off, _, _, rfl, rfl⟩; exact ⟨hr, base_add_delta_eq_zs⟩
  · simp only [ZSPtrBnd.le, decide_eq_true_eq] at hle
    rcases h with ⟨hr, off, hlo, hhi, rfl, rfl⟩; exact ⟨hr, off, by omega, hhi, rfl, rfl⟩
  · simp only [ZSPtrBnd.le, Bool.and_eq_true, decide_eq_true_eq] at hle
    rcases h with ⟨hr, off, hlo, hhi, rfl, rfl⟩
    have hsz := hV₁.size_le_max hr
    exact ⟨hr, hle.2, off, by omega, by omega, rfl, rfl⟩
  · rcases h with ⟨hr, off, _, rfl, rfl⟩; exact ⟨hr, base_add_delta_eq_zs⟩
  · simp only [ZSPtrBnd.le, beq_iff_eq] at hle; subst hle
    rcases h with ⟨hr, off, hlt, rfl, rfl⟩
    exact ⟨hr, off, Nat.zero_le _, Nat.le_of_lt hlt, rfl, rfl⟩
  · exact h
  · simp only [ZSPtrBnd.le, decide_eq_true_eq] at hle
    rcases h with ⟨hr, off, hlt, rfl, rfl⟩; exact ⟨hr, off, by omega, rfl, rfl⟩
  · rcases h with ⟨hr, off, _, rfl, rfl⟩; exact ⟨hr, base_add_delta_eq_zs⟩
  · simp only [ZSPtrBnd.le, beq_iff_eq] at hle; subst hle
    rcases h with ⟨hr, off, hle', rfl, rfl⟩; exact ⟨hr, off, Nat.zero_le _, by omega, rfl, rfl⟩
  · simp only [ZSPtrBnd.le, decide_eq_true_eq] at hle
    rcases h with ⟨hr, off, hle', rfl, rfl⟩; exact ⟨hr, off, by omega, rfl, rfl⟩
  · simp only [ZSPtrBnd.le, decide_eq_true_eq] at hle
    rcases h with ⟨hr, off, hle', rfl, rfl⟩; exact ⟨hr, off, by omega, rfl, rfl⟩
  · rcases h with ⟨hr, _, off, _, _, rfl, rfl⟩; exact ⟨hr, base_add_delta_eq_zs⟩
  · simp only [ZSPtrBnd.le, Bool.and_eq_true, decide_eq_true_eq] at hle
    rcases h with ⟨hr, _, off, h1, h2, rfl, rfl⟩
    exact ⟨hr, hle.2, off, by omega, by omega, rfl, rfl⟩

theorem ZSValRel.le_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {k₁ k₂ : ZSRKind} {t : Ty}
    (hle : k₁.le cfg t k₂ = true) {v₁ v₂ : Val t}
    (h : ZSValRel cfg ρ₁ ρ₂ k₁ t v₁ v₂) : ZSValRel cfg ρ₁ ρ₂ k₂ t v₁ v₂ := by
  cases k₁ with
  | scal s₁ =>
    cases k₂ with
    | scal s₂ => rcases h with ⟨rfl, hs⟩; exact ⟨rfl, ZSScalInfo.le_sound hvp hle hs⟩
    | optPtr r₂ =>
      cases s₁ <;> try cases hle
      next lo hi step =>
        cases lo <;> try cases hle
        cases hi <;> try cases hle
        simp only [ZSRKind.le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
        rcases hle with ⟨rfl, hr2⟩
        rcases h with ⟨rfl, _, h0, _⟩
        have hv0 : v₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
        exact ⟨hr2, Or.inl ⟨hv0, hv0⟩⟩
    | optHdr r₂ off =>
      cases s₁ <;> try cases hle
      next lo hi step =>
        cases lo <;> try cases hle
        cases hi <;> try cases hle
        simp only [ZSRKind.le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
        rcases hle with ⟨rfl, hr2⟩
        rcases h with ⟨rfl, _, h0, _⟩
        have hv0 : v₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
        exact ⟨hr2, Or.inl ⟨hv0, hv0⟩⟩
    | optPtrOff r₂ =>
      simp only [ZSRKind.le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨rfl, hr2⟩
      exact ⟨hr2, Or.inl h.1⟩
    | _ => cases hle
  | ptr r₁ b₁ =>
    cases k₂ with
    | ptr r₂ b₂ =>
      simp only [ZSRKind.le, Bool.and_eq_true, beq_iff_eq] at hle
      rcases hle with ⟨rfl, hble⟩
      cases t <;> try exact h
      next n =>
        by_cases h64 : n = 64
        · subst h64; exact ZSPtrBnd.le_sound hvp.valid₁ hble h
        · unfold ZSValRel at h; simp [h64] at h
    | optPtr r₂ =>
      cases b₁ <;> try cases hle
      all_goals
        simp only [ZSRKind.le, beq_iff_eq] at hle; subst hle
        cases t <;> try exact h
        next n =>
          by_cases h64 : n = 64
          · subst h64
            first
            | (rcases h with ⟨hr, off, _, hhi, rfl, rfl⟩; exact ⟨hr, Or.inr ⟨off, hhi, rfl, rfl⟩⟩)
            | (rcases h with ⟨hr, off, hlt, rfl, rfl⟩
               exact ⟨hr, Or.inr ⟨off, Nat.le_of_lt hlt, rfl, rfl⟩⟩)
            | (rcases h with ⟨hr, off, hle', rfl, rfl⟩
               exact ⟨hr, Or.inr ⟨off, by omega, rfl, rfl⟩⟩)
          · unfold ZSValRel at h; simp [h64] at h
    | optPtrOff r₂ =>
      simp only [ZSRKind.le, beq_iff_eq] at hle; subst hle
      cases t <;> try exact h
      next n =>
        by_cases h64 : n = 64
        · subst h64
          have hu := ZSPtrBnd.le_sound hvp.valid₁ (b₂ := .unbnd) rfl h
          exact ⟨hu.1, Or.inr hu.2⟩
        · unfold ZSValRel at h; simp [h64] at h
    | _ => cases hle
  | hdr r₁ lo₁ hi₁ s₁ =>
    cases k₂ with
    | hdr r₂ lo₂ hi₂ s₂ =>
      simp only [ZSRKind.le, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hle
      rcases hle with ⟨⟨⟨rfl, hlo⟩, hhi⟩, hst⟩
      cases t <;> try exact h
      next n =>
        by_cases h64 : n = 64
        · subst h64
          rcases h with ⟨hr, off, ho1, ho2, hd, hsz, rfl, rfl⟩
          refine ⟨hr, off, by omega, by omega, zs_dvd_step_sub hlo ho1 hd ?_, hsz, rfl, rfl⟩
          rcases hst with (h1 | ⟨⟨h0, he⟩, h0' | h0'⟩) | h2
          · exact .inl h1
          · exact .inr (.inl ⟨h0, he, .inl h0'⟩)
          · exact .inr (.inl ⟨h0, he, .inr (by omega)⟩)
          · exact .inr (.inr ⟨h2.1.1, h2.1.2, h2.2⟩)
        · unfold ZSValRel at h; simp [h64] at h
    | ptr r₂ b₂ =>
      cases b₂ with
      | unbnd =>
        simp only [ZSRKind.le, beq_iff_eq] at hle; subst hle
        cases t <;> try exact h
        next n =>
          by_cases h64 : n = 64
          · subst h64; rcases h with ⟨hr, off, _, _, _, _, rfl, rfl⟩
            exact ⟨hr, base_add_delta_eq_zs⟩
          · unfold ZSValRel at h; simp [h64] at h
      | bnd lo₂ =>
        simp only [ZSRKind.le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
        rcases hle with ⟨rfl, hlo⟩
        cases t <;> try exact h
        next n =>
          by_cases h64 : n = 64
          · subst h64; rcases h with ⟨hr, off, ho1, _, _, hsz, rfl, rfl⟩
            exact ⟨hr, off, by omega, hsz, rfl, rfl⟩
          · unfold ZSValRel at h; simp [h64] at h
      | tail hh hi =>
        simp only [ZSRKind.le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
        rcases hle with ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩
        cases t <;> try exact h
        next n =>
          by_cases h64 : n = 64
          · subst h64; rcases h with ⟨hr, off, ho1, ho2, _, _, rfl, rfl⟩
            exact ⟨hr, h3, off, by omega, by omega, rfl, rfl⟩
          · unfold ZSValRel at h; simp [h64] at h
      | _ => cases hle
    | optPtr r₂ =>
      simp only [ZSRKind.le, beq_iff_eq] at hle; subst hle
      cases t <;> try exact h
      next n =>
        by_cases h64 : n = 64
        · subst h64; rcases h with ⟨hr, off, _, _, _, hsz, rfl, rfl⟩
          exact ⟨hr, Or.inr ⟨off, hsz, rfl, rfl⟩⟩
        · unfold ZSValRel at h; simp [h64] at h
    | optHdr r₂ off =>
      simp only [ZSRKind.le, Bool.and_eq_true, beq_iff_eq] at hle
      rcases hle with ⟨⟨hr_eq, hlo_eq⟩, hhi_eq⟩
      subst hr_eq; subst hlo_eq; subst hhi_eq
      cases t <;> try exact h
      next n =>
        by_cases h64 : n = 64
        · subst h64; rcases h with ⟨hr, o, h1, h2, _, hsz, rfl, rfl⟩
          have ho : o = hi₁ := by omega
          subst ho; exact ⟨hr, Or.inr ⟨hsz, rfl, rfl⟩⟩
        · unfold ZSValRel at h; simp [h64] at h
    | optPtrOff r₂ =>
      simp only [ZSRKind.le, beq_iff_eq] at hle; subst hle
      cases t <;> try exact h
      next n =>
        by_cases h64 : n = 64
        · subst h64; rcases h with ⟨hr, off, _, _, _, _, rfl, rfl⟩
          exact ⟨hr, Or.inr base_add_delta_eq_zs⟩
        · unfold ZSValRel at h; simp [h64] at h
    | _ => cases hle
  | optPtr r₁ =>
    cases k₂ with
    | optPtr r₂ =>
      simp only [ZSRKind.le, beq_iff_eq] at hle; subst hle; exact h
    | optPtrOff r₂ =>
      simp only [ZSRKind.le, beq_iff_eq] at hle; subst hle
      cases t <;> try exact h
      next n =>
        by_cases h64 : n = 64
        · subst h64
          rcases h with ⟨hr, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
          · exact ⟨hr, Or.inl rfl⟩
          · exact ⟨hr, Or.inr base_add_delta_eq_zs⟩
        · unfold ZSValRel at h; simp [h64] at h
    | _ => cases hle
  | optHdr r₁ o₁ =>
    cases k₂ with
    | optHdr r₂ o₂ =>
      simp only [ZSRKind.le, Bool.and_eq_true, beq_iff_eq] at hle
      rcases hle with ⟨rfl, rfl⟩; exact h
    | optPtr r₂ =>
      simp only [ZSRKind.le, beq_iff_eq] at hle; subst hle
      cases t <;> try exact h
      next n =>
        by_cases h64 : n = 64
        · subst h64
          rcases h with ⟨hr, ⟨rfl, rfl⟩ | ⟨hsz, rfl, rfl⟩⟩
          · exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hr, Or.inr ⟨o₁, hsz, rfl, rfl⟩⟩
        · unfold ZSValRel at h; simp [h64] at h
    | optPtrOff r₂ =>
      simp only [ZSRKind.le, beq_iff_eq] at hle; subst hle
      cases t <;> try exact h
      next n =>
        by_cases h64 : n = 64
        · subst h64
          rcases h with ⟨hr, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
          · exact ⟨hr, Or.inl rfl⟩
          · exact ⟨hr, Or.inr base_add_delta_eq_zs⟩
        · unfold ZSValRel at h; simp [h64] at h
    | _ => cases hle
  | optPtrOff r₁ =>
    cases k₂ with
    | optPtrOff r₂ => simp only [ZSRKind.le, beq_iff_eq] at hle; subst hle; exact h
    | _ => cases hle
  | shiftedBase r₁ h₁ =>
    cases k₂ with
    | shiftedBase r₂ h₂ =>
      simp only [ZSRKind.le, Bool.and_eq_true, beq_iff_eq] at hle
      rcases hle with ⟨rfl, rfl⟩; exact h
    | _ => cases hle
  | wrapLimit r₁ =>
    cases k₂ with
    | wrapLimit r₂ => simp only [ZSRKind.le, beq_iff_eq] at hle; subst hle; exact h
    | _ => cases hle

theorem ZSScalInfo.join_sound_left {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {s₁ s₂ : ZSScalInfo} {t : Ty} {v : Val t}
    (h : ZSScalRel cfg ρ₁ ρ₂ s₁ t v) : ZSScalRel cfg ρ₁ ρ₂ (s₁.join s₂) t v := by
  cases s₁ with
  | any => cases s₂ <;> trivial
  | range lo₁ hi₁ step₁ =>
    cases s₂ with
    | range lo₂ hi₂ step₂ =>
      cases t with
      | bits _ =>
        rcases h with ⟨h1, h2, h3⟩
        dsimp only [ZSScalInfo.join, ZSScalRel]
        refine ⟨by omega, by omega, ?_⟩
        by_cases hle : lo₁ ≤ lo₂
        · simp only [hle, ↓reduceIte, Nat.min_eq_left hle]
          exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_left _ _) h3)
        · simp only [hle, ↓reduceIte, Nat.min_eq_right (show lo₂ ≤ lo₁ by omega)]
          rw [show v.toNat - lo₂ = (v.toNat - lo₁) + (lo₁ - lo₂) by omega]
          exact Nat.dvd_add
            (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_left _ _) h3))
            (Nat.gcd_dvd_right _ _)
      | _ => trivial
    | _ => trivial
  | regCap r₁ lo₁ =>
    cases s₂ with
    | regCap r₂ lo₂ =>
      dsimp only [ZSScalInfo.join]; split
      · cases t with
        | bits n =>
          by_cases h64 : n = 64
          · subst h64; rcases h with ⟨hr, hlo1, hhi1⟩; exact ⟨hr, by omega, hhi1⟩
          · unfold ZSScalRel; simp [h64]
        | _ => trivial
      · trivial
    | _ => trivial
  | shiftedCap r₁ hh₁ lo₁ =>
    cases s₂ with
    | shiftedCap r₂ hh₂ lo₂ =>
      dsimp only [ZSScalInfo.join]; split
      · cases t with
        | bits n =>
          by_cases h64 : n = 64
          · subst h64; rcases h with ⟨hr, hlo1, hhi1⟩; exact ⟨hr, by omega, hhi1⟩
          · unfold ZSScalRel; simp [h64]
        | _ => trivial
      · trivial
    | _ => trivial
  | baseCap r₁ lo₁ =>
    cases s₂ with
    | baseCap r₂ lo₂ =>
      dsimp only [ZSScalInfo.join]; split
      · cases t with
        | bits n =>
          by_cases h64 : n = 64
          · subst h64; rcases h with ⟨hr, hlo1, h1, h2⟩; exact ⟨hr, by omega, h1, h2⟩
          · unfold ZSScalRel; simp [h64]
        | _ => trivial
      · trivial
    | _ => trivial
  | invBaseCap r₁ =>
    cases s₂ with
    | invBaseCap r₂ =>
      dsimp only [ZSScalInfo.join]; split
      · exact h
      · trivial
    | _ => trivial

theorem ZSScalInfo.join_comm (a b : ZSScalInfo) : a.join b = b.join a := by
  cases a with
  | any => cases b <;> rfl
  | range lo₁ hi₁ s₁ =>
    cases b with
    | range lo₂ hi₂ s₂ =>
      dsimp only [ZSScalInfo.join]
      rw [Nat.min_comm lo₁ lo₂, Nat.max_comm hi₁ hi₂, Nat.gcd_comm s₁ s₂]
      congr 2
      by_cases h1 : lo₁ ≤ lo₂ <;> by_cases h2 : lo₂ ≤ lo₁
      · have he : lo₁ = lo₂ := Nat.le_antisymm h1 h2; simp [he]
      · simp [h1, h2]
      · simp [h1, h2]
      · omega
    | _ => rfl
  | regCap r₁ lo₁ =>
    cases b with
    | regCap r₂ lo₂ =>
      dsimp only [ZSScalInfo.join]
      by_cases h : r₁ = r₂
      · subst h; simp [Nat.min_comm]
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    | _ => rfl
  | shiftedCap r₁ h₁ lo₁ =>
    cases b with
    | shiftedCap r₂ h₂ lo₂ =>
      dsimp only [ZSScalInfo.join]
      by_cases hr : r₁ = r₂
      · subst hr
        by_cases hh : h₁ = h₂
        · subst hh; simp [Nat.min_comm]
        · simp [beq_false_of_ne hh, beq_false_of_ne (Ne.symm hh)]
      · simp [beq_false_of_ne hr, beq_false_of_ne (Ne.symm hr)]
    | _ => rfl
  | baseCap r₁ lo₁ =>
    cases b with
    | baseCap r₂ lo₂ =>
      dsimp only [ZSScalInfo.join]
      by_cases h : r₁ = r₂
      · subst h; simp [Nat.min_comm]
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    | _ => rfl
  | invBaseCap r₁ =>
    cases b with
    | invBaseCap r₂ =>
      dsimp only [ZSScalInfo.join]
      by_cases h : r₁ = r₂
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    | _ => rfl

theorem ZSScalInfo.join_sound_right {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {s₁ s₂ : ZSScalInfo} {t : Ty} {v : Val t}
    (h : ZSScalRel cfg ρ₁ ρ₂ s₂ t v) : ZSScalRel cfg ρ₁ ρ₂ (s₁.join s₂) t v := by
  rw [ZSScalInfo.join_comm]; exact ZSScalInfo.join_sound_left h

theorem ZSPtrBnd.join_sound_left {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {r : RegionId}
    {b₁ b₂ : ZSPtrBnd} {v₁ v₂ : BitVec 64}
    (h : ZSPtrBndRel cfg ρ₁ ρ₂ r b₁ v₁ v₂) : ZSPtrBndRel cfg ρ₁ ρ₂ r (b₁.join b₂) v₁ v₂ := by
  cases b₁ <;> cases b₂
  all_goals dsimp only [ZSPtrBnd.join]
  all_goals first
    | exact h
    | (rcases h with ⟨hr, off, _, _, rfl, rfl⟩; exact ⟨hr, base_add_delta_eq_zs⟩)
    | (rcases h with ⟨hr, off, _, rfl, rfl⟩; exact ⟨hr, base_add_delta_eq_zs⟩)
    | (rcases h with ⟨hr, _, off, _, _, rfl, rfl⟩; exact ⟨hr, base_add_delta_eq_zs⟩)
    | (rcases h with ⟨hr, off, hlo, hhi, rfl, rfl⟩; exact ⟨hr, off, by omega, hhi, rfl, rfl⟩)
    | (rcases h with ⟨hr, off, hlt, rfl, rfl⟩
       exact ⟨hr, off, Nat.zero_le _, Nat.le_of_lt hlt, rfl, rfl⟩)
    | (rcases h with ⟨hr, off, hlt, rfl, rfl⟩; exact ⟨hr, off, by omega, rfl, rfl⟩)
    | (rcases h with ⟨hr, off, hle, rfl, rfl⟩; exact ⟨hr, off, Nat.zero_le _, by omega, rfl, rfl⟩)
    | (rcases h with ⟨hr, off, hle, rfl, rfl⟩; exact ⟨hr, off, by omega, rfl, rfl⟩)
    | (split
       · next hle =>
         rcases h with ⟨hr, _, off, h1, h2, rfl, rfl⟩
         exact ⟨hr, hle, off, by omega, by omega, rfl, rfl⟩
       · rcases h with ⟨hr, _, off, _, _, rfl, rfl⟩; exact ⟨hr, base_add_delta_eq_zs⟩)

theorem ZSPtrBnd.join_comm (a b : ZSPtrBnd) : a.join b = b.join a := by
  cases a with
  | tail h1 hi1 =>
    cases b with
    | tail h2 hi2 =>
      dsimp only [ZSPtrBnd.join]
      rw [Nat.max_comm hi1 hi2, Nat.min_comm h1 h2]
    | _ => rfl
  | _ =>
    cases b <;> dsimp only [ZSPtrBnd.join] <;> first | rfl | rw [Nat.min_comm]

theorem ZSPtrBnd.join_sound_right {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {r : RegionId}
    {b₁ b₂ : ZSPtrBnd} {v₁ v₂ : BitVec 64}
    (h : ZSPtrBndRel cfg ρ₁ ρ₂ r b₂ v₁ v₂) : ZSPtrBndRel cfg ρ₁ ρ₂ r (b₁.join b₂) v₁ v₂ := by
  rw [ZSPtrBnd.join_comm]; exact ZSPtrBnd.join_sound_left h

theorem zsValRel_non_scal_i64 {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {k : ZSRKind} (hk : k.isScal = false) {t : Ty} {v₁ v₂ : Val t}
    (h : ZSValRel cfg ρ₁ ρ₂ k t v₁ v₂) : t = i64 := by
  cases k with
  | scal _ => cases hk
  | ptr _ _ | hdr _ _ _ _ | optPtr _ | optHdr _ _ | optPtrOff _ | shiftedBase _ _ | wrapLimit _ =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rfl
      · exfalso; unfold ZSValRel at h; simp [h64] at h
    | bool | float _ | pair _ _ => exact False.elim h

private theorem zsValRel_region_lt {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {t : Ty} {v₁ v₂ : Val t} :
    ∀ {k : ZSRKind}, ZSValRel cfg ρ₁ ρ₂ k t v₁ v₂ →
      match k with
      | .ptr r _ | .hdr r _ _ _ | .optPtr r | .optHdr r _ | .optPtrOff r
      | .shiftedBase r _ | .wrapLimit r => r < cfg.numRegions
      | .scal _ => True := by
  intro k h
  cases k with
  | scal _ => trivial
  | ptr r bnd =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    cases bnd <;> exact h.1
  | hdr _ _ _ _ | optPtr _ | optHdr _ _ | optPtrOff _ | shiftedBase _ _ | wrapLimit _ =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    exact h.1

private theorem zs_scal_zero_eq {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {step : Nat} {a₁ a₂ : BitVec 64}
    (ha : ZSValRel cfg ρ₁ ρ₂ (.scal (.range 0 0 step)) i64 a₁ a₂) :
    a₁ = 0#64 ∧ a₂ = 0#64 := by
  rcases ha with ⟨rfl, _, h0, _⟩
  have hv0 : a₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
  exact ⟨hv0, hv0⟩

private theorem zsValRel_join_half {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {k₁ k₂ k : ZSRKind} (hj : k₁.join k₂ = some k) {t : Ty}
    {a₁ a₂ b₁ b₂ : Val t}
    (ha : ZSValRel cfg ρ₁ ρ₂ k₁ t a₁ a₂) (hb : ZSValRel cfg ρ₁ ρ₂ k₂ t b₁ b₂) :
    ZSValRel cfg ρ₁ ρ₂ k t a₁ a₂ := by
  have hhr2 := zsValRel_region_lt hb
  cases k₁ with
  | scal s₁ =>
    cases k₂ with
    | scal s₂ =>
      simp only [ZSRKind.join] at hj; cases hj
      rcases ha with ⟨rfl, hsa⟩; exact ⟨rfl, ZSScalInfo.join_sound_left hsa⟩
    | ptr r₂ bnd₂ =>
      obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl hb
      cases bnd₂ with
      | unbnd => simp only [ZSRKind.join] at hj; cases hj; exact ⟨hhr2, Or.inl ha.1⟩
      | bnd _ | strictInReg | room _ =>
        cases s₁ with
        | range lo hi _ =>
          cases lo with
          | zero =>
            cases hi with
            | zero =>
              simp only [ZSRKind.join] at hj; cases hj; exact ⟨hhr2, Or.inl (zs_scal_zero_eq ha)⟩
            | succ _ => cases hj
          | succ _ => cases hj
        | _ => cases hj
      | tail _ _ =>
        cases s₁ with
        | range lo hi _ => cases lo <;> cases hi <;> cases hj
        | _ => cases hj
    | hdr r₂ lo₂ hi₂ _ =>
      obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl hb
      cases s₁ with
      | range lo hi _ =>
        cases lo with
        | zero =>
          cases hi with
          | zero =>
            simp only [ZSRKind.join] at hj
            by_cases heq2 : lo₂ = hi₂
            · simp only [heq2, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hj
              subst hj; exact ⟨hhr2, Or.inl (zs_scal_zero_eq ha)⟩
            · simp only [beq_false_of_ne heq2, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hj
              subst hj; exact ⟨hhr2, Or.inl (zs_scal_zero_eq ha)⟩
          | succ _ => cases hj
        | succ _ => cases hj
      | _ => cases hj
    | optPtr r₂ | optHdr r₂ _ =>
      obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl hb
      cases s₁ with
      | range lo hi _ =>
        cases lo with
        | zero =>
          cases hi with
          | zero =>
            simp only [ZSRKind.join] at hj; cases hj; exact ⟨hhr2, Or.inl (zs_scal_zero_eq ha)⟩
          | succ _ => cases hj
        | succ _ => cases hj
      | _ => cases hj
    | optPtrOff r₂ =>
      obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl hb
      simp only [ZSRKind.join] at hj; cases hj; exact ⟨hhr2, Or.inl ha.1⟩
    | shiftedBase _ _ | wrapLimit _ => cases hj
  | ptr r₁ bnd₁ =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl ha
    cases k₂ with
    | scal s₂ =>
      cases bnd₁ with
      | unbnd => simp only [ZSRKind.join] at hj; cases hj; exact ⟨ha.1, Or.inr ha.2⟩
      | bnd _ =>
        cases s₂ with
        | range lo hi _ =>
          cases lo with
          | zero =>
            cases hi with
            | zero =>
              simp only [ZSRKind.join] at hj; cases hj
              rcases ha with ⟨hr, off, _, hhi, rfl, rfl⟩; exact ⟨hr, Or.inr ⟨off, hhi, rfl, rfl⟩⟩
            | succ _ => cases hj
          | succ _ => cases hj
        | _ => cases hj
      | strictInReg =>
        cases s₂ with
        | range lo hi _ =>
          cases lo with
          | zero =>
            cases hi with
            | zero =>
              simp only [ZSRKind.join] at hj; cases hj
              rcases ha with ⟨hr, off, hlt, rfl, rfl⟩
              exact ⟨hr, Or.inr ⟨off, Nat.le_of_lt hlt, rfl, rfl⟩⟩
            | succ _ => cases hj
          | succ _ => cases hj
        | _ => cases hj
      | room _ =>
        cases s₂ with
        | range lo hi _ =>
          cases lo with
          | zero =>
            cases hi with
            | zero =>
              simp only [ZSRKind.join] at hj; cases hj
              rcases ha with ⟨hr, off, hle, rfl, rfl⟩; exact ⟨hr, Or.inr ⟨off, by omega, rfl, rfl⟩⟩
            | succ _ => cases hj
          | succ _ => cases hj
        | _ => cases hj
      | tail _ _ =>
        cases s₂ with
        | range lo hi _ => cases lo <;> cases hi <;> cases hj
        | _ => cases hj
    | ptr r₂ bnd₂ =>
      simp only [ZSRKind.join] at hj
      split at hj
      · cases hj; exact ZSPtrBnd.join_sound_left ha
      · cases hj
    | hdr r₂ lo₂ _ _ =>
      simp only [ZSRKind.join] at hj
      split at hj
      · cases hj; exact ZSPtrBnd.join_sound_left ha
      · cases hj
    | optPtr r₂ =>
      cases bnd₁ with
      | unbnd | tail _ _ => cases hj
      | bnd _ =>
        simp only [ZSRKind.join] at hj; split at hj
        · next heq =>
          obtain rfl := beq_iff_eq.mp heq; cases hj
          rcases ha with ⟨hr, off, _, hhi, rfl, rfl⟩; exact ⟨hr, Or.inr ⟨off, hhi, rfl, rfl⟩⟩
        · cases hj
      | strictInReg =>
        simp only [ZSRKind.join] at hj; split at hj
        · next heq =>
          obtain rfl := beq_iff_eq.mp heq; cases hj
          rcases ha with ⟨hr, off, hlt, rfl, rfl⟩
          exact ⟨hr, Or.inr ⟨off, Nat.le_of_lt hlt, rfl, rfl⟩⟩
        · cases hj
      | room _ =>
        simp only [ZSRKind.join] at hj; split at hj
        · next heq =>
          obtain rfl := beq_iff_eq.mp heq; cases hj
          rcases ha with ⟨hr, off, hle, rfl, rfl⟩; exact ⟨hr, Or.inr ⟨off, by omega, rfl, rfl⟩⟩
        · cases hj
    | optPtrOff r₂ =>
      simp only [ZSRKind.join] at hj; split at hj
      · next heq =>
        obtain rfl := beq_iff_eq.mp heq; cases hj
        have hjb : bnd₁.join .unbnd = .unbnd := by cases bnd₁ <;> rfl
        have hu : ZSPtrBndRel cfg ρ₁ ρ₂ r₁ .unbnd a₁ a₂ :=
          hjb ▸ ZSPtrBnd.join_sound_left (b₂ := .unbnd) ha
        exact ⟨hu.1, Or.inr hu.2⟩
      · cases hj
    | optHdr _ _ | shiftedBase _ _ | wrapLimit _ => cases hj
  | hdr r₁ lo₁ hi₁ s₁ =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl ha
    cases k₂ with
    | scal s₂ =>
      cases s₂ with
      | range lo hi _ =>
        cases lo with
        | zero =>
          cases hi with
          | zero =>
            simp only [ZSRKind.join] at hj
            rcases ha with ⟨hr, off, hlo, hhi, _, hsz, rfl, rfl⟩
            by_cases heq1 : lo₁ = hi₁
            · simp only [heq1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hj
              subst hj; have ho : off = hi₁ := by omega
              subst ho; exact ⟨hr, Or.inr ⟨hsz, rfl, rfl⟩⟩
            · simp only [beq_false_of_ne heq1, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hj
              subst hj; exact ⟨hr, Or.inr ⟨off, hsz, rfl, rfl⟩⟩
          | succ _ => cases hj
        | succ _ => cases hj
      | _ => cases hj
    | ptr r₂ bnd₂ =>
      simp only [ZSRKind.join] at hj; split at hj
      · cases hj; rcases ha with ⟨hr, off, hlo, _, _, hsz, rfl, rfl⟩
        exact ZSPtrBnd.join_sound_left (b₁ := .bnd lo₁) ⟨hr, off, hlo, hsz, rfl, rfl⟩
      · cases hj
    | hdr r₂ lo₂ hi₂ s₂ =>
      simp only [ZSRKind.join] at hj; split at hj
      · cases hj; rcases ha with ⟨hr, off, hlo, hhi, hd, hsz, rfl, rfl⟩
        refine ⟨hr, off, by omega, by omega, ?_, hsz, rfl, rfl⟩
        by_cases hle : lo₁ ≤ lo₂
        · simp only [hle, ↓reduceIte, Nat.min_eq_left hle]
          exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hd)
        · simp only [hle, ↓reduceIte, Nat.min_eq_right (show lo₂ ≤ lo₁ by omega)]
          rw [show off - lo₂ = (off - lo₁) + (lo₁ - lo₂) by omega]
          exact Nat.dvd_add
            (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hd))
            (Nat.gcd_dvd_right _ _)
      · cases hj
    | optPtr r₂ =>
      simp only [ZSRKind.join] at hj; split at hj
      · next heq =>
        obtain rfl := beq_iff_eq.mp heq; cases hj
        rcases ha with ⟨hr, off, _, _, _, hsz, rfl, rfl⟩
        exact ⟨hr, Or.inr ⟨off, hsz, rfl, rfl⟩⟩
      · cases hj
    | optHdr r₂ o₂ =>
      simp only [ZSRKind.join] at hj; split at hj
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨hr_eq, hlo_eq⟩, hhi_eq⟩
        subst hr_eq; subst hlo_eq; subst hhi_eq; cases hj
        rcases ha with ⟨hr, off, h1, h2, _, hsz, rfl, rfl⟩
        have ho : off = hi₁ := by omega
        subst ho; exact ⟨hr, Or.inr ⟨hsz, rfl, rfl⟩⟩
      · cases hj
    | optPtrOff r₂ =>
      simp only [ZSRKind.join] at hj; split at hj
      · next heq =>
        obtain rfl := beq_iff_eq.mp heq; cases hj
        rcases ha with ⟨hr, off, _, _, _, _, rfl, rfl⟩
        exact ⟨hr, Or.inr base_add_delta_eq_zs⟩
      · cases hj
    | shiftedBase _ _ | wrapLimit _ => cases hj
  | optPtr r₁ =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl ha
    cases k₂ with
    | scal s₂ =>
      cases s₂ with
      | range lo hi _ =>
        cases lo with
        | zero =>
          cases hi with
          | zero => simp only [ZSRKind.join] at hj; cases hj; exact ha
          | succ _ => cases hj
        | succ _ => cases hj
      | _ => cases hj
    | ptr r₂ bnd₂ =>
      cases bnd₂ with
      | unbnd | tail _ _ => cases hj
      | bnd _ | strictInReg | room _ =>
        simp only [ZSRKind.join] at hj; split at hj
        · cases hj; exact ha
        · cases hj
    | hdr r₂ _ _ _ | optPtr r₂ =>
      simp only [ZSRKind.join] at hj; split at hj
      · cases hj; exact ha
      · cases hj
    | optPtrOff r₂ =>
      simp only [ZSRKind.join] at hj; split at hj
      · next heq =>
        obtain rfl := beq_iff_eq.mp heq; cases hj
        rcases ha with ⟨hr, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr base_add_delta_eq_zs⟩
      · cases hj
    | optHdr _ _ | shiftedBase _ _ | wrapLimit _ => cases hj
  | optHdr r₁ o₁ =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl ha
    cases k₂ with
    | scal s₂ =>
      cases s₂ with
      | range lo hi _ =>
        cases lo with
        | zero =>
          cases hi with
          | zero => simp only [ZSRKind.join] at hj; cases hj; exact ha
          | succ _ => cases hj
        | succ _ => cases hj
      | _ => cases hj
    | hdr r₂ _ _ _ | optHdr r₂ _ =>
      simp only [ZSRKind.join] at hj; split at hj
      · cases hj; exact ha
      · cases hj
    | optPtrOff r₂ =>
      simp only [ZSRKind.join] at hj; split at hj
      · next heq =>
        obtain rfl := beq_iff_eq.mp heq; cases hj
        rcases ha with ⟨hr, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr base_add_delta_eq_zs⟩
      · cases hj
    | ptr _ _ | optPtr _ | shiftedBase _ _ | wrapLimit _ => cases hj
  | optPtrOff r₁ =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl ha
    cases k₂ with
    | scal _ => simp only [ZSRKind.join] at hj; cases hj; exact ha
    | ptr _ _ | hdr _ _ _ _ | optPtr _ | optHdr _ _ | optPtrOff _ =>
      simp only [ZSRKind.join] at hj; split at hj
      · cases hj; exact ha
      · cases hj
    | shiftedBase _ _ | wrapLimit _ => cases hj
  | shiftedBase r₁ h₁ =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl ha
    cases k₂ with
    | shiftedBase _ _ =>
      simp only [ZSRKind.join] at hj; split at hj
      · cases hj; exact ha
      · cases hj
    | _ => cases hj
  | wrapLimit r₁ =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl ha
    cases k₂ with
    | wrapLimit _ =>
      simp only [ZSRKind.join] at hj; split at hj
      · cases hj; exact ha
      · cases hj
    | _ => cases hj

theorem ZSRKind.join_comm (a b : ZSRKind) : a.join b = b.join a := by
  have hbeq : ∀ {x y : Nat} {α : Type} {v1 v2 : α}, (x = y → v1 = v2) →
      (if x == y then some v1 else none) = (if y == x then some v2 else none) := by
    intro x y _ _ _ hv; by_cases h : x = y
    · subst h; simp [hv rfl]
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  cases a <;> cases b <;> try rfl
  · simp only [ZSRKind.join, ZSScalInfo.join_comm]
  · next s _ bnd =>
    cases bnd <;> cases s <;> try rfl
    all_goals (next lo hi _ => cases lo <;> cases hi <;> rfl)
  · next s _ _ _ _ =>
    cases s <;> try rfl
    next lo hi _ => cases lo <;> cases hi <;> rfl
  · next s _ =>
    cases s <;> try rfl
    next lo hi _ => cases lo <;> cases hi <;> rfl
  · next s _ _ =>
    cases s <;> try rfl
    next lo hi _ => cases lo <;> cases hi <;> rfl
  · next _ bnd s =>
    cases bnd <;> cases s <;> try rfl
    all_goals (next lo hi _ => cases lo <;> cases hi <;> rfl)
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rw [ZSPtrBnd.join_comm]
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rw [ZSPtrBnd.join_comm]
  · next _ b1 _ =>
    cases b1 <;> (simp only [ZSRKind.join]; try rfl)
    all_goals exact hbeq fun h => by subst h; rfl
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rfl
  · next _ _ _ _ s =>
    cases s <;> try rfl
    next lo hi _ => cases lo <;> cases hi <;> rfl
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rw [ZSPtrBnd.join_comm]
  · next r1 lo1 hi1 s1 r2 lo2 hi2 s2 =>
    simp only [ZSRKind.join]; refine hbeq fun h => by
      subst h; refine congrArg (ZSRKind.hdr r1 · _ _) (Nat.min_comm _ _) ▸ ?_
      rw [Nat.max_comm hi1 hi2, Nat.gcd_comm s1 s2]; congr 2
      by_cases h1 : lo1 ≤ lo2 <;> by_cases h2 : lo2 ≤ lo1
      · have he : lo1 = lo2 := Nat.le_antisymm h1 h2; simp [he]
      · simp [h1, h2]
      · simp [h1, h2]
      · omega
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rfl
  · next r1 lo1 hi1 _ r2 o2 =>
    simp only [ZSRKind.join]; by_cases h : r1 = r2
    · subst h; by_cases h1 : lo1 = o2 <;> by_cases h2 : hi1 = o2 <;> simp [h1, h2]
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rfl
  · next _ s =>
    cases s <;> try rfl
    next lo hi _ => cases lo <;> cases hi <;> rfl
  · next _ _ b2 =>
    cases b2 <;> (simp only [ZSRKind.join]; try rfl)
    all_goals exact hbeq fun h => by subst h; rfl
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rfl
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rfl
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rfl
  · next _ _ s =>
    cases s <;> try rfl
    next lo hi _ => cases lo <;> cases hi <;> rfl
  · next r1 o1 r2 lo2 hi2 _ =>
    simp only [ZSRKind.join]; by_cases h : r1 = r2
    · subst h; by_cases h1 : lo2 = o1 <;> by_cases h2 : hi2 = o1 <;> simp [h1, h2]
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  · next r1 o1 r2 o2 =>
    simp only [ZSRKind.join]; by_cases h1 : r1 = r2
    · subst h1; by_cases h2 : o1 = o2
      · subst h2; simp
      · simp [beq_false_of_ne h2, beq_false_of_ne (Ne.symm h2)]
    · simp [beq_false_of_ne h1, beq_false_of_ne (Ne.symm h1)]
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rfl
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rfl
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rfl
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rfl
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rfl
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rfl
  · next r1 h1 r2 h2 =>
    simp only [ZSRKind.join]; by_cases hr : r1 = r2
    · subst hr; by_cases hh : h1 = h2
      · subst hh; simp
      · simp [beq_false_of_ne hh, beq_false_of_ne (Ne.symm hh)]
    · simp [beq_false_of_ne hr, beq_false_of_ne (Ne.symm hr)]
  · simp only [ZSRKind.join]; exact hbeq fun h => by subst h; rfl

theorem ZSRKind.join_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {k₁ k₂ k : ZSRKind} (hj : k₁.join k₂ = some k) {t : Ty}
    {a₁ a₂ b₁ b₂ : Val t}
    (ha : ZSValRel cfg ρ₁ ρ₂ k₁ t a₁ a₂) (hb : ZSValRel cfg ρ₁ ρ₂ k₂ t b₁ b₂) :
    ZSValRel cfg ρ₁ ρ₂ k t a₁ a₂ ∧ ZSValRel cfg ρ₁ ρ₂ k t b₁ b₂ :=
  ⟨zsValRel_join_half hj ha hb, zsValRel_join_half (ZSRKind.join_comm k₁ k₂ ▸ hj) hb ha⟩

/-! ## 5. SSA Environment Invariant (`ZSEnvRel`) & Branch Refinement Soundness -/

/-- Semantic validity of a `ZSBranchRef` against runtime stacks `(vs₁, vs₂)`. -/
@[expose] def ZSBranchRefHolds (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) (nv : Nat)
    (vs₁ vs₂ : List ((t : Ty) × Val t)) : ZSBranchRef → Prop
  | .scalLe l hi =>
      l < nv ∧ ∀ {t : Ty} {v₁ v₂ : Val t},
        listGet? vs₁ (nv - 1 - l) = some ⟨t, v₁⟩ →
        listGet? vs₂ (nv - 1 - l) = some ⟨t, v₂⟩ →
        match t, v₁ with | .bits _, bv => bv.toNat ≤ hi | _, _ => True
  | .scalGe l lo =>
      l < nv ∧ ∀ {t : Ty} {v₁ v₂ : Val t},
        listGet? vs₁ (nv - 1 - l) = some ⟨t, v₁⟩ →
        listGet? vs₂ (nv - 1 - l) = some ⟨t, v₂⟩ →
        match t, v₁ with | .bits _, bv => lo ≤ bv.toNat | _, _ => True
  | .scalLeShiftedCap l r h =>
      l < nv ∧ ∀ {v₁ v₂ : BitVec 64},
        listGet? vs₁ (nv - 1 - l) = some ⟨i64, v₁⟩ →
        listGet? vs₂ (nv - 1 - l) = some ⟨i64, v₂⟩ →
        r < cfg.numRegions ∧ v₁.toNat ≤ h + ρ₁.size r
  | .ptrNonNull l _ =>
      l < nv ∧ ∀ {v₁ v₂ : BitVec 64},
        listGet? vs₁ (nv - 1 - l) = some ⟨i64, v₁⟩ →
        listGet? vs₂ (nv - 1 - l) = some ⟨i64, v₂⟩ → v₁ ≠ 0#64
  | .hdrNonNull l _ _ =>
      l < nv ∧ ∀ {v₁ v₂ : BitVec 64},
        listGet? vs₁ (nv - 1 - l) = some ⟨i64, v₁⟩ →
        listGet? vs₂ (nv - 1 - l) = some ⟨i64, v₂⟩ → v₁ ≠ 0#64
  | .ptrStrictInReg l r =>
      l < nv ∧ ∀ {v₁ v₂ : BitVec 64},
        listGet? vs₁ (nv - 1 - l) = some ⟨i64, v₁⟩ →
        listGet? vs₂ (nv - 1 - l) = some ⟨i64, v₂⟩ →
        ∃ off < ρ₁.size r,
          v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off
  | .ptrGeLo l r lo =>
      l < nv ∧ ∀ {v₁ v₂ : BitVec 64},
        listGet? vs₁ (nv - 1 - l) = some ⟨i64, v₁⟩ →
        listGet? vs₂ (nv - 1 - l) = some ⟨i64, v₂⟩ →
        ∃ off, lo ≤ off ∧ off ≤ ρ₁.size r ∧
          v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off
  | .ptrLePeer l peer =>
      l < nv ∧ peer < nv ∧ ∀ {v₁ v₂ p₁ p₂ : BitVec 64},
        listGet? vs₁ (nv - 1 - l) = some ⟨i64, v₁⟩ →
        listGet? vs₂ (nv - 1 - l) = some ⟨i64, v₂⟩ →
        listGet? vs₁ (nv - 1 - peer) = some ⟨i64, p₁⟩ →
        listGet? vs₂ (nv - 1 - peer) = some ⟨i64, p₂⟩ →
        v₁.toNat ≤ p₁.toNat
  | .ptrRoom l r k =>
      l < nv ∧ ∀ {v₁ v₂ : BitVec 64},
        listGet? vs₁ (nv - 1 - l) = some ⟨i64, v₁⟩ →
        listGet? vs₂ (nv - 1 - l) = some ⟨i64, v₂⟩ →
        ∃ off, off + k ≤ ρ₁.size r ∧
          v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off

/-- Semantic invariant linking `ZSVarInfo` to concrete runtime values `(v₁, v₂)` at level `l`. -/
@[expose] def ZSVarInfoHolds (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) (nv : Nat)
    (vs₁ vs₂ : List ((t : Ty) × Val t)) (vi : ZSVarInfo) {t : Ty} (v₁ v₂ : Val t) : Prop :=
  ZSValRel cfg ρ₁ ρ₂ vi.kind t v₁ v₂ ∧
  (∀ (hbool : t = .bool),
    ((cast (congrArg Val hbool) v₁) = true →
      ∀ ref ∈ vi.trueRefs, ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
    ((cast (congrArg Val hbool) v₁) = false →
      ∀ ref ∈ vi.falseRefs, ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
    (∀ b, vi.knownBool = some b → cast (congrArg Val hbool) v₁ = b)) ∧
  (∀ (hi64 : t = i64),
    (∀ peer ∈ vi.lePeers, peer < nv ∧
      ∀ p₁ p₂ : BitVec 64,
        listGet? vs₁ (nv - 1 - peer) = some ⟨i64, p₁⟩ →
        listGet? vs₂ (nv - 1 - peer) = some ⟨i64, p₂⟩ →
        (cast (congrArg Val hi64) v₁).toNat ≤ p₁.toNat) ∧
    (∀ r lp, vi.diffOf? = some (r, lp) → lp < nv ∧
      ∀ p₁ p₂ : BitVec 64,
        listGet? vs₁ (nv - 1 - lp) = some ⟨i64, p₁⟩ →
        listGet? vs₂ (nv - 1 - lp) = some ⟨i64, p₂⟩ →
        ∃ off, off + (cast (congrArg Val hi64) v₁).toNat ≤ ρ₁.size r ∧
          p₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ p₂ = ρ₂.base r + BitVec.ofNat 64 off))

/-- Runtime SSA stack invariant matching `env : Trie ZSVarInfo` against `(vs₁, vs₂)`. -/
structure ZSEnvRel (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) (nv : Nat) (env : Trie ZSVarInfo)
    (vs₁ vs₂ : List ((t : Ty) × Val t)) : Prop where
  len₁ : vs₁.length = nv
  len₂ : vs₂.length = nv
  entries : ∀ (l : Nat) (vi : ZSVarInfo),
    l < nv → env.find? l = some vi →
    ∃ (t : Ty) (v₁ v₂ : Val t),
      listGet? vs₁ (nv - 1 - l) = some ⟨t, v₁⟩ ∧
      listGet? vs₂ (nv - 1 - l) = some ⟨t, v₂⟩ ∧
      ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ vi v₁ v₂

theorem ZSEnvRel.empty {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} :
    ZSEnvRel cfg ρ₁ ρ₂ 0 .empty [] [] :=
  ⟨rfl, rfl, fun _ _ h _ => nomatch h⟩

private theorem listGet?_cons_idx {α : Type _} (x : α) (xs : List α) {nv l : Nat} (hl : l < nv) :
    listGet? (x :: xs) (nv + 1 - 1 - l) = listGet? xs (nv - 1 - l) := by
  have heq : nv + 1 - 1 - l = (nv - 1 - l) + 1 := by omega
  rw [heq]; rfl

theorem ZSBranchRefHolds.push {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} {t : Ty} (v₁ v₂ : Val t)
    {ref : ZSBranchRef} (h : ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) :
    ZSBranchRefHolds cfg ρ₁ ρ₂ (nv + 1) (⟨t, v₁⟩ :: vs₁) (⟨t, v₂⟩ :: vs₂) ref := by
  cases ref with
  | ptrLePeer l peer =>
    rcases h with ⟨hl, hp, hf⟩
    refine ⟨by omega, by omega, fun h1 h2 hp1 hp2 => ?_⟩
    rw [listGet?_cons_idx _ _ hl] at h1 h2
    rw [listGet?_cons_idx _ _ hp] at hp1 hp2
    exact hf h1 h2 hp1 hp2
  | scalLe _ _ | scalGe _ _ | scalLeShiftedCap _ _ _
  | ptrNonNull _ _ | hdrNonNull _ _ _ | ptrStrictInReg _ _ | ptrGeLo _ _ _ | ptrRoom _ _ _ =>
    rcases h with ⟨hl, hf⟩
    refine ⟨by omega, fun h1 h2 => ?_⟩
    rw [listGet?_cons_idx _ _ hl] at h1 h2
    exact hf h1 h2

theorem ZSVarInfoHolds.push {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} {tu : Ty} (u₁ u₂ : Val tu)
    {vi : ZSVarInfo} {t : Ty} {v₁ v₂ : Val t}
    (h : ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ vi v₁ v₂) :
    ZSVarInfoHolds cfg ρ₁ ρ₂ (nv + 1) (⟨tu, u₁⟩ :: vs₁) (⟨tu, u₂⟩ :: vs₂) vi v₁ v₂ := by
  rcases h with ⟨hval, hbool, hi64⟩
  refine ⟨hval, fun hb => ?_, fun h64 => ?_⟩
  · obtain ⟨ht, hf, hk⟩ := hbool hb
    exact ⟨fun h1 ref href => (ht h1 ref href).push u₁ u₂,
           fun h0 ref href => (hf h0 ref href).push u₁ u₂, hk⟩
  · obtain ⟨hp, hd⟩ := hi64 h64
    refine ⟨fun peer hmem => ?_, fun r lp hdiff => ?_⟩
    · obtain ⟨hlt, hle⟩ := hp peer hmem
      refine ⟨by omega, fun p₁ p₂ h1 h2 => ?_⟩
      rw [listGet?_cons_idx _ _ hlt] at h1 h2; exact hle p₁ p₂ h1 h2
    · obtain ⟨hlt, hrm⟩ := hd r lp hdiff
      refine ⟨by omega, fun p₁ p₂ h1 h2 => ?_⟩
      rw [listGet?_cons_idx _ _ hlt] at h1 h2; exact hrm p₁ p₂ h1 h2

theorem ZSVarInfoHolds.ofKind {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} {k : ZSRKind} {t : Ty} {v₁ v₂ : Val t}
    (hv : ZSValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ (.ofKind k) v₁ v₂ := by
  refine ⟨hv, fun _ => ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
  · intro _ _ hx; simp [ZSVarInfo.ofKind] at hx
  · intro _ _ hx; simp [ZSVarInfo.ofKind] at hx
  · intro _ hc; simp [ZSVarInfo.ofKind] at hc
  · intro _ hx; simp [ZSVarInfo.ofKind] at hx
  · intro _ _ hc; simp [ZSVarInfo.ofKind] at hc

theorem ZSEnvRel.push_varInfo {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {vi : ZSVarInfo} {t : Ty} {v₁ v₂ : Val t}
    (hv : ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ vi v₁ v₂) :
    ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (env.insert nv vi) (⟨t, v₁⟩ :: vs₁) (⟨t, v₂⟩ :: vs₂) := by
  refine ⟨by simp [henv.len₁], by simp [henv.len₂], fun l vi' hl hfd => ?_⟩
  by_cases hln : l = nv
  · subst hln
    rw [Trie.find?_insert_self] at hfd; cases hfd
    have h0 : l + 1 - 1 - l = 0 := by omega
    rw [h0]
    exact ⟨t, v₁, v₂, rfl, rfl, hv.push v₁ v₂⟩
  · have hlt : l < nv := by omega
    rw [Trie.find?_insert_ne env vi hln] at hfd
    obtain ⟨t', a₁, a₂, h1, h2, ha⟩ := henv.entries l vi' hlt hfd
    rw [listGet?_cons_idx _ _ hlt, listGet?_cons_idx _ _ hlt]
    exact ⟨t', a₁, a₂, h1, h2, ha.push v₁ v₂⟩

theorem ZSEnvRel.push_ofKind {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {k : ZSRKind} {t : Ty} {v₁ v₂ : Val t}
    (hv : ZSValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    ZSEnvRel cfg ρ₁ ρ₂ (nv + 1) (env.insert nv (.ofKind k))
      (⟨t, v₁⟩ :: vs₁) (⟨t, v₂⟩ :: vs₂) :=
  henv.push_varInfo (.ofKind hv)

theorem ZSEnvRel.pushRKinds {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} :
    ∀ {ts : List Ty} {ks : List ZSRKind} {xs₁ xs₂ : Tup Val ts}
      {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)},
      ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      ZSTupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ →
      ZSEnvRel cfg ρ₁ ρ₂ (nv + ts.length) (zsInsertRKinds env nv ks)
        (pushTup xs₁ vs₁) (pushTup xs₂ vs₂)
  | [], [], (), (), _, _, _, _, henv, _ => henv
  | _ :: ts, _ :: _, (_, _), (_, _), nv, _, _, _, henv, ⟨hx, hxs⟩ => by
      have ih := ZSEnvRel.pushRKinds (henv.push_ofKind hx) hxs
      simpa only [pushTup, zsInsertRKinds, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using ih
  | [], _ :: _, _, _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, _, _, h => False.elim h

theorem ZSEnvRel.init {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {ts : List Ty} {ks : List ZSRKind} {xs₁ xs₂ : Tup Val ts}
    (h : ZSTupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂) :
    ZSEnvRel cfg ρ₁ ρ₂ ts.length (zsInsertRKinds .empty 0 ks)
      (pushTup xs₁ []) (pushTup xs₂ []) := by
  simpa only [Nat.zero_add] using ZSEnvRel.pushRKinds ZSEnvRel.empty h

theorem zs_refineKind_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) {nv : Nat}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} {l : Nat} {k : ZSRKind} {t : Ty} {v₁ v₂ : Val t}
    {ref : ZSBranchRef} (href : ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) (hl : ref.lvl = l)
    (h1 : listGet? vs₁ (nv - 1 - l) = some ⟨t, v₁⟩)
    (h2 : listGet? vs₂ (nv - 1 - l) = some ⟨t, v₂⟩)
    (hv : ZSValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    ZSValRel cfg ρ₁ ρ₂ (zsRefineKind k ref) t v₁ v₂ := by
  cases ref with
  | scalLe l' hi =>
    dsimp only [ZSBranchRef.lvl] at hl; subst hl
    have hb := href.2 h1 h2
    cases k with
    | scal s =>
      rcases hv with ⟨rfl, hs⟩
      cases s with
      | any =>
        cases t with
        | bits _ => exact ⟨rfl, Nat.zero_le _, hb, Nat.one_dvd _⟩
        | _ => exact ⟨rfl, trivial⟩
      | range lo hi' step =>
        dsimp only [zsRefineKind]
        split
        · next hle =>
          cases t with
          | bits _ =>
            rcases hs with ⟨h1', h2', h3'⟩
            refine ⟨rfl, h1', Nat.le_min.mpr ⟨h2', hb⟩, ?_⟩
            split
            · next heq =>
              have hmin : lo = min hi' hi := beq_iff_eq.mp heq
              have hv_eq : v₁.toNat = lo := by omega
              rw [hv_eq, Nat.sub_self]; exact Nat.dvd_refl 0
            · exact h3'
          | _ => exact ⟨rfl, trivial⟩
        · exact ⟨rfl, hs⟩
      | regCap _ _ | shiftedCap _ _ _ | baseCap _ _ | invBaseCap _ => exact ⟨rfl, hs⟩
    | _ => exact hv
  | scalGe l' lo =>
    dsimp only [ZSBranchRef.lvl] at hl; subst hl
    have hb := href.2 h1 h2
    cases k with
    | scal s =>
      rcases hv with ⟨rfl, hs⟩
      cases s with
      | regCap r lo' =>
        cases t with
        | bits n =>
          by_cases h64 : n = 64
          · subst h64; exact ⟨rfl, hs.1, Nat.max_le.mpr ⟨hs.2.1, hb⟩, hs.2.2⟩
          · exact ⟨rfl, by unfold ZSScalRel; simp [h64]⟩
        | _ => exact ⟨rfl, trivial⟩
      | shiftedCap r hh lo' =>
        cases t with
        | bits n =>
          by_cases h64 : n = 64
          · subst h64; exact ⟨rfl, hs.1, Nat.max_le.mpr ⟨hs.2.1, hb⟩, hs.2.2⟩
          · exact ⟨rfl, by unfold ZSScalRel; simp [h64]⟩
        | _ => exact ⟨rfl, trivial⟩
      | baseCap r lo' =>
        cases t with
        | bits n =>
          by_cases h64 : n = 64
          · subst h64; exact ⟨rfl, hs.1, Nat.max_le.mpr ⟨hs.2.1, hb⟩, hs.2.2.1, hs.2.2.2⟩
          · exact ⟨rfl, by unfold ZSScalRel; simp [h64]⟩
        | _ => exact ⟨rfl, trivial⟩
      | range lo' hi s =>
        dsimp only [zsRefineKind]
        split
        · next hle =>
          cases t with
          | bits _ =>
            rcases hs with ⟨h1', h2', h3'⟩
            refine ⟨rfl, Nat.max_le.mpr ⟨h1', hb⟩, h2', ?_⟩
            split
            · next heq =>
              have hm : max lo' lo = hi := beq_iff_eq.mp heq
              have hv_eq : v₁.toNat = max lo' lo := by omega
              rw [hv_eq, Nat.sub_self]; exact Nat.dvd_refl 0
            · split
              · next hle' => rw [Nat.max_eq_left hle']; exact h3'
              · exact Nat.one_dvd _
          | _ => exact ⟨rfl, trivial⟩
        · exact ⟨rfl, hs⟩
      | any | invBaseCap _ => exact ⟨rfl, hs⟩
    | _ => exact hv
  | scalLeShiftedCap l' r hh =>
    dsimp only [ZSBranchRef.lvl] at hl; subst hl
    cases k with
    | scal s =>
      rcases hv with ⟨rfl, hs⟩
      cases s with
      | range lo _ _ =>
        cases t with
        | bits n =>
          by_cases h64 : n = 64
          · subst h64
            have ⟨hr, hle⟩ := href.2 h1 h2
            exact ⟨rfl, hr, hs.1, hle⟩
          · exact ⟨rfl, by unfold ZSScalRel; simp [h64]⟩
        | _ => exact ⟨rfl, trivial⟩
      | any =>
        cases t with
        | bits n =>
          by_cases h64 : n = 64
          · subst h64
            have ⟨hr, hle⟩ := href.2 h1 h2
            exact ⟨rfl, hr, Nat.zero_le _, hle⟩
          · exact ⟨rfl, by unfold ZSScalRel; simp [h64]⟩
        | _ => exact ⟨rfl, trivial⟩
      | shiftedCap r' h' lo =>
        dsimp only [zsRefineKind]; split
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩
          exact ⟨rfl, hs⟩
        · exact ⟨rfl, hs⟩
      | regCap _ _ | baseCap _ _ | invBaseCap _ => exact ⟨rfl, hs⟩
    | _ => exact hv
  | ptrNonNull l' r =>
    dsimp only [ZSBranchRef.lvl] at hl; subst hl
    cases k with
    | optPtr r' =>
      dsimp only [zsRefineKind]; split
      · next heq =>
        obtain rfl := beq_iff_eq.mp heq
        obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl hv
        have hnz := href.2 h1 h2
        rcases hv with ⟨hr, ⟨h0, _⟩ | ⟨off, hle, rfl, rfl⟩⟩
        · exact absurd h0 hnz
        · exact ⟨hr, off, Nat.zero_le _, hle, rfl, rfl⟩
      · exact hv
    | _ => exact hv
  | hdrNonNull l' r off =>
    dsimp only [ZSBranchRef.lvl] at hl; subst hl
    cases k with
    | optHdr r' off' =>
      dsimp only [zsRefineKind]; split
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩
        obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl hv
        have hnz := href.2 h1 h2
        rcases hv with ⟨hr, ⟨h0, _⟩ | ⟨hle, rfl, rfl⟩⟩
        · exact absurd h0 hnz
        · exact ⟨hr, off, Nat.le_refl _, Nat.le_refl _,
            by rw [Nat.sub_self]; exact Nat.dvd_refl 0, hle, rfl, rfl⟩
      · exact hv
    | _ => exact hv
  | ptrStrictInReg l' r =>
    dsimp only [ZSBranchRef.lvl] at hl; subst hl
    cases k with
    | ptr r' bnd =>
      dsimp only [zsRefineKind]; split
      · next heq =>
        obtain rfl := beq_iff_eq.mp heq
        obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl hv
        have hr : r < cfg.numRegions := zsValRel_region_lt hv
        exact ⟨hr, href.2 h1 h2⟩
      · exact hv
    | _ => exact hv
  | ptrGeLo l' r lo =>
    dsimp only [ZSBranchRef.lvl] at hl; subst hl
    cases k with
    | ptr r' bnd =>
      cases bnd with
      | bnd lo' =>
        dsimp only [zsRefineKind]; split
        · next heq =>
          obtain rfl := beq_iff_eq.mp heq
          obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl hv
          rcases hv with ⟨hr, o1, hlo1, hhi1, rfl, rfl⟩
          obtain ⟨o2, hlo2, hhi2, heq1, _⟩ := href.2 h1 h2
          have ho : o1 = o2 := hV₁.add_ofNat_inj hr hhi1 hhi2 heq1
          subst ho
          exact ⟨hr, o1, Nat.max_le.mpr ⟨hlo1, hlo2⟩, hhi1, rfl, rfl⟩
        · exact hv
      | _ => exact hv
    | _ => exact hv
  | ptrLePeer _ _ => exact hv
  | ptrRoom l' r k' =>
    dsimp only [ZSBranchRef.lvl] at hl; subst hl
    cases k with
    | ptr r' bnd =>
      cases bnd with
      | bnd _ | strictInReg =>
        dsimp only [zsRefineKind]; split
        · next heq =>
          obtain rfl := beq_iff_eq.mp heq
          obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl hv
          exact ⟨zsValRel_region_lt hv, href.2 h1 h2⟩
        · exact hv
      | room m =>
        dsimp only [zsRefineKind]; split
        · next heq =>
          obtain rfl := beq_iff_eq.mp heq
          obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl hv
          by_cases hmk : m ≤ k'
          · rw [Nat.max_eq_right hmk]; exact ⟨zsValRel_region_lt hv, href.2 h1 h2⟩
          · rw [Nat.max_eq_left (by omega)]; exact hv
        · exact hv
      | _ => exact hv
    | _ => exact hv

theorem ZSEnvRel.applyBranchRef {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) {nv : Nat} {env : Trie ZSVarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {ref : ZSBranchRef} (href : ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) :
    ZSEnvRel cfg ρ₁ ρ₂ nv (zsApplyBranchRef env ref) vs₁ vs₂ := by
  unfold zsApplyBranchRef
  dsimp only
  cases hfd : env.find? ref.lvl with
  | none => exact henv
  | some vi =>
    cases ref with
    | ptrLePeer l peer =>
      dsimp only [ZSBranchRef.lvl] at hfd ⊢
      refine ⟨henv.len₁, henv.len₂, fun l' vi' hl' hfd' => ?_⟩
      by_cases heq : l' = l
      · subst heq
        rw [Trie.find?_insert_self] at hfd'; cases hfd'
        obtain ⟨t, v₁, v₂, h1, h2, hv, hbool, hi64⟩ := henv.entries l' vi hl' hfd
        refine ⟨t, v₁, v₂, h1, h2, hv, hbool, fun h64 => ?_⟩
        subst h64
        obtain ⟨hp, hd⟩ := hi64 rfl
        refine ⟨fun p hp_mem => ?_, hd⟩
        rcases List.mem_cons.mp hp_mem with rfl | hp'
        · exact ⟨href.2.1, fun p₁ p₂ hp1 hp2 => href.2.2 h1 h2 hp1 hp2⟩
        · exact hp p hp'
      · rw [Trie.find?_insert_ne env _ heq] at hfd'
        exact henv.entries l' vi' hl' hfd'
    | scalLe l _ | scalGe l _ | scalLeShiftedCap l _ _
    | ptrNonNull l _ | hdrNonNull l _ _ | ptrStrictInReg l _ | ptrGeLo l _ _ | ptrRoom l _ _ =>
      dsimp only [ZSBranchRef.lvl] at hfd ⊢
      refine ⟨henv.len₁, henv.len₂, fun l' vi' hl' hfd' => ?_⟩
      by_cases heq : l' = l
      · subst heq
        rw [Trie.find?_insert_self] at hfd'; cases hfd'
        obtain ⟨t, v₁, v₂, h1, h2, hv, hbool, hi64⟩ := henv.entries l' vi hl' hfd
        exact ⟨t, v₁, v₂, h1, h2, zs_refineKind_sound hV₁ href rfl h1 h2 hv, hbool, hi64⟩
      · rw [Trie.find?_insert_ne env _ heq] at hfd'
        exact henv.entries l' vi' hl' hfd'

theorem ZSEnvRel.applyBranchRefs {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)} :
    ∀ (refs : List ZSBranchRef) (env : Trie ZSVarInfo),
      ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      (∀ ref ∈ refs, ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) →
      ZSEnvRel cfg ρ₁ ρ₂ nv (zsApplyBranchRefs env refs) vs₁ vs₂
  | [], _, henv, _ => henv
  | ref :: refs, env, henv, hall =>
      ZSEnvRel.applyBranchRefs hV₁ refs (zsApplyBranchRef env ref)
        (henv.applyBranchRef hV₁ (hall ref List.mem_cons_self))
        (fun r hr => hall r (List.mem_cons_of_mem _ hr))

end

#assert_std3 zsFnsRelocChecked_append
#assert_std3 zsFnsRelocChecked_take_drop
#assert_std3 ZSScalInfo.le_sound
#assert_std3 ZSPtrBnd.le_sound
#assert_std3 ZSValRel.le_sound
#assert_std3 ZSScalInfo.join_sound_left
#assert_std3 ZSScalInfo.join_comm
#assert_std3 ZSScalInfo.join_sound_right
#assert_std3 ZSPtrBnd.join_sound_left
#assert_std3 ZSPtrBnd.join_comm
#assert_std3 ZSPtrBnd.join_sound_right
#assert_std3 zsValRel_non_scal_i64
#assert_std3 ZSRKind.join_comm
#assert_std3 ZSRKind.join_sound
#assert_std3 ZSBranchRefHolds
#assert_std3 ZSVarInfoHolds
#assert_std3 ZSEnvRel
#assert_std3 ZSEnvRel.empty
#assert_std3 ZSBranchRefHolds.push
#assert_std3 ZSVarInfoHolds.push
#assert_std3 ZSVarInfoHolds.ofKind
#assert_std3 ZSEnvRel.push_varInfo
#assert_std3 ZSEnvRel.push_ofKind
#assert_std3 ZSEnvRel.pushRKinds
#assert_std3 ZSEnvRel.init
#assert_std3 zs_refineKind_sound
#assert_std3 ZSEnvRel.applyBranchRef
#assert_std3 ZSEnvRel.applyBranchRefs

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
