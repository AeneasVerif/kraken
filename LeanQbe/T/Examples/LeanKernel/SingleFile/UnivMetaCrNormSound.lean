/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Fundamental Theorem of `GlueModel` & 13-Rule `IsDefEqB` CR / Injectivity
(`SingleFile/UnivMetaCrNormSound`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Fundamental Theorem of `GlueModel` on
13-rule `IsDefEqB` + immediate Church-Rosser-free metatheory corollaries on `CtxWfB Γ`:

1. **Phase 1 (`gEval_sound_sem_isDefEqB`)**: pure semantic soundness on ANY `GEnvRel Γ ρ`
   (including uninhabited types via `gEffPt`!), proving `gEval ρ e1 = gEval ρ e2`,
   `GTypeSem ρ T`, `gEval ρ e1 ∈ gSpineCar ρ T`, and `GTypeSem` of `e1`/`e2` whenever in
   `gSortCar l`.
2. **Phase 2 (`gEval_sound_rel_isDefEqB`)**: Kripke syntactic gluing on `GSubRel Δ Γ σ ρ`, proving
   `gSpineSyn ρ T Δ σ`, `gSpineRel ρ T (gEval ρ e1) Δ (e1[σ])`, and
   `gSpineRel ρ T (gEval ρ e1) Δ (e2[σ])`.
3. **Identity Substitution (`gSubRel_id_of_ctxWfB`)**: constructs `GSubRel Γ Γ (idSub Γ) ρ0` from
   `CtxWfB Γ` via `gEffRefl` on `bvar0TmSyn`.
4. **Unconditional 13-Rule CR/Injectivity/Disjointness Corollaries on `CtxWfB Γ` (`0` CR!)**:
   - `isDefEqB_pi_inj_wf` (BOTH Π-domain `TyEqGen u1 Γ A1 A2` AND Π-codomain
     `TyEqGen w1 (A1 :: Γ) B1 B2`!),
   - `isDefEqB_sort_inj_wf` (`TyEqGen w Γ (.sort l1) (.sort l2) → l1.Equiv l2`),
   - `isDefEqB_pi_sort_disj_wf` (`¬ TyEqGen w Γ (.forallE A B) (.sort l)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCrNormSound leaked arch imports: {arch.toList}"

public section

section FundThmSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-! ## 1. Phase 1: Pure Semantic Soundness of `GlueModel` on 13-Rule `IsDefEqB` -/

private theorem gEval_notAllP_of_not_isGType {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) {ρ : List H.Val} {A B : VExpr} {u : VLevel}
    (hwu : u.WF U) (hBu : InBound (u.eval v))
    (hmemA : H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u))
    (hGPi : ¬ IsGType H bud env U v (gEval H bud env U v M ρ (.forallE A B))) :
    ∃ x0, H.mem x0 (gEffCar H bud env U v (gEval H bud env U v M ρ A)) ∧
      ¬ gEffIsProp H bud env U v (gEval H bud env U v M (x0 :: ρ) B) := by
  have hnotAllP : ¬ ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
      gEffIsProp H bud env U v (gEval H bud env U v M (x :: ρ) B) := fun hallP => by
    have hF0 : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        H.mem (gEval H bud env U v M (x :: ρ) B) (gSortCar H bud env U v .zero) := fun x hx => by
      obtain ⟨hGx, hPx⟩ := hallP x hx
      rcases hGx with ⟨lx, _, hGtx⟩ | ⟨lx, _, _, hEqx⟩
      · have hxz : lx.eval v = 0 := (hGtx.isProp_iff H bud env U v).mp hPx
        have h0 : lx.Equiv .zero := (vLevel_eval_eq_zero_iff_equiv_zero hvPos hGtx.1).mp hxz
        exact (mem_gSortCar_zero_iff H bud env U v rfl).mpr
          (hGtx.congr_lvl H bud env U v trivial h0)
      · rw [hEqx] at hPx; unfold gSort at hPx; dsimp only at hPx
        rw [gIsProp_gType] at hPx; cases hPx
    exact hGPi (Or.inl ⟨.imax u .zero, inBound_imax H hBu H.inBound_zero,
      (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu (w := .zero) trivial hBu
        H.inBound_zero hmemA hF0).1⟩)
  apply Classical.byContradiction; intro hn; apply hnotAllP
  intro x hx; apply Classical.byContradiction; intro hnp; exact hn ⟨x, hx, hnp⟩

/-- Phase 1 (Pure Semantic Soundness of `gEval` on 13-rule `IsDefEqB`):
for ANY `GEnvRel Γ ρ` (including uninhabited types via `gEffPt`!), every `IsDefEqB Γ e1 e2 T`
preserves semantic equality, `GTypeSem ρ T`, `gSpineCar ρ T` membership, and `GTypeSem` of
`e1`/`e2` whenever in `gSortCar l`. -/
theorem gEval_sound_sem_isDefEqB {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    ∀ {ρ : List H.Val}, GEnvRel H bud env U v M Γ ρ →
      gEval H bud env U v M ρ e1 = gEval H bud env U v M ρ e2 ∧
      GTypeSem H bud env U v M ρ T ∧
      H.mem (gEval H bud env U v M ρ e1) (gSpineCar H bud env U v M ρ T) ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H bud env U v M ρ e1) (gSortCar H bud env U v l) →
        GTypeSem H bud env U v M ρ e1 ∧ GTypeSem H bud env U v M ρ e2) := by
  induction h with
  | @bvar Γ0 i A hl =>
    intro ρ hG
    obtain ⟨⟨u, _, hBu, hAu⟩, hGT, hx⟩ := hG.lookup H bud env U v hl
    have hGis := isGType_of_mem_gSortCar H bud env U v hBu hAu
    rw [← gSpineCar_of_isGType H bud env U v M hGis] at hx
    exact ⟨rfl, hGT, hx, fun l hwl hBl hmem => ⟨⟨l, hwl, hBl, hmem⟩, ⟨l, hwl, hBl, hmem⟩⟩⟩
  | symm _ ih =>
    intro ρ hG
    obtain ⟨heq, hGT, hmem, hTy⟩ := ih hG
    exact ⟨heq.symm, hGT, heq ▸ hmem,
      fun l hwl hBl hM1 => (hTy l hwl hBl (heq.symm ▸ hM1)).symm⟩
  | trans _ _ ih1 ih2 =>
    intro ρ hG
    obtain ⟨heq1, hGT, hmem1, hTy1⟩ := ih1 hG
    obtain ⟨heq2, _, _, hTy2⟩ := ih2 hG
    exact ⟨heq1.trans heq2, hGT, hmem1, fun l hwl hBl hM1 =>
      ⟨(hTy1 l hwl hBl hM1).1, (hTy2 l hwl hBl (heq1 ▸ hM1)).2⟩⟩
  | @sortDF Γ0 l1 l2 hw1 hw2 heq hBs =>
    intro ρ _
    have hBl1 : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBs
    have hBl2 : InBound (l2.eval v) := heq v ▸ hBl1
    refine ⟨gSort_congr_lvl H bud env U v hw1 hw2 heq hBl1, ⟨hw1, hBs⟩, ?_, fun _ _ _ _ =>
      ⟨⟨hw1, hBl1⟩, ⟨hw2, hBl2⟩⟩⟩
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v (l := .succ l1) hw1 hBs]
    exact (isGTypeAt_gSort H bud env U v hcl hvPos hw1 hBs).2
  | @constDF Γ0 c ci ls1 ls2 hc hl1 hl2 hwf1 hwf2 hleq hok =>
    intro ρ _
    obtain ⟨⟨u, _, hBu, hTu⟩, hGT, hmem, _, _⟩ := hM.const_ok hc hl1 hwf1 hok
    have hclT : (ci.type.instL ls1).ClosedN 0 := VExpr.closedN_instL (hcl.1 c ci hc).2
    have hEqEv := gEval_closed0 H bud env U v M hclT ρ
    have hGT' := (gTypeSem_closedN H bud env U v M (pre := []) (suf := ρ) hclT).mpr hGT
    have hGis : IsGType H bud env U v (gEval H bud env U v M ρ (ci.type.instL ls1)) := by
      rw [hEqEv]; exact isGType_of_mem_gSortCar H bud env U v hBu hTu
    have hmem' : H.mem (M c ls1) (gSpineCar H bud env U v M ρ (ci.type.instL ls1)) := by
      rw [gSpineCar_of_isGType H bud env U v M hGis, hEqEv]; exact hmem
    have hMc := hM.const_congr hc hl1 hl2 hwf1 hwf2 hleq hok
    exact ⟨hMc, hGT', hmem', fun l hwl hBl hM1 =>
      ⟨⟨l, hwl, hBl, hM1⟩, ⟨l, hwl, hBl, by simpa [gEval, ← hMc] using hM1⟩⟩⟩
  | @appDF Γ0 f1 f2 a1 a2 A B hf ha ihf iha =>
    intro ρ hG
    obtain ⟨heqf, hGTf, hmemf, _⟩ := ihf hG
    obtain ⟨heqa, _, hmema, hTya⟩ := iha hG
    obtain ⟨uA, hwuA, hBuA, hAu, hB⟩ := hGTf
    have hGA := isGType_of_mem_gSortCar H bud env U v hBuA hAu
    rw [gSpineCar_of_isGType H bud env U v M hGA] at hmema
    have haGT : (∃ l, l.WF U ∧ InBound (l.eval v) ∧
        H.mem (gEval H bud env U v M ρ a1) (gSortCar H bud env U v l)) →
        GTypeSem H bud env U v M ρ a1 := fun ⟨l, hwl, hBl, hmeml⟩ => (hTya l hwl hBl hmeml).1
    have hGTinst := gTypeSem_inst_mp H bud env U v M (pre := []) haGT B (hB _ hmema)
    have hAppMem : H.mem (gApp H (gEval H bud env U v M ρ f1) (gEval H bud env U v M ρ a1))
        (gSpineCar H bud env U v M ρ (B.inst a1 0)) := by
      have hInstC := gSpineCar_inst H bud env U v M a1 B [] ρ (hB _ hmema)
      simp only [List.nil_append, List.length_nil] at hInstC; rw [hInstC]
      by_cases hGPi : IsGType H bud env U v (gEval H bud env U v M ρ (.forallE A B))
      · rw [gSpineCar_of_isGType H bud env U v M hGPi] at hmemf
        obtain ⟨_, w, _, hww, _, hBw, _, hF⟩ :=
          gTypeSem_forallE_of_isGType H bud env U v M hcl hvPos ⟨uA, hwuA, hBuA, hAu, hB⟩ hGPi
        have hGB := isGType_of_mem_gSortCar H bud env U v hBw (hF _ hmema)
        rw [gSpineCar_of_isGType H bud env U v M hGB]
        exact gApp_mem_gPi H bud env U v hcl hvPos hwuA hww hBuA hBw hAu hF hmemf hmema
      · simp only [gSpineCar] at hmemf; rw [ite_eq_right hGPi] at hmemf
        have hfne : gEval H bud env U v M ρ f1 ≠ H.empty := fun h0 => by
          rw [h0] at hmemf
          exact not_mem_empty_gSpineCar_of_not_isGType H bud env U v M hcl hvPos
            (T := .forallE A B) ⟨uA, hwuA, hBuA, hAu, hB⟩ hGPi
            (by simp only [gSpineCar]; rw [ite_eq_right hGPi]; exact hmemf)
        unfold gApp; rw [ite_eq_right hfne]; exact (H.mem_rawPi.mp hmemf).2 _ hmema
    have heqApp : gEval H bud env U v M ρ (.app f1 a1) =
        gEval H bud env U v M ρ (.app f2 a2) := by simp only [gEval, heqf, heqa]
    exact ⟨heqApp, hGTinst, hAppMem, fun l hwl hBl hM1 =>
      ⟨⟨l, hwl, hBl, hM1⟩, ⟨l, hwl, hBl, heqApp ▸ hM1⟩⟩⟩
  | @lamDF Γ0 A1 A2 b1 b2 B u hBu hA hb ihA ihb =>
    intro ρ hG
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hG.ctxLevelWF hA
    obtain ⟨heqA, _, hmemA, hTyA⟩ := ihA hG
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemA
    have hGA1 := (hTyA u hwu hBu hmemA).1
    have hclA1 := (isDefEqB_closedN hcl hA).1
    have hlwA1 := (isDefEqB_levelWF hcl hA).1
    have hBody : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) →
        gEval H bud env U v M (x :: ρ) b1 = gEval H bud env U v M (x :: ρ) b2 ∧
        GTypeSem H bud env U v M (x :: ρ) B ∧
        H.mem (gEval H bud env U v M (x :: ρ) b1) (gSpineCar H bud env U v M (x :: ρ) B) :=
      fun x hx => by
        obtain ⟨h1, h2, h3, _⟩ := ihb (.cons hG hclA1 hlwA1 hwu hBu hmemA hGA1 hx)
        exact ⟨h1, h2, h3⟩
    have hGTpi : GTypeSem H bud env U v M ρ (.forallE A1 B) :=
      ⟨u, hwu, hBu, hmemA, fun x hx => (hBody x hx).2.1⟩
    have hEqLam : gEval H bud env U v M ρ (.lam A1 b1) =
        gEval H bud env U v M ρ (.lam A2 b2) := by
      simp only [gEval, ← heqA]
      exact gLam_congr H bud env U v fun x hx => (hBody x hx).1
    have hMemLam : H.mem (gEval H bud env U v M ρ (.lam A1 b1))
        (gSpineCar H bud env U v M ρ (.forallE A1 B)) := by
      by_cases hGPi : IsGType H bud env U v (gEval H bud env U v M ρ (.forallE A1 B))
      · rw [gSpineCar_of_isGType H bud env U v M hGPi]
        obtain ⟨_, w, _, hww, _, hBw, _, hF⟩ :=
          gTypeSem_forallE_of_isGType H bud env U v M hcl hvPos hGTpi hGPi
        exact gLam_mem_gPi H bud env U v hcl hvPos hwu hww hBu hBw hmemA hF fun x hx => by
          have hGB := isGType_of_mem_gSortCar H bud env U v hBw (hF x hx)
          have := (hBody x hx).2.2
          rwa [gSpineCar_of_isGType H bud env U v M hGB] at this
      · simp only [gSpineCar]; rw [ite_eq_right hGPi]; simp only [gEval]; unfold gLam
        have hnotAll : ¬ ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) →
            gEval H bud env U v M (x :: ρ) b1 = H.empty := fun hall => by
          obtain ⟨x0, hx0, hnp0⟩ := gEval_notAllP_of_not_isGType H bud env U v hcl hvPos hwu hBu
            hmemA hGPi
          have hm0 := (hBody x0 hx0).2.2; rw [hall x0 hx0] at hm0
          by_cases hGB0 : IsGType H bud env U v (gEval H bud env U v M (x0 :: ρ) B)
          · rw [gSpineCar_of_isGType H bud env U v M hGB0] at hm0
            exact not_mem_empty_gEffCar H bud env U v hnp0 hm0
          · exact not_mem_empty_gSpineCar_of_not_isGType H bud env U v M hcl hvPos
              (hBody x0 hx0).2.1 hGB0 hm0
        rw [ite_eq_right hnotAll]; exact H.rawLam_mem_rawPi fun x hx => (hBody x hx).2.2
    exact ⟨hEqLam, hGTpi, hMemLam, fun l hwl hBl hM1 =>
      ⟨⟨l, hwl, hBl, hM1⟩, ⟨l, hwl, hBl, hEqLam ▸ hM1⟩⟩⟩
  | @forallEDF Γ0 A1 A2 B1 B2 u w hBu hBw hA hB ihA ihB =>
    intro ρ hG
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hG.ctxLevelWF hA
    have hclA1 := (isDefEqB_closedN hcl hA).1
    have hlwA1 := (isDefEqB_levelWF hcl hA).1
    have hww := isDefEqB_levelWF_type InBound bud env U v hcl (.cons hG.ctxLevelWF hlwA1) hB
    obtain ⟨heqA, _, hmemA, hTyA⟩ := ihA hG
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemA
    have hGA1 := (hTyA u hwu hBu hmemA).1
    have hBody : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) →
        gEval H bud env U v M (x :: ρ) B1 = gEval H bud env U v M (x :: ρ) B2 ∧
        H.mem (gEval H bud env U v M (x :: ρ) B1) (gSortCar H bud env U v w) ∧
        GTypeSem H bud env U v M (x :: ρ) B1 ∧ GTypeSem H bud env U v M (x :: ρ) B2 :=
      fun x hx => by
        obtain ⟨h1, _, h3, h4⟩ := ihB (.cons hG hclA1 hlwA1 hwu hBu hmemA hGA1 hx)
        simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hww hBw] at h3
        exact ⟨h1, h3, h4 w hww hBw h3⟩
    have hEqPi : gEval H bud env U v M ρ (.forallE A1 B1) =
        gEval H bud env U v M ρ (.forallE A2 B2) := by
      simp only [gEval, ← heqA]
      exact gPi_congr H bud env U v fun x hx => (hBody x hx).1
    have hBim := inBound_imax H hBu hBw
    have hPiMem := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hmemA
      fun x hx => (hBody x hx).2.1).2
    refine ⟨hEqPi, ⟨⟨hwu, hww⟩, hBim⟩, ?_, fun _ _ _ _ =>
      ⟨⟨u, hwu, hBu, hmemA, fun x hx => (hBody x hx).2.2.1⟩,
       ⟨u, hwu, hBu, heqA ▸ hmemA, fun x hx => (hBody x (heqA ▸ hx)).2.2.2⟩⟩⟩
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v (l := .imax u w) ⟨hwu, hww⟩ hBim]
    exact hPiMem
  | @defeq Γ0 e1 e2 A B u hBu hAB he ihAB ihe =>
    intro ρ hG
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hG.ctxLevelWF hAB
    obtain ⟨heqAB, _, hmemA, hTyAB⟩ := ihAB hG
    obtain ⟨heqe, _, hmeme, hTye⟩ := ihe hG
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemA
    have hGA := isGType_of_mem_gSortCar H bud env U v hBu hmemA
    have hGB : IsGType H bud env U v (gEval H bud env U v M ρ B) := heqAB ▸ hGA
    rw [gSpineCar_of_isGType H bud env U v M hGA, heqAB,
      ← gSpineCar_of_isGType H bud env U v M hGB] at hmeme
    exact ⟨heqe, (hTyAB u hwu hBu hmemA).2, hmeme, hTye⟩
  | @beta Γ0 A b a B u hBu hA hb ha ihA ihb iha =>
    intro ρ hG
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hG.ctxLevelWF hA
    obtain ⟨_, _, hmemA, hTyA⟩ := ihA hG
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemA
    have hGA := isGType_of_mem_gSortCar H bud env U v hBu hmemA
    have hGA1 := (hTyA u hwu hBu hmemA).1
    have hclA := (isDefEqB_closedN hcl hA).1
    have hlwA := (isDefEqB_levelWF hcl hA).1
    obtain ⟨_, _, hmema, hTya⟩ := iha hG
    rw [gSpineCar_of_isGType H bud env U v M hGA] at hmema
    obtain ⟨_, hGTb, hmemb, hTyb⟩ := ihb (.cons hG hclA hlwA hwu hBu hmemA hGA1 hmema)
    have hBetaEq : gEval H bud env U v M ρ (.app (.lam A b) a) =
        gEval H bud env U v M ρ (b.inst a 0) := by
      simp only [gEval]; rw [gEval_inst0 H bud env U v M]
      by_cases hall : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
          gEval H bud env U v M (x :: ρ) b = H.empty
      · unfold gLam; rw [ite_eq_left hall]; unfold gApp; rw [ite_eq_left rfl, hall _ hmema]
      · unfold gLam; rw [ite_eq_right hall]
        have hne : H.rawLam (gEffCar H bud env U v (gEval H bud env U v M ρ A))
            (fun x => gEval H bud env U v M (x :: ρ) b) ≠ H.empty := fun h0 => by
          apply hall; intro x hx
          have h1 := H.rawApp_rawLam (f := fun x => gEval H bud env U v M (x :: ρ) b) hx
          rw [h0, H.rawApp_empty] at h1; exact h1.symm
        unfold gApp; rw [ite_eq_right hne, H.rawApp_rawLam hmema]
    have haGT : (∃ l, l.WF U ∧ InBound (l.eval v) ∧
        H.mem (gEval H bud env U v M ρ a) (gSortCar H bud env U v l)) →
        GTypeSem H bud env U v M ρ a := fun ⟨l, hwl, hBl, hmeml⟩ => (hTya l hwl hBl hmeml).1
    have hGTinst := gTypeSem_inst_mp H bud env U v M (pre := []) haGT B hGTb
    have hMemInst : H.mem (gEval H bud env U v M ρ (.app (.lam A b) a))
        (gSpineCar H bud env U v M ρ (B.inst a 0)) := by
      have hInstC := gSpineCar_inst H bud env U v M a B [] ρ hGTb
      simp only [List.nil_append, List.length_nil] at hInstC
      rw [hBetaEq, gEval_inst0 H bud env U v M, hInstC]; exact hmemb
    refine ⟨hBetaEq, hGTinst, hMemInst, fun l hwl hBl hM1 => ?_⟩
    have hMb : H.mem (gEval H bud env U v M (gEval H bud env U v M ρ a :: ρ) b)
        (gSortCar H bud env U v l) := by rwa [← gEval_inst0 H bud env U v M, ← hBetaEq]
    exact ⟨⟨l, hwl, hBl, hM1⟩,
      gTypeSem_inst_mp H bud env U v M (pre := []) haGT b (hTyb l hwl hBl hMb).1⟩
  | @eta Γ0 f A B u hBu hf hA ihf _ =>
    intro ρ hG
    obtain ⟨_, hGTf, hmemf, _⟩ := ihf hG
    obtain ⟨uA, hwuA, hBuA, hAu, hB⟩ := hGTf
    have hEtaEq : gEval H bud env U v M ρ (.lam A (.app (f.liftN 1 0) (.bvar 0))) =
        gEval H bud env U v M ρ f := by
      simp only [gEval, List.getD_cons_zero]
      have hcongr : gLam H bud env U v (gEval H bud env U v M ρ A)
            (fun x => gApp H (gEval H bud env U v M (x :: ρ) (f.liftN 1 0)) x) =
          gLam H bud env U v (gEval H bud env U v M ρ A)
            (fun x => gApp H (gEval H bud env U v M ρ f) x) :=
        gLam_congr H bud env U v fun x _ => by rw [gEval_liftN_cons H bud env U v M]
      rw [hcongr]
      by_cases hGPi : IsGType H bud env U v (gEval H bud env U v M ρ (.forallE A B))
      · rw [gSpineCar_of_isGType H bud env U v M hGPi] at hmemf
        obtain ⟨_, w, _, hww, _, hBw, _, hF⟩ :=
          gTypeSem_forallE_of_isGType H bud env U v M hcl hvPos ⟨uA, hwuA, hBuA, hAu, hB⟩ hGPi
        exact gLam_gApp_eta H bud env U v hcl hvPos hwuA hww hBuA hBw hAu hF hmemf
      · simp only [gSpineCar] at hmemf; rw [ite_eq_right hGPi] at hmemf
        have hfne : gEval H bud env U v M ρ f ≠ H.empty := fun h0 => by
          rw [h0] at hmemf
          exact not_mem_empty_gSpineCar_of_not_isGType H bud env U v M hcl hvPos
            (T := .forallE A B) ⟨uA, hwuA, hBuA, hAu, hB⟩ hGPi
            (by simp only [gSpineCar]; rw [ite_eq_right hGPi]; exact hmemf)
        unfold gLam
        have hnotAll : ¬ ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
            gApp H (gEval H bud env U v M ρ f) x = H.empty := fun hall => by
          obtain ⟨x0, hx0, hnp0⟩ := gEval_notAllP_of_not_isGType H bud env U v hcl hvPos hwuA hBuA
            hAu hGPi
          have hm0 := (H.mem_rawPi.mp hmemf).2 x0 hx0
          have h1 := hall x0 hx0; unfold gApp at h1; rw [ite_eq_right hfne] at h1; rw [h1] at hm0
          by_cases hGB0 : IsGType H bud env U v (gEval H bud env U v M (x0 :: ρ) B)
          · rw [gSpineCar_of_isGType H bud env U v M hGB0] at hm0
            exact not_mem_empty_gEffCar H bud env U v hnp0 hm0
          · exact not_mem_empty_gSpineCar_of_not_isGType H bud env U v M hcl hvPos
              (hB x0 hx0) hGB0 hm0
        rw [ite_eq_right hnotAll]
        have hc2 : H.rawLam (gEffCar H bud env U v (gEval H bud env U v M ρ A))
              (fun x => gApp H (gEval H bud env U v M ρ f) x) =
            H.rawLam (gEffCar H bud env U v (gEval H bud env U v M ρ A))
              (fun x => H.rawApp (gEval H bud env U v M ρ f) x) :=
          H.rawLam_congr fun x _ => by unfold gApp; rw [ite_eq_right hfne]
        rw [hc2]; exact H.rawLam_rawApp hmemf
    exact ⟨hEtaEq, ⟨uA, hwuA, hBuA, hAu, hB⟩, hEtaEq.symm ▸ hmemf, fun l hwl hBl hM1 =>
      ⟨⟨l, hwl, hBl, hM1⟩, ((ihf hG).2.2.2 l hwl hBl (hEtaEq ▸ hM1)).1⟩⟩
  | @proofIrrel Γ0 p h1 h2 hp hh1 hh2 ihp ih1 ih2 =>
    intro ρ hG
    obtain ⟨_, _, hmemp, hTyp⟩ := ihp hG
    simp only [gSpineCar, gEval,
      gEffCar_gSort H bud env U v (l := .zero) trivial H.inBound_zero] at hmemp
    have hGp := isGType_of_mem_gSortCar H bud env U v (l := .zero) H.inBound_zero hmemp
    have hIsP : gEffIsProp H bud env U v (gEval H bud env U v M ρ p) :=
      ⟨hGp, ((mem_gSortCar_isGTypeAt H bud env U v hmemp).isProp_iff H bud env U v).mpr rfl⟩
    obtain ⟨_, _, hmem1, hTy1⟩ := ih1 hG
    obtain ⟨_, _, hmem2, hTy2⟩ := ih2 hG
    rw [gSpineCar_of_isGType H bud env U v M hGp, (gEffCar_of_gEffIsProp H bud env U v hIsP).1,
      H.mem_singleton] at hmem1 hmem2
    refine ⟨hmem1.trans hmem2.symm, (hTyp .zero trivial H.inBound_zero hmemp).1, ?_,
      fun l hwl hBl hM1 =>
        ⟨(hTy1 l hwl hBl hM1).1, (hTy2 l hwl hBl ((hmem1.trans hmem2.symm) ▸ hM1)).1⟩⟩
    rw [gSpineCar_of_isGType H bud env U v M hGp, (gEffCar_of_gEffIsProp H bud env U v hIsP).1,
      H.mem_singleton]; exact hmem1
  | @extra Γ0 df ls hdf hl hwf hok =>
    intro ρ _
    obtain ⟨heq, ⟨u, _, hBu, hTu⟩, hGT, hmem, hSortTy, _, _, _, _, _⟩ :=
      hM.defeq_ok hdf hl hwf hok
    have hclD := hcl.2 df hdf
    have hclL : (df.lhs.instL ls).ClosedN 0 := VExpr.closedN_instL hclD.1.2
    have hclR : (df.rhs.instL ls).ClosedN 0 := VExpr.closedN_instL hclD.2.1.2
    have hclT : (df.type.instL ls).ClosedN 0 := VExpr.closedN_instL hclD.2.2.2
    rw [gEval_closed0 H bud env U v M hclL ρ, gEval_closed0 H bud env U v M hclR ρ]
    have hEqT := gEval_closed0 H bud env U v M hclT ρ
    have hGT' := (gTypeSem_closedN H bud env U v M (pre := []) (suf := ρ) hclT).mpr hGT
    have hGis : IsGType H bud env U v (gEval H bud env U v M ρ (df.type.instL ls)) := by
      rw [hEqT]; exact isGType_of_mem_gSortCar H bud env U v hBu hTu
    refine ⟨heq, hGT', by rw [gSpineCar_of_isGType H bud env U v M hGis, hEqT]; exact hmem,
      fun l hwl hBl hM1 => ?_⟩
    obtain ⟨hGL, hGR⟩ := hSortTy l hwl hBl hM1
    exact ⟨(gTypeSem_closedN H bud env U v M (pre := []) (suf := ρ) hclL).mpr hGL,
           (gTypeSem_closedN H bud env U v M (pre := []) (suf := ρ) hclR).mpr hGR⟩

/-! ## 2. Phase 2: Kripke Syntactic Gluing on 13-Rule `IsDefEqB` -/

private theorem gEval_rel_lamDF {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    {Γ0 : List VExpr} {A1 A2 b1 b2 B : VExpr} {u : VLevel} {Δ σ : List VExpr} {ρ : List H.Val}
    (hBu : InBound (u.eval v))
    (hA : IsDefEqB InBound bud env U v Γ0 A1 A2 (.sort u))
    (hb : IsDefEqB InBound bud env U v (A1 :: Γ0) b1 b2 B)
    (hS : GSubRel H bud env U v M Δ Γ0 σ ρ)
    (ihA : ∀ {Δ' σ' ρ'}, GSubRel H bud env U v M Δ' Γ0 σ' ρ' →
      gSpineSyn H bud env U v M ρ' (.sort u) Δ' σ' ∧
      gSpineRel H bud env U v M ρ' (.sort u) (gEval H bud env U v M ρ' A1) Δ'
        (vExprInstSub σ' 0 A1) ∧
      gSpineRel H bud env U v M ρ' (.sort u) (gEval H bud env U v M ρ' A1) Δ'
        (vExprInstSub σ' 0 A2) ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H bud env U v M ρ' A1) (gSortCar H bud env U v l) →
        ∀ A0 B0, A1 = .forallE A0 B0 → gSpineSyn H bud env U v M ρ' A1 Δ' σ') ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H bud env U v M ρ' A1) (gSortCar H bud env U v l) →
        ∀ A0 B0, A2 = .forallE A0 B0 → gSpineSyn H bud env U v M ρ' A2 Δ' σ'))
    (ihb : ∀ {Δ' σ' ρ'}, GSubRel H bud env U v M Δ' (A1 :: Γ0) σ' ρ' →
      gSpineSyn H bud env U v M ρ' B Δ' σ' ∧
      gSpineRel H bud env U v M ρ' B (gEval H bud env U v M ρ' b1) Δ' (vExprInstSub σ' 0 b1) ∧
      gSpineRel H bud env U v M ρ' B (gEval H bud env U v M ρ' b1) Δ' (vExprInstSub σ' 0 b2) ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H bud env U v M ρ' b1) (gSortCar H bud env U v l) →
        ∀ A0 B0, b1 = .forallE A0 B0 → gSpineSyn H bud env U v M ρ' b1 Δ' σ') ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H bud env U v M ρ' b1) (gSortCar H bud env U v l) →
        ∀ A0 B0, b2 = .forallE A0 B0 → gSpineSyn H bud env U v M ρ' b2 Δ' σ')) :
    gSpineSyn H bud env U v M ρ (.forallE A1 B) Δ σ ∧
    gSpineRel H bud env U v M ρ (.forallE A1 B) (gEval H bud env U v M ρ (.lam A1 b1)) Δ
      (vExprInstSub σ 0 (.lam A1 b1)) ∧
    gSpineRel H bud env U v M ρ (.forallE A1 B) (gEval H bud env U v M ρ (.lam A1 b1)) Δ
      (vExprInstSub σ 0 (.lam A2 b2)) := by
  have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hS.to_envRel.ctxLevelWF hA
  obtain ⟨_, _, hmemA, hTyA⟩ :=
    gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA hS.to_envRel
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemA
  have hGA1 := (hTyA u hwu hBu hmemA).1
  have hclA1 := (isDefEqB_closedN hcl hA).1
  have hlwA1 := (isDefEqB_levelWF hcl hA).1
  obtain ⟨_, hrA1, _, hPA1, _⟩ := ihA hS
  simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwu hBu hmemA] at hrA1
  have hSynA1 : gSpineSyn H bud env U v M ρ A1 Δ σ := by
    cases A1 with
    | forallE _ _ => exact hPA1 u hwu hBu hmemA _ _ rfl
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => exact hrA1
  have hSubExt : ∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
      CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
      H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) →
      gEffRel H bud env U v (gEval H bud env U v M ρ A1) x Δ' ea →
      GSubRel H bud env U v M Δ' (A1 :: Γ0) (ea :: σ.map (·.liftN pre.length 0)) (x :: ρ) :=
    fun pre Δ' x ea hcc hx hea =>
      .cons (hS.weaken_ctxConv H bud env U v hcl hvPos hcc) hclA1 hlwA1 hwu hBu hmemA hGA1
        (gSpineSyn_weaken_ctxConv H bud env U v M hcl hvPos (hS.length_eq.1 ▸ hclA1) hGA1 hcc
          hSynA1) hx hea
  have hBodySyn : ∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
      CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
      H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) →
      gEffRel H bud env U v (gEval H bud env U v M ρ A1) x Δ' ea →
      gSpineSyn H bud env U v M (x :: ρ) B Δ' (ea :: σ.map (·.liftN pre.length 0)) :=
    fun pre Δ' x ea hcc hx hea => (ihb (hSubExt pre Δ' x ea hcc hx hea)).1
  have hGTpi : GTypeSem H bud env U v M ρ (.forallE A1 B) :=
    ⟨u, hwu, hBu, hmemA, fun x hx =>
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hb
        (.cons hS.to_envRel hclA1 hlwA1 hwu hBu hmemA hGA1 hx)).2.1⟩
  have hclB : B.ClosedN (σ.length + 1) := by
    have := isDefEqB_closedN_type InBound bud env U v hcl
      (.cons hS.to_envRel.ctxClosed hclA1) hb
    simpa [List.length_cons, hS.length_eq.1] using this
  have hclB1 : B.ClosedN (1 + σ.length) := by
    have : σ.length + 1 = 1 + σ.length := by omega
    exact this ▸ hclB
  have hSynPi : gSpineSyn H bud env U v M ρ (.forallE A1 B) Δ σ := by
    refine ⟨fun hGPi => ?_, hrA1, hBodySyn⟩
    obtain ⟨_, w, _, hww, _, hBw, _, hF⟩ :=
      gTypeSem_forallE_of_isGType H bud env U v M hcl hvPos hGTpi hGPi
    rw [gEval, gSyn_gPi, gPiSyn, decKSet_encKSet]
    refine ⟨vExprInstSub σ 0 A1, vExprInstSub σ 1 B, .imax u w, hrA1, ?_, ?_, ?_⟩
    · rw [gPiBodySyn, decKSet_encKSet]
      intro pre Δ' x ea hcc hx hea
      have hGB := isGType_of_mem_gSortCar H bud env U v hBw (hF x hx)
      have h1 := gSpineSyn_of_isGType H bud env U v M hGB (hBodySyn pre Δ' x ea hcc hx hea)
      have hclB2 : B.ClosedN (0 + (σ.map (·.liftN pre.length 0)).length + 1) := by
        simpa [List.length_map, Nat.zero_add] using hclB
      rwa [instSub_cons hclB2, instSub_liftN_map hclB1] at h1
    · rw [gPiLvl, decLvlSet_encLvlSet]
      obtain ⟨_, _, _, _, _, _, _, _, hAeq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hmemA
      refine ⟨u, w, by rw [hAeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _,
        fun x hx => ?_, VLevel.equiv_refl _⟩
      obtain ⟨_, _, _, _, _, _, _, _, hBeq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v (hF x hx)
      rw [hBeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · have hGTa := mem_gSortCar_isGTypeAt H bud env U v hmemA
      have hGA := isGType_of_mem_gSortCar H bud env U v hBu hmemA
      obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyA, _, _, _, _, hreflA⟩ := hGTa
      have hA1s : decKSet H synA Δ (vExprInstSub σ 0 A1) := by rwa [hAeq, gSyn_gType] at hrA1
      obtain ⟨u', hwu', hequ', hA1Ty⟩ := (hTyA.1 Δ _ hA1s).hasType_l
      let Q0 := bvar0TmSyn InBound bud env U v Δ (decKSet H synA)
      have hQ0 := isTmSyn_bvar0 InBound bud env U v hcl hBu hTyA (Δ0 := Δ)
      have hEqQ0 : decKSet H (encKSet H Q0) = Q0 := by
        funext Δ0 e0; exact propext (decKSet_encKSet H Q0 Δ0 e0)
      let x0 := gEffRefl H bud env U v (gEval H bud env U v M ρ A1) (encKSet H Q0)
      have hx0 : H.mem x0 (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) :=
        gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H Q0)
      have hRel0 : gEffRel H bud env U v (gEval H bud env U v M ρ A1) x0
          (vExprInstSub σ 0 A1 :: Δ) (.bvar 0) := by
        change gEffRel H bud env U v (gEval H bud env U v M ρ A1)
          (gEffRefl H bud env U v (gEval H bud env U v M ρ A1) (encKSet H Q0)) _ _
        rw [gEffRel_of_isGType H bud env U v hGA, gEffRefl_of_isGType H bud env U v hGA,
          hAeq, gRelMap_gType, gReflMap_gType]
        exact (hreflA (encKSet H Q0) (encKSet_mem_powerset H Q0)).2
          (hEqQ0.symm ▸ hQ0) _ _ ((decKSet_encKSet H Q0 _ _).mpr (bvar0TmSyn_self _ _ _ _ _ hA1s))
      have hBS0 := hBodySyn [vExprInstSub σ 0 A1] (vExprInstSub σ 0 A1 :: Δ) x0 (.bvar 0)
        (.refl _) hx0 hRel0
      have hGB0 := isGType_of_mem_gSortCar H bud env U v hBw (hF x0 hx0)
      have hBS1 := gSpineSyn_of_isGType H bud env U v M hGB0 hBS0
      have hclB2 : B.ClosedN (0 + (σ.map (·.liftN 1 0)).length + 1) := by
        simpa [List.length_map, Nat.zero_add] using hclB
      have hEqSubB : vExprInstSub (.bvar 0 :: σ.map (·.liftN 1 0)) 0 B = vExprInstSub σ 1 B := by
        rw [instSub_cons hclB2, instSub_liftN_map hclB1, vExpr_liftN_1_1_inst_bvar0]
      simp only [List.length_singleton] at hBS1
      rw [hEqSubB] at hBS1
      obtain ⟨_, _, _, synB, _, _, _, _, hBeq, _, _, hTyB, _⟩ :=
        mem_gSortCar_isGTypeAt H bud env U v (hF x0 hx0)
      rw [hBeq, gSyn_gType] at hBS1
      obtain ⟨w', hww', heqw', hBTy⟩ := (hTyB.1 _ _ hBS1).hasType_l
      exact .base ⟨.imax u' w', ⟨hwu', hww'⟩,
        (fun ρ0 => by simp [VLevel.eval, hequ' ρ0, heqw' ρ0]),
        .forallEDF (hequ' v ▸ hBu) (heqw' v ▸ hBw) hA1Ty hBTy⟩
  have hInstLam := isDefEqB_instSub_of_gSubRel H bud env U v hcl hS (.lamDF hBu hA hb)
  have hLamApp : ∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
      CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
      H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) →
      gEffRel H bud env U v (gEval H bud env U v M ρ A1) x Δ' ea →
      gSpineRel H bud env U v M (x :: ρ) B
        (gApp H (gEval H bud env U v M ρ (.lam A1 b1)) x) Δ'
        (.app ((vExprInstSub σ 0 (.lam A1 b1)).liftN pre.length 0) ea) := by
    intro pre Δ' x ea hcc hx hea
    have hSub' := hSubExt pre Δ' x ea hcc hx hea
    obtain ⟨hSynB', hrb1', _, _, _⟩ := ihb hSub'
    obtain ⟨_, hGTb', hmemb', _⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hb hSub'.to_envRel
    have hAppEq : gApp H (gEval H bud env U v M ρ (.lam A1 b1)) x =
        gEval H bud env U v M (x :: ρ) b1 := by
      simp only [gEval]
      by_cases hall : ∀ y, H.mem y (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) →
          gEval H bud env U v M (y :: ρ) b1 = H.empty
      · unfold gLam; rw [ite_eq_left hall]; unfold gApp; rw [ite_eq_left rfl, hall x hx]
      · unfold gLam; rw [ite_eq_right hall]
        have hne : H.rawLam (gEffCar H bud env U v (gEval H bud env U v M ρ A1))
            (fun y => gEval H bud env U v M (y :: ρ) b1) ≠ H.empty := fun h0 => by
          apply hall; intro y hy
          have h1 := H.rawApp_rawLam (f := fun y => gEval H bud env U v M (y :: ρ) b1) hy
          rw [h0, H.rawApp_empty] at h1; exact h1.symm
        unfold gApp; rw [ite_eq_right hne, H.rawApp_rawLam hx]
    rw [hAppEq]
    have hS' := hS.weaken_ctxConv H bud env U v hcl hvPos hcc
    have hA1' := isDefEqB_instSub_of_gSubRel H bud env U v hcl hS' (IsDefEqB.refl_l hA)
    have hb1' : HasTypeB InBound bud env U v
        (vExprInstSub (σ.map (·.liftN pre.length 0)) 0 A1 :: Δ')
        (vExprInstSub (σ.map (·.liftN pre.length 0)) 1 b1)
        (vExprInstSub (σ.map (·.liftN pre.length 0)) 1 B) :=
      isDefEqB_instSub_at InBound bud env U v hcl (IsDefEqB.refl_l hb)
        (subTypedAt_ext InBound bud env U v hcl fun i T hl =>
          isDefEqB_instSub_of_gSubRel H bud env U v hcl hS' (.bvar hl))
    have heaTy : HasTypeB InBound bud env U v Δ' ea
        (vExprInstSub (σ.map (·.liftN pre.length 0)) 0 A1) := by
      have hGTa := mem_gSortCar_isGTypeAt H bud env U v hmemA
      have hGA := isGType_of_mem_gSortCar H bud env U v hBu hmemA
      obtain ⟨_, _, _, synA, carA, relA, _, _, hAeq, _, _, hTyA, _, _, _, hrelA, _⟩ := hGTa
      have hcarA : gEffCar H bud env U v (gEval H bud env U v M ρ A1) = carA := by
        rw [gEffCar_of_isGType H bud env U v hGA, hAeq, gCar_gType]
      have hAs : decKSet H synA Δ' (vExprInstSub (σ.map (·.liftN pre.length 0)) 0 A1) := by
        have h1 := gSpineSyn_weaken_ctxConv H bud env U v M hcl hvPos (hS.length_eq.1 ▸ hclA1)
          hGA1 hcc hSynA1
        have h2 := gSpineSyn_of_isGType H bud env U v M hGA h1
        rwa [hAeq, gSyn_gType] at h2
      rw [gEffRel_of_isGType H bud env U v hGA, hAeq, gRelMap_gType] at hea
      exact isTmSyn_hasType_all InBound bud env U v hBu hTyA (hrelA x (hcarA ▸ hx)).2 hea hAs
    have hBeta : IsDefEqB InBound bud env U v Δ'
        ((vExprInstSub (σ.map (·.liftN pre.length 0)) 1 b1).inst ea 0)
        (.app (.lam (vExprInstSub (σ.map (·.liftN pre.length 0)) 0 A1)
          (vExprInstSub (σ.map (·.liftN pre.length 0)) 1 b1)) ea)
        ((vExprInstSub (σ.map (·.liftN pre.length 0)) 1 B).inst ea 0) :=
      .symm (.beta hBu hA1' hb1' heaTy)
    have hclb1 : b1.ClosedN (σ.length + 1) := by
      simpa [List.length_cons, hS.length_eq.1] using (isDefEqB_closedN hcl hb).1
    have hclLam : (VExpr.lam A1 b1).ClosedN σ.length := ⟨hS.length_eq.1 ▸ hclA1, hclb1⟩
    have hLlam : (vExprInstSub σ 0 (.lam A1 b1)).liftN pre.length 0 =
        .lam (vExprInstSub (σ.map (·.liftN pre.length 0)) 0 A1)
          (vExprInstSub (σ.map (·.liftN pre.length 0)) 1 b1) :=
      (instSub_liftN_map (k := 0) (by simpa using hclLam)).symm
    rw [hLlam]
    have hclb1' : b1.ClosedN (0 + (σ.map (·.liftN pre.length 0)).length + 1) := by
      simpa [List.length_map, Nat.zero_add] using hclb1
    have hclB' : B.ClosedN (0 + (σ.map (·.liftN pre.length 0)).length + 1) := by
      simpa [List.length_map, Nat.zero_add] using hclB
    rw [← instSub_cons hclb1', ← instSub_cons hclB'] at hBeta
    exact gSpineRel_closed_isDefEqB H bud env U v M hcl hvPos
      (by simpa [List.length_cons, List.length_map] using hclB) hGTb' hmemb' hSynB' hrb1' hBeta
  have hRelLam1 : gSpineRel H bud env U v M ρ (.forallE A1 B)
      (gEval H bud env U v M ρ (.lam A1 b1)) Δ (vExprInstSub σ 0 (.lam A1 b1)) := by
    by_cases hGPi : IsGType H bud env U v (gEval H bud env U v M ρ (.forallE A1 B))
    · rw [gSpineRel_of_isGType H bud env U v M hGPi]
      obtain ⟨_, w, _, hww, _, hBw, _, hF⟩ :=
        gTypeSem_forallE_of_isGType H bud env U v M hcl hvPos hGTpi hGPi
      have hMemLam := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
        (.lamDF hBu hA hb) hS.to_envRel).2.2.1
      rw [gSpineCar_of_isGType H bud env U v M hGPi] at hMemLam
      refine gEffRel_gPi_intro H bud env U v hcl hvPos hwu hww hBu hBw hmemA hF hMemLam
        ⟨vExprInstSub σ 0 (.forallE A1 B), by simpa [gEval, gSyn_gPi] using hSynPi.1 hGPi,
          IsDefEqB.refl_l hInstLam⟩
        fun pre Δ' x ea hcc hx hea => ?_
      have hGB := isGType_of_mem_gSortCar H bud env U v hBw (hF x hx)
      exact (gSpineRel_of_isGType H bud env U v M hGB).mp (hLamApp pre Δ' x ea hcc hx hea)
    · simp only [gSpineRel]; rw [ite_eq_right hGPi]; exact hLamApp
  have hclPi : (VExpr.forallE A1 B).ClosedN σ.length := by
    simpa [hS.length_eq.1] using
      isDefEqB_closedN_type InBound bud env U v hcl hS.to_envRel.ctxClosed (.lamDF hBu hA hb)
  have hMemLam := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
    (.lamDF hBu hA hb) hS.to_envRel).2.2.1
  have hRelLam2 := gSpineRel_closed_isDefEqB H bud env U v M hcl hvPos hclPi hGTpi hMemLam
    hSynPi hRelLam1 hInstLam
  exact ⟨hSynPi, hRelLam1, hRelLam2⟩

private theorem gEval_rel_forallEDF {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    {Γ0 : List VExpr} {A1 A2 B1 B2 : VExpr} {u w : VLevel} {Δ σ : List VExpr} {ρ : List H.Val}
    (hBu : InBound (u.eval v)) (hBw : InBound (w.eval v))
    (hA : IsDefEqB InBound bud env U v Γ0 A1 A2 (.sort u))
    (hB : IsDefEqB InBound bud env U v (A1 :: Γ0) B1 B2 (.sort w))
    (hS : GSubRel H bud env U v M Δ Γ0 σ ρ)
    (ihA : ∀ {Δ' σ' ρ'}, GSubRel H bud env U v M Δ' Γ0 σ' ρ' →
      gSpineSyn H bud env U v M ρ' (.sort u) Δ' σ' ∧
      gSpineRel H bud env U v M ρ' (.sort u) (gEval H bud env U v M ρ' A1) Δ'
        (vExprInstSub σ' 0 A1) ∧
      gSpineRel H bud env U v M ρ' (.sort u) (gEval H bud env U v M ρ' A1) Δ'
        (vExprInstSub σ' 0 A2) ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H bud env U v M ρ' A1) (gSortCar H bud env U v l) →
        ∀ A0 B0, A1 = .forallE A0 B0 → gSpineSyn H bud env U v M ρ' A1 Δ' σ') ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H bud env U v M ρ' A1) (gSortCar H bud env U v l) →
        ∀ A0 B0, A2 = .forallE A0 B0 → gSpineSyn H bud env U v M ρ' A2 Δ' σ'))
    (ihB : ∀ {Δ' σ' ρ'}, GSubRel H bud env U v M Δ' (A1 :: Γ0) σ' ρ' →
      gSpineSyn H bud env U v M ρ' (.sort w) Δ' σ' ∧
      gSpineRel H bud env U v M ρ' (.sort w) (gEval H bud env U v M ρ' B1) Δ'
        (vExprInstSub σ' 0 B1) ∧
      gSpineRel H bud env U v M ρ' (.sort w) (gEval H bud env U v M ρ' B1) Δ'
        (vExprInstSub σ' 0 B2) ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H bud env U v M ρ' B1) (gSortCar H bud env U v l) →
        ∀ A0 B0, B1 = .forallE A0 B0 → gSpineSyn H bud env U v M ρ' B1 Δ' σ') ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H bud env U v M ρ' B1) (gSortCar H bud env U v l) →
        ∀ A0 B0, B2 = .forallE A0 B0 → gSpineSyn H bud env U v M ρ' B2 Δ' σ')) :
    gSpineSyn H bud env U v M ρ (.sort (.imax u w)) Δ σ ∧
    gSpineRel H bud env U v M ρ (.sort (.imax u w)) (gEval H bud env U v M ρ (.forallE A1 B1)) Δ
      (vExprInstSub σ 0 (.forallE A1 B1)) ∧
    gSpineRel H bud env U v M ρ (.sort (.imax u w)) (gEval H bud env U v M ρ (.forallE A1 B1)) Δ
      (vExprInstSub σ 0 (.forallE A2 B2)) ∧
    gSpineSyn H bud env U v M ρ (.forallE A1 B1) Δ σ ∧
    gSpineSyn H bud env U v M ρ (.forallE A2 B2) Δ σ := by
  have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hS.to_envRel.ctxLevelWF hA
  have hclA1 := (isDefEqB_closedN hcl hA).1
  have hlwA1 := (isDefEqB_levelWF hcl hA).1
  have hww := isDefEqB_levelWF_type InBound bud env U v hcl (.cons hS.to_envRel.ctxLevelWF hlwA1) hB
  obtain ⟨heqA, _, hmemA, hTyA⟩ :=
    gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA hS.to_envRel
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemA
  have hGA1 := (hTyA u hwu hBu hmemA).1
  obtain ⟨_, hrA1, hrA2, hPA1, _⟩ := ihA hS
  simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwu hBu hmemA] at hrA1 hrA2
  have hSynA1 : gSpineSyn H bud env U v M ρ A1 Δ σ := by
    cases A1 with
    | forallE _ _ => exact hPA1 u hwu hBu hmemA _ _ rfl
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => exact hrA1
  have hSubExt : ∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
      CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
      H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) →
      gEffRel H bud env U v (gEval H bud env U v M ρ A1) x Δ' ea →
      GSubRel H bud env U v M Δ' (A1 :: Γ0) (ea :: σ.map (·.liftN pre.length 0)) (x :: ρ) :=
    fun pre Δ' x ea hcc hx hea =>
      .cons (hS.weaken_ctxConv H bud env U v hcl hvPos hcc) hclA1 hlwA1 hwu hBu hmemA hGA1
        (gSpineSyn_weaken_ctxConv H bud env U v M hcl hvPos (hS.length_eq.1 ▸ hclA1) hGA1 hcc
          hSynA1) hx hea
  have hBodyMem : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) →
      H.mem (gEval H bud env U v M (x :: ρ) B1) (gSortCar H bud env U v w) := fun x hx => by
    have h1 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hB
      (.cons hS.to_envRel hclA1 hlwA1 hwu hBu hmemA hGA1 hx)).2.2.1
    simpa only [gSpineCar, gEval, gEffCar_gSort H bud env U v hww hBw] using h1
  have hBim := inBound_imax H hBu hBw
  have hPiMem := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hmemA hBodyMem).2
  have hInstPi := isDefEqB_instSub_of_gSubRel H bud env U v hcl hS (.forallEDF hBu hBw hA hB)
  have hBodySyn1 : ∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
      CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
      H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) →
      gEffRel H bud env U v (gEval H bud env U v M ρ A1) x Δ' ea →
      decKSet H (gSyn H (gEval H bud env U v M (x :: ρ) B1)) Δ'
        (vExprInstSub (ea :: σ.map (·.liftN pre.length 0)) 0 B1) := fun pre Δ' x ea hcc hx hea => by
    have hr := (ihB (hSubExt pre Δ' x ea hcc hx hea)).2.1
    simpa only [gSpineRel, gEval, gEffRel_gSort H bud env U v hww hBw (hBodyMem x hx)] using hr
  have hclB1 : B1.ClosedN (σ.length + 1) := by
    simpa [List.length_cons, hS.length_eq.1] using (isDefEqB_closedN hcl hB).1
  have hclB1a : B1.ClosedN (1 + σ.length) := by
    have : σ.length + 1 = 1 + σ.length := by omega
    exact this ▸ hclB1
  have hRelPi1 : decKSet H (gSyn H (gEval H bud env U v M ρ (.forallE A1 B1))) Δ
      (vExprInstSub σ 0 (.forallE A1 B1)) := by
    rw [gEval, gSyn_gPi, gPiSyn, decKSet_encKSet]
    refine ⟨vExprInstSub σ 0 A1, vExprInstSub σ 1 B1, .imax u w, hrA1, ?_, ?_,
      .base ⟨.imax u w, ⟨hwu, hww⟩, VLevel.equiv_refl _, IsDefEqB.refl_l hInstPi⟩⟩
    · rw [gPiBodySyn, decKSet_encKSet]
      intro pre Δ' x ea hcc hx hea
      have h1 := hBodySyn1 pre Δ' x ea hcc hx hea
      have hclB1b : B1.ClosedN (0 + (σ.map (·.liftN pre.length 0)).length + 1) := by
        simpa [List.length_map, Nat.zero_add] using hclB1
      rwa [instSub_cons hclB1b, instSub_liftN_map hclB1a] at h1
    · rw [gPiLvl, decLvlSet_encLvlSet]
      obtain ⟨_, _, _, _, _, _, _, _, hAeq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hmemA
      refine ⟨u, w, by rw [hAeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _,
        fun x hx => ?_, VLevel.equiv_refl _⟩
      obtain ⟨_, _, _, _, _, _, _, _, hBeq, _⟩ :=
        mem_gSortCar_isGTypeAt H bud env U v (hBodyMem x hx)
      rw [hBeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
  have hSpRel1 : gSpineRel H bud env U v M ρ (.sort (.imax u w))
      (gEval H bud env U v M ρ (.forallE A1 B1)) Δ (vExprInstSub σ 0 (.forallE A1 B1)) := by
    simpa only [gSpineRel, gEval,
      gEffRel_gSort H bud env U v (l := .imax u w) ⟨hwu, hww⟩ hBim hPiMem] using hRelPi1
  have hSpRel2 := gSpineRel_closed_isDefEqB H bud env U v M hcl hvPos (T := .sort (.imax u w))
    trivial ⟨⟨hwu, hww⟩, hBim⟩
    (by simpa only [gSpineCar, gEval,
      gEffCar_gSort H bud env U v (l := .imax u w) ⟨hwu, hww⟩ hBim] using hPiMem)
    (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
        rw [gSyn_gType, decKSet_encKSet]
        exact gSortSyn_self InBound bud env U v (l := .imax u w) ⟨hwu, hww⟩ Δ)
    hSpRel1 hInstPi
  have hSynPi1 : gSpineSyn H bud env U v M ρ (.forallE A1 B1) Δ σ :=
    ⟨fun _ => hRelPi1, hrA1, fun pre Δ' x ea hcc hx hea => by
      have hSub' := hSubExt pre Δ' x ea hcc hx hea
      cases B1 with
      | forallE _ _ => exact (ihB hSub').2.2.2.1 w hww hBw (hBodyMem x hx) _ _ rfl
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
        exact hBodySyn1 pre Δ' x ea hcc hx hea⟩
  have hEqPi := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
    (.forallEDF hBu hBw hA hB) hS.to_envRel).1
  have hSynPi2 : gSpineSyn H bud env U v M ρ (.forallE A2 B2) Δ σ := by
    have hRelPi2 : decKSet H (gSyn H (gEval H bud env U v M ρ (.forallE A2 B2))) Δ
        (vExprInstSub σ 0 (.forallE A2 B2)) := by
      rw [← hEqPi]
      simpa only [gSpineRel, gEval,
        gEffRel_gSort H bud env U v (l := .imax u w) ⟨hwu, hww⟩ hBim hPiMem] using hSpRel2
    refine ⟨fun _ => hRelPi2, heqA ▸ hrA2, fun pre Δ' x ea hcc hx hea => ?_⟩
    have hSub' := hSubExt pre Δ' x ea hcc (heqA ▸ hx) (heqA ▸ hea)
    have heqB := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hB hSub'.to_envRel).1
    cases B2 with
    | forallE _ _ =>
      exact (ihB hSub').2.2.2.2 w hww hBw (hBodyMem x (heqA ▸ hx)) _ _ rfl
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
      have hr2 := (ihB hSub').2.2.1
      simp only [gSpineRel, gEval,
        gEffRel_gSort H bud env U v hww hBw (hBodyMem x (heqA ▸ hx))] at hr2
      simpa only [gSpineSyn, ← heqB] using hr2
  refine ⟨?_, hSpRel1, hSpRel2, hSynPi1, hSynPi2⟩
  simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
  rw [gSyn_gType, decKSet_encKSet]
  exact gSortSyn_self InBound bud env U v (l := .imax u w) ⟨hwu, hww⟩ Δ

/-- Phase 2 (Kripke Syntactic Gluing on 13-rule `IsDefEqB`):
for EVERY `GSubRel Δ Γ σ ρ`, every `IsDefEqB Γ e1 e2 T` yields `gSpineSyn ρ T Δ σ`,
`gSpineRel ρ T (gEval ρ e1) Δ (e1[σ])`, `gSpineRel ρ T (gEval ρ e1) Δ (e2[σ])`, and
`gSpineSyn` for `.forallE` endpoints! -/
theorem gEval_sound_rel_isDefEqB {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    ∀ {Δ σ : List VExpr} {ρ : List H.Val}, GSubRel H bud env U v M Δ Γ σ ρ →
      gSpineSyn H bud env U v M ρ T Δ σ ∧
      gSpineRel H bud env U v M ρ T (gEval H bud env U v M ρ e1) Δ (vExprInstSub σ 0 e1) ∧
      gSpineRel H bud env U v M ρ T (gEval H bud env U v M ρ e1) Δ (vExprInstSub σ 0 e2) ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H bud env U v M ρ e1) (gSortCar H bud env U v l) →
        ∀ A0 B0, e1 = .forallE A0 B0 → gSpineSyn H bud env U v M ρ e1 Δ σ) ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H bud env U v M ρ e1) (gSortCar H bud env U v l) →
        ∀ A0 B0, e2 = .forallE A0 B0 → gSpineSyn H bud env U v M ρ e2 Δ σ) := by
  induction h with
  | @bvar Γ0 i A hl =>
    intro Δ σ ρ hS
    obtain ⟨⟨u, _, hBu, hAu⟩, _, hSyn, _, hea⟩ := hS.lookup H bud env U v hl
    have hGA := isGType_of_mem_gSortCar H bud env U v hBu hAu
    rw [← gSpineRel_of_isGType H bud env U v M hGA] at hea
    exact ⟨hSyn, hea, hea,
      (fun _ _ _ _ _ _ hc => nomatch hc), (fun _ _ _ _ _ _ hc => nomatch hc)⟩
  | @symm Γ0 a1 a2 A h1 ih =>
    intro Δ σ ρ hS
    have heq := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h1 hS.to_envRel).1
    obtain ⟨hSyn, hr1, hr2, hP1, hP2⟩ := ih hS
    exact ⟨hSyn, heq ▸ hr2, heq ▸ hr1,
      (fun l hwl hBl hM1 A0 B0 hc => hP2 l hwl hBl (heq.symm ▸ hM1) A0 B0 hc),
      (fun l hwl hBl hM1 A0 B0 hc => hP1 l hwl hBl (heq.symm ▸ hM1) A0 B0 hc)⟩
  | @trans Γ0 a1 a2 a3 A h1 h2 ih1 ih2 =>
    intro Δ σ ρ hS
    have heq1 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h1 hS.to_envRel).1
    obtain ⟨hSyn, hr1, _, hP1, _⟩ := ih1 hS
    obtain ⟨_, _, hr3, _, hP3⟩ := ih2 hS
    exact ⟨hSyn, hr1, heq1.symm ▸ hr3, hP1,
      (fun l hwl hBl hM1 A0 B0 hc => hP3 l hwl hBl (heq1 ▸ hM1) A0 B0 hc)⟩
  | @sortDF Γ0 l1 l2 hw1 hw2 heq hBs =>
    intro Δ σ ρ _
    have hMem := (isGTypeAt_gSort H bud env U v hcl hvPos hw1 hBs).2
    refine ⟨?_, ?_, ?_, (fun _ _ _ _ _ _ hc => nomatch hc), (fun _ _ _ _ _ _ hc => nomatch hc)⟩
    · simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
      rw [gSyn_gType, decKSet_encKSet]
      exact gSortSyn_self InBound bud env U v (l := .succ l1) hw1 Δ
    · simp only [gSpineRel, gEval, vExprInstSub,
        gEffRel_gSort H bud env U v (l := .succ l1) hw1 hBs hMem]
      unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
      exact gSortSyn_self InBound bud env U v hw1 Δ
    · simp only [gSpineRel, gEval, vExprInstSub,
        gEffRel_gSort H bud env U v (l := .succ l1) hw1 hBs hMem]
      unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
      exact Or.inl ⟨l2, hw2, heq, rfl⟩
  | @constDF Γ0 c ci ls1 ls2 hc hl1 hl2 hwf1 hwf2 hleq hok =>
    intro Δ σ ρ hS
    obtain ⟨⟨u, _, hBu, hTu⟩, hGT, hmem, hSyn0, hRel0⟩ := hM.const_ok hc hl1 hwf1 hok
    have hclT : (ci.type.instL ls1).ClosedN 0 := VExpr.closedN_instL (hcl.1 c ci hc).2
    have hEqEv := gEval_closed0 H bud env U v M hclT ρ
    have hGis : IsGType H bud env U v (gEval H bud env U v M ρ (ci.type.instL ls1)) := by
      rw [hEqEv]; exact isGType_of_mem_gSortCar H bud env U v hBu hTu
    have hSyn : gSpineSyn H bud env U v M ρ (ci.type.instL ls1) Δ σ := by
      have hLift := (gSpineSyn_liftN H bud env U v M (ci.type.instL ls1) [] ρ [] Δ [] σ []
        rfl (hS.length_eq.2.symm.trans hS.length_eq.1)).mpr (hSyn0 Δ)
      simp only [List.nil_append, List.append_nil, List.length_nil,
        VExpr.liftN_closed hclT] at hLift
      exact hLift
    have hRel1 : gSpineRel H bud env U v M ρ (ci.type.instL ls1) (M c ls1) Δ (.const c ls1) := by
      rw [gSpineRel_of_isGType H bud env U v M hGis, hEqEv]; exact hRel0 Δ
    have hGT' := (gTypeSem_closedN H bud env U v M (pre := []) (suf := ρ) hclT).mpr hGT
    have hmem' : H.mem (M c ls1) (gSpineCar H bud env U v M ρ (ci.type.instL ls1)) := by
      rw [gSpineCar_of_isGType H bud env U v M hGis, hEqEv]; exact hmem
    have h12 : IsDefEqB InBound bud env U v Δ (.const c ls1) (.const c ls2)
        (vExprInstSub σ 0 (ci.type.instL ls1)) := by
      rw [instSub_closed (VExpr.closedN_mono (Nat.zero_le _) hclT)]
      exact .constDF hc hl1 hl2 hwf1 hwf2 hleq hok
    have hRel2 := gSpineRel_closed_isDefEqB H bud env U v M hcl hvPos
      (VExpr.closedN_mono (Nat.zero_le _) hclT) hGT' hmem' hSyn hRel1 h12
    exact ⟨hSyn, hRel1, hRel2,
      (fun _ _ _ _ _ _ hc => nomatch hc), (fun _ _ _ _ _ _ hc => nomatch hc)⟩
  | @appDF Γ0 f1 f2 a1 a2 A B hf ha ihf iha =>
    intro Δ σ ρ hS
    obtain ⟨_, hGTf, hmemf, _⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hf hS.to_envRel
    obtain ⟨_, _, hmema, hTya⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM ha hS.to_envRel
    obtain ⟨hSynf, hrf1, hrf2, _, _⟩ := ihf hS
    obtain ⟨_, hra1, hra2, hPa1, _⟩ := iha hS
    obtain ⟨uA, hwuA, hBuA, hAu, hB⟩ := hGTf
    have hGA := isGType_of_mem_gSortCar H bud env U v hBuA hAu
    rw [gSpineCar_of_isGType H bud env U v M hGA] at hmema
    rw [gSpineRel_of_isGType H bud env U v M hGA] at hra1 hra2
    have haCl : a1.ClosedN σ.length := hS.length_eq.1 ▸ (isDefEqB_closedN hcl ha).1
    have haLw : a1.LevelWF U := (isDefEqB_levelWF hcl ha).1
    have haG : (∃ l, l.WF U ∧ InBound (l.eval v) ∧
        H.mem (gEval H bud env U v M ρ a1) (gSortCar H bud env U v l)) →
        ∀ A0 B0, a1 = .forallE A0 B0 →
          GTypeSem H bud env U v M ρ a1 ∧ gSpineSyn H bud env U v M ρ a1 Δ σ :=
      fun ⟨l, hwl, hBl, hml⟩ A0 B0 hEq => ⟨(hTya l hwl hBl hml).1, hPa1 l hwl hBl hml A0 B0 hEq⟩
    have hSynB0 := hSynf.2.2 [] Δ (gEval H bud env U v M ρ a1) (vExprInstSub σ 0 a1) (.refl _)
      hmema hra1
    have hSynInst : gSpineSyn H bud env U v M ρ (B.inst a1 0) Δ σ := by
      have hmapId : σ.map (·.liftN 0 0) = σ := by
        induction σ with | nil => rfl | cons x xs ih => simp [VExpr.liftN_zero]
      have h1 := gSpineSyn_inst_mp H bud env U v M hcl hvPos haCl haLw haG B [] [] Δ [] rfl
        (.refl _) (hB _ hmema)
        (by simpa only [List.nil_append, List.length_nil, hmapId] using hSynB0)
      simpa only [List.nil_append, List.length_nil, hmapId] using h1
    have hRelApp : ∀ ef ea,
        gSpineRel H bud env U v M ρ (.forallE A B) (gEval H bud env U v M ρ f1) Δ ef →
        gEffRel H bud env U v (gEval H bud env U v M ρ A) (gEval H bud env U v M ρ a1) Δ ea →
        gSpineRel H bud env U v M ρ (B.inst a1 0)
          (gApp H (gEval H bud env U v M ρ f1) (gEval H bud env U v M ρ a1)) Δ (.app ef ea) := by
      intro ef ea hrf hra
      have hInstR := gSpineRel_inst H bud env U v M a1 B [] ρ (hB _ hmema)
        (x := gApp H (gEval H bud env U v M ρ f1) (gEval H bud env U v M ρ a1))
        (Δ := Δ) (e := .app ef ea)
      simp only [List.nil_append, List.length_nil] at hInstR; rw [hInstR]
      by_cases hGPi : IsGType H bud env U v (gEval H bud env U v M ρ (.forallE A B))
      · rw [gSpineCar_of_isGType H bud env U v M hGPi] at hmemf
        rw [gSpineRel_of_isGType H bud env U v M hGPi] at hrf
        obtain ⟨_, w, _, hww, _, hBw, _, hF⟩ :=
          gTypeSem_forallE_of_isGType H bud env U v M hcl hvPos ⟨uA, hwuA, hBuA, hAu, hB⟩ hGPi
        have hGB := isGType_of_mem_gSortCar H bud env U v hBw (hF _ hmema)
        rw [gSpineRel_of_isGType H bud env U v M hGB]
        exact gEffRel_gPi_elim H bud env U v hcl hvPos hwuA hww hBuA hBw hAu hF hmemf hmema hrf hra
      · simp only [gSpineRel] at hrf; rw [ite_eq_right hGPi] at hrf
        have h1 := hrf [] Δ (gEval H bud env U v M ρ a1) ea (.refl _) hmema hra
        simpa [VExpr.liftN_zero] using h1
    exact ⟨hSynInst, hRelApp _ _ hrf1 hra1, hRelApp _ _ hrf2 hra2,
      (fun _ _ _ _ _ _ hc => nomatch hc), (fun _ _ _ _ _ _ hc => nomatch hc)⟩
  | @lamDF Γ0 A1 A2 b1 b2 B u hBu hA hb ihA ihb =>
    intro Δ σ ρ hS
    obtain ⟨h1, h2, h3⟩ := gEval_rel_lamDF H bud env U v hcl hvPos hM hBu hA hb hS ihA ihb
    exact ⟨h1, h2, h3, (fun _ _ _ _ _ _ hc => nomatch hc), (fun _ _ _ _ _ _ hc => nomatch hc)⟩
  | @forallEDF Γ0 A1 A2 B1 B2 u w hBu hBw hA hB ihA ihB =>
    intro Δ σ ρ hS
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      gEval_rel_forallEDF H bud env U v hcl hvPos hM hBu hBw hA hB hS ihA ihB
    exact ⟨h1, h2, h3, (fun _ _ _ _ _ _ _ => h4), (fun _ _ _ _ _ _ _ => h5)⟩
  | @defeq Γ0 a1 a2 A B u hBu hAB he ihAB ihe =>
    intro Δ σ ρ hS
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hS.to_envRel.ctxLevelWF hAB
    obtain ⟨heqAB, _, hmemA, _⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hAB hS.to_envRel
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemA
    have hGA := isGType_of_mem_gSortCar H bud env U v hBu hmemA
    have hGB : IsGType H bud env U v (gEval H bud env U v M ρ B) := heqAB ▸ hGA
    obtain ⟨_, _, hrB, _, hPB⟩ := ihAB hS
    obtain ⟨_, hre1, hre2, hP1, hP2⟩ := ihe hS
    simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwu hBu hmemA] at hrB
    have hSynB : gSpineSyn H bud env U v M ρ B Δ σ := by
      cases B with
      | forallE _ _ => exact hPB u hwu hBu hmemA _ _ rfl
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
        simpa only [gSpineSyn, ← heqAB] using hrB
    rw [gSpineRel_of_isGType H bud env U v M hGA, heqAB,
      ← gSpineRel_of_isGType H bud env U v M hGB] at hre1 hre2
    exact ⟨hSynB, hre1, hre2, hP1, hP2⟩
  | @beta Γ0 A b a B u hBu hA hb ha ihA ihb iha =>
    intro Δ σ ρ hS
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hS.to_envRel.ctxLevelWF hA
    obtain ⟨_, _, hmemA, hTyA⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA hS.to_envRel
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemA
    have hGA := isGType_of_mem_gSortCar H bud env U v hBu hmemA
    have hGA1 := (hTyA u hwu hBu hmemA).1
    have hclA := (isDefEqB_closedN hcl hA).1
    have hlwA := (isDefEqB_levelWF hcl hA).1
    obtain ⟨_, hrA, _, hPA, _⟩ := ihA hS
    simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwu hBu hmemA] at hrA
    have hSynA : gSpineSyn H bud env U v M ρ A Δ σ := by
      cases A with
      | forallE _ _ => exact hPA u hwu hBu hmemA _ _ rfl
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => exact hrA
    obtain ⟨_, _, hmema, hTya⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM ha hS.to_envRel
    rw [gSpineCar_of_isGType H bud env U v M hGA] at hmema
    obtain ⟨_, hra, _, hPa, _⟩ := iha hS
    rw [gSpineRel_of_isGType H bud env U v M hGA] at hra
    have hSub' : GSubRel H bud env U v M Δ (A :: Γ0) (vExprInstSub σ 0 a :: σ)
        (gEval H bud env U v M ρ a :: ρ) :=
      .cons hS hclA hlwA hwu hBu hmemA hGA1 hSynA hmema hra
    obtain ⟨hSynB, hrb, _, hPb, _⟩ := ihb hSub'
    obtain ⟨_, hGTb, _, hTyb⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hb hSub'.to_envRel
    have hBetaSem := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
      (.beta hBu hA hb ha) hS.to_envRel).1
    have haCl : a.ClosedN σ.length := hS.length_eq.1 ▸ (isDefEqB_closedN hcl ha).1
    have haLw : a.LevelWF U := (isDefEqB_levelWF hcl ha).1
    have haG : (∃ l, l.WF U ∧ InBound (l.eval v) ∧
        H.mem (gEval H bud env U v M ρ a) (gSortCar H bud env U v l)) →
        ∀ A0 B0, a = .forallE A0 B0 →
          GTypeSem H bud env U v M ρ a ∧ gSpineSyn H bud env U v M ρ a Δ σ :=
      fun ⟨l, hwl, hBl, hml⟩ A0 B0 hEq => ⟨(hTya l hwl hBl hml).1, hPa l hwl hBl hml A0 B0 hEq⟩
    have hmapId : σ.map (·.liftN 0 0) = σ := by
      induction σ with | nil => rfl | cons x xs ih => simp [VExpr.liftN_zero]
    have hSynInst : gSpineSyn H bud env U v M ρ (B.inst a 0) Δ σ := by
      have h1 := gSpineSyn_inst_mp H bud env U v M hcl hvPos haCl haLw haG B [] [] Δ [] rfl
        (.refl _) hGTb (by simpa only [List.nil_append, List.length_nil, hmapId] using hSynB)
      simpa only [List.nil_append, List.length_nil, hmapId] using h1
    have hclb : b.ClosedN (σ.length + 1) := by
      simpa [List.length_cons, hS.length_eq.1] using (isDefEqB_closedN hcl hb).1
    have hclB : B.ClosedN (σ.length + 1) := by
      simpa [List.length_cons, hS.length_eq.1] using
        isDefEqB_closedN_type InBound bud env U v hcl (.cons hS.to_envRel.ctxClosed hclA) hb
    have hRelRhs : gSpineRel H bud env U v M ρ (B.inst a 0)
        (gEval H bud env U v M ρ (.app (.lam A b) a)) Δ (vExprInstSub σ 0 (b.inst a 0)) := by
      have hInstR := gSpineRel_inst H bud env U v M a B [] ρ hGTb
        (x := gEval H bud env U v M ρ (.app (.lam A b) a))
        (Δ := Δ) (e := vExprInstSub σ 0 (b.inst a 0))
      simp only [List.nil_append, List.length_nil] at hInstR; rw [hInstR]
      rw [hBetaSem, gEval_inst0 H bud env U v M, instSub_inst0 hclb haCl]
      exact hrb
    have hBetaSyn := isDefEqB_instSub_of_gSubRel H bud env U v hcl hS (.beta hBu hA hb ha)
    have hGTinst := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
      (.beta hBu hA hb ha) hS.to_envRel).2.1
    have hMemInst := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
      (.beta hBu hA hb ha) hS.to_envRel).2.2.1
    have hclBinst : (B.inst a 0).ClosedN σ.length :=
      VExpr.closedN_inst hclB (by simpa [Nat.sub_zero] using haCl) (Nat.zero_le _)
    have hRelLhs := gSpineRel_closed_isDefEqB H bud env U v M hcl hvPos hclBinst hGTinst hMemInst
      hSynInst hRelRhs (.symm hBetaSyn)
    refine ⟨hSynInst, hRelLhs, hRelRhs, (fun _ _ _ _ _ _ hc => nomatch hc),
      fun l hwl hBl hM1 A0 B0 hEq => ?_⟩
    have hMb : H.mem (gEval H bud env U v M (gEval H bud env U v M ρ a :: ρ) b)
        (gSortCar H bud env U v l) := by rwa [← gEval_inst0 H bud env U v M, ← hBetaSem]
    cases b with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hEq ⊢
        simp only [gEval, List.getD_cons_zero] at hMb
        exact hPa l hwl hBl hMb A0 B0 hEq
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hEq; cases hEq
    | sort _ | const _ _ | app _ _ | lam _ _ => cases hEq
    | forallE A' B' =>
      have hGTb' := (hTyb l hwl hBl hMb).1
      have h1 := gSpineSyn_inst_mp H bud env U v M hcl hvPos haCl haLw haG (.forallE A' B') [] []
        Δ [] rfl (.refl _) hGTb'
        (by simpa only [List.nil_append, List.length_nil, hmapId] using
          hPb l hwl hBl hMb A' B' rfl)
      simpa only [List.nil_append, List.length_nil, hmapId] using h1
  | @eta Γ0 f A B u hBu hf hA ihf _ =>
    intro Δ σ ρ hS
    obtain ⟨_, hGTf, hmemf, _⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hf hS.to_envRel
    have hEtaSem := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
      (.eta hBu hf hA) hS.to_envRel).1
    obtain ⟨hSynf, hrf, _, hPf, _⟩ := ihf hS
    have hEtaSyn := isDefEqB_instSub_of_gSubRel H bud env U v hcl hS (.eta hBu hf hA)
    have hclPi : (VExpr.forallE A B).ClosedN σ.length :=
      hS.length_eq.1 ▸ isDefEqB_closedN_type InBound bud env U v hcl hS.to_envRel.ctxClosed hf
    have hRelLam := gSpineRel_closed_isDefEqB H bud env U v M hcl hvPos hclPi hGTf hmemf hSynf hrf
      (.symm hEtaSyn)
    exact ⟨hSynf, hEtaSem.symm ▸ hRelLam, hEtaSem.symm ▸ hrf,
      (fun _ _ _ _ _ _ hc => nomatch hc),
      (fun l hwl hBl hM1 A0 B0 hc => hPf l hwl hBl (hEtaSem ▸ hM1) A0 B0 hc)⟩
  | @proofIrrel Γ0 p h1 h2 hp hh1 hh2 ihp ih1 ih2 =>
    intro Δ σ ρ hS
    have heq := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM
      (.proofIrrel hp hh1 hh2) hS.to_envRel).1
    obtain ⟨hSyn, hr1, _, hP1, _⟩ := ih1 hS
    obtain ⟨_, hr2, _, hP2, _⟩ := ih2 hS
    exact ⟨hSyn, hr1, heq.symm ▸ hr2, hP1,
      (fun l hwl hBl hM1 A0 B0 hc => hP2 l hwl hBl (heq ▸ hM1) A0 B0 hc)⟩
  | @extra Γ0 df ls hdf hl hwf hok =>
    intro Δ σ ρ hS
    obtain ⟨heq, ⟨u, _, hBu, hTu⟩, _, _, _, hPL, hPR, hSyn0, hRelL, hRelR⟩ :=
      hM.defeq_ok hdf hl hwf hok
    have hclD := hcl.2 df hdf
    have hclL : (df.lhs.instL ls).ClosedN 0 := VExpr.closedN_instL hclD.1.2
    have hclR : (df.rhs.instL ls).ClosedN 0 := VExpr.closedN_instL hclD.2.1.2
    have hclT : (df.type.instL ls).ClosedN 0 := VExpr.closedN_instL hclD.2.2.2
    have hEqT := gEval_closed0 H bud env U v M hclT ρ
    have hGis : IsGType H bud env U v (gEval H bud env U v M ρ (df.type.instL ls)) := by
      rw [hEqT]; exact isGType_of_mem_gSortCar H bud env U v hBu hTu
    have hSyn : gSpineSyn H bud env U v M ρ (df.type.instL ls) Δ σ := by
      have hLift := (gSpineSyn_liftN H bud env U v M (df.type.instL ls) [] ρ [] Δ [] σ []
        rfl (hS.length_eq.2.symm.trans hS.length_eq.1)).mpr (hSyn0 Δ)
      simp only [List.nil_append, List.append_nil, List.length_nil,
        VExpr.liftN_closed hclT] at hLift
      exact hLift
    have hRL : gSpineRel H bud env U v M ρ (df.type.instL ls)
        (gEval H bud env U v M ρ (df.lhs.instL ls)) Δ (vExprInstSub σ 0 (df.lhs.instL ls)) := by
      rw [gSpineRel_of_isGType H bud env U v M hGis, hEqT,
        gEval_closed0 H bud env U v M hclL ρ,
        instSub_closed (VExpr.closedN_mono (Nat.zero_le _) hclL)]
      exact hRelL Δ
    have hRR : gSpineRel H bud env U v M ρ (df.type.instL ls)
        (gEval H bud env U v M ρ (df.lhs.instL ls)) Δ (vExprInstSub σ 0 (df.rhs.instL ls)) := by
      rw [gSpineRel_of_isGType H bud env U v M hGis, hEqT,
        gEval_closed0 H bud env U v M hclL ρ, heq,
        instSub_closed (VExpr.closedN_mono (Nat.zero_le _) hclR)]
      exact hRelR Δ
    refine ⟨hSyn, hRL, hRR, fun _ _ _ _ A0 B0 hEq => ?_, fun _ _ _ _ A0 B0 hEq => ?_⟩
    · have hLift := (gSpineSyn_liftN H bud env U v M (df.lhs.instL ls) [] ρ [] Δ [] σ []
        rfl (hS.length_eq.2.symm.trans hS.length_eq.1)).mpr (hPL A0 B0 hEq Δ)
      simp only [List.nil_append, List.append_nil, List.length_nil,
        VExpr.liftN_closed hclL] at hLift
      exact hLift
    · have hLift := (gSpineSyn_liftN H bud env U v M (df.rhs.instL ls) [] ρ [] Δ [] σ []
        rfl (hS.length_eq.2.symm.trans hS.length_eq.1)).mpr (hPR A0 B0 hEq Δ)
      simp only [List.nil_append, List.append_nil, List.length_nil,
        VExpr.liftN_closed hclR] at hLift
      exact hLift

/-! ## 3. Identity Substitution from `CtxWfB Γ` & 13-Rule CR/Injectivity/Disjointness -/

private theorem idSub_succ_eq (n : Nat) :
    idSub (n + 1) = .bvar 0 :: (idSub n).map (·.liftN 1 0) := by
  apply List.ext_getElem (by simp [idSub_length])
  intro i hi1 hi2
  cases i with
  | zero =>
    have h1 := idSub_getElem? (n := n + 1) (i := 0) (Nat.zero_lt_succ n)
    rw [List.getElem?_eq_getElem hi1] at h1; injection h1
  | succ j =>
    have hj : j < n := by simp [idSub_length] at hi1; omega
    have h1 := idSub_getElem? (n := n + 1) (i := j + 1) (Nat.succ_lt_succ hj)
    have h2 := idSub_getElem? (n := n) (i := j) hj
    rw [List.getElem?_eq_getElem hi1] at h1
    simp only [List.getElem_cons_succ, List.getElem_map]
    rw [List.getElem?_eq_getElem (by simpa [idSub_length] using hj)] at h2
    injection h1 with h1'; injection h2 with h2'
    rw [h1', h2']; simp [VExpr.liftN]

/-- Identity Kripke substitution `GSubRel Γ Γ (idSub Γ.length) ρ0` for ANY well-formed 13-rule
context `CtxWfB Γ` (via `gEffRefl` on `bvar0TmSyn`)! -/
theorem gSubRel_id_of_ctxWfB {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} (hwf : CtxWfB InBound bud env U v Γ) :
    ∃ ρ, GSubRel H bud env U v M Γ Γ (idSub Γ.length) ρ := by
  induction hwf with
  | nil => exact ⟨[], .nil⟩
  | @cons Γ0 A u hwf0 hBu hA ih =>
    obtain ⟨ρ0, hS0⟩ := ih
    have hwu := isDefEqB_levelWF_type InBound bud env U v hcl hS0.to_envRel.ctxLevelWF hA
    have hclA := (isDefEqB_closedN hcl hA).1
    have hlwA := (isDefEqB_levelWF hcl hA).1
    obtain ⟨_, _, hmemA, hTyA⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA hS0.to_envRel
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu hBu] at hmemA
    have hGA1 := (hTyA u hwu hBu hmemA).1
    obtain ⟨_, hrA, _, hPA, _⟩ :=
      gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hA hS0
    simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwu hBu hmemA] at hrA
    have hIdA : vExprInstSub (idSub Γ0.length) 0 A = A :=
      instSub_idSub (k := 0) (by simpa using hclA)
    have hSynA : gSpineSyn H bud env U v M ρ0 A Γ0 (idSub Γ0.length) := by
      cases A with
      | forallE _ _ => exact hPA u hwu hBu hmemA _ _ rfl
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => exact hrA
    have hGTa := mem_gSortCar_isGTypeAt H bud env U v hmemA
    have hGA := isGType_of_mem_gSortCar H bud env U v hBu hmemA
    obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyAs, _, _, _, _, hreflA⟩ := hGTa
    have hAs : decKSet H synA Γ0 A := by rwa [hIdA, hAeq, gSyn_gType] at hrA
    let Q0 := bvar0TmSyn InBound bud env U v Γ0 (decKSet H synA)
    have hQ0 := isTmSyn_bvar0 InBound bud env U v hcl hBu hTyAs (Δ0 := Γ0)
    have hEqQ0 : decKSet H (encKSet H Q0) = Q0 := by
      funext Δ0 e0; exact propext (decKSet_encKSet H Q0 Δ0 e0)
    let x0 := gEffRefl H bud env U v (gEval H bud env U v M ρ0 A) (encKSet H Q0)
    have hx0 : H.mem x0 (gEffCar H bud env U v (gEval H bud env U v M ρ0 A)) :=
      gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H Q0)
    have hRel0 : gEffRel H bud env U v (gEval H bud env U v M ρ0 A) x0 (A :: Γ0) (.bvar 0) := by
      change gEffRel H bud env U v (gEval H bud env U v M ρ0 A)
        (gEffRefl H bud env U v (gEval H bud env U v M ρ0 A) (encKSet H Q0)) _ _
      rw [gEffRel_of_isGType H bud env U v hGA, gEffRefl_of_isGType H bud env U v hGA,
        hAeq, gRelMap_gType, gReflMap_gType]
      exact (hreflA (encKSet H Q0) (encKSet_mem_powerset H Q0)).2
        (hEqQ0.symm ▸ hQ0) _ _ ((decKSet_encKSet H Q0 _ _).mpr (bvar0TmSyn_self _ _ _ _ _ hAs))
    have hS0w := hS0.weaken_ctxConv H bud env U v hcl hvPos (pre := [A]) (.refl (A :: Γ0))
    have hSynAw := gSpineSyn_weaken_ctxConv H bud env U v M hcl hvPos
      (hS0.length_eq.1 ▸ hclA) hGA1 (pre := [A]) (.refl (A :: Γ0)) hSynA
    refine ⟨x0 :: ρ0, ?_⟩
    rw [List.length_cons, idSub_succ_eq]
    exact .cons hS0w hclA hlwA hwu hBu hmemA hGA1 hSynAw hx0 hRel0

/-- `TyEqGen` semantic soundness on `CtxWfB Γ`: `TyEqGen w Γ A1 A2` implies
`gEval ρ A1 = gEval ρ A2` for ANY `GEnvRel Γ ρ`! -/
theorem tyEqGen_gEval_eq {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {ρ : List H.Val} {w : VLevel} {A1 A2 : VExpr}
    (hG : GEnvRel H bud env U v M Γ ρ)
    (h : TyEqGen InBound bud env U v w Γ A1 A2) :
    gEval H bud env U v M ρ A1 = gEval H bud env U v M ρ A2 := by
  induction h with
  | base hb =>
    obtain ⟨_, _, _, hd⟩ := hb
    exact (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hd hG).1
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Unconditional 13-Rule `Sort` Injectivity on `CtxWfB Γ` (`0` Church-Rosser!)**:
`TyEqGen w Γ (.sort l1) (.sort l2) → l1.Equiv l2`! -/
theorem isDefEqB_sort_inj_wf {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {w l1 l2 : VLevel}
    (hwf : CtxWfB InBound bud env U v Γ)
    (h : TyEqGen InBound bud env U v w Γ (.sort l1) (.sort l2)) :
    l1.Equiv l2 := by
  obtain ⟨ρ, hS⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
  have heq := tyEqGen_gEval_eq H bud env U v hcl hvPos hM hS.to_envRel h
  exact gSort_inj_lvl H bud env U v heq

/-- **Unconditional 13-Rule `forallE`-vs-`sort` Disjointness on `CtxWfB Γ` (`0` Church-Rosser!)**:
`¬ TyEqGen w Γ (.forallE A B) (.sort l)`! -/
theorem isDefEqB_pi_sort_disj_wf {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {w l : VLevel} {A B : VExpr}
    (hwf : CtxWfB InBound bud env U v Γ)
    (h : TyEqGen InBound bud env U v w Γ (.forallE A B) (.sort l)) :
    False := by
  obtain ⟨ρ, hS⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
  have heq := tyEqGen_gEval_eq H bud env U v hcl hvPos hM hS.to_envRel h
  exact gPi_ne_gSort H bud env U v _ _ l heq

/-- **Unconditional 13-Rule Π-Domain & Π-Codomain Injectivity on `CtxWfB Γ` (`0` Church-Rosser!)**:
if `TyEqGen w Γ (.forallE A1 B1) (.forallE A2 B2)` and `DefEqsPiInvB`, then:
`∃ u1 w1, u1.WF U ∧ w1.WF U ∧ InBound (u1.eval v) ∧ InBound (w1.eval v) ∧
  TyEqGen u1 Γ A1 A2 ∧ TyEqGen w1 (A1 :: Γ) B1 B2`! -/
theorem isDefEqB_pi_inj_wf {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hPiB : DefEqsPiInvB InBound bud env)
    {Γ : List VExpr} {w : VLevel} {A1 B1 A2 B2 : VExpr}
    (hwf : CtxWfB InBound bud env U v Γ)
    (h : TyEqGen InBound bud env U v w Γ (.forallE A1 B1) (.forallE A2 B2)) :
    ∃ u1 w1, u1.WF U ∧ w1.WF U ∧ InBound (u1.eval v) ∧ InBound (w1.eval v) ∧
      TyEqGen InBound bud env U v u1 Γ A1 A2 ∧
      TyEqGen InBound bud env U v w1 (A1 :: Γ) B1 B2 := by
  obtain ⟨ρ, hS⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
  have hPiEq := tyEqGen_gEval_eq H bud env U v hcl hvPos hM hS.to_envRel h
  obtain ⟨hSynEq, hBodyEq⟩ := gPi_inj_syn_body H bud env U v hPiEq
  -- Extract well-typedness of `A1, B1` and `A2, B2` via 13-rule `isDefEqB_pi_inv_both`!
  obtain ⟨_, _, _, hT1⟩ := h.hasType_l
  obtain ⟨_, _, _, hT2⟩ := h.refl_r.hasType_l
  obtain ⟨u1, w1, hBu1, hBw1, hA1, hB1⟩ := (isDefEqB_pi_inv_both hcl hPiB hT1).1 A1 B1 rfl
  obtain ⟨u2, w2, hBu2, hBw2, hA2, hB2⟩ := (isDefEqB_pi_inv_both hcl hPiB hT2).1 A2 B2 rfl
  have hwu1 := isDefEqB_levelWF_type InBound bud env U v hcl hS.to_envRel.ctxLevelWF hA1
  have hwu2 := isDefEqB_levelWF_type InBound bud env U v hcl hS.to_envRel.ctxLevelWF hA2
  have hclA1 := (isDefEqB_closedN hcl hA1).1
  have hlwA1 := (isDefEqB_levelWF hcl hA1).1
  have hclA2 := (isDefEqB_closedN hcl hA2).1
  have hww1 := isDefEqB_levelWF_type InBound bud env U v hcl
    (.cons hS.to_envRel.ctxLevelWF hlwA1) hB1
  have hww2 := isDefEqB_levelWF_type InBound bud env U v hcl
    (.cons hS.to_envRel.ctxLevelWF (isDefEqB_levelWF hcl hA2).1) hB2
  -- Semantic membership of `A1, A2`
  obtain ⟨_, _, hmA1, hTyA1⟩ :=
    gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA1 hS.to_envRel
  obtain ⟨_, _, hmA2, _⟩ :=
    gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA2 hS.to_envRel
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu1 hBu1] at hmA1
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu2 hBu2] at hmA2
  -- Syntactic gluing of `A1` and `A2` at `idSub Γ.length`
  have hrA1 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hA1 hS).2.1
  have hrA2 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hA2 hS).2.1
  simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwu1 hBu1 hmA1,
    instSub_idSub (k := 0) (by simpa using hclA1)] at hrA1
  simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwu2 hBu2 hmA2,
    instSub_idSub (k := 0) (by simpa using hclA2)] at hrA2
  rw [← hSynEq] at hrA2
  -- Domain `TyEqGen u1 Γ A1 A2`!
  have hGTa1 := mem_gSortCar_isGTypeAt H bud env U v hmA1
  have hGA1 := isGType_of_mem_gSortCar H bud env U v hBu1 hmA1
  obtain ⟨_, _, _, synA1, _, _, _, _, hA1eq, _, _, hTyAs1, _, _, _, _, hreflA1⟩ := hGTa1
  rw [hA1eq, gSyn_gType] at hrA1 hrA2
  have hDom : TyEqGen InBound bud env U v u1 Γ A1 A2 := hTyAs1.2.2.2.1 Γ A1 A2 hrA1 hrA2
  -- Codomain `TyEqGen w1 (A1 :: Γ) B1 B2` via `gPiBodySyn` on reflected `bvar 0`!
  have hFor1 : HasTypeB InBound bud env U v Γ (.forallE A1 B1) (.sort (.imax u1 w1)) :=
    .forallEDF hBu1 hBw1 hA1 hB1
  have hFor2 : HasTypeB InBound bud env U v Γ (.forallE A2 B2) (.sort (.imax u2 w2)) :=
    .forallEDF hBu2 hBw2 hA2 hB2
  have hSynP1 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hFor1 hS).2.2.2.1
    (.imax u1 w1) ⟨hwu1, hww1⟩ (inBound_imax H hBu1 hBw1)
    (by have := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hFor1 hS.to_envRel).2.2.1
        simpa only [gSpineCar, gEval,
          gEffCar_gSort H bud env U v (l := .imax u1 w1) ⟨hwu1, hww1⟩
            (inBound_imax H hBu1 hBw1)] using this)
    A1 B1 rfl
  have hSynP2 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hFor2 hS).2.2.2.1
    (.imax u2 w2) ⟨hwu2, hww2⟩ (inBound_imax H hBu2 hBw2)
    (by have := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hFor2 hS.to_envRel).2.2.1
        simpa only [gSpineCar, gEval,
          gEffCar_gSort H bud env U v (l := .imax u2 w2) ⟨hwu2, hww2⟩
            (inBound_imax H hBu2 hBw2)] using this)
    A2 B2 rfl
  -- Reflect `bvar 0` in `A1 :: Γ`!
  let Q0 := bvar0TmSyn InBound bud env U v Γ (decKSet H synA1)
  have hQ0 := isTmSyn_bvar0 InBound bud env U v hcl hBu1 hTyAs1 (Δ0 := Γ)
  have hEqQ0 : decKSet H (encKSet H Q0) = Q0 := by
    funext Δ0 e0; exact propext (decKSet_encKSet H Q0 Δ0 e0)
  let x0 := gEffRefl H bud env U v (gEval H bud env U v M ρ A1) (encKSet H Q0)
  have hx0 : H.mem x0 (gEffCar H bud env U v (gEval H bud env U v M ρ A1)) :=
    gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H Q0)
  have hRel0 : gEffRel H bud env U v (gEval H bud env U v M ρ A1) x0 (A1 :: Γ) (.bvar 0) := by
    change gEffRel H bud env U v (gEval H bud env U v M ρ A1)
      (gEffRefl H bud env U v (gEval H bud env U v M ρ A1) (encKSet H Q0)) _ _
    rw [gEffRel_of_isGType H bud env U v hGA1, gEffRefl_of_isGType H bud env U v hGA1,
      hA1eq, gRelMap_gType, gReflMap_gType]
    exact (hreflA1 (encKSet H Q0) (encKSet_mem_powerset H Q0)).2
      (hEqQ0.symm ▸ hQ0) _ _ ((decKSet_encKSet H Q0 _ _).mpr (bvar0TmSyn_self _ _ _ _ _ hrA1))
  -- Both `B1` and `B2` lie in `gPiBodySyn S1 F1 Γ`!
  have hclB1 : B1.ClosedN (Γ.length + 1) := by
    simpa [List.length_cons] using (isDefEqB_closedN hcl hB1).1
  have hclB2 : B2.ClosedN (Γ.length + 1) := by
    simpa [List.length_cons] using (isDefEqB_closedN hcl hB2).1
  have hB1m : H.mem (gEval H bud env U v M (x0 :: ρ) B1) (gSortCar H bud env U v w1) := by
    have h1 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hB1
      (.cons hS.to_envRel hclA1 hlwA1 hwu1 hBu1 hmA1 (hTyA1 u1 hwu1 hBu1 hmA1).1 hx0)).2.2.1
    simpa only [gSpineCar, gEval, gEffCar_gSort H bud env U v hww1 hBw1] using h1
  have hB1in : decKSet H (gSyn H (gEval H bud env U v M (x0 :: ρ) B1)) (A1 :: Γ) B1 := by
    have h1 := hSynP1.2.2 [A1] (A1 :: Γ) x0 (.bvar 0) (.refl _) hx0 hRel0
    have hGB1 := isGType_of_mem_gSortCar H bud env U v hBw1 hB1m
    have h2 := gSpineSyn_of_isGType H bud env U v M hGB1 h1
    simp only [List.length_singleton] at h2
    rw [← idSub_succ_eq, instSub_idSub (k := 0) (by simpa using hclB1)] at h2
    exact h2
  have hB2body : decKSet H (gPiBodySyn H bud env U v (gEval H bud env U v M ρ A2)
      (fun x => gEval H bud env U v M (x :: ρ) B2)) Γ B2 := by
    rw [gPiBodySyn, decKSet_encKSet]
    intro pre Δ' x ea hcc hx hea
    have h1 := hSynP2.2.2 pre Δ' x ea hcc hx hea
    have hB2m : H.mem (gEval H bud env U v M (x :: ρ) B2) (gSortCar H bud env U v w2) := by
      have hGTa2 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hA2 hS.to_envRel).2.2.2
        u2 hwu2 hBu2 hmA2 |>.1
      have h2 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hB2
        (.cons hS.to_envRel hclA2 (isDefEqB_levelWF hcl hA2).1 hwu2 hBu2 hmA2 hGTa2 hx)).2.2.1
      simpa only [gSpineCar, gEval, gEffCar_gSort H bud env U v hww2 hBw2] using h2
    have hGB2 := isGType_of_mem_gSortCar H bud env U v hBw2 hB2m
    have h2 := gSpineSyn_of_isGType H bud env U v M hGB2 h1
    have hclB2a : B2.ClosedN (1 + (idSub Γ.length).length) := by
      rw [idSub_length, Nat.add_comm]; exact hclB2
    have hclB2b : B2.ClosedN (0 + ((idSub Γ.length).map (·.liftN pre.length 0)).length + 1) := by
      rw [List.length_map, idSub_length, Nat.zero_add]; exact hclB2
    have hclB2c : B2.ClosedN (1 + Γ.length) := by rw [Nat.add_comm]; exact hclB2
    rw [instSub_cons hclB2b, instSub_liftN_map hclB2a, instSub_idSub (k := 1) hclB2c] at h2
    exact h2
  rw [← hBodyEq, gPiBodySyn, decKSet_encKSet] at hB2body
  have hB2in := hB2body [A1] (A1 :: Γ) x0 (.bvar 0) (.refl _) hx0 hRel0
  simp only [List.length_singleton, vExpr_liftN_1_1_inst_bvar0] at hB2in
  obtain ⟨_, _, _, synB1, _, _, _, _, hB1eq, _, _, hTyB1, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hB1m
  rw [hB1eq, gSyn_gType] at hB1in hB2in
  exact ⟨u1, w1, hwu1, hww1, hBu1, hBw1, hDom, hTyB1.2.2.2.1 (A1 :: Γ) B1 B2 hB1in hB2in⟩

end FundThmSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 gEval_sound_sem_isDefEqB
#assert_std3 gEval_sound_rel_isDefEqB
#assert_std3 gSubRel_id_of_ctxWfB
#assert_std3 tyEqGen_gEval_eq
#assert_std3 isDefEqB_sort_inj_wf
#assert_std3 isDefEqB_pi_sort_disj_wf
#assert_std3 isDefEqB_pi_inj_wf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
