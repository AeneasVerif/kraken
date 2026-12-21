/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqRec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Step 6 (`Eq.{u}`) Tag-Separation & `hIndInj`
(`SingleFile/UnivKissat10TailGEnvEqSep`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) tag-separation (`hPiInd`, `hSortInd`)
and full universe-level/parameter/index injectivity (`hIndInj`) for `vNameEq`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqSep

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqRec

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvEqSep leaked arch imports: {arch.toList}"

public section

section EqSepSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)
variable (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-- Exact evaluation & subterm typing extraction for any well-typed `Eq.{u} eα ea eb`! -/
theorem gEq_apps_eval_exact {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hMEq : ∀ l, M vNameEq [l] = gEqVal H bud env U v l)
    {Γ : List VExpr} {e : VExpr} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
      (VExpr.apps (.const vNameEq ls) args)) :
    ∃ (u : VLevel) (eα ea eb : VExpr),
      ls = [u] ∧ args = [eα, ea, eb] ∧ u.WF U ∧ InBound (u.eval v + 1) ∧
      HasTypeB InBound bud env U v Γ eα (.sort u) ∧
      HasTypeB InBound bud env U v Γ ea eα ∧
      HasTypeB InBound bud env U v Γ eb eα ∧
      ∀ ρ0, GSubRel H bud env U v M Γ Γ (idSub Γ.length) ρ0 →
        gEval H bud env U v M ρ0 (VExpr.apps (.const vNameEq ls) args) =
          gEqApp H bud env U v u (gEval H bud env U v M ρ0 eα)
            (gEval H bud env U v M ρ0 ea) (gEval H bud env U v M ρ0 eb) := by
  have hcF : env.constants vNameEq =
      some ⟨1, VExpr.foralls [.sort (.param 0), .bvar 0, .bvar 1] (.sort .zero)⟩ := hcEq
  obtain ⟨hLenA, hLenL, hWfL, u0, hTyApp⟩ :=
    apps_const_args_len_eq_of_hasTypeCastB H bud env U v hcl hvPos hM hSyn hwf hcF hT
  rcases ls with _ | ⟨u, _ | _⟩ <;> simp at hLenL
  rcases args with _ | ⟨eα, _ | ⟨ea, _ | ⟨eb, _ | _⟩⟩⟩ <;> simp at hLenA
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  obtain ⟨ρ, hS⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwfB
  have hwu : u.WF U := hWfL u (by simp)
  simp only [VExpr.apps, List.foldl_cons, List.foldl_nil] at hTyApp
  obtain ⟨A3, B3, hf2, hb3, _⟩ :=
    (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hTyApp hS.to_envRel).1.2.2.2.1 _ _ rfl
  obtain ⟨A2, B2, hf1, ha2, _⟩ :=
    (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hf2 hS.to_envRel).1.2.2.2.1 _ _ rfl
  obtain ⟨A1, B1, hf0, hα1, _⟩ :=
    (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hf1 hS.to_envRel).1.2.2.2.1 _ _ rfl
  obtain ⟨hHdExact, _, _⟩ :=
    (hasTypeB_const_exact H bud env U v hcl hvPos hM hSyn hcEq hf0).1 rfl
  simp only [vEqType, VExpr.instL, VLevel.inst, List.getD_cons_zero] at hHdExact
  have hSemHd := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hHdExact hS.to_envRel
  obtain ⟨uS, _, hBuS, hSortIn, _⟩ := hSemHd.2.1
  have hGtS := mem_gSortCar_isGTypeAt H bud env U v hSortIn
  have hBus : InBound (u.eval v + 1) := by
    obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ := hGtS
    simp only [gEval] at hEq; unfold gSort at hEq
    have hL := congrArg (gLvl H) hEq
    rw [gLvl_gType, gLvl_gType] at hL
    have heq := (encLvlSet_inj H hL (.succ u)).mp (VLevel.equiv_refl _)
    have hEv : uS.eval v = u.eval v + 1 := by simpa [VLevel.eval] using heq v
    exact hEv ▸ hBuS
  have hTransfer : ∀ {A B A' B' x},
      SpineTyEq InBound bud env U v Γ (.forallE A B) (.forallE A' B') →
      HasTypeB InBound bud env U v Γ x A → HasTypeB InBound bud env U v Γ x A' := by
    intro A B A' B' x hU hx
    cases hU with
    | ofTy _ hPiEq =>
      obtain ⟨_, _, _, _, hBA, _, hAEq, _⟩ :=
        isDefEqB_pi_inj_wf H bud env U v hcl hvPos hM hSyn.pi_inv hwfB hPiEq
      exact hAEq.transfer_isDefEqB hBA hx
    | forallE hBA hAEq _ => exact hAEq.transfer_isDefEqB hBA hx
  have hαT : HasTypeB InBound bud env U v Γ eα (.sort u) :=
    hTransfer (isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hf0 hHdExact) hα1
  have hf1' : HasTypeB InBound bud env U v Γ (.app (.const vNameEq [u]) eα)
      (.forallE eα (.forallE (eα.liftN 1 0) (.sort .zero))) := by
    simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using IsDefEqB.appDF hHdExact hαT
  have haT : HasTypeB InBound bud env U v Γ ea eα :=
    hTransfer (isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hf1 hf1') ha2
  have hL1 : (eα.liftN 1 0).inst ea 0 = eα := VExpr.inst_liftN eα ea 0
  have hf2' : HasTypeB InBound bud env U v Γ (.app (.app (.const vNameEq [u]) eα) ea)
      (.forallE eα (.sort .zero)) := by
    simpa [HasTypeB, VExpr.inst, hL1] using IsDefEqB.appDF hf1' haT
  have hbT : HasTypeB InBound bud env U v Γ eb eα :=
    hTransfer (isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hf2 hf2') hb3
  refine ⟨u, eα, ea, eb, rfl, rfl, hwu, hBus, hαT, haT, hbT, fun ρ0 hS0 => ?_⟩
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBus
  have hSemα := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hαT hS0.to_envRel
  have hSema := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM haT hS0.to_envRel
  have hSemb := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hbT hS0.to_envRel
  have hαM : H.mem (gEval H bud env U v M ρ0 eα) (gEffCar H bud env U v
    (gSort H bud env U v u)) := by
    simpa [gSpineCar, gEval] using hSemα.2.2.1
  have hαSort : H.mem (gEval H bud env U v M ρ0 eα) (gSortCar H bud env U v u) :=
    (gEffCar_gSort H bud env U v hwu hBu) ▸ hαM
  have hIsα := isGType_of_mem_gSortCar H bud env U v hBu hαSort
  have haM : H.mem (gEval H bud env U v M ρ0 ea)
      (gEffCar H bud env U v (gEval H bud env U v M ρ0 eα)) := by
    simpa [gSpineCar_of_isGType H bud env U v M hIsα] using hSema.2.2.1
  have hbM : H.mem (gEval H bud env U v M ρ0 eb)
      (gEffCar H bud env U v (gEval H bud env U v M ρ0 eα)) := by
    simpa [gSpineCar_of_isGType H bud env U v M hIsα] using hSemb.2.2.1
  simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMEq, gEqVal]
  rw [gApp_gLam H bud env U v hαM, gApp_gLam H bud env U v haM, gApp_gLam H bud env U v hbM]

/-- Exact `hPiInd` discharge for `I = vNameEq`! -/
theorem gEq_pi_ind_disj {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hMEq : ∀ l, M vNameEq [l] = gEqVal H bud env U v l)
    {Γ : List VExpr} {e A B : VExpr} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hPi : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (hI : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
      (VExpr.apps (.const vNameEq ls) args)) : False := by
  obtain ⟨u, eα, ea, eb, rfl, rfl, _, _, _, _, _, hEv⟩ :=
    gEq_apps_eval_exact H bud env U v hcl hvPos hM hSyn hcEq hMEq hwf hI
  exact pi_ind_disj_of_eval_ne_gPi H bud env U v hcl hvPos hM hSyn hwf hPi hI fun ρ0 hS0 => by
    rw [hEv ρ0 hS0]; exact gPropInd_ne_gPi H bud env U v _ _ _ _

/-- Exact `hSortInd` discharge for `I = vNameEq`! -/
theorem gEq_sort_ind_disj {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hMEq : ∀ l, M vNameEq [l] = gEqVal H bud env U v l)
    {Γ : List VExpr} {u' : VLevel} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hI : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
      (VExpr.apps (.const vNameEq ls) args)) : False := by
  obtain ⟨u, eα, ea, eb, rfl, rfl, _, _, _, _, _, hEv⟩ :=
    gEq_apps_eval_exact H bud env U v hcl hvPos hM hSyn hcEq hMEq hwf hI
  exact sort_ind_disj_of_eval_ne_gSort H bud env U v hcl hvPos hM hSyn hwf hI fun ρ0 hS0 => by
    rw [hEv ρ0 hS0]; exact gPropInd_ne_gSort H bud env U v _ _ _

/-- Exact `hIndInj` discharge for `I = vNameEq`: recovers `u1.Equiv u2`, `α1 ≡ α2`, `a1 ≡ a2`,
`b1 ≡ b2` directly from `gEqPayload` injectivity! -/
theorem gEq_ind_inj {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hMEq : ∀ l, M vNameEq [l] = gEqVal H bud env U v l)
    {Γ : List VExpr} {x : VExpr}
    {us1 us2 : List VLevel} {ps1 ps2 idxs1 idxs2 : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hP1 : ps1.length = 2) (hI1 : idxs1.length = 1)
    (hP2 : ps2.length = 2) (hI2 : idxs2.length = 1)
    (hx1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const vNameEq us1) (ps1 ++ idxs1)))
    (hx2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const vNameEq us2) (ps2 ++ idxs2))) :
    VLevel.ListEquiv us1 us2 ∧
    (∀ (i : Nat) (hi : i < ps1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
    (∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (idxs1[j]'hj) (idxs2[j]'(by omega)) T) := by
  rcases ps1 with _ | ⟨α1, _ | ⟨a1, _ | _⟩⟩ <;> simp at hP1
  rcases idxs1 with _ | ⟨b1, _ | _⟩ <;> simp at hI1
  rcases ps2 with _ | ⟨α2, _ | ⟨a2, _ | _⟩⟩ <;> simp at hP2
  rcases idxs2 with _ | ⟨b2, _ | _⟩ <;> simp at hI2
  obtain ⟨u1, eα1, ea1, eb1, rfl, hA1, hwu1, hBus1, hα1T, ha1T, hb1T, hEv1⟩ :=
    gEq_apps_eval_exact H bud env U v hcl hvPos hM hSyn hcEq hMEq hwf hx1
  obtain ⟨u2, eα2, ea2, eb2, rfl, hA2, hwu2, hBus2, hα2T, ha2T, hb2T, hEv2⟩ :=
    gEq_apps_eval_exact H bud env U v hcl hvPos hM hSyn hcEq hMEq hwf hx2
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hA1 hA2
  obtain ⟨rfl, rfl, rfl⟩ := hA1; obtain ⟨rfl, rfl, rfl⟩ := hA2
  obtain ⟨ρ0, hS0, hEvEq⟩ := gEval_eq_of_hasTypeCastB_pair H bud env U v hcl hvPos hM hSyn hwf
    hx1 hx2
  rw [hEv1 ρ0 hS0, hEv2 ρ0 hS0] at hEvEq
  have hPayEq := (gPropInd_inj_payload H bud env U v hEvEq).1
  have hInj := encNatSet_inj H hPayEq
  have hBu1 := H.inBound_down (Nat.le_succ _) hBus1
  have hBu2 := H.inBound_down (Nat.le_succ _) hBus2
  have huEq : u1.Equiv u2 := by
    have h := (hInj (natPair 1 (natOfVLevel u2))).mpr
      (Or.inr (Or.inl ⟨u2, rfl, VLevel.equiv_refl _⟩))
    rcases h with h0 | ⟨l', h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
    · exact absurd (natPair_inj h0).1 (by decide)
    · exact natOfVLevel_inj (natPair_inj h1).2 ▸ h2
    · exact absurd (natPair_inj h1).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
  have hα1M : H.mem (gEval H bud env U v M ρ0 α1) (gSortCar H bud env U v u1) := by
    have h := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hα1T hS0.to_envRel).2.2.1
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu1 hBu1] at h; exact h
  have hα2M : H.mem (gEval H bud env U v M ρ0 α2) (gSortCar H bud env U v u2) := by
    have h := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hα2T hS0.to_envRel).2.2.1
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu2 hBu2] at h; exact h
  have hα1Syn : decKSet H (gSyn H (gEval H bud env U v M ρ0 α1)) Γ α1 := by
    have h := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hα1T hS0).2.1
    rw [instSub_idSub (by simpa [Nat.zero_add] using (IsDefEqB.closedN hcl hα1T).1)] at h
    simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwu1 hBu1 hα1M] at h; exact h
  have hα2Syn : decKSet H (gSyn H (gEval H bud env U v M ρ0 α2)) Γ α2 := by
    have h := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hα2T hS0).2.1
    rw [instSub_idSub (by simpa [Nat.zero_add] using (IsDefEqB.closedN hcl hα2T).1)] at h
    simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwu2 hBu2 hα2M] at h; exact h
  have hα2In1 : decKSet H (gSyn H (gEval H bud env U v M ρ0 α1)) Γ α2 := by
    have h := (hInj (natPair 2 (natOfCtxExpr Γ α2))).mpr
      (Or.inr (Or.inr (Or.inl ⟨Γ, α2, rfl, hα2Syn⟩)))
    rcases h with h0 | ⟨_, h1, _⟩ | ⟨Γ', e', h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
    · exact absurd (natPair_inj h0).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · obtain ⟨rfl, rfl⟩ := natOfCtxExpr_inj (natPair_inj h1).2; exact h2
    · exact absurd (natPair_inj h1).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
  have hαEq : IsDefEqB InBound bud env U v Γ α1 α2 (.sort u1) :=
    (gSyn_eq_tyEqGen H bud env U v hα1M hα1Syn hα2In1).to_isDefEqB hwu1 hBus1
  have hIsα1 := isGType_of_mem_gSortCar H bud env U v hBu1 hα1M
  have hIsα2 := isGType_of_mem_gSortCar H bud env U v hBu2 hα2M
  have ha1M : H.mem (gEval H bud env U v M ρ0 a1)
      (gEffCar H bud env U v (gEval H bud env U v M ρ0 α1)) := by
    simpa [gSpineCar_of_isGType H bud env U v M hIsα1] using
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM ha1T hS0.to_envRel).2.2.1
  have hb1M : H.mem (gEval H bud env U v M ρ0 b1)
      (gEffCar H bud env U v (gEval H bud env U v M ρ0 α1)) := by
    simpa [gSpineCar_of_isGType H bud env U v M hIsα1] using
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hb1T hS0.to_envRel).2.2.1
  have ha1R : gEffRel H bud env U v (gEval H bud env U v M ρ0 α1) (gEval H bud env U v M ρ0 a1)
      Γ a1 := by
    have h := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM ha1T hS0).2.1
    rw [instSub_idSub (by simpa [Nat.zero_add] using (IsDefEqB.closedN hcl ha1T).1),
      gSpineRel_of_isGType H bud env U v M hIsα1] at h; exact h
  have ha2R : gEffRel H bud env U v (gEval H bud env U v M ρ0 α2) (gEval H bud env U v M ρ0 a2)
      Γ a2 := by
    have h := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM ha2T hS0).2.1
    rw [instSub_idSub (by simpa [Nat.zero_add] using (IsDefEqB.closedN hcl ha2T).1),
      gSpineRel_of_isGType H bud env U v M hIsα2] at h; exact h
  have hb1R : gEffRel H bud env U v (gEval H bud env U v M ρ0 α1) (gEval H bud env U v M ρ0 b1)
      Γ b1 := by
    have h := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hb1T hS0).2.1
    rw [instSub_idSub (by simpa [Nat.zero_add] using (IsDefEqB.closedN hcl hb1T).1),
      gSpineRel_of_isGType H bud env U v M hIsα1] at h; exact h
  have hb2R : gEffRel H bud env U v (gEval H bud env U v M ρ0 α2) (gEval H bud env U v M ρ0 b2)
      Γ b2 := by
    have h := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hb2T hS0).2.1
    rw [instSub_idSub (by simpa [Nat.zero_add] using (IsDefEqB.closedN hcl hb2T).1),
      gSpineRel_of_isGType H bud env U v M hIsα2] at h; exact h
  have ha2In1 : gEffRel H bud env U v (gEval H bud env U v M ρ0 α1) (gEval H bud env U v M ρ0 a1)
      Γ a2 := by
    have h := (hInj (natPair 3 (natOfCtxExpr Γ a2))).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨Γ, a2, rfl, ha2R⟩))))
    rcases h with h0 | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨Γ', e', h1, h2⟩ | ⟨_, _, h1, _⟩
    · exact absurd (natPair_inj h0).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · obtain ⟨rfl, rfl⟩ := natOfCtxExpr_inj (natPair_inj h1).2; exact h2
    · exact absurd (natPair_inj h1).1 (by decide)
  have hb2In1 : gEffRel H bud env U v (gEval H bud env U v M ρ0 α1) (gEval H bud env U v M ρ0 b1)
      Γ b2 := by
    have h := (hInj (natPair 4 (natOfCtxExpr Γ b2))).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨Γ, b2, rfl, hb2R⟩))))
    rcases h with h0 | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨Γ', e', h1, h2⟩
    · exact absurd (natPair_inj h0).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · exact absurd (natPair_inj h1).1 (by decide)
    · obtain ⟨rfl, rfl⟩ := natOfCtxExpr_inj (natPair_inj h1).2; exact h2
  have haEq := gEffRel_eq_isDefEqB H bud env U v hBu1 hα1M ha1M ha1R ha2In1 hα1Syn
  have hbEq := gEffRel_eq_isDefEqB H bud env U v hBu1 hα1M hb1M hb1R hb2In1 hα1Syn
  refine ⟨.cons huEq .nil, fun i hi => ?_, fun j hj => ?_⟩
  · cases i with
    | zero => exact ⟨.sort u1, isDefEqB_to_isDefEqCastB hαEq⟩
    | succ i =>
      cases i with
      | zero => exact ⟨α1, isDefEqB_to_isDefEqCastB haEq⟩
      | succ k => simp at hi; omega
  · cases j with
    | zero => exact ⟨α1, isDefEqB_to_isDefEqCastB hbEq⟩
    | succ k => simp at hj

end EqSepSec

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 gEq_apps_eval_exact
#assert_std3 gEq_pi_ind_disj
#assert_std3 gEq_sort_ind_disj
#assert_std3 gEq_ind_inj

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqSep
