/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsSynInv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete 10-Decl Mode-V `bs_kissat` Prefix `CrMetaBaseWfB` (`k = 0..10`, `0` `hStr2`)
(`SingleFile/UnivKissat10ModeVStepsCrMeta`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) inductive injectivity and
zero-residual `#69 CrMetaBaseWfB` across ALL 11 prefixes `k = 0..10` of `bs_kissat` (`ret = 0`,
`envKissat0..envKissat9ModeV`) and `bs_kissat_cic` / Mode-V faithful (`ret = 20`,
`envKissat0..envKissat10`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsCrMeta

open scoped LeanQbe.T.FC LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvPure
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvHead
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvSynInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsGEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsSynInv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10ModeVStepsCrMeta leaked arch imports: {arch.toList}"

private theorem mk1_ne_mk1 {a b : String} (h : a ≠ b) : VName.mkStr1 a ≠ VName.mkStr1 b :=
  fun heq => by injection heq with _ h'; exact h (String.toUTF8_toList_inj h')

private theorem mk2_ne_mk2_fst {a1 a2 b1 b2 : String} (h : a1 ≠ a2) :
    VName.mkStr2 a1 b1 ≠ VName.mkStr2 a2 b2 :=
  fun heq => by injection heq with h1 _; exact mk1_ne_mk1 h h1

local macro "kp_cm_ite" : tactic => `(tactic| (
  repeat first
    | rfl
    | rw [ite_eq_left rfl]
    | (split
       · rename_i hEqName
         exfalso
         revert hEqName
         first
           | exact mk1_ne_mk1 (by decide)
           | exact VName.mkStr1_ne_mkStr2 _ _ _
           | exact (VName.mkStr1_ne_mkStr2 _ _ _).symm
           | exact mk2_ne_mk2_fst (by decide)
           | exact VName.mkStr2_ne_of_snd_ne (by decide))))

private theorem kp_isDefEqB_const_meta_inv {ret k U : Nat} (hk : k ≤ 10) {v : Nat → Nat}
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v Γ e1 e2 T) :
    (∀ c ls, e1 = .const c ls → ∃ ci, (kissatPrefixEnv ret k).constants c = some ci ∧
      ls.length = ci.uvars ∧ (∀ l ∈ ls, l.WF U) ∧
      (kissatPrefixBud ret k).okConst c (ls.map (VLevel.eval v))) ∧
    (∀ c ls, e2 = .const c ls → ∃ ci, (kissatPrefixEnv ret k).constants c = some ci ∧
      ls.length = ci.uvars ∧ (∀ l ∈ ls, l.WF U) ∧
      (kissatPrefixBud ret k).okConst c (ls.map (VLevel.eval v))) := by
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  induction h with
  | bvar _ => exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF _ _ _ _ => exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | @constDF _ _ _ ls1 ls2 hc hl1 hl2 hw1 hw2 heq hok =>
    have hMapEq : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := by
      clear hc hl1 hl2 hw1 hw2 hok
      induction heq with
      | nil => rfl
      | cons he _ ih => simp [he v, ih]
    exact ⟨fun c ls h => by
        injection h with hc' hls; subst hc'; subst hls; exact ⟨_, hc, hl1, hw1, hok⟩,
      fun c ls h => by
        injection h with hc' hls; subst hc'; subst hls; exact ⟨_, hc, hl2, hw2, hMapEq ▸ hok⟩⟩
  | appDF _ _ _ _ | lamDF _ _ _ _ _ | forallEDF _ _ _ _ _ _ =>
    exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | defeq _ _ _ _ ihe => exact ihe
  | eta _ _ _ ihf _ => exact ⟨fun _ _ h => (by cases h), ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @beta _ A b a B _ _ _ _ _ _ ihb iha =>
    refine ⟨fun _ _ hc => (by cases hc), fun c ls hEq => ?_⟩
    cases b with
    | bvar i =>
      cases i with
      | zero =>
        simp only [VExpr.inst, ↓reduceIte] at hEq
        rw [VExpr.liftN_zero] at hEq; exact iha.1 c ls hEq
      | succ _ => simp [VExpr.inst] at hEq
    | const _ _ => simp [VExpr.inst] at hEq; exact ihb.1 c ls (by simp [hEq])
    | sort _ | app _ _ | lam _ _ | forallE _ _ => simp [VExpr.inst] at hEq
  | @extra _ df ls hdf _ _ _ =>
    rcases kissatPrefixEnv_defeqs_cases hk hdf with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hk4, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hk8, rfl⟩ | ⟨hk9, rfl⟩
    all_goals
      try exact ⟨fun _ _ h => by
          simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK, struct1ProjRedDfK,
            eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK, VExpr.instL] at h,
        fun _ _ h => by
          simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK, struct1ProjRedDfK,
            eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK, VExpr.instL] at h⟩
    · obtain ⟨hU, _⟩ := kissatPrefix_ge4_u64 (ret := ret) hk4 hk
      obtain ⟨hN, _, _, _, _, _⟩ := kissatPrefix_ge2_lookups (ret := ret) (by omega) hk
      refine ⟨fun c ls' h => ?_, fun c ls' h => ?_⟩
      · simp [vUInt64DfW, VExpr.instL] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨_, hU, rfl, (fun _ h => nomatch h), kissatPrefix_okC hk hU hB.hokU⟩
      · simp [vUInt64DfW, VExpr.instL] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨_, hN, rfl, (fun _ h => nomatch h), kissatPrefix_okC hk hN hB.hokN⟩
    · obtain ⟨hcEv, _⟩ := kissatPrefix_ge8_evalBin (ret := ret) hk8 hk
      refine ⟨fun c ls' h => ?_, fun _ _ h => by simp [vEvalBinDf, vEvalBinVal, VExpr.instL] at h⟩
      simp [vEvalBinDf, VExpr.instL] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨_, hcEv, rfl, (fun _ h => nomatch h), kissatPrefix_okC hk hcEv hB.hokEv⟩
    · obtain ⟨hcBv, _⟩ := kissatPrefix_ge9_bvSolve (ret := ret) hk9 hk
      refine ⟨fun c ls' h => ?_, fun _ _ h => by simp [vBvSolveDf, vBvSolveVal, VExpr.instL] at h⟩
      simp [vBvSolveDf, VExpr.instL] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨_, hcBv, rfl, (fun _ h => nomatch h), kissatPrefix_okC hk hcBv hB.hokBv⟩

private theorem kp_hasTypeB_apps_peel (H : SemHierarchy InBound8) {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound8 bud env) {Γ : List VExpr} {ρ : List H.Val}
    (hG : GEnvRel H bud env U v M Γ ρ) :
    ∀ (xs : List VExpr) (hd T : VExpr),
      HasTypeB InBound8 bud env U v Γ (VExpr.apps hd xs) T → xs ≠ [] →
      ∃ A B, HasTypeB InBound8 bud env U v Γ hd (.forallE A B) := by
  intro xs; induction xs with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons y ys ih =>
    intro hd T hT _
    cases ys with
    | nil =>
      obtain ⟨A, B, hf, _, _⟩ :=
        (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hT hG).1 hd y rfl
      exact ⟨A, B, hf⟩
    | cons z zs =>
      obtain ⟨A1, B1, h1⟩ := ih (.app hd y) T hT (by simp)
      obtain ⟨A, B, hf, _, _⟩ :=
        (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn h1 hG).1 hd y rfl
      exact ⟨A, B, hf⟩

private theorem kp_hasTypeB_app_transfer (H : SemHierarchy InBound8) {bud : VBudget}
    {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound8 bud env) {Γ : List VExpr} {ρ : List H.Val}
    (hwfB : CtxWfB InBound8 bud env U v Γ) (hG : GEnvRel H bud env U v M Γ ρ)
    {f a T A0 B0 : VExpr}
    (hApp : HasTypeB InBound8 bud env U v Γ (.app f a) T)
    (hf0 : HasTypeB InBound8 bud env U v Γ f (.forallE A0 B0)) :
    HasTypeB InBound8 bud env U v Γ a A0 ∧
    HasTypeB InBound8 bud env U v Γ (.app f a) (B0.inst a 0) ∧
    SpineTyEq InBound8 bud env U v Γ (B0.inst a 0) T := by
  obtain ⟨A, B, hf, ha, _⟩ :=
    (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hApp hG).1 f a rfl
  have hS := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hf hf0
  have ha0 : HasTypeB InBound8 bud env U v Γ a A0 := by
    cases hS with
    | ofTy _ ht =>
      obtain ⟨_, _, _, _, hBu, _, hA, _⟩ :=
        isDefEqB_pi_inj_wf H bud env U v hcl hvPos hM hSyn.pi_inv hwfB ht
      exact hA.transfer_isDefEqB hBu ha
    | forallE hBu hA _ => exact hA.transfer_isDefEqB hBu ha
  have hApp0 : HasTypeB InBound8 bud env U v Γ (.app f a) (B0.inst a 0) := IsDefEqB.appDF hf0 ha0
  exact ⟨ha0, hApp0, isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hApp0 hApp⟩

private theorem kp_hasTypeCastB_apps_sort (H : SemHierarchy InBound8) {bud : VBudget}
    {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound8 bud env) {Γ : List VExpr} {I : VName} {ls : List VLevel}
    {args : List VExpr} {e : VExpr}
    (hwf : CtxWfCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v Γ e
      (VExpr.apps (.const I ls) args)) :
    ∃ u, HasTypeB InBound8 bud env U v Γ (VExpr.apps (.const I ls) args) (.sort u) := by
  obtain ⟨_, _, hS⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf h).hasTypeB_l
  cases args with
  | nil =>
    simp only [VExpr.apps, List.foldl_nil] at hS ⊢
    cases hS with
    | ofTy _ ht => obtain ⟨u', _, _, h1⟩ := ht.symm.hasType_l; exact ⟨u', h1⟩
  | cons y ys =>
    have hIsApp : ∀ (hd : VExpr) (xs : List VExpr),
        ∃ f x, VExpr.apps hd (y :: xs) = .app f x := by
      intro hd xs; generalize hy : y = y0; clear hy
      induction xs generalizing hd y0 with
      | nil => exact ⟨hd, y0, rfl⟩
      | cons z zs ih => exact ih (.app hd y0) z
    obtain ⟨f, x, hEq⟩ := hIsApp (.const I ls) ys
    rw [hEq] at hS
    cases hS with
    | ofTy _ ht =>
      obtain ⟨u', _, _, h1⟩ := ht.symm.hasType_l
      rw [← hEq] at h1; exact ⟨u', h1⟩

private theorem kp_eq_apps_inv (H : SemHierarchy InBound8) {ret k U : Nat} (hk6 : 6 ≤ k)
    (hk : k ≤ 10) {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v
      (gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret))
    {Γ : List VExpr} {ρ0 : List H.Val} {ls : List VLevel} {args : List VExpr} {w : VLevel}
    (hwfB : CtxWfB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v Γ)
    (hS0 : GSubRel H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v
      (gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret)
      Γ Γ (idSub Γ.length) ρ0)
    (hTy : HasTypeB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v Γ
      (VExpr.apps (.const vNameEq ls) args) (.sort w)) :
    let bud := kissatPrefixBud ret k
    let env := kissatPrefixEnv ret k
    let M := gKissatPrefixM H bud env U v ret
    ∃ l eA ea eb, ls = [l] ∧ args = [eA, ea, eb] ∧ l.WF U ∧ InBound8 (l.eval v + 1) ∧
      HasTypeB InBound8 bud env U v Γ eA (.sort l) ∧
      HasTypeB InBound8 bud env U v Γ ea eA ∧
      HasTypeB InBound8 bud env U v Γ eb eA ∧
      gEval H bud env U v M ρ0 (VExpr.apps (.const vNameEq ls) args) =
        gEqType H bud env U v l
          (gEval H bud env U v M ρ0 eA)
          (gEval H bud env U v M ρ0 ea)
          (gEval H bud env U v M ρ0 eb) := by
  let bud := kissatPrefixBud ret k
  let env := kissatPrefixEnv ret k
  let M := gKissatPrefixM H bud env U v ret
  have hcl : env.Closed := kissatPrefixEnv_closed ret k
  have hSyn := defEqsSynInvB_kissatPrefix ret k hk
  have hEqE := kissatPrefix_ge6_eq (ret := ret) hk6 hk
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  have hG := hS0.to_envRel
  have hMkC : ∀ {ls' : List VLevel} {T' : VExpr},
      HasTypeB InBound8 bud env U v Γ (.const vNameEq ls') T' →
      ∃ l, ls' = [l] ∧ l.WF U ∧ InBound8 (l.eval v + 1) ∧
        HasTypeB InBound8 bud env U v Γ (.const vNameEq [l])
          (.forallE (.sort l) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
    intro ls' T' hC
    obtain ⟨ci, hc', hl', hw', hok'⟩ := (kp_isDefEqB_const_meta_inv hk hC).1 vNameEq ls' rfl
    rw [hEqE.hcEq] at hc'; injection hc' with hci; subst hci
    cases ls' with | nil => cases hl' | cons l t => cases t with | cons _ _ => cases hl' | nil =>
    have hok10 := kissatPrefix_okC_to10 hk hEqE.hcEq hok'
    simp only [List.map_cons, List.map_nil] at hok' hok10
    have hwl : l.WF U := hw' l (by simp)
    refine ⟨l, rfl, hwl, hB.hEqC _ hok10, ?_⟩
    have h0 : HasTypeB InBound8 bud env U v Γ (.const vNameEq [l]) (eqIndTyK.instL [l]) :=
      .constDF hEqE.hcEq rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
        (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
        (by simpa using hok')
    simpa [HasTypeB, eqIndTyK, VExpr.instL, VLevel.inst] using h0
  match args with
  | [] =>
    exfalso; obtain ⟨l, rfl, _, _, hC⟩ := hMkC hTy
    have hS := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hC hTy
    exact gPi_ne_gSort H bud env U v _ _ w (hS.gEval_eq H bud env U v hcl hvPos hM hG)
  | [eA] =>
    exfalso
    obtain ⟨_, _, hf1, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hTy hG).1 (.const vNameEq ls) eA rfl
    obtain ⟨l, rfl, _, _, hC⟩ := hMkC hf1
    obtain ⟨_, _, hS1⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hTy hC
    have hEv := hS1.gEval_eq H bud env U v hcl hvPos hM hG
    simp [VExpr.inst, gEval] at hEv; exact gPi_ne_gSort H bud env U v _ _ w hEv
  | [eA, ea] =>
    exfalso
    obtain ⟨_, _, hf2, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hTy hG).1
        (.app (.const vNameEq ls) eA) ea rfl
    obtain ⟨_, _, hf1, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf2 hG).1 (.const vNameEq ls) eA rfl
    obtain ⟨l, rfl, _, _, hC⟩ := hMkC hf1
    obtain ⟨_, h1, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf2 hC
    simp [VExpr.inst, VExpr.liftN_zero] at h1
    obtain ⟨_, _, hS2⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hTy h1
    have hEv := hS2.gEval_eq H bud env U v hcl hvPos hM hG
    simp [VExpr.inst, gEval] at hEv; exact gPi_ne_gSort H bud env U v _ _ w hEv
  | [eA, ea, eb] =>
    obtain ⟨_, _, hf3, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hTy hG).1
        (.app (.app (.const vNameEq ls) eA) ea) eb rfl
    obtain ⟨_, _, hf2, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf3 hG).1
        (.app (.const vNameEq ls) eA) ea rfl
    obtain ⟨_, _, hf1, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf2 hG).1 (.const vNameEq ls) eA rfl
    obtain ⟨l, rfl, hwl, hBs, hC⟩ := hMkC hf1
    obtain ⟨heA, h1, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf2 hC
    simp [VExpr.inst, VExpr.liftN_zero] at h1
    obtain ⟨hea, h2, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf3 h1
    simp [VExpr.inst, VExpr.inst_liftN] at h2
    obtain ⟨heb, _, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hTy h2
    obtain ⟨_, _, hmA, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM heA hG
    obtain ⟨_, _, hma, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hea hG
    obtain ⟨_, _, hmb, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM heb hG
    have hMEq : M vNameEq [l] = gEqVal H bud env U v l := by unfold M gKissatPrefixM; kp_cm_ite
    refine ⟨l, eA, ea, eb, rfl, rfl, hwl, hBs, heA, hea, heb, ?_⟩
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, gEval]
    change gApp H (gApp H (gApp H (M vNameEq [l]) _) _) _ = _
    rw [hMEq]; unfold gEqVal
    have hA_car : H.mem (gEval H bud env U v M ρ0 eA)
        (gEffCar H bud env U v (gSort H bud env U v l)) := by simpa [gSpineCar, gEval] using hmA
    have hGT : IsGType H bud env U v (gEval H bud env U v M ρ0 eA) := by
      have hA_s := hA_car
      rw [gEffCar_gSort H bud env U v hwl (H.inBound_down (Nat.le_succ _) hBs)] at hA_s
      exact isGType_of_mem_gSortCar H bud env U v (H.inBound_down (Nat.le_succ _) hBs) hA_s
    have ha_car : H.mem (gEval H bud env U v M ρ0 ea)
        (gEffCar H bud env U v (gEval H bud env U v M ρ0 eA)) := by
      rwa [gSpineCar_of_isGType H bud env U v M hGT] at hma
    have hb_car : H.mem (gEval H bud env U v M ρ0 eb)
        (gEffCar H bud env U v (gEval H bud env U v M ρ0 eA)) := by
      rwa [gSpineCar_of_isGType H bud env U v M hGT] at hmb
    rw [gApp_gLam H bud env U v hA_car, gApp_gLam H bud env U v ha_car,
      gApp_gLam H bud env U v hb_car]
  | eA :: ea :: eb :: ex :: rest =>
    exfalso
    obtain ⟨_, _, hPi4⟩ := kp_hasTypeB_apps_peel H hcl hvPos hM hSyn hG (ex :: rest)
      (VExpr.apps (.const vNameEq ls) [eA, ea, eb]) (.sort w) hTy (by simp)
    obtain ⟨_, _, hf3, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hPi4 hG).1
        (.app (.app (.const vNameEq ls) eA) ea) eb rfl
    obtain ⟨_, _, hf2, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf3 hG).1
        (.app (.const vNameEq ls) eA) ea rfl
    obtain ⟨_, _, hf1, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf2 hG).1 (.const vNameEq ls) eA rfl
    obtain ⟨l, rfl, _, _, hC⟩ := hMkC hf1
    obtain ⟨_, h1, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf2 hC
    simp [VExpr.inst, VExpr.liftN_zero] at h1
    obtain ⟨_, h2, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf3 h1
    simp [VExpr.inst, VExpr.inst_liftN] at h2
    obtain ⟨_, _, hS3⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hPi4 h2
    have hEv := hS3.gEval_eq H bud env U v hcl hvPos hM hG
    simp [VExpr.inst, gEval] at hEv; exact gPi_ne_gSort H bud env U v _ _ .zero hEv.symm

private theorem kp_wp_apps_inv (H : SemHierarchy InBound8) {ret k U : Nat} (hk7 : 7 ≤ k)
    (hk : k ≤ 10) {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v
      (gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret))
    {Γ : List VExpr} {ρ0 : List H.Val} {ls : List VLevel} {args : List VExpr} {w : VLevel}
    (hwfB : CtxWfB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v Γ)
    (hS0 : GSubRel H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v
      (gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret)
      Γ Γ (idSub Γ.length) ρ0)
    (hTy : HasTypeB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v Γ
      (VExpr.apps (.const vNameNativeBinWp ls) args) (.sort w)) :
    let bud := kissatPrefixBud ret k
    let env := kissatPrefixEnv ret k
    let M := gKissatPrefixM H bud env U v ret
    ∃ es eb0 eb1 ew, ls = [] ∧ args = [es, eb0, eb1, ew] ∧
      HasTypeB InBound8 bud env U v Γ es (.const vNameString []) ∧
      HasTypeB InBound8 bud env U v Γ eb0 (.const vNameByteArray []) ∧
      HasTypeB InBound8 bud env U v Γ eb1 (.const vNameByteArray []) ∧
      HasTypeB InBound8 bud env U v Γ ew (.const vNameUInt64W []) ∧
      gEval H bud env U v M ρ0 (VExpr.apps (.const vNameNativeBinWp ls) args) =
        gWpType H bud env U v
          (gEval H bud env U v M ρ0 es)
          (gEval H bud env U v M ρ0 eb0)
          (gEval H bud env U v M ρ0 eb1)
          (gEval H bud env U v M ρ0 ew) := by
  let bud := kissatPrefixBud ret k
  let env := kissatPrefixEnv ret k
  let M := gKissatPrefixM H bud env U v ret
  have hcl : env.Closed := kissatPrefixEnv_closed ret k
  have hSyn := defEqsSynInvB_kissatPrefix ret k hk
  have hWpE := kissatPrefix_ge7_wp (ret := ret) hk7 hk
  have hG := hS0.to_envRel
  have hMkC : ∀ {ls' : List VLevel} {T' : VExpr},
      HasTypeB InBound8 bud env U v Γ (.const vNameNativeBinWp ls') T' →
      ls' = [] ∧ HasTypeB InBound8 bud env U v Γ (.const vNameNativeBinWp []) wpIndTyK := by
    intro ls' T' hC
    obtain ⟨ci, hc', hl', _, _⟩ := (kp_isDefEqB_const_meta_inv hk hC).1 vNameNativeBinWp ls' rfl
    rw [hWpE.hcWp] at hc'; injection hc' with hci; subst hci
    cases ls' with | cons _ _ => cases hl' | nil =>
    exact ⟨rfl, .constDF hWpE.hcWp rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hWpE.hokWp⟩
  match args with
  | [] =>
    exfalso; obtain ⟨rfl, hC⟩ := hMkC hTy
    have hS := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hC hTy
    have hEv := hS.gEval_eq H bud env U v hcl hvPos hM hG
    simp [wpIndTyK, gEval] at hEv; exact gPi_ne_gSort H bud env U v _ _ w hEv
  | [es] =>
    exfalso
    obtain ⟨_, _, hf1, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hTy hG).1
        (.const vNameNativeBinWp ls) es rfl
    obtain ⟨rfl, hC⟩ := hMkC hf1
    obtain ⟨_, _, hS1⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hTy hC
    have hEv := hS1.gEval_eq H bud env U v hcl hvPos hM hG
    simp [VExpr.inst, gEval] at hEv; exact gPi_ne_gSort H bud env U v _ _ w hEv
  | [es, eb0] =>
    exfalso
    obtain ⟨_, _, hf2, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hTy hG).1
        (.app (.const vNameNativeBinWp ls) es) eb0 rfl
    obtain ⟨_, _, hf1, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf2 hG).1
        (.const vNameNativeBinWp ls) es rfl
    obtain ⟨rfl, hC⟩ := hMkC hf1
    obtain ⟨_, h1, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf2 hC
    simp [VExpr.inst] at h1
    obtain ⟨_, _, hS2⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hTy h1
    have hEv := hS2.gEval_eq H bud env U v hcl hvPos hM hG
    simp [VExpr.inst, gEval] at hEv; exact gPi_ne_gSort H bud env U v _ _ w hEv
  | [es, eb0, eb1] =>
    exfalso
    obtain ⟨_, _, hf3, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hTy hG).1
        (.app (.app (.const vNameNativeBinWp ls) es) eb0) eb1 rfl
    obtain ⟨_, _, hf2, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf3 hG).1
        (.app (.const vNameNativeBinWp ls) es) eb0 rfl
    obtain ⟨_, _, hf1, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf2 hG).1
        (.const vNameNativeBinWp ls) es rfl
    obtain ⟨rfl, hC⟩ := hMkC hf1
    obtain ⟨_, h1, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf2 hC
    simp [VExpr.inst] at h1
    obtain ⟨_, h2, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf3 h1
    simp [VExpr.inst] at h2
    obtain ⟨_, _, hS3⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hTy h2
    have hEv := hS3.gEval_eq H bud env U v hcl hvPos hM hG
    simp [VExpr.inst, gEval] at hEv; exact gPi_ne_gSort H bud env U v _ _ w hEv
  | [es, eb0, eb1, ew] =>
    obtain ⟨_, _, hf4, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hTy hG).1
        (.app (.app (.app (.const vNameNativeBinWp ls) es) eb0) eb1) ew rfl
    obtain ⟨_, _, hf3, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf4 hG).1
        (.app (.app (.const vNameNativeBinWp ls) es) eb0) eb1 rfl
    obtain ⟨_, _, hf2, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf3 hG).1
        (.app (.const vNameNativeBinWp ls) es) eb0 rfl
    obtain ⟨_, _, hf1, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf2 hG).1
        (.const vNameNativeBinWp ls) es rfl
    obtain ⟨rfl, hC⟩ := hMkC hf1
    obtain ⟨hes, h1, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf2 hC
    simp [VExpr.inst] at h1
    obtain ⟨heb0, h2, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf3 h1
    simp [VExpr.inst] at h2
    obtain ⟨heb1, h3, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf4 h2
    simp [VExpr.inst] at h3
    obtain ⟨hew, _, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hTy h3
    obtain ⟨_, _, hms, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hes hG
    obtain ⟨_, _, hmb0, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM heb0 hG
    obtain ⟨_, _, hmb1, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM heb1 hG
    obtain ⟨_, _, hmw, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hew hG
    have hMStr : gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret
        vNameString [] = gStrTy H bud env U v := by unfold gKissatPrefixM; kp_cm_ite
    have hMBA : gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret
        vNameByteArray [] = gBATy H bud env U v := by unfold gKissatPrefixM; kp_cm_ite
    have hMU : gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret
        vNameUInt64W [] = gNatType H bud env U v := by unfold gKissatPrefixM; kp_cm_ite
    have hMWp : M vNameNativeBinWp [] = gWpVal H bud env U v := by
      unfold M gKissatPrefixM; kp_cm_ite
    simp only [gSpineCar, gEval, hMStr, hMBA, hMU] at hms hmb0 hmb1 hmw
    refine ⟨es, eb0, eb1, ew, rfl, rfl, hes, heb0, heb1, hew, ?_⟩
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, gEval]
    change gApp H (gApp H (gApp H (gApp H (M vNameNativeBinWp []) _) _) _) _ = _
    rw [hMWp]; unfold gWpVal
    rw [gApp_gLam H bud env U v hms, gApp_gLam H bud env U v hmb0,
      gApp_gLam H bud env U v hmb1, gApp_gLam H bud env U v hmw]
  | es :: eb0 :: eb1 :: ew :: ex :: rest =>
    exfalso
    obtain ⟨_, _, hPi5⟩ := kp_hasTypeB_apps_peel H hcl hvPos hM hSyn hG (ex :: rest)
      (VExpr.apps (.const vNameNativeBinWp ls) [es, eb0, eb1, ew]) (.sort w) hTy (by simp)
    obtain ⟨_, _, hf4, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hPi5 hG).1
        (.app (.app (.app (.const vNameNativeBinWp ls) es) eb0) eb1) ew rfl
    obtain ⟨_, _, hf3, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf4 hG).1
        (.app (.app (.const vNameNativeBinWp ls) es) eb0) eb1 rfl
    obtain ⟨_, _, hf2, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf3 hG).1
        (.app (.const vNameNativeBinWp ls) es) eb0 rfl
    obtain ⟨_, _, hf1, _, _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM hSyn hf2 hG).1
        (.const vNameNativeBinWp ls) es rfl
    obtain ⟨rfl, hC⟩ := hMkC hf1
    obtain ⟨_, h1, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf2 hC
    simp [VExpr.inst] at h1
    obtain ⟨_, h2, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf3 h1
    simp [VExpr.inst] at h2
    obtain ⟨_, h3, _⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hf4 h2
    simp [VExpr.inst] at h3
    obtain ⟨_, _, hS4⟩ := kp_hasTypeB_app_transfer H hcl hvPos hM hSyn hwfB hG hPi5 h3
    have hEv := hS4.gEval_eq H bud env U v hcl hvPos hM hG
    simp [VExpr.inst, gEval] at hEv; exact gPi_ne_gSort H bud env U v _ _ .zero hEv.symm

public section

/-! ## 1. Full Inductive Injectivity & Zero-Residual `#69 CrMetaBaseWfB` (`k = 0..10`) -/

private theorem ind_inj_kissatPrefix_aux (H : SemHierarchy InBound8) {ret k U : Nat} (hk : k ≤ 10)
    {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v
      (gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret))
    {Γ : List VExpr} {x : VExpr}
    {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
    {us1 us2 : List VLevel} {ps1 ps2 idxs1 idxs2 : List VExpr}
    (hwf : CtxWfCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) U v Γ)
    (hc : (kissatPrefixEnv ret k).constants (decl.types[d]'hd).name =
      some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hP1 : ps1.length = decl.numParams) (hI1 : idxs1.length = (decl.types[d]'hd).indices.length)
    (hP2 : ps2.length = decl.numParams) (hI2 : idxs2.length = (decl.types[d]'hd).indices.length)
    (hx1 : HasTypeCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const (decl.types[d]'hd).name us1) (ps1 ++ idxs1)))
    (hx2 : HasTypeCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const (decl.types[d]'hd).name us2) (ps2 ++ idxs2))) :
    VLevel.ListEquiv us1 us2 ∧
    (∀ (i : Nat) (hi : i < ps1.length),
      ∃ T, IsDefEqCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
        (fun _ _ _ _ _ _ => False) U v Γ (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
    (∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, IsDefEqCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
        (fun _ _ _ _ _ _ => False) U v Γ (idxs1[j]'hj) (idxs2[j]'(by omega)) T) := by
  let bud := kissatPrefixBud ret k
  let env := kissatPrefixEnv ret k
  let M := gKissatPrefixM H bud env U v ret
  have hcl : env.Closed := kissatPrefixEnv_closed ret k
  have hSyn := defEqsSynInvB_kissatPrefix ret k hk
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwfB
  obtain ⟨w1, hTy1⟩ := kp_hasTypeCastB_apps_sort H hcl hvPos hM hSyn hwf hx1
  obtain ⟨w2, hTy2⟩ := kp_hasTypeCastB_apps_sort H hcl hvPos hM hSyn hwf hx2
  obtain ⟨T1, h1, hS1⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hx1).hasTypeB_l
  obtain ⟨T2, h2, hS2⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hx2).hasTypeB_l
  have hS12 := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB h1 h2
  have hSEq := (hS1.symm InBound8 bud env U v hcl).trans_wf H bud env U v hcl hvPos hM hSyn hwfB
    (hS12.trans_wf H bud env U v hcl hvPos hM hSyn hwfB hS2)
  have hEvEq := hSEq.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel
  have hAr0 : ∀ (I0 : VName), (decl.types[d]'hd).name = I0 →
      decl.uvars = 0 → decl.numParams + (decl.types[d]'hd).indices.length = 0 →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v Γ
          (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v Γ
          (idxs1[j]'hj) (idxs2[j]'(by omega)) T) := fun I0 hNm hUv hAr => by
    have hps1 : ps1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hidx1 : idxs1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hps2 : ps2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hidx2 : idxs2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hNm, hps1, hidx1] at hTy1; rw [hNm, hps2, hidx2] at hTy2
    simp only [List.append_nil, VExpr.apps, List.foldl_nil] at hTy1 hTy2
    obtain ⟨ci1, hc1, hl1, _, _⟩ := (kp_isDefEqB_const_meta_inv hk hTy1).1 I0 us1 rfl
    obtain ⟨ci2, hc2, hl2, _, _⟩ := (kp_isDefEqB_const_meta_inv hk hTy2).1 I0 us2 rfl
    rw [hNm] at hc; rw [hc] at hc1 hc2; injection hc1 with hci1; injection hc2 with hci2
    subst hci1; subst hci2; rw [hUv] at hl1 hl2
    have hu1 : us1 = [] := List.eq_nil_of_length_eq_zero hl1
    have hu2 : us2 = [] := List.eq_nil_of_length_eq_zero hl2
    subst hu1; subst hu2
    exact ⟨.nil, fun _ hi => by omega, fun _ hj => by omega⟩
  have hSplitArgs : ∀ (xs1 xs2 : List VExpr)
      (h1e : xs1 = ps1 ++ idxs1) (h2e : xs2 = ps2 ++ idxs2),
      (∀ (idx : Nat) (hidx : idx < xs1.length),
        ∃ T, IsDefEqB InBound8 bud env U v Γ (xs1[idx]'hidx)
          (xs2[idx]'(by
            rw [h1e, List.length_append] at hidx; rw [h2e, List.length_append]; omega)) T) →
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v Γ
          (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v Γ
          (idxs1[j]'hj) (idxs2[j]'(by omega)) T) := fun xs1 xs2 h1e h2e hall => by
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨T, hT⟩ := hall i (by rw [h1e, List.length_append]; omega)
      have hl : xs1[i]'(by rw [h1e, List.length_append]; omega) = ps1[i]'hi := by
        subst h1e; exact List.getElem_append_left hi
      have hr : xs2[i]'(by rw [h2e, List.length_append]; omega) = ps2[i]'(by omega) := by
        subst h2e; exact List.getElem_append_left (by omega)
      rw [hl, hr] at hT; exact ⟨T, isDefEqB_to_isDefEqCastB hT⟩
    · obtain ⟨T, hT⟩ := hall (ps1.length + j) (by rw [h1e, List.length_append]; omega)
      have hl : xs1[ps1.length + j]'(by rw [h1e, List.length_append]; omega) = idxs1[j]'hj := by
        subst h1e; simp [List.getElem_append_right]
      have hr : xs2[ps1.length + j]'(by rw [h2e, List.length_append]; omega) =
          idxs2[j]'(by omega) := by
        subst h2e
        rw [List.getElem_append_right (by omega : ps2.length ≤ ps1.length + j)]
        congr 1; omega
      rw [hl, hr] at hT; exact ⟨T, isDefEqB_to_isDefEqCastB hT⟩
  have hc10 := (kissatPrefixEnv_le_of_le ret hk (Nat.le_refl 10)).1 _ _ hc
  rcases envKissat10Param_indConst_cases hc10 with ⟨hNm, hUv, hAr⟩ | ⟨hNm, hUv, hAr⟩ |
    ⟨hNm, hUv, hAr⟩ | ⟨hNm, hUv, hAr⟩ | ⟨hNm, hUv, hAr⟩ | ⟨hNm, hUv, hAr⟩ | ⟨hNm, hUv, hAr⟩
  · exact hAr0 vNameFalse hNm hUv hAr
  · exact hAr0 vNameNat hNm hUv hAr
  · exact hAr0 vNameString hNm hUv hAr
  · exact hAr0 vNameUInt64W hNm hUv hAr
  · exact hAr0 vNameByteArray hNm hUv hAr
  · have hk6 : 6 ≤ k := by
      rw [hNm] at hc
      rcases kissatPrefixEnv_const_cases hk hc with
        h | h | h | h | h | h | h | h | ⟨hk6, _, _⟩ | h | h | h | h | h | h | h | h | h | h |
        h | h | h
      all_goals try exact hk6
      all_goals
        exfalso; have := h.2.1; revert this
        first
          | exact mk1_ne_mk1 (by decide)
          | exact VName.mkStr1_ne_mkStr2 _ _ _
    rw [hNm] at hTy1 hTy2 hEvEq
    obtain ⟨l1, eA1, ea1, eb1, rfl, hargs1, hwl1, hBl1S, heA1, hea1, heb1, hEv1⟩ :=
      kp_eq_apps_inv H hk6 hk hvPos hM hwfB hS0 hTy1
    obtain ⟨l2, eA2, ea2, eb2, rfl, hargs2, hwl2, hBl2S, heA2, hea2, heb2, hEv2⟩ :=
      kp_eq_apps_inv H hk6 hk hvPos hM hwfB hS0 hTy2
    rw [hEv1, hEv2] at hEvEq
    obtain ⟨hle, hSynEq, haEq, hbEq⟩ := gEqType_tag_inj H bud env U v hEvEq
    have hBl2 := H.inBound_down (Nat.le_succ _) hBl2S
    obtain ⟨_, _, hmA2, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM heA2 hS0.to_envRel
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwl2 hBl2] at hmA2
    have hGTA2 := isGType_of_mem_gSortCar H bud env U v hBl2 hmA2
    obtain ⟨_, _, hma2, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hea2 hS0.to_envRel
    obtain ⟨_, _, hmb2, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM heb2 hS0.to_envRel
    rw [gSpineCar_of_isGType H bud env U v M hGTA2] at hma2 hmb2
    have hBl1 := H.inBound_down (Nat.le_succ _) hBl1S
    obtain ⟨_, _, hmA1, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM heA1 hS0.to_envRel
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwl1 hBl1] at hmA1
    have hRA1 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM heA1 hS0).2.1
    have hRA2 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM heA2 hS0).2.1
    simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwl1 hBl1 hmA1,
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl heA1).1)] at hRA1
    simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwl2 hBl2 hmA2,
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl heA2).1)] at hRA2
    have hRa1 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hea1 hS0).2.1
    have hRa2 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hea2 hS0).2.1
    have hRb1 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM heb1 hS0).2.1
    have hRb2 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM heb2 hS0).2.1
    have hGTA1 := isGType_of_mem_gSortCar H bud env U v hBl1 hmA1
    simp only [gSpineRel_of_isGType H bud env U v
        (gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret) hGTA1,
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl hea1).1),
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl heb1).1)] at hRa1 hRb1
    simp only [gSpineRel_of_isGType H bud env U v
        (gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret) hGTA2,
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl hea2).1),
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl heb2).1)] at hRa2 hRb2
    have hEqA : IsDefEqB InBound8 bud env U v Γ eA1 eA2 (.sort l2) :=
      (gSyn_tyEqGen_of_mem H bud env U v hmA2 ((hSynEq Γ eA1).mp hRA1) hRA2).to_isDefEqB hwl2 hBl2S
    have hEqa : IsDefEqB InBound8 bud env U v Γ ea1 ea2 eA2 :=
      gEffRel_defeq_of_mem H bud env U v hBl2 hmA2 hma2 ((haEq Γ ea1).mp hRa1) hRa2 hRA2
    have hEqb : IsDefEqB InBound8 bud env U v Γ eb1 eb2 eA2 :=
      gEffRel_defeq_of_mem H bud env U v hBl2 hmA2 hmb2 ((hbEq Γ eb1).mp hRb1) hRb2 hRA2
    refine ⟨.cons hle .nil, hSplitArgs [eA1, ea1, eb1] [eA2, ea2, eb2] hargs1.symm hargs2.symm ?_⟩
    intro idx hidx
    rcases idx with _ | _ | _ | idx
    · exact ⟨.sort l2, hEqA⟩
    · exact ⟨eA2, hEqa⟩
    · exact ⟨eA2, hEqb⟩
    · simp at hidx; omega
  · have hk7 : 7 ≤ k := by
      rw [hNm] at hc
      rcases kissatPrefixEnv_const_cases hk hc with
        h | h | h | h | h | ⟨hk7, _, _⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h
      all_goals try exact hk7
      all_goals
        exfalso; have := h.2.1; revert this
        first
          | exact mk1_ne_mk1 (by decide)
          | exact VName.mkStr1_ne_mkStr2 _ _ _
    rw [hNm] at hTy1 hTy2 hEvEq
    obtain ⟨es1, eb01, eb11, ew1, rfl, hargs1, hes1, heb01, heb11, hew1, hEv1⟩ :=
      kp_wp_apps_inv H hk7 hk hvPos hM hwfB hS0 hTy1
    obtain ⟨es2, eb02, eb12, ew2, rfl, hargs2, hes2, heb02, heb12, hew2, hEv2⟩ :=
      kp_wp_apps_inv H hk7 hk hvPos hM hwfB hS0 hTy2
    rw [hEv1, hEv2] at hEvEq
    obtain ⟨hsEq, hb0Eq, hb1Eq, hwEq⟩ := gWpType_tag_inj H bud env U v hEvEq
    have hWpE := kissatPrefix_ge7_wp (ret := ret) hk7 hk
    have hStrM := (gStruct1Type_mem_gSortCar H bud env U v 5 vNameString vNameStringMk hcl
      hWpE.hStr).2
    have hBAM := (gStruct1Type_mem_gSortCar H bud env U v 6 vNameByteArray vNameByteArrayMk hcl
      hWpE.hBA).2
    have hNM := (gNatType_mem_gSortCar H bud env U v hcl hWpE.hStr.hcN hWpE.hStr.hcS
      hWpE.hStr.hokN hWpE.hStr.hokS).2
    have hMStr : gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret
        vNameString [] = gStrTy H bud env U v := by unfold gKissatPrefixM; kp_cm_ite
    have hMBA : gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret
        vNameByteArray [] = gBATy H bud env U v := by unfold gKissatPrefixM; kp_cm_ite
    have hMU : gKissatPrefixM H (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v ret
        vNameUInt64W [] = gNatType H bud env U v := by unfold gKissatPrefixM; kp_cm_ite
    obtain ⟨_, _, hms2, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hes2 hS0.to_envRel
    obtain ⟨_, _, hmb02, _⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM heb02 hS0.to_envRel
    obtain ⟨_, _, hmb12, _⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM heb12 hS0.to_envRel
    obtain ⟨_, _, hmw2, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hew2 hS0.to_envRel
    simp only [gSpineCar, gEval, hMStr, hMBA, hMU] at hms2 hmb02 hmb12 hmw2
    have hRs1 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hes1 hS0).2.1
    have hRs2 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hes2 hS0).2.1
    have hRb01 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM heb01 hS0).2.1
    have hRb02 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM heb02 hS0).2.1
    have hRb11 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM heb11 hS0).2.1
    have hRb12 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM heb12 hS0).2.1
    have hRw1 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hew1 hS0).2.1
    have hRw2 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hew2 hS0).2.1
    simp only [gSpineRel, gEval, hMStr, hMBA, hMU,
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl hes1).1),
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl hes2).1),
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl heb01).1),
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl heb02).1),
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl heb11).1),
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl heb12).1),
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl hew1).1),
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl hew2).1)]
      at hRs1 hRs2 hRb01 hRb02 hRb11 hRb12 hRw1 hRw2
    have hStrSyn : decKSet H (gSyn H (gStrTy H bud env U v)) Γ (.const vNameString []) := by
      unfold gStrTy gStruct1Type; rw [gSyn_gType]
      exact gStruct1Syn_self H bud env U v vNameString hWpE.hStr.hcT hWpE.hStr.hokT Γ
    have hBASyn : decKSet H (gSyn H (gBATy H bud env U v)) Γ (.const vNameByteArray []) := by
      unfold gBATy gStruct1Type; rw [gSyn_gType]
      exact gStruct1Syn_self H bud env U v vNameByteArray hWpE.hBA.hcT hWpE.hBA.hokT Γ
    have hEqs := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hStrM hms2
      ((hsEq Γ es1).mp hRs1) hRs2 hStrSyn
    have hEqb0 := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM hmb02
      ((hb0Eq Γ eb01).mp hRb01) hRb02 hBASyn
    have hEqb1 := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hBAM hmb12
      ((hb1Eq Γ eb11).mp hRb11) hRb12 hBASyn
    have hEqw := gEffRel_defeq_of_mem H bud env U v (l := .succ .zero) H.inBound_one hNM hmw2
      ((hwEq Γ ew1).mp hRw1) hRw2 (gNatSyn_u64 H bud env U v hWpE Γ)
    refine ⟨.nil, hSplitArgs [es1, eb01, eb11, ew1] [es2, eb02, eb12, ew2]
      hargs1.symm hargs2.symm ?_⟩
    intro idx hidx
    rcases idx with _ | _ | _ | _ | idx
    · exact ⟨.const vNameString [], hEqs⟩
    · exact ⟨.const vNameByteArray [], hEqb0⟩
    · exact ⟨.const vNameByteArray [], hEqb1⟩
    · exact ⟨.const vNameUInt64W [], hEqw⟩
    · simp at hidx; omega

/-- Full inductive head/level/parameter/index injectivity across ALL 11 prefixes `k = 0..10`
for ANY `ret : Nat`! -/
theorem ind_inj_kissatPrefix {ret k U : Nat} (hk : k ≤ 10) {v : Nat → Nat}
    (hvPos : ∀ i < U, 1 ≤ v i) {Γ : List VExpr} {x : VExpr}
    {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
    {us1 us2 : List VLevel} {ps1 ps2 idxs1 idxs2 : List VExpr}
    (hwf : CtxWfCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) U v Γ)
    (hc : (kissatPrefixEnv ret k).constants (decl.types[d]'hd).name =
      some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hP1 : ps1.length = decl.numParams) (hI1 : idxs1.length = (decl.types[d]'hd).indices.length)
    (hP2 : ps2.length = decl.numParams) (hI2 : idxs2.length = (decl.types[d]'hd).indices.length)
    (hx1 : HasTypeCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const (decl.types[d]'hd).name us1) (ps1 ++ idxs1)))
    (hx2 : HasTypeCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const (decl.types[d]'hd).name us2) (ps2 ++ idxs2))) :
    VLevel.ListEquiv us1 us2 ∧
    (∀ (i : Nat) (hi : i < ps1.length),
      ∃ T, IsDefEqCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
        (fun _ _ _ _ _ _ => False) U v Γ (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
    (∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, IsDefEqCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
        (fun _ _ _ _ _ _ => False) U v Γ (idxs1[j]'hj) (idxs2[j]'(by omega)) T) :=
  ind_inj_kissatPrefix_aux boundedHierarchy8 hk hvPos (gEnvModel_kissatPrefix ret k hk U v hvPos)
    hwf hc hP1 hI1 hP2 hI2 hx1 hx2

/-- **Zero-Residual `#69 CrMetaBaseWfB` Across ALL 11 Prefixes (`k = 0..10`)** for ANY `ret : Nat`
(covering BOTH `envKissat0..envKissat9ModeV` at `ret = 0` AND `envKissat0..envKissat10` at
`ret = 20`, with ZERO `hStr2` residual!). -/
theorem crMetaBaseWfB_kissatPrefix (ret k : Nat) (hk : k ≤ 10) :
    CrMetaBaseWfB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) (fun _ => 1) :=
  crMetaBaseWfB_of_gEnvModel boundedHierarchy8 (kissatPrefixEnv_closed ret k)
    (fun _ => Nat.le_refl 1)
    (fun U => ⟨_, gEnvModel_kissatPrefix ret k hk U (fun _ => 1) (fun _ _ => Nat.le_refl 1)⟩)
    (defEqsSynInvB_kissatPrefix ret k hk)
    (fun hwf hInd hPi hI =>
      pi_ind_disj_kissatPrefix hk (fun _ _ => Nat.le_refl 1) hwf hInd hPi hI)
    (fun hwf hInd hI =>
      sort_ind_disj_kissatPrefix hk (fun _ _ => Nat.le_refl 1) hwf hInd hI)
    (fun _ hQ _ _ _ _ _ _ => quot_inj_kissatPrefix hk _ (fun _ => 1) hQ)
    (fun hwf _ hc hP1 hI1 hP2 hI2 _ _ hx1 hx2 =>
      ind_inj_kissatPrefix hk (fun _ _ => Nat.le_refl 1) hwf hc hP1 hI1 hP2 hI2 hx1 hx2)

/-- Direct `BetaOneSoundCastBWf` across ALL 11 prefixes `k = 0..10` for ANY `ret : Nat`. -/
theorem betaOneSoundCastBWf_kissatPrefix (ret k : Nat) (hk : k ≤ 10) :
    BetaOneSoundCastBWf InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (fun _ _ _ _ _ _ => False) (fun _ => 1) :=
  betaOneSoundCastBWf_of_gEnvModel boundedHierarchy8 (kissatPrefixEnv_closed ret k)
    (fun _ => Nat.le_refl 1)
    (fun U => ⟨_, gEnvModel_kissatPrefix ret k hk U (fun _ => 1) (fun _ _ => Nat.le_refl 1)⟩)
    (defEqsSynInvB_kissatPrefix ret k hk)

end

/-! ## 2. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 ind_inj_kissatPrefix
#assert_std3 crMetaBaseWfB_kissatPrefix
#assert_std3 betaOneSoundCastBWf_kissatPrefix

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsCrMeta
