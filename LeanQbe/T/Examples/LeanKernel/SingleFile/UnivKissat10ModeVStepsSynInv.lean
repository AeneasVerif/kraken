/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsGEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsSynInvHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNat
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete 10-Decl Mode-V `bs_kissat` Prefix `DefEqsSynInvB` & `DefEqsLamInvCastB`
(`SingleFile/UnivKissat10ModeVStepsSynInv`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) full syntactic inversion
(`DefEqsSynInvB InBound8`) and cast-lifted `lam`-inversion (`DefEqsLamInvCastB InBound8`) across
ALL 11 prefixes `k = 0..10` of `bs_kissat` (`ret = 0`, `envKissat0..envKissat9ModeV`) and
`bs_kissat_cic` / Mode-V faithful (`ret = 20`, `envKissat0..envKissat10`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsSynInv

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
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNatBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvSynInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsGEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsSynInvHelpers

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10ModeVStepsSynInv leaked arch imports: {arch.toList}"

private theorem hB0 {InBound : Nat → Prop} (H : SemHierarchy InBound) (v : Nat → Nat) :
    InBound (VLevel.zero.eval v) := H.inBound_zero

private theorem hB1 {InBound : Nat → Prop} (H : SemHierarchy InBound) (v : Nat → Nat) :
    InBound ((VLevel.succ .zero).eval v) := H.inBound_one

private theorem ibImax {InBound : Nat → Prop} (H : SemHierarchy InBound) {a b : Nat}
    (ha : InBound a) (hb : InBound b) : InBound (if b = 0 then 0 else max a b) := by
  by_cases h0 : b = 0
  · simp [h0, H.inBound_zero]
  · simp only [h0, ↓reduceIte]
    by_cases hle : a ≤ b
    · rw [Nat.max_eq_right hle]; exact hb
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]; exact ha

private theorem na_lt0 (m : Nat) : ¬ (m + 1 < 0) := by omega
private theorem na_lt1 (m : Nat) : ¬ (m + 2 < 1) := by omega
private theorem na_lt2 (m : Nat) : ¬ (m + 3 < 2) := by omega
private theorem na_lt3 (m : Nat) : ¬ (m + 4 < 3) := by omega
private theorem na_lt4 (m : Nat) : ¬ (m + 5 < 4) := by omega
private theorem na_lt5 (m : Nat) : ¬ (m + 6 < 5) := by omega
private theorem na_eq0 (m : Nat) : ¬ (m + 1 = 0) := by omega
private theorem na_eq1 (m : Nat) : ¬ (m + 2 = 1) := by omega
private theorem na_eq2 (m : Nat) : ¬ (m + 3 = 2) := by omega
private theorem na_eq3 (m : Nat) : ¬ (m + 4 = 3) := by omega
private theorem na_eq4 (m : Nat) : ¬ (m + 5 = 4) := by omega
private theorem na_eq5 (m : Nat) : ¬ (m + 6 = 5) := by omega
private theorem na_sub1 (m : Nat) : m + 1 - 1 = m := by omega
private theorem na_sub2 (m : Nat) : m + 2 - 1 = m + 1 := by omega
private theorem na_sub3 (m : Nat) : m + 3 - 1 = m + 2 := by omega
private theorem na_sub4 (m : Nat) : m + 4 - 1 = m + 3 := by omega
private theorem na_sub5 (m : Nat) : m + 5 - 1 = m + 4 := by omega

private theorem kissatPrefix_ambientExt (ret : Nat) {k1 k2 : Nat} (hle : k1 ≤ k2) (h2 : k2 ≤ 10) :
    AmbientExt (kissatPrefixBud ret k1) (kissatPrefixEnv ret k1)
      (kissatPrefixBud ret k2) (kissatPrefixEnv ret k2) where
  env_le := kissatPrefixEnv_le_of_le ret hle h2
  envA_closed := kissatPrefixEnv_closed ret k2
  const_iff := fun c ci us hc => by
    have h1 : k1 ≤ 10 := Nat.le_trans hle h2
    have hc2 := (kissatPrefixEnv_le_of_le ret hle h2).1 c ci hc
    exact (kissatPrefixBud_okConst_iff_10 ret k2 h2 (by simp [hc2])).trans
      (kissatPrefixBud_okConst_iff_10 ret k1 h1 (by simp [hc])).symm
  defeq_iff := fun df us hd => by
    have h1 : k1 ≤ 10 := Nat.le_trans hle h2
    have hd2 := (kissatPrefixEnv_le_of_le ret hle h2).2 df hd
    exact (kissatPrefixBud_okDefEq_iff_10 ret k2 h2 hd2).trans
      (kissatPrefixBud_okDefEq_iff_10 ret k1 h1 hd).symm

/-! ## 1. Prefixes `k = 1` (`False`) & `k = 2` (`Nat`, via `defEqsSynInvB_addNat`) -/

private theorem defEqsSynInvB_kissat1 (H : SemHierarchy InBound8) :
    DefEqsSynInvB InBound8 budKissat1 envKissat1 where
  pi_inv := fun _ _ hd => False.elim ((envKissat1_defeqs_iff _).mp hd)
  no_sort := fun _ hd => False.elim ((envKissat1_defeqs_iff _).mp hd)
  no_forallE := fun _ hd => False.elim ((envKissat1_defeqs_iff _).mp hd)
  no_app := fun _ hd => False.elim ((envKissat1_defeqs_iff _).mp hd)
  const_ty := fun _ _ hd => False.elim ((envKissat1_defeqs_iff _).mp hd)
  lam_ty := fun _ _ hd => False.elim ((envKissat1_defeqs_iff _).mp hd)
  const_ty_equiv := fun {c ci ls1 ls2 U v} hc hl1 hl2 hw1 hw2 heq hok => by
    have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 0
    have hF : envKissat1.constants vNameFalse = some ⟨0, .sort .zero⟩ :=
      (kissatPrefix_ge1_lookups (ret := 0) (k := 1) (Nat.le_refl 1) (by decide)).1
    have hokF : budKissat1.okConst vNameFalse [] :=
      kissatPrefix_okC (ret := 0) (k := 1) (by decide) hF hB.hokF
    rcases kissatPrefixEnv_const_cases (ret := 0) (k := 1) (by decide) hc with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    all_goals try exact False.elim (by have := h.1; omega)
    · cases ls1 with | nil => cases hl1 | cons l1 t1 =>
      cases t1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | nil => cases hl2 | cons l2 t2 =>
      cases t2 with | cons _ _ => cases hl2 | nil =>
      cases heq with | cons heql _ =>
      have hok10 := kissatPrefix_okC_to10 (ret := 0) (k := 1) (by decide) hc hok
      simp only [List.map_cons, List.map_nil] at hok10
      have hBlS : InBound8 (l1.eval v + 1) := hB.hFRec _ hok10
      have hBl : InBound8 (l1.eval v) := H.inBound_down (Nat.le_succ _) hBlS
      have hFC : ∀ Γ, HasTypeB InBound8 budKissat1 envKissat1 U v Γ
          (.const vNameFalse []) (.sort .zero) := fun _ =>
        .constDF hF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF
      have hMot := IsDefEqB.forallEDF H.inBound_zero hBlS (hFC [])
        (.sortDF (hw1 l1 (by simp)) (hw2 l2 (by simp)) heql hBlS)
      have hMotU : InBound8 ((VLevel.imax .zero (.succ l1)).eval v) :=
        inBound_imax H (hB0 H v) (show InBound8 ((VLevel.succ l1).eval v) from hBlS)
      let mot1 := VExpr.forallE (.const vNameFalse []) (.sort l1)
      have hm1 : HasTypeB InBound8 budKissat1 envKissat1 U v [.const vNameFalse [], mot1]
          (.bvar 1) mot1 := by
        simpa [HasTypeB, mot1, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound8) (bud := budKissat1) (env := envKissat1)
            (U := U) (v := v) (.succ (.zero (Γ := []) (A := mot1))))
      have hf0 : HasTypeB InBound8 budKissat1 envKissat1 U v [.const vNameFalse [], mot1]
          (.bvar 0) (.const vNameFalse []) := by
        simpa [HasTypeB, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound8) (bud := budKissat1) (env := envKissat1)
            (U := U) (v := v) (.zero (Γ := [mot1]) (A := .const vNameFalse [])))
      have hTail : HasTypeB InBound8 budKissat1 envKissat1 U v [mot1]
          (.forallE (.const vNameFalse []) (.app (.bvar 1) (.bvar 0)))
          (.sort (.imax .zero l1)) :=
        .forallEDF H.inBound_zero hBl (hFC _)
          (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm1 hf0)
      have hTailU : InBound8 ((VLevel.imax .zero l1).eval v) := inBound_imax H (hB0 H v) hBl
      refine ⟨_, inBound_imax H hMotU hTailU, ?_⟩
      simpa [falseRecTyK, mot1, VExpr.instL, VLevel.inst] using
        IsDefEqB.forallEDF hMotU hTailU hMot hTail
    · cases ls1 with | cons _ _ => cases hl1 | nil =>
      cases ls2 with | cons _ _ => cases hl2 | nil =>
      exact ⟨.succ .zero, H.inBound_one,
        .sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one⟩

private theorem defEqsSynInvB_kissat2 (H : SemHierarchy InBound8) :
    DefEqsSynInvB InBound8 budKissat2 envKissat2 := by
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 0
  obtain ⟨hN, hZ, hS, hNR, hdNZ, hdNS⟩ :=
    kissatPrefix_ge2_lookups (ret := 0) (k := 2) (Nat.le_refl 2) (by decide)
  have hAmb12 := kissatPrefix_ambientExt 0 (k1 := 1) (k2 := 2) (by decide) (by decide)
  have hFr : ∀ c, c ≠ vNameFalse.mkRec → c ≠ vNameFalse → envKissat1.constants c = none := by
    intro c h1 h2; rw [envKissat1_const_eq, ite_eq_right h1, ite_eq_right h2]
  have hFalseC : ∀ c us, budKissat1.okConst c us → c = vNameFalse ∨ c = vNameFalse.mkRec := by
    intro c us hok
    by_cases h1 : c = vNameFalse
    · exact Or.inl h1
    · by_cases h2 : c = vNameFalse.mkRec
      · exact Or.inr h2
      · exfalso
        change (addInductBudget (InBound := InBound7) VBudget.empty vFalseDecl
          (fun _ => True)).okConst c us at hok
        have hb1 : (vFalseDecl.indNames.contains c ||
            (vFalseDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c) =
            false := by
          simp [vFalseDecl, VInductDecl.indNames, h1]
        have hb2 : (vFalseDecl.types.map fun it => it.name.mkRec).contains c = false := by
          simp [vFalseDecl, h2]
        dsimp only [addInductBudget] at hok; rw [hb1, hb2] at hok; exact hok
  exact defEqsSynInvB_addNat H (defEqsSynInvB_kissat1 H)
    (fun c us hok => by
      rcases hFalseC c us hok with rfl | rfl
      · exact (hAmb12.const_iff _ _ _
          (kissatPrefix_ge1_lookups (ret := 0) (k := 1) (Nat.le_refl 1) (by decide)).1).mpr hok
      · exact (hAmb12.const_iff _ _ _
          (kissatPrefix_ge1_lookups (ret := 0) (k := 1) (Nat.le_refl 1) (by decide)).2).mpr hok)
    (fun df us hok => by
      change (addInductBudget (InBound := InBound7) VBudget.empty vFalseDecl
        (fun _ => True)).okDefEq df us at hok
      have hi : vFalseDecl.iotaDefEqs = [] := rfl
      have hk0 : vFalseDecl.kDefEq? = none := rfl
      have he : vFalseDecl.structEtaDefEq? = none := rfl
      have hp : vFalseDecl.projRedDefEqs = [] := rfl
      have hu : vFalseDecl.unitEqDefEq? = none := rfl
      dsimp only [addInductBudget] at hok
      rw [hi, hk0, he, hp, hu] at hok; simp [VBudget.empty] at hok)
    (fun c us h1 h2 h3 h4 hok => by
      change (addInductBudget (InBound := InBound7) budKissat1 vNatDecl
        (fun _ => True)).okConst c us at hok
      have hb1 : (vNatDecl.indNames.contains c ||
          (vNatDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c) = false := by
        simp [vNatDecl, VInductDecl.indNames, h1, h2, h3]
      have hb2 : (vNatDecl.types.map fun it => it.name.mkRec).contains c = false := by
        simp [vNatDecl, h4]
      dsimp only [addInductBudget] at hok; rw [hb1, hb2] at hok; exact hok)
    (fun df us h1 h2 hok => by
      change (addInductBudget (InBound := InBound7) budKissat1 vNatDecl
        (fun _ => True)).okDefEq df us at hok
      have hna : df ∉ vNatDecl.allDefEqs := by
        rw [UnivKissatGEnvTrEnv.vNatDecl_allDefEqs_eq]
        change df ∉ [natIotaZeroDfB, natIotaSuccDfB]
        simp [h1, h2]
      simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hna
      dsimp only [addInductBudget] at hok
      simp only [hna.1.1.1.1, hna.1.1.1.2, hna.1.1.2, hna.1.2, hna.2, or_self, ↓reduceIte] at hok
      exact hok)
    (hFr vNameNat (VName.mkStr1_ne_mkStr2 "Nat" "False" "rec")
      (VName.mkStr1_ne_of_ne (by decide)))
    (hFr vNameNatZero
      (fun h => by injection h with h1 _; exact VName.mkStr1_ne_of_ne (by decide) h1)
      (VName.mkStr1_ne_mkStr2 "False" "Nat" "zero").symm)
    (hFr vNameNatSucc
      (fun h => by injection h with h1 _; exact VName.mkStr1_ne_of_ne (by decide) h1)
      (VName.mkStr1_ne_mkStr2 "False" "Nat" "succ").symm)
    (hFr vNameNat.mkRec
      (fun h => by injection h with h1 _; exact VName.mkStr1_ne_of_ne (by decide) h1)
      (VName.mkStr1_ne_mkStr2 "False" "Nat" "rec").symm)
    hB.hB2 (kissatPrefix_okC (by decide) hN hB.hokN) (kissatPrefix_okC (by decide) hZ hB.hokZ)
    (kissatPrefix_okC (by decide) hS hB.hokS)
    (fun k hok => (hB.hNRec k (kissatPrefix_okC_to10 (ret := 0) (k := 2) (by decide) hNR hok)).1)
    (fun k hok =>
      have h10 := hB.hNIotaZ k (kissatPrefix_okD_to10 (ret := 0) (k := 2) (by decide) hdNZ hok)
      ⟨h10.1, kissatPrefix_okC (ret := 0) (k := 2) (by decide) hNR h10.2.1⟩)
    (fun k hok =>
      have h10 := hB.hNIotaS k (kissatPrefix_okD_to10 (ret := 0) (k := 2) (by decide) hdNS hok)
      ⟨h10.1, kissatPrefix_okC (ret := 0) (k := 2) (by decide) hNR h10.2.1⟩)

private theorem kp_const_ty_equiv (H : SemHierarchy InBound8) (ret k : Nat) (hk : k ≤ 10)
    (h10 : k ≠ 10) {c : VName} {ci : VConstant} {ls1 ls2 : List VLevel} {U : Nat} {v : Nat → Nat}
    (hc : (kissatPrefixEnv ret k).constants c = some ci)
    (hl1 : ls1.length = ci.uvars) (hl2 : ls2.length = ci.uvars)
    (hw1 : ∀ l ∈ ls1, l.WF U) (hw2 : ∀ l ∈ ls2, l.WF U) (heq : VLevel.ListEquiv ls1 ls2)
    (hok : (kissatPrefixBud ret k).okConst c (ls1.map (VLevel.eval v))) :
    ∃ u, InBound8 (u.eval v) ∧
      IsDefEqB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) U v []
        (ci.type.instL ls1) (ci.type.instL ls2) (.sort u) := by
  let bud := kissatPrefixBud ret k
  let env := kissatPrefixEnv ret k
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  rcases kissatPrefixEnv_const_cases hk hc with
    ⟨hk10, rfl, rfl⟩ | ⟨hk9, rfl, rfl⟩ | ⟨hk8, rfl, rfl⟩ | ⟨hk7, rfl, rfl⟩ |
    ⟨hk7, rfl, rfl⟩ | ⟨hk7, rfl, rfl⟩ | ⟨hk6, rfl, rfl⟩ | ⟨hk6, rfl, rfl⟩ |
    ⟨hk6, rfl, rfl⟩ | ⟨hk5, rfl, rfl⟩ | ⟨hk5, rfl, rfl⟩ | ⟨hk5, rfl, rfl⟩ |
    ⟨_, rfl, rfl⟩ | ⟨hk3, rfl, rfl⟩ | ⟨hk3, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
    ⟨hk2, rfl, rfl⟩ | ⟨hk2, rfl, rfl⟩ | ⟨hk2, rfl, rfl⟩ | ⟨hk2, rfl, rfl⟩ |
    ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩
  · omega
  · cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    have hWpE := kissatPrefix_ge7_wp (ret := ret) (by omega) hk
    have hBA : ∀ Γ, HasTypeB InBound8 bud env U v Γ
        (.const vNameByteArray []) (.sort (.succ .zero)) := fun _ =>
      .constDF hWpE.hBA.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hWpE.hBA.hokT
    have hU64 : ∀ Γ, HasTypeB InBound8 bud env U v Γ
        (.const vNameUInt64W []) (.sort (.succ .zero)) := fun _ =>
      .constDF hWpE.hcU rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hWpE.hokU
    let Γ3 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
      .const vNameByteArray []]
    have hb2 : HasTypeB InBound8 bud env U v Γ3 (.bvar 2) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.zero (Γ := []) (A := .const vNameByteArray [])))))
    have hb1 : HasTypeB InBound8 bud env U v Γ3 (.bvar 1) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := [.const vNameByteArray []]) (A := .const vNameByteArray []))))
    have hb0 : HasTypeB InBound8 bud env U v Γ3 (.bvar 0) (.const vNameUInt64W []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray []])
            (A := .const vNameUInt64W [])))
    have hI0 := inBound_imax H (hB0 H v) (hB1 H v)
    have hI1 := inBound_imax H (hB1 H v) hI0
    have hI2 := inBound_imax H (hB1 H v) hI1
    refine ⟨_, inBound_imax H (hB1 H v) hI2, ?_⟩
    simpa [vBvSolveTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, vSymExpr_instL] using
      IsDefEqB.forallEDF H.inBound_one hI2 (hBA _)
        (.forallEDF H.inBound_one hI1 (hBA _)
          (.forallEDF H.inBound_one hI0 (hU64 _)
            (.forallEDF H.inBound_zero H.inBound_one
              (kp_hasTypeB_wpApp hWpE (kp_hasTypeB_vSymExpr hWpE Γ3 kissatSymNat) hb2 hb1 hb0)
              (hU64 _))))
  · cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    have hWpE := kissatPrefix_ge7_wp (ret := ret) (by omega) hk
    have hStr : ∀ Γ, HasTypeB InBound8 bud env U v Γ
        (.const vNameString []) (.sort (.succ .zero)) := fun _ =>
      .constDF hWpE.hStr.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hWpE.hStr.hokT
    have hBA : ∀ Γ, HasTypeB InBound8 bud env U v Γ
        (.const vNameByteArray []) (.sort (.succ .zero)) := fun _ =>
      .constDF hWpE.hBA.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hWpE.hBA.hokT
    have hU64 : ∀ Γ, HasTypeB InBound8 bud env U v Γ
        (.const vNameUInt64W []) (.sort (.succ .zero)) := fun _ =>
      .constDF hWpE.hcU rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hWpE.hokU
    let Γ4 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
      .const vNameByteArray [], .const vNameString []]
    have hb3 : HasTypeB InBound8 bud env U v Γ4 (.bvar 3) (.const vNameString []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.succ (.zero (Γ := []) (A := .const vNameString []))))))
    have hb2 : HasTypeB InBound8 bud env U v Γ4 (.bvar 2) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.zero (Γ := [.const vNameString []])
            (A := .const vNameByteArray [])))))
    have hb1 : HasTypeB InBound8 bud env U v Γ4 (.bvar 1) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameString []])
            (A := .const vNameByteArray []))))
    have hb0 : HasTypeB InBound8 bud env U v Γ4 (.bvar 0) (.const vNameUInt64W []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray [],
            .const vNameString []]) (A := .const vNameUInt64W [])))
    have hI0 := inBound_imax H (hB0 H v) (hB1 H v)
    have hI1 := inBound_imax H (hB1 H v) hI0
    have hI2 := inBound_imax H (hB1 H v) hI1
    have hI3 := inBound_imax H (hB1 H v) hI2
    refine ⟨_, inBound_imax H (hB1 H v) hI3, ?_⟩
    simpa [vEvalBinTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL] using
      IsDefEqB.forallEDF H.inBound_one hI3 (hStr _)
        (.forallEDF H.inBound_one hI2 (hBA _)
          (.forallEDF H.inBound_one hI1 (hBA _)
            (.forallEDF H.inBound_one hI0 (hU64 _)
              (.forallEDF H.inBound_zero H.inBound_one
                (kp_hasTypeB_wpApp hWpE hb3 hb2 hb1 hb0) (hU64 _)))))
  · cases ls1 with | nil => cases hl1 | cons l1 t1 =>
    cases t1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons l2 t2 =>
    cases t2 with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons heql _ =>
    have hWpE := kissatPrefix_ge7_wp (ret := ret) hk7 hk
    have hok10 := kissatPrefix_okC_to10 hk hc hok
    simp only [List.map_cons, List.map_nil] at hok10
    exact kp_tyEq_wpRec H hWpE (hw1 l1 (by simp)) (hw2 l2 (by simp)) heql
      (hB.hWpRecC _ hok10).1
  · cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    have hWpE := kissatPrefix_ge7_wp (ret := ret) hk7 hk
    refine ⟨.zero, H.inBound_zero, ?_⟩
    simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using
      kp_hasTypeB_wpApp hWpE (kp_hasTypeB_vSymExpr hWpE [] kissatSymNat)
        (kp_hasTypeB_vBAExpr hWpE [] kissatUnsatProgNat)
        (kp_hasTypeB_vBAExpr hWpE [] kissatFuelNat)
        (kp_hasTypeB_natToU64 H hWpE (hasTypeB_trNatLit bud env U v hWpE [] kissatWorkCap))
  · cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    have hWpE := kissatPrefix_ge7_wp (ret := ret) hk7 hk
    have hStr : ∀ Γ, HasTypeB InBound8 bud env U v Γ
        (.const vNameString []) (.sort (.succ .zero)) := fun _ =>
      .constDF hWpE.hStr.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hWpE.hStr.hokT
    have hBA : ∀ Γ, HasTypeB InBound8 bud env U v Γ
        (.const vNameByteArray []) (.sort (.succ .zero)) := fun _ =>
      .constDF hWpE.hBA.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hWpE.hBA.hokT
    have hU64 : ∀ Γ, HasTypeB InBound8 bud env U v Γ
        (.const vNameUInt64W []) (.sort (.succ .zero)) := fun _ =>
      .constDF hWpE.hcU rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hWpE.hokU
    have hI0 := inBound_imax H (hB1 H v) (hB1 H v)
    have hI1 := inBound_imax H (hB1 H v) hI0
    have hI2 := inBound_imax H (hB1 H v) hI1
    refine ⟨_, inBound_imax H (hB1 H v) hI2, ?_⟩
    simpa [wpIndTyK, VExpr.instL, VLevel.inst] using
      IsDefEqB.forallEDF (hB1 H v) hI2 (hStr _)
        (.forallEDF (hB1 H v) hI1 (hBA _)
          (.forallEDF (hB1 H v) hI0 (hBA _)
            (.forallEDF (hB1 H v) (hB1 H v) (hU64 _)
              (.sortDF (l1 := .zero) (l2 := .zero) trivial trivial (VLevel.equiv_refl _)
                H.inBound_one))))
  · cases ls1 with | nil => cases hl1 | cons u1 t1 =>
    cases t1 with | nil => cases hl1 | cons l1 t1' =>
    cases t1' with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons u2 t2 =>
    cases t2 with | nil => cases hl2 | cons l2 t2' =>
    cases t2' with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons hequ heqt => cases heqt with | cons heql _ =>
    have hEqE := kissatPrefix_ge6_eq (ret := ret) hk6 hk
    have hok10 := kissatPrefix_okC_to10 hk hc hok
    simp only [List.map_cons, List.map_nil] at hok10
    obtain ⟨hBuS, hBlS, hokEq10, hokRefl10, _⟩ := hB.hEqRecC _ _ hok10
    exact kp_tyEq_eqRec H hEqE (hw1 u1 (by simp)) (hw2 u2 (by simp))
      (hw1 l1 (by simp)) (hw2 l2 (by simp)) hequ heql hBuS hBlS
      (kissatPrefix_okC hk hEqE.hcEq hokEq10) (kissatPrefix_okC hk hEqE.hcRefl hokRefl10)
  · cases ls1 with | nil => cases hl1 | cons l1 t1 =>
    cases t1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons l2 t2 =>
    cases t2 with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons heql _ =>
    have hEqE := kissatPrefix_ge6_eq (ret := ret) hk6 hk
    have hok10 := kissatPrefix_okC_to10 hk hc hok
    simp only [List.map_cons, List.map_nil] at hok10
    obtain ⟨hBlS, hokEq10⟩ := hB.hEqReflC _ hok10
    have hBl := H.inBound_down (Nat.le_succ _) hBlS
    have hEqDF : IsDefEqB InBound8 bud env U v [.bvar 0, .sort l1]
        (.const vNameEq [l1]) (.const vNameEq [l2])
        (.forallE (.sort l1) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
      have h0 : IsDefEqB InBound8 bud env U v [.bvar 0, .sort l1]
          (.const vNameEq [l1]) (.const vNameEq [l2]) (eqIndTyK.instL [l1]) :=
        .constDF hEqE.hcEq rfl rfl (fun _ h => by simp at h; exact h ▸ hw1 l1 (by simp))
          (fun _ h => by simp at h; exact h ▸ hw2 l2 (by simp)) (.cons heql .nil)
          (by simpa using kissatPrefix_okC hk hEqE.hcEq hokEq10)
      simpa [eqIndTyK, VExpr.instL, VLevel.inst] using h0
    have hA1 : HasTypeB InBound8 bud env U v [.bvar 0, .sort l1] (.bvar 1) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := []) (A := .sort l1))))
    have ha0 : HasTypeB InBound8 bud env U v [.bvar 0, .sort l1] (.bvar 0) (.bvar 1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [.sort l1]) (A := .bvar 0)))
    have h1 := IsDefEqB.appDF hEqDF hA1
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.zero_add, VExpr.liftN_zero, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 ha0
    simp only [VExpr.inst, VExpr.inst_liftN] at h2
    have h3 := IsDefEqB.appDF h2 ha0
    simp only [VExpr.inst] at h3
    have ha_df : HasTypeB InBound8 bud env U v [.sort l1] (.bvar 0) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := []) (A := .sort l1)))
    refine ⟨_, inBound_imax H (show InBound8 ((VLevel.succ l1).eval v) from hBlS)
      (inBound_imax H hBl (hB0 H v)), ?_⟩
    simpa [eqReflTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, VLevel.inst] using
      IsDefEqB.forallEDF hBlS (inBound_imax H hBl (hB0 H v))
        (.sortDF (hw1 l1 (by simp)) (hw2 l2 (by simp)) heql hBlS)
        (.forallEDF hBl H.inBound_zero ha_df h3)
  · cases ls1 with | nil => cases hl1 | cons l1 t1 =>
    cases t1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons l2 t2 =>
    cases t2 with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons heql _ =>
    have hok10 := kissatPrefix_okC_to10 hk hc hok
    simp only [List.map_cons, List.map_nil] at hok10
    have hBlS := hB.hEqC _ hok10
    have hBl := H.inBound_down (Nat.le_succ _) hBlS
    have ha_df : HasTypeB InBound8 bud env U v [.sort l1] (.bvar 0) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := []) (A := .sort l1)))
    have hb_df : HasTypeB InBound8 bud env U v [.bvar 0, .sort l1] (.bvar 1) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := []) (A := .sort l1))))
    have hI0 := inBound_imax H hBl (hB1 H v)
    have hI1 := inBound_imax H hBl hI0
    refine ⟨_, inBound_imax H (show InBound8 ((VLevel.succ l1).eval v) from hBlS) hI1, ?_⟩
    simpa [eqIndTyK, VExpr.instL, VLevel.inst] using
      IsDefEqB.forallEDF hBlS hI1
        (.sortDF (hw1 l1 (by simp)) (hw2 l2 (by simp)) heql hBlS)
        (.forallEDF hBl hI0 ha_df
          (.forallEDF hBl (hB1 H v) hb_df
            (.sortDF (l1 := .zero) (l2 := .zero) trivial trivial (VLevel.equiv_refl _)
              H.inBound_one)))
  · cases ls1 with | nil => cases hl1 | cons l1 t1 =>
    cases t1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons l2 t2 =>
    cases t2 with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons heql _ =>
    have hBA := kissatPrefix_ge5_structBA (ret := ret) hk5 hk
    have hok10 := kissatPrefix_okC_to10 hk hc hok
    simp only [List.map_cons, List.map_nil] at hok10
    exact kp_tyEq_struct1 H hBA (hw1 l1 (by simp)) (hw2 l2 (by simp)) heql
      (hB.hBARec _ hok10).1
  · cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    have hBA := kissatPrefix_ge5_structBA (ret := ret) hk5 hk
    refine ⟨_, inBound_imax H (hB1 H v) (hB1 H v), ?_⟩
    simpa [VExpr.instL] using IsDefEqB.forallEDF (hB1 H v) (hB1 H v)
      (.constDF (ls1 := []) (ls2 := []) hBA.hcN rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil hBA.hokN)
      (.constDF (ls1 := []) (ls2 := []) hBA.hcT rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil hBA.hokT)
  · cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    exact ⟨.succ (.succ .zero), hB.hB2,
      .sortDF trivial trivial (VLevel.equiv_refl _) hB.hB2⟩
  · cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    exact ⟨.succ (.succ .zero), hB.hB2,
      .sortDF trivial trivial (VLevel.equiv_refl _) hB.hB2⟩
  · cases ls1 with | nil => cases hl1 | cons l1 t1 =>
    cases t1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | nil => cases hl2 | cons l2 t2 =>
    cases t2 with | cons _ _ => cases hl2 | nil =>
    cases heq with | cons heql _ =>
    have hStr := kissatPrefix_ge3_structStr (ret := ret) hk3 hk
    have hok10 := kissatPrefix_okC_to10 hk hc hok
    simp only [List.map_cons, List.map_nil] at hok10
    exact kp_tyEq_struct1 H hStr (hw1 l1 (by simp)) (hw2 l2 (by simp)) heql
      (hB.hStrRec _ hok10).1
  · cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    have hStr := kissatPrefix_ge3_structStr (ret := ret) hk3 hk
    refine ⟨_, inBound_imax H (hB1 H v) (hB1 H v), ?_⟩
    simpa [VExpr.instL] using IsDefEqB.forallEDF (hB1 H v) (hB1 H v)
      (.constDF (ls1 := []) (ls2 := []) hStr.hcN rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil hStr.hokN)
      (.constDF (ls1 := []) (ls2 := []) hStr.hcT rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil hStr.hokT)
  · cases ls1 with | cons _ _ => cases hl1 | nil =>
    cases ls2 with | cons _ _ => cases hl2 | nil =>
    exact ⟨.succ (.succ .zero), hB.hB2,
      .sortDF trivial trivial (VLevel.equiv_refl _) hB.hB2⟩
  · have hAmb := kissatPrefix_ambientExt ret hk2 hk
    have hc2 := (kissatPrefix_ge2_lookups (ret := ret) (k := 2)
      (Nat.le_refl 2) (by decide)).2.2.2.1
    obtain ⟨u, hBu, hD⟩ := (defEqsSynInvB_kissat2 H).const_ty_equiv hc2 hl1 hl2 hw1 hw2 heq
      ((hAmb.const_iff _ _ _ hc2).mp hok)
    exact ⟨u, hBu, isDefEqB_mono_ambient hAmb hD⟩
  · have hAmb := kissatPrefix_ambientExt ret hk2 hk
    have hc2 := (kissatPrefix_ge2_lookups (ret := ret) (k := 2)
      (Nat.le_refl 2) (by decide)).2.2.1
    obtain ⟨u, hBu, hD⟩ := (defEqsSynInvB_kissat2 H).const_ty_equiv hc2 hl1 hl2 hw1 hw2 heq
      ((hAmb.const_iff _ _ _ hc2).mp hok)
    exact ⟨u, hBu, isDefEqB_mono_ambient hAmb hD⟩
  · have hAmb := kissatPrefix_ambientExt ret hk2 hk
    have hc2 := (kissatPrefix_ge2_lookups (ret := ret) (k := 2)
      (Nat.le_refl 2) (by decide)).2.1
    obtain ⟨u, hBu, hD⟩ := (defEqsSynInvB_kissat2 H).const_ty_equiv hc2 hl1 hl2 hw1 hw2 heq
      ((hAmb.const_iff _ _ _ hc2).mp hok)
    exact ⟨u, hBu, isDefEqB_mono_ambient hAmb hD⟩
  · have hAmb := kissatPrefix_ambientExt ret hk2 hk
    have hc2 := (kissatPrefix_ge2_lookups (ret := ret) (k := 2)
      (Nat.le_refl 2) (by decide)).1
    obtain ⟨u, hBu, hD⟩ := (defEqsSynInvB_kissat2 H).const_ty_equiv hc2 hl1 hl2 hw1 hw2 heq
      ((hAmb.const_iff _ _ _ hc2).mp hok)
    exact ⟨u, hBu, isDefEqB_mono_ambient hAmb hD⟩
  · have hAmb := kissatPrefix_ambientExt ret hk1 hk
    have hc1 := (kissatPrefix_ge1_lookups (ret := ret) (k := 1)
      (Nat.le_refl 1) (by decide)).2
    obtain ⟨u, hBu, hD⟩ := (defEqsSynInvB_kissat1 H).const_ty_equiv hc1 hl1 hl2 hw1 hw2 heq
      ((hAmb.const_iff _ _ _ hc1).mp hok)
    exact ⟨u, hBu, isDefEqB_mono_ambient hAmb hD⟩
  · have hAmb := kissatPrefix_ambientExt ret hk1 hk
    have hc1 := (kissatPrefix_ge1_lookups (ret := ret) (k := 1)
      (Nat.le_refl 1) (by decide)).1
    obtain ⟨u, hBu, hD⟩ := (defEqsSynInvB_kissat1 H).const_ty_equiv hc1 hl1 hl2 hw1 hw2 heq
      ((hAmb.const_iff _ _ _ hc1).mp hok)
    exact ⟨u, hBu, isDefEqB_mono_ambient hAmb hD⟩

/-! ## 3. Unified `defEqsSynInvB_kissatPrefix` & `defEqsLamInvCastB_kissatPrefix` (`k = 0..10`) -/

private theorem defEqsSynInvB_kissatPrefix_aux (H : SemHierarchy InBound8)
    (ret k : Nat) (hk : k ≤ 10) :
    DefEqsSynInvB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) := by
  by_cases h0 : k = 0
  · subst h0; exact defEqsSynInvB_empty InBound8 VBudget.empty
  by_cases h10 : k = 10
  · subst h10
    exact defEqsSynInvB_kissat10Param H
      (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret)
      (kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret)
  let bud := kissatPrefixBud ret k
  let env := kissatPrefixEnv ret k
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  have hNoPi : ∀ df, env.defeqs df →
      (∀ A B, df.lhs ≠ .forallE A B) ∧ (∀ A B, df.rhs ≠ .forallE A B) := fun df hdf => by
    rcases kissatPrefixEnv_defeqs_cases hk hdf with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    exact ⟨fun _ _ h => by
        simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK, struct1ProjRedDfK,
          vUInt64DfW, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK, vEvalBinDf, vBvSolveDf] at h,
      fun _ _ h => by
        simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK, struct1ProjRedDfK,
          vUInt64DfW, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK, vEvalBinDf, vEvalBinVal,
          vBvSolveDf, vBvSolveVal] at h⟩
  refine
    { pi_inv := fun df _ hdf _ _ =>
        ⟨fun A B h => absurd h ((hNoPi df hdf).1 A B),
         fun A B h => absurd h ((hNoPi df hdf).2 A B)⟩
      no_sort := fun df hdf => by
        rcases kissatPrefixEnv_defeqs_cases hk hdf with
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
          ⟨_, rfl⟩ <;>
        exact ⟨fun _ h => by
            simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK,
              struct1ProjRedDfK, vUInt64DfW, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK,
              vEvalBinDf, vBvSolveDf] at h,
          fun _ h => by
            simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK,
              struct1ProjRedDfK, vUInt64DfW, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK,
              vEvalBinDf, vEvalBinVal, vBvSolveDf, vBvSolveVal] at h⟩
      no_forallE := hNoPi
      no_app := fun df hdf => by
        rcases kissatPrefixEnv_defeqs_cases hk hdf with
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
          ⟨_, rfl⟩ <;>
        exact ⟨fun _ _ h => by
            simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK,
              struct1ProjRedDfK, vUInt64DfW, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK,
              vEvalBinDf, vBvSolveDf] at h,
          fun _ _ h => by
            simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK,
              struct1ProjRedDfK, vUInt64DfW, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK,
              vEvalBinDf, vEvalBinVal, vBvSolveDf, vBvSolveVal] at h⟩
      const_ty := fun df _ hdf _ _ => by
        rcases kissatPrefixEnv_defeqs_cases hk hdf with
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hk4, rfl⟩ | ⟨_, rfl⟩ |
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hk8, rfl⟩ |
          ⟨hk9, rfl⟩
        all_goals
          try exact ⟨fun _ _ h => by
              simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK,
                struct1ProjRedDfK, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK] at h,
            fun _ _ h => by
              simp [natIotaZeroDfK, natIotaSuccDfK, struct1IotaDfK, struct1EtaDfK,
                struct1ProjRedDfK, eqIotaDfK, eqKDfK, wpIotaDfK, wpKDfK] at h⟩
        · obtain ⟨hU, _⟩ := kissatPrefix_ge4_u64 (ret := ret) hk4 hk
          obtain ⟨hN, _, _, _, _, _⟩ := kissatPrefix_ge2_lookups (ret := ret) (by omega) hk
          refine ⟨fun c ls h => ?_, fun c ls h => ?_⟩
          · simp [vUInt64DfW] at h; rcases h with ⟨rfl, rfl⟩
            exact ⟨_, hU, rfl, (fun _ h => nomatch h), rfl⟩
          · simp [vUInt64DfW] at h; rcases h with ⟨rfl, rfl⟩
            exact ⟨_, hN, rfl, (fun _ h => nomatch h), rfl⟩
        · obtain ⟨hcEv, _⟩ := kissatPrefix_ge8_evalBin (ret := ret) hk8 hk
          refine ⟨fun c ls h => ?_, fun _ _ h => by simp [vEvalBinDf, vEvalBinVal] at h⟩
          simp [vEvalBinDf] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨_, hcEv, rfl, (fun _ h => nomatch h), by
            simp [vEvalBinDf, vEvalBinTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
              VExpr.instL]⟩
        · obtain ⟨hcBv, _⟩ := kissatPrefix_ge9_bvSolve (ret := ret) hk9 hk
          refine ⟨fun c ls h => ?_, fun _ _ h => by simp [vBvSolveDf, vBvSolveVal] at h⟩
          simp [vBvSolveDf] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨_, hcBv, rfl, (fun _ h => nomatch h), by
            simp [vBvSolveDf, vBvSolveTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
              VExpr.instL, vSymExpr_instL]⟩
      lam_ty := fun df us hdf hlen hok => by
        rcases kissatPrefixEnv_defeqs_cases hk hdf with
          ⟨hk2, rfl⟩ | ⟨hk2, rfl⟩ | ⟨hk3, rfl⟩ | ⟨hk3, rfl⟩ | ⟨hk3, rfl⟩ | ⟨_, rfl⟩ |
          ⟨hk5, rfl⟩ | ⟨hk5, rfl⟩ | ⟨hk5, rfl⟩ | ⟨hk6, rfl⟩ | ⟨hk6, rfl⟩ | ⟨hk7, rfl⟩ |
          ⟨hk7, rfl⟩ | ⟨hk8, rfl⟩ | ⟨hk9, rfl⟩
        · have hAmb := kissatPrefix_ambientExt ret hk2 hk
          have hd2 : envKissat2.defeqs natIotaZeroDfK :=
            (kissatPrefix_ge2_lookups (ret := ret) (k := 2) (Nat.le_refl 2) (by decide)).2.2.2.2.1
          have hok2 := (hAmb.defeq_iff _ _ hd2).mp hok
          obtain ⟨hL, hR⟩ := (defEqsSynInvB_kissat2 H).lam_ty _ us hd2 hlen hok2
          exact ⟨fun A b h => let ⟨u, B, hw, hBu, ht, hA, hb⟩ := hL A b h
              ⟨u, B, hw, hBu, ht, hasTypeB_mono_ambient hAmb hA, hasTypeB_mono_ambient hAmb hb⟩,
            fun A b h => let ⟨u, B, hw, hBu, ht, hA, hb⟩ := hR A b h
              ⟨u, B, hw, hBu, ht, hasTypeB_mono_ambient hAmb hA, hasTypeB_mono_ambient hAmb hb⟩⟩
        · have hAmb := kissatPrefix_ambientExt ret hk2 hk
          have hd2 : envKissat2.defeqs natIotaSuccDfK :=
            (kissatPrefix_ge2_lookups (ret := ret) (k := 2) (Nat.le_refl 2) (by decide)).2.2.2.2.2
          have hok2 := (hAmb.defeq_iff _ _ hd2).mp hok
          obtain ⟨hL, hR⟩ := (defEqsSynInvB_kissat2 H).lam_ty _ us hd2 hlen hok2
          exact ⟨fun A b h => let ⟨u, B, hw, hBu, ht, hA, hb⟩ := hL A b h
              ⟨u, B, hw, hBu, ht, hasTypeB_mono_ambient hAmb hA, hasTypeB_mono_ambient hAmb hb⟩,
            fun A b h => let ⟨u, B, hw, hBu, ht, hA, hb⟩ := hR A b h
              ⟨u, B, hw, hBu, ht, hasTypeB_mono_ambient hAmb hA, hasTypeB_mono_ambient hAmb hb⟩⟩
        · cases us with | nil => cases hlen | cons k0 r =>
          cases r with | cons _ _ => cases hlen | nil =>
          have hStr := kissatPrefix_ge3_structStr (ret := ret) hk3 hk
          obtain ⟨hBkS, hokR10⟩ := hB.hStrIota k0 (kissatPrefix_okD_to10 hk hdf hok)
          exact (kp_lam_struct1 H hStr).1 k0 hBkS (kissatPrefix_okC hk hStr.hcR hokR10)
        · cases us with | cons _ _ => cases hlen | nil =>
          exact (kp_lam_struct1 H (kissatPrefix_ge3_structStr (ret := ret) hk3 hk)).2.1
        · cases us with | cons _ _ => cases hlen | nil =>
          exact (kp_lam_struct1 H (kissatPrefix_ge3_structStr (ret := ret) hk3 hk)).2.2
        · exact ⟨fun _ _ h => by simp [vUInt64DfW] at h, fun _ _ h => by simp [vUInt64DfW] at h⟩
        · cases us with | nil => cases hlen | cons k0 r =>
          cases r with | cons _ _ => cases hlen | nil =>
          have hBA := kissatPrefix_ge5_structBA (ret := ret) hk5 hk
          obtain ⟨hBkS, hokR10⟩ := hB.hBAIota k0 (kissatPrefix_okD_to10 hk hdf hok)
          exact (kp_lam_struct1 H hBA).1 k0 hBkS (kissatPrefix_okC hk hBA.hcR hokR10)
        · cases us with | cons _ _ => cases hlen | nil =>
          exact (kp_lam_struct1 H (kissatPrefix_ge5_structBA (ret := ret) hk5 hk)).2.1
        · cases us with | cons _ _ => cases hlen | nil =>
          exact (kp_lam_struct1 H (kissatPrefix_ge5_structBA (ret := ret) hk5 hk)).2.2
        · cases us with | nil => cases hlen | cons u0 r =>
          cases r with | nil => cases hlen | cons k0 r' =>
          cases r' with | cons _ _ => cases hlen | nil =>
          have hEqE := kissatPrefix_ge6_eq (ret := ret) hk6 hk
          obtain ⟨hBuS, hBkS, hokEq10, hokRefl10, hokRec10⟩ :=
            hB.hEqIota u0 k0 (kissatPrefix_okD_to10 hk hdf hok)
          exact (kp_lam_eq H hEqE hBuS hBkS (kissatPrefix_okC hk hEqE.hcEq hokEq10)
            (kissatPrefix_okC hk hEqE.hcRefl hokRefl10)
            (kissatPrefix_okC hk hEqE.hcRec hokRec10)).1
        · cases us with | nil => cases hlen | cons u0 r =>
          cases r with | nil => cases hlen | cons k0 r' =>
          cases r' with | cons _ _ => cases hlen | nil =>
          have hEqE := kissatPrefix_ge6_eq (ret := ret) hk6 hk
          obtain ⟨hBuS, hBkS, hokEq10, hokRefl10, hokRec10⟩ :=
            hB.hEqK u0 k0 (kissatPrefix_okD_to10 hk hdf hok)
          exact (kp_lam_eq H hEqE hBuS hBkS (kissatPrefix_okC hk hEqE.hcEq hokEq10)
            (kissatPrefix_okC hk hEqE.hcRefl hokRefl10)
            (kissatPrefix_okC hk hEqE.hcRec hokRec10)).2
        · cases us with | nil => cases hlen | cons k0 r =>
          cases r with | cons _ _ => cases hlen | nil =>
          have hWpE := kissatPrefix_ge7_wp (ret := ret) hk7 hk
          obtain ⟨hBkS, hokRec10⟩ := hB.hWpIota k0 (kissatPrefix_okD_to10 hk hdf hok)
          exact (kp_lam_wp H hWpE hBkS (kissatPrefix_okC hk hWpE.hcRec hokRec10)).1
        · cases us with | nil => cases hlen | cons k0 r =>
          cases r with | cons _ _ => cases hlen | nil =>
          have hWpE := kissatPrefix_ge7_wp (ret := ret) hk7 hk
          obtain ⟨hBkS, hokRec10⟩ := hB.hWpK k0 (kissatPrefix_okD_to10 hk hdf hok)
          exact (kp_lam_wp H hWpE hBkS (kissatPrefix_okC hk hWpE.hcRec hokRec10)).2
        · cases us with | cons _ _ => cases hlen | nil =>
          have hWpE := kissatPrefix_ge7_wp (ret := ret) (by omega) hk
          exact ⟨fun _ _ h => by simp [vEvalBinDf] at h, kp_lam_evalBin H ret hWpE⟩
        · cases us with | cons _ _ => cases hlen | nil =>
          have hWpE := kissatPrefix_ge7_wp (ret := ret) (by omega) hk
          obtain ⟨hcEv, _⟩ := kissatPrefix_ge8_evalBin (ret := ret) (by omega) hk
          exact ⟨fun _ _ h => by simp [vBvSolveDf] at h,
            kp_lam_bvSolve H hWpE hcEv (kissatPrefix_okC hk hcEv hB.hokEv)⟩
      const_ty_equiv := fun hc hl1 hl2 hw1 hw2 heq hok =>
        kp_const_ty_equiv H ret k hk h10 hc hl1 hl2 hw1 hw2 heq hok }

public section

/-- Full syntactic inversion (`DefEqsSynInvB InBound8`) across ALL 11 prefixes `k = 0..10` for
ANY `ret : Nat` (zero big-nat unfolding!). -/
theorem defEqsSynInvB_kissatPrefix (ret k : Nat) (hk : k ≤ 10) :
    DefEqsSynInvB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) :=
  defEqsSynInvB_kissatPrefix_aux boundedHierarchy8 ret k hk

/-- Cast-lifted `lam`-inversion (`DefEqsLamInvCastB InBound8`) across ALL 11 prefixes `k = 0..10`
for ANY `ret : Nat` and ANY `oc`. -/
theorem defEqsLamInvCastB_kissatPrefix (ret k : Nat) (hk : k ≤ 10)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) :
    DefEqsLamInvCastB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) oc := by
  have hSyn := defEqsSynInvB_kissatPrefix ret k hk
  intro df us hd hlen hok
  obtain ⟨hL, hR⟩ := hSyn.lam_ty df us hd hlen hok
  exact ⟨fun A b h => let ⟨u, B, _, hBu, _, hA, hb⟩ := hL A b h
           ⟨u, B, hBu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩,
         fun A b h => let ⟨u, B, _, hBu, _, hA, hb⟩ := hR A b h
           ⟨u, B, hBu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩⟩

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 defEqsSynInvB_kissatPrefix
#assert_std3 defEqsLamInvCastB_kissatPrefix

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsSynInv
