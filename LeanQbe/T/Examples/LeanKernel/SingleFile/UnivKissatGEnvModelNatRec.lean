/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Glued `Nat.rec.{u}` `const_ok` & Both Iota `defeq_ok` (`natIotaZeroDfK`, `natIotaSuccDfK`)
(`SingleFile/UnivKissatGEnvModelNatRec`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) completion of the glued `Nat` model:

1. `gNat_iotaZero_apply` & `gNat_iotaSucc_apply`: closed β-applied 13-rule `IsDefEqB` reductions
   from `natIotaZeroDfK` & `natIotaSuccDfK`.
2. `gNatRec_const_ok`: complete 5-conjunct `GConstOkAt` for `Nat.rec.{l}` (by structural induction
   on `k` for `gNatElem k base`, covering BOTH standard numerals AND neutral `Nat` terms!).
3. `gNat_iotaZero_defeq_ok` & `gNat_iotaSucc_defeq_ok`: complete 10-conjunct `GDefEqOkAt` for BOTH
   `natIotaZeroDfK` and `natIotaSuccDfK` via `gDefEq_ok_of_pure`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNatRec

open scoped LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool (gEffRel_weaken_ctxConv_aux)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvPure
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatGEnvModelNatRec leaked arch imports: {arch.toList}"

public section

section NatRecOkSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

include H in
/-- Apply `natIotaZeroDfK` to concrete `(em, ecz, ecs)` in any context `Δ`. -/
theorem gNat_iotaZero_apply (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyK⟩)
    (hdZ : env.defeqs natIotaZeroDfK)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameNat.mkRec [l.eval v])
    (hokDZ : bud.okDefEq natIotaZeroDfK [l.eval v])
    {Δ : List VExpr} {em ecz ecs : VExpr}
    (hem : HasTypeB InBound bud env U v Δ em (.forallE (.const vNameNat []) (.sort l)))
    (hecz : HasTypeB InBound bud env U v Δ ecz (.app em (.const vNameNatZero [])))
    (hecs : HasTypeB InBound bud env U v Δ ecs
      (.forallE (.const vNameNat []) (.forallE (.app (em.liftN 1 0) (.bvar 0))
        (.app (em.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1)))))) :
    IsDefEqB InBound bud env U v Δ
      (.app (.app (.app (.app (.const vNameNat.mkRec [l]) em) ecz) ecs) (.const vNameNatZero []))
      ecz (.app em (.const vNameNatZero [])) := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBll : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hBcs : InBound ((VLevel.imax (.succ .zero) (.imax l l)).eval v) :=
    inBound_imax H H.inBound_one hBll
  have hNTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN
  have hZTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNatZero []) (.const vNameNat []) :=
    fun _ => .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  have hSTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    fun _ => .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
  have hRTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNat.mkRec [l])
      (natRecTyK.instL [l]) := fun _ =>
    .constDF hcR rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
      (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
      (by simpa using hokR)
  have hEx : IsDefEqB InBound bud env U v Δ (natIotaZeroDfK.lhs.instL [l])
      (natIotaZeroDfK.rhs.instL [l]) (natIotaZeroDfK.type.instL [l]) :=
    .extra hdZ rfl (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokDZ)
  simp only [natIotaZeroDfK, VExpr.instL, VLevel.inst, List.map_cons, List.map_nil,
    List.getD_cons_zero] at hEx
  have hA1 := IsDefEqB.appDF hEx hem
  simp [VExpr.inst, VExpr.liftN_zero] at hA1
  have hA2 := IsDefEqB.appDF hA1 hecz
  simp [VExpr.inst, VExpr.inst_liftN_ge em ecz 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
    VExpr.inst_liftN_ge em ecz 2 0 2 (Nat.zero_le _) (Nat.le_refl _)] at hA2
  have hA3 := IsDefEqB.appDF hA2 hecs
  simp [VExpr.inst, VExpr.inst_liftN] at hA3
  have hMotTy : HasTypeB InBound bud env U v Δ (.forallE (.const vNameNat []) (.sort l))
      (.sort (.imax (.succ .zero) (.succ l))) :=
    .forallEDF H.inBound_one hBs (hNTy Δ) (.sortDF hwl hwl (VLevel.equiv_refl l) hBs)
  have hZAppTy : HasTypeB InBound bud env U v Δ (.app em (.const vNameNatZero [])) (.sort l) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hem (hZTy Δ)
  have hCsTy : HasTypeB InBound bud env U v Δ
      (.forallE (.const vNameNat []) (.forallE (.app (em.liftN 1 0) (.bvar 0))
        (.app (em.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1)))))
      (.sort (.imax (.succ .zero) (.imax l l))) := by
    have hemW1 : HasTypeB InBound bud env U v (.const vNameNat [] :: Δ) (em.liftN 1 0)
        (.forallE (.const vNameNat []) (.sort l)) := by
      simpa [HasTypeB, VExpr.liftN] using IsDefEqB.weakenN (Δ := [.const vNameNat []]) hcl hem
    have hD1 : HasTypeB InBound bud env U v (.const vNameNat [] :: Δ)
        (.app (em.liftN 1 0) (.bvar 0)) (.sort l) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hemW1 (.bvar .zero)
    have hemW2 : HasTypeB InBound bud env U v
        (.app (em.liftN 1 0) (.bvar 0) :: .const vNameNat [] :: Δ) (em.liftN 2 0)
        (.forallE (.const vNameNat []) (.sort l)) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.weakenN (Δ := [.app (em.liftN 1 0) (.bvar 0), .const vNameNat []]) hcl hem
    have hC1 : HasTypeB InBound bud env U v
        (.app (em.liftN 1 0) (.bvar 0) :: .const vNameNat [] :: Δ)
        (.app (em.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))) (.sort l) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hemW2 (by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSTy _) (.bvar (.succ .zero)))
    exact .forallEDF H.inBound_one hBll (hNTy Δ) (.forallEDF hBl hBl hD1 hC1)
  have hBuild : ∀ (body : VExpr),
      (∀ Γ', HasTypeB InBound bud env U v
        (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))) ::
         .app (.bvar 0) (.const vNameNatZero []) ::
         .forallE (.const vNameNat []) (.sort l) :: Γ')
        body (.app (.bvar 2) (.const vNameNatZero []))) →
      IsDefEqB InBound bud env U v Δ
        (.app (.app (.app (.lam (.forallE (.const vNameNat []) (.sort l))
          (.lam (.app (.bvar 0) (.const vNameNatZero []))
            (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))) body)))
          em) ecz) ecs)
        (((body.inst em 2).inst ecz 1).inst ecs 0) (.app em (.const vNameNatZero [])) := by
    intro body hBody
    have hZ0 : HasTypeB InBound bud env U v (.forallE (.const vNameNat []) (.sort l) :: Δ)
        (.app (.bvar 0) (.const vNameNatZero [])) (.sort l) := by
      have hb0 : HasTypeB InBound bud env U v (.forallE (.const vNameNat []) (.sort l) :: Δ)
          (.bvar 0) (.forallE (.const vNameNat []) (.sort l)) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := .forallE (.const vNameNat []) (.sort l) :: Δ) .zero
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hb0 (hZTy _)
    have hCs0 : HasTypeB InBound bud env U v
        (.app (.bvar 0) (.const vNameNatZero []) :: .forallE (.const vNameNat []) (.sort l) :: Δ)
        (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
        (.sort (.imax (.succ .zero) (.imax l l))) := by
      have hD : HasTypeB InBound bud env U v
          (.const vNameNat [] :: .app (.bvar 0) (.const vNameNatZero []) ::
           .forallE (.const vNameNat []) (.sort l) :: Δ) (.app (.bvar 2) (.bvar 0)) (.sort l) := by
        have hb2 : HasTypeB InBound bud env U v
            (.const vNameNat [] :: .app (.bvar 0) (.const vNameNatZero []) ::
             .forallE (.const vNameNat []) (.sort l) :: Δ) (.bvar 2)
            (.forallE (.const vNameNat []) (.sort l)) := by
          simpa [HasTypeB, VExpr.liftN] using
            IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
              (Γ := .const vNameNat [] :: .app (.bvar 0) (.const vNameNatZero []) ::
                .forallE (.const vNameNat []) (.sort l) :: Δ) (.succ (.succ .zero))
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hb2 (.bvar .zero)
      have hC : HasTypeB InBound bud env U v
          (.app (.bvar 2) (.bvar 0) :: .const vNameNat [] ::
           .app (.bvar 0) (.const vNameNatZero []) :: .forallE (.const vNameNat []) (.sort l) :: Δ)
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))) (.sort l) := by
        have hb3 : HasTypeB InBound bud env U v
            (.app (.bvar 2) (.bvar 0) :: .const vNameNat [] ::
             .app (.bvar 0) (.const vNameNatZero []) ::
             .forallE (.const vNameNat []) (.sort l) :: Δ) (.bvar 3)
            (.forallE (.const vNameNat []) (.sort l)) := by
          simpa [HasTypeB, VExpr.liftN] using
            IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
              (Γ := .app (.bvar 2) (.bvar 0) :: .const vNameNat [] ::
                .app (.bvar 0) (.const vNameNatZero []) ::
                .forallE (.const vNameNat []) (.sort l) :: Δ) (.succ (.succ (.succ .zero)))
        have hb1 : HasTypeB InBound bud env U v
            (.app (.bvar 2) (.bvar 0) :: .const vNameNat [] ::
             .app (.bvar 0) (.const vNameNatZero []) ::
             .forallE (.const vNameNat []) (.sort l) :: Δ) (.bvar 1) (.const vNameNat []) := by
          simpa [HasTypeB, VExpr.liftN] using
            IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
              (Γ := .app (.bvar 2) (.bvar 0) :: .const vNameNat [] ::
                .app (.bvar 0) (.const vNameNatZero []) ::
                .forallE (.const vNameNat []) (.sort l) :: Δ) (.succ .zero)
        simpa [HasTypeB, VExpr.inst] using
          IsDefEqB.appDF hb3 (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSTy _) hb1)
      exact .forallEDF H.inBound_one hBll (hNTy _) (.forallEDF hBl hBl hD hC)
    have hL2 := IsDefEqB.lamDF hBl hZ0 (.lamDF hBcs hCs0 (hBody Δ))
    have hB1 := IsDefEqB.beta hBim0 hMotTy hL2 hem
    simp [VExpr.inst, VExpr.liftN_zero] at hB1
    have hB1a1 := IsDefEqB.appDF hB1 hecz
    simp [VExpr.inst, VExpr.inst_liftN_ge em ecz 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
      VExpr.inst_liftN_ge em ecz 2 0 2 (Nat.zero_le _) (Nat.le_refl _)] at hB1a1
    have hB1a := IsDefEqB.appDF hB1a1 hecs
    simp [VExpr.inst, VExpr.inst_liftN] at hB1a
    have hL1 := IsDefEqB.subst hcl (.succ (.zero hem)) (.lamDF hBcs hCs0 (hBody Δ))
    simp [VExpr.inst, VExpr.liftN_zero] at hL1
    have hB2 := IsDefEqB.beta hBl hZAppTy hL1 hecz
    simp [VExpr.inst, VExpr.inst_liftN_ge em ecz 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
      VExpr.inst_liftN_ge em ecz 2 0 2 (Nat.zero_le _) (Nat.le_refl _)] at hB2
    have hB2a := IsDefEqB.appDF hB2 hecs
    simp [VExpr.inst, VExpr.inst_liftN] at hB2a
    have hBodySub1 := IsDefEqB.subst hcl (.succ (.succ (.zero hem))) (hBody Δ)
    simp [VExpr.inst, VExpr.liftN_zero] at hBodySub1
    have hL0 := IsDefEqB.subst hcl (.succ (.zero hecz)) hBodySub1
    simp [VExpr.inst, VExpr.inst_liftN_ge em ecz 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
      VExpr.inst_liftN_ge em ecz 2 0 2 (Nat.zero_le _) (Nat.le_refl _)] at hL0
    have hB3 := IsDefEqB.beta hBcs hCsTy hL0 hecs
    simp [VExpr.inst, VExpr.inst_liftN] at hB3
    exact .trans hB1a (.trans hB2a hB3)
  have hLhs := hBuild (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 2)) (.bvar 1))
    (.bvar 0)) (.const vNameNatZero [])) fun Γ' => by
    have h0 := hRTy (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))) ::
      .app (.bvar 0) (.const vNameNatZero []) :: .forallE (.const vNameNat []) (.sort l) :: Γ')
    simp only [natRecTyK, VExpr.instL, VLevel.inst, List.map_nil, List.getD_cons_zero] at h0
    have h1 := IsDefEqB.appDF h0 (by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))) ::
            .app (.bvar 0) (.const vNameNatZero []) ::
            .forallE (.const vNameNat []) (.sort l) :: Γ') (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at h1
    have h2 := IsDefEqB.appDF h1 (by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))) ::
            .app (.bvar 0) (.const vNameNatZero []) ::
            .forallE (.const vNameNat []) (.sort l) :: Γ') (.succ .zero))
    simp [VExpr.inst] at h2
    have h3 := IsDefEqB.appDF h2 (by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))) ::
            .app (.bvar 0) (.const vNameNatZero []) ::
            .forallE (.const vNameNat []) (.sort l) :: Γ') .zero)
    simp [VExpr.inst] at h3
    have h4 := IsDefEqB.appDF h3 (hZTy _)
    simpa [HasTypeB, VExpr.inst, VExpr.liftN] using h4
  have hRhs := hBuild (.bvar 1) fun Γ' => by
    simpa [HasTypeB, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))) ::
          .app (.bvar 0) (.const vNameNatZero []) ::
          .forallE (.const vNameNat []) (.sort l) :: Γ') (.succ .zero)
  simp [VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN,
    VExpr.inst_liftN_ge em ecz 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] at hLhs hRhs
  exact .trans (.symm hLhs) (.trans hA3 hRhs)

include H in
/-- Apply `natIotaSuccDfK` to concrete `(em, ecz, ecs, en)` in any context `Δ`. -/
theorem gNat_iotaSucc_apply (hcl : env.Closed)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyK⟩)
    (hdS : env.defeqs natIotaSuccDfK)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameNat.mkRec [l.eval v])
    (hokDS : bud.okDefEq natIotaSuccDfK [l.eval v])
    {Δ : List VExpr} {em ecz ecs en : VExpr}
    (hem : HasTypeB InBound bud env U v Δ em (.forallE (.const vNameNat []) (.sort l)))
    (hecz : HasTypeB InBound bud env U v Δ ecz (.app em (.const vNameNatZero [])))
    (hecs : HasTypeB InBound bud env U v Δ ecs
      (.forallE (.const vNameNat []) (.forallE (.app (em.liftN 1 0) (.bvar 0))
        (.app (em.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))))))
    (hen : HasTypeB InBound bud env U v Δ en (.const vNameNat [])) :
    IsDefEqB InBound bud env U v Δ
      (.app (.app (.app (.app (.const vNameNat.mkRec [l]) em) ecz) ecs)
        (.app (.const vNameNatSucc []) en))
      (.app (.app ecs en) (.app (.app (.app (.app (.const vNameNat.mkRec [l]) em) ecz) ecs) en))
      (.app em (.app (.const vNameNatSucc []) en)) := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBll : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hBcs : InBound ((VLevel.imax (.succ .zero) (.imax l l)).eval v) :=
    inBound_imax H H.inBound_one hBll
  have hNTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .constDF hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN
  have hZTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNatZero []) (.const vNameNat []) :=
    fun _ => .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  have hSTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    fun _ => .constDF hcS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
  have hRTy : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNat.mkRec [l])
      (natRecTyK.instL [l]) := fun _ =>
    .constDF hcR rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
      (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
      (by simpa using hokR)
  have hEx : IsDefEqB InBound bud env U v Δ (natIotaSuccDfK.lhs.instL [l])
      (natIotaSuccDfK.rhs.instL [l]) (natIotaSuccDfK.type.instL [l]) :=
    .extra hdS rfl (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokDS)
  simp only [natIotaSuccDfK, VExpr.instL, VLevel.inst, List.map_cons, List.map_nil,
    List.getD_cons_zero] at hEx
  have hA1 := IsDefEqB.appDF hEx hem
  simp [VExpr.inst, VExpr.liftN_zero] at hA1
  have hA2 := IsDefEqB.appDF hA1 hecz
  simp [VExpr.inst, VExpr.inst_liftN_ge em ecz 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
    VExpr.inst_liftN_ge em ecz 2 0 2 (Nat.zero_le _) (Nat.le_refl _)] at hA2
  have hA3 := IsDefEqB.appDF hA2 hecs
  simp [VExpr.inst, VExpr.inst_liftN_ge em ecs 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] at hA3
  have hA4 := IsDefEqB.appDF hA3 hen
  simp [VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN] at hA4
  have hMotTy : HasTypeB InBound bud env U v Δ (.forallE (.const vNameNat []) (.sort l))
      (.sort (.imax (.succ .zero) (.succ l))) :=
    .forallEDF H.inBound_one hBs (hNTy Δ) (.sortDF hwl hwl (VLevel.equiv_refl l) hBs)
  have hZAppTy : HasTypeB InBound bud env U v Δ (.app em (.const vNameNatZero [])) (.sort l) := by
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hem (hZTy Δ)
  have hCsTy : HasTypeB InBound bud env U v Δ
      (.forallE (.const vNameNat []) (.forallE (.app (em.liftN 1 0) (.bvar 0))
        (.app (em.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1)))))
      (.sort (.imax (.succ .zero) (.imax l l))) := by
    have hemW1 : HasTypeB InBound bud env U v (.const vNameNat [] :: Δ) (em.liftN 1 0)
        (.forallE (.const vNameNat []) (.sort l)) := by
      simpa [HasTypeB, VExpr.liftN] using IsDefEqB.weakenN (Δ := [.const vNameNat []]) hcl hem
    have hD1 : HasTypeB InBound bud env U v (.const vNameNat [] :: Δ)
        (.app (em.liftN 1 0) (.bvar 0)) (.sort l) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hemW1 (.bvar .zero)
    have hemW2 : HasTypeB InBound bud env U v
        (.app (em.liftN 1 0) (.bvar 0) :: .const vNameNat [] :: Δ) (em.liftN 2 0)
        (.forallE (.const vNameNat []) (.sort l)) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.weakenN (Δ := [.app (em.liftN 1 0) (.bvar 0), .const vNameNat []]) hcl hem
    have hC1 : HasTypeB InBound bud env U v
        (.app (em.liftN 1 0) (.bvar 0) :: .const vNameNat [] :: Δ)
        (.app (em.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))) (.sort l) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hemW2 (by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSTy _) (.bvar (.succ .zero)))
    exact .forallEDF H.inBound_one hBll (hNTy Δ) (.forallEDF hBl hBl hD1 hC1)
  have hBuild : ∀ (body : VExpr),
      (∀ Γ', HasTypeB InBound bud env U v
        (.const vNameNat [] ::
         .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))) ::
         .app (.bvar 0) (.const vNameNatZero []) ::
         .forallE (.const vNameNat []) (.sort l) :: Γ')
        body (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0)))) →
      IsDefEqB InBound bud env U v Δ
        (.app (.app (.app (.app (.lam (.forallE (.const vNameNat []) (.sort l))
          (.lam (.app (.bvar 0) (.const vNameNatZero []))
            (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
              (.lam (.const vNameNat []) body))))
          em) ecz) ecs) en)
        ((((body.inst em 3).inst ecz 2).inst ecs 1).inst en 0)
        (.app em (.app (.const vNameNatSucc []) en)) := by
    intro body hBody
    have hZ0 : HasTypeB InBound bud env U v (.forallE (.const vNameNat []) (.sort l) :: Δ)
        (.app (.bvar 0) (.const vNameNatZero [])) (.sort l) := by
      have hb0 : HasTypeB InBound bud env U v (.forallE (.const vNameNat []) (.sort l) :: Δ)
          (.bvar 0) (.forallE (.const vNameNat []) (.sort l)) := by
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := .forallE (.const vNameNat []) (.sort l) :: Δ) .zero
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hb0 (hZTy _)
    have hCs0 : HasTypeB InBound bud env U v
        (.app (.bvar 0) (.const vNameNatZero []) :: .forallE (.const vNameNat []) (.sort l) :: Δ)
        (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
        (.sort (.imax (.succ .zero) (.imax l l))) := by
      have hD : HasTypeB InBound bud env U v
          (.const vNameNat [] :: .app (.bvar 0) (.const vNameNatZero []) ::
           .forallE (.const vNameNat []) (.sort l) :: Δ) (.app (.bvar 2) (.bvar 0)) (.sort l) := by
        have hb2 : HasTypeB InBound bud env U v
            (.const vNameNat [] :: .app (.bvar 0) (.const vNameNatZero []) ::
             .forallE (.const vNameNat []) (.sort l) :: Δ) (.bvar 2)
            (.forallE (.const vNameNat []) (.sort l)) := by
          simpa [HasTypeB, VExpr.liftN] using
            IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
              (Γ := .const vNameNat [] :: .app (.bvar 0) (.const vNameNatZero []) ::
                .forallE (.const vNameNat []) (.sort l) :: Δ) (.succ (.succ .zero))
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hb2 (.bvar .zero)
      have hC : HasTypeB InBound bud env U v
          (.app (.bvar 2) (.bvar 0) :: .const vNameNat [] ::
           .app (.bvar 0) (.const vNameNatZero []) :: .forallE (.const vNameNat []) (.sort l) :: Δ)
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))) (.sort l) := by
        have hb3 : HasTypeB InBound bud env U v
            (.app (.bvar 2) (.bvar 0) :: .const vNameNat [] ::
             .app (.bvar 0) (.const vNameNatZero []) ::
             .forallE (.const vNameNat []) (.sort l) :: Δ) (.bvar 3)
            (.forallE (.const vNameNat []) (.sort l)) := by
          simpa [HasTypeB, VExpr.liftN] using
            IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
              (Γ := .app (.bvar 2) (.bvar 0) :: .const vNameNat [] ::
                .app (.bvar 0) (.const vNameNatZero []) ::
                .forallE (.const vNameNat []) (.sort l) :: Δ) (.succ (.succ (.succ .zero)))
        have hb1 : HasTypeB InBound bud env U v
            (.app (.bvar 2) (.bvar 0) :: .const vNameNat [] ::
             .app (.bvar 0) (.const vNameNatZero []) ::
             .forallE (.const vNameNat []) (.sort l) :: Δ) (.bvar 1) (.const vNameNat []) := by
          simpa [HasTypeB, VExpr.liftN] using
            IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
              (Γ := .app (.bvar 2) (.bvar 0) :: .const vNameNat [] ::
                .app (.bvar 0) (.const vNameNatZero []) ::
                .forallE (.const vNameNat []) (.sort l) :: Δ) (.succ .zero)
        simpa [HasTypeB, VExpr.inst] using
          IsDefEqB.appDF hb3 (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSTy _) hb1)
      exact .forallEDF H.inBound_one hBll (hNTy _) (.forallEDF hBl hBl hD hC)
    have hL3 := IsDefEqB.lamDF H.inBound_one (hNTy _) (hBody Δ)
    have hB1 := IsDefEqB.beta hBim0 hMotTy (.lamDF hBl hZ0 (.lamDF hBcs hCs0 hL3)) hem
    simp [VExpr.inst, VExpr.liftN_zero] at hB1
    have hB1a1 := IsDefEqB.appDF hB1 hecz
    simp [VExpr.inst, VExpr.inst_liftN_ge em ecz 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
      VExpr.inst_liftN_ge em ecz 2 0 2 (Nat.zero_le _) (Nat.le_refl _)] at hB1a1
    have hB1a2 := IsDefEqB.appDF hB1a1 hecs
    simp [VExpr.inst, VExpr.inst_liftN_ge em ecs 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] at hB1a2
    have hB1a := IsDefEqB.appDF hB1a2 hen
    simp [VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN] at hB1a
    have hS1 := IsDefEqB.subst hcl (.succ (.zero hem)) (.lamDF hBcs hCs0 hL3)
    simp [VExpr.inst, VExpr.liftN_zero] at hS1
    have hB2 := IsDefEqB.beta hBl hZAppTy hS1 hecz
    simp [VExpr.inst, VExpr.inst_liftN_ge em ecz 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
      VExpr.inst_liftN_ge em ecz 2 0 2 (Nat.zero_le _) (Nat.le_refl _)] at hB2
    have hB2a1 := IsDefEqB.appDF hB2 hecs
    simp [VExpr.inst, VExpr.inst_liftN_ge em ecs 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] at hB2a1
    have hB2a := IsDefEqB.appDF hB2a1 hen
    simp [VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN] at hB2a
    have hL3Sub1 := IsDefEqB.subst hcl (.succ (.succ (.zero hem))) hL3
    simp [VExpr.inst, VExpr.liftN_zero] at hL3Sub1
    have hS2 := IsDefEqB.subst hcl (.succ (.zero hecz)) hL3Sub1
    simp [VExpr.inst, VExpr.inst_liftN_ge em ecz 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
      VExpr.inst_liftN_ge em ecz 2 0 2 (Nat.zero_le _) (Nat.le_refl _)] at hS2
    have hB3 := IsDefEqB.beta hBcs hCsTy hS2 hecs
    simp [VExpr.inst, VExpr.inst_liftN_ge em ecs 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] at hB3
    have hB3a := IsDefEqB.appDF hB3 hen
    simp [VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN] at hB3a
    have hBSub1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hem)))) (hBody Δ)
    simp [VExpr.inst, VExpr.liftN_zero] at hBSub1
    have hBSub2 := IsDefEqB.subst hcl (.succ (.succ (.zero hecz))) hBSub1
    simp [VExpr.inst, VExpr.inst_liftN_ge em ecz 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
      VExpr.inst_liftN_ge em ecz 2 0 2 (Nat.zero_le _) (Nat.le_refl _)] at hBSub2
    have hS3 := IsDefEqB.subst hcl (.succ (.zero hecs)) hBSub2
    simp [VExpr.inst, VExpr.inst_liftN_ge em ecs 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] at hS3
    have hB4 := IsDefEqB.beta H.inBound_one (hNTy Δ) hS3 hen
    simp [VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN] at hB4
    exact .trans hB1a (.trans hB2a (.trans hB3a hB4))
  have hLhs := hBuild (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2))
    (.bvar 1)) (.app (.const vNameNatSucc []) (.bvar 0))) fun Γ' => by
    have h0 := hRTy (.const vNameNat [] ::
      .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))) ::
      .app (.bvar 0) (.const vNameNatZero []) :: .forallE (.const vNameNat []) (.sort l) :: Γ')
    simp only [natRecTyK, VExpr.instL, VLevel.inst, List.map_nil, List.getD_cons_zero] at h0
    let Γ4' := VExpr.const vNameNat [] ::
      .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))) ::
      .app (.bvar 0) (.const vNameNatZero []) :: .forallE (.const vNameNat []) (.sort l) :: Γ'
    have h1 := IsDefEqB.appDF h0 (by
      simpa [HasTypeB, Γ4', VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ4') (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, VExpr.liftN] at h1
    have h2 := IsDefEqB.appDF h1 (by
      simpa [HasTypeB, Γ4', VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ4') (.succ (.succ .zero)))
    simp [VExpr.inst] at h2
    have h3 := IsDefEqB.appDF h2 (by
      simpa [HasTypeB, Γ4', VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ4') (.succ .zero))
    simp [VExpr.inst] at h3
    have hSn : HasTypeB InBound bud env U v Γ4' (.app (.const vNameNatSucc []) (.bvar 0))
        (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hSTy _) (.bvar .zero)
    have h4 := IsDefEqB.appDF h3 hSn
    simpa [HasTypeB, VExpr.inst, VExpr.liftN] using h4
  have hRhs := hBuild (.app (.app (.bvar 1) (.bvar 0))
    (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2))
      (.bvar 1)) (.bvar 0))) fun Γ' => by
    let Γ4' := VExpr.const vNameNat [] ::
      .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))) ::
      .app (.bvar 0) (.const vNameNatZero []) :: .forallE (.const vNameNat []) (.sort l) :: Γ'
    have h0 := hRTy Γ4'
    simp only [natRecTyK, VExpr.instL, VLevel.inst, List.map_nil, List.getD_cons_zero] at h0
    have h1 := IsDefEqB.appDF h0 (by
      simpa [HasTypeB, Γ4', VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ4') (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, VExpr.liftN] at h1
    have h2 := IsDefEqB.appDF h1 (by
      simpa [HasTypeB, Γ4', VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ4') (.succ (.succ .zero)))
    simp [VExpr.inst] at h2
    have h3 := IsDefEqB.appDF h2 (by
      simpa [HasTypeB, Γ4', VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ4') (.succ .zero))
    simp [VExpr.inst] at h3
    have hRecN := IsDefEqB.appDF h3 (.bvar .zero)
    simp [VExpr.inst, VExpr.liftN] at hRecN
    have hb1 : HasTypeB InBound bud env U v Γ4' (.bvar 1)
        (.forallE (.const vNameNat []) (.forallE (.app (.bvar 4) (.bvar 0))
          (.app (.bvar 5) (.app (.const vNameNatSucc []) (.bvar 1))))) := by
      simpa [HasTypeB, Γ4', VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ4') (.succ .zero)
    have hCs1 := IsDefEqB.appDF hb1 (.bvar .zero)
    simp [VExpr.inst, VExpr.liftN] at hCs1
    have hCs2 := IsDefEqB.appDF hCs1 hRecN
    simpa [HasTypeB, VExpr.inst, VExpr.liftN] using hCs2
  simp [VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN,
    VExpr.inst_liftN_ge em ecz 2 0 2 (Nat.zero_le _) (Nat.le_refl _),
    VExpr.inst_liftN_ge em ecs 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
    VExpr.inst_liftN_ge ecz ecs 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] at hLhs hRhs
  exact .trans (.symm hLhs) (.trans hA4 hRhs)

private theorem gNatRec_pure_teles {M : VName → List VLevel → H.Val}
    {P : VName → List VLevel → Prop}
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    (hPN : P vNameNat []) (hPZ : P vNameNatZero []) (hPS : P vNameNatSucc [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1)) :
    let tMot := VExpr.forallE (.const vNameNat []) (.sort l)
    let tCz := VExpr.app (.bvar 0) (.const vNameNatZero [])
    let tCs := VExpr.forallE (.const vNameNat [])
      (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))
    HasTypeBPure H bud env U v M P [] tMot (.sort (.imax (.succ .zero) (.succ l))) ∧
    HasTypeBPure H bud env U v M P [tMot] tCz (.sort l) ∧
    HasTypeBPure H bud env U v M P [tCz, tMot] tCs (.sort (.imax (.succ .zero) (.imax l l))) ∧
    HasTypeBPure H bud env U v M P [tCs, tCz, tMot]
      (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))
      (.sort (.imax (.succ .zero) l)) := by
  intro tMot tCz tCs
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBll : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hN : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .const hcN rfl (fun _ h => nomatch h) hokN hPN
  have hZ : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameNatZero []) (.const vNameNat []) :=
    fun _ => .const hcZ rfl (fun _ h => nomatch h) hokZ hPZ
  have hS : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    fun _ => .const hcS rfl (fun _ h => nomatch h) hokS hPS
  have hMotP : HasTypeBPure H bud env U v M P [] tMot (.sort (.imax (.succ .zero) (.succ l))) :=
    .forallE (u := .succ .zero) (w := .succ l) trivial hwl H.inBound_one hBs (hN _) (.sort hwl hBs)
  have hCzP : HasTypeBPure H bud env U v M P [tMot] tCz (.sort l) := by
    have hb0 : HasTypeBPure H bud env U v M P [tMot] (.bvar 0)
        (.forallE (.const vNameNat []) (.sort l)) := by
      simpa [tMot, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [tMot]) .zero
    simpa [tCz, VExpr.inst] using HasTypeBPure.app hb0 (hZ _)
  have hCsP : HasTypeBPure H bud env U v M P [tCz, tMot] tCs
      (.sort (.imax (.succ .zero) (.imax l l))) := by
    have hD : HasTypeBPure H bud env U v M P [.const vNameNat [], tCz, tMot]
        (.app (.bvar 2) (.bvar 0)) (.sort l) := by
      have hb2 : HasTypeBPure H bud env U v M P [.const vNameNat [], tCz, tMot] (.bvar 2)
          (.forallE (.const vNameNat []) (.sort l)) := by
        simpa [tMot, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
          (U := U) (v := v) (M := M) (Pconst := P) (Γ := [.const vNameNat [], tCz, tMot])
          (.succ (.succ .zero))
      simpa [VExpr.inst] using HasTypeBPure.app hb2 (.bvar .zero)
    have hC : HasTypeBPure H bud env U v M P
        [.app (.bvar 2) (.bvar 0), .const vNameNat [], tCz, tMot]
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))) (.sort l) := by
      have hb3 : HasTypeBPure H bud env U v M P
          [.app (.bvar 2) (.bvar 0), .const vNameNat [], tCz, tMot] (.bvar 3)
          (.forallE (.const vNameNat []) (.sort l)) := by
        simpa [tMot, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
          (U := U) (v := v) (M := M) (Pconst := P)
          (Γ := [.app (.bvar 2) (.bvar 0), .const vNameNat [], tCz, tMot])
          (.succ (.succ (.succ .zero)))
      have hSn : HasTypeBPure H bud env U v M P
          [.app (.bvar 2) (.bvar 0), .const vNameNat [], tCz, tMot]
          (.app (.const vNameNatSucc []) (.bvar 1)) (.const vNameNat []) := by
        simpa [VExpr.inst] using HasTypeBPure.app (hS _) (.bvar (.succ .zero))
      simpa [VExpr.inst] using HasTypeBPure.app hb3 hSn
    exact .forallE (u := .succ .zero) (w := .imax l l) trivial ⟨hwl, hwl⟩ H.inBound_one hBll
      (hN _) (.forallE (u := l) (w := l) hwl hwl hBl hBl hD hC)
  have hResP : HasTypeBPure H bud env U v M P [tCs, tCz, tMot]
      (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))
      (.sort (.imax (.succ .zero) l)) := by
    have hb3 : HasTypeBPure H bud env U v M P [.const vNameNat [], tCs, tCz, tMot] (.bvar 3)
        (.forallE (.const vNameNat []) (.sort l)) := by
      simpa [tMot, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [.const vNameNat [], tCs, tCz, tMot])
        (.succ (.succ (.succ .zero)))
    exact .forallE (u := .succ .zero) (w := l) trivial hwl H.inBound_one hBl (hN _)
      (by simpa [VExpr.inst] using HasTypeBPure.app hb3 (.bvar .zero))
  exact ⟨hMotP, hCzP, hCsP, hResP⟩

private theorem gNatRecGo_rel (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyK⟩)
    (hdZ : env.defeqs natIotaZeroDfK) (hdS : env.defeqs natIotaSuccDfK)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameNat.mkRec [l.eval v])
    (hokDZ : bud.okDefEq natIotaZeroDfK [l.eval v])
    (hokDS : bud.okDefEq natIotaSuccDfK [l.eval v])
    {mot cz cs base : H.Val} {Δ : List VExpr} {em ecz ecs : VExpr}
    (hmot : H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun _ => gSort H bud env U v l)))
    (hcz : H.mem cz (gEffCar H bud env U v (gApp H mot (gNatZero H))))
    (hcs : H.mem cs (gEffCar H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun n =>
        gPi H bud env U v (gApp H mot n) fun _ =>
          gApp H mot (gApp H (gNatSuccVal H bud env U v) n))))
    (hb : H.mem base (gNatBaseCar H bud env U v))
    (hRm : gEffRel H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun _ => gSort H bud env U v l) mot Δ em)
    (hRz : gEffRel H bud env U v (gApp H mot (gNatZero H)) cz Δ ecz)
    (hRs : gEffRel H bud env U v
      (gPi H bud env U v (gNatType H bud env U v) fun n =>
        gPi H bud env U v (gApp H mot n) fun _ =>
          gApp H mot (gApp H (gNatSuccVal H bud env U v) n)) cs Δ ecs)
    (hecsTy : HasTypeB InBound bud env U v Δ ecs
      (.forallE (.const vNameNat []) (.forallE (.app (em.liftN 1 0) (.bvar 0))
        (.app (em.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1)))))) :
    ∀ (k : Nat) (ex : VExpr),
      gEffRel H bud env U v (gNatType H bud env U v) (gNatElem H k base) Δ ex →
      gEffRel H bud env U v (gApp H mot (gNatElem H k base))
        (gNatRecGo H bud env U v l mot cz cs base k) Δ
        (.app (.app (.app (.app (.const vNameNat.mkRec [l]) em) ecz) ecs) ex) := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBll : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hBcs : InBound ((VLevel.imax (.succ .zero) (.imax l l)).eval v) :=
    inBound_imax H H.inBound_one hBll
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hZ_mem : H.mem (gNatZero H) (gEffCar H bud env U v (gNatType H bud env U v)) := by
    rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS]
    exact (mem_gNatCar_iff H bud env U v).mpr
      ⟨0, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩
  obtain ⟨hS0M, hAppM, hS2M, hMot⟩ :=
    gNat_mot_aux H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hwl hBs
  have hRelZ : gEffRel H bud env U v (gNatType H bud env U v) (gNatZero H) Δ
      (.const vNameNatZero []) := by
    rw [gNatZero, gEffRel_gNatElem_empty_iff H bud env U v hcl hcN hcS hokN hokS]
    exact .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  have heczTy : HasTypeB InBound bud env U v Δ ecz (.app em (.const vNameNatZero [])) :=
    gEffRel_hasType_of_mem H bud env U v hBl (hAppM hmot hZ_mem) hcz hRz
      ((hMot hmot hRm).2.2 hZ_mem hRelZ)
  intro k; induction k with
  | zero =>
    intro ex hRx
    unfold gNatRecGo
    by_cases he : base = H.empty
    · rw [ite_eq_left he]; subst he
      have hIota := gNat_iotaZero_apply H bud env U v hcl hcN hcZ hcS hcR hdZ hokN hokZ hokS
        hwl hBs hokR hokDZ (hMot hmot hRm).1 heczTy hecsTy
      have hCong := gNatRec_app_isDefEqB H bud env U v hcl hvPos hcN hcZ hcS hcR hokN hokZ hokS
        hwl hwl (VLevel.equiv_refl _) hBs hokR hmot hcz hcs hZ_mem hRm hRm hRz hRz hRs hRs
        hRx hRelZ ((hMot hmot hRm).2.2 hZ_mem hRelZ)
      exact gEffRel_of_defeq_of_mem H bud env U v hBl (hAppM hmot hZ_mem) hcz hRz
        ((hMot hmot hRm).2.2 hZ_mem hRelZ) (.symm (.trans hCong hIota))
    · rw [ite_eq_right he]
      have hx0 : H.mem (gNatElem H 0 base) (gEffCar H bud env U v (gNatType H bud env U v)) := by
        rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS]
        exact (mem_gNatCar_iff H bud env U v).mpr ⟨0, base, hb, rfl⟩
      have hTm : IsTmSyn InBound bud env U v (decKSet H (gSyn H (gApp H mot (gNatElem H 0 base))))
          (natRecNeutSyn H bud env U v l mot cz cs (gNatElem H 0 base)) := by
        obtain ⟨_, _, _, synM, _, _, _, _, hMeq, _, _, hTyM, _⟩ :=
          mem_gSortCar_isGTypeAt H bud env U v (hAppM hmot hx0)
        have hSynEq : gSyn H (gApp H mot (gNatElem H 0 base)) = synM := by rw [hMeq, gSyn_gType]
        refine ⟨fun Δ' e' ⟨_, _, _, _, T, _, _, _, _, hT, he'⟩ => ⟨T, hT, IsDefEqB.refl_l he'⟩,
          fun Δ' pre' e' ⟨em', ecz', ecs', ex'', T, hm', hz', hs', hx', hT, he'⟩ =>
            ⟨em'.liftN pre'.length 0, ecz'.liftN pre'.length 0, ecs'.liftN pre'.length 0,
             ex''.liftN pre'.length 0, T.liftN pre'.length 0,
             gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0M hmot (.refl _) hm',
             gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppM hmot hZ_mem) hcz (.refl _) hz',
             gEffRel_weaken_ctxConv_aux H bud env U v hcl hBcs (hS2M hmot) hcs (.refl _) hs',
             gEffRel_weaken_ctxConv_aux H bud env U v hcl (l := .succ .zero) H.inBound_one hNM hx0
               (.refl _) hx',
             by rw [hSynEq] at hT ⊢; exact hTyM.2.1 Δ' pre' T hT,
             by simpa only [VExpr.liftN] using IsDefEqB.weakenN (Δ := pre') hcl he'⟩,
          fun Δ1' Δ2' e' hcc' ⟨em', ecz', ecs', ex'', T, hm', hz', hs', hx', hT, he'⟩ =>
            ⟨em', ecz', ecs', ex'', T,
             by simpa [VExpr.liftN_zero] using
               gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0M hmot (pre := []) hcc' hm',
             by simpa [VExpr.liftN_zero] using
               gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppM hmot hZ_mem) hcz
                 (pre := []) hcc' hz',
             by simpa [VExpr.liftN_zero] using
               gEffRel_weaken_ctxConv_aux H bud env U v hcl hBcs (hS2M hmot) hcs (pre := [])
                 hcc' hs',
             by simpa [VExpr.liftN_zero] using
               gEffRel_weaken_ctxConv_aux H bud env U v hcl (l := .succ .zero) H.inBound_one hNM hx0
                 (pre := []) hcc' hx',
             by rw [hSynEq] at hT ⊢; exact hTyM.2.2.1 Δ1' Δ2' T hcc' hT,
             isDefEqB_ctxConvB hcl hcc' he'⟩,
          fun Δ' e1 e2 ⟨em1, ecz1, ecs1, ex1, T1, hm1, hz1, hs1, hx1, hT1, he1⟩
              ⟨em2, ecz2, ecs2, ex2, T2, hm2, hz2, hs2, hx2, hT2, he2⟩ A hA =>
            .trans ((gSyn_tyEqGen_of_mem H bud env U v (hAppM hmot hx0) hT1 hA).transfer_isDefEqB
              hBl he1)
              (.trans (gNatRec_app_isDefEqB H bud env U v hcl hvPos hcN hcZ hcS hcR hokN hokZ hokS
                hwl hwl (VLevel.equiv_refl _) hBs hokR hmot hcz hcs hx0 hm1 hm2 hz1 hz2 hs1 hs2
                hx1 hx2 hA)
                (.symm ((gSyn_tyEqGen_of_mem H bud env U v (hAppM hmot hx0)
                  hT2 hA).transfer_isDefEqB hBl he2))),
          fun Δ' e1 e2 ⟨em', ecz', ecs', ex'', T, hm', hz', hs', hx', hT, he1⟩ ⟨A, hA, h12⟩ =>
            ⟨em', ecz', ecs', ex'', T, hm', hz', hs', hx', hT,
             .trans (.symm ((gSyn_tyEqGen_of_mem H bud env U v (hAppM hmot hx0)
               hA hT).transfer_isDefEqB hBl h12)) he1⟩⟩
      refine gEffRefl_rel_of_mem H bud env U v hBl (hAppM hmot hx0) hTm
        ⟨em, ecz, ecs, ex, VExpr.app em ex, hRm, hRz, hRs, hRx, (hMot hmot hRm).2.2 hx0 hRx, ?_⟩
      exact gNatRec_app_isDefEqB H bud env U v hcl hvPos hcN hcZ hcS hcR hokN hokZ hokS hwl hwl
        (VLevel.equiv_refl _) hBs hokR hmot hcz hcs hx0 hRm hRm hRz hRz hRs hRs hRx hRx
        ((hMot hmot hRm).2.2 hx0 hRx)
  | succ k' ih =>
    intro ex hRx
    have hPred : ∃ ep, gEffRel H bud env U v (gNatType H bud env U v) (gNatElem H k' base) Δ ep ∧
        IsDefEqB InBound bud env U v Δ ex (.app (.const vNameNatSucc []) ep)
          (.const vNameNat []) := by
      rw [gEffRel_gNatElem_iff H bud env U v hcl hcN hcS hokN hokS hb] at hRx
      rcases hRx with ⟨rfl, hdeq⟩ | ⟨hne, φ, hφ, hEq, e0, he0, hdeq⟩
      · refine ⟨trNatLit k', ?_, hdeq⟩
        rw [gEffRel_gNatElem_empty_iff H bud env U v hcl hcN hcS hokN hokS]
        have hZ' : HasTypeB InBound bud env U v Δ (.const vNameNatZero []) (.const vNameNat []) :=
          .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
        simpa [vNatSuccIter_zero_eq_trNatLit] using vNatSuccIter_congr_isDefEqB hcS hokS hZ' k'
      · refine ⟨vNatSuccIter k' e0, ?_, hdeq⟩
        rw [gEffRel_gNatElem_iff H bud env U v hcl hcN hcS hokN hokS hb]
        have hNTy : HasTypeB InBound bud env U v Δ e0 (.const vNameNat []) := by
          rcases (mem_gNatBaseCar_iff H bud env U v).mp hb with h0 | ⟨φ', _, hTmφ, hEq'⟩
          · exact False.elim (hne h0)
          · rw [hEq] at hEq'; rw [gData_inj H hEq'] at he0
            exact hTmφ.2.2.2.1 Δ e0 e0 he0 he0 (.const vNameNat [])
              (gNatSyn_self H bud env U v hcN hokN Δ)
        exact Or.inr ⟨hne, φ, hφ, hEq, e0, he0, vNatSuccIter_congr_isDefEqB hcS hokS hNTy k'⟩
    obtain ⟨ep, hRep, _⟩ := hPred
    have hih := ih ep hRep
    have hkM : H.mem (gNatElem H k' base) (gEffCar H bud env U v (gNatType H bud env U v)) := by
      rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS]
      exact (mem_gNatCar_iff H bud env U v).mpr ⟨k', base, hb, rfl⟩
    have hksM : H.mem (gNatElem H (k' + 1) base)
        (gEffCar H bud env U v (gNatType H bud env U v)) := by
      rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS]
      exact (mem_gNatCar_iff H bud env U v).mpr ⟨k' + 1, base, hb, rfl⟩
    have hS2F : ∀ n, H.mem n (gEffCar H bud env U v (gNatType H bud env U v)) →
        H.mem (gPi H bud env U v (gApp H mot n) fun _ =>
            gApp H mot (gApp H (gNatSuccVal H bud env U v) n))
          (gSortCar H bud env U v (.imax l l)) := fun n hn =>
      (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwl hwl hBl hBl (hAppM hmot hn)
        fun _ _ => hAppM hmot (by
          rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS] at hn ⊢
          obtain ⟨j, b0, hb0, rfl⟩ := (mem_gNatCar_iff H bud env U v).mp hn
          rw [gApp_gNatSucc_elem H bud env U v hcl hcN hcS hokN hokS hb0]
          exact (mem_gNatCar_iff H bud env U v).mpr ⟨j + 1, b0, hb0, rfl⟩)).2
    have hRStep1 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := .imax l l)
      trivial ⟨hwl, hwl⟩ H.inBound_one hBll hNM hS2F hcs hkM hRs hRep
    have hCs1M := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .imax l l)
      trivial ⟨hwl, hwl⟩ H.inBound_one hBll hNM hS2F hcs hkM
    have hGoM := gNatRecGo_mem H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hwl hBs
      hmot hcz hcs hb k'
    have hRStep2 := gEffRel_gPi_elim H bud env U v hcl hvPos hwl hwl hBl hBl (hAppM hmot hkM)
      (fun _ _ => hAppM hmot (by
        rw [gApp_gNatSucc_elem H bud env U v hcl hcN hcS hokN hokS hb]; exact hksM))
      hCs1M hGoM hRStep1 hih
    rw [gApp_gNatSucc_elem H bud env U v hcl hcN hcS hokN hokS hb] at hRStep2
    have hepTy : HasTypeB InBound bud env U v Δ ep (.const vNameNat []) :=
      gEffRel_hasType_of_mem H bud env U v (l := .succ .zero) H.inBound_one hNM hkM hRep
        (by unfold gNatType; rw [gSyn_gType]; exact gNatSyn_self H bud env U v hcN hokN Δ)
    have hIota := gNat_iotaSucc_apply H bud env U v hcl hcN hcZ hcS hcR hdS hokN hokZ hokS
      hwl hBs hokR hokDS (hMot hmot hRm).1 heczTy hecsTy hepTy
    have hRSep : gEffRel H bud env U v (gNatType H bud env U v) (gNatElem H (k' + 1) base) Δ
        (.app (.const vNameNatSucc []) ep) :=
      gNatElem_succ_rel H bud env U v hcl hcN hcS hokN hokS hb hRep
    have hCong := gNatRec_app_isDefEqB H bud env U v hcl hvPos hcN hcZ hcS hcR hokN hokZ hokS
      hwl hwl (VLevel.equiv_refl _) hBs hokR hmot hcz hcs hksM hRm hRm hRz hRz hRs hRs
      hRx hRSep ((hMot hmot hRm).2.2 hksM hRSep)
    exact gEffRel_of_defeq_of_mem H bud env U v hBl (hAppM hmot hksM)
      (gNatRecGo_mem H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hwl hBs hmot hcz hcs hb
        (k' + 1)) hRStep2 ((hMot hmot hRm).2.2 hksM hRSep) (.symm (.trans hCong hIota))

theorem gNatRec_const_ok {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyK⟩)
    (hdZ : env.defeqs natIotaZeroDfK) (hdS : env.defeqs natIotaSuccDfK)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hB2 : InBound 2)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameNat.mkRec [l.eval v])
    (hokDZ : bud.okDefEq natIotaZeroDfK [l.eval v])
    (hokDS : bud.okDefEq natIotaSuccDfK [l.eval v])
    (hMR : M vNameNat.mkRec [l] = gNatRecVal H bud env U v l) :
    GConstOkAt H bud env U v M vNameNat.mkRec ⟨1, natRecTyK⟩ [l] := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBll : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hBcs : InBound ((VLevel.imax (.succ .zero) (.imax l l)).eval v) :=
    inBound_imax H H.inBound_one hBll
  have hBnl : InBound ((VLevel.imax (.succ .zero) l).eval v) := inBound_imax H H.inBound_one hBl
  have hBcsl :
      InBound ((VLevel.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)).eval v) :=
    inBound_imax H hBcs hBnl
  have hB1 :
      InBound ((VLevel.imax l
        (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))).eval v) :=
    inBound_imax H hBl hBcsl
  have hBtot := inBound_imax H hBim0 hB1
  let P : VName → List VLevel → Prop := fun c ls =>
    (c = vNameNat ∨ c = vNameNatZero ∨ c = vNameNatSucc) ∧ ls = []
  have hOk3 : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨rfl | rfl | rfl, rfl⟩
    · rw [hcN] at hc; injection hc with hci; subst hci
      exact gNat_const_ok H bud env U v hcl hvPos hcN hcS hokN hokS hMN hB2
    · rw [hcZ] at hc; injection hc with hci; subst hci
      exact gNatZero_const_ok H bud env U v hcl hcN hcZ hcS hokN hokZ hokS hMN hMZ
    · rw [hcS] at hc; injection hc with hci; subst hci
      exact gNatSucc_const_ok H bud env U v hcl hvPos hcN hcS hokN hokS hMN hMS hB2
  obtain ⟨hMotP, hCzP, hCsP, hResP⟩ := gNatRec_pure_teles H bud env U v (M := M) (P := P)
    hcN hcZ hcS hokN hokZ hokS ⟨Or.inl rfl, rfl⟩ ⟨Or.inr (Or.inl rfl), rfl⟩
    ⟨Or.inr (Or.inr rfl), rfl⟩ hwl hBs
  have hTyEq : natRecTyK.instL [l] =
      .forallE (.forallE (.const vNameNat []) (.sort l))
        (.forallE (.app (.bvar 0) (.const vNameNatZero []))
          (.forallE (.forallE (.const vNameNat [])
              (.forallE (.app (.bvar 2) (.bvar 0))
                (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) := by
    simp [natRecTyK, VExpr.instL, VLevel.inst]
  let uTot : VLevel := .imax (.imax (.succ .zero) (.succ l))
    (.imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)))
  have hPureTy : HasTypeBPure H bud env U v M P [] (natRecTyK.instL [l]) (.sort uTot) := by
    rw [hTyEq]
    exact .forallE (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)))
      ⟨trivial, hwl⟩ ⟨hwl, ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩⟩ hBim0 hB1 hMotP
      (.forallE (u := l) (w := .imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))
        hwl ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩ hBl hBcsl hCzP
        (.forallE (u := .imax (.succ .zero) (.imax l l)) (w := .imax (.succ .zero) l)
          ⟨trivial, ⟨hwl, hwl⟩⟩ ⟨trivial, hwl⟩ hBcs hBnl hCsP hResP))
  obtain ⟨hTySort, hGTTy, hSpTy⟩ := gConst_ty_ok_of_pure H bud env U v (uT := uTot) hcl hvPos hOk3
    ⟨⟨trivial, hwl⟩, ⟨hwl, ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩⟩⟩ hBtot hPureTy
  have hNM := (gNatType_mem_gSortCar H bud env U v hcl hcN hcS hokN hokS).2
  have hZ_mem : H.mem (gNatZero H) (gEffCar H bud env U v (gNatType H bud env U v)) := by
    rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS]
    exact (mem_gNatCar_iff H bud env U v).mpr
      ⟨0, H.empty, (mem_gNatBaseCar_iff H bud env U v).mpr (Or.inl rfl), rfl⟩
  obtain ⟨hS0M, hAppM, hS2M, hMot⟩ :=
    gNat_mot_aux H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hwl hBs
  let N := gNatType H bud env U v
  let S0 := gPi H bud env U v N (fun _ => gSort H bud env U v l)
  let S2 := fun mot => gPi H bud env U v N fun n =>
    gPi H bud env U v (gApp H mot n) fun _ => gApp H mot (gApp H (gNatSuccVal H bud env U v) n)
  let S3 := fun mot => gPi H bud env U v N fun x => gApp H mot x
  have hEvTy : gEval H bud env U v M [] (natRecTyK.instL [l]) =
      gPi H bud env U v S0 fun mot =>
        gPi H bud env U v (gApp H mot (gNatZero H)) fun _ =>
          gPi H bud env U v (S2 mot) fun _ => S3 mot := by
    rw [hTyEq]
    simp only [N, S0, S2, S3, gEval, hMN, hMZ, hMS, List.getD_cons_zero, List.getD_cons_succ]
  have hS3M : ∀ {mot}, H.mem mot (gEffCar H bud env U v S0) →
      H.mem (S3 mot) (gSortCar H bud env U v (.imax (.succ .zero) l)) := fun hm =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := l) trivial hwl
      H.inBound_one hBl hNM (fun x hx => hAppM hm hx)).2
  have hPi2M : ∀ {mot}, H.mem mot (gEffCar H bud env U v S0) →
      H.mem (gPi H bud env U v (S2 mot) fun _ => S3 mot)
        (gSortCar H bud env U v
          (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))) :=
    fun hm => (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .imax (.succ .zero) (.imax l l))
      (w := .imax (.succ .zero) l) ⟨trivial, ⟨hwl, hwl⟩⟩ ⟨trivial, hwl⟩ hBcs hBnl (hS2M hm)
      (fun _ _ => hS3M hm)).2
  have hPi1M : ∀ {mot}, H.mem mot (gEffCar H bud env U v S0) →
      H.mem (gPi H bud env U v (gApp H mot (gNatZero H)) fun _ =>
          gPi H bud env U v (S2 mot) fun _ => S3 mot)
        (gSortCar H bud env U v
          (.imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)))) :=
    fun hm => (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := l)
      (w := .imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))
      hwl ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩ hBl hBcsl (hAppM hm hZ_mem)
      (fun _ _ => hPi2M hm)).2
  have hRecMem : H.mem (gNatRecVal H bud env U v l)
      (gEffCar H bud env U v (gEval H bud env U v M [] (natRecTyK.instL [l]))) := by
    rw [hEvTy]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)))
      ⟨trivial, hwl⟩ ⟨hwl, ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩⟩ hBim0 hB1 hS0M
      (fun _ hm => hPi1M hm) fun mot hm =>
      gLam_mem_gPi H bud env U v hcl hvPos (u := l)
        (w := .imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))
        hwl ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩ hBl hBcsl (hAppM hm hZ_mem)
        (fun _ _ => hPi2M hm) fun cz hcz =>
        gLam_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.imax l l))
          (w := .imax (.succ .zero) l) ⟨trivial, ⟨hwl, hwl⟩⟩ ⟨trivial, hwl⟩ hBcs hBnl (hS2M hm)
          (fun _ _ => hS3M hm) fun cs hcs =>
          gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := l) trivial hwl
            H.inBound_one hBl hNM (fun x hx => hAppM hm hx) fun x hx => by
              rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS] at hx
              obtain ⟨k, base, hb, rfl⟩ := (mem_gNatCar_iff H bud env U v).mp hx
              have hex : ∃ k' b', gNatElem H k base = gNatElem H k' b' := ⟨k, base, rfl⟩
              rw [dite_eq_left hex]
              obtain ⟨hk, hb'⟩ := gNatElem_inj H (Classical.choose_spec (Classical.choose_spec hex))
              rw [← hb', ← hk]
              exact gNatRecGo_mem H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hwl hBs
                hm hcz hcs hb k
  refine ⟨hTySort, hGTTy, hMR.symm ▸ hRecMem, hSpTy, fun Δ => ?_⟩
  rw [hMR, hEvTy]
  have hRecTy0 : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameNat.mkRec [l])
      (natRecTyK.instL [l]) := fun _ =>
    .constDF hcR rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
      (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
      (by simpa using hokR)
  have hSyn0 : decKSet H (gPiSyn H bud env U v S0 fun mot =>
      gPi H bud env U v (gApp H mot (gNatZero H)) fun _ =>
        gPi H bud env U v (S2 mot) fun _ => S3 mot) Δ (natRecTyK.instL [l]) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hTySort.choose_spec.2.1 hTySort.choose_spec.2.2)
      (hSpTy Δ)
    have hclTy : (natRecTyK.instL [l]).ClosedN 0 :=
      (IsDefEqB.closedN hcl (hPureTy.to_hasTypeB hcl)).1
    rw [instSub_closed hclTy, hEvTy, gSyn_gPi] at h1; exact h1
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
    (w := .imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)))
    ⟨trivial, hwl⟩ ⟨hwl, ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩⟩ hBim0 hB1 hS0M
    (fun _ hm => hPi1M hm) (hEvTy ▸ hRecMem) ⟨_, hSyn0, hRecTy0 Δ⟩
    fun pre1 Δ1 mot em hcc1 hmot hRm => ?_
  have hSp0 := hSpTy Δ1; rw [hTyEq] at hSp0
  have hEvS0 : gEval H bud env U v M [] (.forallE (.const vNameNat []) (.sort l)) = S0 := by
    simp only [S0, N, gEval, hMN]
  have hSp1 := hSp0.2.2 [] Δ1 mot em (.refl _) (hEvS0.symm ▸ hmot) (hEvS0.symm ▸ hRm)
  have hEv1 : gEval H bud env U v M [mot]
      (.forallE (.app (.bvar 0) (.const vNameNatZero []))
        (.forallE (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) =
      gPi H bud env U v (gApp H mot (gNatZero H)) fun _ =>
        gPi H bud env U v (S2 mot) fun _ => S3 mot := by
    simp only [S2, S3, N, gEval, hMN, hMZ, hMS, List.getD_cons_zero, List.getD_cons_succ]
  have hSub1 : vExprInstSub [em] 0
      (.forallE (.app (.bvar 0) (.const vNameNatZero []))
        (.forallE (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) =
      .forallE (.app em (.const vNameNatZero []))
        (.forallE (.forallE (.const vNameNat []) (.forallE (.app (em.liftN 2 0) (.bvar 0))
          (.app (em.liftN 3 0) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.forallE (.const vNameNat []) (.app (em.liftN 3 0) (.bvar 0)))) := by
    simp [vExprInstSub, VExpr.liftN_zero]
  have hSyn1 : decKSet H (gPiSyn H bud env U v (gApp H mot (gNatZero H)) fun _ =>
      gPi H bud env U v (S2 mot) fun _ => S3 mot) Δ1
      (.forallE (.app em (.const vNameNatZero []))
        (.forallE (.forallE (.const vNameNat []) (.forallE (.app (em.liftN 2 0) (.bvar 0))
          (.app (em.liftN 3 0) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.forallE (.const vNameNat []) (.app (em.liftN 3 0) (.bvar 0))))) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEv1.symm ▸ isGType_of_mem_gSortCar H bud env U v hB1 (hPi1M hmot)) hSp1
    rw [hEv1, gSyn_gPi, List.map_nil, hSub1] at h1; exact h1
  have hRec1 : HasTypeB InBound bud env U v Δ1 (.app (.const vNameNat.mkRec [l]) em)
      (.forallE (.app em (.const vNameNatZero []))
        (.forallE (.forallE (.const vNameNat []) (.forallE (.app (em.liftN 2 0) (.bvar 0))
          (.app (em.liftN 3 0) (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.forallE (.const vNameNat []) (.app (em.liftN 3 0) (.bvar 0))))) := by
    have h1 := IsDefEqB.appDF (hTyEq ▸ hRecTy0 Δ1) (hMot hmot hRm).1
    simpa [HasTypeB, VExpr.inst, VExpr.liftN_zero] using h1
  have hRec1Mem : H.mem (gApp H (gNatRecVal H bud env U v l) mot)
      (gEffCar H bud env U v (gPi H bud env U v (gApp H mot (gNatZero H)) fun _ =>
        gPi H bud env U v (S2 mot) fun _ => S3 mot)) :=
    gApp_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)))
      ⟨trivial, hwl⟩ ⟨hwl, ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩⟩ hBim0 hB1 hS0M
      (fun _ hm => hPi1M hm) (hEvTy ▸ hRecMem) hmot
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := l)
    (w := .imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))
    hwl ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩ hBl hBcsl (hAppM hmot hZ_mem)
    (fun _ _ => hPi2M hmot) hRec1Mem ⟨_, hSyn1, by simpa [VExpr.liftN] using hRec1⟩
    fun pre2 Δ2 cz ecz hcc2 hcz hRz => ?_
  have hRm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0M hmot hcc2 hRm
  let em2 := em.liftN pre2.length 0
  have hEvCz : gEval H bud env U v M [mot] (.app (.bvar 0) (.const vNameNatZero [])) =
      gApp H mot (gNatZero H) := by simp only [gEval, hMZ, List.getD_cons_zero]
  have hSp2 := hSp1.2.2 pre2 Δ2 cz ecz hcc2 (hEvCz.symm ▸ hcz) (hEvCz.symm ▸ hRz)
  have hEv2 : gEval H bud env U v M [cz, mot]
      (.forallE (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))) =
      gPi H bud env U v (S2 mot) fun _ => S3 mot := by
    simp only [S2, S3, N, gEval, hMN, hMS, List.getD_cons_zero, List.getD_cons_succ]
  have hSub2 : vExprInstSub [ecz, em2] 0
      (.forallE (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))) =
      .forallE (.forallE (.const vNameNat []) (.forallE (.app (em2.liftN 1 0) (.bvar 0))
        (.app (em2.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1)))))
        (.forallE (.const vNameNat []) (.app (em2.liftN 2 0) (.bvar 0))) := by
    simp [vExprInstSub]
  have hSyn2 : decKSet H (gPiSyn H bud env U v (S2 mot) fun _ => S3 mot) Δ2
      (.forallE (.forallE (.const vNameNat []) (.forallE (.app (em2.liftN 1 0) (.bvar 0))
        (.app (em2.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1)))))
        (.forallE (.const vNameNat []) (.app (em2.liftN 2 0) (.bvar 0)))) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEv2.symm ▸ isGType_of_mem_gSortCar H bud env U v hBcsl (hPi2M hmot)) hSp2
    rw [hEv2, gSyn_gPi, List.map_cons, List.map_nil, List.map_nil] at h1
    change decKSet H _ Δ2 (vExprInstSub [ecz, em2] 0 _) at h1
    rw [hSub2] at h1; exact h1
  have hRelZ2 : gEffRel H bud env U v N (gNatZero H) Δ2 (.const vNameNatZero []) := by
    rw [gNatZero, gEffRel_gNatElem_empty_iff H bud env U v hcl hcN hcS hokN hokS]
    exact .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  have heczTy : HasTypeB InBound bud env U v Δ2 ecz (.app em2 (.const vNameNatZero [])) :=
    gEffRel_hasType_of_mem H bud env U v hBl (hAppM hmot hZ_mem) hcz hRz
      ((hMot hmot hRm2).2.2 hZ_mem hRelZ2)
  have hRec2 : HasTypeB InBound bud env U v Δ2
      (.app (.app (.const vNameNat.mkRec [l]) em2) ecz)
      (.forallE (.forallE (.const vNameNat []) (.forallE (.app (em2.liftN 1 0) (.bvar 0))
        (.app (em2.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1)))))
        (.forallE (.const vNameNat []) (.app (em2.liftN 2 0) (.bvar 0)))) := by
    have hEm2 : HasTypeB InBound bud env U v Δ2 em2
        (.forallE (.const vNameNat []) (.sort l)) := (hMot hmot hRm2).1
    have h1a := IsDefEqB.appDF (hTyEq ▸ hRecTy0 Δ2) hEm2
    simp [VExpr.inst, VExpr.liftN_zero] at h1a
    have h1 := IsDefEqB.appDF h1a heczTy
    simpa [HasTypeB, VExpr.inst,
      VExpr.inst_liftN_ge em2 ecz 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
      VExpr.inst_liftN_ge em2 ecz 2 0 2 (Nat.zero_le _) (Nat.le_refl _)] using h1
  have hRec2Mem : H.mem (gApp H (gApp H (gNatRecVal H bud env U v l) mot) cz)
      (gEffCar H bud env U v (gPi H bud env U v (S2 mot) fun _ => S3 mot)) :=
    gApp_mem_gPi H bud env U v hcl hvPos (u := l)
      (w := .imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))
      hwl ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩ hBl hBcsl (hAppM hmot hZ_mem)
      (fun _ _ => hPi2M hmot) hRec1Mem hcz
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .imax (.succ .zero) (.imax l l))
    (w := .imax (.succ .zero) l) ⟨trivial, ⟨hwl, hwl⟩⟩ ⟨trivial, hwl⟩ hBcs hBnl (hS2M hmot)
    (fun _ _ => hS3M hmot) hRec2Mem ⟨_, hSyn2, by simpa [em2, VExpr.liftN] using hRec2⟩
    fun pre3 Δ3 cs ecs hcc3 hcs hRs => ?_
  have hRm3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0M hmot hcc3 hRm2
  have hRz3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppM hmot hZ_mem) hcz hcc3 hRz
  let em3 := em2.liftN pre3.length 0
  let ecz3 := ecz.liftN pre3.length 0
  have hEvS2 : gEval H bud env U v M [cz, mot]
      (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))) = S2 mot := by
    simp only [S2, N, gEval, hMN, hMS, List.getD_cons_zero, List.getD_cons_succ]
  have hSp3 := hSp2.2.2 pre3 Δ3 cs ecs hcc3 (hEvS2.symm ▸ hcs) (hEvS2.symm ▸ hRs)
  have hEv3 : gEval H bud env U v M [cs, cz, mot]
      (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))) = S3 mot := by
    simp only [S3, N, gEval, hMN, List.getD_cons_zero, List.getD_cons_succ]
  have hSub3 : vExprInstSub [ecs, ecz3, em3] 0
      (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))) =
      .forallE (.const vNameNat []) (.app (em3.liftN 1 0) (.bvar 0)) := by
    simp [vExprInstSub]
  have hSyn3 : decKSet H (gPiSyn H bud env U v N fun x => gApp H mot x) Δ3
      (.forallE (.const vNameNat []) (.app (em3.liftN 1 0) (.bvar 0))) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEv3.symm ▸ isGType_of_mem_gSortCar H bud env U v hBnl (hS3M hmot)) hSp3
    rw [hEv3, gSyn_gPi, List.map_cons, List.map_cons, List.map_nil, List.map_nil] at h1
    change decKSet H _ Δ3 (vExprInstSub [ecs, ecz3, em3] 0 _) at h1
    rw [hSub3] at h1; exact h1
  have hS2Syn3 : decKSet H (gSyn H (S2 mot)) Δ3
      (.forallE (.const vNameNat []) (.forallE (.app (em3.liftN 1 0) (.bvar 0))
        (.app (em3.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))))) := by
    obtain ⟨_, _, _, syn2, _, _, _, _, hEq2, _, _, hTy2, _⟩ :=
      mem_gSortCar_isGTypeAt H bud env U v (hS2M hmot)
    have hEq2' : S2 mot = _ := hEq2
    have hSubS2 : vExprInstSub [ecz, em2] 0
        (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))) =
        .forallE (.const vNameNat []) (.forallE (.app (em2.liftN 1 0) (.bvar 0))
          (.app (em2.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
      simp [vExprInstSub]
    have hSyn2' : decKSet H syn2 Δ2
        (.forallE (.const vNameNat []) (.forallE (.app (em2.liftN 1 0) (.bvar 0))
          (.app (em2.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))))) := by
      have h1 := hSp2.2.1
      rw [hEvS2, hEq2', gSyn_gType, List.map_cons, List.map_nil, List.map_nil] at h1
      change decKSet H syn2 Δ2 (vExprInstSub [ecz, em2] 0 _) at h1
      rw [hSubS2] at h1; exact h1
    have hW := hTy2.2.2.1 (pre3 ++ Δ2) Δ3 _ hcc3 (hTy2.2.1 Δ2 pre3 _ hSyn2')
    have hL1 : (em2.liftN 1 0).liftN pre3.length 1 = em3.liftN 1 0 :=
      VExpr.liftN_liftN_comm em2 1 pre3.length 0 0 (Nat.zero_le _)
    have hL2 : (em2.liftN 2 0).liftN pre3.length 2 = em3.liftN 2 0 :=
      VExpr.liftN_liftN_comm em2 2 pre3.length 0 0 (Nat.zero_le _)
    rw [hEq2', gSyn_gType]
    simpa only [VExpr.liftN, hL1, hL2, Nat.not_le.mpr Nat.zero_lt_one,
      Nat.not_le.mpr (by decide : 1 < 2), ↓reduceIte] using hW
  have hRec3Mem : H.mem (gApp H (gApp H (gApp H (gNatRecVal H bud env U v l) mot) cz) cs)
      (gEffCar H bud env U v (S3 mot)) :=
    gApp_mem_gPi H bud env U v hcl hvPos (u := .imax (.succ .zero) (.imax l l))
      (w := .imax (.succ .zero) l) ⟨trivial, ⟨hwl, hwl⟩⟩ ⟨trivial, hwl⟩ hBcs hBnl (hS2M hmot)
      (fun _ _ => hS3M hmot) hRec2Mem hcs
  have hecsTy : HasTypeB InBound bud env U v Δ3 ecs
      (.forallE (.const vNameNat []) (.forallE (.app (em3.liftN 1 0) (.bvar 0))
        (.app (em3.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))))) :=
    gEffRel_hasType_of_mem H bud env U v hBcs (hS2M hmot) hcs hRs hS2Syn3
  have hRec3 : HasTypeB InBound bud env U v Δ3
      (.app (.app (.app (.const vNameNat.mkRec [l]) em3) ecz3) ecs)
      (.forallE (.const vNameNat []) (.app (em3.liftN 1 0) (.bvar 0))) := by
    have hRelZ3 : gEffRel H bud env U v N (gNatZero H) Δ3 (.const vNameNatZero []) := by
      rw [gNatZero, gEffRel_gNatElem_empty_iff H bud env U v hcl hcN hcS hokN hokS]
      exact .constDF hcZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
    have hecz3Ty : HasTypeB InBound bud env U v Δ3 ecz3 (.app em3 (.const vNameNatZero [])) :=
      gEffRel_hasType_of_mem H bud env U v hBl (hAppM hmot hZ_mem) hcz hRz3
        ((hMot hmot hRm3).2.2 hZ_mem hRelZ3)
    have hEm3 : HasTypeB InBound bud env U v Δ3 em3
        (.forallE (.const vNameNat []) (.sort l)) := (hMot hmot hRm3).1
    have h1a := IsDefEqB.appDF (hTyEq ▸ hRecTy0 Δ3) hEm3
    simp [VExpr.inst, VExpr.liftN_zero] at h1a
    have h1b := IsDefEqB.appDF h1a hecz3Ty
    simp [VExpr.inst,
      VExpr.inst_liftN_ge em3 ecz3 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
      VExpr.inst_liftN_ge em3 ecz3 2 0 2 (Nat.zero_le _) (Nat.le_refl _)] at h1b
    have h1 := IsDefEqB.appDF h1b hecsTy
    simpa [HasTypeB, VExpr.inst,
      VExpr.inst_liftN_ge em3 ecs 1 0 1 (Nat.zero_le _) (Nat.le_refl _)] using h1
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := l) trivial hwl
    H.inBound_one hBl hNM (fun x hx => hAppM hmot hx) hRec3Mem
    ⟨_, hSyn3, by simpa [em3, ecz3, em2, VExpr.liftN] using hRec3⟩
    fun pre4 Δ4 x ex hcc4 hx hRx => ?_
  have hRm4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0M hmot hcc4 hRm3
  have hRz4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl (hAppM hmot hZ_mem) hcz hcc4 hRz3
  have hRs4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBcs (hS2M hmot) hcs hcc4 hRs
  let em4 := em3.liftN pre4.length 0
  let ecz4 := ecz3.liftN pre4.length 0
  let ecs4 := ecs.liftN pre4.length 0
  have hecs4Ty : HasTypeB InBound bud env U v Δ4 ecs4
      (.forallE (.const vNameNat []) (.forallE (.app (em4.liftN 1 0) (.bvar 0))
        (.app (em4.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))))) := by
    have hW := isDefEqB_ctxConvB hcl hcc4 (IsDefEqB.weakenN (Δ := pre4) hcl hecsTy)
    have hL1 : (em3.liftN 1 0).liftN pre4.length 1 = em4.liftN 1 0 :=
      VExpr.liftN_liftN_comm em3 1 pre4.length 0 0 (Nat.zero_le _)
    have hL2 : (em3.liftN 2 0).liftN pre4.length 2 = em4.liftN 2 0 :=
      VExpr.liftN_liftN_comm em3 2 pre4.length 0 0 (Nat.zero_le _)
    simpa [HasTypeB, em4, ecs4, VExpr.liftN, hL1, hL2] using hW
  rw [gEffCar_gNatType H bud env U v hcl hcN hcS hokN hokS] at hx
  obtain ⟨k, base, hb, rfl⟩ := (mem_gNatCar_iff H bud env U v).mp hx
  rw [gNatRec_app_elem H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hwl hBs k
    hmot hcz hcs hb]
  simpa only [VExpr.liftN, em4, ecz4, ecs4, em3, ecz3, em2] using
    gNatRecGo_rel H bud env U v hcl hvPos hcN hcZ hcS hcR hdZ hdS hokN hokZ hokS hwl hBs
      hokR hokDZ hokDS hmot hcz hcs hb hRm4 hRz4 hRs4 hecs4Ty k ex hRx

/-- Complete 10-conjunct `GDefEqOkAt` for `natIotaZeroDfK` via `gDefEq_ok_of_pure`! -/
theorem gNat_iotaZero_defeq_ok {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyK⟩)
    (hdZ : env.defeqs natIotaZeroDfK) (hdS : env.defeqs natIotaSuccDfK)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hB2 : InBound 2)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameNat.mkRec [l.eval v])
    (hokDZ : bud.okDefEq natIotaZeroDfK [l.eval v])
    (hokDS : bud.okDefEq natIotaSuccDfK [l.eval v])
    (hMR : M vNameNat.mkRec [l] = gNatRecVal H bud env U v l) :
    GDefEqOkAt H bud env U v M natIotaZeroDfK [l] := by
  let P : VName → List VLevel → Prop := fun c ls =>
    ((c = vNameNat ∨ c = vNameNatZero ∨ c = vNameNatSucc) ∧ ls = []) ∨
    (c = vNameNat.mkRec ∧ ls = [l])
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBll : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hBcs : InBound ((VLevel.imax (.succ .zero) (.imax l l)).eval v) :=
    inBound_imax H H.inBound_one hBll
  have hB2' : InBound ((VLevel.imax (.imax (.succ .zero) (.imax l l)) l).eval v) :=
    inBound_imax H hBcs hBl
  have hB1' : InBound ((VLevel.imax l (.imax (.imax (.succ .zero) (.imax l l)) l)).eval v) :=
    inBound_imax H hBl hB2'
  have hBtot := inBound_imax H hBim0 hB1'
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ (⟨rfl | rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [hcN] at hc; injection hc with hci; subst hci
      exact gNat_const_ok H bud env U v hcl hvPos hcN hcS hokN hokS hMN hB2
    · rw [hcZ] at hc; injection hc with hci; subst hci
      exact gNatZero_const_ok H bud env U v hcl hcN hcZ hcS hokN hokZ hokS hMN hMZ
    · rw [hcS] at hc; injection hc with hci; subst hci
      exact gNatSucc_const_ok H bud env U v hcl hvPos hcN hcS hokN hokS hMN hMS hB2
    · rw [hcR] at hc; injection hc with hci; subst hci
      exact gNatRec_const_ok H bud env U v hcl hvPos hcN hcZ hcS hcR hdZ hdS hokN hokZ hokS
        hMN hMZ hMS hB2 hwl hBs hokR hokDZ hokDS hMR
  obtain ⟨hMotP, hCzP, hCsP, _⟩ := gNatRec_pure_teles H bud env U v (M := M) (P := P)
    hcN hcZ hcS hokN hokZ hokS (Or.inl ⟨Or.inl rfl, rfl⟩) (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩)
    (Or.inl ⟨Or.inr (Or.inr rfl), rfl⟩) hwl hBs
  have hZ : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameNatZero []) (.const vNameNat []) :=
    fun _ => .const hcZ rfl (fun _ h => nomatch h) hokZ (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩)
  have hR : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameNat.mkRec [l])
      (natRecTyK.instL [l]) :=
    fun _ => .const hcR rfl (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokR)
      (Or.inr ⟨rfl, rfl⟩)
  let tMot := VExpr.forallE (.const vNameNat []) (.sort l)
  let tCz := VExpr.app (.bvar 0) (.const vNameNatZero [])
  let tCs := VExpr.forallE (.const vNameNat [])
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))
  have hResP : HasTypeBPure H bud env U v M P [tCs, tCz, tMot]
      (.app (.bvar 2) (.const vNameNatZero [])) (.sort l) := by
    have hb2 : HasTypeBPure H bud env U v M P [tCs, tCz, tMot] (.bvar 2)
        (.forallE (.const vNameNat []) (.sort l)) := by
      simpa [tMot, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [tCs, tCz, tMot]) (.succ (.succ .zero))
    simpa [VExpr.inst] using HasTypeBPure.app hb2 (hZ _)
  have hTyEq : natIotaZeroDfK.type.instL [l] =
      .forallE tMot (.forallE tCz (.forallE tCs (.app (.bvar 2) (.const vNameNatZero [])))) := by
    simp [natIotaZeroDfK, tMot, tCz, tCs, VExpr.instL, VLevel.inst]
  have hLhsEq : natIotaZeroDfK.lhs.instL [l] =
      .lam tMot (.lam tCz (.lam tCs
        (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 2)) (.bvar 1)) (.bvar 0))
          (.const vNameNatZero [])))) := by
    simp [natIotaZeroDfK, tMot, tCz, tCs, VExpr.instL, VLevel.inst]
  have hRhsEq : natIotaZeroDfK.rhs.instL [l] = .lam tMot (.lam tCz (.lam tCs (.bvar 1))) := by
    simp [natIotaZeroDfK, tMot, tCz, tCs, VExpr.instL, VLevel.inst]
  let uZ : VLevel := .imax (.imax (.succ .zero) (.succ l))
    (.imax l (.imax (.imax (.succ .zero) (.imax l l)) l))
  have hTy2 : HasTypeBPure H bud env U v M P [tCz, tMot]
      (.forallE tCs (.app (.bvar 2) (.const vNameNatZero [])))
      (.sort (.imax (.imax (.succ .zero) (.imax l l)) l)) :=
    .forallE (u := .imax (.succ .zero) (.imax l l)) (w := l) ⟨trivial, ⟨hwl, hwl⟩⟩ hwl hBcs hBl
      hCsP hResP
  have hTy1 : HasTypeBPure H bud env U v M P [tMot]
      (.forallE tCz (.forallE tCs (.app (.bvar 2) (.const vNameNatZero []))))
      (.sort (.imax l (.imax (.imax (.succ .zero) (.imax l l)) l))) :=
    .forallE (u := l) (w := .imax (.imax (.succ .zero) (.imax l l)) l)
      hwl ⟨⟨trivial, ⟨hwl, hwl⟩⟩, hwl⟩ hBl hB2' hCzP hTy2
  have hTyP : HasTypeBPure H bud env U v M P [] (natIotaZeroDfK.type.instL [l]) (.sort uZ) := by
    rw [hTyEq]
    exact .forallE (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax (.imax (.succ .zero) (.imax l l)) l))
      ⟨trivial, hwl⟩ ⟨hwl, ⟨⟨trivial, ⟨hwl, hwl⟩⟩, hwl⟩⟩ hBim0 hB1' hMotP hTy1
  have hLhsBody : HasTypeBPure H bud env U v M P [tCs, tCz, tMot]
      (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 2)) (.bvar 1)) (.bvar 0))
        (.const vNameNatZero []))
      (.app (.bvar 2) (.const vNameNatZero [])) := by
    have h0 := hR [tCs, tCz, tMot]
    simp only [natRecTyK, VExpr.instL, VLevel.inst, List.map_nil, List.getD_cons_zero] at h0
    have h1 := HasTypeBPure.app h0 (by
      simpa [tMot, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [tCs, tCz, tMot]) (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at h1
    have h2 := HasTypeBPure.app h1 (by
      simpa [tCz, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [tCs, tCz, tMot]) (.succ .zero))
    simp [VExpr.inst] at h2
    have h3 := HasTypeBPure.app h2 (by
      simpa [tCs, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [tCs, tCz, tMot]) .zero)
    simp [VExpr.inst] at h3
    simpa [VExpr.inst, VExpr.liftN] using HasTypeBPure.app h3 (hZ _)
  have hLhsP : HasTypeBPure H bud env U v M P [] (natIotaZeroDfK.lhs.instL [l])
      (natIotaZeroDfK.type.instL [l]) := by
    rw [hLhsEq, hTyEq]
    exact .lam (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax (.imax (.succ .zero) (.imax l l)) l))
      ⟨trivial, hwl⟩ ⟨hwl, ⟨⟨trivial, ⟨hwl, hwl⟩⟩, hwl⟩⟩ hBim0 hB1' hMotP hTy1
      (.lam (u := l) (w := .imax (.imax (.succ .zero) (.imax l l)) l)
        hwl ⟨⟨trivial, ⟨hwl, hwl⟩⟩, hwl⟩ hBl hB2' hCzP hTy2
        (.lam (u := .imax (.succ .zero) (.imax l l)) (w := l) ⟨trivial, ⟨hwl, hwl⟩⟩ hwl hBcs hBl
          hCsP hResP hLhsBody))
  have hRhsP : HasTypeBPure H bud env U v M P [] (natIotaZeroDfK.rhs.instL [l])
      (natIotaZeroDfK.type.instL [l]) := by
    rw [hRhsEq, hTyEq]
    exact .lam (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax (.imax (.succ .zero) (.imax l l)) l))
      ⟨trivial, hwl⟩ ⟨hwl, ⟨⟨trivial, ⟨hwl, hwl⟩⟩, hwl⟩⟩ hBim0 hB1' hMotP hTy1
      (.lam (u := l) (w := .imax (.imax (.succ .zero) (.imax l l)) l)
        hwl ⟨⟨trivial, ⟨hwl, hwl⟩⟩, hwl⟩ hBl hB2' hCzP hTy2
        (.lam (u := .imax (.succ .zero) (.imax l l)) (w := l) ⟨trivial, ⟨hwl, hwl⟩⟩ hwl hBcs hBl
          hCsP hResP (by
            have hb1 : HasTypeBPure H bud env U v M P [tCs, tCz, tMot] (.bvar 1)
                ((tCz.liftN 1 0).liftN 1 0) :=
              .bvar (.succ .zero)
            simpa [tCz, VExpr.liftN] using hb1)))
  have hEvEq : gEval H bud env U v M [] (natIotaZeroDfK.lhs.instL [l]) =
      gEval H bud env U v M [] (natIotaZeroDfK.rhs.instL [l]) := by
    rw [hLhsEq, hRhsEq]; simp only [gEval, tMot, tCz, tCs, hMN, hMZ, hMS, hMR, List.getD_cons_zero,
      List.getD_cons_succ]
    refine gLam_congr H bud env U v fun mot hmot =>
      gLam_congr H bud env U v fun cz hcz =>
        gLam_congr H bud env U v fun cs hcs => ?_
    exact gNatRec_zero_eq H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hwl hBs hmot hcz hcs
  exact gDefEq_ok_of_pure H bud env U v (uT := uZ) hcl hvPos hOk
    ⟨⟨trivial, hwl⟩, ⟨hwl, ⟨⟨trivial, ⟨hwl, hwl⟩⟩, hwl⟩⟩⟩ hBtot hTyP hLhsP hRhsP hEvEq

/-- Complete 10-conjunct `GDefEqOkAt` for `natIotaSuccDfK` via `gDefEq_ok_of_pure`! -/
theorem gNat_iotaSucc_defeq_ok {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcN : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hcZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hcS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hcR : env.constants vNameNat.mkRec = some ⟨1, natRecTyK⟩)
    (hdZ : env.defeqs natIotaZeroDfK) (hdS : env.defeqs natIotaSuccDfK)
    (hokN : bud.okConst vNameNat []) (hokZ : bud.okConst vNameNatZero [])
    (hokS : bud.okConst vNameNatSucc [])
    (hMN : M vNameNat [] = gNatType H bud env U v)
    (hMZ : M vNameNatZero [] = gNatZero H)
    (hMS : M vNameNatSucc [] = gNatSuccVal H bud env U v)
    (hB2 : InBound 2)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameNat.mkRec [l.eval v])
    (hokDZ : bud.okDefEq natIotaZeroDfK [l.eval v])
    (hokDS : bud.okDefEq natIotaSuccDfK [l.eval v])
    (hMR : M vNameNat.mkRec [l] = gNatRecVal H bud env U v l) :
    GDefEqOkAt H bud env U v M natIotaSuccDfK [l] := by
  let P : VName → List VLevel → Prop := fun c ls =>
    ((c = vNameNat ∨ c = vNameNatZero ∨ c = vNameNatSucc) ∧ ls = []) ∨
    (c = vNameNat.mkRec ∧ ls = [l])
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax (.succ .zero) (.succ l)).eval v) :=
    inBound_imax H H.inBound_one hBs
  have hBll : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hBcs : InBound ((VLevel.imax (.succ .zero) (.imax l l)).eval v) :=
    inBound_imax H H.inBound_one hBll
  have hBnl : InBound ((VLevel.imax (.succ .zero) l).eval v) := inBound_imax H H.inBound_one hBl
  have hBcsl :
      InBound ((VLevel.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)).eval v) :=
    inBound_imax H hBcs hBnl
  have hB1' :
      InBound ((VLevel.imax l
        (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))).eval v) :=
    inBound_imax H hBl hBcsl
  have hBtot := inBound_imax H hBim0 hB1'
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ (⟨rfl | rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [hcN] at hc; injection hc with hci; subst hci
      exact gNat_const_ok H bud env U v hcl hvPos hcN hcS hokN hokS hMN hB2
    · rw [hcZ] at hc; injection hc with hci; subst hci
      exact gNatZero_const_ok H bud env U v hcl hcN hcZ hcS hokN hokZ hokS hMN hMZ
    · rw [hcS] at hc; injection hc with hci; subst hci
      exact gNatSucc_const_ok H bud env U v hcl hvPos hcN hcS hokN hokS hMN hMS hB2
    · rw [hcR] at hc; injection hc with hci; subst hci
      exact gNatRec_const_ok H bud env U v hcl hvPos hcN hcZ hcS hcR hdZ hdS hokN hokZ hokS
        hMN hMZ hMS hB2 hwl hBs hokR hokDZ hokDS hMR
  obtain ⟨hMotP, hCzP, hCsP, _⟩ := gNatRec_pure_teles H bud env U v (M := M) (P := P)
    hcN hcZ hcS hokN hokZ hokS (Or.inl ⟨Or.inl rfl, rfl⟩) (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩)
    (Or.inl ⟨Or.inr (Or.inr rfl), rfl⟩) hwl hBs
  have hN : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .const hcN rfl (fun _ h => nomatch h) hokN (Or.inl ⟨Or.inl rfl, rfl⟩)
  have hS : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    fun _ => .const hcS rfl (fun _ h => nomatch h) hokS (Or.inl ⟨Or.inr (Or.inr rfl), rfl⟩)
  have hR : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameNat.mkRec [l])
      (natRecTyK.instL [l]) :=
    fun _ => .const hcR rfl (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokR)
      (Or.inr ⟨rfl, rfl⟩)
  let tMot := VExpr.forallE (.const vNameNat []) (.sort l)
  let tCz := VExpr.app (.bvar 0) (.const vNameNatZero [])
  let tCs := VExpr.forallE (.const vNameNat [])
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))
  have hResP : HasTypeBPure H bud env U v M P [.const vNameNat [], tCs, tCz, tMot]
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) (.sort l) := by
    have hb3 : HasTypeBPure H bud env U v M P [.const vNameNat [], tCs, tCz, tMot] (.bvar 3)
        (.forallE (.const vNameNat []) (.sort l)) := by
      simpa [tMot, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [.const vNameNat [], tCs, tCz, tMot])
        (.succ (.succ (.succ .zero)))
    have hSn : HasTypeBPure H bud env U v M P [.const vNameNat [], tCs, tCz, tMot]
        (.app (.const vNameNatSucc []) (.bvar 0)) (.const vNameNat []) := by
      simpa [VExpr.inst] using HasTypeBPure.app (hS _) (.bvar .zero)
    simpa [VExpr.inst] using HasTypeBPure.app hb3 hSn
  have hTyEq : natIotaSuccDfK.type.instL [l] =
      .forallE tMot (.forallE tCz (.forallE tCs (.forallE (.const vNameNat [])
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0)))))) := by
    simp [natIotaSuccDfK, tMot, tCz, tCs, VExpr.instL, VLevel.inst]
  have hLhsEq : natIotaSuccDfK.lhs.instL [l] =
      .lam tMot (.lam tCz (.lam tCs (.lam (.const vNameNat [])
        (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
          (.app (.const vNameNatSucc []) (.bvar 0)))))) := by
    simp [natIotaSuccDfK, tMot, tCz, tCs, VExpr.instL, VLevel.inst]
  have hRhsEq : natIotaSuccDfK.rhs.instL [l] =
      .lam tMot (.lam tCz (.lam tCs (.lam (.const vNameNat [])
        (.app (.app (.bvar 1) (.bvar 0))
          (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
            (.bvar 0)))))) := by
    simp [natIotaSuccDfK, tMot, tCz, tCs, VExpr.instL, VLevel.inst]
  let uS : VLevel := .imax (.imax (.succ .zero) (.succ l))
    (.imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)))
  have hTy3 : HasTypeBPure H bud env U v M P [tCs, tCz, tMot]
      (.forallE (.const vNameNat []) (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))))
      (.sort (.imax (.succ .zero) l)) :=
    .forallE (u := .succ .zero) (w := l) trivial hwl H.inBound_one hBl (hN _) hResP
  have hTy2 : HasTypeBPure H bud env U v M P [tCz, tMot]
      (.forallE tCs (.forallE (.const vNameNat [])
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0)))))
      (.sort (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))) :=
    .forallE (u := .imax (.succ .zero) (.imax l l)) (w := .imax (.succ .zero) l)
      ⟨trivial, ⟨hwl, hwl⟩⟩ ⟨trivial, hwl⟩ hBcs hBnl hCsP hTy3
  have hTy1 : HasTypeBPure H bud env U v M P [tMot]
      (.forallE tCz (.forallE tCs (.forallE (.const vNameNat [])
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))))))
      (.sort (.imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)))) :=
    .forallE (u := l) (w := .imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))
      hwl ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩ hBl hBcsl hCzP hTy2
  have hTyP : HasTypeBPure H bud env U v M P [] (natIotaSuccDfK.type.instL [l]) (.sort uS) := by
    rw [hTyEq]
    exact .forallE (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)))
      ⟨trivial, hwl⟩ ⟨hwl, ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩⟩ hBim0 hB1' hMotP hTy1
  have hRec3 : HasTypeBPure H bud env U v M P [.const vNameNat [], tCs, tCz, tMot]
      (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.forallE (.const vNameNat []) (.app (.bvar 4) (.bvar 0))) := by
    have h0 := hR [.const vNameNat [], tCs, tCz, tMot]
    simp only [natRecTyK, VExpr.instL, VLevel.inst, List.map_nil, List.getD_cons_zero] at h0
    have h1 := HasTypeBPure.app h0 (by
      simpa [tMot, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [.const vNameNat [], tCs, tCz, tMot])
        (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, VExpr.liftN] at h1
    have h2 := HasTypeBPure.app h1 (by
      simpa [tCz, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [.const vNameNat [], tCs, tCz, tMot])
        (.succ (.succ .zero)))
    simp [VExpr.inst] at h2
    have h3 := HasTypeBPure.app h2 (by
      simpa [tCs, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
        (U := U) (v := v) (M := M) (Pconst := P) (Γ := [.const vNameNat [], tCs, tCz, tMot])
        (.succ .zero))
    simpa [VExpr.inst, VExpr.liftN] using h3
  have hLhsBody : HasTypeBPure H bud env U v M P [.const vNameNat [], tCs, tCz, tMot]
      (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
        (.app (.const vNameNatSucc []) (.bvar 0)))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) := by
    have hSn : HasTypeBPure H bud env U v M P [.const vNameNat [], tCs, tCz, tMot]
        (.app (.const vNameNatSucc []) (.bvar 0)) (.const vNameNat []) := by
      simpa [VExpr.inst] using HasTypeBPure.app (hS _) (.bvar .zero)
    simpa [VExpr.inst, VExpr.liftN] using HasTypeBPure.app hRec3 hSn
  have hRhsBody : HasTypeBPure H bud env U v M P [.const vNameNat [], tCs, tCz, tMot]
      (.app (.app (.bvar 1) (.bvar 0))
        (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
          (.bvar 0)))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) := by
    have hRecN : HasTypeBPure H bud env U v M P [.const vNameNat [], tCs, tCz, tMot]
        (.app (.app (.app (.app (.const vNameNat.mkRec [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
          (.bvar 0))
        (.app (.bvar 3) (.bvar 0)) := by
      simpa [VExpr.inst, VExpr.liftN] using HasTypeBPure.app hRec3 (.bvar .zero)
    have hCs1 : HasTypeBPure H bud env U v M P [.const vNameNat [], tCs, tCz, tMot]
        (.app (.bvar 1) (.bvar 0))
        (.forallE (.app (.bvar 3) (.bvar 0))
          (.app (.bvar 4) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
      have hb1 : HasTypeBPure H bud env U v M P [.const vNameNat [], tCs, tCz, tMot]
          (.bvar 1) (tCs.liftN 2 0) := by
        simpa [VExpr.liftN_liftN_add] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
          (U := U) (v := v) (M := M) (Pconst := P) (Γ := [.const vNameNat [], tCs, tCz, tMot])
          (.succ .zero)
      simp only [tCs, VExpr.liftN] at hb1
      simpa [VExpr.inst, VExpr.liftN] using HasTypeBPure.app hb1 (.bvar .zero)
    simpa [VExpr.inst, VExpr.liftN] using HasTypeBPure.app hCs1 hRecN
  have hLhsP : HasTypeBPure H bud env U v M P [] (natIotaSuccDfK.lhs.instL [l])
      (natIotaSuccDfK.type.instL [l]) := by
    rw [hLhsEq, hTyEq]
    exact .lam (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)))
      ⟨trivial, hwl⟩ ⟨hwl, ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩⟩ hBim0 hB1' hMotP hTy1
      (.lam (u := l) (w := .imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))
        hwl ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩ hBl hBcsl hCzP hTy2
        (.lam (u := .imax (.succ .zero) (.imax l l)) (w := .imax (.succ .zero) l)
          ⟨trivial, ⟨hwl, hwl⟩⟩ ⟨trivial, hwl⟩ hBcs hBnl hCsP hTy3
          (.lam (u := .succ .zero) (w := l) trivial hwl H.inBound_one hBl (hN _) hResP hLhsBody)))
  have hRhsP : HasTypeBPure H bud env U v M P [] (natIotaSuccDfK.rhs.instL [l])
      (natIotaSuccDfK.type.instL [l]) := by
    rw [hRhsEq, hTyEq]
    exact .lam (u := .imax (.succ .zero) (.succ l))
      (w := .imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)))
      ⟨trivial, hwl⟩ ⟨hwl, ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩⟩ hBim0 hB1' hMotP hTy1
      (.lam (u := l) (w := .imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))
        hwl ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩ hBl hBcsl hCzP hTy2
        (.lam (u := .imax (.succ .zero) (.imax l l)) (w := .imax (.succ .zero) l)
          ⟨trivial, ⟨hwl, hwl⟩⟩ ⟨trivial, hwl⟩ hBcs hBnl hCsP hTy3
          (.lam (u := .succ .zero) (w := l) trivial hwl H.inBound_one hBl (hN _) hResP hRhsBody)))
  have hEvEq : gEval H bud env U v M [] (natIotaSuccDfK.lhs.instL [l]) =
      gEval H bud env U v M [] (natIotaSuccDfK.rhs.instL [l]) := by
    rw [hLhsEq, hRhsEq]; simp only [gEval, tMot, tCz, tCs, hMN, hMZ, hMS, hMR, List.getD_cons_zero,
      List.getD_cons_succ]
    refine gLam_congr H bud env U v fun mot hmot =>
      gLam_congr H bud env U v fun cz hcz =>
        gLam_congr H bud env U v fun cs hcs =>
          gLam_congr H bud env U v fun x hx => ?_
    exact gNatRec_succ_eq H bud env U v hcl hvPos hcN hcZ hcS hokN hokZ hokS hwl hBs hmot hcz hcs hx
  exact gDefEq_ok_of_pure H bud env U v (uT := uS) hcl hvPos hOk
    ⟨⟨trivial, hwl⟩, ⟨hwl, ⟨⟨trivial, ⟨hwl, hwl⟩⟩, ⟨trivial, hwl⟩⟩⟩⟩ hBtot hTyP hLhsP hRhsP hEvEq

end NatRecOkSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 gNat_iotaZero_apply
#assert_std3 gNat_iotaSucc_apply
#assert_std3 gNatRec_const_ok
#assert_std3 gNat_iotaZero_defeq_ok
#assert_std3 gNat_iotaSucc_defeq_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNatRec
