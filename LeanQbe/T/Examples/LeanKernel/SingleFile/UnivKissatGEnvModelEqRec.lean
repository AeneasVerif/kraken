/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEq
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Glued `Eq.rec.{u, l}` `const_ok`, `eqIotaDfK`, & `eqKDfK`
(`SingleFile/UnivKissatGEnvModelEqRec`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) completion of the glued `Eq` model:

1. `eqK_apply`: β-applied 13-rule K-reduction `Eq.rec.{u,l} eA ea em emin ea eh ≡ emin`.
2. `gEqRec_const_ok`: complete 5-conjunct `GConstOkAt` for `Eq.rec.{u, l}` (case-splitting `b = a`
   via `eqK_apply` + `gEqRec_app_isDefEqB`, and `b ≠ a` via `gEffRefl_rel_of_mem`).
3. `gEq_iota_defeq_ok` (via `gDefEq_ok_of_lam_rhs_pure`) & `gEq_k_defeq_ok` (via
   `gDefEq_ok_of_lam_lhs_pure` — zero `castEq`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEqRec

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEq

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatGEnvModelEqRec leaked arch imports: {arch.toList}"

public section

section GEqRecSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-! ## 1. Closed β-Applied K-Rule Reduction (`eqK_apply`) -/

include H in
theorem eqK_apply (hcl : env.Closed) (hE : GEqEnv env) {u l : VLevel} (hwu : u.WF U) (hwl : l.WF U)
    (hBuS : InBound (u.eval v + 1)) (hBlS : InBound (l.eval v + 1))
    (hokEq : bud.okConst vNameEq [l.eval v]) (hokRefl : bud.okConst vNameEqRefl [l.eval v])
    (hokRec : bud.okConst vNameEq.mkRec [u.eval v, l.eval v])
    (hokK : bud.okDefEq eqKDfK [u.eval v, l.eval v])
    {Δ : List VExpr} {eA ea em emin eh : VExpr}
    (heA : HasTypeB InBound bud env U v Δ eA (.sort l))
    (hea : HasTypeB InBound bud env U v Δ ea eA)
    (hem : HasTypeB InBound bud env U v Δ em
      (.forallE eA (.forallE (VExpr.apps (.const vNameEq [l]) [eA.liftN 1 0, ea.liftN 1 0, .bvar 0])
        (.sort u))))
    (hemin : HasTypeB InBound bud env U v Δ emin
      (.app (.app em ea) (VExpr.apps (.const vNameEqRefl [l]) [eA, ea])))
    (heh : HasTypeB InBound bud env U v Δ eh (VExpr.apps (.const vNameEq [l]) [eA, ea, ea])) :
    IsDefEqB InBound bud env U v Δ
      (VExpr.apps (.const vNameEq.mkRec [u, l]) [eA, ea, em, emin, ea, eh]) emin
      (.app (.app em ea) eh) := by
  have hL : ∀ (e a : VExpr) (n : Nat), (e.liftN (n + 1) 0).inst a n = e.liftN n 0 :=
    fun e a n => VExpr.inst_liftN_ge e a n 0 n (Nat.zero_le _) (by omega)
  have hBu := H.inBound_down (Nat.le_succ _) hBuS
  have hBl := H.inBound_down (Nat.le_succ _) hBlS
  have hB0u : InBound ((VLevel.imax .zero (.succ u)).eval v) := inBound_imax H H.inBound_zero hBuS
  have hBmot : InBound ((VLevel.imax l (.imax .zero (.succ u))).eval v) := inBound_imax H hBl hB0u
  have hEx : IsDefEqB InBound bud env U v Δ (eqKDfK.lhs.instL [u, l]) (eqKDfK.rhs.instL [u, l])
      (eqKDfK.type.instL [u, l]) :=
    .extra hE.hdK rfl
      (fun _ h => by simp at h; rcases h with rfl | rfl; exact hwu; exact hwl)
      (by simpa using hokK)
  simp only [eqKDfK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
    List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at hEx
  have hA1 := IsDefEqB.appDF hEx heA; simp [VExpr.inst, VExpr.liftN_zero] at hA1
  have hA2 := IsDefEqB.appDF hA1 hea; simp [VExpr.inst, hL, VExpr.liftN_zero] at hA2
  have hA3 := IsDefEqB.appDF hA2
    (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hem)
  simp [VExpr.inst, hL, VExpr.liftN_zero] at hA3
  have hA4 := IsDefEqB.appDF hA3
    (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hemin)
  simp [VExpr.inst, hL, VExpr.liftN_zero] at hA4
  have hA5 := IsDefEqB.appDF hA4
    (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using heh)
  simp [VExpr.inst, hL, VExpr.liftN_zero] at hA5
  let t0 := VExpr.sort l
  let t1 := VExpr.bvar 0
  let t2 := VExpr.forallE (.bvar 1)
    (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 2, .bvar 1, .bvar 0]) (.sort u))
  let t3 := VExpr.app (.app (.bvar 0) (.bvar 1))
    (VExpr.apps (.const vNameEqRefl [l]) [.bvar 2, .bvar 1])
  let t4 := VExpr.apps (.const vNameEq [l]) [.bvar 3, .bvar 2, .bvar 2]
  have hCEq : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameEq [l]) (eqIndTyK.instL [l]) :=
    fun _ => .constDF hE.hcEq rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
      (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
      (by simpa using hokEq)
  have hCRefl : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameEqRefl [l])
      (eqReflTyK.instL [l]) :=
    fun _ => .constDF hE.hcRefl rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
      (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
      (by simpa using hokRefl)
  have hCRec : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameEq.mkRec [u, l])
      (eqRecTyK.instL [u, l]) :=
    fun _ => .constDF hE.hcRec rfl rfl
      (fun _ h => by simp at h; rcases h with rfl | rfl; exact hwu; exact hwl)
      (fun _ h => by simp at h; rcases h with rfl | rfl; exact hwu; exact hwl)
      (.cons (VLevel.equiv_refl _) (.cons (VLevel.equiv_refl _) .nil))
      (by simpa using hokRec)
  have ht0 : HasTypeB InBound bud env U v Δ t0 (.sort (.succ l)) :=
    .sortDF hwl hwl (VLevel.equiv_refl _) hBlS
  have ht1 : HasTypeB InBound bud env U v (t0 :: Δ) t1 (.sort l) := .bvar .zero
  have ht2 : HasTypeB InBound bud env U v (t1 :: t0 :: Δ) t2
      (.sort (.imax l (.imax .zero (.succ u)))) := by
    have hEqA : HasTypeB InBound bud env U v (.bvar 1 :: t1 :: t0 :: Δ)
        (VExpr.apps (.const vNameEq [l]) [.bvar 2, .bvar 1, .bvar 0]) (.sort .zero) := by
      have h0 := hCEq (.bvar 1 :: t1 :: t0 :: Δ)
      simp only [eqIndTyK, VExpr.instL, VLevel.inst, List.getD_cons_zero] at h0
      have h1 := IsDefEqB.appDF h0 (by
        simpa [HasTypeB, t0, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .bvar 1 :: t1 :: t0 :: Δ) (.succ (.succ .zero)))
      simp [VExpr.inst, VExpr.liftN_zero] at h1
      have h2 := IsDefEqB.appDF h1 (by
        simpa [HasTypeB, t1, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .bvar 1 :: t1 :: t0 :: Δ) (.succ .zero))
      simp [VExpr.inst, VExpr.liftN] at h2
      have h3 := IsDefEqB.appDF h2 (.bvar .zero)
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h3
    exact .forallEDF hBl hB0u (by
      simpa [HasTypeB, t0, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := t1 :: t0 :: Δ) (.succ .zero))
      (.forallEDF H.inBound_zero hBuS hEqA (.sortDF hwu hwu (VLevel.equiv_refl _) hBuS))
  have ht3 : HasTypeB InBound bud env U v (t2 :: t1 :: t0 :: Δ) t3 (.sort u) := by
    have hRefl0 : HasTypeB InBound bud env U v (t2 :: t1 :: t0 :: Δ)
        (VExpr.apps (.const vNameEqRefl [l]) [.bvar 2, .bvar 1])
        (VExpr.apps (.const vNameEq [l]) [.bvar 2, .bvar 1, .bvar 1]) := by
      have h0 := hCRefl (t2 :: t1 :: t0 :: Δ)
      simp only [eqReflTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
        List.map_cons, List.map_nil, List.getD_cons_zero] at h0
      have h1 := IsDefEqB.appDF h0 (by
        simpa [HasTypeB, t0, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := t2 :: t1 :: t0 :: Δ) (.succ (.succ .zero)))
      simp [VExpr.inst, VExpr.liftN_zero] at h1
      have h2 := IsDefEqB.appDF h1 (by
        simpa [HasTypeB, t1, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := t2 :: t1 :: t0 :: Δ) (.succ .zero))
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN]
        using h2
    have hM0 : HasTypeB InBound bud env U v (t2 :: t1 :: t0 :: Δ) (.bvar 0)
        (.forallE (.bvar 2) (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 3, .bvar 2, .bvar 0])
          (.sort u))) := by
      simpa [HasTypeB, t2, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := t2 :: t1 :: t0 :: Δ) .zero
    have hM1 := IsDefEqB.appDF hM0 (by
      simpa [HasTypeB, t1, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := t2 :: t1 :: t0 :: Δ) (.succ .zero))
    simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN_zero] at hM1
    have hM2 := IsDefEqB.appDF hM1
      (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hRefl0)
    simpa [HasTypeB, t3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using hM2
  have ht4 : HasTypeB InBound bud env U v (t3 :: t2 :: t1 :: t0 :: Δ) t4 (.sort .zero) := by
    have h0 := hCEq (t3 :: t2 :: t1 :: t0 :: Δ)
    simp only [eqIndTyK, VExpr.instL, VLevel.inst, List.getD_cons_zero] at h0
    have h1 := IsDefEqB.appDF h0 (by
      simpa [HasTypeB, t0, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := t3 :: t2 :: t1 :: t0 :: Δ) (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, VExpr.liftN_zero] at h1
    have h2 := IsDefEqB.appDF h1 (by
      simpa [HasTypeB, t1, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := t3 :: t2 :: t1 :: t0 :: Δ) (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at h2
    have h3 := IsDefEqB.appDF h2 (by
      simpa [HasTypeB, t1, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := t3 :: t2 :: t1 :: t0 :: Δ) (.succ (.succ .zero)))
    simpa [HasTypeB, t4, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h3
  have hBuild : ∀ (body : VExpr),
      HasTypeB InBound bud env U v (t4 :: t3 :: t2 :: t1 :: t0 :: Δ) body
        (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)) →
      IsDefEqB InBound bud env U v Δ
        (VExpr.apps (.lam t0 (.lam t1 (.lam t2 (.lam t3 (.lam t4 body))))) [eA, ea, em, emin, eh])
        (((((body.inst eA 4).inst ea 3).inst em 2).inst emin 1).inst eh 0)
        (.app (.app em ea) eh) := by
    intro body hBody
    have hL4 := IsDefEqB.lamDF hBl ht1 (.lamDF hBmot ht2 (.lamDF hBu ht3
      (.lamDF (u := .zero) H.inBound_zero ht4 hBody)))
    have hB1 := IsDefEqB.beta hBlS ht0 hL4 heA
    simp [t1, VExpr.inst, VExpr.liftN_zero] at hB1
    have hB1_1 := IsDefEqB.appDF hB1 hea; simp [VExpr.inst] at hB1_1
    have hB1_2 := IsDefEqB.appDF hB1_1
      (by simpa [HasTypeB, t2, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, hL,
        VExpr.liftN_zero] using hem)
    simp [VExpr.inst, hL] at hB1_2
    have hB1_3 := IsDefEqB.appDF hB1_2
      (by simpa [HasTypeB, t3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, hL,
        VExpr.liftN_zero] using hemin)
    simp [VExpr.inst, hL] at hB1_3
    have hB1a := IsDefEqB.appDF hB1_3
      (by simpa [HasTypeB, t4, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, hL,
        VExpr.liftN_zero] using heh)
    simp [VExpr.inst, hL, VExpr.liftN_zero] at hB1a
    have ht1e : t1.inst eA 0 = eA := by simp [t1, VExpr.inst, VExpr.liftN_zero]
    have hem' : HasTypeB InBound bud env U v Δ em ((t2.inst eA 1).inst ea 0) := by
      simpa [HasTypeB, t2, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, hL,
        VExpr.liftN_zero] using hem
    have hemin' : HasTypeB InBound bud env U v Δ emin (((t3.inst eA 2).inst ea 1).inst em 0) := by
      simpa [HasTypeB, t3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, hL,
        VExpr.liftN_zero] using hemin
    have heh' : HasTypeB InBound bud env U v Δ eh
        ((((t4.inst eA 3).inst ea 2).inst em 1).inst emin 0) := by
      simpa [HasTypeB, t4, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, hL,
        VExpr.liftN_zero] using heh
    have hS1 := IsDefEqB.subst hcl (.succ (.zero heA))
      (.lamDF hBmot ht2 (.lamDF hBu ht3 (.lamDF (u := .zero) H.inBound_zero ht4 hBody)))
    simp only [ht1e, VExpr.inst] at hS1
    have hB2 := IsDefEqB.beta hBl heA hS1 hea
    simp only [VExpr.inst] at hB2
    have hB2_1 := IsDefEqB.appDF hB2 hem'; simp only [VExpr.inst] at hB2_1
    have hB2_2 := IsDefEqB.appDF hB2_1 hemin'; simp only [VExpr.inst] at hB2_2
    have hB2a := IsDefEqB.appDF hB2_2 heh'; simp [VExpr.inst, hL, VExpr.liftN_zero] at hB2a
    have ht2' : HasTypeB InBound bud env U v Δ ((t2.inst eA 1).inst ea 0)
        (.sort (.imax l (.imax .zero (.succ u)))) := by
      have h1 := IsDefEqB.subst hcl (.succ (.zero heA)) ht2; rw [ht1e] at h1
      have h2 := IsDefEqB.subst hcl (.zero hea) h1
      simpa [HasTypeB, VExpr.inst] using h2
    have hS2a := IsDefEqB.subst hcl (.succ (.succ (.zero heA)))
      (.lamDF hBu ht3 (.lamDF (u := .zero) H.inBound_zero ht4 hBody))
    rw [ht1e] at hS2a
    have hS2 := IsDefEqB.subst hcl (.succ (.zero hea)) hS2a
    simp only [VExpr.inst] at hS2
    have hB3 := IsDefEqB.beta hBmot ht2' hS2 hem'; simp only [VExpr.inst] at hB3
    have hB3_1 := IsDefEqB.appDF hB3 hemin'; simp only [VExpr.inst] at hB3_1
    have hB3a := IsDefEqB.appDF hB3_1 heh'; simp [VExpr.inst, hL, VExpr.liftN_zero] at hB3a
    have ht3' :
        HasTypeB InBound bud env U v Δ (((t3.inst eA 2).inst ea 1).inst em 0) (.sort u) := by
      have h1 := IsDefEqB.subst hcl (.succ (.succ (.zero heA))) ht3; rw [ht1e] at h1
      have h2 := IsDefEqB.subst hcl (.succ (.zero hea)) h1
      have h3 := IsDefEqB.subst hcl (.zero hem') h2
      simpa [HasTypeB, VExpr.inst] using h3
    have hS3a := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero heA))))
      (.lamDF (u := .zero) H.inBound_zero ht4 hBody)
    rw [ht1e] at hS3a
    have hS3b := IsDefEqB.subst hcl (.succ (.succ (.zero hea))) hS3a
    have hS3 := IsDefEqB.subst hcl (.succ (.zero hem')) hS3b
    simp only [VExpr.inst] at hS3
    have hB4 := IsDefEqB.beta hBu ht3' hS3 hemin'; simp only [VExpr.inst] at hB4
    have hB4a := IsDefEqB.appDF hB4 heh'; simp [VExpr.inst, hL, VExpr.liftN_zero] at hB4a
    have ht4' : HasTypeB InBound bud env U v Δ ((((t4.inst eA 3).inst ea 2).inst em 1).inst emin 0)
        (.sort .zero) := by
      have h1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero heA)))) ht4; rw [ht1e] at h1
      have h2 := IsDefEqB.subst hcl (.succ (.succ (.zero hea))) h1
      have h3 := IsDefEqB.subst hcl (.succ (.zero hem')) h2
      have h4 := IsDefEqB.subst hcl (.zero hemin') h3
      simpa [HasTypeB, VExpr.inst] using h4
    have hS4a := IsDefEqB.subst hcl (.succ (.succ (.succ (.succ (.zero heA))))) hBody
    rw [ht1e] at hS4a
    have hS4b := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hea)))) hS4a
    have hS4c := IsDefEqB.subst hcl (.succ (.succ (.zero hem'))) hS4b
    have hS4 := IsDefEqB.subst hcl (.succ (.zero hemin')) hS4c
    simp only [VExpr.inst] at hS4
    have hB5 := IsDefEqB.beta (u := .zero) H.inBound_zero ht4' hS4 heh'
    simp [VExpr.inst, hL, VExpr.liftN_zero] at hB5
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using
      IsDefEqB.trans hB1a (.trans hB2a (.trans hB3a (.trans hB4a hB5)))
  have hLhs := hBuild
    (VExpr.apps (.const vNameEq.mkRec [u, l])
      [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0])
    (by
      let Γ5 := t4 :: t3 :: t2 :: t1 :: t0 :: Δ
      have h0 := hCRec Γ5
      simp only [eqRecTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at h0
      have hb4 : HasTypeB InBound bud env U v Γ5 (.bvar 4) (.sort l) := by
        simpa [HasTypeB, Γ5, t0, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := Γ5) (.succ (.succ (.succ (.succ .zero))))
      have hb3 : HasTypeB InBound bud env U v Γ5 (.bvar 3) (.bvar 4) := by
        simpa [HasTypeB, Γ5, t1, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := Γ5) (.succ (.succ (.succ .zero)))
      have hb2 : HasTypeB InBound bud env U v Γ5 (.bvar 2)
          (.forallE (.bvar 4)
            (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 5, .bvar 4, .bvar 0])
              (.sort u))) := by
        simpa [HasTypeB, Γ5, t2, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := Γ5) (.succ (.succ .zero))
      have hb1 : HasTypeB InBound bud env U v Γ5 (.bvar 1)
          (.app (.app (.bvar 2) (.bvar 3))
            (VExpr.apps (.const vNameEqRefl [l]) [.bvar 4, .bvar 3])) := by
        simpa [HasTypeB, Γ5, t3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := Γ5) (.succ .zero)
      have hb0 : HasTypeB InBound bud env U v Γ5 (.bvar 0)
          (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 3]) := by
        simpa [HasTypeB, Γ5, t4, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := Γ5) .zero
      have h1 := IsDefEqB.appDF h0 hb4; simp [VExpr.inst, VExpr.liftN] at h1
      have h2 := IsDefEqB.appDF h1 hb3; simp [VExpr.inst, VExpr.liftN] at h2
      have h3 := IsDefEqB.appDF h2
        (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hb2)
      simp [VExpr.inst, VExpr.liftN] at h3
      have h4 := IsDefEqB.appDF h3
        (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hb1)
      simp [VExpr.inst] at h4
      have h5 := IsDefEqB.appDF h4 hb3; simp [VExpr.inst, VExpr.liftN] at h5
      have h6 := IsDefEqB.appDF h5
        (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hb0)
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN]
        using h6)
  have hRhs := hBuild (.bvar 1) (by
    let Γ5 := t4 :: t3 :: t2 :: t1 :: t0 :: Δ
    have hb1 : HasTypeB InBound bud env U v Γ5 (.bvar 1)
        (.app (.app (.bvar 2) (.bvar 3))
          (VExpr.apps (.const vNameEqRefl [l]) [.bvar 4, .bvar 3])) := by
      simpa [HasTypeB, Γ5, t3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ5) (.succ .zero)
    have hEqTy5 : HasTypeB InBound bud env U v Γ5
        (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 3]) (.sort .zero) := by
      simpa [HasTypeB, Γ5, t4, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
        IsDefEqB.weakenN (Δ := [t4]) hcl ht4
    have hRefl5 : HasTypeB InBound bud env U v Γ5
        (VExpr.apps (.const vNameEqRefl [l]) [.bvar 4, .bvar 3])
        (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 3]) := by
      have h0 := hCRefl Γ5
      simp only [eqReflTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
        List.map_cons, List.map_nil, List.getD_cons_zero] at h0
      have h1 := IsDefEqB.appDF h0 (by
        simpa [HasTypeB, Γ5, t0, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ5) (.succ (.succ (.succ (.succ .zero)))))
      simp [VExpr.inst, VExpr.liftN_zero] at h1
      have h2 := IsDefEqB.appDF h1 (by
        simpa [HasTypeB, Γ5, t1, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ5) (.succ (.succ (.succ .zero))))
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN]
        using h2
    have hb0 : HasTypeB InBound bud env U v Γ5 (.bvar 0)
        (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 3]) := by
      simpa [HasTypeB, Γ5, t4, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ5) .zero
    have hPI := IsDefEqB.proofIrrel hEqTy5 hRefl5 hb0
    have hM5 : HasTypeB InBound bud env U v Γ5 (.app (.bvar 2) (.bvar 3))
        (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 3]) (.sort u)) := by
      have hb2 : HasTypeB InBound bud env U v Γ5 (.bvar 2)
          (.forallE (.bvar 4)
            (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 5, .bvar 4, .bvar 0])
              (.sort u))) := by
        simpa [HasTypeB, Γ5, t2, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := Γ5) (.succ (.succ .zero))
      have hb3 : HasTypeB InBound bud env U v Γ5 (.bvar 3) (.bvar 4) := by
        simpa [HasTypeB, Γ5, t1, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
            (Γ := Γ5) (.succ (.succ (.succ .zero)))
      have h1 := IsDefEqB.appDF hb2 hb3
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN]
        using h1
    have hTyPI : IsDefEqB InBound bud env U v Γ5
        (.app (.app (.bvar 2) (.bvar 3))
          (VExpr.apps (.const vNameEqRefl [l]) [.bvar 4, .bvar 3]))
        (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)) (.sort u) := by
      simpa [VExpr.inst] using IsDefEqB.appDF hM5 hPI
    exact .defeq hBu hTyPI hb1)
  simp [t0, t1, t2, t3, t4, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, hL,
    VExpr.liftN_zero] at hLhs hRhs
  simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using
    IsDefEqB.trans (.symm hLhs) (.trans hA5 hRhs)

/-! ## 2. Pure Telescope & `gEqRec_const_ok` -/

private theorem gEqRec_pure_teles {M : VName → List VLevel → H.Val}
    {P : VName → List VLevel → Prop} (hE : GEqEnv env) {u l : VLevel} (hwu : u.WF U) (hwl : l.WF U)
    (hBuS : InBound (u.eval v + 1)) (hBlS : InBound (l.eval v + 1))
    (hokEq : bud.okConst vNameEq [l.eval v]) (hokRefl : bud.okConst vNameEqRefl [l.eval v])
    (hPEq : P vNameEq [l]) (hPRefl : P vNameEqRefl [l]) :
    let t0 := VExpr.sort l
    let t1 := VExpr.bvar 0
    let t2 := VExpr.forallE (.bvar 1)
      (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 2, .bvar 1, .bvar 0]) (.sort u))
    let t3 := VExpr.app (.app (.bvar 0) (.bvar 1))
      (VExpr.apps (.const vNameEqRefl [l]) [.bvar 2, .bvar 1])
    HasTypeBPure H bud env U v M P [t1, t0] t2 (.sort (.imax l (.imax .zero (.succ u)))) ∧
    HasTypeBPure H bud env U v M P [t2, t1, t0] t3 (.sort u) ∧
    HasTypeBPure H bud env U v M P [t3, t2, t1, t0]
      (.forallE (.bvar 3)
        (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 0])
          (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))
      (.sort (.imax l (.imax .zero u))) := by
  intro t0 t1 t2 t3
  have hBu := H.inBound_down (Nat.le_succ _) hBuS
  have hBl := H.inBound_down (Nat.le_succ _) hBlS
  have hB0u : InBound ((VLevel.imax .zero (.succ u)).eval v) := inBound_imax H H.inBound_zero hBuS
  have hB0u' : InBound ((VLevel.imax .zero u).eval v) := inBound_imax H H.inBound_zero hBu
  have hCEq : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameEq [l]) (eqIndTyK.instL [l]) :=
    fun _ => .const hE.hcEq rfl (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokEq) hPEq
  have hCRefl : ∀ Γ, HasTypeBPure H bud env U v M P Γ (.const vNameEqRefl [l])
      (eqReflTyK.instL [l]) :=
    fun _ => .const hE.hcRefl rfl (fun _ h => by simp at h; exact h ▸ hwl)
      (by simpa using hokRefl) hPRefl
  have ht2 : HasTypeBPure H bud env U v M P [t1, t0] t2
      (.sort (.imax l (.imax .zero (.succ u)))) := by
    have h0 := hCEq [.bvar 1, t1, t0]
    simp only [eqIndTyK, VExpr.instL, VLevel.inst, List.getD_cons_zero] at h0
    have h1 := HasTypeBPure.app h0 (by
      simpa [t0, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := [.bvar 1, t1, t0]) (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN_zero] at h1
    have h2 := HasTypeBPure.app h1 (by
      simpa [t1, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := [.bvar 1, t1, t0]) (.succ .zero))
    simp [VExpr.inst, VExpr.liftN] at h2
    have hEqA : HasTypeBPure H bud env U v M P [.bvar 1, t1, t0]
        (VExpr.apps (.const vNameEq [l]) [.bvar 2, .bvar 1, .bvar 0]) (.sort .zero) := by
      have h3 := HasTypeBPure.app h2 (.bvar .zero)
      simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h3
    exact .forallE (u := l) (w := .imax .zero (.succ u)) hwl ⟨trivial, hwu⟩ hBl hB0u
      (by
        simpa [t0, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
          (U := U) (v := v) (M := M) (Pconst := P) (Γ := [t1, t0]) (.succ .zero))
      (.forallE (u := .zero) (w := .succ u) trivial hwu H.inBound_zero hBuS hEqA (.sort hwu hBuS))
  have ht3 : HasTypeBPure H bud env U v M P [t2, t1, t0] t3 (.sort u) := by
    have h0 := hCRefl [t2, t1, t0]
    simp only [eqReflTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
      List.map_cons, List.map_nil, List.getD_cons_zero] at h0
    have h1 := HasTypeBPure.app h0 (by
      simpa [t0, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := [t2, t1, t0]) (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN_zero] at h1
    have hRefl0 := HasTypeBPure.app h1 (by
      simpa [t1, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := [t2, t1, t0]) (.succ .zero))
    simp [VExpr.inst, VExpr.liftN] at hRefl0
    have hM0 : HasTypeBPure H bud env U v M P [t2, t1, t0] (.bvar 0)
        (.forallE (.bvar 2) (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 3, .bvar 2, .bvar 0])
          (.sort u))) := by
      simpa [t2, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
        HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M)
          (Pconst := P) (Γ := [t2, t1, t0]) .zero
    have hM1 := HasTypeBPure.app hM0 (by
      simpa [t1, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := [t2, t1, t0]) (.succ .zero))
    simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN_zero] at hM1
    have hM2 := HasTypeBPure.app hM1 hRefl0
    simpa [t3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using hM2
  have htTail : HasTypeBPure H bud env U v M P [t3, t2, t1, t0]
      (.forallE (.bvar 3)
        (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 0])
          (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))
      (.sort (.imax l (.imax .zero u))) := by
    let Γ5 := .bvar 3 :: t3 :: t2 :: t1 :: t0 :: []
    have h0 := hCEq Γ5
    simp only [eqIndTyK, VExpr.instL, VLevel.inst, List.getD_cons_zero] at h0
    have h1 := HasTypeBPure.app h0 (by
      simpa [Γ5, t0, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := Γ5) (.succ (.succ (.succ (.succ .zero)))))
    simp [VExpr.inst, VExpr.liftN_zero] at h1
    have h2 := HasTypeBPure.app h1 (by
      simpa [Γ5, t1, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := Γ5) (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, VExpr.liftN] at h2
    have hEq5 : HasTypeBPure H bud env U v M P Γ5
        (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 0]) (.sort .zero) := by
      have h3 := HasTypeBPure.app h2 (.bvar .zero)
      simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h3
    let Γ6 := VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 0] :: Γ5
    have hM6 : HasTypeBPure H bud env U v M P Γ6 (.bvar 3)
        (.forallE (.bvar 5) (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 6, .bvar 5, .bvar 0])
          (.sort u))) := by
      simpa [Γ6, Γ5, t2, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
        HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M)
          (Pconst := P) (Γ := Γ6) (.succ (.succ (.succ .zero)))
    have hM61 := HasTypeBPure.app hM6 (by
      simpa [Γ6, Γ5, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := Γ6) (.succ .zero))
    simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN_zero] at hM61
    have hM62 : HasTypeBPure H bud env U v M P Γ6 (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))
        (.sort u) := by
      have hb0 : HasTypeBPure H bud env U v M P Γ6 (.bvar 0)
          (VExpr.apps (.const vNameEq [l]) [.bvar 5, .bvar 4, .bvar 1]) := by
        simpa [Γ6, Γ5, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
          HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M)
            (Pconst := P) (Γ := Γ6) .zero
      have h3 := HasTypeBPure.app hM61
        (by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using hb0)
      simpa [VExpr.inst] using h3
    exact .forallE (u := l) (w := .imax .zero u) hwl ⟨trivial, hwu⟩ hBl hB0u'
      (by
        simpa [t0, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
          (U := U) (v := v) (M := M) (Pconst := P) (Γ := [t3, t2, t1, t0])
          (.succ (.succ (.succ .zero))))
      (.forallE (u := .zero) (w := u) trivial hwu H.inBound_zero hBu hEq5 hM62)
  exact ⟨ht2, ht3, htTail⟩

private theorem eqRecNeutSyn_isTmSyn (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hE : GEqEnv env)
    {u l : VLevel} (hwu : u.WF U) (hwl : l.WF U)
    (hBuS : InBound (u.eval v + 1)) (hBlS : InBound (l.eval v + 1))
    (hokEq : bud.okConst vNameEq [l.eval v]) (hokRefl : bud.okConst vNameEqRefl [l.eval v])
    (hokRec : bud.okConst vNameEq.mkRec [u.eval v, l.eval v])
    {A a mot minor b h : H.Val} (hAM : H.mem A (gSortCar H bud env U v l))
    (ha : H.mem a (gEffCar H bud env U v A))
    (hm : H.mem mot (gEffCar H bud env U v (gPi H bud env U v A fun x =>
      gPi H bud env U v (gEqType H bud env U v l A a x) fun _ => gSort H bud env U v u)))
    (hmin : H.mem minor (gEffCar H bud env U v (gApp H (gApp H mot a) H.empty)))
    (hb : H.mem b (gEffCar H bud env U v A))
    (hh : H.mem h (gEffCar H bud env U v (gEqType H bud env U v l A a b))) :
    IsTmSyn InBound bud env U v (decKSet H (gSyn H (gApp H (gApp H mot b) h)))
      (eqRecNeutSyn H bud env U v u l A a mot minor b h) := by
  have hBu := H.inBound_down (Nat.le_succ _) hBuS
  have hBl := H.inBound_down (Nat.le_succ _) hBlS
  have hBmot : InBound ((VLevel.imax l (.imax .zero (.succ u))).eval v) :=
    inBound_imax H hBl (inBound_imax H H.inBound_zero hBuS)
  obtain ⟨hSmotM, hAppM, _, _⟩ :=
    gEq_mot_aux H bud env U v hcl hvPos hE hwu hwl hBuS hBlS hokEq hAM ha
  have hReflM : H.mem H.empty (gEffCar H bud env U v (gEqType H bud env U v l A a a)) := by
    unfold gEqType
    rw [gEffCar_gPropType H bud env U v hcl
      (gEqSynP_isTySyn H bud env U v hcl hE hwl hBlS hokEq hAM ha ha)]
    exact H.mem_singleton.mpr rfl
  obtain ⟨_, _, _, synM, _, _, _, _, hMeq, _, _, hTyM, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v (hAppM hm hb hh)
  have hSynEq : gSyn H (gApp H (gApp H mot b) h) = synM := by rw [hMeq, gSyn_gType]
  obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyA, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hAM
  have hSynAEq : gSyn H A = synA := by rw [hAeq, gSyn_gType]
  have hEqM := (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBlS hokEq hAM ha hb).2
  exact ⟨fun Δ' e' ⟨_, _, _, _, _, _, T, _, _, _, _, _, _, hT, he⟩ => ⟨T, hT, IsDefEqB.refl_l he⟩,
    fun Δ' pre' e' ⟨eA', ea', em', emin', eb', eh', T, hSA', hRa', hRm', hRmin', hRb', hRh',
        hT, he⟩ =>
      ⟨eA'.liftN pre'.length 0, ea'.liftN pre'.length 0, em'.liftN pre'.length 0,
       emin'.liftN pre'.length 0, eb'.liftN pre'.length 0, eh'.liftN pre'.length 0,
       T.liftN pre'.length 0,
       by rw [hSynAEq] at hSA' ⊢; exact hTyA.2.1 Δ' pre' eA' hSA',
       gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM ha (.refl _) hRa',
       gEffRel_weaken_ctxConv_aux H bud env U v hcl hBmot hSmotM hm (.refl _) hRm',
       gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu (hAppM hm ha hReflM) hmin (.refl _) hRmin',
       gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM hb (.refl _) hRb',
       gEffRel_weaken_ctxConv_aux H bud env U v (l := .zero) hcl H.inBound_zero hEqM hh
         (.refl _) hRh',
       by rw [hSynEq] at hT ⊢; exact hTyM.2.1 Δ' pre' T hT,
       by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
         IsDefEqB.weakenN (Δ := pre') hcl he⟩,
    fun Δ1' Δ2' e' hcc' ⟨eA', ea', em', emin', eb', eh', T, hSA', hRa', hRm', hRmin', hRb',
        hRh', hT, he⟩ =>
      ⟨eA', ea', em', emin', eb', eh', T,
       by rw [hSynAEq] at hSA' ⊢; exact hTyA.2.2.1 Δ1' Δ2' eA' hcc' hSA',
       by simpa [VExpr.liftN_zero] using
         gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM ha (pre := []) hcc' hRa',
       by simpa [VExpr.liftN_zero] using
         gEffRel_weaken_ctxConv_aux H bud env U v hcl hBmot hSmotM hm (pre := []) hcc' hRm',
       by simpa [VExpr.liftN_zero] using
         gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu (hAppM hm ha hReflM) hmin
           (pre := []) hcc' hRmin',
       by simpa [VExpr.liftN_zero] using
         gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM hb (pre := []) hcc' hRb',
       by simpa [VExpr.liftN_zero] using
         gEffRel_weaken_ctxConv_aux H bud env U v (l := .zero) hcl H.inBound_zero hEqM hh
           (pre := []) hcc' hRh',
       by rw [hSynEq] at hT ⊢; exact hTyM.2.2.1 Δ1' Δ2' T hcc' hT,
       isDefEqB_ctxConvB hcl hcc' he⟩,
    fun Δ' e1 e2 ⟨eA1, ea1, em1, emin1, eb1, eh1, T1, hSA1', hRa1', hRm1', hRmin1', hRb1',
        hRh1', hT1, he1⟩ ⟨eA2, ea2, em2, emin2, eb2, eh2, T2, hSA2', hRa2', hRm2', hRmin2',
        hRb2', hRh2', hT2, he2⟩ A0 hA0 =>
      .trans
        ((gSyn_tyEqGen_of_mem H bud env U v (hAppM hm hb hh) hT1 hA0).transfer_isDefEqB hBu he1)
        (.trans (gEqRec_app_isDefEqB H bud env U v hcl hvPos hE hwu hwu (VLevel.equiv_refl _)
          hwl hwl (VLevel.equiv_refl _) hBuS hBlS hokEq hokRefl hokRec hAM ha hm hmin hb hh
          hSA1' hSA2' hRa1' hRa2' hRm1' hRm2' hRmin1' hRmin2' hRb1' hRb2' hRh1' hRh2' hA0)
          (.symm ((gSyn_tyEqGen_of_mem H bud env U v (hAppM hm hb hh) hT2 hA0).transfer_isDefEqB
            hBu he2))),
    fun Δ' e1 e2 ⟨eA', ea', em', emin', eb', eh', T, hSA', hRa', hRm', hRmin', hRb', hRh',
        hT, he1⟩ ⟨A0, hA0, h12⟩ =>
      ⟨eA', ea', em', emin', eb', eh', T, hSA', hRa', hRm', hRmin', hRb', hRh', hT,
       .trans (.symm ((gSyn_tyEqGen_of_mem H bud env U v (hAppM hm hb hh)
         hA0 hT).transfer_isDefEqB hBu h12)) he1⟩⟩

private theorem gEqRec_step6_rel (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hE : GEqEnv env)
    {u l : VLevel} (hwu : u.WF U) (hwl : l.WF U)
    (hBuS : InBound (u.eval v + 1)) (hBlS : InBound (l.eval v + 1))
    (hokEq : bud.okConst vNameEq [l.eval v]) (hokRefl : bud.okConst vNameEqRefl [l.eval v])
    (hokRec : bud.okConst vNameEq.mkRec [u.eval v, l.eval v])
    (hokK : bud.okDefEq eqKDfK [u.eval v, l.eval v])
    {A a mot minor b h : H.Val} (hAM : H.mem A (gSortCar H bud env U v l))
    (ha : H.mem a (gEffCar H bud env U v A))
    (hm : H.mem mot (gEffCar H bud env U v (gPi H bud env U v A fun x =>
      gPi H bud env U v (gEqType H bud env U v l A a x) fun _ => gSort H bud env U v u)))
    (hmin : H.mem minor (gEffCar H bud env U v (gApp H (gApp H mot a) H.empty)))
    (hb : H.mem b (gEffCar H bud env U v A))
    (hh : H.mem h (gEffCar H bud env U v (gEqType H bud env U v l A a b)))
    {Δ6 : List VExpr} {eA6 ea6 em6 emin6 eb6 eh : VExpr}
    (hSA6 : decKSet H (gSyn H A) Δ6 eA6) (hRa6 : gEffRel H bud env U v A a Δ6 ea6)
    (hRm6 : gEffRel H bud env U v (gPi H bud env U v A fun x =>
      gPi H bud env U v (gEqType H bud env U v l A a x) fun _ => gSort H bud env U v u) mot Δ6 em6)
    (hRmin6 : gEffRel H bud env U v (gApp H (gApp H mot a) H.empty) minor Δ6 emin6)
    (hRb6 : gEffRel H bud env U v A b Δ6 eb6)
    (hRh : gEffRel H bud env U v (gEqType H bud env U v l A a b) h Δ6 eh) :
    gEffRel H bud env U v (gApp H (gApp H mot b) h)
      (@ite _ (b = a) (Classical.propDecidable _) minor
        (gEffRefl H bud env U v (gApp H (gApp H mot b) h)
          (encKSet H (eqRecNeutSyn H bud env U v u l A a mot minor b h))))
      Δ6 (VExpr.apps (.const vNameEq.mkRec [u, l]) [eA6, ea6, em6, emin6, eb6, eh]) := by
  have hBu := H.inBound_down (Nat.le_succ _) hBuS
  have hBl := H.inBound_down (Nat.le_succ _) hBlS
  have hBmot : InBound ((VLevel.imax l (.imax .zero (.succ u))).eval v) :=
    inBound_imax H hBl (inBound_imax H H.inBound_zero hBuS)
  obtain ⟨hSmotM, hAppM, hSmotSyn, hAppSyn⟩ :=
    gEq_mot_aux H bud env U v hcl hvPos hE hwu hwl hBuS hBlS hokEq hAM ha
  have hReflM : H.mem H.empty (gEffCar H bud env U v (gEqType H bud env U v l A a a)) := by
    unfold gEqType
    rw [gEffCar_gPropType H bud env U v hcl
      (gEqSynP_isTySyn H bud env U v hcl hE hwl hBlS hokEq hAM ha ha)]
    exact H.mem_singleton.mpr rfl
  by_cases hba : b = a
  · rw [ite_eq_left hba]; subst b
    have hh0 : h = H.empty := by
      unfold gEqType at hh
      rw [gEffCar_gPropType H bud env U v hcl
        (gEqSynP_isTySyn H bud env U v hcl hE hwl hBlS hokEq hAM ha ha)] at hh
      exact H.mem_singleton.mp hh
    subst hh0
    have heATy6 : HasTypeB InBound bud env U v Δ6 eA6 (.sort l) :=
      (gSyn_tyEqGen_of_mem H bud env U v hAM hSA6 hSA6).to_isDefEqB hwl hBlS
    have heaTy6 : HasTypeB InBound bud env U v Δ6 ea6 eA6 :=
      gEffRel_hasType_of_mem H bud env U v hBl hAM ha hRa6 hSA6
    have hemTy6 := gEffRel_hasType_of_mem H bud env U v hBmot hSmotM hm hRm6 (hSmotSyn hSA6 hRa6)
    have hReflRel6 : gEffRel H bud env U v (gEqType H bud env U v l A a a) H.empty Δ6
        (VExpr.apps (.const vNameEqRefl [l]) [eA6, ea6]) := by
      unfold gEqType
      rw [gEffRel_gPropType_iff H bud env U v hcl
        (gEqSynP_isTySyn H bud env U v hcl hE hwl hBlS hokEq hAM ha ha)]
      have hCR : HasTypeB InBound bud env U v Δ6 (.const vNameEqRefl [l]) (eqReflTyK.instL [l]) :=
        .constDF hE.hcRefl rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
          (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
          (by simpa using hokRefl)
      simp only [eqReflTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
        List.map_cons, List.map_nil, List.getD_cons_zero] at hCR
      have h0 := IsDefEqB.appDF hCR heATy6; simp [VExpr.inst, VExpr.liftN_zero] at h0
      have h1 := IsDefEqB.appDF h0 heaTy6
      exact ⟨_, gEqSynP_self H bud env U v hE hwl hBlS hokEq hAM ha ha hSA6 hRa6 hRa6,
        by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst,
          VExpr.inst_liftN, VExpr.liftN_zero] using h1⟩
    have heminTy6 : HasTypeB InBound bud env U v Δ6 emin6
        (.app (.app em6 ea6) (VExpr.apps (.const vNameEqRefl [l]) [eA6, ea6])) :=
      gEffRel_hasType_of_mem H bud env U v hBu (hAppM hm ha hReflM) hmin hRmin6
        (hAppSyn hm hRm6 ha hRa6 hReflM hReflRel6)
    have hehTy6 : HasTypeB InBound bud env U v Δ6 eh
        (VExpr.apps (.const vNameEq [l]) [eA6, ea6, ea6]) :=
      gEffRel_hasType_of_mem H bud env U v (l := .zero) H.inBound_zero
        (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBlS hokEq hAM ha ha).2 hh hRh
        (gEqType_syn_self H bud env U v hE hwl hBlS hokEq hAM ha ha hSA6 hRa6 hRa6)
    have hK := eqK_apply H bud env U v hcl hE hwu hwl hBuS hBlS hokEq hokRefl hokRec hokK
      heATy6 heaTy6 hemTy6 heminTy6 hehTy6
    have hSyn6 := hAppSyn hm hRm6 ha hRa6 hh hRh
    have hCongr := gEqRec_app_isDefEqB H bud env U v hcl hvPos hE hwu hwu (VLevel.equiv_refl _)
      hwl hwl (VLevel.equiv_refl _) hBuS hBlS hokEq hokRefl hokRec hAM ha hm hmin ha hh
      hSA6 hSA6 hRa6 hRa6 hRm6 hRm6 hRmin6 hRmin6 hRb6 hRa6 hRh hRh hSyn6
    exact gEffRel_of_defeq_of_mem H bud env U v hBu (hAppM hm ha hh) hmin hRmin6 hSyn6
      (.trans (.symm hK) (.symm hCongr))
  · rw [ite_eq_right hba]
    have hTm := eqRecNeutSyn_isTmSyn H bud env U v hcl hvPos hE hwu hwl hBuS hBlS hokEq hokRefl
      hokRec hAM ha hm hmin hb hh
    have hP : eqRecNeutSyn H bud env U v u l A a mot minor b h Δ6
        (VExpr.apps (.const vNameEq.mkRec [u, l]) [eA6, ea6, em6, emin6, eb6, eh]) :=
      ⟨eA6, ea6, em6, emin6, eb6, eh, .app (.app em6 eb6) eh, hSA6, hRa6, hRm6, hRmin6, hRb6, hRh,
       hAppSyn hm hRm6 hb hRb6 hh hRh,
       gEqRec_app_isDefEqB H bud env U v hcl hvPos hE hwu hwu (VLevel.equiv_refl _)
         hwl hwl (VLevel.equiv_refl _) hBuS hBlS hokEq hokRefl hokRec hAM ha hm hmin hb hh
         hSA6 hSA6 hRa6 hRa6 hRm6 hRm6 hRmin6 hRmin6 hRb6 hRb6 hRh hRh
         (hAppSyn hm hRm6 hb hRb6 hh hRh)⟩
    exact gEffRefl_rel_of_mem H bud env U v hBu (hAppM hm hb hh) hTm hP

private theorem gEqRec_mem_aux (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hE : GEqEnv env)
    {u l : VLevel} (hwu : u.WF U) (hwl : l.WF U)
    (hBuS : InBound (u.eval v + 1)) (hBlS : InBound (l.eval v + 1))
    (hokEq : bud.okConst vNameEq [l.eval v]) :
    let Smot : H.Val → H.Val → H.Val := fun A a =>
      gPi H bud env U v A fun b =>
        gPi H bud env U v (gEqType H bud env U v l A a b) fun _ => gSort H bud env U v u
    let F5 : H.Val → H.Val → H.Val → H.Val → H.Val := fun A a mot b =>
      gPi H bud env U v (gEqType H bud env U v l A a b) fun h => gApp H (gApp H mot b) h
    let F4 : H.Val → H.Val → H.Val → H.Val :=
      fun A a mot => gPi H bud env U v A fun b => F5 A a mot b
    let F3 : H.Val → H.Val → H.Val → H.Val := fun A a mot =>
      gPi H bud env U v (gApp H (gApp H mot a) H.empty) fun _ => F4 A a mot
    let F2 : H.Val → H.Val → H.Val := fun A a => gPi H bud env U v (Smot A a) fun mot => F3 A a mot
    let F1 : H.Val → H.Val := fun A => gPi H bud env U v A fun a => F2 A a
    let Stot := gPi H bud env U v (gSort H bud env U v l) fun A => F1 A
    (∀ {A a mot b}, H.mem A (gSortCar H bud env U v l) → H.mem a (gEffCar H bud env U v A) →
      H.mem mot (gEffCar H bud env U v (Smot A a)) → H.mem b (gEffCar H bud env U v A) →
      H.mem (F5 A a mot b) (gSortCar H bud env U v (.imax .zero u))) ∧
    (∀ {A a mot}, H.mem A (gSortCar H bud env U v l) → H.mem a (gEffCar H bud env U v A) →
      H.mem mot (gEffCar H bud env U v (Smot A a)) →
      H.mem (F4 A a mot) (gSortCar H bud env U v (.imax l (.imax .zero u)))) ∧
    (∀ {A a mot}, H.mem A (gSortCar H bud env U v l) → H.mem a (gEffCar H bud env U v A) →
      H.mem mot (gEffCar H bud env U v (Smot A a)) →
      H.mem (F3 A a mot) (gSortCar H bud env U v (.imax u (.imax l (.imax .zero u))))) ∧
    (∀ {A a}, H.mem A (gSortCar H bud env U v l) → H.mem a (gEffCar H bud env U v A) →
      H.mem (F2 A a) (gSortCar H bud env U v
        (.imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax l (.imax .zero u)))))) ∧
    (∀ {A}, H.mem A (gSortCar H bud env U v l) →
      H.mem (F1 A) (gSortCar H bud env U v (.imax l (.imax (.imax l (.imax .zero (.succ u)))
        (.imax u (.imax l (.imax .zero u))))))) ∧
    H.mem Stot (gSortCar H bud env U v (.imax (.succ l) (.imax l (.imax (.imax l (.imax .zero
      (.succ u))) (.imax u (.imax l (.imax .zero u))))))) ∧
    H.mem (gEqRecVal H bud env U v u l) (gEffCar H bud env U v Stot) := by
  intro Smot F5 F4 F3 F2 F1 Stot
  have hBu := H.inBound_down (Nat.le_succ _) hBuS
  have hBl := H.inBound_down (Nat.le_succ _) hBlS
  have hB0uS : InBound ((VLevel.imax .zero (.succ u)).eval v) := inBound_imax H H.inBound_zero hBuS
  have hBmot : InBound ((VLevel.imax l (.imax .zero (.succ u))).eval v) := inBound_imax H hBl hB0uS
  have hB0u : InBound ((VLevel.imax .zero u).eval v) := inBound_imax H H.inBound_zero hBu
  have hBl0u : InBound ((VLevel.imax l (.imax .zero u)).eval v) := inBound_imax H hBl hB0u
  have hB3 : InBound ((VLevel.imax u (.imax l (.imax .zero u))).eval v) := inBound_imax H hBu hBl0u
  have hB2 : InBound ((VLevel.imax (.imax l (.imax .zero (.succ u)))
      (.imax u (.imax l (.imax .zero u)))).eval v) := inBound_imax H hBmot hB3
  have hB1 : InBound ((VLevel.imax l (.imax (.imax l (.imax .zero (.succ u)))
      (.imax u (.imax l (.imax .zero u))))).eval v) := inBound_imax H hBl hB2
  have hSlM := (isGTypeAt_gSort H bud env U v hcl hvPos hwl hBlS).2
  have hCarSl := gEffCar_gSort H bud env U v hwl hBl
  have hAux : ∀ {A a}, H.mem A (gSortCar H bud env U v l) → H.mem a (gEffCar H bud env U v A) →
      H.mem (Smot A a) (gSortCar H bud env U v (.imax l (.imax .zero (.succ u)))) ∧
      (∀ {mot b h}, H.mem mot (gEffCar H bud env U v (Smot A a)) →
        H.mem b (gEffCar H bud env U v A) →
        H.mem h (gEffCar H bud env U v (gEqType H bud env U v l A a b)) →
        H.mem (gApp H (gApp H mot b) h) (gSortCar H bud env U v u)) := fun hAM ha =>
    let r := gEq_mot_aux H bud env U v hcl hvPos hE hwu hwl hBuS hBlS hokEq hAM ha
    ⟨r.1, r.2.1⟩
  have hReflM : ∀ {A a}, H.mem A (gSortCar H bud env U v l) → H.mem a (gEffCar H bud env U v A) →
      H.mem H.empty (gEffCar H bud env U v (gEqType H bud env U v l A a a)) := fun hAM ha => by
    unfold gEqType
    rw [gEffCar_gPropType H bud env U v hcl
      (gEqSynP_isTySyn H bud env U v hcl hE hwl hBlS hokEq hAM ha ha)]
    exact H.mem_singleton.mpr rfl
  have hF5M : ∀ {A a mot b}, H.mem A (gSortCar H bud env U v l) →
      H.mem a (gEffCar H bud env U v A) → H.mem mot (gEffCar H bud env U v (Smot A a)) →
      H.mem b (gEffCar H bud env U v A) →
      H.mem (F5 A a mot b) (gSortCar H bud env U v (.imax .zero u)) := fun hAM ha hm hb =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .zero) (w := u) trivial hwu H.inBound_zero
      hBu (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBlS hokEq hAM ha hb).2
      (fun _ hh => (hAux hAM ha).2 hm hb hh)).2
  have hF4M : ∀ {A a mot}, H.mem A (gSortCar H bud env U v l) →
      H.mem a (gEffCar H bud env U v A) → H.mem mot (gEffCar H bud env U v (Smot A a)) →
      H.mem (F4 A a mot) (gSortCar H bud env U v (.imax l (.imax .zero u))) := fun hAM ha hm =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := l) (w := .imax .zero u) hwl
      ⟨trivial, hwu⟩ hBl hB0u hAM (fun _ hb => hF5M hAM ha hm hb)).2
  have hF3M : ∀ {A a mot}, H.mem A (gSortCar H bud env U v l) →
      H.mem a (gEffCar H bud env U v A) → H.mem mot (gEffCar H bud env U v (Smot A a)) →
      H.mem (F3 A a mot) (gSortCar H bud env U v (.imax u (.imax l (.imax .zero u)))) :=
    fun hAM ha hm =>
      (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := u) (w := .imax l (.imax .zero u)) hwu
        ⟨hwl, ⟨trivial, hwu⟩⟩ hBu hBl0u ((hAux hAM ha).2 hm ha (hReflM hAM ha))
        (fun _ _ => hF4M hAM ha hm)).2
  have hF2M : ∀ {A a}, H.mem A (gSortCar H bud env U v l) → H.mem a (gEffCar H bud env U v A) →
      H.mem (F2 A a) (gSortCar H bud env U v
        (.imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax l (.imax .zero u))))) :=
    fun hAM ha =>
      (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .imax l (.imax .zero (.succ u)))
        (w := .imax u (.imax l (.imax .zero u))) ⟨hwl, ⟨trivial, hwu⟩⟩
        ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩ hBmot hB3 (hAux hAM ha).1 (fun _ hm => hF3M hAM ha hm)).2
  have hF1M : ∀ {A}, H.mem A (gSortCar H bud env U v l) →
      H.mem (F1 A) (gSortCar H bud env U v (.imax l (.imax (.imax l (.imax .zero (.succ u)))
        (.imax u (.imax l (.imax .zero u)))))) := fun hAM =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := l)
      (w := .imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax l (.imax .zero u)))) hwl
      ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩⟩ hBl hB2 hAM
      (fun _ ha => hF2M hAM ha)).2
  have hStotM := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ l)
    (w := .imax l (.imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax l (.imax .zero u)))))
    hwl ⟨hwl, ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩⟩⟩ hBlS hB1 hSlM
    (fun _ hA => hF1M (hCarSl ▸ hA))).2
  refine ⟨fun hAM ha hm hb => hF5M hAM ha hm hb, fun hAM ha hm => hF4M hAM ha hm,
    fun hAM ha hm => hF3M hAM ha hm, fun hAM ha => hF2M hAM ha, fun hAM => hF1M hAM, hStotM, ?_⟩
  refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ l)
    (w := .imax l (.imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax l (.imax .zero u)))))
    hwl ⟨hwl, ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩⟩⟩ hBlS hB1 hSlM
    (fun _ hA => hF1M (hCarSl ▸ hA)) fun A hA =>
    gLam_mem_gPi H bud env U v hcl hvPos (u := l)
      (w := .imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax l (.imax .zero u)))) hwl
      ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩⟩ hBl hB2 (hCarSl ▸ hA)
      (fun _ ha => hF2M (hCarSl ▸ hA) ha) fun a ha =>
      gLam_mem_gPi H bud env U v hcl hvPos (u := .imax l (.imax .zero (.succ u)))
        (w := .imax u (.imax l (.imax .zero u))) ⟨hwl, ⟨trivial, hwu⟩⟩
        ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩ hBmot hB3 (hAux (hCarSl ▸ hA) ha).1
        (fun _ hm => hF3M (hCarSl ▸ hA) ha hm) fun mot hm =>
        gLam_mem_gPi H bud env U v hcl hvPos (u := u) (w := .imax l (.imax .zero u)) hwu
          ⟨hwl, ⟨trivial, hwu⟩⟩ hBu hBl0u ((hAux (hCarSl ▸ hA) ha).2 hm ha
            (hReflM (hCarSl ▸ hA) ha)) (fun _ _ => hF4M (hCarSl ▸ hA) ha hm) fun minor hmin =>
          gLam_mem_gPi H bud env U v hcl hvPos (u := l) (w := .imax .zero u) hwl ⟨trivial, hwu⟩
            hBl hB0u (hCarSl ▸ hA) (fun _ hb => hF5M (hCarSl ▸ hA) ha hm hb) fun b hb =>
            gLam_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := u) trivial hwu H.inBound_zero
              hBu (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBlS hokEq (hCarSl ▸ hA) ha hb).2
              (fun _ hh => (hAux (hCarSl ▸ hA) ha).2 hm hb hh) fun h hh => ?_
  by_cases hba : b = a
  · rw [ite_eq_left hba]; subst b
    have hh0 : h = H.empty := by
      unfold gEqType at hh
      rw [gEffCar_gPropType H bud env U v hcl
        (gEqSynP_isTySyn H bud env U v hcl hE hwl hBlS hokEq (hCarSl ▸ hA) ha ha)] at hh
      exact H.mem_singleton.mp hh
    rw [hh0]; exact hmin
  · rw [ite_eq_right hba]
    exact gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H _)

theorem gEqRec_const_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) (hE : GEqEnv env) {u l : VLevel} (hwu : u.WF U) (hwl : l.WF U)
    (hBuS : InBound (u.eval v + 1)) (hBlS : InBound (l.eval v + 1))
    (hokEq : bud.okConst vNameEq [l.eval v]) (hokRefl : bud.okConst vNameEqRefl [l.eval v])
    (hokRec : bud.okConst vNameEq.mkRec [u.eval v, l.eval v])
    (hokK : bud.okDefEq eqKDfK [u.eval v, l.eval v])
    (hMEq : M vNameEq [l] = gEqVal H bud env U v l)
    (hMRefl : M vNameEqRefl [l] = gEqReflVal H bud env U v l)
    (hMRec : M vNameEq.mkRec [u, l] = gEqRecVal H bud env U v u l) :
    GConstOkAt H bud env U v M vNameEq.mkRec ⟨2, eqRecTyK⟩ [u, l] := by
  have hL : ∀ (e a : VExpr) (n : Nat), (e.liftN (n + 1) 0).inst a n = e.liftN n 0 :=
    fun e a n => VExpr.inst_liftN_ge e a n 0 n (Nat.zero_le _) (by omega)
  have hBu := H.inBound_down (Nat.le_succ _) hBuS
  have hBl := H.inBound_down (Nat.le_succ _) hBlS
  have hB0uS : InBound ((VLevel.imax .zero (.succ u)).eval v) := inBound_imax H H.inBound_zero hBuS
  have hBmot : InBound ((VLevel.imax l (.imax .zero (.succ u))).eval v) := inBound_imax H hBl hB0uS
  have hB0u : InBound ((VLevel.imax .zero u).eval v) := inBound_imax H H.inBound_zero hBu
  have hBl0u : InBound ((VLevel.imax l (.imax .zero u)).eval v) := inBound_imax H hBl hB0u
  have hB3 : InBound ((VLevel.imax u (.imax l (.imax .zero u))).eval v) := inBound_imax H hBu hBl0u
  have hB2 : InBound ((VLevel.imax (.imax l (.imax .zero (.succ u)))
      (.imax u (.imax l (.imax .zero u)))).eval v) := inBound_imax H hBmot hB3
  have hB1 : InBound ((VLevel.imax l (.imax (.imax l (.imax .zero (.succ u)))
      (.imax u (.imax l (.imax .zero u))))).eval v) := inBound_imax H hBl hB2
  have hBtot := inBound_imax H (u := .succ l) hBlS hB1
  have hSlM := (isGTypeAt_gSort H bud env U v hcl hvPos hwl hBlS).2
  have hCarSl := gEffCar_gSort H bud env U v hwl hBl
  let Smot : H.Val → H.Val → H.Val := fun A a =>
    gPi H bud env U v A fun b =>
      gPi H bud env U v (gEqType H bud env U v l A a b) fun _ => gSort H bud env U v u
  let F5 : H.Val → H.Val → H.Val → H.Val → H.Val := fun A a mot b =>
    gPi H bud env U v (gEqType H bud env U v l A a b) fun h => gApp H (gApp H mot b) h
  let F4 : H.Val → H.Val → H.Val → H.Val := fun A a mot => gPi H bud env U v A fun b => F5 A a mot b
  let F3 : H.Val → H.Val → H.Val → H.Val := fun A a mot =>
    gPi H bud env U v (gApp H (gApp H mot a) H.empty) fun _ => F4 A a mot
  let F2 : H.Val → H.Val → H.Val := fun A a => gPi H bud env U v (Smot A a) fun mot => F3 A a mot
  let F1 : H.Val → H.Val := fun A => gPi H bud env U v A fun a => F2 A a
  let Stot := gPi H bud env U v (gSort H bud env U v l) fun A => F1 A
  have hAux : ∀ {A a}, H.mem A (gSortCar H bud env U v l) → H.mem a (gEffCar H bud env U v A) →
      H.mem (Smot A a) (gSortCar H bud env U v (.imax l (.imax .zero (.succ u)))) ∧
      (∀ {mot b h}, H.mem mot (gEffCar H bud env U v (Smot A a)) →
        H.mem b (gEffCar H bud env U v A) →
        H.mem h (gEffCar H bud env U v (gEqType H bud env U v l A a b)) →
        H.mem (gApp H (gApp H mot b) h) (gSortCar H bud env U v u)) := fun hAM ha =>
    let r := gEq_mot_aux H bud env U v hcl hvPos hE hwu hwl hBuS hBlS hokEq hAM ha
    ⟨r.1, r.2.1⟩
  have hReflM : ∀ {A a}, H.mem A (gSortCar H bud env U v l) → H.mem a (gEffCar H bud env U v A) →
      H.mem H.empty (gEffCar H bud env U v (gEqType H bud env U v l A a a)) := fun hAM ha => by
    unfold gEqType
    rw [gEffCar_gPropType H bud env U v hcl
      (gEqSynP_isTySyn H bud env U v hcl hE hwl hBlS hokEq hAM ha ha)]
    exact H.mem_singleton.mpr rfl
  obtain ⟨hF5M, hF4M, hF3M, hF2M, hF1M, hStotM, hMem⟩ :=
    gEqRec_mem_aux H bud env U v hcl hvPos hE hwu hwl hBuS hBlS hokEq
  let P : VName → List VLevel → Prop := fun c ls => (c = vNameEq ∨ c = vNameEqRefl) ∧ ls = [l]
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨rfl | rfl, rfl⟩
    · rw [hE.hcEq] at hc; injection hc with hci; subst hci
      exact gEq_const_ok H bud env U v hcl hvPos hE hwl hBlS hokEq hMEq
    · rw [hE.hcRefl] at hc; injection hc with hci; subst hci
      exact gEqRefl_const_ok H bud env U v hcl hvPos hE hwl hBlS hokEq hokRefl hMEq hMRefl
  obtain ⟨ht2P, ht3P, htTailP⟩ := gEqRec_pure_teles H bud env U v (M := M) (P := P) hE hwu hwl
    hBuS hBlS hokEq hokRefl ⟨Or.inl rfl, rfl⟩ ⟨Or.inr rfl, rfl⟩
  let uTot : VLevel := .imax (.succ l) (.imax l (.imax (.imax l (.imax .zero (.succ u)))
    (.imax u (.imax l (.imax .zero u)))))
  have hTyEq : eqRecTyK.instL [u, l] =
      .forallE (.sort l) (.forallE (.bvar 0)
        (.forallE (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 2, .bvar 1, .bvar 0]) (.sort u)))
          (.forallE (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [l]) [.bvar 2, .bvar 1]))
            (.forallE (.bvar 3)
              (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 0])
                (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))))) := by
    simp [eqRecTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst]
  have hTyP : HasTypeBPure H bud env U v M P [] (eqRecTyK.instL [u, l]) (.sort uTot) := by
    rw [hTyEq]
    exact .forallE (u := .succ l) (w := .imax l (.imax (.imax l (.imax .zero (.succ u)))
        (.imax u (.imax l (.imax .zero u))))) hwl
      ⟨hwl, ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩⟩⟩ hBlS hB1 (.sort hwl hBlS)
      (.forallE (u := l) (w := .imax (.imax l (.imax .zero (.succ u)))
          (.imax u (.imax l (.imax .zero u)))) hwl
        ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩⟩ hBl hB2 (.bvar .zero)
        (.forallE (u := .imax l (.imax .zero (.succ u))) (w := .imax u (.imax l (.imax .zero u)))
          ⟨hwl, ⟨trivial, hwu⟩⟩ ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩ hBmot hB3 ht2P
          (.forallE (u := u) (w := .imax l (.imax .zero u)) hwu ⟨hwl, ⟨trivial, hwu⟩⟩ hBu hBl0u
            ht3P htTailP)))
  obtain ⟨hU, hGT, hSp⟩ := gConst_ty_ok_of_pure H bud env U v hcl hvPos hOk (uT := uTot)
    ⟨hwl, ⟨hwl, ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩⟩⟩⟩ hBtot hTyP
  have hEvEqApp : ∀ A a b, H.mem A (gEffCar H bud env U v (gSort H bud env U v l)) →
      H.mem a (gEffCar H bud env U v A) → H.mem b (gEffCar H bud env U v A) →
      gApp H (gApp H (gApp H (gEqVal H bud env U v l) A) a) b = gEqType H bud env U v l A a b :=
    fun A a b hA ha hb => by
      unfold gEqVal
      rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hb]
  have hEvReflApp : ∀ A a, H.mem A (gEffCar H bud env U v (gSort H bud env U v l)) →
      H.mem a (gEffCar H bud env U v A) →
      gApp H (gApp H (gEqReflVal H bud env U v l) A) a = H.empty := fun A a hA ha => by
    unfold gEqReflVal; rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha]
  have hEvTot : gEval H bud env U v M [] (eqRecTyK.instL [u, l]) = Stot := by
    rw [hTyEq]
    simp only [Stot, F1, F2, F3, F4, F5, Smot, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval,
      hMEq, hMRefl, List.getD_cons_zero, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun A hA => gPi_congr H bud env U v fun a ha => ?_
    have hSmotEq : (gPi H bud env U v A fun b => gPi H bud env U v
        (gApp H (gApp H (gApp H (gEqVal H bud env U v l) A) a) b) fun _ => gSort H bud env U v u) =
        Smot A a := gPi_congr H bud env U v fun b hb => by rw [hEvEqApp A a b hA ha hb]
    rw [hSmotEq]; refine gPi_congr H bud env U v fun mot _ => ?_
    rw [hEvReflApp A a hA ha]; refine gPi_congr H bud env U v fun _ _ =>
      gPi_congr H bud env U v fun b hb => by rw [hEvEqApp A a b hA ha hb]
  refine ⟨hU, hGT, by rw [hEvTot, hMRec]; exact hMem, hSp, fun Δ => ?_⟩
  rw [hEvTot, hMRec]
  have hC0 : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const vNameEq.mkRec [u, l])
      (eqRecTyK.instL [u, l]) := fun _ =>
    .constDF hE.hcRec rfl rfl
      (fun _ h => by simp at h; rcases h with rfl | rfl; exact hwu; exact hwl)
      (fun _ h => by simp at h; rcases h with rfl | rfl; exact hwu; exact hwl)
      (.cons (VLevel.equiv_refl _) (.cons (VLevel.equiv_refl _) .nil)) (by simpa using hokRec)
  have hclTy : (eqRecTyK.instL [u, l]).ClosedN 0 := (IsDefEqB.closedN hcl (hTyP.to_hasTypeB hcl)).1
  have hSyn0 : decKSet H (gPiSyn H bud env U v (gSort H bud env U v l) F1) Δ
      (eqRecTyK.instL [u, l]) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEvTot.symm ▸ isGType_of_mem_gSortCar H bud env U v hBtot hStotM) (hSp Δ)
    rw [instSub_closed hclTy, hEvTot, gSyn_gPi] at h1; exact h1
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ l)
    (w := .imax l (.imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax l (.imax .zero u)))))
    hwl ⟨hwl, ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩⟩⟩ hBlS hB1 hSlM
    (fun _ hA => hF1M (hCarSl ▸ hA)) hMem ⟨_, hSyn0, hC0 Δ⟩ fun pre1 Δ1 A eA _ hA hRA => ?_
  have hAM : H.mem A (gSortCar H bud env U v l) := hCarSl ▸ hA
  have hSA1 : decKSet H (gSyn H A) Δ1 eA := by rwa [gEffRel_gSort H bud env U v hwl hBl hAM] at hRA
  have hSp1 := (hTyEq ▸ hSp Δ1).2.2 [] Δ1 A eA (.refl _) (by simpa [gEval] using hA)
    (by simpa [gEval] using hRA)
  have hEv1 : gEval H bud env U v M [A]
      (.forallE (.bvar 0)
        (.forallE (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 2, .bvar 1, .bvar 0]) (.sort u)))
          (.forallE (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [l]) [.bvar 2, .bvar 1]))
            (.forallE (.bvar 3)
              (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 0])
                (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))))) = F1 A := by
    simp only [F1, F2, F3, F4, F5, Smot, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval,
      hMEq, hMRefl, List.getD_cons_zero, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun a ha => ?_
    have hSmotEq : (gPi H bud env U v A fun b => gPi H bud env U v
        (gApp H (gApp H (gApp H (gEqVal H bud env U v l) A) a) b) fun _ => gSort H bud env U v u) =
        Smot A a := gPi_congr H bud env U v fun b hb => by rw [hEvEqApp A a b hA ha hb]
    rw [hSmotEq]; refine gPi_congr H bud env U v fun mot _ => ?_
    rw [hEvReflApp A a hA ha]; refine gPi_congr H bud env U v fun _ _ =>
      gPi_congr H bud env U v fun b hb => by rw [hEvEqApp A a b hA ha hb]
  have hSyn1 := gSpineSyn_of_isGType H bud env U v M
    (hEv1.symm ▸ isGType_of_mem_gSortCar H bud env U v hB1 (hF1M hAM)) hSp1
  rw [hEv1, gSyn_gPi] at hSyn1
  have heATy1 : HasTypeB InBound bud env U v Δ1 eA (.sort l) :=
    (gSyn_tyEqGen_of_mem H bud env U v hAM hSA1 hSA1).to_isDefEqB hwl hBlS
  have hC0E : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const vNameEq.mkRec [u, l])
      (.forallE (.sort l) (.forallE (.bvar 0)
        (.forallE (.forallE (.bvar 1)
            (.forallE (.app (.app (.app (.const vNameEq [l]) (.bvar 2)) (.bvar 1)) (.bvar 0))
              (.sort u)))
          (.forallE (.app (.app (.bvar 0) (.bvar 1))
              (.app (.app (.const vNameEqRefl [l]) (.bvar 2)) (.bvar 1)))
            (.forallE (.bvar 3)
              (.forallE (.app (.app (.app (.const vNameEq [l]) (.bvar 4)) (.bvar 3)) (.bvar 0))
                (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))) := fun Δ' => by
    have h0 := hTyEq ▸ hC0 Δ'
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using h0
  have hApp1 := IsDefEqB.appDF (hC0E Δ1) heATy1
  have hMem1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ l)
    (w := .imax l (.imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax l (.imax .zero u)))))
    hwl ⟨hwl, ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩⟩⟩ hBlS hB1 hSlM
    (fun _ hA' => hF1M (hCarSl ▸ hA')) hMem hA
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := l)
    (w := .imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax l (.imax .zero u)))) hwl
    ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩⟩ hBl hB2 hAM (fun _ ha => hF2M hAM ha)
    hMem1 ⟨_, hSyn1, by
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, vExprInstSub, VExpr.inst,
        VExpr.liftN, VExpr.liftN_zero, List.map_nil] using hApp1⟩ fun pre2 Δ2 a ea hcc2 ha hRa => ?_
  have hSp2 := hSp1.2.2 pre2 Δ2 a ea hcc2 (by simpa [gEval] using ha) (by simpa [gEval] using hRa)
  have hEv2 : gEval H bud env U v M [a, A]
      (.forallE (.forallE (.bvar 1)
          (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 2, .bvar 1, .bvar 0]) (.sort u)))
        (.forallE (.app (.app (.bvar 0) (.bvar 1))
            (VExpr.apps (.const vNameEqRefl [l]) [.bvar 2, .bvar 1]))
          (.forallE (.bvar 3)
            (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 0])
              (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))) = F2 A a := by
    simp only [F2, F3, F4, F5, Smot, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval,
      hMEq, hMRefl, List.getD_cons_zero, List.getD_cons_succ]
    have hSmotEq : (gPi H bud env U v A fun b => gPi H bud env U v
        (gApp H (gApp H (gApp H (gEqVal H bud env U v l) A) a) b) fun _ => gSort H bud env U v u) =
        Smot A a := gPi_congr H bud env U v fun b hb => by rw [hEvEqApp A a b hA ha hb]
    rw [hSmotEq]; refine gPi_congr H bud env U v fun mot _ => ?_
    rw [hEvReflApp A a hA ha]; refine gPi_congr H bud env U v fun _ _ =>
      gPi_congr H bud env U v fun b hb => by rw [hEvEqApp A a b hA ha hb]
  have hSyn2 := gSpineSyn_of_isGType H bud env U v M
    (hEv2.symm ▸ isGType_of_mem_gSortCar H bud env U v hB2 (hF2M hAM ha)) hSp2
  rw [hEv2, gSyn_gPi] at hSyn2
  have hRA2 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ l) hcl hBlS hSlM hA hcc2 hRA
  have hSA2 : decKSet H (gSyn H A) Δ2 (eA.liftN pre2.length 0) := by
    rwa [gEffRel_gSort H bud env U v hwl hBl hAM] at hRA2
  let eA2 := eA.liftN pre2.length 0
  have heATy2 : HasTypeB InBound bud env U v Δ2 eA2 (.sort l) :=
    (gSyn_tyEqGen_of_mem H bud env U v hAM hSA2 hSA2).to_isDefEqB hwl hBlS
  have heaTy2 : HasTypeB InBound bud env U v Δ2 ea eA2 :=
    gEffRel_hasType_of_mem H bud env U v hBl hAM ha hRa hSA2
  have hApp2 := IsDefEqB.appDF (by
    have h0 := IsDefEqB.appDF (hC0E Δ2) heATy2
    simp [VExpr.inst, VExpr.liftN_zero] at h0; exact h0) heaTy2
  have hMem2 := gApp_mem_gPi H bud env U v hcl hvPos (u := l)
    (w := .imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax l (.imax .zero u)))) hwl
    ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩⟩ hBl hB2 hAM (fun _ ha' => hF2M hAM ha')
    hMem1 ha
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .imax l (.imax .zero (.succ u)))
    (w := .imax u (.imax l (.imax .zero u))) ⟨hwl, ⟨trivial, hwu⟩⟩ ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩
    hBmot hB3 (hAux hAM ha).1 (fun _ hm => hF3M hAM ha hm) hMem2 ⟨_, hSyn2, by
      simpa [HasTypeB, eA2, VExpr.apps, List.foldl_cons, List.foldl_nil, vExprInstSub, VExpr.inst,
        hL, VExpr.liftN, VExpr.liftN_zero, List.map_cons, List.map_nil] using hApp2⟩
    fun pre3 Δ3 mot em hcc3 hm hRm => ?_
  have hEvSmot : gEval H bud env U v M [a, A]
      (.forallE (.bvar 1)
        (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 2, .bvar 1, .bvar 0]) (.sort u))) =
      Smot A a := by
    simp only [Smot, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMEq,
      List.getD_cons_zero, List.getD_cons_succ]
    exact gPi_congr H bud env U v fun b hb => by rw [hEvEqApp A a b hA ha hb]
  have hSp3 := hSp2.2.2 pre3 Δ3 mot em hcc3 (hEvSmot.symm ▸ hm) (hEvSmot.symm ▸ hRm)
  have hEv3 : gEval H bud env U v M [mot, a, A]
      (.forallE (.app (.app (.bvar 0) (.bvar 1))
          (VExpr.apps (.const vNameEqRefl [l]) [.bvar 2, .bvar 1]))
        (.forallE (.bvar 3)
          (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 0])
            (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))) = F3 A a mot := by
    simp only [F3, F4, F5, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMEq, hMRefl,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [hEvReflApp A a hA ha]
    refine gPi_congr H bud env U v fun _ _ => gPi_congr H bud env U v fun b hb => by
      rw [hEvEqApp A a b hA ha hb]
  have hSyn3 := gSpineSyn_of_isGType H bud env U v M
    (hEv3.symm ▸ isGType_of_mem_gSortCar H bud env U v hB3 (hF3M hAM ha hm)) hSp3
  rw [hEv3, gSyn_gPi] at hSyn3
  have hRA3 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ l) hcl hBlS hSlM hA hcc3 hRA2
  have hSA3 : decKSet H (gSyn H A) Δ3 (eA2.liftN pre3.length 0) := by
    rwa [gEffRel_gSort H bud env U v hwl hBl hAM] at hRA3
  have hRa3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM ha hcc3 hRa
  let eA3 := eA2.liftN pre3.length 0
  let ea3 := ea.liftN pre3.length 0
  obtain ⟨hSmotM, hAppM, hSmotSyn, hAppSyn⟩ :=
    gEq_mot_aux H bud env U v hcl hvPos hE hwu hwl hBuS hBlS hokEq hAM ha
  have heATy3 : HasTypeB InBound bud env U v Δ3 eA3 (.sort l) :=
    (gSyn_tyEqGen_of_mem H bud env U v hAM hSA3 hSA3).to_isDefEqB hwl hBlS
  have heaTy3 : HasTypeB InBound bud env U v Δ3 ea3 eA3 :=
    gEffRel_hasType_of_mem H bud env U v hBl hAM ha hRa3 hSA3
  have hemTy3 := gEffRel_hasType_of_mem H bud env U v hBmot hSmotM hm hRm (hSmotSyn hSA3 hRa3)
  have hApp3 := IsDefEqB.appDF (by
    have h0 := IsDefEqB.appDF (hC0E Δ3) heATy3
    simp [VExpr.inst, VExpr.liftN_zero] at h0
    have h1 := IsDefEqB.appDF h0 heaTy3; simp [VExpr.inst, hL, VExpr.liftN_zero] at h1; exact h1)
    (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hemTy3)
  have hMem3 := gApp_mem_gPi H bud env U v hcl hvPos (u := .imax l (.imax .zero (.succ u)))
    (w := .imax u (.imax l (.imax .zero u))) ⟨hwl, ⟨trivial, hwu⟩⟩ ⟨hwu, ⟨hwl, ⟨trivial, hwu⟩⟩⟩
    hBmot hB3 hSmotM (fun _ hm' => hF3M hAM ha hm') hMem2 hm
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := u) (w := .imax l (.imax .zero u)) hwu
    ⟨hwl, ⟨trivial, hwu⟩⟩ hBu hBl0u (hAppM hm ha (hReflM hAM ha)) (fun _ _ => hF4M hAM ha hm) hMem3
    ⟨_, hSyn3, by
      simpa [HasTypeB, eA3, eA2, ea3, VExpr.apps, List.foldl_cons, List.foldl_nil, vExprInstSub,
        VExpr.inst, hL, VExpr.liftN, VExpr.liftN_zero, List.map_cons, List.map_nil] using hApp3⟩
    fun pre4 Δ4 minor emin hcc4 hmin hRmin => ?_
  have hEvMin : gEval H bud env U v M [mot, a, A]
      (.app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [l]) [.bvar 2, .bvar 1])) =
      gApp H (gApp H mot a) H.empty := by
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMRefl,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [hEvReflApp A a hA ha]
  have hSp4 := hSp3.2.2 pre4 Δ4 minor emin hcc4 (hEvMin.symm ▸ hmin) (hEvMin.symm ▸ hRmin)
  have hEv4 : gEval H bud env U v M [minor, mot, a, A]
      (.forallE (.bvar 3)
        (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 0])
          (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))) = F4 A a mot := by
    simp only [F4, F5, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMEq,
      List.getD_cons_zero, List.getD_cons_succ]
    exact gPi_congr H bud env U v fun b hb => by rw [hEvEqApp A a b hA ha hb]
  have hSyn4 := gSpineSyn_of_isGType H bud env U v M
    (hEv4.symm ▸ isGType_of_mem_gSortCar H bud env U v hBl0u (hF4M hAM ha hm)) hSp4
  rw [hEv4, gSyn_gPi] at hSyn4
  have hRA4 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ l) hcl hBlS hSlM hA hcc4 hRA3
  have hSA4 : decKSet H (gSyn H A) Δ4 (eA3.liftN pre4.length 0) := by
    rwa [gEffRel_gSort H bud env U v hwl hBl hAM] at hRA4
  have hRa4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM ha hcc4 hRa3
  have hRm4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBmot hSmotM hm hcc4 hRm
  let eA4 := eA3.liftN pre4.length 0
  let ea4 := ea3.liftN pre4.length 0
  let em4 := em.liftN pre4.length 0
  have heATy4 : HasTypeB InBound bud env U v Δ4 eA4 (.sort l) :=
    (gSyn_tyEqGen_of_mem H bud env U v hAM hSA4 hSA4).to_isDefEqB hwl hBlS
  have heaTy4 : HasTypeB InBound bud env U v Δ4 ea4 eA4 :=
    gEffRel_hasType_of_mem H bud env U v hBl hAM ha hRa4 hSA4
  have hemTy4 := gEffRel_hasType_of_mem H bud env U v hBmot hSmotM hm hRm4 (hSmotSyn hSA4 hRa4)
  have hReflRel4 : gEffRel H bud env U v (gEqType H bud env U v l A a a) H.empty Δ4
      (VExpr.apps (.const vNameEqRefl [l]) [eA4, ea4]) := by
    unfold gEqType
    rw [gEffRel_gPropType_iff H bud env U v hcl
      (gEqSynP_isTySyn H bud env U v hcl hE hwl hBlS hokEq hAM ha ha)]
    have hCR : HasTypeB InBound bud env U v Δ4 (.const vNameEqRefl [l]) (eqReflTyK.instL [l]) :=
      .constDF hE.hcRefl rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
        (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
        (by simpa using hokRefl)
    simp only [eqReflTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
      List.map_cons, List.map_nil, List.getD_cons_zero] at hCR
    have h0 := IsDefEqB.appDF hCR heATy4; simp [VExpr.inst, VExpr.liftN_zero] at h0
    have h1 := IsDefEqB.appDF h0 heaTy4
    exact ⟨_, gEqSynP_self H bud env U v hE hwl hBlS hokEq hAM ha ha hSA4 hRa4 hRa4,
      by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst,
        VExpr.inst_liftN, VExpr.liftN_zero] using h1⟩
  have heminTy4 : HasTypeB InBound bud env U v Δ4 emin
      (.app (.app em4 ea4) (VExpr.apps (.const vNameEqRefl [l]) [eA4, ea4])) :=
    gEffRel_hasType_of_mem H bud env U v hBu (hAppM hm ha (hReflM hAM ha)) hmin hRmin
      (hAppSyn hm hRm4 ha hRa4 (hReflM hAM ha) hReflRel4)
  have hApp4 := IsDefEqB.appDF (by
    have h0 := IsDefEqB.appDF (hC0E Δ4) heATy4
    simp [VExpr.inst, VExpr.liftN_zero] at h0
    have h1 := IsDefEqB.appDF h0 heaTy4; simp [VExpr.inst, hL, VExpr.liftN_zero] at h1
    have h2 := IsDefEqB.appDF h1
      (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hemTy4)
    simp [VExpr.inst, hL, VExpr.liftN_zero] at h2; exact h2)
    (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using heminTy4)
  have hMem4 := gApp_mem_gPi H bud env U v hcl hvPos (u := u) (w := .imax l (.imax .zero u)) hwu
    ⟨hwl, ⟨trivial, hwu⟩⟩ hBu hBl0u (hAppM hm ha (hReflM hAM ha)) (fun _ _ => hF4M hAM ha hm)
    hMem3 hmin
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := l) (w := .imax .zero u) hwl ⟨trivial, hwu⟩
    hBl hB0u hAM (fun _ hb => hF5M hAM ha hm hb) hMem4 ⟨_, hSyn4, by
      simpa [HasTypeB, eA4, eA3, eA2, ea4, ea3, em4, VExpr.apps, List.foldl_cons, List.foldl_nil,
        vExprInstSub, VExpr.inst, hL, VExpr.liftN, VExpr.liftN_zero, List.map_cons, List.map_nil]
        using hApp4⟩
    fun pre5 Δ5 b eb hcc5 hb hRb => ?_
  have hSp5 := hSp4.2.2 pre5 Δ5 b eb hcc5 (by simpa [gEval] using hb) (by simpa [gEval] using hRb)
  have hEv5 : gEval H bud env U v M [b, minor, mot, a, A]
      (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 0])
        (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))) = F5 A a mot b := by
    simp only [F5, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMEq,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [hEvEqApp A a b hA ha hb]
  have hSyn5 := gSpineSyn_of_isGType H bud env U v M
    (hEv5.symm ▸ isGType_of_mem_gSortCar H bud env U v hB0u (hF5M hAM ha hm hb)) hSp5
  rw [hEv5, gSyn_gPi] at hSyn5
  have hRA5 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ l) hcl hBlS hSlM hA hcc5 hRA4
  have hSA5 : decKSet H (gSyn H A) Δ5 (eA4.liftN pre5.length 0) := by
    rwa [gEffRel_gSort H bud env U v hwl hBl hAM] at hRA5
  have hRa5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM ha hcc5 hRa4
  have hRm5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBmot hSmotM hm hcc5 hRm4
  have hRmin5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu (hAppM hm ha (hReflM hAM ha))
    hmin hcc5 hRmin
  let eA5 := eA4.liftN pre5.length 0
  let ea5 := ea4.liftN pre5.length 0
  let em5 := em4.liftN pre5.length 0
  let emin5 := emin.liftN pre5.length 0
  have heATy5 : HasTypeB InBound bud env U v Δ5 eA5 (.sort l) :=
    (gSyn_tyEqGen_of_mem H bud env U v hAM hSA5 hSA5).to_isDefEqB hwl hBlS
  have heaTy5 : HasTypeB InBound bud env U v Δ5 ea5 eA5 :=
    gEffRel_hasType_of_mem H bud env U v hBl hAM ha hRa5 hSA5
  have hemTy5 := gEffRel_hasType_of_mem H bud env U v hBmot hSmotM hm hRm5 (hSmotSyn hSA5 hRa5)
  have hReflRel5 : gEffRel H bud env U v (gEqType H bud env U v l A a a) H.empty Δ5
      (VExpr.apps (.const vNameEqRefl [l]) [eA5, ea5]) := by
    simpa [eA5, ea5, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      gEffRel_weaken_ctxConv_aux H bud env U v (l := .zero) hcl H.inBound_zero
        (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBlS hokEq hAM ha ha).2
        (hReflM hAM ha) hcc5 hReflRel4
  have heminTy5 : HasTypeB InBound bud env U v Δ5 emin5
      (.app (.app em5 ea5) (VExpr.apps (.const vNameEqRefl [l]) [eA5, ea5])) :=
    gEffRel_hasType_of_mem H bud env U v hBu (hAppM hm ha (hReflM hAM ha)) hmin hRmin5
      (hAppSyn hm hRm5 ha hRa5 (hReflM hAM ha) hReflRel5)
  have hebTy5 : HasTypeB InBound bud env U v Δ5 eb eA5 :=
    gEffRel_hasType_of_mem H bud env U v hBl hAM hb hRb hSA5
  have hApp5 := IsDefEqB.appDF (by
    have h0 := IsDefEqB.appDF (hC0E Δ5) heATy5
    simp [VExpr.inst, VExpr.liftN_zero] at h0
    have h1 := IsDefEqB.appDF h0 heaTy5; simp [VExpr.inst, hL, VExpr.liftN_zero] at h1
    have h2 := IsDefEqB.appDF h1
      (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hemTy5)
    simp [VExpr.inst, hL, VExpr.liftN_zero] at h2
    have h3 := IsDefEqB.appDF h2
      (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using heminTy5)
    simp [VExpr.inst, hL, VExpr.liftN_zero] at h3; exact h3) hebTy5
  have hMem5 := gApp_mem_gPi H bud env U v hcl hvPos (u := l) (w := .imax .zero u) hwl
    ⟨trivial, hwu⟩ hBl hB0u hAM (fun _ hb' => hF5M hAM ha hm hb') hMem4 hb
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .zero) (w := u) trivial hwu H.inBound_zero
    hBu (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBlS hokEq hAM ha hb).2
    (fun _ hh => hAppM hm hb hh) hMem5 ⟨_, hSyn5, by
      simpa [HasTypeB, eA5, eA4, eA3, eA2, ea5, ea4, ea3, em5, em4, emin5, VExpr.apps,
        List.foldl_cons, List.foldl_nil, vExprInstSub, VExpr.inst, hL, VExpr.liftN,
        VExpr.liftN_zero, List.map_cons, List.map_nil] using hApp5⟩
    fun pre6 Δ6 h eh hcc6 hh hRh => ?_
  have hApp6 : gApp H (gApp H (gApp H (gApp H (gApp H (gApp H
      (gEqRecVal H bud env U v u l) A) a) mot) minor) b) h =
      @ite _ (b = a) (Classical.propDecidable _) minor
        (gEffRefl H bud env U v (gApp H (gApp H mot b) h)
          (encKSet H (eqRecNeutSyn H bud env U v u l A a mot minor b h))) := by
    unfold gEqRecVal
    rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hm,
      gApp_gLam H bud env U v hmin, gApp_gLam H bud env U v hb, gApp_gLam H bud env U v hh]
  rw [hApp6]
  have hRA6 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ l) hcl hBlS hSlM hA hcc6 hRA5
  have hSA6 : decKSet H (gSyn H A) Δ6 (eA5.liftN pre6.length 0) := by
    rwa [gEffRel_gSort H bud env U v hwl hBl hAM] at hRA6
  have hRa6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM ha hcc6 hRa5
  have hRm6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBmot hSmotM hm hcc6 hRm5
  have hRmin6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu (hAppM hm ha (hReflM hAM ha))
    hmin hcc6 hRmin5
  have hRb6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM hb hcc6 hRb
  let eA6 := eA5.liftN pre6.length 0
  let ea6 := ea5.liftN pre6.length 0
  let em6 := em5.liftN pre6.length 0
  let emin6 := emin5.liftN pre6.length 0
  let eb6 := eb.liftN pre6.length 0
  simpa [eA6, eA5, eA4, eA3, eA2, ea6, ea5, ea4, ea3, em6, em5, em4, emin6, emin5, eb6,
    VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
    gEqRec_step6_rel H bud env U v hcl hvPos hE hwu hwl hBuS hBlS hokEq hokRefl hokRec hokK
      hAM ha hm hmin hb hh hSA6 hRa6 hRm6 hRmin6 hRb6 hRh

/-! ## 3. Glued `eqIotaDfK` & `eqKDfK` `GDefEqOkAt` -/

theorem gEq_iota_defeq_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) (hE : GEqEnv env) {u l : VLevel} (hwu : u.WF U) (hwl : l.WF U)
    (hBuS : InBound (u.eval v + 1)) (hBlS : InBound (l.eval v + 1))
    (hokEq : bud.okConst vNameEq [l.eval v]) (hokRefl : bud.okConst vNameEqRefl [l.eval v])
    (hokIota : bud.okDefEq eqIotaDfK [u.eval v, l.eval v])
    (hMEq : M vNameEq [l] = gEqVal H bud env U v l)
    (hMRefl : M vNameEqRefl [l] = gEqReflVal H bud env U v l)
    (hMRec : M vNameEq.mkRec [u, l] = gEqRecVal H bud env U v u l) :
    GDefEqOkAt H bud env U v M eqIotaDfK [u, l] := by
  have hBu := H.inBound_down (Nat.le_succ _) hBuS
  have hBl := H.inBound_down (Nat.le_succ _) hBlS
  have hB0uS : InBound ((VLevel.imax .zero (.succ u)).eval v) := inBound_imax H H.inBound_zero hBuS
  have hBmot : InBound ((VLevel.imax l (.imax .zero (.succ u))).eval v) := inBound_imax H hBl hB0uS
  have hBuu : InBound ((VLevel.imax u u).eval v) := inBound_imax H hBu hBu
  have hB2 : InBound ((VLevel.imax (.imax l (.imax .zero (.succ u))) (.imax u u)).eval v) :=
    inBound_imax H hBmot hBuu
  have hB1 : InBound ((VLevel.imax l (.imax (.imax l (.imax .zero (.succ u)))
      (.imax u u))).eval v) := inBound_imax H hBl hB2
  have hBtot := inBound_imax H (u := .succ l) hBlS hB1
  let P : VName → List VLevel → Prop := fun c ls => (c = vNameEq ∨ c = vNameEqRefl) ∧ ls = [l]
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨rfl | rfl, rfl⟩
    · rw [hE.hcEq] at hc; injection hc with hci; subst hci
      exact gEq_const_ok H bud env U v hcl hvPos hE hwl hBlS hokEq hMEq
    · rw [hE.hcRefl] at hc; injection hc with hci; subst hci
      exact gEqRefl_const_ok H bud env U v hcl hvPos hE hwl hBlS hokEq hokRefl hMEq hMRefl
  obtain ⟨ht2P, ht3P, _⟩ := gEqRec_pure_teles H bud env U v (M := M) (P := P) hE hwu hwl
    hBuS hBlS hokEq hokRefl ⟨Or.inl rfl, rfl⟩ ⟨Or.inr rfl, rfl⟩
  let t0 := VExpr.sort l
  let t1 := VExpr.bvar 0
  let t2 := VExpr.forallE (.bvar 1)
    (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 2, .bvar 1, .bvar 0]) (.sort u))
  let t3 := VExpr.app (.app (.bvar 0) (.bvar 1))
    (VExpr.apps (.const vNameEqRefl [l]) [.bvar 2, .bvar 1])
  have hResTy : HasTypeBPure H bud env U v M P [t3, t2, t1, t0]
      (.app (.app (.bvar 1) (.bvar 2)) (VExpr.apps (.const vNameEqRefl [l]) [.bvar 3, .bvar 2]))
      (.sort u) := by
    have hCR : HasTypeBPure H bud env U v M P [t3, t2, t1, t0] (.const vNameEqRefl [l])
        (eqReflTyK.instL [l]) :=
      .const hE.hcRefl rfl (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokRefl)
        ⟨Or.inr rfl, rfl⟩
    simp only [eqReflTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
      List.map_cons, List.map_nil, List.getD_cons_zero] at hCR
    have h1 := HasTypeBPure.app hCR (by
      simpa [t0, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := [t3, t2, t1, t0]) (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, VExpr.liftN_zero] at h1
    have hR0 := HasTypeBPure.app h1 (by
      simpa [t1, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := [t3, t2, t1, t0]) (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at hR0
    have hM0 : HasTypeBPure H bud env U v M P [t3, t2, t1, t0] (.bvar 1)
        (.forallE (.bvar 3) (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 0])
          (.sort u))) := by
      simpa [t2, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
        HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M)
          (Pconst := P) (Γ := [t3, t2, t1, t0]) (.succ .zero)
    have hM1 := HasTypeBPure.app hM0 (by
      simpa [t1, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := [t3, t2, t1, t0]) (.succ (.succ .zero)))
    simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN_zero] at hM1
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using HasTypeBPure.app hM1 hR0
  have hTyEq : eqIotaDfK.type.instL [u, l] =
      .forallE t0 (.forallE t1 (.forallE t2 (.forallE t3
        (.app (.app (.bvar 1) (.bvar 2))
          (VExpr.apps (.const vNameEqRefl [l]) [.bvar 3, .bvar 2]))))) := by
    simp [eqIotaDfK, t0, t1, t2, t3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst]
  have hLhsEq : eqIotaDfK.lhs.instL [u, l] =
      .lam t0 (.lam t1 (.lam t2 (.lam t3
        (VExpr.apps (.const vNameEq.mkRec [u, l])
          [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .bvar 2,
           VExpr.apps (.const vNameEqRefl [l]) [.bvar 3, .bvar 2]])))) := by
    simp [eqIotaDfK, t0, t1, t2, t3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst]
  have hRhsEq : eqIotaDfK.rhs.instL [u, l] = .lam t0 (.lam t1 (.lam t2 (.lam t3 (.bvar 0)))) := by
    simp [eqIotaDfK, t0, t1, t2, t3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst]
  have hT3 : HasTypeBPure H bud env U v M P [t2, t1, t0]
      (.forallE t3 (.app (.app (.bvar 1) (.bvar 2))
        (VExpr.apps (.const vNameEqRefl [l]) [.bvar 3, .bvar 2]))) (.sort (.imax u u)) :=
    .forallE (u := u) (w := u) hwu hwu hBu hBu ht3P hResTy
  have hT2 : HasTypeBPure H bud env U v M P [t1, t0]
      (.forallE t2 (.forallE t3 (.app (.app (.bvar 1) (.bvar 2))
        (VExpr.apps (.const vNameEqRefl [l]) [.bvar 3, .bvar 2]))))
      (.sort (.imax (.imax l (.imax .zero (.succ u))) (.imax u u))) :=
    .forallE (u := .imax l (.imax .zero (.succ u))) (w := .imax u u) ⟨hwl, ⟨trivial, hwu⟩⟩
      ⟨hwu, hwu⟩ hBmot hBuu ht2P hT3
  have hT1 : HasTypeBPure H bud env U v M P [t0]
      (.forallE t1 (.forallE t2 (.forallE t3 (.app (.app (.bvar 1) (.bvar 2))
        (VExpr.apps (.const vNameEqRefl [l]) [.bvar 3, .bvar 2])))))
      (.sort (.imax l (.imax (.imax l (.imax .zero (.succ u))) (.imax u u)))) :=
    .forallE (u := l) (w := .imax (.imax l (.imax .zero (.succ u))) (.imax u u)) hwl
      ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, hwu⟩⟩ hBl hB2 (.bvar .zero) hT2
  let uTot : VLevel :=
    .imax (.succ l) (.imax l (.imax (.imax l (.imax .zero (.succ u))) (.imax u u)))
  have hTyP : HasTypeBPure H bud env U v M P [] (eqIotaDfK.type.instL [u, l]) (.sort uTot) := by
    rw [hTyEq]
    exact .forallE (u := .succ l)
      (w := .imax l (.imax (.imax l (.imax .zero (.succ u))) (.imax u u))) hwl
      ⟨hwl, ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, hwu⟩⟩⟩ hBlS hB1 (.sort hwl hBlS) hT1
  have hRhsP : HasTypeBPure H bud env U v M P [] (eqIotaDfK.rhs.instL [u, l])
      (eqIotaDfK.type.instL [u, l]) := by
    rw [hRhsEq, hTyEq]
    exact .lam (u := .succ l)
      (w := .imax l (.imax (.imax l (.imax .zero (.succ u))) (.imax u u))) hwl
      ⟨hwl, ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, hwu⟩⟩⟩ hBlS hB1 (.sort hwl hBlS) hT1
      (.lam (u := l) (w := .imax (.imax l (.imax .zero (.succ u))) (.imax u u)) hwl
        ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, hwu⟩⟩ hBl hB2 (.bvar .zero) hT2
        (.lam (u := .imax l (.imax .zero (.succ u))) (w := .imax u u) ⟨hwl, ⟨trivial, hwu⟩⟩
          ⟨hwu, hwu⟩ hBmot hBuu ht2P hT3
          (.lam (u := u) (w := u) hwu hwu hBu hBu ht3P hResTy (by
            simpa [t3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
              HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M)
                (Pconst := P) (Γ := [t3, t2, t1, t0]) .zero))))
  have hCarSl := gEffCar_gSort H bud env U v hwl hBl
  have hEvEq : gEval H bud env U v M [] (eqIotaDfK.lhs.instL [u, l]) =
      gEval H bud env U v M [] (eqIotaDfK.rhs.instL [u, l]) := by
    rw [hLhsEq, hRhsEq]
    simp only [t0, t1, t2, t3, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMEq, hMRefl,
      hMRec, List.getD_cons_zero, List.getD_cons_succ]
    refine gLam_congr H bud env U v fun A hA => gLam_congr H bud env U v fun a ha => ?_
    have hSmotEq : (gPi H bud env U v A fun b => gPi H bud env U v
        (gApp H (gApp H (gApp H (gEqVal H bud env U v l) A) a) b) fun _ => gSort H bud env U v u) =
        gPi H bud env U v A fun b => gPi H bud env U v (gEqType H bud env U v l A a b) fun _ =>
          gSort H bud env U v u :=
      gPi_congr H bud env U v fun b hb => by
        unfold gEqVal
        rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hb]
    have hRefl0 : gApp H (gApp H (gEqReflVal H bud env U v l) A) a = H.empty := by
      unfold gEqReflVal; rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha]
    refine gLam_congr H bud env U v fun mot hm => gLam_congr H bud env U v fun minor hmin => ?_
    have hReflMem : H.mem H.empty (gEffCar H bud env U v (gEqType H bud env U v l A a a)) := by
      unfold gEqType
      rw [gEffCar_gPropType H bud env U v hcl
        (gEqSynP_isTySyn H bud env U v hcl hE hwl hBlS hokEq (hCarSl ▸ hA) ha ha)]
      exact H.mem_singleton.mpr rfl
    rw [hRefl0]
    unfold gEqRecVal
    rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha,
      gApp_gLam H bud env U v (hSmotEq ▸ hm), gApp_gLam H bud env U v (hRefl0 ▸ hmin),
      gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hReflMem, ite_eq_left rfl]
  exact gDefEq_ok_of_lam_rhs_pure H bud env U v hcl hvPos hOk hE.hdIota rfl
    (fun _ h => by simp at h; rcases h with rfl | rfl; exact hwu; exact hwl)
    (by simpa using hokIota) hLhsEq hRhsEq (uT := uTot)
    ⟨hwl, ⟨hwl, ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, hwu⟩⟩⟩⟩ hBtot hTyP hRhsP hEvEq

theorem gEq_k_defeq_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) (hE : GEqEnv env) {u l : VLevel} (hwu : u.WF U) (hwl : l.WF U)
    (hBuS : InBound (u.eval v + 1)) (hBlS : InBound (l.eval v + 1))
    (hokEq : bud.okConst vNameEq [l.eval v]) (hokRefl : bud.okConst vNameEqRefl [l.eval v])
    (hokRec : bud.okConst vNameEq.mkRec [u.eval v, l.eval v])
    (hokK : bud.okDefEq eqKDfK [u.eval v, l.eval v])
    (hMEq : M vNameEq [l] = gEqVal H bud env U v l)
    (hMRefl : M vNameEqRefl [l] = gEqReflVal H bud env U v l)
    (hMRec : M vNameEq.mkRec [u, l] = gEqRecVal H bud env U v u l) :
    GDefEqOkAt H bud env U v M eqKDfK [u, l] := by
  have hBu := H.inBound_down (Nat.le_succ _) hBuS
  have hBl := H.inBound_down (Nat.le_succ _) hBlS
  have hB0uS : InBound ((VLevel.imax .zero (.succ u)).eval v) := inBound_imax H H.inBound_zero hBuS
  have hBmot : InBound ((VLevel.imax l (.imax .zero (.succ u))).eval v) := inBound_imax H hBl hB0uS
  have hB0u : InBound ((VLevel.imax .zero u).eval v) := inBound_imax H H.inBound_zero hBu
  have hB3 : InBound ((VLevel.imax u (.imax .zero u)).eval v) := inBound_imax H hBu hB0u
  have hB2 : InBound ((VLevel.imax (.imax l (.imax .zero (.succ u)))
      (.imax u (.imax .zero u))).eval v) := inBound_imax H hBmot hB3
  have hB1 : InBound ((VLevel.imax l (.imax (.imax l (.imax .zero (.succ u)))
      (.imax u (.imax .zero u)))).eval v) := inBound_imax H hBl hB2
  have hBtot := inBound_imax H (u := .succ l) hBlS hB1
  let P : VName → List VLevel → Prop := fun c ls =>
    ((c = vNameEq ∨ c = vNameEqRefl) ∧ ls = [l]) ∨ (c = vNameEq.mkRec ∧ ls = [u, l])
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ (⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [hE.hcEq] at hc; injection hc with hci; subst hci
      exact gEq_const_ok H bud env U v hcl hvPos hE hwl hBlS hokEq hMEq
    · rw [hE.hcRefl] at hc; injection hc with hci; subst hci
      exact gEqRefl_const_ok H bud env U v hcl hvPos hE hwl hBlS hokEq hokRefl hMEq hMRefl
    · rw [hE.hcRec] at hc; injection hc with hci; subst hci
      exact gEqRec_const_ok H bud env U v hcl hvPos hE hwu hwl hBuS hBlS hokEq hokRefl hokRec
        hokK hMEq hMRefl hMRec
  obtain ⟨ht2P, ht3P, _⟩ := gEqRec_pure_teles H bud env U v (M := M) (P := P) hE hwu hwl
    hBuS hBlS hokEq hokRefl (Or.inl ⟨Or.inl rfl, rfl⟩) (Or.inl ⟨Or.inr rfl, rfl⟩)
  let t0 := VExpr.sort l
  let t1 := VExpr.bvar 0
  let t2 := VExpr.forallE (.bvar 1)
    (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 2, .bvar 1, .bvar 0]) (.sort u))
  let t3 := VExpr.app (.app (.bvar 0) (.bvar 1))
    (VExpr.apps (.const vNameEqRefl [l]) [.bvar 2, .bvar 1])
  let t4 := VExpr.apps (.const vNameEq [l]) [.bvar 3, .bvar 2, .bvar 2]
  have ht4P : HasTypeBPure H bud env U v M P [t3, t2, t1, t0] t4 (.sort .zero) := by
    have h0 : HasTypeBPure H bud env U v M P [t3, t2, t1, t0] (.const vNameEq [l])
        (eqIndTyK.instL [l]) :=
      .const hE.hcEq rfl (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokEq)
        (Or.inl ⟨Or.inl rfl, rfl⟩)
    simp only [eqIndTyK, VExpr.instL, VLevel.inst, List.getD_cons_zero] at h0
    have h1 := HasTypeBPure.app h0 (by
      simpa [t0, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := [t3, t2, t1, t0]) (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, VExpr.liftN_zero] at h1
    have h2 := HasTypeBPure.app h1 (by
      simpa [t1, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := [t3, t2, t1, t0]) (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at h2
    have h3 := HasTypeBPure.app h2 (by
      simpa [t1, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := [t3, t2, t1, t0]) (.succ (.succ .zero)))
    simpa [t4, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h3
  let Γ5 := [t4, t3, t2, t1, t0]
  have hb4 : HasTypeBPure H bud env U v M P Γ5 (.bvar 4) (.sort l) := by
    simpa [Γ5, t0, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
      (U := U) (v := v) (M := M) (Pconst := P) (Γ := Γ5) (.succ (.succ (.succ (.succ .zero))))
  have hb3 : HasTypeBPure H bud env U v M P Γ5 (.bvar 3) (.bvar 4) := by
    simpa [Γ5, t1, VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env)
      (U := U) (v := v) (M := M) (Pconst := P) (Γ := Γ5) (.succ (.succ (.succ .zero)))
  have hb2 : HasTypeBPure H bud env U v M P Γ5 (.bvar 2)
      (.forallE (.bvar 4) (.forallE (VExpr.apps (.const vNameEq [l]) [.bvar 5, .bvar 4, .bvar 0])
        (.sort u))) := by
    simpa [Γ5, t2, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := Γ5) (.succ (.succ .zero))
  have hb1 : HasTypeBPure H bud env U v M P Γ5 (.bvar 1)
      (.app (.app (.bvar 2) (.bvar 3))
        (VExpr.apps (.const vNameEqRefl [l]) [.bvar 4, .bvar 3])) := by
    simpa [Γ5, t3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := Γ5) (.succ .zero)
  have hb0 : HasTypeBPure H bud env U v M P Γ5 (.bvar 0)
      (VExpr.apps (.const vNameEq [l]) [.bvar 4, .bvar 3, .bvar 3]) := by
    simpa [Γ5, t4, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U) (v := v) (M := M) (Pconst := P)
        (Γ := Γ5) .zero
  have hResTy : HasTypeBPure H bud env U v M P Γ5 (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0))
      (.sort u) := by
    have h1 := HasTypeBPure.app hb2 hb3
    simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN] at h1
    simpa [VExpr.inst] using HasTypeBPure.app h1
      (by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using hb0)
  have hLhsBody : HasTypeBPure H bud env U v M P Γ5
      (VExpr.apps (.const vNameEq.mkRec [u, l])
        [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0])
      (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)) := by
    have h0 : HasTypeBPure H bud env U v M P Γ5 (.const vNameEq.mkRec [u, l])
        (eqRecTyK.instL [u, l]) :=
      .const hE.hcRec rfl
        (fun _ h => by simp at h; rcases h with rfl | rfl; exact hwu; exact hwl)
        (by simpa using hokRec) (Or.inr ⟨rfl, rfl⟩)
    simp only [eqRecTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
      List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at h0
    have h1 := HasTypeBPure.app h0 hb4; simp [VExpr.inst, VExpr.liftN] at h1
    have h2 := HasTypeBPure.app h1 hb3; simp [VExpr.inst, VExpr.liftN] at h2
    have h3 := HasTypeBPure.app h2
      (by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using hb2)
    simp [VExpr.inst, VExpr.liftN] at h3
    have h4 := HasTypeBPure.app h3
      (by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using hb1)
    simp [VExpr.inst] at h4
    have h5 := HasTypeBPure.app h4 hb3; simp [VExpr.inst, VExpr.liftN] at h5
    have h6 := HasTypeBPure.app h5
      (by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using hb0)
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN] using h6
  have hTyEq : eqKDfK.type.instL [u, l] =
      .forallE t0 (.forallE t1 (.forallE t2 (.forallE t3 (.forallE t4
        (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)))))) := by
    simp [eqKDfK, t0, t1, t2, t3, t4, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst]
  have hLhsEq : eqKDfK.lhs.instL [u, l] =
      .lam t0 (.lam t1 (.lam t2 (.lam t3 (.lam t4
        (VExpr.apps (.const vNameEq.mkRec [u, l])
          [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0]))))) := by
    simp [eqKDfK, t0, t1, t2, t3, t4, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst]
  have hRhsEq : eqKDfK.rhs.instL [u, l] =
      .lam t0 (.lam t1 (.lam t2 (.lam t3 (.lam t4 (.bvar 1))))) := by
    simp [eqKDfK, t0, t1, t2, t3, t4, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst]
  have hT4 : HasTypeBPure H bud env U v M P [t3, t2, t1, t0]
      (.forallE t4 (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0))) (.sort (.imax .zero u)) :=
    .forallE (u := .zero) (w := u) trivial hwu H.inBound_zero hBu ht4P hResTy
  have hT3 : HasTypeBPure H bud env U v M P [t2, t1, t0]
      (.forallE t3 (.forallE t4 (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0))))
      (.sort (.imax u (.imax .zero u))) :=
    .forallE (u := u) (w := .imax .zero u) hwu ⟨trivial, hwu⟩ hBu hB0u ht3P hT4
  have hT2 : HasTypeBPure H bud env U v M P [t1, t0]
      (.forallE t2 (.forallE t3 (.forallE t4 (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)))))
      (.sort (.imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax .zero u)))) :=
    .forallE (u := .imax l (.imax .zero (.succ u))) (w := .imax u (.imax .zero u))
      ⟨hwl, ⟨trivial, hwu⟩⟩ ⟨hwu, ⟨trivial, hwu⟩⟩ hBmot hB3 ht2P hT3
  have hT1 : HasTypeBPure H bud env U v M P [t0]
      (.forallE t1 (.forallE t2 (.forallE t3 (.forallE t4
        (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0))))))
      (.sort (.imax l (.imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax .zero u))))) :=
    .forallE (u := l) (w := .imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax .zero u)))
      hwl ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨trivial, hwu⟩⟩⟩ hBl hB2 (.bvar .zero) hT2
  let uTot : VLevel := .imax (.succ l) (.imax l (.imax (.imax l (.imax .zero (.succ u)))
    (.imax u (.imax .zero u))))
  have hTyP : HasTypeBPure H bud env U v M P [] (eqKDfK.type.instL [u, l]) (.sort uTot) := by
    rw [hTyEq]
    exact .forallE (u := .succ l) (w := .imax l (.imax (.imax l (.imax .zero (.succ u)))
        (.imax u (.imax .zero u)))) hwl
      ⟨hwl, ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨trivial, hwu⟩⟩⟩⟩ hBlS hB1 (.sort hwl hBlS) hT1
  have hLhsP : HasTypeBPure H bud env U v M P [] (eqKDfK.lhs.instL [u, l])
      (eqKDfK.type.instL [u, l]) := by
    rw [hLhsEq, hTyEq]
    exact .lam (u := .succ l) (w := .imax l (.imax (.imax l (.imax .zero (.succ u)))
        (.imax u (.imax .zero u)))) hwl
      ⟨hwl, ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨trivial, hwu⟩⟩⟩⟩ hBlS hB1 (.sort hwl hBlS) hT1
      (.lam (u := l) (w := .imax (.imax l (.imax .zero (.succ u))) (.imax u (.imax .zero u)))
        hwl ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨trivial, hwu⟩⟩⟩ hBl hB2 (.bvar .zero) hT2
        (.lam (u := .imax l (.imax .zero (.succ u))) (w := .imax u (.imax .zero u))
          ⟨hwl, ⟨trivial, hwu⟩⟩ ⟨hwu, ⟨trivial, hwu⟩⟩ hBmot hB3 ht2P hT3
          (.lam (u := u) (w := .imax .zero u) hwu ⟨trivial, hwu⟩ hBu hB0u ht3P hT4
            (.lam (u := .zero) (w := u) trivial hwu H.inBound_zero hBu ht4P hResTy hLhsBody))))
  have hEvEq : gEval H bud env U v M [] (eqKDfK.lhs.instL [u, l]) =
      gEval H bud env U v M [] (eqKDfK.rhs.instL [u, l]) := by
    rw [hLhsEq, hRhsEq]
    simp only [t0, t1, t2, t3, t4, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMEq,
      hMRefl, hMRec, List.getD_cons_zero, List.getD_cons_succ]
    refine gLam_congr H bud env U v fun A hA => gLam_congr H bud env U v fun a ha => ?_
    have hSmotEq : (gPi H bud env U v A fun b => gPi H bud env U v
        (gApp H (gApp H (gApp H (gEqVal H bud env U v l) A) a) b) fun _ => gSort H bud env U v u) =
        gPi H bud env U v A fun b => gPi H bud env U v (gEqType H bud env U v l A a b) fun _ =>
          gSort H bud env U v u :=
      gPi_congr H bud env U v fun b hb => by
        unfold gEqVal
        rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hb]
    have hEq0 : gApp H (gApp H (gApp H (gEqVal H bud env U v l) A) a) a =
        gEqType H bud env U v l A a a := by
      unfold gEqVal
      rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha, gApp_gLam H bud env U v ha]
    have hRefl0 : gApp H (gApp H (gEqReflVal H bud env U v l) A) a = H.empty := by
      unfold gEqReflVal; rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha]
    refine gLam_congr H bud env U v fun mot hm => gLam_congr H bud env U v fun minor hmin =>
      gLam_congr H bud env U v fun h hh => ?_
    unfold gEqRecVal
    rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha,
      gApp_gLam H bud env U v (hSmotEq ▸ hm), gApp_gLam H bud env U v (hRefl0 ▸ hmin),
      gApp_gLam H bud env U v ha, gApp_gLam H bud env U v (hEq0 ▸ hh), ite_eq_left rfl]
  exact gDefEq_ok_of_lam_lhs_pure H bud env U v hcl hvPos hOk hE.hdK rfl
    (fun _ h => by simp at h; rcases h with rfl | rfl; exact hwu; exact hwl)
    (by simpa using hokK) hLhsEq hRhsEq (uT := uTot)
    ⟨hwl, ⟨hwl, ⟨⟨hwl, ⟨trivial, hwu⟩⟩, ⟨hwu, ⟨trivial, hwu⟩⟩⟩⟩⟩ hBtot hTyP hLhsP hEvEq

end GEqRecSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 eqK_apply
#assert_std3 gEqRec_const_ok
#assert_std3 gEq_iota_defeq_ok
#assert_std3 gEq_k_defeq_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEqRec
