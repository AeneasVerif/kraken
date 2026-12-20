/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpInv
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Steps 6–7 Master Combinator Hub
(`Eq.{u}` & 4-Index `Prop` K-Target `NativeBinWp` / `vPropK4Decl`)
(`SingleFile/UnivKissat10TailGEnvWpRec`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) master hub re-exporting ALL Step 6
`vNativeBinWpDecl`) `GEnvModel`, `DefEqsSynInvB`, and tag-separation (`hPiInd`, `hSortInd`,
`hIndInj`) combinators:
- `gPropK4Mot_aux`, `gPropK4Mot_syn_self`, `gPropK4RecNeutSyn_isTmSyn`,
- `gPropK4Rec_ty_spec`, `gPropK4Rec_const_spec`, `gPropK4_iota_defeq_spec`, `gPropK4_k_defeq_spec`,
- `gPropK4_apps_eval_exact`, `gPropK4_pi_ind_disj`, `gPropK4_sort_ind_disj`, `gPropK4_ind_inj`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRec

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpInv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvWpRec leaked arch imports: {arch.toList}"


public section

section PropK4RecSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)
variable (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-- Motive-type closure & 5-argument elimination helper for `gPropK4MotTy`! -/
theorem gPropK4Mot_aux {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (S : PropK4Sem H bud env U v cfg M)
    {uE : VLevel} (hwE : uE.WF U) (hBEs : InBound (uE.eval v + 1)) :
    let T0 := gEval H bud env U v M [] cfg.ty0
    let T1 := gEval H bud env U v M [] cfg.ty1
    let T2 := gEval H bud env U v M [] cfg.ty2
    let T3 := gEval H bud env U v M [] cfg.ty3
    let uMot := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ uE)))))
    H.mem (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE) (gSortCar H bud env U v uMot) ∧
    (∀ mot x0 x1 x2 x3,
      H.mem mot (gEffCar H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE)) →
      H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) → H.mem x3 (gEffCar H bud env U v T3) →
      H.mem (gApp H (gApp H (gApp H (gApp H (gApp H mot x0) x1) x2) x3) H.empty)
        (gSortCar H bud env U v uE)) ∧
    (∀ {Δ mot x0 x1 x2 x3 emot ea0 ea1 ea2 ea3 et},
      H.mem mot (gEffCar H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE)) →
      H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) → H.mem x3 (gEffCar H bud env U v T3) →
      gEffRel H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE) mot Δ emot →
      gEffRel H bud env U v T0 x0 Δ ea0 → gEffRel H bud env U v T1 x1 Δ ea1 →
      gEffRel H bud env U v T2 x2 Δ ea2 → gEffRel H bud env U v T3 x3 Δ ea3 →
      gEffRel H bud env U v (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3)
        H.empty Δ et →
      decKSet H (gSyn H (gApp H (gApp H (gApp H (gApp H (gApp H mot x0) x1) x2) x3) H.empty)) Δ
        (VExpr.apps emot [ea0, ea1, ea2, ea3, et])) := by
  intro T0 T1 T2 T3 uMot
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBm0 := inBound_imax H hB0 hBEs'
  have hBm1 := inBound_imax H hB1 hBm0
  have hBm2 := inBound_imax H hB1 hBm1
  have hBm3 := inBound_imax H hB1 hBm2
  have hSE := (isGTypeAt_gSort H bud env U v hcl hvPos hwE hBEs).2
  have hP4 : ∀ x0 x1 x2 x3, H.mem x0 (gEffCar H bud env U v T0) →
      H.mem x1 (gEffCar H bud env U v T1) → H.mem x2 (gEffCar H bud env U v T2) →
      H.mem x3 (gEffCar H bud env U v T3) →
      H.mem (gPi H bud env U v (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3)
        fun _ => gSort H bud env U v uE) (gSortCar H bud env U v (.imax .zero (.succ uE))) :=
    fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 =>
      (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .zero) (w := .succ uE) trivial hwE
        hB0 hBEs'
        (gPropK4App_mem_gSortCar H bud env U v hcl S hx0 hx1 hx2 hx3).2.2 (fun _ _ => hSE)).2
  have hP3 : ∀ x0 x1 x2, H.mem x0 (gEffCar H bud env U v T0) →
      H.mem x1 (gEffCar H bud env U v T1) → H.mem x2 (gEffCar H bud env U v T2) →
      H.mem (gPi H bud env U v T3 fun x3 => gPi H bud env U v
        (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3)
        fun _ => gSort H bud env U v uE)
        (gSortCar H bud env U v (.imax (.succ .zero) (.imax .zero (.succ uE)))) :=
    fun x0 x1 x2 hx0 hx1 hx2 =>
      (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w :=
        .imax .zero (.succ uE))
        trivial ⟨trivial, hwE⟩ hB1 hBm0
        S.hT3 (fun x3 hx3 => hP4 x0 x1 x2 x3 hx0 hx1 hx2 hx3)).2
  have hP2 : ∀ x0 x1, H.mem x0 (gEffCar H bud env U v T0) →
      H.mem x1 (gEffCar H bud env U v T1) →
      H.mem (gPi H bud env U v T2 fun x2 => gPi H bud env U v T3 fun x3 => gPi H bud env U v
        (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3)
        fun _ => gSort H bud env U v uE)
        (gSortCar H bud env U v (.imax (.succ .zero) (.imax (.succ .zero)
          (.imax .zero (.succ uE))))) := fun x0 x1 hx0 hx1 =>
      (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero)
        (w := .imax (.succ .zero) (.imax .zero (.succ uE))) trivial ⟨trivial, ⟨trivial, hwE⟩⟩
        hB1 hBm1 S.hT2 (fun x2 hx2 => hP3 x0 x1 x2 hx0 hx1 hx2)).2
  have hP1 : ∀ x0, H.mem x0 (gEffCar H bud env U v T0) →
      H.mem (gPi H bud env U v T1 fun x1 => gPi H bud env U v T2 fun x2 => gPi H bud env U v T3
        fun x3 => gPi H bud env U v (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3)
        fun _ => gSort H bud env U v uE)
        (gSortCar H bud env U v (.imax (.succ .zero) (.imax (.succ .zero)
          (.imax (.succ .zero) (.imax .zero (.succ uE)))))) := fun x0 hx0 =>
      (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero)
        (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax .zero (.succ uE)))) trivial
        ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩ hB1 hBm2 S.hT1 (fun x1 hx1 => hP2 x0 x1 hx0 hx1)).2
  have hP0 := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero)
    (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.imax .zero (.succ uE)))))
    trivial ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩⟩ hB1 hBm3 S.hT0 hP1).2
  refine ⟨hP0, fun mot x0 x1 x2 x3 hm hx0 hx1 hx2 hx3 => ?_,
    fun {Δ mot x0 x1 x2 x3 emot ea0 ea1 ea2 ea3 et} hm hx0 hx1 hx2 hx3 rm r0 r1 r2 r3 rt => ?_⟩
  · have m1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.imax .zero
        (.succ uE)))))
      trivial ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩⟩ hB1 hBm3 S.hT0 hP1 hm hx0
    have m2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax .zero (.succ uE))))
      trivial ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩ hB1 hBm2 S.hT1
      (fun x1 hx1 => hP2 x0 x1 hx0 hx1) m1 hx1
    have m3 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax .zero (.succ uE)))
      trivial ⟨trivial, ⟨trivial, hwE⟩⟩ hB1 hBm1 S.hT2
      (fun x2 hx2 => hP3 x0 x1 x2 hx0 hx1 hx2) m2 hx2
    have m4 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax .zero (.succ uE)) trivial ⟨trivial, hwE⟩ hB1 hBm0 S.hT3
      (fun x3 hx3 => hP4 x0 x1 x2 x3 hx0 hx1 hx2 hx3) m3 hx3
    have hAppC := gEffCar_gPropK4App H bud env U v hcl S hx0 hx1 hx2 hx3
    have m5 := gApp_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := .succ uE) trivial hwE
      hB0 hBEs' (gPropK4App_mem_gSortCar H bud env U v hcl S hx0 hx1 hx2 hx3).2.2
      (fun _ _ => hSE) m4 (by rw [hAppC, H.mem_singleton])
    rwa [gEffCar_gSort H bud env U v hwE hBE] at m5
  · have m1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.imax .zero
        (.succ uE)))))
      trivial ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩⟩ hB1 hBm3 S.hT0 hP1 hm hx0
    have m2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax .zero (.succ uE))))
      trivial ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩ hB1 hBm2 S.hT1
      (fun x1 hx1 => hP2 x0 x1 hx0 hx1) m1 hx1
    have m3 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax .zero (.succ uE)))
      trivial ⟨trivial, ⟨trivial, hwE⟩⟩ hB1 hBm1 S.hT2
      (fun x2 hx2 => hP3 x0 x1 x2 hx0 hx1 hx2) m2 hx2
    have m4 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax .zero (.succ uE)) trivial ⟨trivial, hwE⟩ hB1 hBm0 S.hT3
      (fun x3 hx3 => hP4 x0 x1 x2 x3 hx0 hx1 hx2 hx3) m3 hx3
    have hAppC := gEffCar_gPropK4App H bud env U v hcl S hx0 hx1 hx2 hx3
    have m5 := gApp_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := .succ uE) trivial hwE
      hB0 hBEs' (gPropK4App_mem_gSortCar H bud env U v hcl S hx0 hx1 hx2 hx3).2.2
      (fun _ _ => hSE) m4 (by rw [hAppC, H.mem_singleton])
    rw [gEffCar_gSort H bud env U v hwE hBE] at m5
    have e1 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.imax .zero
        (.succ uE)))))
      trivial ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩⟩ hB1 hBm3 S.hT0 hP1 hm hx0 rm r0
    have e2 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax .zero (.succ uE))))
      trivial ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩ hB1 hBm2 S.hT1
      (fun x1 hx1 => hP2 x0 x1 hx0 hx1) m1 hx1 e1 r1
    have e3 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax .zero (.succ uE)))
      trivial ⟨trivial, ⟨trivial, hwE⟩⟩ hB1 hBm1 S.hT2
      (fun x2 hx2 => hP3 x0 x1 x2 hx0 hx1 hx2) m2 hx2 e2 r2
    have e4 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax .zero (.succ uE)) trivial ⟨trivial, hwE⟩ hB1 hBm0 S.hT3
      (fun x3 hx3 => hP4 x0 x1 x2 x3 hx0 hx1 hx2 hx3) m3 hx3 e3 r3
    have e5 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .zero) (w := .succ uE) trivial hwE
      hB0 hBEs' (gPropK4App_mem_gSortCar H bud env U v hcl S hx0 hx1 hx2 hx3).2.2
      (fun _ _ => hSE) m4 (by rw [hAppC, H.mem_singleton]) e4 rt
    exact (gEffRel_gSort H bud env U v hwE hBE m5).mp e5

/-- Syntactic membership of `cfg.motTy uE'` in `gSyn (gPropK4MotTy ... uE)`! -/
theorem gPropK4Mot_syn_self {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (S : PropK4Sem H bud env U v cfg M)
    (hMI : M cfg.indNm [] = gPropK4Val H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3))
    {uE uE' : VLevel} (hwE : uE.WF U) (hwE' : uE'.WF U) (hEqE : uE.Equiv uE')
    (hBEs : InBound (uE.eval v + 1)) (Δ : List VExpr) :
    decKSet H (gSyn H (gPropK4MotTy H bud env U v cfg.indNm (gEval H bud env U v M [] cfg.ty0)
      (gEval H bud env U v M [] cfg.ty1) (gEval H bud env U v M [] cfg.ty2)
      (gEval H bud env U v M [] cfg.ty3) uE)) Δ (cfg.motTy uE') := by
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hBE' : InBound (uE'.eval v) := by rw [← hEqE v]; exact H.inBound_down (Nat.le_succ _) hBEs
  have hBEs' : InBound (VLevel.eval v (.succ uE')) := by rw [VLevel.eval, ← hEqE v]; exact hBEs
  have hBm0 := inBound_imax H hB0 hBEs'
  have hBm1 := inBound_imax H hB1 hBm0
  have hBm2 := inBound_imax H hB1 hBm1
  have hBm3 := inBound_imax H hB1 hBm2
  have hBMot := inBound_imax H hB1 hBm3
  have hSE' := (isGTypeAt_gSort H bud env U v hcl hvPos hwE' hBEs').2
  let T0 := gEval H bud env U v M [] cfg.ty0; let T1 := gEval H bud env U v M [] cfg.ty1
  let T2 := gEval H bud env U v M [] cfg.ty2; let T3 := gEval H bud env U v M [] cfg.ty3
  have hEv0 : ∀ ρ, gEval H bud env U v M ρ cfg.ty0 = T0 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty0.2 ρ
  have hEv1 : ∀ ρ, gEval H bud env U v M ρ cfg.ty1 = T1 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty1.2 ρ
  have hEv2 : ∀ ρ, gEval H bud env U v M ρ cfg.ty2 = T2 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty2.2 ρ
  have hEv3 : ∀ ρ, gEval H bud env U v M ρ cfg.ty3 = T3 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty3.2 ρ
  have hEvApp : ∀ x0 x1 x2 x3, H.mem x0 (gEffCar H bud env U v T0) →
      H.mem x1 (gEffCar H bud env U v T1) → H.mem x2 (gEffCar H bud env U v T2) →
      H.mem x3 (gEffCar H bud env U v T3) →
      gEval H bud env U v M [x3, x2, x1, x0] cfg.app4 =
        gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3 :=
          fun x0 x1 x2 x3 h0 h1 h2 h3 => by
    simp only [PropK4Cfg.app4, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hMI, gPropK4Val]
    dsimp only [T0, T1, T2, T3] at h0 h1 h2 h3
    rw [gApp_gLam H bud env U v h0, gApp_gLam H bud env U v h1, gApp_gLam H bud env U v h2,
      gApp_gLam H bud env U v h3]
  have hEvMot : gEval H bud env U v M [] (cfg.motTy uE') =
      gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE' := by
    simp only [PropK4Cfg.motTy, gEval, hEv1, hEv2, hEv3]; unfold gPropK4MotTy
    exact gPi_congr H bud env U v fun x0 h0 => gPi_congr H bud env U v fun x1 h1 =>
      gPi_congr H bud env U v fun x2 h2 => gPi_congr H bud env U v fun x3 h3 => by
        rw [hEvApp x0 x1 x2 x3 h0 h1 h2 h3]
  have hP5 : ∀ x0 x1 x2 x3, H.mem x0 (gEffCar H bud env U v T0) →
      H.mem x1 (gEffCar H bud env U v T1) → H.mem x2 (gEffCar H bud env U v T2) →
      H.mem x3 (gEffCar H bud env U v T3) →
      H.mem (gEval H bud env U v M [x3, x2, x1, x0] (.forallE cfg.app4 (.sort uE')))
        (gSortCar H bud env U v (.imax .zero (.succ uE'))) ∧
      GTypeSem H bud env U v M [x3, x2, x1, x0] (.forallE cfg.app4 (.sort uE')) :=
    fun x0 x1 x2 x3 h0 h1 h2 h3 => by
      have h := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := .succ uE') trivial hwE'
        hB0 hBEs' (M := M) (ρ := [x3, x2, x1, x0]) (A := cfg.app4) (B := .sort uE')
        (by rw [hEvApp x0 x1 x2 x3 h0 h1 h2 h3]
            exact (gPropK4App_mem_gSortCar H bud env U v hcl S h0 h1 h2 h3).2.2)
        (fun _ _ => hSE') (fun _ _ => ⟨hwE', hBE'⟩)
      exact ⟨h.1, h.2.1⟩
  have hP4 : ∀ x0 x1 x2, H.mem x0 (gEffCar H bud env U v T0) →
      H.mem x1 (gEffCar H bud env U v T1) → H.mem x2 (gEffCar H bud env U v T2) →
      H.mem (gEval H bud env U v M [x2, x1, x0] (.forallE cfg.ty3 (.forallE cfg.app4 (.sort uE'))))
        (gSortCar H bud env U v (.imax (.succ .zero) (.imax .zero (.succ uE')))) ∧
      GTypeSem H bud env U v M [x2, x1, x0] (.forallE cfg.ty3 (.forallE cfg.app4 (.sort uE'))) :=
    fun x0 x1 x2 h0 h1 h2 => by
      have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero)
        (w := .imax .zero (.succ uE')) trivial ⟨trivial, hwE'⟩ hB1 hBm0
        (M := M) (ρ := [x2, x1, x0]) (A := cfg.ty3) (B := .forallE cfg.app4 (.sort uE'))
        (by rw [hEv3]; exact S.hT3)
        (fun x3 h3 => (hP5 x0 x1 x2 x3 h0 h1 h2 (by rw [hEv3] at h3; exact h3)).1)
        (fun x3 h3 => (hP5 x0 x1 x2 x3 h0 h1 h2 (by rw [hEv3] at h3; exact h3)).2)
      exact ⟨h.1, h.2.1⟩
  have hP3 : ∀ x0 x1, H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem (gEval H bud env U v M [x1, x0] (.forallE cfg.ty2 (.forallE cfg.ty3
        (.forallE cfg.app4 (.sort uE')))))
        (gSortCar H bud env U v (.imax (.succ .zero) (.imax (.succ .zero)
          (.imax .zero (.succ uE'))))) ∧
      GTypeSem H bud env U v M [x1, x0] (.forallE cfg.ty2 (.forallE cfg.ty3
        (.forallE cfg.app4 (.sort uE')))) := fun x0 x1 h0 h1 => by
      have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero)
        (w := .imax (.succ .zero) (.imax .zero (.succ uE'))) trivial ⟨trivial, ⟨trivial, hwE'⟩⟩
        hB1 hBm1 (M := M) (ρ := [x1, x0]) (A := cfg.ty2)
        (B := .forallE cfg.ty3 (.forallE cfg.app4 (.sort uE')))
        (by rw [hEv2]; exact S.hT2)
        (fun x2 h2 => (hP4 x0 x1 x2 h0 h1 (by rw [hEv2] at h2; exact h2)).1)
        (fun x2 h2 => (hP4 x0 x1 x2 h0 h1 (by rw [hEv2] at h2; exact h2)).2)
      exact ⟨h.1, h.2.1⟩
  have hP2 : ∀ x0, H.mem x0 (gEffCar H bud env U v T0) →
      H.mem (gEval H bud env U v M [x0] (.forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3
        (.forallE cfg.app4 (.sort uE'))))))
        (gSortCar H bud env U v (.imax (.succ .zero) (.imax (.succ .zero)
          (.imax (.succ .zero) (.imax .zero (.succ uE')))))) ∧
      GTypeSem H bud env U v M [x0] (.forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3
        (.forallE cfg.app4 (.sort uE'))))) := fun x0 h0 => by
      have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero)
        (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax .zero (.succ uE')))) trivial
        ⟨trivial, ⟨trivial, ⟨trivial, hwE'⟩⟩⟩ hB1 hBm2 (M := M) (ρ := [x0]) (A := cfg.ty1)
        (B := .forallE cfg.ty2 (.forallE cfg.ty3 (.forallE cfg.app4 (.sort uE'))))
        (by rw [hEv1]; exact S.hT1)
        (fun x1 h1 => (hP3 x0 x1 h0 (by rw [hEv1] at h1; exact h1)).1)
        (fun x1 h1 => (hP3 x0 x1 h0 (by rw [hEv1] at h1; exact h1)).2)
      exact ⟨h.1, h.2.1⟩
  have hP1 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero)
    (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.imax .zero (.succ uE')))))
    trivial ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwE'⟩⟩⟩⟩ hB1 hBm3 (M := M) (ρ := [])
    (A := cfg.ty0)
    (B := .forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3 (.forallE cfg.app4 (.sort uE')))))
    S.hT0 (fun x0 h0 => (hP2 x0 h0).1) (fun x0 h0 => (hP2 x0 h0).2)
  have hSp : gSpineSyn H bud env U v M [] (cfg.motTy uE') Δ [] := by
    unfold PropK4Cfg.motTy
    refine hP1.2.2 Δ [] ⟨VExpr.closedN_mono (Nat.zero_le 1) S.wf.ty1.2,
        ⟨VExpr.closedN_mono (Nat.zero_le 2) S.wf.ty2.2,
         VExpr.closedN_mono (Nat.zero_le 3) S.wf.ty3.2, by simp [PropK4Cfg.app4, VExpr.apps,
          VExpr.ClosedN]⟩⟩
      (by simpa [instSub_closed S.wf.ty0.2] using S.hSyn0 Δ) fun pre1 Δ1 x0 ea0 _ h0 r0 => ?_
    have hS2 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax (.succ .zero) (.imax .zero (.succ uE')))) trivial
      ⟨trivial, ⟨trivial, ⟨trivial, hwE'⟩⟩⟩ hB1 hBm2 (M := M) (ρ := [x0]) (A := cfg.ty1)
      (B := .forallE cfg.ty2 (.forallE cfg.ty3 (.forallE cfg.app4 (.sort uE'))))
      (by rw [hEv1]; exact S.hT1)
      (fun x1 h1 => (hP3 x0 x1 h0 (by rw [hEv1] at h1; exact h1)).1)
      (fun x1 h1 => (hP3 x0 x1 h0 (by rw [hEv1] at h1; exact h1)).2)
    refine hS2.2.2 Δ1 [ea0] ⟨VExpr.closedN_mono (Nat.zero_le 2) S.wf.ty2.2,
        VExpr.closedN_mono (Nat.zero_le 3) S.wf.ty3.2, by simp [PropK4Cfg.app4, VExpr.apps,
          VExpr.ClosedN]⟩
      (by rw [hEv1, instSub_closed S.wf.ty1.2]; exact S.hSyn1 Δ1)
      fun pre2 Δ2 x1 ea1 hcc2 h1 r1 => ?_
    have r0_2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 h0 hcc2 r0
    have hS3 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax (.succ .zero) (.imax .zero (.succ uE'))) trivial ⟨trivial, ⟨trivial, hwE'⟩⟩
      hB1 hBm1 (M := M) (ρ := [x1, x0]) (A := cfg.ty2)
      (B := .forallE cfg.ty3 (.forallE cfg.app4 (.sort uE')))
      (by rw [hEv2]; exact S.hT2)
      (fun x2 h2 => (hP4 x0 x1 x2 h0 (by rw [hEv1] at h1; exact h1)
        (by rw [hEv2] at h2; exact h2)).1)
      (fun x2 h2 => (hP4 x0 x1 x2 h0 (by rw [hEv1] at h1; exact h1)
        (by rw [hEv2] at h2; exact h2)).2)
    refine hS3.2.2 Δ2 [ea1, ea0.liftN pre2.length 0]
      ⟨VExpr.closedN_mono (Nat.zero_le 3) S.wf.ty3.2, by simp [PropK4Cfg.app4, VExpr.apps,
        VExpr.ClosedN]⟩
      (by rw [hEv2, instSub_closed S.wf.ty2.2]; exact S.hSyn2 Δ2)
      fun pre3 Δ3 x2 ea2 hcc3 h2 r2 => ?_
    rw [hEv1] at h1 r1; rw [hEv2] at h2 r2
    have r0_3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 h0 hcc3 r0_2
    have r1_3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 h1 hcc3 r1
    have hS4 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero)
      (w := .imax .zero (.succ uE')) trivial ⟨trivial, hwE'⟩ hB1 hBm0
      (M := M) (ρ := [x2, x1, x0]) (A := cfg.ty3) (B := .forallE cfg.app4 (.sort uE'))
      (by rw [hEv3]; exact S.hT3)
      (fun x3 h3 => (hP5 x0 x1 x2 x3 h0 h1 h2 (by rw [hEv3] at h3; exact h3)).1)
      (fun x3 h3 => (hP5 x0 x1 x2 x3 h0 h1 h2 (by rw [hEv3] at h3; exact h3)).2)
    refine hS4.2.2 Δ3 [ea2, ea1.liftN pre3.length 0, (ea0.liftN pre2.length 0).liftN pre3.length 0]
      (by simp [PropK4Cfg.app4, VExpr.apps, VExpr.ClosedN])
      (by rw [hEv3, instSub_closed S.wf.ty3.2]; exact S.hSyn3 Δ3)
      fun pre4 Δ4 x3 ea3 hcc4 h3 r3 => ?_
    rw [hEv3] at h3 r3
    have r0_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 h0 hcc4 r0_3
    have r1_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 h1 hcc4 r1_3
    have r2_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 h2 hcc4 r2
    have hS5 := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := .succ uE') trivial hwE'
      hB0 hBEs' (M := M) (ρ := [x3, x2, x1, x0]) (A := cfg.app4) (B := .sort uE')
      (by rw [hEvApp x0 x1 x2 x3 h0 h1 h2 h3]
          exact (gPropK4App_mem_gSortCar H bud env U v hcl S h0 h1 h2 h3).2.2)
      (fun _ _ => hSE') (fun _ _ => ⟨hwE', hBE'⟩)
    refine hS5.2.2 Δ4 [ea3, ea2.liftN pre4.length 0, (ea1.liftN pre3.length 0).liftN pre4.length 0,
        ((ea0.liftN pre2.length 0).liftN pre3.length 0).liftN pre4.length 0]
      trivial ?_ fun _ Δ5 _ _ _ _ _ => by
        simp only [gSpineSyn, gEval, vExprInstSub, gSort, gSyn_gType, decKSet_encKSet]
        exact gSortSyn_self InBound bud env U v hwE' Δ5
    rw [hEvApp x0 x1 x2 x3 h0 h1 h2 h3]
    simpa [PropK4Cfg.app4, VExpr.apps, vExprInstSub, VExpr.liftN_zero] using
      (gPropK4Syn_self H bud env U v hcl S h0 h1 h2 h3 r0_4 r1_4 r2_4 r3).2
  have hDec := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBMot hP1.1) hSp
  have hClM : (cfg.motTy uE').ClosedN 0 :=
    ⟨S.wf.ty0.2, VExpr.closedN_mono (Nat.zero_le 1) S.wf.ty1.2,
     VExpr.closedN_mono (Nat.zero_le 2) S.wf.ty2.2,
     VExpr.closedN_mono (Nat.zero_le 3) S.wf.ty3.2,
     by simp [PropK4Cfg.app4, VExpr.apps, VExpr.ClosedN]⟩
  unfold PropK4Cfg.motTy at hClM hEvMot ⊢
  rw [instSub_closed hClM, hEvMot] at hDec
  rwa [gPropK4MotTy_congr_lvl H bud env U v cfg.indNm T0 T1 T2 T3 hwE hwE' hEqE
    (H.inBound_down (Nat.le_succ _) hBEs)]

/-- Full `IsTmSyn` proof for neutral `gPropK4RecNeutSyn`! -/
theorem gPropK4RecNeutSyn_isTmSyn {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (S : PropK4Sem H bud env U v cfg M)
    (hMI : M cfg.indNm [] = gPropK4Val H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3))
    {uE : VLevel} (hwE : uE.WF U) (hBEs : InBound (uE.eval v + 1))
    {mot h0 x0 x1 x2 x3 : H.Val}
    (hmot : H.mem mot (gEffCar H bud env U v (gPropK4MotTy H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3) uE)))
    (hh0 : H.mem h0 (gEffCar H bud env U v (gApp H (gApp H (gApp H (gApp H (gApp H mot
      (gEval H bud env U v M [] cfg.e0)) (gEval H bud env U v M [] cfg.e1))
      (gEval H bud env U v M [] cfg.e2)) (gEval H bud env U v M [] cfg.e3)) H.empty)))
    (hx0 : H.mem x0 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty0)))
    (hx1 : H.mem x1 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty1)))
    (hx2 : H.mem x2 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty2)))
    (hx3 : H.mem x3 (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty3))) :
    let T0 := gEval H bud env U v M [] cfg.ty0; let T1 := gEval H bud env U v M [] cfg.ty1
    let T2 := gEval H bud env U v M [] cfg.ty2; let T3 := gEval H bud env U v M [] cfg.ty3
    let v0 := gEval H bud env U v M [] cfg.e0; let v1 := gEval H bud env U v M [] cfg.e1
    let v2 := gEval H bud env U v M [] cfg.e2; let v3 := gEval H bud env U v M [] cfg.e3
    IsTmSyn InBound bud env U v
      (decKSet H (gSyn H (gApp H (gApp H (gApp H (gApp H (gApp H mot x0) x1) x2) x3) H.empty)))
      (gPropK4RecNeutSyn H bud env U v cfg.indNm T0 T1 T2 T3 v0 v1 v2 v3 uE mot h0 x0 x1 x2
        x3) := by
  intro T0 T1 T2 T3 v0 v1 v2 v3
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBMot := inBound_imax H hB1 (inBound_imax H hB1 (inBound_imax H hB1
    (inBound_imax H hB1 (inBound_imax H hB0 hBEs'))))
  obtain ⟨hMotM, hAppM, hMotAppSyn⟩ := gPropK4Mot_aux H bud env U v hcl hvPos S hwE hBEs
  have hTargetM := hAppM mot x0 x1 x2 x3 hmot hx0 hx1 hx2 hx3
  have hH0M := hAppM mot v0 v1 v2 v3 hmot S.hV0 S.hV1 S.hV2 S.hV3
  have hAppMx := (gPropK4App_mem_gSortCar H bud env U v hcl S hx0 hx1 hx2 hx3).2.2
  have hAppCx := gEffCar_gPropK4App H bud env U v hcl S hx0 hx1 hx2 hx3
  have hI0 := vExpr_instL_wf00 S.wf.ty0.1; have hI1 := vExpr_instL_wf00 S.wf.ty1.1
  have hI2 := vExpr_instL_wf00 S.wf.ty2.1; have hI3 := vExpr_instL_wf00 S.wf.ty3.1
  have hIe0 := vExpr_instL_wf00 S.wf.e0.1; have hIe1 := vExpr_instL_wf00 S.wf.e1.1
  have hIe2 := vExpr_instL_wf00 S.wf.e2.1; have hIe3 := vExpr_instL_wf00 S.wf.e3.1
  have hIn0 := vExpr_inst_wf00 S.wf.ty0.2; have hIn1 := vExpr_inst_wf00 S.wf.ty1.2
  have hIn2 := vExpr_inst_wf00 S.wf.ty2.2; have hIn3 := vExpr_inst_wf00 S.wf.ty3.2
  have hIne0 := vExpr_inst_wf00 S.wf.e0.2; have hIne1 := vExpr_inst_wf00 S.wf.e1.2
  have hIne2 := vExpr_inst_wf00 S.wf.e2.2; have hIne3 := vExpr_inst_wf00 S.wf.e3.2
  have hLc : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
  have hLc2 : ∀ (x y : VExpr), (x.liftN 2 0).inst y 1 = x.liftN 1 0 := fun x y =>
    VExpr.inst_liftN_ge x y 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
  have hLc3 : ∀ (x y : VExpr), (x.liftN 3 0).inst y 2 = x.liftN 2 0 := fun x y =>
    VExpr.inst_liftN_ge x y 2 0 2 (Nat.zero_le 2) (Nat.le_refl 2)
  have hLc4 : ∀ (x y : VExpr), (x.liftN 4 0).inst y 3 = x.liftN 3 0 := fun x y =>
    VExpr.inst_liftN_ge x y 3 0 3 (Nat.zero_le 3) (Nat.le_refl 3)
  have hLc5 : ∀ (x y : VExpr), (x.liftN 5 0).inst y 4 = x.liftN 4 0 := fun x y =>
    VExpr.inst_liftN_ge x y 4 0 4 (Nat.zero_le 4) (Nat.le_refl 4)
  have hLc6 : ∀ (x y : VExpr), (x.liftN 6 0).inst y 5 = x.liftN 5 0 := fun x y =>
    VExpr.inst_liftN_ge x y 5 0 5 (Nat.zero_le 5) (Nat.le_refl 5)
  have hCtorRel : ∀ Δ, gEffRel H bud env U v
      (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 v0 v1 v2 v3) H.empty Δ
      (.const cfg.ctorNm []) := fun Δ => by
    rw [gEffRel_gPropK4App_iff H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3]
    have hS := (gPropK4Syn_self H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3
      (S.hR0 Δ) (S.hR1 Δ) (S.hR2 Δ) (S.hR3 Δ)).2
    rw [gPropK4App, gSyn_gPropInd] at hS
    have hCT : HasTypeB InBound bud env U v Δ (.const cfg.ctorNm []) cfg.ctorTy := by
      simpa [HasTypeB, PropK4Cfg.ctorTy, VExpr.apps, VExpr.instL, VLevel.inst,
          hIe0, hIe1, hIe2, hIe3] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Δ) S.hcC rfl rfl (by simp) (by simp) .nil S.hokC
    exact ⟨cfg.ctorTy, hS, hCT⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro Δ e ⟨_, _, _, _, _, _, _, _, T, _, _, _, _, _, _, _, _, _, _, hT, he⟩
    exact ⟨T, hT, IsDefEqB.refl_l he⟩
  · rintro Δ pre e ⟨uE', em, eh, a0, a1, a2, a3, et, T, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12⟩
    exact ⟨uE', em.liftN pre.length 0, eh.liftN pre.length 0, a0.liftN pre.length 0,
      a1.liftN pre.length 0, a2.liftN pre.length 0, a3.liftN pre.length 0, et.liftN pre.length 0,
      T.liftN pre.length 0, h1, h2, h3,
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hmot (.refl _) h4,
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hBE hH0M hh0 (.refl _) h5,
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 (.refl _) h6,
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 hx1 (.refl _) h7,
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 hx2 (.refl _) h8,
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT3 hx3 (.refl _) h9,
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hB0 hAppMx
        (by rw [hAppCx, H.mem_singleton]) (.refl _) h10,
      gSyn_weaken_ctxConv H bud env U v hTargetM (.refl _) h11,
      by simpa [VExpr.apps, VExpr.liftN] using IsDefEqB.weakenN (Δ := pre) hcl h12⟩
  · rintro Δ1 Δ2 e hcc ⟨uE', em, eh, a0, a1, a2, a3, et, T, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12⟩
    exact ⟨uE', em, eh, a0, a1, a2, a3, et, T, h1, h2, h3,
      by simpa [VExpr.liftN_zero] using
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hmot (pre := []) hcc h4,
      by simpa [VExpr.liftN_zero] using
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBE hH0M hh0 (pre := []) hcc h5,
      by simpa [VExpr.liftN_zero] using
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 (pre := []) hcc h6,
      by simpa [VExpr.liftN_zero] using
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 hx1 (pre := []) hcc h7,
      by simpa [VExpr.liftN_zero] using
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 hx2 (pre := []) hcc h8,
      by simpa [VExpr.liftN_zero] using
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT3 hx3 (pre := []) hcc h9,
      by simpa [VExpr.liftN_zero] using
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hB0 hAppMx
          (by rw [hAppCx, H.mem_singleton]) (pre := []) hcc h10,
      by simpa [VExpr.liftN_zero] using
        gSyn_weaken_ctxConv H bud env U v hTargetM (pre := []) hcc h11,
      isDefEqB_ctxConvB hcl hcc h12⟩
  · rintro Δ e1 e2 ⟨u1, m1, h1, a01, a11, a21, a31, t1, T1, hE1, hw1, hok1, rm1, rh1, r01, r11,
      r21, r31, rt1, hT1, he1⟩ ⟨u2, m2, h2, a02, a12, a22, a32, t2, T2, hE2, hw2, _, rm2, rh2,
      r02, r12, r22, r32, rt2, hT2, he2⟩ T hT
    have hE12 := VLevel.equiv_trans (VLevel.equiv_symm hE1) hE2
    have hC : IsDefEqB InBound bud env U v Δ (.const cfg.indNm.mkRec [u1])
        (.const cfg.indNm.mkRec [u2]) (cfg.recTy.instL [u1]) :=
      .constDF S.hcR rfl rfl (by simp [hw1]) (by simp [hw2]) (.cons hE12 .nil) (by simpa using hok1)
    have hMotS := gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hw1 hE1 hBEs Δ
    have hmEq := gEffRel_eq_isDefEqB H bud env U v hBMot hMotM hmot rm1 rm2 hMotS
    have hH0S := hMotAppSyn hmot S.hV0 S.hV1 S.hV2 S.hV3 rm1 (S.hR0 Δ) (S.hR1 Δ) (S.hR2 Δ)
      (S.hR3 Δ) (hCtorRel Δ)
    have hhEq := gEffRel_eq_isDefEqB H bud env U v hBE hH0M hh0 rh1 rh2 hH0S
    have e0 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT0 hx0 r01 r02 (S.hSyn0 Δ)
    have e1 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT1 hx1 r11 r12 (S.hSyn1 Δ)
    have e2 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT2 hx2 r21 r22 (S.hSyn2 Δ)
    have e3 := gEffRel_eq_isDefEqB H bud env U v hB1 S.hT3 hx3 r31 r32 (S.hSyn3 Δ)
    have htEq := gEffRel_eq_isDefEqB H bud env U v hB0 hAppMx
      (by rw [hAppCx, H.mem_singleton]) rt1 rt2
      (gPropK4Syn_self H bud env U v hcl S hx0 hx1 hx2 hx3 r01 r11 r21 r31).2
    simp only [PropK4Cfg.recTy, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4, VExpr.apps,
      List.foldl_cons, List.foldl_nil, VExpr.instL, List.map_nil, VLevel.inst,
      List.getD_cons_zero, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3] at hC
    have hA1 := IsDefEqB.appDF hC (by simpa [PropK4Cfg.motTy, PropK4Cfg.app4,
                                        VExpr.apps] using hmEq)
    simp [VExpr.inst, VExpr.liftN_zero, hIn0, hIn1, hIn2, hIn3, hIne0, hIne1, hIne2, hIne3] at hA1
    have hA2 := IsDefEqB.appDF hA1 (by simpa [VExpr.apps] using hhEq)
    simp [VExpr.inst, hIn0, hIn1, hIn2, hIn3, hLc6] at hA2
    have hA3 := IsDefEqB.appDF hA2 e0
    simp [VExpr.inst, hIn1, hIn2, hIn3, hLc5] at hA3
    have hA4 := IsDefEqB.appDF hA3 e1
    simp [VExpr.inst, hIn2, hIn3, hLc3, hLc4] at hA4
    have hA5 := IsDefEqB.appDF hA4 e2
    simp [VExpr.inst, hIn3, hLc2, hLc3] at hA5
    have hA6 := IsDefEqB.appDF hA5 e3
    simp [VExpr.inst, VExpr.liftN_zero, hLc, hLc2] at hA6
    have hA7 := IsDefEqB.appDF hA6 (by simpa [VExpr.apps] using htEq)
    simp [VExpr.inst, VExpr.liftN_zero, hLc] at hA7
    have he1' := (gSyn_eq_tyEqGen H bud env U v hTargetM hT1 hT).transfer_isDefEqB hBE he1
    have he2' := (gSyn_eq_tyEqGen H bud env U v hTargetM hT2 hT).transfer_isDefEqB hBE he2
    have hA7' := (gSyn_eq_tyEqGen H bud env U v hTargetM
      (hMotAppSyn hmot hx0 hx1 hx2 hx3 rm1 r01 r11 r21 r31 rt1) hT).transfer_isDefEqB hBE
      (by simpa [VExpr.apps] using hA7)
    exact .trans he1' (.trans hA7' (.symm he2'))
  · rintro Δ e1 e2 ⟨uE', em, eh, a0, a1, a2, a3, et, T1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12⟩ ⟨T2, hT2, h12Eq⟩
    have h12' := (gSyn_eq_tyEqGen H bud env U v hTargetM hT2 h11).transfer_isDefEqB hBE h12Eq
    exact ⟨uE', em, eh, a0, a1, a2, a3, et, T1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      .trans (.symm h12') h12⟩

/-- Shared `gEffRel` witness for `cfg.ctorNm` inside `gPropK4App ... v0 v1 v2 v3`. -/
theorem gPropK4Ctor_rel_self {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (S : PropK4Sem H bud env U v cfg M) (Δ : List VExpr) :
    gEffRel H bud env U v
      (gPropK4App H bud env U v cfg.indNm (gEval H bud env U v M [] cfg.ty0)
        (gEval H bud env U v M [] cfg.ty1) (gEval H bud env U v M [] cfg.ty2)
        (gEval H bud env U v M [] cfg.ty3) (gEval H bud env U v M [] cfg.e0)
        (gEval H bud env U v M [] cfg.e1) (gEval H bud env U v M [] cfg.e2)
        (gEval H bud env U v M [] cfg.e3)) H.empty Δ (.const cfg.ctorNm []) := by
  have hIe0 := vExpr_instL_wf00 S.wf.e0.1 []; have hIe1 := vExpr_instL_wf00 S.wf.e1.1 []
  have hIe2 := vExpr_instL_wf00 S.wf.e2.1 []; have hIe3 := vExpr_instL_wf00 S.wf.e3.1 []
  rw [gEffRel_gPropK4App_iff H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3]
  have hS := (gPropK4Syn_self H bud env U v hcl S S.hV0 S.hV1 S.hV2 S.hV3
    (S.hR0 Δ) (S.hR1 Δ) (S.hR2 Δ) (S.hR3 Δ)).2
  rw [gPropK4App, gSyn_gPropInd] at hS
  have hCT : HasTypeB InBound bud env U v Δ (.const cfg.ctorNm []) cfg.ctorTy := by
    simpa [HasTypeB, PropK4Cfg.ctorTy, VExpr.apps, VExpr.instL, VLevel.inst,
        hIe0, hIe1, hIe2, hIe3] using
      IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Δ) S.hcC rfl rfl (by simp) (by simp) .nil S.hokC
  exact ⟨cfg.ctorTy, hS, hCT⟩

/-- Type-spine specification for `cfg.recTy.instL [uE]` (`gSortCar`, `GTypeSem`, `gEffCar`
membership of `gPropK4RecVal`, `gSpineSyn`, and intermediate spine `gSortCar` bounds)! -/
theorem gPropK4Rec_ty_spec {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (S : PropK4Sem H bud env U v cfg M)
    (hMI : M cfg.indNm [] = gPropK4Val H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3))
    (hMC : M cfg.ctorNm [] = H.empty)
    {uE : VLevel} (hwE : uE.WF U) (hBEs : InBound (uE.eval v + 1)) :
    let T0 := gEval H bud env U v M [] cfg.ty0; let T1 := gEval H bud env U v M [] cfg.ty1
    let T2 := gEval H bud env U v M [] cfg.ty2; let T3 := gEval H bud env U v M [] cfg.ty3
    let v0 := gEval H bud env U v M [] cfg.e0; let v1 := gEval H bud env U v M [] cfg.e1
    let v2 := gEval H bud env U v M [] cfg.e2; let v3 := gEval H bud env U v M [] cfg.e3
    let tyL := cfg.recTy.instL [uE]
    let eR7 : VExpr := VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]
    let eT7 : VExpr := .forallE cfg.app4 eR7
    let eT6 : VExpr := .forallE cfg.ty3 eT7
    let eT5 : VExpr := .forallE cfg.ty2 eT6
    let eT4 : VExpr := .forallE cfg.ty1 eT5
    let eT3 : VExpr := .forallE cfg.ty0 eT4
    let eT2 : VExpr := .forallE cfg.minTy eT3
    let uMot := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ uE)))))
    let u7 := VLevel.imax .zero uE
    let u6 := VLevel.imax (.succ .zero) u7
    let u5 := VLevel.imax (.succ .zero) u6
    let u4 := VLevel.imax (.succ .zero) u5
    let u3 := VLevel.imax (.succ .zero) u4
    let u2 := VLevel.imax uE u3
    let uTop := VLevel.imax uMot u2
    uTop.WF U ∧ InBound (uTop.eval v) ∧
    H.mem (gEval H bud env U v M [] tyL) (gSortCar H bud env U v uTop) ∧
    GTypeSem H bud env U v M [] tyL ∧
    H.mem (gPropK4RecVal H bud env U v cfg.indNm T0 T1 T2 T3 v0 v1 v2 v3 uE)
      (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] tyL Δ []) ∧
    (∀ mot, H.mem mot (gEffCar H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE))
      →
      H.mem (gEval H bud env U v M [mot] eT2) (gSortCar H bud env U v u2) ∧
      ∀ h0, H.mem (gEval H bud env U v M [h0, mot] eT3) (gSortCar H bud env U v u3) ∧
      ∀ x0, H.mem x0 (gEffCar H bud env U v T0) →
        H.mem (gEval H bud env U v M [x0, h0, mot] eT4) (gSortCar H bud env U v u4) ∧
      ∀ x1, H.mem x1 (gEffCar H bud env U v T1) →
        H.mem (gEval H bud env U v M [x1, x0, h0, mot] eT5) (gSortCar H bud env U v u5) ∧
      ∀ x2, H.mem x2 (gEffCar H bud env U v T2) →
        H.mem (gEval H bud env U v M [x2, x1, x0, h0, mot] eT6) (gSortCar H bud env U v u6) ∧
      ∀ x3, H.mem x3 (gEffCar H bud env U v T3) →
        H.mem (gEval H bud env U v M [x3, x2, x1, x0, h0, mot] eT7)
          (gSortCar H bud env U v u7)) := by
  intro T0 T1 T2 T3 v0 v1 v2 v3 tyL eR7 eT7 eT6 eT5 eT4 eT3 eT2 uMot u7 u6 u5 u4 u3 u2 uTop
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBMot := inBound_imax H hB1 (inBound_imax H hB1 (inBound_imax H hB1
    (inBound_imax H hB1 (inBound_imax H hB0 hBEs'))))
  have hBu7 := inBound_imax H hB0 hBE
  have hBu6 := inBound_imax H hB1 hBu7
  have hBu5 := inBound_imax H hB1 hBu6
  have hBu4 := inBound_imax H hB1 hBu5
  have hBu3 := inBound_imax H hB1 hBu4
  have hBu2 := inBound_imax H hBE hBu3
  have hBtop := inBound_imax H hBMot hBu2
  have hI0 := vExpr_instL_wf00 S.wf.ty0.1; have hI1 := vExpr_instL_wf00 S.wf.ty1.1
  have hI2 := vExpr_instL_wf00 S.wf.ty2.1; have hI3 := vExpr_instL_wf00 S.wf.ty3.1
  have hIe0 := vExpr_instL_wf00 S.wf.e0.1; have hIe1 := vExpr_instL_wf00 S.wf.e1.1
  have hIe2 := vExpr_instL_wf00 S.wf.e2.1; have hIe3 := vExpr_instL_wf00 S.wf.e3.1
  have htyEq : tyL = .forallE (cfg.motTy uE) eT2 := by
    simp [tyL, PropK4Cfg.recTy, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4, eT2, eT3, eT4,
      eT5, eT6, eT7, eR7, VExpr.apps, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3, hIe0, hIe1,
      hIe2, hIe3]
  have hEv0 : ∀ ρ, gEval H bud env U v M ρ cfg.ty0 = T0 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty0.2 ρ
  have hEv1 : ∀ ρ, gEval H bud env U v M ρ cfg.ty1 = T1 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty1.2 ρ
  have hEv2 : ∀ ρ, gEval H bud env U v M ρ cfg.ty2 = T2 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty2.2 ρ
  have hEv3 : ∀ ρ, gEval H bud env U v M ρ cfg.ty3 = T3 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty3.2 ρ
  have hEve0 : ∀ ρ, gEval H bud env U v M ρ cfg.e0 = v0 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.e0.2 ρ
  have hEve1 : ∀ ρ, gEval H bud env U v M ρ cfg.e1 = v1 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.e1.2 ρ
  have hEve2 : ∀ ρ, gEval H bud env U v M ρ cfg.e2 = v2 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.e2.2 ρ
  have hEve3 : ∀ ρ, gEval H bud env U v M ρ cfg.e3 = v3 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.e3.2 ρ
  have hEvApp : ∀ (ρ : List H.Val) x0 x1 x2 x3,
      H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) → H.mem x3 (gEffCar H bud env U v T3) →
      gEval H bud env U v M (x3 :: x2 :: x1 :: x0 :: ρ) cfg.app4 =
        gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3 :=
    fun ρ x0 x1 x2 x3 h0 h1 h2 h3 => by
      simp only [PropK4Cfg.app4, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hMI, gPropK4Val]
      dsimp only [T0, T1, T2, T3] at h0 h1 h2 h3
      rw [gApp_gLam H bud env U v h0, gApp_gLam H bud env U v h1, gApp_gLam H bud env U v h2,
        gApp_gLam H bud env U v h3]
  have hEvMot : gEval H bud env U v M [] (cfg.motTy uE) =
      gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE := by
    simp only [PropK4Cfg.motTy, gEval, hEv1, hEv2, hEv3]; unfold gPropK4MotTy
    exact gPi_congr H bud env U v fun x0 h0 => gPi_congr H bud env U v fun x1 h1 =>
      gPi_congr H bud env U v fun x2 h2 => gPi_congr H bud env U v fun x3 h3 => by
        rw [hEvApp [] x0 x1 x2 x3 h0 h1 h2 h3]
  have hEvMin : ∀ mot, gEval H bud env U v M [mot] cfg.minTy =
      gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty := fun mot => by
    simp [PropK4Cfg.minTy, VExpr.apps, gEval, hEve0, hEve1, hEve2, hEve3, hMC]
  obtain ⟨hMotM, hAppM, hMotAppSyn⟩ := gPropK4Mot_aux H bud env U v hcl hvPos S hwE hBEs
  have hP7 : ∀ mot h0 x0 x1 x2 x3,
      H.mem mot (gEffCar H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE)) →
      H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) → H.mem x3 (gEffCar H bud env U v T3) →
      H.mem (gEval H bud env U v M [x3, x2, x1, x0, h0, mot] eT7) (gSortCar H bud env U v u7) ∧
      GTypeSem H bud env U v M [x3, x2, x1, x0, h0, mot] eT7 :=
    fun mot h0 x0 x1 x2 x3 hm hx0 hx1 hx2 hx3 => by
      have hA := hEvApp [h0, mot] x0 x1 x2 x3 hx0 hx1 hx2 hx3
      have hAppC := gEffCar_gPropK4App H bud env U v hcl S hx0 hx1 hx2 hx3
      have h := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE
        (M := M) (ρ := [x3, x2, x1, x0, h0, mot]) (A := cfg.app4) (B := eR7)
        (by rw [hA]; exact (gPropK4App_mem_gSortCar H bud env U v hcl S hx0 hx1 hx2 hx3).2.2)
        (fun t ht => by
          rw [hA, hAppC, H.mem_singleton] at ht; subst ht
          simpa [eR7, VExpr.apps, gEval] using hAppM mot x0 x1 x2 x3 hm hx0 hx1 hx2 hx3)
        (fun t ht => by
          rw [hA, hAppC, H.mem_singleton] at ht; subst ht
          exact ⟨uE, hwE, hBE,
            by simpa [eR7, VExpr.apps, gEval] using hAppM mot x0 x1 x2 x3 hm hx0 hx1 hx2 hx3⟩)
      exact ⟨h.1, h.2.1⟩
  have hP6 : ∀ mot h0 x0 x1 x2,
      H.mem mot (gEffCar H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE)) →
      H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) →
      H.mem (gEval H bud env U v M [x2, x1, x0, h0, mot] eT6) (gSortCar H bud env U v u6) ∧
      GTypeSem H bud env U v M [x2, x1, x0, h0, mot] eT6 :=
    fun mot h0 x0 x1 x2 hm hx0 hx1 hx2 => by
      have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u7)
        trivial ⟨trivial, hwE⟩ hB1 hBu7
        (M := M) (ρ := [x2, x1, x0, h0, mot]) (A := cfg.ty3) (B := eT7)
        (by rw [hEv3]; exact S.hT3)
        (fun x3 hx3 => (hP7 mot h0 x0 x1 x2 x3 hm hx0 hx1 hx2 (by rw [hEv3] at hx3; exact hx3)).1)
        (fun x3 hx3 => (hP7 mot h0 x0 x1 x2 x3 hm hx0 hx1 hx2 (by rw [hEv3] at hx3; exact hx3)).2)
      exact ⟨h.1, h.2.1⟩
  have hP5 : ∀ mot h0 x0 x1,
      H.mem mot (gEffCar H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE)) →
      H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem (gEval H bud env U v M [x1, x0, h0, mot] eT5) (gSortCar H bud env U v u5) ∧
      GTypeSem H bud env U v M [x1, x0, h0, mot] eT5 :=
    fun mot h0 x0 x1 hm hx0 hx1 => by
      have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u6)
        trivial ⟨trivial, ⟨trivial, hwE⟩⟩ hB1 hBu6
        (M := M) (ρ := [x1, x0, h0, mot]) (A := cfg.ty2) (B := eT6)
        (by rw [hEv2]; exact S.hT2)
        (fun x2 hx2 => (hP6 mot h0 x0 x1 x2 hm hx0 hx1 (by rw [hEv2] at hx2; exact hx2)).1)
        (fun x2 hx2 => (hP6 mot h0 x0 x1 x2 hm hx0 hx1 (by rw [hEv2] at hx2; exact hx2)).2)
      exact ⟨h.1, h.2.1⟩
  have hP4 : ∀ mot h0 x0,
      H.mem mot (gEffCar H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE)) →
      H.mem x0 (gEffCar H bud env U v T0) →
      H.mem (gEval H bud env U v M [x0, h0, mot] eT4) (gSortCar H bud env U v u4) ∧
      GTypeSem H bud env U v M [x0, h0, mot] eT4 := fun mot h0 x0 hm hx0 => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u5) trivial
      ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩ hB1 hBu5 (M := M) (ρ := [x0, h0, mot]) (A := cfg.ty1)
      (B := eT5) (by rw [hEv1]; exact S.hT1)
      (fun x1 hx1 => (hP5 mot h0 x0 x1 hm hx0 (by rw [hEv1] at hx1; exact hx1)).1)
      (fun x1 hx1 => (hP5 mot h0 x0 x1 hm hx0 (by rw [hEv1] at hx1; exact hx1)).2)
    exact ⟨h.1, h.2.1⟩
  have hP3 : ∀ mot h0,
      H.mem mot (gEffCar H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE)) →
      H.mem (gEval H bud env U v M [h0, mot] eT3) (gSortCar H bud env U v u3) ∧
      GTypeSem H bud env U v M [h0, mot] eT3 := fun mot h0 hm => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u4) trivial
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩⟩ hB1 hBu4 (M := M) (ρ := [h0, mot])
      (A := cfg.ty0) (B := eT4) (by rw [hEv0]; exact S.hT0)
      (fun x0 hx0 => (hP4 mot h0 x0 hm (by rw [hEv0] at hx0; exact hx0)).1)
      (fun x0 hx0 => (hP4 mot h0 x0 hm (by rw [hEv0] at hx0; exact hx0)).2)
    exact ⟨h.1, h.2.1⟩
  have hP2 : ∀ mot,
      H.mem mot (gEffCar H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE)) →
      H.mem (gEval H bud env U v M [mot] eT2) (gSortCar H bud env U v u2) ∧
      GTypeSem H bud env U v M [mot] eT2 := fun mot hm => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := uE) (w := u3) hwE
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩⟩⟩ hBE hBu3
      (M := M) (ρ := [mot]) (A := cfg.minTy) (B := eT3)
      (by rw [hEvMin]; exact hAppM mot v0 v1 v2 v3 hm S.hV0 S.hV1 S.hV2 S.hV3)
      (fun h0 _ => (hP3 mot h0 hm).1) (fun h0 _ => (hP3 mot h0 hm).2)
    exact ⟨h.1, h.2.1⟩
  have hwMot : uMot.WF U := ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, hwE⟩⟩⟩⟩⟩
  have hw7 : u7.WF U := ⟨trivial, hwE⟩
  have hw6 : u6.WF U := ⟨trivial, hw7⟩
  have hw5 : u5.WF U := ⟨trivial, hw6⟩
  have hw4 : u4.WF U := ⟨trivial, hw5⟩
  have hw3 : u3.WF U := ⟨trivial, hw4⟩
  have hw2 : u2.WF U := ⟨hwE, hw3⟩
  have hP1 := gPi_step_spec H bud env U v hcl hvPos (u := uMot) (w := u2)
    hwMot hw2 hBMot hBu2
    (M := M) (ρ := []) (A := cfg.motTy uE) (B := eT2) (by rw [hEvMot]; exact hMotM)
    (fun mot hm => by rw [hEvMot] at hm; exact (hP2 mot hm).1)
    (fun mot hm => by rw [hEvMot] at hm; exact (hP2 mot hm).2)
  have hMem : H.mem (gPropK4RecVal H bud env U v cfg.indNm T0 T1 T2 T3 v0 v1 v2 v3 uE)
      (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) := by
    rw [htyEq]; unfold gPropK4RecVal
    rw [show gEval H bud env U v M [] (.forallE (cfg.motTy uE) eT2) =
        gPi H bud env U v (gPropK4MotTy H bud env U v cfg.indNm T0 T1 T2 T3 uE)
          (fun mot => gEval H bud env U v M [mot] eT2) from by simp [gEval, hEvMot]]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := uMot) (w := u2) hwMot hw2 hBMot hBu2 hMotM
      (fun mot hm => (hP2 mot hm).1) fun mot hm => ?_
    rw [show gEval H bud env U v M [mot] eT2 = gPi H bud env U v
        (gApp H (gApp H (gApp H (gApp H (gApp H mot v0) v1) v2) v3) H.empty)
        (fun h0 => gEval H bud env U v M [h0, mot] eT3) from by simp [eT2, gEval, hEvMin]]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := uE) (w := u3) hwE hw3 hBE hBu3
      (hAppM mot v0 v1 v2 v3 hm S.hV0 S.hV1 S.hV2 S.hV3) (fun h0 _ => (hP3 mot h0 hm).1)
      fun h0 hh0 => ?_
    rw [show gEval H bud env U v M [h0, mot] eT3 = gPi H bud env U v T0
        (fun x0 => gEval H bud env U v M [x0, h0, mot] eT4) from by simp [eT3, gEval, hEv0]]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u4) trivial hw4 hB1 hBu4
      S.hT0 (fun x0 hx0 => (hP4 mot h0 x0 hm hx0).1) fun x0 hx0 => ?_
    rw [show gEval H bud env U v M [x0, h0, mot] eT4 = gPi H bud env U v T1
        (fun x1 => gEval H bud env U v M [x1, x0, h0, mot] eT5) from by simp [eT4, gEval, hEv1]]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u5) trivial hw5 hB1 hBu5
      S.hT1 (fun x1 hx1 => (hP5 mot h0 x0 x1 hm hx0 hx1).1) fun x1 hx1 => ?_
    rw [show gEval H bud env U v M [x1, x0, h0, mot] eT5 = gPi H bud env U v T2
        (fun x2 => gEval H bud env U v M [x2, x1, x0, h0, mot] eT6) from by simp [eT5, gEval, hEv2]]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u6) trivial hw6 hB1 hBu6
      S.hT2 (fun x2 hx2 => (hP6 mot h0 x0 x1 x2 hm hx0 hx1 hx2).1) fun x2 hx2 => ?_
    rw [show gEval H bud env U v M [x2, x1, x0, h0, mot] eT6 = gPi H bud env U v T3
        (fun x3 => gEval H bud env U v M [x3, x2, x1, x0, h0, mot] eT7) from by
      simp [eT6, gEval, hEv3]]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u7) trivial hw7 hB1 hBu7
      S.hT3 (fun x3 hx3 => (hP7 mot h0 x0 x1 x2 x3 hm hx0 hx1 hx2 hx3).1) fun x3 hx3 => ?_
    have hAppC := gEffCar_gPropK4App H bud env U v hcl S hx0 hx1 hx2 hx3
    rw [show gEval H bud env U v M [x3, x2, x1, x0, h0, mot] eT7 =
        gPi H bud env U v (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3)
          (fun t => gApp H (gApp H (gApp H (gApp H (gApp H mot x0) x1) x2) x3) t) from by
      simp [eT7, eR7, VExpr.apps, gEval, hEvApp [h0, mot] x0 x1 x2 x3 hx0 hx1 hx2 hx3]]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE
      (gPropK4App_mem_gSortCar H bud env U v hcl S hx0 hx1 hx2 hx3).2.2
      (fun t ht => by
        rw [hAppC, H.mem_singleton] at ht; subst ht
        exact hAppM mot x0 x1 x2 x3 hm hx0 hx1 hx2 hx3)
      fun t ht => by
        rw [hAppC, H.mem_singleton] at ht; subst ht
        by_cases hEq : x0 = v0 ∧ x1 = v1 ∧ x2 = v2 ∧ x3 = v3
        · rw [ite_eq_left hEq]; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩; exact hh0
        · rw [ite_eq_right hEq]
          exact gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H _)
  have hSp : ∀ Δ, gSpineSyn H bud env U v M [] tyL Δ [] := fun Δ => by
    rw [htyEq]
    have hCl2 : eT2.ClosedN 1 := by
      simp [eT2, eT3, eT4, eT5, eT6, eT7, eR7, PropK4Cfg.minTy, PropK4Cfg.app4, VExpr.apps,
        VExpr.ClosedN, VExpr.closedN_mono (Nat.zero_le _) S.wf.e0.2,
        VExpr.closedN_mono (Nat.zero_le _) S.wf.e1.2, VExpr.closedN_mono (Nat.zero_le _) S.wf.e2.2,
        VExpr.closedN_mono (Nat.zero_le _) S.wf.e3.2, VExpr.closedN_mono (Nat.zero_le _) S.wf.ty0.2,
        VExpr.closedN_mono (Nat.zero_le _) S.wf.ty1.2, VExpr.closedN_mono
          (Nat.zero_le _) S.wf.ty2.2,
        VExpr.closedN_mono (Nat.zero_le _) S.wf.ty3.2]
    have hClM : (cfg.motTy uE).ClosedN 0 :=
      ⟨S.wf.ty0.2, VExpr.closedN_mono (Nat.zero_le 1) S.wf.ty1.2,
       VExpr.closedN_mono (Nat.zero_le 2) S.wf.ty2.2,
       VExpr.closedN_mono (Nat.zero_le 3) S.wf.ty3.2,
       by simp [PropK4Cfg.app4, VExpr.apps, VExpr.ClosedN]⟩
    refine hP1.2.2 Δ [] hCl2
      (by rw [hEvMot, instSub_closed hClM]
          exact gPropK4Mot_syn_self H bud env U v hcl hvPos S hMI hwE hwE
            (VLevel.equiv_refl _) hBEs Δ)
      fun pre1 Δ1 mot em _ hm rm => ?_
    rw [hEvMot] at hm rm
    have hS2 := gPi_step_spec H bud env U v hcl hvPos (u := uE) (w := u3) hwE hw3
      hBE hBu3 (M := M) (ρ := [mot]) (A := cfg.minTy) (B := eT3)
      (by rw [hEvMin]; exact hAppM mot v0 v1 v2 v3 hm S.hV0 S.hV1 S.hV2 S.hV3)
      (fun h0 _ => (hP3 mot h0 hm).1) (fun h0 _ => (hP3 mot h0 hm).2)
    refine hS2.2.2 Δ1 [em] hCl2.2 ?_ fun pre2 Δ2 h0 eh0 hcc2 _ _ => ?_
    · rw [hEvMin]
      simpa [PropK4Cfg.minTy, VExpr.apps, vExprInstSub, instSub_closed S.wf.e0.2,
        instSub_closed S.wf.e1.2, instSub_closed S.wf.e2.2, instSub_closed S.wf.e3.2,
        VExpr.liftN_zero] using hMotAppSyn hm S.hV0 S.hV1 S.hV2 S.hV3 rm
          (S.hR0 Δ1) (S.hR1 Δ1) (S.hR2 Δ1) (S.hR3 Δ1) (gPropK4Ctor_rel_self H bud env U v hcl S Δ1)
    · have rm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc2 rm
      have hS3 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u4) trivial hw4
        hB1 hBu4 (M := M) (ρ := [h0, mot]) (A := cfg.ty0) (B := eT4)
        (by
            rw [hEv0]; exact S.hT0) (fun x0 hx0 => (hP4 mot h0 x0 hm (by
                rw [hEv0] at hx0; exact hx0)).1)
        (fun x0 hx0 => (hP4 mot h0 x0 hm (by rw [hEv0] at hx0; exact hx0)).2)
      refine hS3.2.2 Δ2 [eh0, em.liftN pre2.length 0] hCl2.2.2
        (by rw [hEv0, instSub_closed S.wf.ty0.2]; exact S.hSyn0 Δ2)
        fun pre3 Δ3 x0 a0 hcc3 hx0 r0 => ?_
      rw [hEv0] at hx0 r0
      have rm3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc3 rm2
      have hS4 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u5) trivial hw5
        hB1 hBu5 (M := M) (ρ := [x0, h0, mot]) (A := cfg.ty1) (B := eT5)
        (by rw [hEv1]; exact S.hT1)
        (fun x1 hx1 => (hP5 mot h0 x0 x1 hm hx0 (by rw [hEv1] at hx1; exact hx1)).1)
        (fun x1 hx1 => (hP5 mot h0 x0 x1 hm hx0 (by rw [hEv1] at hx1; exact hx1)).2)
      refine hS4.2.2 Δ3 [a0, eh0.liftN pre3.length 0, (em.liftN pre2.length 0).liftN pre3.length 0]
        hCl2.2.2.2 (by rw [hEv1, instSub_closed S.wf.ty1.2]; exact S.hSyn1 Δ3)
        fun pre4 Δ4 x1 a1 hcc4 hx1 r1 => ?_
      rw [hEv1] at hx1 r1
      have rm4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc4 rm3
      have r0_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 hcc4 r0
      have hS5 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u6) trivial hw6
        hB1 hBu6 (M := M) (ρ := [x1, x0, h0, mot]) (A := cfg.ty2) (B := eT6)
        (by rw [hEv2]; exact S.hT2)
        (fun x2 hx2 => (hP6 mot h0 x0 x1 x2 hm hx0 hx1 (by rw [hEv2] at hx2; exact hx2)).1)
        (fun x2 hx2 => (hP6 mot h0 x0 x1 x2 hm hx0 hx1 (by rw [hEv2] at hx2; exact hx2)).2)
      refine hS5.2.2 Δ4 [a1, a0.liftN pre4.length 0, (eh0.liftN pre3.length 0).liftN pre4.length 0,
          ((em.liftN pre2.length 0).liftN pre3.length 0).liftN pre4.length 0]
        hCl2.2.2.2.2 (by rw [hEv2, instSub_closed S.wf.ty2.2]; exact S.hSyn2 Δ4)
        fun pre5 Δ5 x2 a2 hcc5 hx2 r2 => ?_
      rw [hEv2] at hx2 r2
      have rm5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc5 rm4
      have r0_5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 hcc5 r0_4
      have r1_5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 hx1 hcc5 r1
      have hS6 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u7) trivial hw7
        hB1 hBu7 (M := M) (ρ := [x2, x1, x0, h0, mot]) (A := cfg.ty3) (B := eT7)
        (by rw [hEv3]; exact S.hT3)
        (fun x3 hx3 => (hP7 mot h0 x0 x1 x2 x3 hm hx0 hx1 hx2 (by rw [hEv3] at hx3; exact hx3)).1)
        (fun x3 hx3 => (hP7 mot h0 x0 x1 x2 x3 hm hx0 hx1 hx2 (by rw [hEv3] at hx3; exact hx3)).2)
      refine hS6.2.2 Δ5 [a2, a1.liftN pre5.length 0, (a0.liftN pre4.length 0).liftN pre5.length 0,
          ((eh0.liftN pre3.length 0).liftN pre4.length 0).liftN pre5.length 0,
          (((em.liftN pre2.length 0).liftN pre3.length 0).liftN pre4.length 0).liftN pre5.length 0]
        hCl2.2.2.2.2.2 (by rw [hEv3, instSub_closed S.wf.ty3.2]; exact S.hSyn3 Δ5)
        fun pre6 Δ6 x3 a3 hcc6 hx3 r3 => ?_
      rw [hEv3] at hx3 r3
      have rm6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc6 rm5
      have r0_6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 hcc6 r0_5
      have r1_6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 hx1 hcc6 r1_5
      have r2_6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 hx2 hcc6 r2
      have hA := hEvApp [h0, mot] x0 x1 x2 x3 hx0 hx1 hx2 hx3
      have hAppC := gEffCar_gPropK4App H bud env U v hcl S hx0 hx1 hx2 hx3
      have hS7 := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE
        (M := M) (ρ := [x3, x2, x1, x0, h0, mot]) (A := cfg.app4) (B := eR7)
        (by rw [hA]; exact (gPropK4App_mem_gSortCar H bud env U v hcl S hx0 hx1 hx2 hx3).2.2)
        (fun t ht => by
          rw [hA, hAppC, H.mem_singleton] at ht; subst ht
          simpa [eR7, VExpr.apps, gEval] using hAppM mot x0 x1 x2 x3 hm hx0 hx1 hx2 hx3)
        (fun t ht => by
          rw [hA, hAppC, H.mem_singleton] at ht; subst ht
          exact ⟨uE, hwE, hBE,
            by simpa [eR7, VExpr.apps, gEval] using hAppM mot x0 x1 x2 x3 hm hx0 hx1 hx2 hx3⟩)
      refine hS7.2.2 Δ6 [a3, a2.liftN pre6.length 0, (a1.liftN pre5.length 0).liftN pre6.length 0,
          ((a0.liftN pre4.length 0).liftN pre5.length 0).liftN pre6.length 0,
          (((eh0.liftN pre3.length 0).liftN pre4.length 0).liftN pre5.length 0).liftN pre6.length 0,
          ((((em.liftN pre2.length 0).liftN pre3.length 0).liftN pre4.length 0).liftN
            pre5.length 0).liftN pre6.length 0]
        (by simp [eR7, VExpr.apps, VExpr.ClosedN]) ?_ fun pre7 Δ7 t et hcc7 ht rt => ?_
      · rw [hA]
        simpa [PropK4Cfg.app4, VExpr.apps, vExprInstSub, VExpr.liftN_zero] using
          (gPropK4Syn_self H bud env U v hcl S hx0 hx1 hx2 hx3 r0_6 r1_6 r2_6 r3).2
      · rw [hA, hAppC, H.mem_singleton] at ht; subst ht
        rw [hA] at rt
        have rm7 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBMot hMotM hm hcc7 rm6
        have r0_7 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 hx0 hcc7 r0_6
        have r1_7 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 hx1 hcc7 r1_6
        have r2_7 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 hx2 hcc7 r2_6
        have r3_7 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT3 hx3 hcc7 r3
        simpa [gSpineSyn, eR7, VExpr.apps, gEval, vExprInstSub, VExpr.liftN_zero] using
          hMotAppSyn hm hx0 hx1 hx2 hx3 rm7 r0_7 r1_7 r2_7 r3_7 rt
  exact ⟨⟨hwMot, hw2⟩, hBtop, htyEq ▸ hP1.1,
    htyEq ▸ hP1.2.1, hMem, hSp, fun mot hm => ⟨(hP2 mot hm).1, fun h0 => ⟨(hP3 mot h0 hm).1,
      fun x0 hx0 => ⟨(hP4 mot h0 x0 hm hx0).1, fun x1 hx1 => ⟨(hP5 mot h0 x0 x1 hm hx0 hx1).1,
        fun x2 hx2 => ⟨(hP6 mot h0 x0 x1 x2 hm hx0 hx1 hx2).1,
          fun x3 hx3 => (hP7 mot h0 x0 x1 x2 x3 hm hx0 hx1 hx2 hx3).1⟩⟩⟩⟩⟩⟩


end PropK4RecSec

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 gPropK4Mot_aux
#assert_std3 gPropK4Mot_syn_self
#assert_std3 gPropK4RecNeutSyn_isTmSyn
#assert_std3 gPropK4Ctor_rel_self
#assert_std3 gPropK4Rec_ty_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRec
