/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitEnv
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Milestone-4 Symbolic Reduction of Non-Constant `m4EvalNativeBinRc` (`UnivM4ArbCircuitEval`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports `#eval` guard, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) universal symbolic 19-rule `IsDefEqCastB`
evaluation theorem `m4_evalRc_reduces_in_env` showing that for **ALL** `(symNat, b0Nat, b1Nat,
workCap)` (with zero unfolding of big `encodeBytes` payloads!), `m4EvalRcApp` reduces inside
`m4ArbEnv` to `trNatLit (m4EvalRcSpec b0Nat b1Nat)` at type `UInt64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitEval

open LeanQbe.T.Examples.LeanKernel
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open Spec.Cert Spec.Model Spec.ModelCastBase Spec.ModelCast Spec.Consistency
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv Spec.CallSafeAdequacy
open Accel.Qbe3WpKernelSound
open SingleFile.UnivTcFullCicBase SingleFile.UnivMetaIndPreserveBase
open SingleFile.UnivMetaIndPreserveStepCore
open SingleFile.UnivMetaIndPreserveWitnessHelpers SingleFile.UnivMetaIndPreserveWitness
open SingleFile.UnivGEnvRecIndNatBase SingleFile.UnivKissatGEnvEnv
open SingleFile.UnivM4ArbCircuitEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivM4ArbCircuitEval leaked arch imports: {arch.toList}"

private theorem m4_inst_closed0 {e a : VExpr} {k : Nat} (hc : e.ClosedN 0) :
    e.inst a k = e :=
  VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) hc)

private theorem m4_liftN_closed0 {e : VExpr} {n k : Nat} (hc : e.ClosedN 0) :
    e.liftN n k = e :=
  VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) hc)

private theorem m4_curIdx_lt : ∀ {I np ni nf nrecs curIdx},
    m4ArbOc I np ni nf nrecs curIdx → curIdx < nf :=
  fun h => m4ArbEnv_wfStd3CastB7.curIdx_lt h

private theorem m4_liftN {bud : VBudget} {U k n : Nat} {v : Nat → Nat}
    {Γ Γ' : List VExpr} {e1 e2 A : VExpr}
    (hl : CtxLift k n Γ Γ')
    (h : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ e1 e2 A) :
    IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ'
      (e1.liftN n k) (e2.liftN n k) (A.liftN n k) :=
  IsDefEqCastB.liftN (oneCtor := m4ArbOc) m4ArbEnv_wfStd3CastB7.closed m4_curIdx_lt hl h

private theorem m4_subst {bud : VBudget} {U k : Nat} {v : Nat → Nat}
    {e0 A0 e1 e2 A : VExpr} {Γ Γ' : List VExpr}
    (hs : CtxSubstCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v e0 A0 k Γ Γ')
    (h : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ e1 e2 A) :
    IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ'
      (e1.inst e0 k) (e2.inst e0 k) (A.inst e0 k) :=
  IsDefEqCastB.subst (oneCtor := m4ArbOc) m4ArbEnv_wfStd3CastB7.closed m4_curIdx_lt hs h

private theorem m4_subst0 {bud : VBudget} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e1 e2 a A B : VExpr}
    (h : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v (A :: Γ) e1 e2 B)
    (ha : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ a A) :
    IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      (e1.inst a 0) (e2.inst a 0) (B.inst a 0) :=
  IsDefEqCastB.subst0 (oneCtor := m4ArbOc) m4ArbEnv_wfStd3CastB7.closed m4_curIdx_lt h ha

private theorem m4_peel1 {bud : VBudget} {U : Nat} {v : Nat → Nat}
    {A B lB rB a : VExpr} {l : VLevel}
    (hBl : l.eval v ≤ 8)
    (hAT : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] A (.sort l))
    (hEx : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.lam A lB) (.lam A rB) (.forallE A B))
    (hLb : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [A] lB B)
    (hRb : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [A] rB B)
    (ha : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] a A) :
    IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (lB.inst a 0) (rB.inst a 0) (B.inst a 0) :=
  .trans (.symm (.beta hBl hAT hLb ha)) (.trans (.appDF hEx ha) (.beta hBl hAT hRb ha))

private theorem m4_piSortC {bud : VBudget} {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    {A1 A2 B1 B2 : VExpr} {l1 l2 lOut : VLevel}
    (h1 : l1.eval v ≤ 8) (h2 : l2.eval v ≤ 8) (hOut : (lOut.succ).eval v ≤ 8)
    (heq : (VLevel.imax l1 l2).Equiv lOut)
    (hA : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ A1 A2 (.sort l1))
    (hB : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v (A1 :: Γ) B1 B2 (.sort l2))
    (hw1 : l1.WF U := by trivial) (hw2 : l2.WF U := by trivial)
    (hwOut : lOut.WF U := by trivial) :
    IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      (.forallE A1 B1) (.forallE A2 B2) (.sort lOut) :=
  have hSOut : ((VLevel.succ (.imax l1 l2)).eval v) ≤ 8 := by
    have hEqV := heq v; simp only [VLevel.eval] at hEqV hOut ⊢; omega
  have hSort : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      (.sort (.imax l1 l2)) (.sort lOut) (.sort (.succ (.imax l1 l2))) :=
    .sortDF ⟨hw1, hw2⟩ hwOut heq hSOut
  .defeq hSOut hSort (.forallEDF h1 h2 hA hB)

private theorem m4_iota_ba_eval {bud : VBudget} (hBL : m4ArbBud.LE bud)
    {U : Nat} {v : Nat → Nat} {x : VExpr}
    (hx : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] x (.const m4NameBinNat [])) :
    IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (m4ExprBaVal (.app (.const m4NameBinBAMk []) x)) x (.const m4NameBinNat []) := by
  have hE3 := m4_arEnv3_lookups
  have hB3 := m4_arBud3_lookups
  have hB34 := m4_bud3_le_of_le hBL
  have hB1 : ((VLevel.succ .zero).eval v) ≤ 8 := by simp [VLevel.eval]
  have hB2 : ((VLevel.succ (.succ .zero)).eval v) ≤ 8 := by simp [VLevel.eval]
  let df := (m4BinBaDecl.iotaDefEqs)[0]'(by decide)
  obtain ⟨hDef, hOk3⟩ := m4_iota_ba_defeq_in_env
  have hEx : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (df.lhs.instL [.succ .zero]) (df.rhs.instL [.succ .zero]) (df.type.instL [.succ .zero]) :=
    IsDefEqCastB.extra hDef rfl (fun l hl => by simp at hl; subst hl; trivial)
      (by simpa [VLevel.eval] using hB34.2 _ _ hOk3)
  let Tm := VExpr.forallE (.const m4NameBinBA []) (.sort (.succ .zero))
  let Tf := VExpr.forallE (.const m4NameBinNat [])
    (.app (.bvar 1) (.app (.const m4NameBinBAMk []) (.bvar 0)))
  let Tx := VExpr.const m4NameBinNat []
  have hMot : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.lam (.const m4NameBinBA []) (.const m4NameBinNat [])) Tm :=
    .lamDF hB1 (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (m4_c0 hBL hE3.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.1)
  have hMotTy : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] Tm
      (.sort (.succ (.succ .zero))) :=
    m4_piSortC hB1 hB2 (by simp [VLevel.eval]) (fun _ => by simp [VLevel.eval])
      (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval]))
  have hFn : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.lam Tx (.bvar 0)) (Tf.inst (.lam (.const m4NameBinBA []) (.const m4NameBinNat [])) 0) := by
    refine .lamDF hB1 (m4_c0 hBL hE3.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.1)
      (.defeq hB1 (.symm ?_) (.bvar .zero))
    have hb := IsDefEqCastB.beta (InBound := fun k => k ≤ 8) (bud := bud) (env := m4ArbEnv)
      (oneCtor := m4ArbOc) (U := U) (v := v) hB1
      (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (m4_c0 hBL hE3.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.1)
      (by
        simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF
          (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (IsDefEqCastB.bvar (Γ := [.const m4NameBinNat []]) .zero))
    simpa [Tf, Tx, VExpr.inst, VExpr.liftN] using hb
  have hTfTy : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tm] Tf
      (.sort (.succ .zero)) := by
    refine m4_piSortC hB1 hB1 hB2 (fun _ => by simp [VLevel.eval])
      (m4_c0 hBL hE3.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.1) ?_
    have hBvTm : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
        [.const m4NameBinNat [], Tm] (.bvar 1)
        (.forallE (.const m4NameBinBA []) (.sort (.succ .zero))) := by
      simpa [HasTypeCastB, Tm, VExpr.liftN] using
        IsDefEqCastB.bvar (Γ := [.const m4NameBinNat [], Tm]) (.succ .zero)
    simpa [HasTypeCastB, VExpr.inst] using
      IsDefEqCastB.appDF hBvTm (by
        simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF
          (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (.bvar .zero))
  have hLhsB : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tx, Tf, Tm]
      (VExpr.apps (.const m4NameBinBA.mkRec [.succ .zero])
        [.bvar 2, .bvar 1, .app (.const m4NameBinBAMk []) (.bvar 0)])
      (.app (.bvar 2) (.app (.const m4NameBinBAMk []) (.bvar 0))) := by
    have h0 := m4_liftB3_to_cast8 hBL (m4_hasTypeB_const1 (U := U) (v := v) (Γ := [Tx, Tf, Tm])
      hE3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    dsimp [m4BinBaRecTy0, VExpr.instL, VLevel.inst] at h0
    have hBv2 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tx, Tf, Tm]
        (.bvar 2) (.forallE (.const m4NameBinBA []) (.sort (.succ .zero))) := by
      simpa [HasTypeCastB, Tm, VExpr.liftN] using
        IsDefEqCastB.bvar (Γ := [Tx, Tf, Tm]) (.succ (.succ .zero))
    have hBv1 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tx, Tf, Tm]
        (.bvar 1) (.forallE (.const m4NameBinNat [])
          (.app (.bvar 3) (.app (.const m4NameBinBAMk []) (.bvar 0)))) := by
      simpa [HasTypeCastB, Tf, VExpr.liftN] using
        IsDefEqCastB.bvar (Γ := [Tx, Tf, Tm]) (.succ .zero)
    have hBv0 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tx, Tf, Tm]
        (.bvar 0) (.const m4NameBinNat []) := by
      simpa [HasTypeCastB, Tx, VExpr.liftN] using IsDefEqCastB.bvar (Γ := [Tx, Tf, Tm]) .zero
    have hMkX : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tx, Tf, Tm]
        (.app (.const m4NameBinBAMk []) (.bvar 0)) (.const m4NameBinBA []) := by
      simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF
        (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        hBv0
    have hA1 := IsDefEqCastB.appDF h0 hBv2
    simp only [VExpr.inst, VExpr.liftN] at hA1
    have hA2 := IsDefEqCastB.appDF hA1 hBv1
    simp only [VExpr.inst] at hA2
    simpa [HasTypeCastB, VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
      IsDefEqCastB.appDF hA2 hMkX
  have hRhsB : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tx, Tf, Tm]
      (.app (.bvar 1) (.bvar 0)) (.app (.bvar 2) (.app (.const m4NameBinBAMk []) (.bvar 0))) := by
    have hBv1 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tx, Tf, Tm]
        (.bvar 1) (.forallE (.const m4NameBinNat [])
          (.app (.bvar 3) (.app (.const m4NameBinBAMk []) (.bvar 0)))) := by
      simpa [HasTypeCastB, Tf, VExpr.liftN] using
        IsDefEqCastB.bvar (Γ := [Tx, Tf, Tm]) (.succ .zero)
    have hBv0 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tx, Tf, Tm]
        (.bvar 0) (.const m4NameBinNat []) := by
      simpa [HasTypeCastB, Tx, VExpr.liftN] using IsDefEqCastB.bvar (Γ := [Tx, Tf, Tm]) .zero
    simpa [HasTypeCastB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
      IsDefEqCastB.appDF hBv1 hBv0
  have hL1 := IsDefEqCastB.lamDF hB1 (m4_c0 hBL hE3.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.1) hLhsB
  have hR1 := IsDefEqCastB.lamDF hB1 (m4_c0 hBL hE3.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.1) hRhsB
  have hEx' : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.lam Tm (.lam Tf (.lam Tx (VExpr.apps (.const m4NameBinBA.mkRec [.succ .zero])
        [.bvar 2, .bvar 1, .app (.const m4NameBinBAMk []) (.bvar 0)]))))
      (.lam Tm (.lam Tf (.lam Tx (.app (.bvar 1) (.bvar 0)))))
      (.forallE Tm (.forallE Tf (.forallE Tx
        (.app (.bvar 2) (.app (.const m4NameBinBAMk []) (.bvar 0)))))) := by
    have hneBB : m4NameBinNat ≠ m4NameBinBA := VName.mkStr1_ne_of_ne (by decide)
    simpa [df, Tm, Tf, Tx, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
      VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst,
      VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
      VInductDecl.elimLevel, VInductDecl.recUvars, VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
      VInductDecl.indLvls, VInductDecl.numParams, VExpr.foralls, VExpr.lams, VExpr.apps, List.foldl,
      VExpr.bvars, VExpr.liftN, VExpr.liftN_zero, VExpr.instL, VLevel.inst, VLevel.params,
      m4BinBaDecl, hneBB] using hEx
  have hP1 := m4_peel1 hB2 hMotTy hEx' (.lamDF hB1 hTfTy hL1) (.lamDF hB1 hTfTy hR1) hMot
  have hTfTy1 := m4_subst0 hTfTy hMot
  have hL1' := m4_subst (.succ (.zero hMot)) hL1
  have hR1' := m4_subst (.succ (.zero hMot)) hR1
  have hP2 := m4_peel1 hB1 (by simpa [HasTypeCastB, VExpr.inst] using hTfTy1) hP1 hL1' hR1' hFn
  have hLhsB1 := m4_subst (.succ (.succ (.zero hMot))) hLhsB
  have hLhsB2 := m4_subst (.succ (.zero hFn)) hLhsB1
  have hRhsB1 := m4_subst (.succ (.succ (.zero hMot))) hRhsB
  have hRhsB2 := m4_subst (.succ (.zero hFn)) hRhsB1
  have hP3 := m4_peel1 hB1 (m4_c0 hBL hE3.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.1)
    (by simpa [VExpr.inst, Tx] using hP2)
    (by simpa [HasTypeCastB, VExpr.inst, Tx] using hLhsB2)
    (by simpa [HasTypeCastB, VExpr.inst, Tx] using hRhsB2) hx
  have hBetaL : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.app (.lam (.const m4NameBinBA []) (.const m4NameBinNat []))
        (.app (.const m4NameBinBAMk []) x)) (.const m4NameBinNat []) (.sort (.succ .zero)) := by
    have hb := IsDefEqCastB.beta (InBound := fun k => k ≤ 8) (bud := bud) (env := m4ArbEnv)
      (oneCtor := m4ArbOc) (U := U) (v := v) hB1
      (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (m4_c0 hBL hE3.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.1)
      (by
        simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF
          (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hx)
    simpa [VExpr.inst] using hb
  have hXCl := (hx.closedN m4ArbEnv_wfStd3CastB7.closed).1
  have hP3' : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (m4ExprBaVal (.app (.const m4NameBinBAMk []) x)) (.app (.lam Tx (.bvar 0)) x)
      (.app (.lam (.const m4NameBinBA []) (.const m4NameBinNat []))
        (.app (.const m4NameBinBAMk []) x)) := by
    simpa [m4ExprBaVal, Tx, VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
      m4_inst_closed0 hXCl, m4_liftN_closed0 hXCl] using hP3
  have hStep1 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (m4ExprBaVal (.app (.const m4NameBinBAMk []) x)) (.app (.lam Tx (.bvar 0)) x)
      (.const m4NameBinNat []) := .defeq hB1 hBetaL hP3'
  have hBetaId := IsDefEqCastB.beta (InBound := fun k => k ≤ 8) (bud := bud) (env := m4ArbEnv)
    (oneCtor := m4ArbOc) (U := U) (v := v) hB1
    (m4_c0 hBL hE3.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.1) (.bvar .zero) hx
  exact .trans hStep1 (by simpa [Tx, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using hBetaId)

private theorem m4_binNat_rec_ctx {bud : VBudget} (hBL : m4ArbBud.LE bud)
    {U : Nat} {v : Nat → Nat} (Γ : List VExpr) (m z0 f0v f1v arg : VExpr)
    (hm : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ m
      (.forallE (.const m4NameBinNat []) (.sort (.succ .zero))))
    (hz0 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ z0
      (.app m (.const m4NameBinZero [])))
    (hf0v : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ f0v
      (.forallE (.const m4NameBinNat [])
        (.forallE (.app (m.liftN 1 0) (.bvar 0))
          (.app (m.liftN 2 0) (.app (.const m4NameBinB0 []) (.bvar 1))))))
    (hf1v : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ f1v
      (.forallE (.const m4NameBinNat [])
        (.forallE (.app (m.liftN 1 0) (.bvar 0))
          (.app (m.liftN 2 0) (.app (.const m4NameBinB1 []) (.bvar 1))))))
    (harg : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ arg
      (.const m4NameBinNat [])) :
    HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero]) [m, z0, f0v, f1v, arg])
      (.app m arg) := by
  have hE3 := m4_arEnv3_lookups
  have hB3 := m4_arBud3_lookups
  have h0 := m4_liftB3_to_cast8 hBL (m4_hasTypeB_const1 (U := U) (v := v) (Γ := Γ)
    hE3.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.1)
  dsimp [m4BinNatRecTy0, VExpr.instL, VLevel.inst] at h0
  have h1 := IsDefEqCastB.appDF h0 hm
  simp [VExpr.inst, VExpr.liftN_zero] at h1
  have h2 := IsDefEqCastB.appDF h1 hz0
  have hM01 : (m.liftN 2 0).inst z0 1 = m.liftN 1 0 :=
    VExpr.inst_liftN_ge m z0 1 0 1 (by decide) (by decide)
  have hM02 : (m.liftN 3 0).inst z0 2 = m.liftN 2 0 :=
    VExpr.inst_liftN_ge m z0 2 0 2 (by decide) (by decide)
  have hM05 : (m.liftN 4 0).inst z0 3 = m.liftN 3 0 :=
    VExpr.inst_liftN_ge m z0 3 0 3 (by decide) (by decide)
  simp [VExpr.inst, hM01, hM02, hM05] at h2
  have h3 := IsDefEqCastB.appDF h2 hf0v
  have hM11 : (m.liftN 2 0).inst f0v 1 = m.liftN 1 0 :=
    VExpr.inst_liftN_ge m f0v 1 0 1 (by decide) (by decide)
  have hM12 : (m.liftN 3 0).inst f0v 2 = m.liftN 2 0 :=
    VExpr.inst_liftN_ge m f0v 2 0 2 (by decide) (by decide)
  simp [VExpr.inst, hM11, hM12] at h3
  have h4 := IsDefEqCastB.appDF h3 hf1v
  have hM21 : (m.liftN 2 0).inst f1v 1 = m.liftN 1 0 :=
    VExpr.inst_liftN_ge m f1v 1 0 1 (by decide) (by decide)
  simp [VExpr.inst, hM21] at h4
  have h5 := IsDefEqCastB.appDF h4 harg
  simpa [HasTypeCastB, VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
    VExpr.liftN_liftN_same, VExpr.inst_liftN] using h5

private theorem m4_binNat_iotas_cast {bud : VBudget} (hBL : m4ArbBud.LE bud)
    {U : Nat} {v : Nat → Nat} :
    let Tm := VExpr.forallE (.const m4NameBinNat []) (.sort (.succ .zero))
    let Tz := VExpr.app (.bvar 0) (.const m4NameBinZero [])
    let Tf0 := VExpr.forallE (.const m4NameBinNat [])
      (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 3) (.app (.const m4NameBinB0 []) (.bvar 1))))
    let Tf1 := VExpr.forallE (.const m4NameBinNat [])
      (.forallE (.app (.bvar 3) (.bvar 0))
        (.app (.bvar 4) (.app (.const m4NameBinB1 []) (.bvar 1))))
    IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.lam Tm (.lam Tz (.lam Tf0 (.lam Tf1
        (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
          [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .const m4NameBinZero []])))))
      (.lam Tm (.lam Tz (.lam Tf0 (.lam Tf1 (.bvar 2)))))
      (.forallE Tm (.forallE Tz (.forallE Tf0 (.forallE Tf1
        (.app (.bvar 3) (.const m4NameBinZero [])))))) ∧
    IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.lam Tm (.lam Tz (.lam Tf0 (.lam Tf1 (.lam (.const m4NameBinNat [])
        (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
          [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .app (.const m4NameBinB0 []) (.bvar 0)]))))))
      (.lam Tm (.lam Tz (.lam Tf0 (.lam Tf1 (.lam (.const m4NameBinNat [])
        (.app (.app (.bvar 2) (.bvar 0))
          (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
            [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])))))))
      (.forallE Tm (.forallE Tz (.forallE Tf0 (.forallE Tf1 (.forallE (.const m4NameBinNat [])
        (.app (.bvar 4) (.app (.const m4NameBinB0 []) (.bvar 0)))))))) ∧
    IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.lam Tm (.lam Tz (.lam Tf0 (.lam Tf1 (.lam (.const m4NameBinNat [])
        (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
          [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .app (.const m4NameBinB1 []) (.bvar 0)]))))))
      (.lam Tm (.lam Tz (.lam Tf0 (.lam Tf1 (.lam (.const m4NameBinNat [])
        (.app (.app (.bvar 1) (.bvar 0))
          (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
            [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])))))))
      (.forallE Tm (.forallE Tz (.forallE Tf0 (.forallE Tf1 (.forallE (.const m4NameBinNat [])
        (.app (.bvar 4) (.app (.const m4NameBinB1 []) (.bvar 0)))))))) := by
  have hB34 := m4_bud3_le_of_le hBL
  have hGet : ∀ (idx : Nat) (hi : idx < m4BinNatDecl.iotaDefEqs.length),
      let df := m4BinNatDecl.iotaDefEqs[idx]'hi
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (df.lhs.instL [.succ .zero]) (df.rhs.instL [.succ .zero])
        (df.type.instL [.succ .zero]) := by
    intro idx hi df
    obtain ⟨hDef, hOk3, huv⟩ := m4_iota_bin_defeq_in_env idx hi
    exact IsDefEqCastB.extra hDef huv.symm
      (fun l hl => by simp at hl; subst hl; trivial)
      (by simpa [VLevel.eval] using hB34.2 _ _ hOk3)
  refine ⟨?_, ?_, ?_⟩
  · simpa [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq,
      VInductDecl.mkRecCall, VInductDecl.ihBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.indNames,
      VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
      VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VExpr.hasConst, VExpr.getAppFn,
      VExpr.getAppArgs, VExpr.getAppArgsAcc, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.elimLevel,
      VInductDecl.recUvars, VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls,
      VInductDecl.numParams, VExpr.foralls, VExpr.lams, VExpr.apps, List.foldl, VExpr.bvars,
      VExpr.liftN, VExpr.liftN_zero, VExpr.instL, VLevel.inst, VLevel.params,
      m4BinNatDecl] using hGet 0 (by decide)
  · simpa [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq,
      VInductDecl.mkRecCall, VInductDecl.ihBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.indNames,
      VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
      VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VExpr.hasConst, VExpr.getAppFn,
      VExpr.getAppArgs, VExpr.getAppArgsAcc, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.elimLevel,
      VInductDecl.recUvars, VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls,
      VInductDecl.numParams, VExpr.foralls, VExpr.lams, VExpr.apps, List.foldl, VExpr.bvars,
      VExpr.liftN, VExpr.liftN_zero, VExpr.instL, VLevel.inst, VLevel.params,
      m4BinNatDecl] using hGet 1 (by decide)
  · simpa [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq,
      VInductDecl.mkRecCall, VInductDecl.ihBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.indNames,
      VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
      VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VExpr.hasConst, VExpr.getAppFn,
      VExpr.getAppArgs, VExpr.getAppArgsAcc, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.elimLevel,
      VInductDecl.recUvars, VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls,
      VInductDecl.numParams, VExpr.foralls, VExpr.lams, VExpr.apps, List.foldl, VExpr.bvars,
      VExpr.liftN, VExpr.liftN_zero, VExpr.instL, VLevel.inst, VLevel.params,
      m4BinNatDecl] using hGet 2 (by decide)

private theorem m4_iota_bin_eval {bud : VBudget} (hBL : m4ArbBud.LE bud)
    {U : Nat} {v : Nat → Nat} (ret z f0 f1 : VExpr) (hCl : ret.ClosedN 0)
    (hRetT : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      ret (.sort (.succ .zero)))
    (hz : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] z ret)
    (hf0 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
      [ret, .const m4NameBinNat []] f0 ret)
    (hf1 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
      [ret, .const m4NameBinNat []] f1 ret) :
    IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
        [.lam (.const m4NameBinNat []) ret, z,
         .lam (.const m4NameBinNat []) (.lam ret f0),
         .lam (.const m4NameBinNat []) (.lam ret f1), .const m4NameBinZero []]) z ret ∧
    (∀ x, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] x (.const m4NameBinNat []) →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
          [.lam (.const m4NameBinNat []) ret, z,
           .lam (.const m4NameBinNat []) (.lam ret f0),
           .lam (.const m4NameBinNat []) (.lam ret f1), .app (.const m4NameBinB0 []) x])
        (.app (.app (.lam (.const m4NameBinNat []) (.lam ret f0)) x)
          (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
            [.lam (.const m4NameBinNat []) ret, z,
             .lam (.const m4NameBinNat []) (.lam ret f0),
             .lam (.const m4NameBinNat []) (.lam ret f1), x])) ret) ∧
    (∀ x, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] x (.const m4NameBinNat []) →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
          [.lam (.const m4NameBinNat []) ret, z,
           .lam (.const m4NameBinNat []) (.lam ret f0),
           .lam (.const m4NameBinNat []) (.lam ret f1), .app (.const m4NameBinB1 []) x])
        (.app (.app (.lam (.const m4NameBinNat []) (.lam ret f1)) x)
          (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
            [.lam (.const m4NameBinNat []) ret, z,
             .lam (.const m4NameBinNat []) (.lam ret f0),
             .lam (.const m4NameBinNat []) (.lam ret f1), x])) ret) := by
  have hE3 := m4_arEnv3_lookups
  have hB3 := m4_arBud3_lookups
  have hB1 : ((VLevel.succ .zero).eval v) ≤ 8 := by simp [VLevel.eval]
  have hB2 : ((VLevel.succ (.succ .zero)).eval v) ≤ 8 := by simp [VLevel.eval]
  have hBnC : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      (.const m4NameBinNat []) (.sort (.succ .zero)) := fun _ =>
    m4_c0 hBL hE3.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.1
  have hBetaM : ∀ Γ arg,
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ arg (.const m4NameBinNat []) →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
        (.app (.lam (.const m4NameBinNat []) ret) arg) ret (.sort (.succ .zero)) :=
    fun Γ arg ha => by
      have hb := IsDefEqCastB.beta hB1 (hBnC Γ) (hRetT _) ha
      rwa [VExpr.inst_closed hCl, VExpr.inst] at hb
  have hMot := IsDefEqCastB.lamDF hB1 (hBnC []) (hRetT _)
  have hz' : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] z
      (.app (.lam (.const m4NameBinNat []) ret) (.const m4NameBinZero [])) :=
    .defeq hB1 (.symm (hBetaM [] (.const m4NameBinZero [])
      (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.1))) hz
  have hMkF : ∀ ctor body,
      m4ArbEnv3.constants ctor =
        some ⟨0, .forallE (.const m4NameBinNat []) (.const m4NameBinNat [])⟩ →
      m4ArbBud3.okConst ctor [] →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
        [ret, .const m4NameBinNat []] body ret →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (.lam (.const m4NameBinNat []) (.lam ret body))
        (.forallE (.const m4NameBinNat [])
          (.forallE (.app (.lam (.const m4NameBinNat []) ret) (.bvar 0))
            (.app (.lam (.const m4NameBinNat []) ret) (.app (.const ctor []) (.bvar 1))))) := by
    intro ctor body hCt hOkCt hBd
    have hBnd := IsDefEqCastB.symm (hBetaM [.const m4NameBinNat []] (.bvar 0) (.bvar .zero))
    have hAppC : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
        [ret, .const m4NameBinNat []] (.app (.const ctor []) (.bvar 1))
        (.const m4NameBinNat []) := by
      simpa [HasTypeCastB, VExpr.inst] using
        IsDefEqCastB.appDF (m4_c0 hBL hCt hOkCt) (.bvar (.succ .zero))
    have hRetEq := IsDefEqCastB.symm (hBetaM _ (.app (.const ctor []) (.bvar 1)) hAppC)
    have hPiEq : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [.const m4NameBinNat []]
        (.forallE ret (.app (.lam (.const m4NameBinNat []) ret) (.app (.const ctor []) (.bvar 1))))
        (.forallE (.app (.lam (.const m4NameBinNat []) ret) (.bvar 0))
          (.app (.lam (.const m4NameBinNat []) ret) (.app (.const ctor []) (.bvar 1))))
        (.sort (.succ .zero)) :=
      m4_piSortC hB1 hB1 hB2 (fun _ => by simp [VLevel.eval]) hBnd (by
        simpa [VExpr.inst] using IsDefEqCastB.appDF (.lamDF hB1 (hBnC _) (hRetT _)) hAppC)
    exact .lamDF hB1 (hBnC []) (.defeq hB1 hPiEq (.lamDF hB1 (hRetT _) (.defeq hB1 hRetEq hBd)))
  have hf0' := hMkF m4NameBinB0 f0 hE3.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.1 hf0
  have hf1' := hMkF m4NameBinB1 f1 hE3.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.1 hf1
  obtain ⟨hEx0, hEx1, hEx2⟩ := m4_binNat_iotas_cast hBL (U := U) (v := v)
  let Tm := VExpr.forallE (.const m4NameBinNat []) (.sort (.succ .zero))
  let Tz := VExpr.app (.bvar 0) (.const m4NameBinZero [])
  let Tf0 := VExpr.forallE (.const m4NameBinNat [])
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const m4NameBinB0 []) (.bvar 1))))
  let Tf1 := VExpr.forallE (.const m4NameBinNat [])
    (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (.app (.const m4NameBinB1 []) (.bvar 1))))
  have hTmT : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] Tm
      (.sort (.succ (.succ .zero))) :=
    m4_piSortC hB1 hB2 (by simp [VLevel.eval]) (fun _ => by simp [VLevel.eval])
      (hBnC []) (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval]))
  have hTzT : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
      [Tm] Tz (.sort (.succ .zero)) := by
    have hM : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tm] (.bvar 0)
        (.forallE (.const m4NameBinNat []) (.sort (.succ .zero))) := by
      simpa [HasTypeCastB, Tm, VExpr.liftN] using IsDefEqCastB.bvar (Γ := [Tm]) .zero
    simpa [HasTypeCastB, Tz, VExpr.inst] using
      IsDefEqCastB.appDF hM (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.1)
  have hTf0T : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
      [Tz, Tm] Tf0 (.sort (.succ .zero)) :=
    m4_piSortC hB1 hB1 hB2 (fun _ => by simp [VLevel.eval]) (hBnC _)
      (m4_piSortC hB1 hB1 hB2 (fun _ => by simp [VLevel.eval])
        (by
          have hM : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
              [.const m4NameBinNat [], Tz, Tm] (.bvar 2)
              (.forallE (.const m4NameBinNat []) (.sort (.succ .zero))) := by
            simpa [HasTypeCastB, Tm, VExpr.liftN] using
              IsDefEqCastB.bvar (Γ := [.const m4NameBinNat [], Tz, Tm]) (.succ (.succ .zero))
          simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hM (.bvar .zero))
        (by
          have hM : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
              [.app (.bvar 2) (.bvar 0), .const m4NameBinNat [], Tz, Tm] (.bvar 3)
              (.forallE (.const m4NameBinNat []) (.sort (.succ .zero))) := by
            simpa [HasTypeCastB, Tm, VExpr.liftN] using
              IsDefEqCastB.bvar (Γ := [.app (.bvar 2) (.bvar 0), .const m4NameBinNat [], Tz, Tm])
                (.succ (.succ (.succ .zero)))
          simpa [HasTypeCastB, VExpr.inst] using
            IsDefEqCastB.appDF hM (by
              simpa [HasTypeCastB, VExpr.inst] using
                IsDefEqCastB.appDF (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.1)
                  (.bvar (.succ .zero)))))
  have hTf1T : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
      [Tf0, Tz, Tm] Tf1 (.sort (.succ .zero)) :=
    m4_piSortC hB1 hB1 hB2 (fun _ => by simp [VLevel.eval]) (hBnC _)
      (m4_piSortC hB1 hB1 hB2 (fun _ => by simp [VLevel.eval])
        (by
          have hM : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
              [.const m4NameBinNat [], Tf0, Tz, Tm] (.bvar 3)
              (.forallE (.const m4NameBinNat []) (.sort (.succ .zero))) := by
            simpa [HasTypeCastB, Tm, VExpr.liftN] using
              IsDefEqCastB.bvar (Γ := [.const m4NameBinNat [], Tf0, Tz, Tm])
                (.succ (.succ (.succ .zero)))
          simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hM (.bvar .zero))
        (by
          have hM : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
              [.app (.bvar 3) (.bvar 0), .const m4NameBinNat [], Tf0, Tz, Tm] (.bvar 4)
              (.forallE (.const m4NameBinNat []) (.sort (.succ .zero))) := by
            simpa [HasTypeCastB, Tm, VExpr.liftN] using IsDefEqCastB.bvar
              (Γ := [.app (.bvar 3) (.bvar 0), .const m4NameBinNat [], Tf0, Tz, Tm])
              (.succ (.succ (.succ (.succ .zero))))
          simpa [HasTypeCastB, VExpr.inst] using
            IsDefEqCastB.appDF hM (by
              simpa [HasTypeCastB, VExpr.inst] using
                IsDefEqCastB.appDF (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.1)
                  (.bvar (.succ .zero)))))
  have hEnvCl := m4ArbEnv_wfStd3CastB7.closed
  have hCl1 : ret.ClosedN 1 := VExpr.closedN_mono (by decide) hCl
  have hCl2 : ret.ClosedN 2 := VExpr.closedN_mono (by decide) hCl
  have hCl3 : ret.ClosedN 3 := VExpr.closedN_mono (by decide) hCl
  have hCl4 : ret.ClosedN 4 := VExpr.closedN_mono (by decide) hCl
  have hZCl := (hz.closedN hEnvCl).1
  have hF0Cl := (hf0'.closedN hEnvCl).1
  have hF1Cl := (hf1'.closedN hEnvCl).1
  have hF0BodyCl : f0.ClosedN 2 := (hf0.closedN hEnvCl).1
  have hF1BodyCl : f1.ClosedN 2 := (hf1.closedN hEnvCl).1
  have hF0Inst : ∀ a k, 2 ≤ k → f0.inst a k = f0 :=
    fun _ _ hk => VExpr.inst_closed (VExpr.closedN_mono hk hF0BodyCl)
  have hF0Lift : ∀ n k, 2 ≤ k → f0.liftN n k = f0 :=
    fun _ _ hk => VExpr.liftN_closed (VExpr.closedN_mono hk hF0BodyCl)
  have hF1Inst : ∀ a k, 2 ≤ k → f1.inst a k = f1 :=
    fun _ _ hk => VExpr.inst_closed (VExpr.closedN_mono hk hF1BodyCl)
  have hF1Lift : ∀ n k, 2 ≤ k → f1.liftN n k = f1 :=
    fun _ _ hk => VExpr.liftN_closed (VExpr.closedN_mono hk hF1BodyCl)
  have hMCl := (hMot.closedN hEnvCl).1
  have hMotT := hMot
  have hz1 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] z
      (Tz.inst (.lam (.const m4NameBinNat []) ret) 0) := by
    simpa [HasTypeCastB, Tz, VExpr.inst, VExpr.liftN_zero] using hz'
  have hf01 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.lam (.const m4NameBinNat []) (.lam ret f0))
      ((Tf0.inst (.lam (.const m4NameBinNat []) ret) 1).inst z 0) := by
    simpa [HasTypeCastB, Tf0, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
      VExpr.liftN_closed hCl, VExpr.liftN_closed hCl1, VExpr.inst_closed hCl,
      VExpr.inst_closed hCl1, VExpr.inst_closed hCl2, VExpr.inst_closed hCl3,
      VExpr.inst_closed hCl4] using hf0'
  have hf11 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.lam (.const m4NameBinNat []) (.lam ret f1))
      (((Tf1.inst (.lam (.const m4NameBinNat []) ret) 2).inst z 1).inst
        (.lam (.const m4NameBinNat []) (.lam ret f0)) 0) := by
    simpa [HasTypeCastB, Tf1, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
      VExpr.liftN_closed hCl, VExpr.liftN_closed hCl1, VExpr.inst_closed hCl,
      VExpr.inst_closed hCl1, VExpr.inst_closed hCl2, VExpr.inst_closed hCl3,
      VExpr.inst_closed hCl4] using hf1'
  have hPeel4 : ∀ {lhsBody rhsBody resTy : VExpr},
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (.lam Tm (.lam Tz (.lam Tf0 (.lam Tf1 lhsBody))))
        (.lam Tm (.lam Tz (.lam Tf0 (.lam Tf1 rhsBody))))
        (.forallE Tm (.forallE Tz (.forallE Tf0 (.forallE Tf1 resTy)))) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tf1, Tf0, Tz, Tm] lhsBody resTy →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tf1, Tf0, Tz, Tm] rhsBody resTy →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        ((((lhsBody.inst (.lam (.const m4NameBinNat []) ret) 3).inst z 2).inst
          (.lam (.const m4NameBinNat []) (.lam ret f0)) 1).inst
          (.lam (.const m4NameBinNat []) (.lam ret f1)) 0)
        ((((rhsBody.inst (.lam (.const m4NameBinNat []) ret) 3).inst z 2).inst
          (.lam (.const m4NameBinNat []) (.lam ret f0)) 1).inst
          (.lam (.const m4NameBinNat []) (.lam ret f1)) 0)
        ((((resTy.inst (.lam (.const m4NameBinNat []) ret) 3).inst z 2).inst
          (.lam (.const m4NameBinNat []) (.lam ret f0)) 1).inst
          (.lam (.const m4NameBinNat []) (.lam ret f1)) 0) := by
    intro lhsBody rhsBody resTy hEx hLb hRb
    have hL3 := IsDefEqCastB.lamDF hB1 hTf1T hLb; have hR3 := IsDefEqCastB.lamDF hB1 hTf1T hRb
    have hL2 := IsDefEqCastB.lamDF hB1 hTf0T hL3; have hR2 := IsDefEqCastB.lamDF hB1 hTf0T hR3
    have hP1 := m4_peel1 hB2 hTmT hEx (.lamDF hB1 hTzT hL2) (.lamDF hB1 hTzT hR2) hMotT
    have hTzT1 := m4_subst0 hTzT hMotT
    have hL2' := m4_subst (.succ (.zero hMotT)) hL2
    have hR2' := m4_subst (.succ (.zero hMotT)) hR2
    have hP2 := m4_peel1 hB1 (by simpa [HasTypeCastB, VExpr.inst] using hTzT1)
      (by simpa [VExpr.inst] using hP1)
      (by simpa [HasTypeCastB, VExpr.inst] using hL2')
      (by simpa [HasTypeCastB, VExpr.inst] using hR2') hz1
    have hTf0T1 := m4_subst0 (m4_subst (.succ (.zero hMotT)) hTf0T) hz1
    have hL3' := m4_subst (.succ (.zero hz1)) (m4_subst (.succ (.succ (.zero hMotT))) hL3)
    have hR3' := m4_subst (.succ (.zero hz1)) (m4_subst (.succ (.succ (.zero hMotT))) hR3)
    have hP3 := m4_peel1 hB1 (by simpa [HasTypeCastB, VExpr.inst] using hTf0T1)
      (by simpa [VExpr.inst] using hP2)
      (by simpa [HasTypeCastB, VExpr.inst] using hL3')
      (by simpa [HasTypeCastB, VExpr.inst] using hR3') hf01
    have hTf1T1 := m4_subst0 (m4_subst (.succ (.zero hz1))
      (m4_subst (.succ (.succ (.zero hMotT))) hTf1T)) hf01
    have hLb' := m4_subst (.succ (.zero hf01)) (m4_subst (.succ (.succ (.zero hz1)))
      (m4_subst (.succ (.succ (.succ (.zero hMotT)))) hLb))
    have hRb' := m4_subst (.succ (.zero hf01)) (m4_subst (.succ (.succ (.zero hz1)))
      (m4_subst (.succ (.succ (.succ (.zero hMotT)))) hRb))
    have hP4 := m4_peel1 hB1 (by simpa [HasTypeCastB, VExpr.inst] using hTf1T1)
      (by simpa [VExpr.inst] using hP3)
      (by simpa [HasTypeCastB, VExpr.inst] using hLb')
      (by simpa [HasTypeCastB, VExpr.inst] using hRb') hf11
    simpa [VExpr.inst] using hP4
  have hSub4X : ∀ {e T},
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
        [.const m4NameBinNat [], Tf1, Tf0, Tz, Tm] e T →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [.const m4NameBinNat []]
        ((((e.inst (.lam (.const m4NameBinNat []) ret) 4).inst z 3).inst
          (.lam (.const m4NameBinNat []) (.lam ret f0)) 2).inst
          (.lam (.const m4NameBinNat []) (.lam ret f1)) 1)
        ((((T.inst (.lam (.const m4NameBinNat []) ret) 4).inst z 3).inst
          (.lam (.const m4NameBinNat []) (.lam ret f0)) 2).inst
          (.lam (.const m4NameBinNat []) (.lam ret f1)) 1) := fun h => by
    have h1 := m4_subst (.succ (.succ (.succ (.succ (.zero hMotT))))) h
    have h2 := m4_subst (.succ (.succ (.succ (.zero hz1)))) h1
    have h3 := m4_subst (.succ (.succ (.zero hf01))) h2
    have h4 := m4_subst (.succ (.zero hf11)) h3
    simpa [HasTypeCastB, VExpr.inst] using h4
  have hRecCtx := fun Γ m z0 f0v f1v arg =>
    m4_binNat_rec_ctx hBL (U := U) (v := v) Γ m z0 f0v f1v arg
  refine ⟨?_, ?_, ?_⟩
  · have hLb : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tf1, Tf0, Tz, Tm]
        (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
          [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .const m4NameBinZero []])
        (.app (.bvar 3) (.const m4NameBinZero [])) :=
      hRecCtx [Tf1, Tf0, Tz, Tm] (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0) (.const m4NameBinZero [])
        (by
          simpa [HasTypeCastB, Tm, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := [Tf1, Tf0, Tz, Tm]) (.succ (.succ (.succ .zero))))
        (by
          simpa [HasTypeCastB, Tz, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := [Tf1, Tf0, Tz, Tm]) (.succ (.succ .zero)))
        (by
          simpa [HasTypeCastB, Tf0, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := [Tf1, Tf0, Tz, Tm]) (.succ .zero))
        (by
          simpa [HasTypeCastB, Tf1, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := [Tf1, Tf0, Tz, Tm]) .zero)
        (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.1)
    have hRb : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tf1, Tf0, Tz, Tm]
        (.bvar 2) (.app (.bvar 3) (.const m4NameBinZero [])) := by
      simpa [HasTypeCastB, Tz, VExpr.liftN] using
        IsDefEqCastB.bvar (Γ := [Tf1, Tf0, Tz, Tm]) (.succ (.succ .zero))
    exact .defeq hB1 (hBetaM [] (.const m4NameBinZero [])
      (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.1)) (by
        simpa [VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
          m4_inst_closed0 hCl, m4_liftN_closed0 hCl, m4_inst_closed0 hZCl,
          m4_liftN_closed0 hZCl, m4_inst_closed0 hF0Cl, m4_liftN_closed0 hF0Cl,
          m4_inst_closed0 hF1Cl, m4_liftN_closed0 hF1Cl, m4_inst_closed0 hMCl,
          m4_liftN_closed0 hMCl, hF0Inst, hF0Lift, hF1Inst, hF1Lift] using
          hPeel4 hEx0 hLb hRb)
  · intro x hx
    let Γx := [VExpr.const m4NameBinNat [], Tf1, Tf0, Tz, Tm]
    have hRecX : ∀ arg, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γx
        arg (.const m4NameBinNat []) →
        HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γx
          (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
            [.bvar 4, .bvar 3, .bvar 2, .bvar 1, arg]) (.app (.bvar 4) arg) := fun arg harg =>
      hRecCtx Γx (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1) arg
        (by
          simpa [HasTypeCastB, Γx, Tm, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := Γx) (.succ (.succ (.succ (.succ .zero)))))
        (by
          simpa [HasTypeCastB, Γx, Tz, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := Γx) (.succ (.succ (.succ .zero))))
        (by
          simpa [HasTypeCastB, Γx, Tf0, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := Γx) (.succ (.succ .zero)))
        (by
          simpa [HasTypeCastB, Γx, Tf1, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := Γx) (.succ .zero)) harg
    have hCX : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γx
        (.app (.const m4NameBinB0 []) (.bvar 0)) (.const m4NameBinNat []) := by
      simpa [HasTypeCastB, VExpr.inst] using
        IsDefEqCastB.appDF (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.1)
          (IsDefEqCastB.bvar (Γ := Γx) .zero)
    have hLb := hRecX _ hCX
    have hRb : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γx
        (.app (.app (.bvar 2) (.bvar 0))
          (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
            [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))
        (.app (.bvar 4) (.app (.const m4NameBinB0 []) (.bvar 0))) := by
      have hBv2 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γx (.bvar 2)
          (.forallE (.const m4NameBinNat [])
            (.forallE (.app (.bvar 5) (.bvar 0))
              (.app (.bvar 6) (.app (.const m4NameBinB0 []) (.bvar 1))))) := by
        simpa [HasTypeCastB, Γx, Tf0, VExpr.liftN] using
          IsDefEqCastB.bvar (Γ := Γx) (.succ (.succ .zero))
      have hA1 := IsDefEqCastB.appDF hBv2 (IsDefEqCastB.bvar (Γ := Γx) .zero)
      simp only [VExpr.inst, VExpr.liftN] at hA1
      simpa [HasTypeCastB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
        IsDefEqCastB.appDF hA1 (hRecX (.bvar 0) (IsDefEqCastB.bvar (Γ := Γx) .zero))
    have hP4 := hPeel4 hEx1 (.lamDF hB1 (hBnC _) hLb) (.lamDF hB1 (hBnC _) hRb)
    have hP5 := m4_peel1 hB1 (hBnC []) (by simpa [VExpr.inst] using hP4)
      (hSub4X hLb) (hSub4X hRb) hx
    have hXCl := (hx.closedN hEnvCl).1
    exact .defeq hB1 (hBetaM [] (.app (.const m4NameBinB0 []) x) (by
      simpa [HasTypeCastB, VExpr.inst] using
        IsDefEqCastB.appDF (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.1) hx)) (by
      simpa [VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
        m4_inst_closed0 hCl, m4_liftN_closed0 hCl, m4_inst_closed0 hZCl,
        m4_liftN_closed0 hZCl, m4_inst_closed0 hF0Cl, m4_liftN_closed0 hF0Cl,
        m4_inst_closed0 hF1Cl, m4_liftN_closed0 hF1Cl, m4_inst_closed0 hMCl,
        m4_liftN_closed0 hMCl, m4_inst_closed0 hXCl, m4_liftN_closed0 hXCl,
        hF0Inst, hF0Lift, hF1Inst, hF1Lift] using hP5)
  · intro x hx
    let Γx := [VExpr.const m4NameBinNat [], Tf1, Tf0, Tz, Tm]
    have hRecX : ∀ arg, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γx
        arg (.const m4NameBinNat []) →
        HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γx
          (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
            [.bvar 4, .bvar 3, .bvar 2, .bvar 1, arg]) (.app (.bvar 4) arg) := fun arg harg =>
      hRecCtx Γx (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1) arg
        (by
          simpa [HasTypeCastB, Γx, Tm, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := Γx) (.succ (.succ (.succ (.succ .zero)))))
        (by
          simpa [HasTypeCastB, Γx, Tz, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := Γx) (.succ (.succ (.succ .zero))))
        (by
          simpa [HasTypeCastB, Γx, Tf0, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := Γx) (.succ (.succ .zero)))
        (by
          simpa [HasTypeCastB, Γx, Tf1, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := Γx) (.succ .zero)) harg
    have hCX : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γx
        (.app (.const m4NameBinB1 []) (.bvar 0)) (.const m4NameBinNat []) := by
      simpa [HasTypeCastB, VExpr.inst] using
        IsDefEqCastB.appDF (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.1)
          (IsDefEqCastB.bvar (Γ := Γx) .zero)
    have hLb := hRecX _ hCX
    have hRb : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γx
        (.app (.app (.bvar 1) (.bvar 0))
          (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
            [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))
        (.app (.bvar 4) (.app (.const m4NameBinB1 []) (.bvar 0))) := by
      have hBv1 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γx (.bvar 1)
          (.forallE (.const m4NameBinNat [])
            (.forallE (.app (.bvar 5) (.bvar 0))
              (.app (.bvar 6) (.app (.const m4NameBinB1 []) (.bvar 1))))) := by
        simpa [HasTypeCastB, Γx, Tf1, VExpr.liftN] using IsDefEqCastB.bvar (Γ := Γx) (.succ .zero)
      have hA1 := IsDefEqCastB.appDF hBv1 (IsDefEqCastB.bvar (Γ := Γx) .zero)
      simp only [VExpr.inst, VExpr.liftN] at hA1
      simpa [HasTypeCastB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
        IsDefEqCastB.appDF hA1 (hRecX (.bvar 0) (IsDefEqCastB.bvar (Γ := Γx) .zero))
    have hP4 := hPeel4 hEx2 (.lamDF hB1 (hBnC _) hLb) (.lamDF hB1 (hBnC _) hRb)
    have hP5 := m4_peel1 hB1 (hBnC []) (by simpa [VExpr.inst] using hP4)
      (hSub4X hLb) (hSub4X hRb) hx
    have hXCl := (hx.closedN hEnvCl).1
    exact .defeq hB1 (hBetaM [] (.app (.const m4NameBinB1 []) x) (by
      simpa [HasTypeCastB, VExpr.inst] using
        IsDefEqCastB.appDF (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.1) hx)) (by
      simpa [VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
        m4_inst_closed0 hCl, m4_liftN_closed0 hCl, m4_inst_closed0 hZCl,
        m4_liftN_closed0 hZCl, m4_inst_closed0 hF0Cl, m4_liftN_closed0 hF0Cl,
        m4_inst_closed0 hF1Cl, m4_liftN_closed0 hF1Cl, m4_inst_closed0 hMCl,
        m4_liftN_closed0 hMCl, m4_inst_closed0 hXCl, m4_liftN_closed0 hXCl,
        hF0Inst, hF0Lift, hF1Inst, hF1Lift] using hP5)

private theorem m4_iota_nat_eval {bud : VBudget} (hBL : m4ArbBud.LE bud)
    {U : Nat} {v : Nat → Nat} (ret z s : VExpr) (hCl : ret.ClosedN 0)
    (hRetT : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      ret (.sort (.succ .zero)))
    (hz : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] z ret)
    (hs : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [ret, .const vNameNat []] s ret) :
    IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
        [.lam (.const vNameNat []) ret, z, .lam (.const vNameNat []) (.lam ret s),
         .const vNameNatZero []]) z ret ∧
    (∀ k, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] k (.const vNameNat []) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
          [.lam (.const vNameNat []) ret, z, .lam (.const vNameNat []) (.lam ret s), k]) ret) ∧
    (∀ k, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] k (.const vNameNat []) →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
          [.lam (.const vNameNat []) ret, z, .lam (.const vNameNat []) (.lam ret s),
           .app (.const vNameNatSucc []) k])
        (.app (.app (.lam (.const vNameNat []) (.lam ret s)) k)
          (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
            [.lam (.const vNameNat []) ret, z, .lam (.const vNameNat []) (.lam ret s), k]))
        ret) := by
  have hE3 := m4_arEnv3_lookups
  have hB3 := m4_arBud3_lookups
  have hB34 := m4_bud3_le_of_le hBL
  have hB1 : ((VLevel.succ .zero).eval v) ≤ 8 := by simp [VLevel.eval]
  have hB2 : ((VLevel.succ (.succ .zero)).eval v) ≤ 8 := by simp [VLevel.eval]
  have hNatC : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      (.const vNameNat []) (.sort (.succ .zero)) := fun _ => m4_c0 hBL hE3.1 hB3.1
  have hRecN : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      (.const vNameNat.mkRec [.succ .zero]) (m4NatRecTy0.instL [.succ .zero]) :=
    fun Γ => m4_liftB3_to_cast8 hBL (m4_hasTypeB_const1 (U := U) (v := v) (Γ := Γ)
      hE3.2.2.2.1 hB3.2.2.2.1)
  have hBetaM : ∀ Γ arg,
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ arg (.const vNameNat []) →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
        (.app (.lam (.const vNameNat []) ret) arg) ret (.sort (.succ .zero)) := fun Γ arg ha => by
    have hb := IsDefEqCastB.beta hB1 (hNatC Γ) (hRetT _) ha
    rwa [VExpr.inst_closed hCl, VExpr.inst] at hb
  have hMot := IsDefEqCastB.lamDF hB1 (hNatC []) (hRetT _)
  have hz' : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] z
      (.app (.lam (.const vNameNat []) ret) (.const vNameNatZero [])) :=
    .defeq hB1 (.symm (hBetaM [] (.const vNameNatZero []) (m4_c0 hBL hE3.2.1 hB3.2.1))) hz
  have hs' : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.lam (.const vNameNat []) (.lam ret s))
      (.forallE (.const vNameNat [])
        (.forallE (.app (.lam (.const vNameNat []) ret) (.bvar 0))
          (.app (.lam (.const vNameNat []) ret) (.app (.const vNameNatSucc []) (.bvar 1))))) := by
    have hBnd := IsDefEqCastB.symm (hBetaM [.const vNameNat []] (.bvar 0) (.bvar .zero))
    have hAppS : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
        [ret, .const vNameNat []] (.app (.const vNameNatSucc []) (.bvar 1)) (.const vNameNat []) :=
      by simpa [HasTypeCastB, VExpr.inst] using
        IsDefEqCastB.appDF (m4_c0 hBL hE3.2.2.1 hB3.2.2.1) (.bvar (.succ .zero))
    have hRetEq := IsDefEqCastB.symm (hBetaM _ (.app (.const vNameNatSucc []) (.bvar 1)) hAppS)
    have hPiEq : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [.const vNameNat []]
        (.forallE ret
          (.app (.lam (.const vNameNat []) ret) (.app (.const vNameNatSucc []) (.bvar 1))))
        (.forallE (.app (.lam (.const vNameNat []) ret) (.bvar 0))
          (.app (.lam (.const vNameNat []) ret) (.app (.const vNameNatSucc []) (.bvar 1))))
        (.sort (.succ .zero)) :=
      m4_piSortC hB1 hB1 hB2 (fun _ => by simp [VLevel.eval]) hBnd (by
        simpa [VExpr.inst] using IsDefEqCastB.appDF (.lamDF hB1 (hNatC _) (hRetT _)) hAppS)
    exact .lamDF hB1 (hNatC []) (.defeq hB1 hPiEq (.lamDF hB1 (hRetT _) (.defeq hB1 hRetEq hs)))
  let Tm := VExpr.forallE (.const vNameNat []) (.sort (.succ .zero))
  let Tz := VExpr.app (.bvar 0) (.const vNameNatZero [])
  let Ts := VExpr.forallE (.const vNameNat [])
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))
  have hTmT : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] Tm
      (.sort (.succ (.succ .zero))) :=
    m4_piSortC hB1 hB2 (by simp [VLevel.eval]) (fun _ => by simp [VLevel.eval])
      (hNatC []) (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval]))
  have hTzT : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
      [Tm] Tz (.sort (.succ .zero)) := by
    have hM : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Tm] (.bvar 0)
        (.forallE (.const vNameNat []) (.sort (.succ .zero))) := by
      simpa [HasTypeCastB, Tm, VExpr.liftN] using IsDefEqCastB.bvar (Γ := [Tm]) .zero
    simpa [HasTypeCastB, Tz, VExpr.inst] using IsDefEqCastB.appDF hM (m4_c0 hBL hE3.2.1 hB3.2.1)
  have hTsT : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
      [Tz, Tm] Ts (.sort (.succ .zero)) :=
    m4_piSortC hB1 hB1 hB2 (fun _ => by simp [VLevel.eval]) (hNatC _)
      (m4_piSortC hB1 hB1 hB2 (fun _ => by simp [VLevel.eval])
        (by
          have hM : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
              [.const vNameNat [], Tz, Tm] (.bvar 2)
              (.forallE (.const vNameNat []) (.sort (.succ .zero))) := by
            simpa [HasTypeCastB, Tm, VExpr.liftN] using
              IsDefEqCastB.bvar (Γ := [.const vNameNat [], Tz, Tm]) (.succ (.succ .zero))
          simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hM (.bvar .zero))
        (by
          have hM : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
              [.app (.bvar 2) (.bvar 0), .const vNameNat [], Tz, Tm] (.bvar 3)
              (.forallE (.const vNameNat []) (.sort (.succ .zero))) := by
            simpa [HasTypeCastB, Tm, VExpr.liftN] using
              IsDefEqCastB.bvar (Γ := [.app (.bvar 2) (.bvar 0), .const vNameNat [], Tz, Tm])
                (.succ (.succ (.succ .zero)))
          simpa [HasTypeCastB, VExpr.inst] using
            IsDefEqCastB.appDF hM (by
              simpa [HasTypeCastB, VExpr.inst] using
                IsDefEqCastB.appDF (m4_c0 hBL hE3.2.2.1 hB3.2.2.1) (.bvar (.succ .zero)))))
  have hEnvCl := m4ArbEnv_wfStd3CastB7.closed
  have hCl1 : ret.ClosedN 1 := VExpr.closedN_mono (by decide) hCl
  have hCl2 : ret.ClosedN 2 := VExpr.closedN_mono (by decide) hCl
  have hCl3 : ret.ClosedN 3 := VExpr.closedN_mono (by decide) hCl
  have hZCl := (hz.closedN hEnvCl).1
  have hSCl := (hs'.closedN hEnvCl).1
  have hSBodyCl : s.ClosedN 2 := (hs.closedN hEnvCl).1
  have hSInst : ∀ a k, 2 ≤ k → s.inst a k = s :=
    fun _ _ hk => VExpr.inst_closed (VExpr.closedN_mono hk hSBodyCl)
  have hSLift : ∀ n k, 2 ≤ k → s.liftN n k = s :=
    fun _ _ hk => VExpr.liftN_closed (VExpr.closedN_mono hk hSBodyCl)
  have hMCl := (hMot.closedN hEnvCl).1
  have hz1 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] z
      (Tz.inst (.lam (.const vNameNat []) ret) 0) := by
    simpa [HasTypeCastB, Tz, VExpr.inst, VExpr.liftN_zero] using hz'
  have hs1 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.lam (.const vNameNat []) (.lam ret s))
      ((Ts.inst (.lam (.const vNameNat []) ret) 1).inst z 0) := by
    simpa [HasTypeCastB, Ts, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
      VExpr.liftN_closed hCl, VExpr.liftN_closed hCl1, VExpr.inst_closed hCl,
      VExpr.inst_closed hCl1, VExpr.inst_closed hCl2, VExpr.inst_closed hCl3] using hs'
  have hPeel3 : ∀ {lhsBody rhsBody resTy : VExpr},
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (.lam Tm (.lam Tz (.lam Ts lhsBody))) (.lam Tm (.lam Tz (.lam Ts rhsBody)))
        (.forallE Tm (.forallE Tz (.forallE Ts resTy))) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Ts, Tz, Tm] lhsBody resTy →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Ts, Tz, Tm] rhsBody resTy →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (((lhsBody.inst (.lam (.const vNameNat []) ret) 2).inst z 1).inst
          (.lam (.const vNameNat []) (.lam ret s)) 0)
        (((rhsBody.inst (.lam (.const vNameNat []) ret) 2).inst z 1).inst
          (.lam (.const vNameNat []) (.lam ret s)) 0)
        (((resTy.inst (.lam (.const vNameNat []) ret) 2).inst z 1).inst
          (.lam (.const vNameNat []) (.lam ret s)) 0) := by
    intro lhsBody rhsBody resTy hEx hLb hRb
    have hL2 := IsDefEqCastB.lamDF hB1 hTsT hLb; have hR2 := IsDefEqCastB.lamDF hB1 hTsT hRb
    have hP1 := m4_peel1 hB2 hTmT hEx (.lamDF hB1 hTzT hL2) (.lamDF hB1 hTzT hR2) hMot
    have hTzT1 := m4_subst0 hTzT hMot
    have hL2' := m4_subst (.succ (.zero hMot)) hL2
    have hR2' := m4_subst (.succ (.zero hMot)) hR2
    have hP2 := m4_peel1 hB1 (by simpa [HasTypeCastB, VExpr.inst] using hTzT1)
      (by simpa [VExpr.inst] using hP1)
      (by simpa [HasTypeCastB, VExpr.inst] using hL2')
      (by simpa [HasTypeCastB, VExpr.inst] using hR2') hz1
    have hTsT1 := m4_subst0 (m4_subst (.succ (.zero hMot)) hTsT) hz1
    have hLb' := m4_subst (.succ (.zero hz1)) (m4_subst (.succ (.succ (.zero hMot))) hLb)
    have hRb' := m4_subst (.succ (.zero hz1)) (m4_subst (.succ (.succ (.zero hMot))) hRb)
    have hP3 := m4_peel1 hB1 (by simpa [HasTypeCastB, VExpr.inst] using hTsT1)
      (by simpa [VExpr.inst] using hP2)
      (by simpa [HasTypeCastB, VExpr.inst] using hLb')
      (by simpa [HasTypeCastB, VExpr.inst] using hRb') hs1
    simpa [VExpr.inst] using hP3
  have hSub3X : ∀ {e T},
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
        [.const vNameNat [], Ts, Tz, Tm] e T →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [.const vNameNat []]
        (((e.inst (.lam (.const vNameNat []) ret) 3).inst z 2).inst
          (.lam (.const vNameNat []) (.lam ret s)) 1)
        (((T.inst (.lam (.const vNameNat []) ret) 3).inst z 2).inst
          (.lam (.const vNameNat []) (.lam ret s)) 1) := fun h => by
    have h1 := m4_subst (.succ (.succ (.succ (.zero hMot)))) h
    have h2 := m4_subst (.succ (.succ (.zero hz1))) h1
    have h3 := m4_subst (.succ (.zero hs1)) h2
    simpa [HasTypeCastB, VExpr.inst] using h3
  have hRecCtxN : ∀ (Γ : List VExpr) (m z0 sv arg : VExpr),
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ m
        (.forallE (.const vNameNat []) (.sort (.succ .zero))) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ z0
        (.app m (.const vNameNatZero [])) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ sv
        (.forallE (.const vNameNat [])
          (.forallE (.app (m.liftN 1 0) (.bvar 0))
            (.app (m.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))))) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ arg (.const vNameNat []) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
        (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, z0, sv, arg]) (.app m arg) := by
    intro Γ m z0 sv arg hm hz0 hsv harg
    have h0 := hRecN Γ
    dsimp [m4NatRecTy0, VExpr.instL, VLevel.inst] at h0
    have h1 := IsDefEqCastB.appDF h0 hm
    simp [VExpr.inst, VExpr.liftN_zero] at h1
    have h2 := IsDefEqCastB.appDF h1 hz0
    have hM01 : (m.liftN 2 0).inst z0 1 = m.liftN 1 0 :=
      VExpr.inst_liftN_ge m z0 1 0 1 (by decide) (by decide)
    have hM02 : (m.liftN 3 0).inst z0 2 = m.liftN 2 0 :=
      VExpr.inst_liftN_ge m z0 2 0 2 (by decide) (by decide)
    simp [VExpr.inst, hM01, hM02] at h2
    have h3 := IsDefEqCastB.appDF h2 hsv
    have hM11 : (m.liftN 2 0).inst sv 1 = m.liftN 1 0 :=
      VExpr.inst_liftN_ge m sv 1 0 1 (by decide) (by decide)
    simp [VExpr.inst, hM11] at h3
    have h4 := IsDefEqCastB.appDF h3 harg
    simpa [HasTypeCastB, VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
      VExpr.liftN_liftN_same, VExpr.inst_liftN] using h4
  refine ⟨?_, ?_, ?_⟩
  · have hEx0 := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := m4ArbEnv)
      (oneCtor := m4ArbOc) (U := U) (v := v) (Γ := []) (ls := [.succ .zero])
      (m4_env3_le_env.2 _ hE3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) rfl
      (fun l hl => by simp at hl; subst hl; trivial)
      (by simpa [VLevel.eval] using hB34.2 _ _ hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hEx0' : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (.lam Tm (.lam Tz (.lam Ts (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
          [.bvar 2, .bvar 1, .bvar 0, .const vNameNatZero []]))))
        (.lam Tm (.lam Tz (.lam Ts (.bvar 1))))
        (.forallE Tm (.forallE Tz (.forallE Ts (.app (.bvar 2) (.const vNameNatZero []))))) := by
      simpa [natIotaZeroDfB, Tm, Tz, Ts, VExpr.apps, List.foldl, VExpr.instL, VLevel.inst] using
        hEx0
    have hLb : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Ts, Tz, Tm]
        (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
          [.bvar 2, .bvar 1, .bvar 0, .const vNameNatZero []])
        (.app (.bvar 2) (.const vNameNatZero [])) :=
      hRecCtxN [Ts, Tz, Tm] (.bvar 2) (.bvar 1) (.bvar 0) (.const vNameNatZero [])
        (by
          simpa [HasTypeCastB, Tm, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := [Ts, Tz, Tm]) (.succ (.succ .zero)))
        (by
          simpa [HasTypeCastB, Tz, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := [Ts, Tz, Tm]) (.succ .zero))
        (by simpa [HasTypeCastB, Ts, VExpr.liftN] using IsDefEqCastB.bvar (Γ := [Ts, Tz, Tm]) .zero)
        (m4_c0 hBL hE3.2.1 hB3.2.1)
    have hRb : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [Ts, Tz, Tm]
        (.bvar 1) (.app (.bvar 2) (.const vNameNatZero [])) := by
      simpa [HasTypeCastB, Tz, VExpr.liftN] using
        IsDefEqCastB.bvar (Γ := [Ts, Tz, Tm]) (.succ .zero)
    exact .defeq hB1 (hBetaM [] (.const vNameNatZero []) (m4_c0 hBL hE3.2.1 hB3.2.1)) (by
      simpa [VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
        m4_inst_closed0 hCl, m4_liftN_closed0 hCl, m4_inst_closed0 hZCl,
        m4_liftN_closed0 hZCl, m4_inst_closed0 hSCl, m4_liftN_closed0 hSCl,
        m4_inst_closed0 hMCl, m4_liftN_closed0 hMCl] using hPeel3 hEx0' hLb hRb)
  · intro k hk
    have h4 := hRecCtxN [] (.lam (.const vNameNat []) ret) z
      (.lam (.const vNameNat []) (.lam ret s)) k hMot hz'
      (by simpa [HasTypeCastB, VExpr.liftN, VExpr.liftN_closed hCl1] using hs') hk
    exact .defeq hB1 (hBetaM [] k hk) h4
  · intro k hk
    have hEx1 := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := m4ArbEnv)
      (oneCtor := m4ArbOc) (U := U) (v := v) (Γ := []) (ls := [.succ .zero])
      (m4_env3_le_env.2 _ hE3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) rfl
      (fun l hl => by simp at hl; subst hl; trivial)
      (by simpa [VLevel.eval] using hB34.2 _ _ hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    have hEx1' : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (.lam Tm (.lam Tz (.lam Ts (.lam (.const vNameNat [])
          (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
            [.bvar 3, .bvar 2, .bvar 1, .app (.const vNameNatSucc []) (.bvar 0)])))))
        (.lam Tm (.lam Tz (.lam Ts (.lam (.const vNameNat [])
          (.app (.app (.bvar 1) (.bvar 0))
            (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
              [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))))))
        (.forallE Tm (.forallE Tz (.forallE Ts (.forallE (.const vNameNat [])
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))))))) := by
      simpa [natIotaSuccDfB, Tm, Tz, Ts, VExpr.apps, List.foldl, VExpr.instL, VLevel.inst] using
        hEx1
    let Γk := [VExpr.const vNameNat [], Ts, Tz, Tm]
    have hRecK : ∀ arg, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γk
        arg (.const vNameNat []) →
        HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γk
          (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [.bvar 3, .bvar 2, .bvar 1, arg])
          (.app (.bvar 3) arg) := fun arg harg =>
      hRecCtxN Γk (.bvar 3) (.bvar 2) (.bvar 1) arg
        (by
          simpa [HasTypeCastB, Γk, Tm, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := Γk) (.succ (.succ (.succ .zero))))
        (by
          simpa [HasTypeCastB, Γk, Tz, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := Γk) (.succ (.succ .zero)))
        (by
          simpa [HasTypeCastB, Γk, Ts, VExpr.liftN] using
            IsDefEqCastB.bvar (Γ := Γk) (.succ .zero)) harg
    have hSK : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γk
        (.app (.const vNameNatSucc []) (.bvar 0)) (.const vNameNat []) := by
      simpa [HasTypeCastB, VExpr.inst] using
        IsDefEqCastB.appDF (m4_c0 hBL hE3.2.2.1 hB3.2.2.1) (IsDefEqCastB.bvar (Γ := Γk) .zero)
    have hLb := hRecK _ hSK
    have hRb : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γk
        (.app (.app (.bvar 1) (.bvar 0))
          (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))
        (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) := by
      have hBv1 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γk (.bvar 1)
          (.forallE (.const vNameNat [])
            (.forallE (.app (.bvar 4) (.bvar 0))
              (.app (.bvar 5) (.app (.const vNameNatSucc []) (.bvar 1))))) := by
        simpa [HasTypeCastB, Γk, Ts, VExpr.liftN] using IsDefEqCastB.bvar (Γ := Γk) (.succ .zero)
      have hA1 := IsDefEqCastB.appDF hBv1 (IsDefEqCastB.bvar (Γ := Γk) .zero)
      simp only [VExpr.inst, VExpr.liftN] at hA1
      simpa [HasTypeCastB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
        IsDefEqCastB.appDF hA1 (hRecK (.bvar 0) (IsDefEqCastB.bvar (Γ := Γk) .zero))
    have hP3 := hPeel3 hEx1' (.lamDF hB1 (hNatC _) hLb) (.lamDF hB1 (hNatC _) hRb)
    have hP4 := m4_peel1 hB1 (hNatC []) (by simpa [VExpr.inst] using hP3)
      (hSub3X hLb) (hSub3X hRb) hk
    have hKCl := (hk.closedN hEnvCl).1
    exact .defeq hB1 (hBetaM [] (.app (.const vNameNatSucc []) k) (by
      simpa [HasTypeCastB, VExpr.inst] using
        IsDefEqCastB.appDF (m4_c0 hBL hE3.2.2.1 hB3.2.2.1) hk)) (by
      simpa [VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
        m4_inst_closed0 hCl, m4_liftN_closed0 hCl, m4_inst_closed0 hZCl,
        m4_liftN_closed0 hZCl, m4_inst_closed0 hSCl, m4_liftN_closed0 hSCl,
        m4_inst_closed0 hMCl, m4_liftN_closed0 hMCl, m4_inst_closed0 hKCl,
        m4_liftN_closed0 hKCl, hSInst, hSLift] using hP4)

private theorem m4_ops_eval_in_env {bud : VBudget} (hBL : m4ArbBud.LE bud)
    (U : Nat) (v : Nat → Nat) :
    (∀ n : Nat, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (m4TrBinNat n) (.const m4NameBinNat [])) ∧
    (∀ n : Nat, IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (m4ExprIsBZero (m4TrBinNat n)) (trNatLit (if n = 0 then 1 else 0)) (.const vNameNat [])) ∧
    (∀ n : Nat, IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (m4ExprBinTail (m4TrBinNat n)) (m4TrBinNat (n / 2)) (.const m4NameBinNat [])) ∧
    (∀ n : Nat, IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (m4ExprBinBit0 (m4TrBinNat n)) (trNatLit (n % 2)) (.const vNameNat [])) ∧
    (∀ k n : Nat, IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (m4ExprBinShiftR (trNatLit k) (m4TrBinNat n)) (m4TrBinNat (n / 2 ^ k))
      (.const m4NameBinNat [])) ∧
    (∀ (c : Nat) (t e : VExpr),
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] t (.const vNameNat []) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] e (.const vNameNat []) →
      e.ClosedN 0 →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprNatIfZero (trNatLit c) t e) (if c = 0 then t else e) (.const vNameNat [])) ∧
    (∀ {a b : VExpr},
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] a b (.const m4NameBinNat []) →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprIsBZero a) (m4ExprIsBZero b) (.const vNameNat [])) ∧
    (∀ {a b : VExpr},
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] a b (.const m4NameBinNat []) →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprBinTail a) (m4ExprBinTail b) (.const m4NameBinNat [])) ∧
    (∀ {a b : VExpr},
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] a b (.const m4NameBinNat []) →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprBinBit0 a) (m4ExprBinBit0 b) (.const vNameNat [])) ∧
    (∀ (k : Nat) {a b : VExpr},
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] a b (.const m4NameBinNat []) →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprBinShiftR (trNatLit k) a) (m4ExprBinShiftR (trNatLit k) b)
        (.const m4NameBinNat [])) ∧
    (∀ {c1 c2 t e : VExpr},
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] c1 c2 (.const vNameNat []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v [.const vNameNat []] t (.const vNameNat []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v [.const vNameNat []] e (.const vNameNat []) →
      t.ClosedN 0 → e.ClosedN 0 →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprNatIfZero c1 t e) (m4ExprNatIfZero c2 t e) (.const vNameNat [])) := by
  have hE3 := m4_arEnv3_lookups
  have hB3 := m4_arBud3_lookups
  have hB1 : ((VLevel.succ .zero).eval v) ≤ 8 := by simp [VLevel.eval]
  have hNatT : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      (.const vNameNat []) (.sort (.succ .zero)) := fun _ => m4_c0 hBL hE3.1 hB3.1
  have hBnT : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      (.const m4NameBinNat []) (.sort (.succ .zero)) := fun _ =>
    m4_c0 hBL hE3.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.1
  have hNL : ∀ {Γ} (n : Nat),
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ (trNatLit n) (.const vNameNat []) :=
    fun n => m4_liftB3_to_cast8 hBL (m4_trNatLit_hasTypeB hE3.2.1 hE3.2.2.1 hB3.2.1 hB3.2.2.1 n)
  have hBinTB : ∀ n, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v [] (m4TrBinNat n)
      (.const m4NameBinNat []) := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero =>
        unfold m4TrBinNat
        exact m4_hasTypeB_const0 hE3.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.1
      | succ m =>
        unfold m4TrBinNat
        have hlt := Nat.div_lt_self (Nat.zero_lt_succ m) (by decide : 1 < 2)
        split
        · simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF
            (m4_hasTypeB_const0 hE3.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.1) (ih _ hlt)
        · simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF
            (m4_hasTypeB_const0 hE3.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.1) (ih _ hlt)
  have hBinT : ∀ n, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (m4TrBinNat n) (.const m4NameBinNat []) := fun n => m4_liftB3_to_cast8 hBL (hBinTB n)
  have hTyOps := m4_expr_typing_helpers U (v := v)
  have hCongr1 : ∀ {A B body a b : VExpr}, B.ClosedN 0 →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] A (.sort (.succ .zero)) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [A] body B →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] a b A →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] (body.inst a 0) (body.inst b 0) B :=
    fun hClB hAT hBody hab => by
      have h1 := IsDefEqCastB.beta hB1 hAT hBody (IsDefEqCastB.refl_l hab)
      have h2 := IsDefEqCastB.beta hB1 hAT hBody (IsDefEqCastB.refl_r hab)
      have hApp := IsDefEqCastB.appDF (.lamDF hB1 hAT hBody) hab
      rw [VExpr.inst_closed hClB] at h1 h2 hApp
      exact .trans (.symm h1) (.trans hApp h2)
  have hCongrIsZ : ∀ {a b : VExpr},
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] a b (.const m4NameBinNat []) →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprIsBZero a) (m4ExprIsBZero b) (.const vNameNat []) := fun hab => by
    simpa [m4ExprIsBZero, VExpr.apps, VExpr.inst, trNatLit_inst, VExpr.liftN_zero] using
      hCongr1 (A := .const m4NameBinNat []) (B := .const vNameNat [])
        (body := m4ExprIsBZero (.bvar 0)) trivial (hBnT [])
        (m4_liftB3_to_cast8 hBL (hTyOps.2.1 [.const m4NameBinNat []] (.bvar 0) (.bvar .zero)).1) hab
  have hCongrTail : ∀ {a b : VExpr},
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] a b (.const m4NameBinNat []) →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprBinTail a) (m4ExprBinTail b) (.const m4NameBinNat []) := fun hab => by
    simpa [m4ExprBinTail, VExpr.apps, VExpr.inst, VExpr.liftN_zero] using
      hCongr1 (A := .const m4NameBinNat []) (B := .const m4NameBinNat [])
        (body := m4ExprBinTail (.bvar 0)) trivial (hBnT [])
        (m4_liftB3_to_cast8 hBL
          (hTyOps.2.1 [.const m4NameBinNat []] (.bvar 0) (.bvar .zero)).2.1) hab
  have hCongrBit0 : ∀ {a b : VExpr},
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] a b (.const m4NameBinNat []) →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprBinBit0 a) (m4ExprBinBit0 b) (.const vNameNat []) := fun hab => by
    simpa [m4ExprBinBit0, VExpr.apps, VExpr.inst, trNatLit_inst, VExpr.liftN_zero] using
      hCongr1 (A := .const m4NameBinNat []) (B := .const vNameNat [])
        (body := m4ExprBinBit0 (.bvar 0)) trivial (hBnT [])
        (m4_liftB3_to_cast8 hBL
          (hTyOps.2.1 [.const m4NameBinNat []] (.bvar 0) (.bvar .zero)).2.2) hab
  have hCongrShift : ∀ (k : Nat) {a b : VExpr},
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] a b (.const m4NameBinNat []) →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprBinShiftR (trNatLit k) a) (m4ExprBinShiftR (trNatLit k) b)
        (.const m4NameBinNat []) := by
    intro k a b hab
    simpa [m4ExprBinShiftR, m4ExprBinTail, VExpr.apps, VExpr.inst, trNatLit_inst,
      VExpr.liftN_zero] using
      hCongr1 (A := .const m4NameBinNat []) (B := .const m4NameBinNat [])
        (body := m4ExprBinShiftR (trNatLit k) (.bvar 0)) trivial (hBnT [])
        (m4_liftB3_to_cast8 hBL (hTyOps.2.2.1 [.const m4NameBinNat []] (trNatLit k) (.bvar 0)
          (m4_trNatLit_hasTypeB hE3.2.1 hE3.2.2.1 hB3.2.1 hB3.2.2.1 k) (.bvar .zero))) hab
  have hCongrIfZ : ∀ {c1 c2 t e : VExpr},
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] c1 c2 (.const vNameNat []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v [.const vNameNat []] t (.const vNameNat []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v [.const vNameNat []] e (.const vNameNat []) →
      t.ClosedN 0 → e.ClosedN 0 →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprNatIfZero c1 t e) (m4ExprNatIfZero c2 t e) (.const vNameNat []) := by
    intro c1 c2 t e hc ht he hClt hCle
    have hCle2 : e.ClosedN 2 := VExpr.closedN_mono (by decide) hCle
    simpa [m4ExprNatIfZero, VExpr.apps, VExpr.inst, VExpr.liftN_zero, VExpr.liftN_closed hCle,
      VExpr.inst_closed hClt, VExpr.inst_closed hCle, VExpr.inst_closed hCle2] using
      hCongr1 (A := .const vNameNat []) (B := .const vNameNat [])
        (body := m4ExprNatIfZero (.bvar 0) t e) trivial (hNatT [])
        (m4_liftB3_to_cast8 hBL (hTyOps.2.2.2 [.const vNameNat []] (.bvar 0) t e
          (.bvar .zero) ht he hCle)) hc
  have hIsZEv : ∀ n : Nat,
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprIsBZero (m4TrBinNat n))
        (trNatLit (if n = 0 then 1 else 0)) (.const vNameNat []) := by
    intro n
    obtain ⟨h0, hB0, hB1r⟩ := m4_iota_bin_eval hBL (.const vNameNat []) (trNatLit 1)
      (trNatLit 0) (trNatLit 0) trivial hNatT (hNL 1) (hNL 0) (hNL 0)
    cases n with
    | zero => simpa [m4ExprIsBZero, m4TrBinNat] using h0
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hsub := hBinT ((m + 1) / 2)
      have hrecT := m4_liftB3_to_cast8 hBL (hTyOps.2.1 [] _ (hBinTB ((m + 1) / 2))).1
      have hBeta0 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
          (.app (.app (.lam (.const m4NameBinNat []) (.lam (.const vNameNat []) (trNatLit 0)))
            (m4TrBinNat ((m + 1) / 2))) (m4ExprIsBZero (m4TrBinNat ((m + 1) / 2))))
          (trNatLit 0) (.const vNameNat []) :=
        .trans (by
          simpa [VExpr.inst, trNatLit_inst] using IsDefEqCastB.appDF
            (IsDefEqCastB.beta hB1 (hBnT []) (.lamDF hB1 (hNatT _) (hNL 0)) hsub) hrecT)
          (by
            simpa [VExpr.inst, trNatLit_inst] using
              IsDefEqCastB.beta hB1 (hNatT []) (hNL 0) hrecT)
      unfold m4TrBinNat; split
      · exact .trans (hB0 _ hsub) hBeta0
      · exact .trans (hB1r _ hsub) hBeta0
  have hTailEv : ∀ n : Nat,
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprBinTail (m4TrBinNat n)) (m4TrBinNat (n / 2)) (.const m4NameBinNat []) := by
    intro n
    obtain ⟨h0, hB0, hB1r⟩ := m4_iota_bin_eval hBL (.const m4NameBinNat [])
      (.const m4NameBinZero []) (.bvar 1) (.bvar 1) trivial hBnT
      (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.1)
      (.bvar (.succ .zero)) (.bvar (.succ .zero))
    cases n with
    | zero => simpa [m4ExprBinTail, m4TrBinNat] using h0
    | succ m =>
      have hsub := hBinT ((m + 1) / 2)
      have hrecT := m4_liftB3_to_cast8 hBL (hTyOps.2.1 [] _ (hBinTB ((m + 1) / 2))).2.1
      have hSubCl := (m4TrBinNat_wf ((m + 1) / 2)).2
      have hSubW : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
          [.const m4NameBinNat []] (m4TrBinNat ((m + 1) / 2)) (.const m4NameBinNat []) := by
        simpa [HasTypeCastB, m4_liftN_closed0 hSubCl, VExpr.liftN] using
          m4_liftN (by simpa using CtxLift.zero (Γ := []) (Δ := [.const m4NameBinNat []]) rfl) hsub
      have hBetaT1 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
          (.app (.app (.lam (.const m4NameBinNat []) (.lam (.const m4NameBinNat []) (.bvar 1)))
            (m4TrBinNat ((m + 1) / 2))) (m4ExprBinTail (m4TrBinNat ((m + 1) / 2))))
          (.app (.lam (.const m4NameBinNat []) (m4TrBinNat ((m + 1) / 2)))
            (m4ExprBinTail (m4TrBinNat ((m + 1) / 2)))) (.const m4NameBinNat []) := by
        have hB := IsDefEqCastB.beta hB1 (hBnT [])
          (.lamDF hB1 (hBnT _)
            (IsDefEqCastB.bvar (Γ := [.const m4NameBinNat [], .const m4NameBinNat []])
              (.succ .zero))) hsub
        simpa [VExpr.inst, VExpr.liftN, m4_liftN_closed0 hSubCl, VExpr.liftN_zero] using
          IsDefEqCastB.appDF hB hrecT
      have hBetaT2 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
          (.app (.lam (.const m4NameBinNat []) (m4TrBinNat ((m + 1) / 2)))
            (m4ExprBinTail (m4TrBinNat ((m + 1) / 2))))
          (m4TrBinNat ((m + 1) / 2)) (.const m4NameBinNat []) := by
        simpa [VExpr.inst, m4_inst_closed0 hSubCl] using IsDefEqCastB.beta hB1 (hBnT []) hSubW hrecT
      have hBetaT := IsDefEqCastB.trans hBetaT1 hBetaT2
      unfold m4ExprBinTail at hBetaT
      have hUnf : m4TrBinNat (m + 1) =
          if ((m + 1) % 2 == 0) then .app (.const m4NameBinB0 []) (m4TrBinNat ((m + 1) / 2))
          else .app (.const m4NameBinB1 []) (m4TrBinNat ((m + 1) / 2)) := by
        conv => lhs; unfold m4TrBinNat
      rw [hUnf]; split
      · exact .trans (hB0 _ hsub) hBetaT
      · exact .trans (hB1r _ hsub) hBetaT
  have hBit0Ev : ∀ n : Nat,
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprBinBit0 (m4TrBinNat n)) (trNatLit (n % 2)) (.const vNameNat []) := by
    intro n
    obtain ⟨h0, hB0, hB1r⟩ := m4_iota_bin_eval hBL (.const vNameNat []) (trNatLit 0)
      (trNatLit 0) (trNatLit 1) trivial hNatT (hNL 0) (hNL 0) (hNL 1)
    cases n with
    | zero => simpa [m4ExprBinBit0, m4TrBinNat] using h0
    | succ m =>
      have hsub := hBinT ((m + 1) / 2)
      have hrecT := m4_liftB3_to_cast8 hBL (hTyOps.2.1 [] _ (hBinTB ((m + 1) / 2))).2.2
      have hBetaK : ∀ k, IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
          (.app (.app (.lam (.const m4NameBinNat []) (.lam (.const vNameNat []) (trNatLit k)))
            (m4TrBinNat ((m + 1) / 2))) (m4ExprBinBit0 (m4TrBinNat ((m + 1) / 2))))
          (trNatLit k) (.const vNameNat []) := fun k =>
        .trans (by
          simpa [VExpr.inst, trNatLit_inst] using IsDefEqCastB.appDF
            (IsDefEqCastB.beta hB1 (hBnT []) (.lamDF hB1 (hNatT _) (hNL k)) hsub) hrecT)
          (by
            simpa [VExpr.inst, trNatLit_inst] using
              IsDefEqCastB.beta hB1 (hNatT []) (hNL k) hrecT)
      unfold m4TrBinNat; split
      · rename_i hev; rw [beq_iff_eq.mp hev]; exact .trans (hB0 _ hsub) (hBetaK 0)
      · rename_i hodd
        have hmod : (m + 1) % 2 = 1 := by
          have : (m + 1) % 2 ≠ 0 := fun h => hodd (beq_iff_eq.mpr h); omega
        rw [hmod]; exact .trans (hB1r _ hsub) (hBetaK 1)
  have hShiftEv : ∀ k n : Nat,
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprBinShiftR (trNatLit k) (m4TrBinNat n)) (m4TrBinNat (n / 2 ^ k))
        (.const m4NameBinNat []) := by
    let fnTy := VExpr.forallE (.const m4NameBinNat []) (.const m4NameBinNat [])
    have hFnT : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
        fnTy (.sort (.succ .zero)) := fun Γ =>
      m4_piSortC hB1 hB1 (by simp [VLevel.eval]) (fun _ => by simp [VLevel.eval]) (hBnT Γ) (hBnT _)
    have hZ : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (.lam (.const m4NameBinNat []) (.bvar 0)) fnTy := .lamDF hB1 (hBnT []) (.bvar .zero)
    have hS : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [fnTy, .const vNameNat []]
        (.lam (.const m4NameBinNat []) (.app (.bvar 1) (m4ExprBinTail (.bvar 0)))) fnTy :=
      .lamDF hB1 (hBnT _) (by
        have hBv1 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
            [.const m4NameBinNat [], fnTy, .const vNameNat []] (.bvar 1) fnTy := by
          simpa [HasTypeCastB, fnTy, VExpr.liftN] using IsDefEqCastB.bvar
            (Γ := [.const m4NameBinNat [], fnTy, .const vNameNat []]) (.succ .zero)
        simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hBv1
          (m4_liftB3_to_cast8 hBL (hTyOps.2.1 [.const m4NameBinNat [], fnTy, .const vNameNat []]
            (.bvar 0) (IsDefEqB.bvar .zero)).2.1))
    obtain ⟨hN0, hNRecT, hNS⟩ := m4_iota_nat_eval hBL fnTy (.lam (.const m4NameBinNat []) (.bvar 0))
      (.lam (.const m4NameBinNat []) (.app (.bvar 1) (m4ExprBinTail (.bvar 0))))
      ⟨trivial, trivial⟩ hFnT hZ hS
    intro k
    induction k with
    | zero =>
      intro n
      simpa [m4ExprBinShiftR, trNatLit, vNatZero, VExpr.inst, VExpr.liftN_zero] using
        IsDefEqCastB.trans (IsDefEqCastB.appDF hN0 (hBinT n))
          (IsDefEqCastB.beta hB1 (hBnT []) (.bvar .zero) (hBinT n))
    | succ k ih =>
      intro n
      have hRecKT := hNRecT (trNatLit k) (hNL k)
      have hClR := (hRecKT.closedN m4ArbEnv_wfStd3CastB7.closed).1
      have hW := m4_liftN
        (by simpa using CtxLift.zero (Γ := []) (Δ := [.const m4NameBinNat []]) rfl) hRecKT
      simp only [m4_liftN_closed0 hClR, fnTy, VExpr.liftN] at hW
      have hS1 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [fnTy]
          (.lam (.const m4NameBinNat []) (.app (.bvar 1) (m4ExprBinTail (.bvar 0)))) fnTy := by
        simpa [HasTypeCastB, fnTy, m4ExprBinTail, VExpr.apps, VExpr.inst] using
          m4_subst (.succ (.zero (hNL k))) hS
      have h1 := IsDefEqCastB.appDF (hNS (trNatLit k) (hNL k)) (hBinT n)
      have h2 := IsDefEqCastB.appDF (IsDefEqCastB.appDF
        (IsDefEqCastB.beta hB1 (hNatT []) (.lamDF hB1 (hFnT _) hS) (hNL k)) hRecKT) (hBinT n)
      have h3 := IsDefEqCastB.appDF (IsDefEqCastB.beta hB1 (hFnT []) hS1 hRecKT) (hBinT n)
      have h4 := IsDefEqCastB.beta hB1 (hBnT []) (by
        simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hW
          (m4_liftB3_to_cast8 hBL (hTyOps.2.1 [.const m4NameBinNat []] (.bvar 0)
            (IsDefEqB.bvar .zero)).2.1)) (hBinT n)
      have hMid : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
          (m4ExprBinShiftR (trNatLit (k + 1)) (m4TrBinNat n))
          (m4ExprBinShiftR (trNatLit k) (m4ExprBinTail (m4TrBinNat n)))
          (.const m4NameBinNat []) := by
        simp [m4ExprBinShiftR, trNatLit, vNatSucc, fnTy, m4ExprBinTail, VExpr.apps,
          VExpr.inst, VExpr.liftN, VExpr.liftN_zero, trNatLit_inst, trNatLit_liftN]
          at h1 h2 h3 h4 ⊢
        exact .trans h1 (.trans h2 (.trans h3 h4))
      have hNext := IsDefEqCastB.trans hMid (.trans (hCongrShift k (hTailEv n)) (ih (n / 2)))
      rwa [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ] at hNext
  have hIfZEv : ∀ (c : Nat) (t e : VExpr),
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] t (.const vNameNat []) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] e (.const vNameNat []) →
      e.ClosedN 0 →
      IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprNatIfZero (trNatLit c) t e) (if c = 0 then t else e) (.const vNameNat []) := by
    intro c t e ht he hCle
    have hE2 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
        [.const vNameNat [], .const vNameNat []] (e.liftN 2 0) (.const vNameNat []) := by
      simpa [HasTypeCastB, VExpr.liftN] using m4_liftN
        (by simpa using CtxLift.zero (Γ := []) (Δ := [.const vNameNat [], .const vNameNat []]) rfl)
        he
    obtain ⟨h0, hRecT, hS⟩ := m4_iota_nat_eval hBL (.const vNameNat []) t (e.liftN 2 0)
      trivial hNatT ht hE2
    cases c with
    | zero => simpa [m4ExprNatIfZero, trNatLit, vNatZero] using h0
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hE1 : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v
          [.const vNameNat []] e (.const vNameNat []) := by
        have h := m4_liftN
          (by simpa using CtxLift.zero (Γ := []) (Δ := [.const vNameNat []]) rfl) he
        simpa [HasTypeCastB, m4_liftN_closed0 hCle, VExpr.liftN] using h
      have hRecKT := hRecT (trNatLit k) (hNL k)
      have hApp : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
          (.app (.app (.lam (.const vNameNat []) (.lam (.const vNameNat []) (e.liftN 2 0)))
            (trNatLit k)) (m4ExprNatIfZero (trNatLit k) t e))
          (.app (.lam (.const vNameNat []) e) (m4ExprNatIfZero (trNatLit k) t e))
          (.const vNameNat []) := by
        have h := IsDefEqCastB.appDF
          (IsDefEqCastB.beta hB1 (hNatT []) (.lamDF hB1 (hNatT _) hE2) (hNL k)) hRecKT
        simpa [m4ExprNatIfZero, VExpr.inst, m4_liftN_closed0 hCle, m4_inst_closed0 hCle] using h
      have hb2 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
          (.app (.lam (.const vNameNat []) e) (m4ExprNatIfZero (trNatLit k) t e))
          e (.const vNameNat []) := by
        simpa [m4ExprNatIfZero, VExpr.inst, m4_inst_closed0 hCle] using
          IsDefEqCastB.beta hB1 (hNatT []) hE1 hRecKT
      exact .trans (by simpa [m4ExprNatIfZero, trNatLit, vNatSucc] using hS (trNatLit k) (hNL k))
        (.trans hApp hb2)
  exact ⟨hBinT, hIsZEv, hTailEv, hBit0Ev, hShiftEv, hIfZEv,
    hCongrIsZ, hCongrTail, hCongrBit0, hCongrShift, hCongrIfZ⟩

public section

/-- **Universal Symbolic Reduction of `m4EvalNativeBinRc` in `m4ArbEnv`:**
for **ALL** `(symNat, b0Nat, b1Nat, workCap)` (with ZERO unfolding of `b0Nat`/`b1Nat`!),
`m4EvalRcApp symNat b0Nat b1Nat workCap` is 19-rule `IsDefEqCastB`-equal in `m4ArbEnv` to
`trNatLit (m4EvalRcSpec b0Nat b1Nat)` at type `UInt64`! -/
theorem m4_evalRc_reduces_in_env {bud : VBudget} (hBL : m4ArbBud.LE bud)
    (U : Nat) (v : Nat → Nat) (symNat b0Nat b1Nat workCap : Nat) :
    IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (m4EvalRcApp symNat b0Nat b1Nat workCap)
      (trNatLit (m4EvalRcSpec b0Nat b1Nat)) (.const vNameUInt64W []) := by
  have hE3 := m4_arEnv3_lookups
  have hB3 := m4_arBud3_lookups
  have hB34 := m4_bud3_le_of_le hBL
  have hB0 : ((VLevel.zero).eval v) ≤ 8 := by simp [VLevel.eval]
  have hB1 : ((VLevel.succ .zero).eval v) ≤ 8 := by simp [VLevel.eval]
  have hNL : ∀ {Γ} (n : Nat),
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ (trNatLit n) (.const vNameNat []) :=
    fun n => m4_liftB3_to_cast8 hBL (m4_trNatLit_hasTypeB hE3.2.1 hE3.2.2.1 hB3.2.1 hB3.2.2.1 n)
  have hNLB : ∀ {Γ} (n : Nat),
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ (trNatLit n) (.const vNameNat []) :=
    fun n => m4_trNatLit_hasTypeB hE3.2.1 hE3.2.2.1 hB3.2.1 hB3.2.2.1 n
  obtain ⟨hBinT, hIsZEv, hTailEv, hBit0Ev, hShiftEv, hIfZEv,
    hCongrIsZ, hCongrTail, hCongrBit0, hCongrShift, hCongrIfZ⟩ := m4_ops_eval_in_env hBL U v
  have hBaT : ∀ n, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (m4TrBinBA n) (.const m4NameBinBA []) := fun n => by
    simpa [HasTypeCastB, m4TrBinBA, VExpr.inst] using
      IsDefEqCastB.appDF (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (hBinT n)
  have hSymT : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (vSymExpr symNat) (.const vNameString []) := by
    simpa [HasTypeCastB, vSymExpr, VExpr.inst] using
      IsDefEqCastB.appDF (m4_c0 hBL hE3.2.2.2.2.2.1 hB3.2.2.2.2.2.1) (hNL symNat)
  have hUeq : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) := by
    simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
      IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := m4ArbEnv)
        (oneCtor := m4ArbOc) (U := U) (v := v) (Γ := []) (ls := [])
        (m4_env3_le_env.2 _ hE3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) rfl (fun _ h => nomatch h)
        (hB34.2 _ _ hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hWT : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (trNatLit workCap) (.const vNameUInt64W []) := .defeq hB1 (.symm hUeq) (hNL workCap)
  have hSCl := (vSymExpr_wf 0 0 symNat).2
  have hB0Cl : (m4TrBinBA b0Nat).ClosedN 0 := ⟨trivial, (m4TrBinNat_wf b0Nat).2⟩
  have hB1Cl : (m4TrBinBA b1Nat).ClosedN 0 := ⟨trivial, (m4TrBinNat_wf b1Nat).2⟩
  have hWCl := (trNatLit_wf 0 0 workCap).2
  have hWpArgT : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (VExpr.apps (.const m4NameArbWpMk [])
        [vSymExpr symNat, m4TrBinBA b0Nat, m4TrBinBA b1Nat, trNatLit workCap])
      (VExpr.apps (.const m4NameArbWp [])
        [vSymExpr symNat, m4TrBinBA b0Nat, m4TrBinBA b1Nat, trNatLit workCap]) := by
    simpa [HasTypeCastB, m4ArbWpMkTy, VExpr.apps, VExpr.inst, VExpr.liftN,
      VExpr.liftN_zero, m4_liftN_closed0 hSCl, m4_liftN_closed0 hB0Cl,
      m4_liftN_closed0 hB1Cl, m4_liftN_closed0 hWCl, m4_inst_closed0 hSCl,
      m4_inst_closed0 hB0Cl, m4_inst_closed0 hB1Cl, m4_inst_closed0 hWCl] using
      IsDefEqCastB.appDF (IsDefEqCastB.appDF (IsDefEqCastB.appDF (IsDefEqCastB.appDF
        (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        hSymT) (hBaT b0Nat)) (hBaT b1Nat)) hWT
  have hDelta : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (.const m4NameEvalRc []) m4EvalRcVal m4EvalRcTy := by
    have hMem : m4ArbEnv.defeqs m4EvalRcDf := Or.inr rfl
    have hOk : bud.okDefEq m4EvalRcDf [] :=
      hBL.2 m4EvalRcDf [] (by dsimp only [m4ArbBud, budAddDefn]; rw [ite_eq_left rfl]; trivial)
    have hValInst : m4EvalRcVal.instL [] = m4EvalRcVal :=
      VExpr.instL_id (U := 0) (VExpr.wf_of_wfBool (U := 0) (n := 0) (by
        simp [VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool, VLevel.wfBool, m4EvalRcVal,
          m4ExprNatIfZero, m4ExprIsBZero, m4ExprBinTail, m4ExprBinBit0, m4ExprBinShiftR,
          m4ExprBaVal, VExpr.apps, trNatLit_liftN, trNatLit_levelWFBool,
          trNatLit_closedNBool])).1
    have hTyInst : m4EvalRcTy.instL [] = m4EvalRcTy := rfl
    have hEx := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := m4ArbEnv)
      (oneCtor := m4ArbOc) (U := U) (v := v) (Γ := []) (ls := []) hMem rfl
      (fun _ h => nomatch h) hOk
    dsimp only [m4EvalRcDf] at hEx
    rw [hValInst, hTyInst] at hEx; exact hEx
  have hAppDelta : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (m4EvalRcApp symNat b0Nat b1Nat workCap)
      (VExpr.apps m4EvalRcVal
        [vSymExpr symNat, m4TrBinBA b0Nat, m4TrBinBA b1Nat, trNatLit workCap,
         VExpr.apps (.const m4NameArbWpMk [])
           [vSymExpr symNat, m4TrBinBA b0Nat, m4TrBinBA b1Nat, trNatLit workCap]])
      (.const vNameUInt64W []) := by
    have hD4 := IsDefEqCastB.appDF (IsDefEqCastB.appDF (IsDefEqCastB.appDF
      (IsDefEqCastB.appDF hDelta hSymT) (hBaT b0Nat)) (hBaT b1Nat)) hWT
    simp [VExpr.apps, VExpr.inst,
      m4_liftN_closed0 hSCl, m4_liftN_closed0 hB0Cl, m4_liftN_closed0 hB1Cl,
      m4_liftN_closed0 hWCl, m4_inst_closed0 hSCl, m4_inst_closed0 hB0Cl,
      m4_inst_closed0 hB1Cl] at hD4
    have hWpArgT' : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (VExpr.apps (.const m4NameArbWpMk [])
          [vSymExpr symNat, m4TrBinBA b0Nat, m4TrBinBA b1Nat, trNatLit workCap])
        (.app (.app (.app (.app (.const m4NameArbWp []) (vSymExpr symNat))
          (m4TrBinBA b0Nat)) (m4TrBinBA b1Nat)) (trNatLit workCap)) := hWpArgT
    simpa [m4EvalRcApp, VExpr.apps, VExpr.inst] using IsDefEqCastB.appDF hD4 hWpArgT'
  have hTyOps := m4_expr_typing_helpers U (v := v)
  let mkBody (e0 e1 : VExpr) : VExpr :=
    let v0 := m4ExprBaVal e0
    let v1 := m4ExprBaVal e1
    m4ExprNatIfZero (m4ExprIsBZero (m4ExprBinTail v1))
      (m4ExprNatIfZero (m4ExprIsBZero (m4ExprBinTail v0))
        (m4ExprNatIfZero (m4ExprBinBit0 (m4ExprBinShiftR (trNatLit 64) v0))
          (m4ExprNatIfZero (m4ExprBinBit0 (m4ExprBinShiftR (trNatLit 65) v0))
            (m4ExprNatIfZero (m4ExprBinBit0 (m4ExprBinShiftR (trNatLit 320) v0))
              (trNatLit 20) (trNatLit 10))
            (trNatLit 20))
          (trNatLit 10))
        (trNatLit 0))
      (trNatLit 0)
  have hMkBodyTyB : ∀ Γ e0 e1,
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ e0 (.const m4NameBinBA []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ e1 (.const m4NameBinBA []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ (mkBody e0 e1) (.const vNameNat []) := by
    intro Γ e0 e1 he0 he1
    have hV0 := hTyOps.1 Γ e0 he0
    have hV1 := hTyOps.1 Γ e1 he1
    have h320 := hTyOps.2.2.2 Γ _ (trNatLit 20) (trNatLit 10)
      (hTyOps.2.1 Γ _ (hTyOps.2.2.1 Γ _ _ (hNLB 320) hV0)).2.2 (hNLB 20) (hNLB 10)
      (trNatLit_wf 0 0 10).2
    have h65 := hTyOps.2.2.2 Γ _ _ (trNatLit 20)
      (hTyOps.2.1 Γ _ (hTyOps.2.2.1 Γ _ _ (hNLB 65) hV0)).2.2 h320 (hNLB 20)
      (trNatLit_wf 0 0 20).2
    have h64 := hTyOps.2.2.2 Γ _ _ (trNatLit 10)
      (hTyOps.2.1 Γ _ (hTyOps.2.2.1 Γ _ _ (hNLB 64) hV0)).2.2 h65 (hNLB 10)
      (trNatLit_wf 0 0 10).2
    have hB0z := hTyOps.2.2.2 Γ _ _ (trNatLit 0)
      (hTyOps.2.1 Γ _ (hTyOps.2.1 Γ _ hV0).2.1).1 h64 (hNLB 0) (trNatLit_wf 0 0 0).2
    exact hTyOps.2.2.2 Γ _ _ (trNatLit 0)
      (hTyOps.2.1 Γ _ (hTyOps.2.1 Γ _ hV1).2.1).1 hB0z (hNLB 0) (trNatLit_wf 0 0 0).2
  have hMkBodyU : ∀ Γ e0 e1,
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ e0 (.const m4NameBinBA []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ e1 (.const m4NameBinBA []) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
        (mkBody e0 e1) (.const vNameUInt64W []) := fun Γ e0 e1 he0 he1 => by
    have hUeqB : IsDefEqB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
        (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) := by
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
        IsDefEqB.extra (InBound := InBound7) (bud := m4ArbBud3) (env := m4ArbEnv3)
          (U := U) (v := v) (Γ := Γ) (ls := []) hE3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
          (fun _ h => nomatch h) hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact m4_liftB3_to_cast8 hBL (.defeq (by simp [VLevel.eval, InBound7]) (.symm hUeqB)
      (hMkBodyTyB Γ e0 e1 he0 he1))
  have hBaTB : ∀ Γ n, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
      (m4TrBinBA n) (.const m4NameBinBA []) := fun Γ n => by
    have hBinG : ∀ m, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
        (m4TrBinNat m) (.const m4NameBinNat []) := fun m => by
      induction m using Nat.strongRecOn with
      | ind m ih =>
        cases m with
        | zero =>
        unfold m4TrBinNat
        exact m4_hasTypeB_const0 hE3.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.1
        | succ m' =>
          unfold m4TrBinNat
          have hlt := Nat.div_lt_self (Nat.zero_lt_succ m') (by decide : 1 < 2)
          split
          · simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF
              (m4_hasTypeB_const0 hE3.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.1) (ih _ hlt)
          · simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF
              (m4_hasTypeB_const0 hE3.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.1) (ih _ hlt)
    simpa [HasTypeB, m4TrBinBA, VExpr.inst] using IsDefEqB.appDF
      (m4_hasTypeB_const0 hE3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (hBinG n)
  have hSymG : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      (vSymExpr symNat) (.const vNameString []) := fun Γ => by
    simpa [HasTypeCastB, vSymExpr, VExpr.inst] using
      IsDefEqCastB.appDF (m4_c0 hBL hE3.2.2.2.2.2.1 hB3.2.2.2.2.2.1) (hNL symNat)
  have hWpTy : ∀ Γ s b0 b1 w,
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ s (.const vNameString []) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ b0 (.const m4NameBinBA []) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ b1 (.const m4NameBinBA []) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ w (.const vNameUInt64W []) →
      HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
        (VExpr.apps (.const m4NameArbWp []) [s, b0, b1, w]) (.sort .zero) :=
    fun Γ s b0 b1 w hs h0 h1 hw => by
      simpa [HasTypeCastB, VExpr.apps, VExpr.inst] using
        IsDefEqCastB.appDF (IsDefEqCastB.appDF (IsDefEqCastB.appDF (IsDefEqCastB.appDF
          (m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          hs) h0) h1) hw
  have hST : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      (.const vNameString []) (.sort (.succ .zero)) :=
    fun _ => m4_c0 hBL hE3.2.2.2.2.1 hB3.2.2.2.2.1
  have hBAT : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      (.const m4NameBinBA []) (.sort (.succ .zero)) := fun _ =>
    m4_c0 hBL hE3.2.2.2.2.2.2.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hUT : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ
      (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun _ => m4_c0 hBL hE3.2.2.2.2.2.2.1 hB3.2.2.2.2.2.2.1
  have hStep1 := IsDefEqCastB.beta hB1 (hST [])
    (.lamDF hB1 (hBAT _) (.lamDF hB1 (hBAT _) (.lamDF hB1 (hUT _) (.lamDF hB0
      (hWpTy _ (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)
        (.bvar (.succ (.succ (.succ .zero)))) (.bvar (.succ (.succ .zero)))
        (.bvar (.succ .zero)) (.bvar .zero))
      (hMkBodyU _ (.bvar 3) (.bvar 2) (.bvar (.succ (.succ (.succ .zero))))
        (.bvar (.succ (.succ .zero)))))))) hSymT
  have hStep2 := IsDefEqCastB.beta hB1 (hBAT [])
    (.lamDF hB1 (hBAT _) (.lamDF hB1 (hUT _) (.lamDF hB0
      (hWpTy _ (vSymExpr symNat) (.bvar 2) (.bvar 1) (.bvar 0)
        (hSymG _) (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero))
      (hMkBodyU _ (.bvar 3) (.bvar 2) (.bvar (.succ (.succ (.succ .zero))))
        (.bvar (.succ (.succ .zero))))))) (hBaT b0Nat)
  have hStep3 := IsDefEqCastB.beta hB1 (hBAT [])
    (.lamDF hB1 (hUT _) (.lamDF hB0
      (hWpTy _ (vSymExpr symNat) (m4TrBinBA b0Nat) (.bvar 1) (.bvar 0)
        (hSymG _) (m4_liftB3_to_cast8 hBL (hBaTB _ b0Nat)) (.bvar (.succ .zero)) (.bvar .zero))
      (hMkBodyU _ (m4TrBinBA b0Nat) (.bvar 2) (hBaTB _ b0Nat) (.bvar (.succ (.succ .zero))))))
    (hBaT b1Nat)
  have hStep4 := IsDefEqCastB.beta hB1 (hUT [])
    (.lamDF hB0
      (hWpTy _ (vSymExpr symNat) (m4TrBinBA b0Nat) (m4TrBinBA b1Nat) (.bvar 0)
        (hSymG _) (m4_liftB3_to_cast8 hBL (hBaTB _ b0Nat)) (m4_liftB3_to_cast8 hBL (hBaTB _ b1Nat))
        (.bvar .zero))
      (hMkBodyU _ (m4TrBinBA b0Nat) (m4TrBinBA b1Nat) (hBaTB _ b0Nat) (hBaTB _ b1Nat))) hWT
  have hStep5 := IsDefEqCastB.beta hB0
    (hWpTy [] (vSymExpr symNat) (m4TrBinBA b0Nat) (m4TrBinBA b1Nat) (trNatLit workCap)
      hSymT (hBaT b0Nat) (hBaT b1Nat) hWT)
    (hMkBodyU _ (m4TrBinBA b0Nat) (m4TrBinBA b1Nat) (hBaTB _ b0Nat) (hBaTB _ b1Nat)) hWpArgT
  have hBetaAll : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (m4EvalRcApp symNat b0Nat b1Nat workCap)
      (mkBody (m4TrBinBA b0Nat) (m4TrBinBA b1Nat)) (.const vNameUInt64W []) := by
    have hWpArgFlat : HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (VExpr.apps (.const m4NameArbWpMk [])
          [vSymExpr symNat, m4TrBinBA b0Nat, m4TrBinBA b1Nat, trNatLit workCap])
        (.app (.app (.app (.app (.const m4NameArbWp []) (vSymExpr symNat))
          (m4TrBinBA b0Nat)) (m4TrBinBA b1Nat)) (trNatLit workCap)) := hWpArgT
    have hA1 := IsDefEqCastB.appDF (IsDefEqCastB.appDF (IsDefEqCastB.appDF hStep1 (hBaT b0Nat))
      (hBaT b1Nat)) hWT
    simp [VExpr.apps, VExpr.inst,
      m4_liftN_closed0 hSCl, m4_liftN_closed0 hB0Cl, m4_liftN_closed0 hB1Cl,
      m4_liftN_closed0 hWCl, m4_inst_closed0 hSCl, m4_inst_closed0 hB0Cl,
      m4_inst_closed0 hB1Cl] at hA1
    have hA1' := IsDefEqCastB.appDF hA1 hWpArgFlat
    have hA2 := IsDefEqCastB.appDF (IsDefEqCastB.appDF hStep2 (hBaT b1Nat)) hWT
    simp [VExpr.apps, VExpr.inst,
      m4_liftN_closed0 hB0Cl, m4_liftN_closed0 hB1Cl,
      m4_liftN_closed0 hWCl, m4_inst_closed0 hSCl, m4_inst_closed0 hB0Cl,
      m4_inst_closed0 hB1Cl] at hA2
    have hA2' := IsDefEqCastB.appDF hA2 hWpArgFlat
    have hA3 := IsDefEqCastB.appDF hStep3 hWT
    simp [VExpr.apps, VExpr.inst,
      m4_liftN_closed0 hB1Cl,
      m4_liftN_closed0 hWCl, m4_inst_closed0 hSCl, m4_inst_closed0 hB0Cl,
      m4_inst_closed0 hB1Cl] at hA3
    have hA3' := IsDefEqCastB.appDF hA3 hWpArgFlat
    have hS4' := hStep4
    simp [VExpr.apps, VExpr.inst,
      m4_liftN_closed0 hWCl, m4_inst_closed0 hSCl, m4_inst_closed0 hB0Cl,
      m4_inst_closed0 hB1Cl] at hS4'
    have hA4 := IsDefEqCastB.appDF hS4' hWpArgFlat
    have hD0 := hAppDelta
    simp [m4EvalRcVal, mkBody, m4ExprNatIfZero, m4ExprIsBZero, m4ExprBinTail, m4ExprBinBit0,
      m4ExprBinShiftR, m4ExprBaVal, VExpr.apps, VExpr.inst,
      trNatLit_inst, trNatLit_liftN, m4_liftN_closed0 hB0Cl,
      m4_liftN_closed0 hB1Cl, m4_inst_closed0 hB0Cl, m4_inst_closed0 hB1Cl]
      at hD0 hA1' hA2' hA3' hA4 hStep5 ⊢
    exact .trans hD0 (.trans hA1' (.trans hA2' (.trans hA3' (.trans hA4 hStep5))))
  have hBodyNat : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
      (mkBody (m4TrBinBA b0Nat) (m4TrBinBA b1Nat))
      (trNatLit (m4EvalRcSpec b0Nat b1Nat)) (.const vNameNat []) := by
    have hV0B : ∀ Γ, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
        (m4ExprBaVal (m4TrBinBA b0Nat)) (.const m4NameBinNat []) :=
      fun Γ => hTyOps.1 Γ _ (hBaTB Γ b0Nat)
    have hEvB0 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprBaVal (m4TrBinBA b0Nat)) (m4TrBinNat b0Nat) (.const m4NameBinNat []) :=
      m4_iota_ba_eval hBL (hBinT b0Nat)
    have hEvB1 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprBaVal (m4TrBinBA b1Nat)) (m4TrBinNat b1Nat) (.const m4NameBinNat []) :=
      m4_iota_ba_eval hBL (hBinT b1Nat)
    have hBitEv : ∀ k : Nat, IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprBinBit0 (m4ExprBinShiftR (trNatLit k) (m4ExprBaVal (m4TrBinBA b0Nat))))
        (trNatLit ((b0Nat / 2 ^ k) % 2)) (.const vNameNat []) := fun k =>
      .trans (hCongrBit0 (.trans (hCongrShift k hEvB0) (hShiftEv k b0Nat))) (hBit0Ev _)
    let e320 := m4ExprNatIfZero
      (m4ExprBinBit0 (m4ExprBinShiftR (trNatLit 320) (m4ExprBaVal (m4TrBinBA b0Nat))))
      (trNatLit 20) (trNatLit 10)
    let e65 := m4ExprNatIfZero
      (m4ExprBinBit0 (m4ExprBinShiftR (trNatLit 65) (m4ExprBaVal (m4TrBinBA b0Nat))))
      e320 (trNatLit 20)
    let e64 := m4ExprNatIfZero
      (m4ExprBinBit0 (m4ExprBinShiftR (trNatLit 64) (m4ExprBaVal (m4TrBinBA b0Nat))))
      e65 (trNatLit 10)
    let eB0 := m4ExprNatIfZero
      (m4ExprIsBZero (m4ExprBinTail (m4ExprBaVal (m4TrBinBA b0Nat)))) e64 (trNatLit 0)
    have hT320B : ∀ Γ, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ e320 (.const vNameNat []) :=
      fun Γ => hTyOps.2.2.2 Γ _ _ _ (hTyOps.2.1 Γ _ (hTyOps.2.2.1 Γ _ _ (hNLB 320) (hV0B Γ))).2.2
        (hNLB 20) (hNLB 10) (trNatLit_wf 0 0 10).2
    have hT65B : ∀ Γ, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ e65 (.const vNameNat []) :=
      fun Γ => hTyOps.2.2.2 Γ _ _ _ (hTyOps.2.1 Γ _ (hTyOps.2.2.1 Γ _ _ (hNLB 65) (hV0B Γ))).2.2
        (hT320B Γ) (hNLB 20) (trNatLit_wf 0 0 20).2
    have hT64B : ∀ Γ, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ e64 (.const vNameNat []) :=
      fun Γ => hTyOps.2.2.2 Γ _ _ _ (hTyOps.2.1 Γ _ (hTyOps.2.2.1 Γ _ _ (hNLB 64) (hV0B Γ))).2.2
        (hT65B Γ) (hNLB 10) (trNatLit_wf 0 0 10).2
    have hTB0B : ∀ Γ, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ eB0 (.const vNameNat []) :=
      fun Γ => hTyOps.2.2.2 Γ _ _ _ (hTyOps.2.1 Γ _ (hTyOps.2.1 Γ _ (hV0B Γ)).2.1).1
        (hT64B Γ) (hNLB 0) (trNatLit_wf 0 0 0).2
    have hCl320 : e320.ClosedN 0 :=
      (m4_liftB3_to_cast8 hBL (hT320B [])).closedN m4ArbEnv_wfStd3CastB7.closed |>.1
    have hCl65 : e65.ClosedN 0 :=
      (m4_liftB3_to_cast8 hBL (hT65B [])).closedN m4ArbEnv_wfStd3CastB7.closed |>.1
    have hCl64 : e64.ClosedN 0 :=
      (m4_liftB3_to_cast8 hBL (hT64B [])).closedN m4ArbEnv_wfStd3CastB7.closed |>.1
    have hClB0 : eB0.ClosedN 0 :=
      (m4_liftB3_to_cast8 hBL (hTB0B [])).closedN m4ArbEnv_wfStd3CastB7.closed |>.1
    have hC1 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (m4ExprIsBZero (m4ExprBinTail (m4ExprBaVal (m4TrBinBA b1Nat))))
        (trNatLit (if b1Nat / 2 = 0 then 1 else 0)) (.const vNameNat []) :=
      .trans (hCongrIsZ (.trans (hCongrTail hEvB1) (hTailEv b1Nat))) (hIsZEv (b1Nat / 2))
    have hS1 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
        (mkBody (m4TrBinBA b0Nat) (m4TrBinBA b1Nat))
        (if (if b1Nat / 2 = 0 then 1 else 0) = 0 then eB0 else trNatLit 0) (.const vNameNat []) :=
      .trans (hCongrIfZ hC1 (hTB0B _) (hNLB 0) hClB0 (trNatLit_wf 0 0 0).2)
        (hIfZEv _ eB0 (trNatLit 0) (m4_liftB3_to_cast8 hBL (hTB0B [])) (hNL 0)
          (trNatLit_wf 0 0 0).2)
    unfold m4EvalRcSpec
    by_cases h1 : b1Nat / 2 = 0
    · simp only [h1, ↓reduceIte, Nat.one_ne_zero] at hS1 ⊢; exact hS1
    · simp only [h1, ↓reduceIte] at hS1 ⊢
      have hC2 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v []
          (m4ExprIsBZero (m4ExprBinTail (m4ExprBaVal (m4TrBinBA b0Nat))))
          (trNatLit (if b0Nat / 2 = 0 then 1 else 0)) (.const vNameNat []) :=
        .trans (hCongrIsZ (.trans (hCongrTail hEvB0) (hTailEv b0Nat))) (hIsZEv (b0Nat / 2))
      have hS2 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] eB0
          (if (if b0Nat / 2 = 0 then 1 else 0) = 0 then e64 else trNatLit 0) (.const vNameNat []) :=
        .trans (hCongrIfZ hC2 (hT64B _) (hNLB 0) hCl64 (trNatLit_wf 0 0 0).2)
          (hIfZEv _ e64 (trNatLit 0) (m4_liftB3_to_cast8 hBL (hT64B [])) (hNL 0)
            (trNatLit_wf 0 0 0).2)
      by_cases h2 : b0Nat / 2 = 0
      · simp only [h2, ↓reduceIte, Nat.one_ne_zero] at hS2 ⊢; exact .trans hS1 hS2
      · simp only [h2, ↓reduceIte] at hS2 ⊢
        have hS3 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] e64
            (if (b0Nat / 2 ^ 64) % 2 = 0 then e65 else trNatLit 10) (.const vNameNat []) :=
          .trans (hCongrIfZ (hBitEv 64) (hT65B _) (hNLB 10) hCl65 (trNatLit_wf 0 0 10).2)
            (hIfZEv _ e65 (trNatLit 10) (m4_liftB3_to_cast8 hBL (hT65B [])) (hNL 10)
              (trNatLit_wf 0 0 10).2)
        by_cases h3 : (b0Nat / 2 ^ 64) % 2 ≠ 0
        · rw [ite_eq_left h3]; rw [ite_eq_right h3] at hS3
          exact .trans hS1 (.trans hS2 hS3)
        · have h3z : (b0Nat / 2 ^ 64) % 2 = 0 := Classical.not_not.mp h3
          rw [ite_eq_right h3]; rw [ite_eq_left h3z] at hS3
          have hS4 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] e65
              (if (b0Nat / 2 ^ 65) % 2 = 0 then e320 else trNatLit 20) (.const vNameNat []) :=
            .trans (hCongrIfZ (hBitEv 65) (hT320B _) (hNLB 20) hCl320 (trNatLit_wf 0 0 20).2)
              (hIfZEv _ e320 (trNatLit 20) (m4_liftB3_to_cast8 hBL (hT320B [])) (hNL 20)
                (trNatLit_wf 0 0 20).2)
          by_cases h4 : (b0Nat / 2 ^ 65) % 2 ≠ 0
          · rw [ite_eq_left h4]; rw [ite_eq_right h4] at hS4
            exact .trans hS1 (.trans hS2 (.trans hS3 hS4))
          · have h4z : (b0Nat / 2 ^ 65) % 2 = 0 := Classical.not_not.mp h4
            rw [ite_eq_right h4]; rw [ite_eq_left h4z] at hS4
            have hS5 : IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v [] e320
                (if (b0Nat / 2 ^ 320) % 2 = 0 then trNatLit 20 else trNatLit 10)
                (.const vNameNat []) :=
              .trans (hCongrIfZ (hBitEv 320) (hNLB 20) (hNLB 10) (trNatLit_wf 0 0 20).2
                  (trNatLit_wf 0 0 10).2)
                (hIfZEv _ (trNatLit 20) (trNatLit 10) (hNL 20) (hNL 10) (trNatLit_wf 0 0 10).2)
            by_cases h5 : (b0Nat / 2 ^ 320) % 2 = 0
            · simp only [h5, ↓reduceIte] at hS5 ⊢
              exact .trans hS1 (.trans hS2 (.trans hS3 (.trans hS4 hS5)))
            · simp only [h5, ↓reduceIte] at hS5 ⊢
              exact .trans hS1 (.trans hS2 (.trans hS3 (.trans hS4 hS5)))
  exact .trans hBetaAll (.defeq hB1 (.symm hUeq) hBodyNat)

end


/-! ## Direct `<= std3` Guard -/

#assert_std3 m4_evalRc_reduces_in_env

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitEval
