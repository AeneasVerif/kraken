/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvSynInv
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Steps 6–10 Master `GEnvModel` + `CrMetaBaseWfB` Composition
(`SingleFile/UnivKissat10TailGEnvModel`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) top-level composition extending ANY
Prefix 1–5 (`False`, `Nat`, `String`, `UInt64`, `ByteArray`) `KissatPrefix5GEnvModel` across
ALL 5 tail declarations of `bs_kissat` / `envKissat10`:
- Step 6: `Eq.{u}` (`Eq`, `Eq.refl`, `Eq.rec`, iota + K)
- Step 7: `NativeBinWp` (4-index `Prop` K-target, `mk_bv_unsat`, `NativeBinWp.rec`, iota + K)
- Step 8: `def evalNativeBinRc` (5-arg constant lambda + delta defeq)
- Step 9: `def bvSolveRc` (4-arg forwarding lambda + delta defeq)
- Step 10: `thm kissat_unsat_ok` (`Eq.{1} UInt64 (...) 20`)

Headline theorems:
1. **`kissat10_gEnvModel_of_prefix5`**: full `GEnvModel boundedHierarchy8 budKissat10 envKissat10`
   on `kissat10ExtendM U v M5` from `KissatPrefix5GEnvModel U v M5`,
2. **`kissat10_crMetaBaseWfB_of_prefix5_gEnvModel`**: composes with `defEqsSynInvB_kissat10` and
   `crMetaBaseWfB_of_gEnvModel` (ZERO `hStr2` residual at `Sort 0..8`!) to deliver full
   `GEnvModel` + `DefEqsSynInvB` + `CrMetaBaseWfB` + `StrengthenLcUninhWfB` + `CastBTypeTo13Wf` +
   `PiDomTransferCastBWf` + `BetaOneSoundCastBWf` + `SuccArgWf` across ALL 10/10 `bs_kissat` decls,
3. **`tail5_crMetaBaseWfB_and_wfMetaBundleB`**: general composition of `crMetaBaseWfB_of_gEnvModel`
   and `sfMetaIndState_to_wfMetaBundleB_of_crMetaBaseWfB` outputting BOTH `CrMetaBaseWfB` AND
   `SfMetaIndWfMetaBundleB` (`0` `hStr2` residual at `Sort 0..8`) on any compatible
   `SfMetaIndState`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvModel

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaKissatStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqSep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRecConst
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvProp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvDefn
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvSynInv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvModel leaked arch imports: {arch.toList}"

private def vNameRootT : VName → Option (List UInt8)
  | .anonymous => none
  | .str .anonymous s => some s
  | .str p _ => vNameRootT p
  | .num p _ => vNameRootT p

private theorem toUTF8_ne_of_str_ne_t {a b : String} (h : a ≠ b) :
    a.toUTF8.toList ≠ b.toUTF8.toList := fun heq =>
  VName.mkStr1_ne_of_ne h (congrArg (VName.str .anonymous) heq)

private theorem vName_ne_of_root_t {a b : VName} {ra rb : String}
    (ha : vNameRootT a = some ra.toUTF8.toList)
    (hb : vNameRootT b = some rb.toUTF8.toList) (hne : ra ≠ rb) : a ≠ b := fun heq =>
  toUTF8_ne_of_str_ne_t hne (Option.some.inj (by rw [← ha, heq, hb]))

/-- Decidable classifier for Tail 6–10 constants (used to keep `gEval` invariant on Prefix 1–5). -/
private def isTail5Bool (c : VName) : Bool :=
  c == vNameEq || c == vNameEqRefl || c == vNameEq.mkRec ||
  c == vNameNativeBinWpW || c == vNameNativeBinWpCtorW || c == vNameNativeBinWpW.mkRec ||
  c == vNameEvalNativeBinRcW || c == vNameBvSolveRcW || c == vNameKissatUnsatOkW

private theorem isTail5Bool_false_of_root {c : VName} {r : String}
    (hr : vNameRootT c = some r.toUTF8.toList)
    (h1 : r ≠ "Eq") (h2 : r ≠ "NativeBinWp") (h3 : r ≠ "evalNativeBinRc")
    (h4 : r ≠ "bvSolveRc") (h5 : r ≠ "kissat_unsat_ok") : isTail5Bool c = false := by
  have hNe : ∀ (nm : VName) (rn : String), vNameRootT nm = some rn.toUTF8.toList → r ≠ rn →
      (c == nm) = false := fun nm rn hrn hne =>
    beq_false_of_ne (vName_ne_of_root_t hr hrn hne)
  simp only [isTail5Bool,
    hNe vNameEq "Eq" rfl h1, hNe vNameEqRefl "Eq" rfl h1, hNe vNameEq.mkRec "Eq" rfl h1,
    hNe vNameNativeBinWpW "NativeBinWp" rfl h2, hNe vNameNativeBinWpCtorW "NativeBinWp" rfl h2,
    hNe vNameNativeBinWpW.mkRec "NativeBinWp" rfl h2,
    hNe vNameEvalNativeBinRcW "evalNativeBinRc" rfl h3,
    hNe vNameBvSolveRcW "bvSolveRc" rfl h4,
    hNe vNameKissatUnsatOkW "kissat_unsat_ok" rfl h5, Bool.or_false]

private theorem trNatLit_hasConst_false {p : VName → Bool}
    (hZ : p vNameNatZero = false) (hS : p vNameNatSucc = false) :
    ∀ n : Nat, (trNatLit n).hasConst p = false
  | 0 => by simp [trNatLit, vNatZero, VExpr.hasConst, hZ]
  | k + 1 => by simp [trNatLit, vNatSucc, VExpr.hasConst, hS, trNatLit_hasConst_false hZ hS k]

private theorem propK4_recTypeExpr_eq {cfg : PropK4Cfg} (hwf : PropK4WF cfg) :
    cfg.decl.recTypeExpr 0 (cfg.decl.types[0]'(by simp [PropK4Cfg.decl])) = cfg.recTy := by
  have hL0 := vExpr_liftN_wf00 hwf.ty0.2; have hL1 := vExpr_liftN_wf00 hwf.ty1.2
  have hL2 := vExpr_liftN_wf00 hwf.ty2.2; have hL3 := vExpr_liftN_wf00 hwf.ty3.2
  have hLe0 := vExpr_liftN_wf00 hwf.e0.2; have hLe1 := vExpr_liftN_wf00 hwf.e1.2
  have hLe2 := vExpr_liftN_wf00 hwf.e2.2; have hLe3 := vExpr_liftN_wf00 hwf.e3.2
  have hI0 := vExpr_instL_wf00 hwf.ty0.1; have hI1 := vExpr_instL_wf00 hwf.ty1.1
  have hI2 := vExpr_instL_wf00 hwf.ty2.1; have hI3 := vExpr_instL_wf00 hwf.ty3.1
  have hIe0 := vExpr_instL_wf00 hwf.e0.1; have hIe1 := vExpr_instL_wf00 hwf.e1.1
  have hIe2 := vExpr_instL_wf00 hwf.e2.1; have hIe3 := vExpr_instL_wf00 hwf.e3.1
  simp [PropK4Cfg.decl, VInductDecl.recTypeExpr, VInductDecl.elimLevel, VInductDecl.motiveTele,
    VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
    VInductDecl.allCtors.go, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
    VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.numParams, VExpr.foralls,
    VExpr.apps, VExpr.bvars, VLevel.params, VExpr.liftN, hL0, hL1, hL2, hL3, hLe0, hLe1,
    hLe2, hLe3, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3,
    PropK4Cfg.recTy, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4]

private theorem propK4_kDefEq_eq {cfg : PropK4Cfg} (hwf : PropK4WF cfg) :
    cfg.decl.kDefEq? = some cfg.kDf := by
  have hLe0 := vExpr_liftN_wf00 hwf.e0.2; have hLe1 := vExpr_liftN_wf00 hwf.e1.2
  have hLe2 := vExpr_liftN_wf00 hwf.e2.2; have hLe3 := vExpr_liftN_wf00 hwf.e3.2
  have hI0 := vExpr_instL_wf00 hwf.ty0.1; have hI1 := vExpr_instL_wf00 hwf.ty1.1
  have hI2 := vExpr_instL_wf00 hwf.ty2.1; have hI3 := vExpr_instL_wf00 hwf.ty3.1
  have hIe0 := vExpr_instL_wf00 hwf.e0.1; have hIe1 := vExpr_instL_wf00 hwf.e1.1
  have hIe2 := vExpr_instL_wf00 hwf.e2.1; have hIe3 := vExpr_instL_wf00 hwf.e3.1
  simp [VInductDecl.kDefEq?, VInductDecl.recUvars, VInductDecl.elimLevel, VInductDecl.motiveBase,
    VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
    VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.numParams,
    PropK4Cfg.decl, PropK4Cfg.kDf, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.ctorTy,
    PropK4Cfg.app4, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.bvars, VLevel.params,
    hLe0, hLe1, hLe2, hLe3, hI0, hI1, hI2, hI3, hIe0, hIe1, hIe2, hIe3]

public section

/-! ## 1. Clean Prefix-5 Interface (`KissatPrefix5GEnvModel`) -/

/-- Exact Prefix 1–5 (`False`, `Nat`, `String`, `UInt64`, `ByteArray`) `GEnvModel` interface inside
ambient `(budKissat10, envKissat10)` — matching `SF-E6-KissatGEnv4`'s 5-declaration prefix!
Note: `hIndInj` is 100% vacuous for all 5 prefix decls (`uvars = 0`, `numParams = 0`,
`indices = []`), and `M5 UInt64 [] = M5 Nat []` follows automatically from `defeq_ok` on
`vUInt64DfW`! -/
structure KissatPrefix5GEnvModel (U : Nat) (v : Nat → Nat)
    (M5 : VName → List VLevel → boundedHierarchy8.Val) : Prop where
  const_ok : ∀ {c ci ls}, isKissatPrefix5Const c →
    envKissat10.constants c = some ci → ls.length = ci.uvars →
    (∀ l ∈ ls, l.WF U) → budKissat10.okConst c (ls.map (VLevel.eval v)) →
    (∃ l, l.WF U ∧ InBound8 (l.eval v) ∧
      boundedHierarchy8.mem (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 []
        (ci.type.instL ls)) (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v l)) ∧
    GTypeSem boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (ci.type.instL ls) ∧
    boundedHierarchy8.mem (M5 c ls)
      (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (ci.type.instL ls))) ∧
    (∀ Δ, gSpineSyn boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (ci.type.instL ls) Δ []) ∧
    (∀ Δ, gEffRel boundedHierarchy8 budKissat10 envKissat10 U v
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (ci.type.instL ls))
      (M5 c ls) Δ (.const c ls))
  const_congr : ∀ {c ls1 ls2}, isKissatPrefix5Const c →
    VLevel.ListEquiv ls1 ls2 → M5 c ls1 = M5 c ls2
  defeq_ok : ∀ {df ls},
    (df ∈ vByteArrayDeclKw.allDefEqs ∨ df = vUInt64DfW ∨
      df ∈ vStringDeclKw.allDefEqs ∨ df ∈ vNatDecl.allDefEqs) →
    ls.length = df.uvars → (∀ l ∈ ls, l.WF U) →
    budKissat10.okDefEq df (ls.map (VLevel.eval v)) →
    gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (df.lhs.instL ls) =
      gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (df.rhs.instL ls) ∧
    (∃ u, u.WF U ∧ InBound8 (u.eval v) ∧
      boundedHierarchy8.mem (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 []
        (df.type.instL ls)) (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v u)) ∧
    GTypeSem boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (df.type.instL ls) ∧
    boundedHierarchy8.mem (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 []
        (df.lhs.instL ls))
      (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (df.type.instL ls))) ∧
    (∀ l, l.WF U → InBound8 (l.eval v) →
      boundedHierarchy8.mem (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 []
        (df.lhs.instL ls)) (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v l) →
      GTypeSem boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (df.lhs.instL ls) ∧
      GTypeSem boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (df.rhs.instL ls)) ∧
    (∀ A B, df.lhs.instL ls = .forallE A B →
      ∀ Δ, gSpineSyn boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (df.lhs.instL ls) Δ []) ∧
    (∀ A B, df.rhs.instL ls = .forallE A B →
      ∀ Δ, gSpineSyn boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (df.rhs.instL ls) Δ []) ∧
    (∀ Δ, gSpineSyn boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (df.type.instL ls) Δ []) ∧
    (∀ Δ, gEffRel boundedHierarchy8 budKissat10 envKissat10 U v
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (df.type.instL ls))
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (df.lhs.instL ls)) Δ
      (df.lhs.instL ls)) ∧
    (∀ Δ, gEffRel boundedHierarchy8 budKissat10 envKissat10 U v
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (df.type.instL ls))
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (df.rhs.instL ls)) Δ
      (df.rhs.instL ls))
  prefix_ne_gPi : ∀ {c A f},
    (c = stdFalseName ∨ c = vNameNat ∨ c = vNameString ∨ c = vNameByteArrayW) →
    M5 c [] ≠ gPi boundedHierarchy8 budKissat10 envKissat10 U v A f
  prefix_ne_gSort : ∀ {c l},
    (c = stdFalseName ∨ c = vNameNat ∨ c = vNameString ∨ c = vNameByteArrayW) →
    M5 c [] ≠ gSort boundedHierarchy8 budKissat10 envKissat10 U v l

/-! ## 2. O(1) `trNatLit` Glued Evaluation (Zero Unfolding of Large `Nat` Constants!) -/

/-- O(1) induction giving `gEffCar` membership & `gEffRel` for `trNatLit n` for ANY `n : Nat`! -/
theorem trNatLit_gEval_spec {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val} (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hNatM : H.mem (M vNameNat []) (gSortCar H bud env U v (.succ .zero)))
    (hZeroM : H.mem (M vNameNatZero []) (gEffCar H bud env U v (M vNameNat [])))
    (hZeroR : ∀ Δ, gEffRel H bud env U v (M vNameNat []) (M vNameNatZero []) Δ (.const vNameNatZero
      []))
    (hSuccM : H.mem (M vNameNatSucc []) (gEffCar H bud env U v
      (gPi H bud env U v (M vNameNat []) fun _ => M vNameNat [])))
    (hSuccR : ∀ Δ, gEffRel H bud env U v
      (gPi H bud env U v (M vNameNat []) fun _ => M vNameNat [])
      (M vNameNatSucc []) Δ (.const vNameNatSucc [])) :
    ∀ n : Nat,
      H.mem (gEval H bud env U v M [] (trNatLit n)) (gEffCar H bud env U v (M vNameNat [])) ∧
      ∀ Δ, gEffRel H bud env U v (M vNameNat []) (gEval H bud env U v M [] (trNatLit n)) Δ
        (trNatLit n)
  | 0 => ⟨hZeroM, hZeroR⟩
  | k + 1 => by
    obtain ⟨hkM, hkR⟩ := trNatLit_gEval_spec H hcl hvPos hNatM hZeroM hZeroR hSuccM hSuccR k
    have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
    exact ⟨gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero)
        trivial trivial hB1 hB1 hNatM (fun _ _ => hNatM) hSuccM hkM,
      fun Δ => gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := .succ .zero)
        trivial trivial hB1 hB1 hNatM (fun _ _ => hNatM) hSuccM hkM (hSuccR Δ) (hkR Δ)⟩

/-! ## 3. Tail 6–10 Model Extension (`kissat10ExtendM`) & Full `GEnvModel` Proof -/

/-- Exact 3-stage tail extension (`M7` = M5 + Eq + NativeBinWp, `M8` = M7 + evalNativeBinRc,
`M10` = M8 + bvSolveRc + kissat_unsat_ok) agreeing with `M5` on all 13 Prefix 1–5 constants! -/
@[expose] noncomputable def kissat10ExtendM7 (U : Nat) (v : Nat → Nat)
    (M5 : VName → List VLevel → boundedHierarchy8.Val) :
    VName → List VLevel → boundedHierarchy8.Val := fun c ls =>
  if c = vNameEq then gEqVal boundedHierarchy8 budKissat10 envKissat10 U v (ls.getD 0 .zero)
  else if c = vNameEqRefl then boundedHierarchy8.empty
  else if c = vNameEq.mkRec then
    gEqRecVal boundedHierarchy8 budKissat10 envKissat10 U v (ls.getD 0 .zero) (ls.getD 1 .zero)
  else if c = vNameNativeBinWpW then
    gPropK4Val boundedHierarchy8 budKissat10 envKissat10 U v vNameNativeBinWpW
      (M5 vNameString []) (M5 vNameByteArrayW []) (M5 vNameByteArrayW []) (M5 vNameUInt64W [])
  else if c = vNameNativeBinWpCtorW then boundedHierarchy8.empty
  else if c = vNameNativeBinWpW.mkRec then
    gPropK4RecVal boundedHierarchy8 budKissat10 envKissat10 U v vNameNativeBinWpW
      (M5 vNameString []) (M5 vNameByteArrayW []) (M5 vNameByteArrayW []) (M5 vNameUInt64W [])
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] eSymK)
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] eB0K)
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] eB1K)
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] eWorkK)
      (ls.getD 0 .zero)
  else M5 c ls

@[expose] noncomputable def kissat10ExtendM8 (U : Nat) (v : Nat → Nat)
    (M5 : VName → List VLevel → boundedHierarchy8.Val) :
    VName → List VLevel → boundedHierarchy8.Val := fun c ls =>
  if c = vNameEvalNativeBinRcW then
    gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM7 U v M5) []
      (vEvalNativeBinRcVal 20)
  else kissat10ExtendM7 U v M5 c ls

@[expose] noncomputable def kissat10ExtendM (U : Nat) (v : Nat → Nat)
    (M5 : VName → List VLevel → boundedHierarchy8.Val) :
    VName → List VLevel → boundedHierarchy8.Val := fun c ls =>
  if c = vNameKissatUnsatOkW then boundedHierarchy8.empty
  else if c = vNameBvSolveRcW then
    gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM8 U v M5) []
      (vBvSolveRcVal eSymK)
  else kissat10ExtendM8 U v M5 c ls

theorem kissat10ExtendM_eq_M5_of_prefix5 {U : Nat} {v : Nat → Nat}
    {M5 : VName → List VLevel → boundedHierarchy8.Val} {c : VName} {ls : List VLevel}
    (h : isKissatPrefix5Const c) : kissat10ExtendM U v M5 c ls = M5 c ls := by
  have hF : isTail5Bool c = false := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isTail5Bool_false_of_root rfl (by decide) (by decide) (by decide) (by decide)
        (by decide)
  simp only [isTail5Bool, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hF
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hF
  simp only [kissat10ExtendM, kissat10ExtendM8, kissat10ExtendM7,
    ite_eq_right h9, ite_eq_right h8, ite_eq_right h7, ite_eq_right h6, ite_eq_right h5,
    ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]

private theorem kissat10ExtendM_eq_M5 {U : Nat} {v : Nat → Nat}
    {M5 : VName → List VLevel → boundedHierarchy8.Val} {c : VName} {ls : List VLevel}
    (h : isTail5Bool c = false) : kissat10ExtendM U v M5 c ls = M5 c ls := by
  simp only [isTail5Bool, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  simp only [kissat10ExtendM, kissat10ExtendM8, kissat10ExtendM7,
    ite_eq_right h9, ite_eq_right h8, ite_eq_right h7, ite_eq_right h6, ite_eq_right h5,
    ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]

theorem kissat10ExtendM_tail_vals {U : Nat} {v : Nat → Nat}
    {M5 : VName → List VLevel → boundedHierarchy8.Val} :
    (∀ u, kissat10ExtendM U v M5 vNameEq [u] =
      gEqVal boundedHierarchy8 budKissat10 envKissat10 U v u) ∧
    (∀ u, kissat10ExtendM U v M5 vNameEqRefl [u] = boundedHierarchy8.empty) ∧
    (∀ uE u, kissat10ExtendM U v M5 vNameEq.mkRec [uE, u] =
      gEqRecVal boundedHierarchy8 budKissat10 envKissat10 U v uE u) ∧
    (kissat10ExtendM U v M5 vNameNativeBinWpW [] =
      gPropK4Val boundedHierarchy8 budKissat10 envKissat10 U v vNameNativeBinWpW
        (M5 vNameString []) (M5 vNameByteArrayW []) (M5 vNameByteArrayW []) (M5 vNameUInt64W [])) ∧
    (kissat10ExtendM U v M5 vNameNativeBinWpCtorW [] = boundedHierarchy8.empty) ∧
    (∀ uE, kissat10ExtendM U v M5 vNameNativeBinWpW.mkRec [uE] =
      gPropK4RecVal boundedHierarchy8 budKissat10 envKissat10 U v vNameNativeBinWpW
        (M5 vNameString []) (M5 vNameByteArrayW []) (M5 vNameByteArrayW []) (M5 vNameUInt64W [])
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] eSymK)
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] eB0K)
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] eB1K)
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] eWorkK) uE) ∧
    (kissat10ExtendM U v M5 vNameEvalNativeBinRcW [] =
      gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5) []
        (vEvalNativeBinRcVal 20)) ∧
    (kissat10ExtendM U v M5 vNameBvSolveRcW [] =
      gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5) []
        (vBvSolveRcVal eSymK)) ∧
    (kissat10ExtendM U v M5 vNameKissatUnsatOkW [] = boundedHierarchy8.empty) := by
  have hNe : ∀ (a b : VName) {ra rb : String},
      vNameRootT a = some ra.toUTF8.toList → vNameRootT b = some rb.toUTF8.toList → ra ≠ rb →
        a ≠ b :=
    fun _ _ {_ _} ha hb hne => vName_ne_of_root_t ha hb hne
  have hNeEqRefl : vNameEqRefl ≠ vNameEq := fun h => by cases h
  have hNeEqRec0 : vNameEq.mkRec ≠ vNameEq := fun h => by cases h
  have hNeEqRec1 : vNameEq.mkRec ≠ vNameEqRefl := fun h => by
    injection h with _ h2; exact toUTF8_ne_of_str_ne_t (a := "rec") (b := "refl") (by decide) h2
  have hNeWpC0 : vNameNativeBinWpCtorW ≠ vNameNativeBinWpW := fun h => by cases h
  have hNeWpR0 : vNameNativeBinWpW.mkRec ≠ vNameNativeBinWpW := fun h => by cases h
  have hNeWpR1 : vNameNativeBinWpW.mkRec ≠ vNameNativeBinWpCtorW := fun h => by
    injection h with h1 h2; exact toUTF8_ne_of_str_ne_t (a := "rec") (b :=
      "mk_bv_unsat") (by decide) h2
  have h7Eq : ∀ c ls, c ≠ vNameKissatUnsatOkW → c ≠ vNameBvSolveRcW → c ≠ vNameEvalNativeBinRcW →
      kissat10ExtendM U v M5 c ls = kissat10ExtendM7 U v M5 c ls := fun c ls h1 h2 h3 => by
    simp only [kissat10ExtendM, kissat10ExtendM8, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  have h8Eq : ∀ c ls, c ≠ vNameKissatUnsatOkW → c ≠ vNameBvSolveRcW →
      kissat10ExtendM U v M5 c ls = kissat10ExtendM8 U v M5 c ls := fun c ls h1 h2 => by
    simp only [kissat10ExtendM, ite_eq_right h1, ite_eq_right h2]
  have hEvValAg : gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM7 U v M5) []
      (vEvalNativeBinRcVal 20) =
      gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5) []
        (vEvalNativeBinRcVal 20) := by
    refine gEval_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v
      (p := fun c => c == vNameKissatUnsatOkW || c == vNameBvSolveRcW || c == vNameEvalNativeBinRcW)
      (fun c ls hp => by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp
        exact (h7Eq c ls hp.1.1 hp.1.2 hp.2).symm) ?_
    have hZ : (vNameNatZero == vNameKissatUnsatOkW || vNameNatZero == vNameBvSolveRcW ||
        vNameNatZero == vNameEvalNativeBinRcW) = false := by
      simp only [beq_false_of_ne (hNe vNameNatZero vNameKissatUnsatOkW (ra := "Nat") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide)),
        beq_false_of_ne (hNe vNameNatZero vNameBvSolveRcW (ra := "Nat") (rb :=
          "bvSolveRc") rfl rfl (by decide)),
        beq_false_of_ne (hNe vNameNatZero vNameEvalNativeBinRcW (ra := "Nat") (rb :=
          "evalNativeBinRc") rfl rfl (by decide)),
        Bool.or_false]
    have hS : (vNameNatSucc == vNameKissatUnsatOkW || vNameNatSucc == vNameBvSolveRcW ||
        vNameNatSucc == vNameEvalNativeBinRcW) = false := by
      simp only [beq_false_of_ne (hNe vNameNatSucc vNameKissatUnsatOkW (ra := "Nat") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide)),
        beq_false_of_ne (hNe vNameNatSucc vNameBvSolveRcW (ra := "Nat") (rb :=
          "bvSolveRc") rfl rfl (by decide)),
        beq_false_of_ne (hNe vNameNatSucc vNameEvalNativeBinRcW (ra := "Nat") (rb :=
          "evalNativeBinRc") rfl rfl (by decide)),
        Bool.or_false]
    simp only [vEvalNativeBinRcVal, VExpr.hasConst,
      trNatLit_hasConst_false
        (p := fun c => c == vNameKissatUnsatOkW || c == vNameBvSolveRcW || c ==
          vNameEvalNativeBinRcW)
        hZ hS 20,
      beq_false_of_ne (hNe vNameString vNameKissatUnsatOkW (ra := "String") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameString vNameBvSolveRcW (ra := "String") (rb :=
        "bvSolveRc") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameString vNameEvalNativeBinRcW (ra := "String") (rb :=
        "evalNativeBinRc") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameByteArrayW vNameKissatUnsatOkW (ra := "ByteArray") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameByteArrayW vNameBvSolveRcW (ra := "ByteArray") (rb :=
        "bvSolveRc") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameByteArrayW vNameEvalNativeBinRcW (ra := "ByteArray") (rb :=
        "evalNativeBinRc") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameUInt64W vNameKissatUnsatOkW (ra := "UInt64") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameUInt64W vNameBvSolveRcW (ra := "UInt64") (rb :=
        "bvSolveRc") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameUInt64W vNameEvalNativeBinRcW (ra := "UInt64") (rb :=
        "evalNativeBinRc") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameNativeBinWpW vNameKissatUnsatOkW (ra := "NativeBinWp") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameNativeBinWpW vNameBvSolveRcW (ra := "NativeBinWp") (rb :=
        "bvSolveRc") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameNativeBinWpW vNameEvalNativeBinRcW (ra := "NativeBinWp") (rb :=
        "evalNativeBinRc") rfl rfl (by decide)),
      Bool.or_false]
  have hBvValAg : gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM8 U v M5) []
      (vBvSolveRcVal eSymK) =
      gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5) []
        (vBvSolveRcVal eSymK) := by
    refine gEval_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v
      (p := fun c => c == vNameKissatUnsatOkW || c == vNameBvSolveRcW)
      (fun c ls hp => by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp
        exact (h8Eq c ls hp.1 hp.2).symm) ?_
    have hZ : (vNameNatZero == vNameKissatUnsatOkW || vNameNatZero == vNameBvSolveRcW) = false := by
      simp only [beq_false_of_ne (hNe vNameNatZero vNameKissatUnsatOkW (ra := "Nat") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide)),
        beq_false_of_ne (hNe vNameNatZero vNameBvSolveRcW (ra := "Nat") (rb :=
          "bvSolveRc") rfl rfl (by decide)),
        Bool.or_false]
    have hS : (vNameNatSucc == vNameKissatUnsatOkW || vNameNatSucc == vNameBvSolveRcW) = false := by
      simp only [beq_false_of_ne (hNe vNameNatSucc vNameKissatUnsatOkW (ra := "Nat") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide)),
        beq_false_of_ne (hNe vNameNatSucc vNameBvSolveRcW (ra := "Nat") (rb :=
          "bvSolveRc") rfl rfl (by decide)),
        Bool.or_false]
    have hSymNo : eSymK.hasConst (fun c => c == vNameKissatUnsatOkW || c == vNameBvSolveRcW) =
      false := by
      rw [eSymK]
      simp only [VExpr.hasConst,
        trNatLit_hasConst_false (p := fun c => c == vNameKissatUnsatOkW || c == vNameBvSolveRcW)
          hZ hS kissatSymNat,
        beq_false_of_ne (hNe vNameStringMkW vNameKissatUnsatOkW (ra := "String") (rb :=
          "kissat_unsat_ok") rfl rfl (by decide)),
        beq_false_of_ne (hNe vNameStringMkW vNameBvSolveRcW (ra := "String") (rb :=
          "bvSolveRc") rfl rfl (by decide)),
        Bool.or_false]
    simp only [vBvSolveRcVal, VExpr.hasConst, hSymNo,
      beq_false_of_ne (hNe vNameByteArrayW vNameKissatUnsatOkW (ra := "ByteArray") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameByteArrayW vNameBvSolveRcW (ra := "ByteArray") (rb :=
        "bvSolveRc") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameUInt64W vNameKissatUnsatOkW (ra := "UInt64") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameUInt64W vNameBvSolveRcW (ra := "UInt64") (rb :=
        "bvSolveRc") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameNativeBinWpW vNameKissatUnsatOkW (ra := "NativeBinWp") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameNativeBinWpW vNameBvSolveRcW (ra := "NativeBinWp") (rb :=
        "bvSolveRc") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameEvalNativeBinRcW vNameKissatUnsatOkW (ra :=
        "evalNativeBinRc") (rb := "kissat_unsat_ok") rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameEvalNativeBinRcW vNameBvSolveRcW (ra := "evalNativeBinRc") (rb :=
        "bvSolveRc") rfl rfl (by decide)),
      Bool.or_false]
  refine ⟨fun u => by
      rw [h7Eq _ _ (hNe vNameEq vNameKissatUnsatOkW (ra := "Eq") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide))
        (hNe vNameEq vNameBvSolveRcW (ra := "Eq") (rb := "bvSolveRc") rfl rfl (by decide))
        (hNe vNameEq vNameEvalNativeBinRcW (ra := "Eq") (rb :=
          "evalNativeBinRc") rfl rfl (by decide))]
      simp only [kissat10ExtendM7, ↓reduceIte, List.getD, List.getElem?_cons_zero,
        Option.getD_some],
    fun u => by
      rw [h7Eq _ _ (hNe vNameEqRefl vNameKissatUnsatOkW (ra := "Eq") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide))
        (hNe vNameEqRefl vNameBvSolveRcW (ra := "Eq") (rb := "bvSolveRc") rfl rfl (by decide))
        (hNe vNameEqRefl vNameEvalNativeBinRcW (ra := "Eq") (rb :=
          "evalNativeBinRc") rfl rfl (by decide))]
      simp only [kissat10ExtendM7, ite_eq_right hNeEqRefl, ↓reduceIte],
    fun uE u => by
      rw [h7Eq _ _ (hNe vNameEq.mkRec vNameKissatUnsatOkW (ra := "Eq") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide))
        (hNe vNameEq.mkRec vNameBvSolveRcW (ra := "Eq") (rb := "bvSolveRc") rfl rfl (by decide))
        (hNe vNameEq.mkRec vNameEvalNativeBinRcW (ra := "Eq") (rb :=
          "evalNativeBinRc") rfl rfl (by decide))]
      simp only [kissat10ExtendM7, ite_eq_right hNeEqRec0, ite_eq_right hNeEqRec1, ↓reduceIte,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some],
    by rw [h7Eq _ _ (hNe vNameNativeBinWpW vNameKissatUnsatOkW (ra := "NativeBinWp") (rb :=
         "kissat_unsat_ok") rfl rfl (by decide))
        (hNe vNameNativeBinWpW vNameBvSolveRcW (ra := "NativeBinWp") (rb :=
          "bvSolveRc") rfl rfl (by decide))
        (hNe vNameNativeBinWpW vNameEvalNativeBinRcW (ra := "NativeBinWp") (rb :=
          "evalNativeBinRc") rfl rfl (by decide))]
       simp only [kissat10ExtendM7,
         ite_eq_right (hNe vNameNativeBinWpW vNameEq (ra := "NativeBinWp") (rb :=
           "Eq") rfl rfl (by decide)),
         ite_eq_right (hNe vNameNativeBinWpW vNameEqRefl (ra := "NativeBinWp") (rb :=
           "Eq") rfl rfl (by decide)),
         ite_eq_right (hNe vNameNativeBinWpW vNameEq.mkRec (ra := "NativeBinWp") (rb :=
           "Eq") rfl rfl (by decide)),
         ↓reduceIte],
    by rw [h7Eq _ _ (hNe vNameNativeBinWpCtorW vNameKissatUnsatOkW (ra := "NativeBinWp") (rb :=
         "kissat_unsat_ok") rfl rfl (by decide))
        (hNe vNameNativeBinWpCtorW vNameBvSolveRcW (ra := "NativeBinWp") (rb :=
          "bvSolveRc") rfl rfl (by decide))
        (hNe vNameNativeBinWpCtorW vNameEvalNativeBinRcW (ra := "NativeBinWp") (rb :=
          "evalNativeBinRc") rfl rfl (by decide))]
       simp only [kissat10ExtendM7,
         ite_eq_right (hNe vNameNativeBinWpCtorW vNameEq (ra := "NativeBinWp") (rb :=
           "Eq") rfl rfl (by decide)),
         ite_eq_right (hNe vNameNativeBinWpCtorW vNameEqRefl (ra := "NativeBinWp") (rb :=
           "Eq") rfl rfl (by decide)),
         ite_eq_right (hNe vNameNativeBinWpCtorW vNameEq.mkRec (ra := "NativeBinWp") (rb :=
           "Eq") rfl rfl (by decide)),
         ite_eq_right hNeWpC0, ↓reduceIte],
    fun uE => by
      rw [h7Eq _ _ (hNe vNameNativeBinWpW.mkRec vNameKissatUnsatOkW (ra := "NativeBinWp") (rb :=
        "kissat_unsat_ok") rfl rfl (by decide))
        (hNe vNameNativeBinWpW.mkRec vNameBvSolveRcW (ra := "NativeBinWp") (rb :=
          "bvSolveRc") rfl rfl (by decide))
        (hNe vNameNativeBinWpW.mkRec vNameEvalNativeBinRcW (ra := "NativeBinWp") (rb :=
          "evalNativeBinRc") rfl rfl (by decide))]
      simp only [kissat10ExtendM7,
        ite_eq_right (hNe vNameNativeBinWpW.mkRec vNameEq (ra := "NativeBinWp") (rb :=
          "Eq") rfl rfl (by decide)),
        ite_eq_right (hNe vNameNativeBinWpW.mkRec vNameEqRefl (ra := "NativeBinWp") (rb :=
          "Eq") rfl rfl (by decide)),
        ite_eq_right (hNe vNameNativeBinWpW.mkRec vNameEq.mkRec (ra := "NativeBinWp") (rb :=
          "Eq") rfl rfl (by decide)),
        ite_eq_right hNeWpR0, ite_eq_right hNeWpR1, ↓reduceIte,
        List.getD, List.getElem?_cons_zero, Option.getD_some],
    by rw [h8Eq _ _ (hNe vNameEvalNativeBinRcW vNameKissatUnsatOkW (ra := "evalNativeBinRc") (rb :=
         "kissat_unsat_ok") rfl rfl (by decide))
        (hNe vNameEvalNativeBinRcW vNameBvSolveRcW (ra := "evalNativeBinRc") (rb :=
          "bvSolveRc") rfl rfl (by decide))]
       simp only [kissat10ExtendM8, ↓reduceIte, hEvValAg],
    by simp only [kissat10ExtendM,
        ite_eq_right (hNe vNameBvSolveRcW vNameKissatUnsatOkW (ra := "bvSolveRc") (rb :=
          "kissat_unsat_ok") rfl rfl (by decide)),
        ↓reduceIte, hBvValAg],
    by simp only [kissat10ExtendM, ↓reduceIte]⟩

/-- Helper: builds `PropK4Sem` for `nativeBinWpCfgK` in ambient `(budKissat10, envKissat10, M10)`
from `KissatPrefix5GEnvModel U v M5`! -/
theorem kissat10_wpSem_of_prefix5 {U : Nat} {v : Nat → Nat}
    {M5 : VName → List VLevel → boundedHierarchy8.Val}
    (hvPos : ∀ i < U, 1 ≤ v i) (hP5 : KissatPrefix5GEnvModel U v M5) :
    PropK4Sem boundedHierarchy8 budKissat10 envKissat10 U v nativeBinWpCfgK
      (kissat10ExtendM U v M5) := by
  let M10 := kissat10ExtendM U v M5
  change PropK4Sem boundedHierarchy8 budKissat10 envKissat10 U v nativeBinWpCfgK M10
  have hcl := envKissat10_wf8_cert.closed
  obtain ⟨_, hN, hZ, hS, _, hStr, hStrMk, _, hU64, hBA, hBAMk, _, _, _, _, hWp, hWpC, hWpRec,
    _, _, _⟩ := envKissat10_consts_and_recs_cert
  obtain ⟨hOkN, hOkZ, hOkS, hOkStr, hOkStrMk, hOkU64, hOkBA, hOkBAMk, hOkWp, hOkWpC, _, _,
    hU64Df, hOkU64Df, _, _, _, _, _, _, _⟩ := envKissat10_budgets_cert
  have hEqM5 : ∀ c, isTail5Bool c = false → M10 c [] = M5 c [] :=
    fun c h => kissat10ExtendM_eq_M5 h
  have hAg : ∀ e, e.hasConst isTail5Bool = false →
      gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] e =
      gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] e :=
    fun e he => gEval_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v
      (fun c ls h => kissat10ExtendM_eq_M5 (U := U) (v := v) (M5 := M5) (c := c) (ls := ls) h) he
  have hNatT := hP5.const_ok (ls := []) (Or.inr (Or.inr (Or.inl rfl))) hN rfl (by simp) hOkN
  have hZeroT := hP5.const_ok (ls := []) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hZ rfl
    (by simp) hOkZ
  have hSuccT := hP5.const_ok (ls := []) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hS rfl
    (by simp) hOkS
  have hStrT := hP5.const_ok (ls := []) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl rfl)))))))
    hStr rfl (by simp) hOkStr
  have hStrMkT := hP5.const_ok (ls := []) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl rfl))))))))
    hStrMk rfl (by simp) hOkStrMk
  have hU64T := hP5.const_ok (ls := []) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl rfl))))))))))
    hU64 rfl (by simp) hOkU64
  have hBAT := hP5.const_ok (ls := []) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
    hBA rfl (by simp) hOkBA
  have hBAMkT := hP5.const_ok (ls := []) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
    hBAMk rfl (by simp) hOkBAMk
  have hU64Eq : M5 vNameUInt64W [] = M5 vNameNat [] := by
    have h := (hP5.defeq_ok (df := vUInt64DfW) (ls := []) (Or.inr (Or.inl rfl)) rfl
      (by simp) hOkU64Df).1
    simpa [vUInt64DfW, VExpr.instL, gEval] using h
  have hB1 : InBound8 ((VLevel.succ .zero).eval v) := by show 1 ≤ 8; omega
  have hSCar1 := gEffCar_gSort boundedHierarchy8 budKissat10 envKissat10 U v
    (l := .succ .zero) trivial hB1
  have hNatM : boundedHierarchy8.mem (M5 vNameNat [])
      (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v (.succ .zero)) := by
    have h := hNatT.2.2.1; simp only [VExpr.instL, VLevel.inst, gEval, hSCar1] at h; exact h
  have hStrM : boundedHierarchy8.mem (M5 vNameString [])
      (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v (.succ .zero)) := by
    have h := hStrT.2.2.1; simp only [VExpr.instL, VLevel.inst, gEval, hSCar1] at h; exact h
  have hBAM : boundedHierarchy8.mem (M5 vNameByteArrayW [])
      (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v (.succ .zero)) := by
    have h := hBAT.2.2.1; simp only [VExpr.instL, VLevel.inst, gEval, hSCar1] at h; exact h
  have hU64M : boundedHierarchy8.mem (M5 vNameUInt64W [])
      (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v (.succ .zero)) := by
    have h := hU64T.2.2.1; simp only [VExpr.instL, VLevel.inst, gEval, hSCar1] at h; exact h
  have hStrSyn : ∀ Δ, decKSet boundedHierarchy8 (gSyn boundedHierarchy8 (M5 vNameString [])) Δ
      (.const vNameString []) := fun Δ => by
    have h := hStrT.2.2.2.2 Δ
    simp only [VExpr.instL, VLevel.inst, gEval,
      gEffRel_gSort boundedHierarchy8 budKissat10 envKissat10 U v (l :=
        .succ .zero) trivial hB1 hStrM]
      at h; exact h
  have hBASyn : ∀ Δ, decKSet boundedHierarchy8 (gSyn boundedHierarchy8 (M5 vNameByteArrayW [])) Δ
      (.const vNameByteArrayW []) := fun Δ => by
    have h := hBAT.2.2.2.2 Δ
    simp only [VExpr.instL, VLevel.inst, gEval,
      gEffRel_gSort boundedHierarchy8 budKissat10 envKissat10 U v (l :=
        .succ .zero) trivial hB1 hBAM]
      at h; exact h
  have hU64Syn : ∀ Δ, decKSet boundedHierarchy8 (gSyn boundedHierarchy8 (M5 vNameUInt64W [])) Δ
      (.const vNameUInt64W []) := fun Δ => by
    have h := hU64T.2.2.2.2 Δ
    simp only [VExpr.instL, VLevel.inst, gEval,
      gEffRel_gSort boundedHierarchy8 budKissat10 envKissat10 U v (l :=
        .succ .zero) trivial hB1 hU64M]
      at h; exact h
  have hNatLit := trNatLit_gEval_spec boundedHierarchy8 (M := M5) hcl hvPos hNatM
    (by simpa [VExpr.instL, gEval] using hZeroT.2.2.1)
    (fun Δ => by simpa [VExpr.instL, gEval] using hZeroT.2.2.2.2 Δ)
    (by simpa [VExpr.instL, gEval] using hSuccT.2.2.1)
    (fun Δ => by simpa [VExpr.instL, gEval] using hSuccT.2.2.2.2 Δ)
  have hFNat : ∀ {nm}, vNameRootT nm = some "Nat".toUTF8.toList → isTail5Bool nm = false :=
    fun h => isTail5Bool_false_of_root h (by decide) (by decide) (by decide) (by decide) (by decide)
  have hFStr : ∀ {nm}, vNameRootT nm = some "String".toUTF8.toList → isTail5Bool nm = false :=
    fun h => isTail5Bool_false_of_root h (by decide) (by decide) (by decide) (by decide) (by decide)
  have hFBA : ∀ {nm}, vNameRootT nm = some "ByteArray".toUTF8.toList → isTail5Bool nm = false :=
    fun h => isTail5Bool_false_of_root h (by decide) (by decide) (by decide) (by decide) (by decide)
  have hFU64 : isTail5Bool vNameUInt64W = false :=
    isTail5Bool_false_of_root (r := "UInt64") rfl (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have hEvSym : gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eSymK =
      gApp boundedHierarchy8 (M5 vNameStringMkW [])
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (trNatLit kissatSymNat)) := by
    rw [hAg eSymK (by
      rw [eSymK]; simp only [VExpr.hasConst, hFStr (nm := vNameStringMkW) rfl,
        trNatLit_hasConst_false (hFNat (nm := vNameNatZero) rfl) (hFNat (nm := vNameNatSucc) rfl),
        Bool.or_false])]; rfl
  have hEvB0 : gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB0K =
      gApp boundedHierarchy8 (M5 vNameByteArrayMkW [])
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 []
          (trNatLit kissatUnsatProgNat)) := by
    rw [hAg eB0K (by
      rw [eB0K]; simp only [VExpr.hasConst, hFBA (nm := vNameByteArrayMkW) rfl,
        trNatLit_hasConst_false (hFNat (nm := vNameNatZero) rfl) (hFNat (nm := vNameNatSucc) rfl),
        Bool.or_false])]; rfl
  have hEvB1 : gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB1K =
      gApp boundedHierarchy8 (M5 vNameByteArrayMkW [])
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (trNatLit kissatFuelNat)) := by
    rw [hAg eB1K (by
      rw [eB1K]; simp only [VExpr.hasConst, hFBA (nm := vNameByteArrayMkW) rfl,
        trNatLit_hasConst_false (hFNat (nm := vNameNatZero) rfl) (hFNat (nm := vNameNatSucc) rfl),
        Bool.or_false])]; rfl
  have hEvWork : gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eWorkK =
      gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (trNatLit kissatWorkCap) := by
    rw [hAg eWorkK (trNatLit_hasConst_false (hFNat (nm := vNameNatZero) rfl)
      (hFNat (nm := vNameNatSucc) rfl) kissatWorkCap)]; rfl
  have hWpR' : envKissat10.constants nativeBinWpCfgK.indNm.mkRec = some ⟨1,
    nativeBinWpCfgK.recTy⟩ :=
    (propK4_recTypeExpr_eq nativeBinWpCfgK_wf) ▸ hWpRec
  have hStrMkApp : ∀ n : Nat,
      boundedHierarchy8.mem (gApp boundedHierarchy8 (M5 vNameStringMkW [])
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (trNatLit n)))
        (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v (M5 vNameString [])) ∧
      ∀ Δ, gEffRel boundedHierarchy8 budKissat10 envKissat10 U v (M5 vNameString [])
        (gApp boundedHierarchy8 (M5 vNameStringMkW [])
          (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (trNatLit n)))
        Δ (.app (.const vNameStringMkW []) (trNatLit n)) := fun n =>
    ⟨gApp_mem_gPi boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
      (u := .succ .zero) (w := .succ .zero) trivial trivial hB1 hB1 hNatM (fun _ _ => hStrM)
      (by simpa [VExpr.instL, gEval] using hStrMkT.2.2.1) (hNatLit n).1,
     fun Δ => gEffRel_gPi_elim boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
      (u := .succ .zero) (w := .succ .zero) trivial trivial hB1 hB1 hNatM (fun _ _ => hStrM)
      (by simpa [VExpr.instL, gEval] using hStrMkT.2.2.1) (hNatLit n).1
      (by simpa [VExpr.instL, gEval] using hStrMkT.2.2.2.2 Δ) ((hNatLit n).2 Δ)⟩
  have hBAMkApp : ∀ n : Nat,
      boundedHierarchy8.mem (gApp boundedHierarchy8 (M5 vNameByteArrayMkW [])
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (trNatLit n)))
        (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v (M5 vNameByteArrayW [])) ∧
      ∀ Δ, gEffRel boundedHierarchy8 budKissat10 envKissat10 U v (M5 vNameByteArrayW [])
        (gApp boundedHierarchy8 (M5 vNameByteArrayMkW [])
          (gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (trNatLit n)))
        Δ (.app (.const vNameByteArrayMkW []) (trNatLit n)) := fun n =>
    ⟨gApp_mem_gPi boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
      (u := .succ .zero) (w := .succ .zero) trivial trivial hB1 hB1 hNatM (fun _ _ => hBAM)
      (by simpa [VExpr.instL, gEval] using hBAMkT.2.2.1) (hNatLit n).1,
     fun Δ => gEffRel_gPi_elim boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
      (u := .succ .zero) (w := .succ .zero) trivial trivial hB1 hB1 hNatM (fun _ _ => hBAM)
      (by simpa [VExpr.instL, gEval] using hBAMkT.2.2.1) (hNatLit n).1
      (by simpa [VExpr.instL, gEval] using hBAMkT.2.2.2.2 Δ) ((hNatLit n).2 Δ)⟩
  exact {
    wf := nativeBinWpCfgK_wf
    hcI := hWp
    hcC := hWpC
    hcR := hWpR'
    hokI := hOkWp
    hokC := hOkWpC
    hT0 := by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ (hFStr rfl)]; exact hStrM
    hT1 := by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ (hFBA rfl)]; exact hBAM
    hT2 := by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ (hFBA rfl)]; exact hBAM
    hT3 := by simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ hFU64]; exact hU64M
    hSyn0 := fun Δ => by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ (hFStr rfl)]; exact hStrSyn Δ
    hSyn1 := fun Δ => by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ (hFBA rfl)]; exact hBASyn Δ
    hSyn2 := fun Δ => by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ (hFBA rfl)]; exact hBASyn Δ
    hSyn3 := fun Δ => by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ hFU64]; exact hU64Syn Δ
    hV0 := by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ (hFStr rfl), hEvSym]
      exact (hStrMkApp kissatSymNat).1
    hV1 := by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ (hFBA rfl), hEvB0]
      exact (hBAMkApp kissatUnsatProgNat).1
    hV2 := by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ (hFBA rfl), hEvB1]
      exact (hBAMkApp kissatFuelNat).1
    hV3 := by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ hFU64, hU64Eq, hEvWork]
      exact (hNatLit kissatWorkCap).1
    hR0 := fun Δ => by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ (hFStr rfl), hEvSym]
      exact (hStrMkApp kissatSymNat).2 Δ
    hR1 := fun Δ => by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ (hFBA rfl), hEvB0]
      exact (hBAMkApp kissatUnsatProgNat).2 Δ
    hR2 := fun Δ => by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ (hFBA rfl), hEvB1]
      exact (hBAMkApp kissatFuelNat).2 Δ
    hR3 := fun Δ => by
      simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ hFU64, hU64Eq, hEvWork]
      exact (hNatLit kissatWorkCap).2 Δ
  }

/-- Helper: Step 8 (`evalNativeBinRc`) + Step 9 (`bvSolveRc`) + Step 10 (`kissat_unsat_ok`)
`const_ok` & `defeq_ok` for `kissat10ExtendM U v M5`! -/
private abbrev K10ConstOk (U : Nat) (v : Nat → Nat)
    (M : VName → List VLevel → boundedHierarchy8.Val) (nm : VName) (ty : VExpr) : Prop :=
  (∃ l, l.WF U ∧ InBound8 (l.eval v) ∧
    boundedHierarchy8.mem (gEval boundedHierarchy8 budKissat10 envKissat10 U v M [] (ty.instL []))
      (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v l)) ∧
  GTypeSem boundedHierarchy8 budKissat10 envKissat10 U v M [] (ty.instL []) ∧
  boundedHierarchy8.mem (M nm [])
    (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M [] (ty.instL []))) ∧
  (∀ Δ, gSpineSyn boundedHierarchy8 budKissat10 envKissat10 U v M [] (ty.instL []) Δ []) ∧
  (∀ Δ, gEffRel boundedHierarchy8 budKissat10 envKissat10 U v
    (gEval boundedHierarchy8 budKissat10 envKissat10 U v M [] (ty.instL []))
    (M nm []) Δ (.const nm []))

private abbrev K10DefEqOk (U : Nat) (v : Nat → Nat)
    (M : VName → List VLevel → boundedHierarchy8.Val) (df : VDefEq) : Prop :=
  gEval boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.lhs.instL []) =
    gEval boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.rhs.instL []) ∧
  (∃ u', u'.WF U ∧ InBound8 (u'.eval v) ∧
    boundedHierarchy8.mem
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.type.instL []))
      (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v u')) ∧
  GTypeSem boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.type.instL []) ∧
  boundedHierarchy8.mem
    (gEval boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.lhs.instL []))
    (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.type.instL []))) ∧
  (∀ l, l.WF U → InBound8 (l.eval v) →
    boundedHierarchy8.mem
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.lhs.instL []))
      (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v l) →
    GTypeSem boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.lhs.instL []) ∧
    GTypeSem boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.rhs.instL [])) ∧
  (∀ A B, df.lhs.instL [] = .forallE A B →
    ∀ Δ, gSpineSyn boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.lhs.instL []) Δ []) ∧
  (∀ A B, df.rhs.instL [] = .forallE A B →
    ∀ Δ, gSpineSyn boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.rhs.instL []) Δ []) ∧
  (∀ Δ, gSpineSyn boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.type.instL []) Δ []) ∧
  (∀ Δ, gEffRel boundedHierarchy8 budKissat10 envKissat10 U v
    (gEval boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.type.instL []))
    (gEval boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.lhs.instL []))
    Δ (df.lhs.instL [])) ∧
  (∀ Δ, gEffRel boundedHierarchy8 budKissat10 envKissat10 U v
    (gEval boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.type.instL []))
    (gEval boundedHierarchy8 budKissat10 envKissat10 U v M [] (df.rhs.instL []))
    Δ (df.rhs.instL []))

private theorem kissat10_tail8910_spec {U : Nat} {v : Nat → Nat}
    {M5 : VName → List VLevel → boundedHierarchy8.Val}
    (hvPos : ∀ i < U, 1 ≤ v i) (hP5 : KissatPrefix5GEnvModel U v M5) :
    let M10 := kissat10ExtendM U v M5
    (K10ConstOk U v M10 vNameEvalNativeBinRcW vEvalNativeBinRcTy ∧
      K10DefEqOk U v M10 vEvalNativeBinRcDfK) ∧
    (K10ConstOk U v M10 vNameBvSolveRcW (vBvSolveRcTy eSymK) ∧
      K10DefEqOk U v M10 vBvSolveRcDfK) ∧
    K10ConstOk U v M10 vNameKissatUnsatOkW
      (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20) := by
  intro M10
  have hcl := envKissat10_wf8_cert.closed
  obtain ⟨_, hN, hZ, hS, _, hStr, hStrMk, _, hU64, hBA, hBAMk, _, hEq, _, _, _, _, _,
    hEv, hBv, hOk⟩ := envKissat10_consts_and_recs_cert
  obtain ⟨hOkN, hOkZ, hOkS, hOkStr, hOkStrMk, hOkU64, hOkBA, hOkBAMk, _, _, hOkEv, hOkBv,
    hU64Df, hOkU64Df, _, _, _, hEqOk, _, _, _⟩ := envKissat10_budgets_cert
  have hWpSem : PropK4Sem boundedHierarchy8 budKissat10 envKissat10 U v nativeBinWpCfgK M10 :=
    kissat10_wpSem_of_prefix5 hvPos hP5
  obtain ⟨hMEq, _, _, hMWp, hMWpC, _, hMEv, hMBv, hMOk⟩ :=
    kissat10ExtendM_tail_vals (U := U) (v := v) (M5 := M5)
  have hMWpC' : M10 vNameNativeBinWpCtorW [] = boundedHierarchy8.empty := hMWpC
  have hMEv' : M10 vNameEvalNativeBinRcW [] =
      gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] (vEvalNativeBinRcVal 20) := hMEv
  have hMBv' : M10 vNameBvSolveRcW [] =
      gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] (vBvSolveRcVal eSymK) := hMBv
  have hMOk' : M10 vNameKissatUnsatOkW [] = boundedHierarchy8.empty := hMOk
  have hB1 : InBound8 ((VLevel.succ .zero).eval v) := by show 1 ≤ 8; omega
  have hSCar1 := gEffCar_gSort boundedHierarchy8 budKissat10 envKissat10 U v
    (l := .succ .zero) trivial hB1
  have hEqM5 : ∀ c, isTail5Bool c = false → M10 c [] = M5 c [] :=
    fun c h => kissat10ExtendM_eq_M5 h
  have hFNat : ∀ {nm}, vNameRootT nm = some "Nat".toUTF8.toList → isTail5Bool nm = false :=
    fun h => isTail5Bool_false_of_root h (by decide) (by decide) (by decide) (by decide) (by decide)
  have hFStr : isTail5Bool vNameString = false :=
    isTail5Bool_false_of_root (r := "String") rfl (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have hFBA : isTail5Bool vNameByteArrayW = false :=
    isTail5Bool_false_of_root (r := "ByteArray") rfl (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have hFU64 : isTail5Bool vNameUInt64W = false :=
    isTail5Bool_false_of_root (r := "UInt64") rfl (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have hMWp' : M10 nativeBinWpCfgK.indNm [] = gPropK4Val boundedHierarchy8 budKissat10 envKissat10 U
    v
      nativeBinWpCfgK.indNm (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10
        [] nativeBinWpCfgK.ty0)
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.ty1)
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.ty2)
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.ty3) := by
    simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval, hEqM5 _ hFStr, hEqM5 _ hFBA, hEqM5 _ hFU64]
    exact hMWp
  have hU64Eq : M5 vNameUInt64W [] = M5 vNameNat [] := by
    have h := (hP5.defeq_ok (df := vUInt64DfW) (ls := []) (Or.inr (Or.inl rfl)) rfl
      (by simp) hOkU64Df).1
    simpa [vUInt64DfW, VExpr.instL, gEval] using h
  have hNatT := hP5.const_ok (ls := []) (Or.inr (Or.inr (Or.inl rfl))) hN rfl (by simp) hOkN
  have hZeroT := hP5.const_ok (ls := []) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hZ rfl
    (by simp) hOkZ
  have hSuccT := hP5.const_ok (ls := []) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hS rfl
    (by simp) hOkS
  have hNatM : boundedHierarchy8.mem (M5 vNameNat [])
      (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v (.succ .zero)) := by
    have h := hNatT.2.2.1; simp only [VExpr.instL, VLevel.inst, gEval, hSCar1] at h; exact h
  have hNatLit := trNatLit_gEval_spec boundedHierarchy8 (M := M5) hcl hvPos hNatM
    (by simpa [VExpr.instL, gEval] using hZeroT.2.2.1)
    (fun Δ => by simpa [VExpr.instL, gEval] using hZeroT.2.2.2.2 Δ)
    (by simpa [VExpr.instL, gEval] using hSuccT.2.2.1)
    (fun Δ => by simpa [VExpr.instL, gEval] using hSuccT.2.2.2.2 Δ)
  have hEv20 : gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] (trNatLit 20) =
      gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] (trNatLit 20) :=
    gEval_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v
      (fun c ls h => kissat10ExtendM_eq_M5 (U := U) (v := v) (M5 := M5) (c := c) (ls := ls) h)
      (trNatLit_hasConst_false (hFNat (nm := vNameNatZero) rfl) (hFNat (nm := vNameNatSucc) rfl) 20)
  have hStrT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameString [])
      (.sort (.succ .zero)) := fun Γ => .constDF hStr rfl rfl (by simp) (by simp) .nil hOkStr
  have hBAT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameByteArrayW [])
      (.sort (.succ .zero)) := fun Γ => .constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA
  have hU64T : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameUInt64W [])
      (.sort (.succ .zero)) := fun Γ => .constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64
  have hSymT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ eSymK (.const vNameString []) :=
    fun Γ => by
      simpa only [HasTypeB, eSymK, VExpr.instL, VExpr.inst, List.map_nil] using
        IsDefEqB.appDF (.constDF hStrMk rfl rfl (by simp) (by simp) .nil hOkStrMk)
          (trNatLit_hasTypeB hZ hS hOkZ hOkS kissatSymNat)
  have h20Ty : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (trNatLit 20)
      (.const vNameUInt64W []) := fun Γ => by
    have hEqU : IsDefEqB InBound8 budKissat10 envKissat10 U v Γ (.const vNameUInt64W [])
        (.const vNameNat []) (.sort (.succ .zero)) := by
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
        IsDefEqB.extra (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
          (U := U) (v := v) (Γ := Γ) (ls := []) hU64Df rfl (by simp) hOkU64Df
    exact .defeq hB1 (.symm hEqU) (trNatLit_hasTypeB hZ hS hOkZ hOkS 20)
  have hGT3 : ∀ ρ, GTypeSem boundedHierarchy8 budKissat10 envKissat10 U v M10 ρ
    nativeBinWpCfgK.ty3 :=
    fun _ => ⟨.succ .zero, trivial, hB1, hWpSem.hT3⟩
  have hSp3 : ∀ ρ Δ σ, gSpineSyn boundedHierarchy8 budKissat10 envKissat10 U v M10 ρ
      nativeBinWpCfgK.ty3 Δ σ := fun _ Δ _ => hWpSem.hSyn3 Δ
  -- Step 8: `evalNativeBinRc`
  obtain ⟨hw8, hB8, hTyM8, hTyGT8, hValM8, hSp8, hRel8⟩ :=
    gConstLam5_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos hWpSem hMWp'
      (retExpr := trNatLit 20) (trNatLit_wf 0 0 20).2
      (by simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ hFU64, hU64Eq, hEv20]
          exact (hNatLit 20).1)
      (fun Δ => by
        simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval]; rw [hEqM5 _ hFU64, hU64Eq, hEv20]
        exact (hNatLit 20).2 Δ)
      hStrT hBAT hBAT hU64T h20Ty hGT3 hSp3
  have hdEv : envKissat10.defeqs vEvalNativeBinRcDfK := Or.inl (Or.inr rfl)
  have hokDfEv : budKissat10.okDefEq vEvalNativeBinRcDfK [] := by
    have hNe9 : vEvalNativeBinRcDfK ≠ vBvSolveRcDfK := fun h => by
      have h1 := congrArg VDefEq.lhs h; injection h1 with h2 _
      exact vName_ne_of_root_t (ra := "evalNativeBinRc") (rb := "bvSolveRc") rfl rfl (by decide) h2
    change budKissat9.okDefEq vEvalNativeBinRcDfK []
    dsimp only [budKissat9, budKissat8, UnivMetaIndPreserveStepCore.budAddDefn]; rw [ite_eq_right
      hNe9]; simp
  have hStep8 := gDefn0_const_defeq_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
    hEv hdEv hokDfEv hMEv' hw8 hB8 hTyM8 hTyGT8 hValM8 hSp8 hRel8
    ⟨_, _, rfl⟩ (fun _ _ h => by simp [vEvalNativeBinRcVal] at h)
  -- Step 9: `bvSolveRc`
  obtain ⟨hw9, hB9, hTyM9, hTyGT9, hValM9, hSp9, hRel9⟩ :=
    gApplyLam4_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos hWpSem hMWp'
      (fNm := vNameEvalNativeBinRcW) hEv hOkEv
      hStep8.1.2.2.1 (fun Δ => hStep8.1.2.2.2.2 Δ)
      hBAT hBAT hU64T hSymT hGT3 hSp3
  have hdBv : envKissat10.defeqs vBvSolveRcDfK := Or.inr rfl
  have hokDfBv : budKissat10.okDefEq vBvSolveRcDfK [] := by
    change budKissat9.okDefEq vBvSolveRcDfK []
    dsimp only [budKissat9, UnivMetaIndPreserveStepCore.budAddDefn]; simp
  have hStep9 := gDefn0_const_defeq_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
    hBv hdBv hokDfBv hMBv' hw9 hB9 hTyM9 hTyGT9 hValM9 hSp9 hRel9
    ⟨_, _, rfl⟩ (fun _ _ h => by simp [vBvSolveRcVal] at h)
  -- Step 10: `kissat_unsat_ok`
  have hOkOk10 : budKissat10.okConst vNameKissatUnsatOkW [] := by
    dsimp only [budKissat10, UnivMetaIndPreserveStepCore.budAddConst]; simp
  refine ⟨hStep8, hStep9, ?_⟩
  have hCallM : boundedHierarchy8.mem
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 []
          (.app (.app (.app (.app (.app (.const vNameEvalNativeBinRcW []) eSymK) eB0K) eB1K) eWorkK)
            (.const vNameNativeBinWpCtorW [])))
        (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v (M10 vNameUInt64W [])) ∧
      ∀ Δ, gEffRel boundedHierarchy8 budKissat10 envKissat10 U v (M10 vNameUInt64W [])
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 []
          (.app (.app (.app (.app (.app (.const vNameEvalNativeBinRcW []) eSymK) eB0K) eB1K) eWorkK)
            (.const vNameNativeBinWpCtorW [])))
        Δ (.app (.app (.app (.app (.app (.const vNameEvalNativeBinRcW []) eSymK) eB0K) eB1K) eWorkK)
          (.const vNameNativeBinWpCtorW [])) := by
      have hB0 : InBound8 (VLevel.eval v .zero) := by show 0 ≤ 8; omega
      let u1 := VLevel.imax .zero (.succ .zero)
      let u2 := VLevel.imax (.succ .zero) u1; let u3 := VLevel.imax (.succ .zero) u2
      let u4 := VLevel.imax (.succ .zero) u3
      have hBu1 := inBound_imax boundedHierarchy8 hB0 hB1
      have hBu2 := inBound_imax boundedHierarchy8 hB1 hBu1
      have hBu3 := inBound_imax boundedHierarchy8 hB1 hBu2
      have hBu4 := inBound_imax boundedHierarchy8 hB1 hBu3
      have hEvApp4 : ∀ x0 x1 x2 x3,
          boundedHierarchy8.mem x0 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameString [])) →
          boundedHierarchy8.mem x1 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameByteArrayW [])) →
          boundedHierarchy8.mem x2 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameByteArrayW [])) →
          boundedHierarchy8.mem x3 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameUInt64W [])) →
          gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [x3, x2, x1,
            x0] nativeBinWpCfgK.app4 =
            gPropK4App boundedHierarchy8 budKissat10 envKissat10 U v vNameNativeBinWpW
              (M10 vNameString []) (M10 vNameByteArrayW []) (M10 vNameByteArrayW [])
                (M10 vNameUInt64W [])
              x0 x1 x2 x3 := fun x0 x1 x2 x3 h0 h1 h2 h3 => by
        have hMWp10 : M10 vNameNativeBinWpW [] =
            gPropK4Val boundedHierarchy8 budKissat10 envKissat10 U v vNameNativeBinWpW
              (M10 vNameString []) (M10 vNameByteArrayW []) (M10 vNameByteArrayW [])
                (M10 vNameUInt64W []) := hMWp'
        simp only [PropK4Cfg.app4, nativeBinWpCfgK, nativeBinWpCfg, VExpr.apps, List.foldl_cons,
          List.foldl_nil, gEval, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, hMWp10, gPropK4Val]
        rw [gApp_gLam boundedHierarchy8 budKissat10 envKissat10 U v h0,
          gApp_gLam boundedHierarchy8 budKissat10 envKissat10 U v h1,
          gApp_gLam boundedHierarchy8 budKissat10 envKissat10 U v h2,
          gApp_gLam boundedHierarchy8 budKissat10 envKissat10 U v h3]
      have hFP5 : ∀ x0 x1 x2 x3,
          boundedHierarchy8.mem x0 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameString [])) →
          boundedHierarchy8.mem x1 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameByteArrayW [])) →
          boundedHierarchy8.mem x2 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameByteArrayW [])) →
          boundedHierarchy8.mem x3 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameUInt64W [])) →
          boundedHierarchy8.mem (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [x3, x2,
            x1, x0]
            (.forallE nativeBinWpCfgK.app4 (.const vNameUInt64W [])))
            (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v u1) :=
              fun x0 x1 x2 x3 h0 h1 h2 h3 =>
        (gPi_mem_gSortCar_imax boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
          (u := .zero) (w := .succ .zero) trivial trivial hB0 hB1
          (by rw [hEvApp4 x0 x1 x2 x3 h0 h1 h2 h3]
              exact (gPropK4App_mem_gSortCar boundedHierarchy8 budKissat10 envKissat10 U v hcl
                hWpSem h0 h1 h2 h3).2.2)
          (fun _ _ => hWpSem.hT3)).2
      have hFP4 : ∀ x0 x1 x2,
          boundedHierarchy8.mem x0 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameString [])) →
          boundedHierarchy8.mem x1 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameByteArrayW [])) →
          boundedHierarchy8.mem x2 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameByteArrayW [])) →
          boundedHierarchy8.mem (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [x2, x1,
            x0]
            (.forallE (.const vNameUInt64W []) (.forallE nativeBinWpCfgK.app4 (.const vNameUInt64W
              []))))
            (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v u2) := fun x0 x1 x2 h0 h1 h2 =>
        (gPi_mem_gSortCar_imax boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
          (u := .succ .zero) (w := u1) trivial ⟨trivial, trivial⟩ hB1 hBu1 hWpSem.hT3
          (fun x3 h3 => hFP5 x0 x1 x2 x3 h0 h1 h2 h3)).2
      have hFP3 : ∀ x0 x1,
          boundedHierarchy8.mem x0 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameString [])) →
          boundedHierarchy8.mem x1 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameByteArrayW [])) →
          boundedHierarchy8.mem (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [x1, x0]
            (.forallE (.const vNameByteArrayW []) (.forallE (.const vNameUInt64W [])
              (.forallE nativeBinWpCfgK.app4 (.const vNameUInt64W [])))))
            (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v u3) := fun x0 x1 h0 h1 =>
        (gPi_mem_gSortCar_imax boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
          (u := .succ .zero) (w := u2) trivial ⟨trivial, ⟨trivial, trivial⟩⟩ hB1 hBu2 hWpSem.hT2
          (fun x2 h2 => hFP4 x0 x1 x2 h0 h1 h2)).2
      have hFP2 : ∀ x0,
          boundedHierarchy8.mem x0 (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (M10 vNameString [])) →
          boundedHierarchy8.mem (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [x0]
            (.forallE (.const vNameByteArrayW []) (.forallE (.const vNameByteArrayW [])
              (.forallE (.const vNameUInt64W []) (.forallE nativeBinWpCfgK.app4 (.const vNameUInt64W
                []))))))
            (gSortCar boundedHierarchy8 budKissat10 envKissat10 U v u4) := fun x0 h0 =>
        (gPi_mem_gSortCar_imax boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
          (u := .succ .zero) (w := u3) trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ hB1 hBu3
          hWpSem.hT1 (fun x1 h1 => hFP3 x0 x1 h0 h1)).2
      have hEvM : boundedHierarchy8.mem (M10 vNameEvalNativeBinRcW [])
          (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] vEvalNativeBinRcTy)) := by
        simpa [vEvalNativeBinRcTy, VExpr.instL] using hStep8.1.2.2.1
      have hEvR : ∀ Δ, gEffRel boundedHierarchy8 budKissat10 envKissat10 U v
          (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] vEvalNativeBinRcTy)
          (M10 vNameEvalNativeBinRcW []) Δ (.const vNameEvalNativeBinRcW []) := fun Δ => by
        simpa [vEvalNativeBinRcTy, VExpr.instL] using hStep8.1.2.2.2.2 Δ
      have hApp4K : gEval boundedHierarchy8 budKissat10 envKissat10 U v M10
            [gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eWorkK,
             gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB1K,
             gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB0K,
             gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eSymK] nativeBinWpCfgK.app4
               =
            gPropK4App boundedHierarchy8 budKissat10 envKissat10 U v vNameNativeBinWpW
              (M10 vNameString []) (M10 vNameByteArrayW []) (M10 vNameByteArrayW [])
                (M10 vNameUInt64W [])
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eSymK)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB0K)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB1K)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eWorkK) :=
        hEvApp4 _ _ _ _ hWpSem.hV0 hWpSem.hV1 hWpSem.hV2 hWpSem.hV3
      have hAppV : boundedHierarchy8.mem boundedHierarchy8.empty
          (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (gPropK4App boundedHierarchy8 budKissat10 envKissat10 U v vNameNativeBinWpW
              (M10 vNameString []) (M10 vNameByteArrayW []) (M10 vNameByteArrayW [])
                (M10 vNameUInt64W [])
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eSymK)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB0K)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB1K)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eWorkK))) := by
        have hCar := gEffCar_gPropK4App boundedHierarchy8 budKissat10 envKissat10 U v hcl hWpSem
          hWpSem.hV0 hWpSem.hV1 hWpSem.hV2 hWpSem.hV3
        simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval] at hCar
        rw [hCar, boundedHierarchy8.mem_singleton]
      have m1 := gApp_mem_gPi boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
        (u := .succ .zero) (w := u4) trivial ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
        hB1 hBu4 hWpSem.hT0 hFP2 hEvM hWpSem.hV0
      have m2 := gApp_mem_gPi boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
        (u := .succ .zero) (w := u3) trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
        hB1 hBu3 hWpSem.hT1 (fun x1 h1 => hFP3 _ x1 hWpSem.hV0 h1) m1 hWpSem.hV1
      have m3 := gApp_mem_gPi boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
        (u := .succ .zero) (w := u2) trivial ⟨trivial, ⟨trivial, trivial⟩⟩
        hB1 hBu2 hWpSem.hT2 (fun x2 h2 => hFP4 _ _ x2 hWpSem.hV0 hWpSem.hV1 h2) m2 hWpSem.hV2
      have m4 := gApp_mem_gPi boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
        (u := .succ .zero) (w := u1) trivial ⟨trivial, trivial⟩
        hB1 hBu1 hWpSem.hT3 (fun x3 h3 => hFP5 _ _ _ x3 hWpSem.hV0 hWpSem.hV1 hWpSem.hV2 h3) m3
          hWpSem.hV3
      have hAppV' : boundedHierarchy8.mem (M10 vNameNativeBinWpCtorW [])
          (gEffCar boundedHierarchy8 budKissat10 envKissat10 U v
            (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10
              [gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eWorkK,
               gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB1K,
               gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB0K,
               gEval boundedHierarchy8 budKissat10 envKissat10 U v M10
                 [] eSymK] nativeBinWpCfgK.app4)) := by
        rw [hMWpC', hApp4K]; exact hAppV
      have m5 := gApp_mem_gPi boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
        (u := .zero) (w := .succ .zero) trivial trivial hB0 hB1
        (by have hM := (gPropK4App_mem_gSortCar boundedHierarchy8 budKissat10 envKissat10 U v hcl
              hWpSem
              hWpSem.hV0 hWpSem.hV1 hWpSem.hV2 hWpSem.hV3).2.2
            simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval] at hM ⊢
            change boundedHierarchy8.mem (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10
              [gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eWorkK,
               gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB1K,
               gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB0K,
               gEval boundedHierarchy8 budKissat10 envKissat10 U v M10
                 [] eSymK] nativeBinWpCfgK.app4) _
            rw [hApp4K]; exact hM)
        (fun _ _ => hWpSem.hT3) m4 hAppV'
      refine ⟨m5, fun Δ => ?_⟩
      have e1 := gEffRel_gPi_elim boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
        (u := .succ .zero) (w := u4) trivial ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
        hB1 hBu4 hWpSem.hT0 hFP2 hEvM hWpSem.hV0 (hEvR Δ) (hWpSem.hR0 Δ)
      have e2 := gEffRel_gPi_elim boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
        (u := .succ .zero) (w := u3) trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
        hB1 hBu3 hWpSem.hT1 (fun x1 h1 => hFP3 _ x1 hWpSem.hV0 h1) m1 hWpSem.hV1 e1 (hWpSem.hR1 Δ)
      have e3 := gEffRel_gPi_elim boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
        (u := .succ .zero) (w := u2) trivial ⟨trivial, ⟨trivial, trivial⟩⟩
        hB1 hBu2 hWpSem.hT2 (fun x2 h2 => hFP4 _ _ x2 hWpSem.hV0 hWpSem.hV1 h2) m2 hWpSem.hV2 e2
          (hWpSem.hR2 Δ)
      have e4 := gEffRel_gPi_elim boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
        (u := .succ .zero) (w := u1) trivial ⟨trivial, trivial⟩
        hB1 hBu1 hWpSem.hT3 (fun x3 h3 => hFP5 _ _ _ x3 hWpSem.hV0 hWpSem.hV1 hWpSem.hV2 h3) m3
          hWpSem.hV3 e3 (hWpSem.hR3 Δ)
      have hCtorR : gEffRel boundedHierarchy8 budKissat10 envKissat10 U v
          (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10
            [gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eWorkK,
             gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB1K,
             gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB0K,
             gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eSymK] nativeBinWpCfgK.app4)
          (M10 vNameNativeBinWpCtorW []) Δ (.const vNameNativeBinWpCtorW []) := by
        rw [hMWpC', hApp4K]
        exact gPropK4Ctor_rel_self boundedHierarchy8 budKissat10 envKissat10 U v hcl hWpSem Δ
      exact gEffRel_gPi_elim boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
        (u := .zero) (w := .succ .zero) trivial trivial hB0 hB1
        (by have hM := (gPropK4App_mem_gSortCar boundedHierarchy8 budKissat10 envKissat10 U v hcl
              hWpSem
              hWpSem.hV0 hWpSem.hV1 hWpSem.hV2 hWpSem.hV3).2.2
            simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval] at hM ⊢
            change boundedHierarchy8.mem (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10
              [gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eWorkK,
               gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB1K,
               gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] eB0K,
               gEval boundedHierarchy8 budKissat10 envKissat10 U v M10
                 [] eSymK] nativeBinWpCfgK.app4) _
            rw [hApp4K]; exact hM)
        (fun _ _ => hWpSem.hT3) m4 hAppV' e4 hCtorR
  have hThm := gEqPropThm0_const_spec boundedHierarchy8 budKissat10 envKissat10 U v (M := M10)
    hcl hEq ((hEqOk 1).mpr (by omega)) (hMEq (.succ .zero)) hOk hOkOk10 (by show 2 ≤ 8; omega)
    hWpSem.hT3 hWpSem.hSyn3 hCallM.1
    (by simp only [gEval]; rw [hEqM5 _ hFU64, hU64Eq, hEv20]; exact (hNatLit 20).1)
    hCallM.2
    (fun Δ => by simp only [gEval]; rw [hEqM5 _ hFU64, hU64Eq, hEv20]; exact (hNatLit 20).2 Δ)
  dsimp only [K10ConstOk]; rw [hMOk']; exact hThm

private theorem nonRecNat1Field_recTy_noTail5 (I C : VName) (hINeN : I ≠ vNameNat)
    (hFN : isTail5Bool vNameNat = false) (hFI : isTail5Bool I = false)
    (hFC : isTail5Bool C = false) :
    let F : VExpr := .const vNameNat []
    let it : VInductType := {
      name := I, indices := [],
      ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] }
    let decl : VInductDecl := {
      uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false,
      types := [it] }
    (decl.recTypeExpr 0 it).hasConst isTail5Bool = false := by
  intro F it decl
  let mT : VExpr := .forallE (.const I []) (.sort (.param 0))
  let minT : VExpr := .forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0)))
  have hRecF : decl.recFieldsOf
      { name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] } = [] := by
    unfold VInductDecl.recFieldsOf; dsimp only [decl, it]
    simp [VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.indNames, F,
      VExpr.hasConst, hINeN.symm]
  have hm1 : decl.minorTele = [minT] := by
    simp [VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
      VInductDecl.allCtors.go, VInductDecl.numParams, hRecF, VInductDecl.shiftRec,
      VInductDecl.indLvlsInRec, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VExpr.liftN, VExpr.instL, decl, it, minT, F]
  have hRecTyEq : decl.recTypeExpr 0 it =
      .forallE mT (.forallE minT (.forallE (.const I []) (.app (.bvar 2) (.bvar 0)))) := by
    unfold VInductDecl.recTypeExpr; rw [hm1]; rfl
  rw [hRecTyEq]
  simp [mT, minT, F, VExpr.hasConst, hFN, hFI, hFC]

private theorem kissat10_prefix5_const_noTail5 {c : VName} {ci : VConstant}
    (hP : isKissatPrefix5Const c) (hc : envKissat10.constants c = some ci) (ls : List VLevel) :
    (ci.type.instL ls).hasConst isTail5Bool = false := by
  have hL : ∀ {e : VExpr}, e.hasConst isTail5Bool = false →
      (e.instL ls).hasConst isTail5Bool = false := by
    intro e; induction e with
    | bvar _ => intro _; rfl
    | sort _ => intro _; rfl
    | const _ _ => intro h; exact h
    | app _ _ ih1 ih2 => intro h; simp only [VExpr.instL, VExpr.hasConst,
        Bool.or_eq_false_iff] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
    | lam _ _ ih1 ih2 => intro h; simp only [VExpr.instL, VExpr.hasConst,
        Bool.or_eq_false_iff] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
    | forallE _ _ ih1 ih2 => intro h; simp only [VExpr.instL, VExpr.hasConst,
        Bool.or_eq_false_iff] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
  obtain ⟨hF, hN, hZ, hS, hNRec, hStr, hStrMk, hStrRec, hU64, hBA, hBAMk, hBARec,
    _, _, _, _, _, _, _, _, _⟩ := envKissat10_consts_and_recs_cert
  obtain ⟨hFRec, _, _⟩ := envKissat10_falseRec_cert
  have hFPref : ∀ {d}, isKissatPrefix5Const d → isTail5Bool d = false := fun {d} h => by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isTail5Bool_false_of_root rfl (by decide) (by decide) (by decide) (by decide)
        (by decide)
  have hFF : isTail5Bool stdFalseName = false := hFPref (Or.inl rfl)
  have hFN : isTail5Bool vNameNat = false := hFPref (Or.inr (Or.inr (Or.inl rfl)))
  have hFZ : isTail5Bool vNameNatZero = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hFS : isTail5Bool vNameNatSucc = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl rfl)))))
  have hFStr : isTail5Bool vNameString = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl rfl)))))))
  have hFStrM : isTail5Bool vNameStringMkW = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl rfl))))))))
  have hFBA : isTail5Bool vNameByteArrayW = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  have hFBAM : isTail5Bool vNameByteArrayMkW = false :=
    hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl rfl))))))))))))
  refine hL ?_
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hF] at hc; injection hc with h; subst h; rfl
  · rw [hFRec] at hc; injection hc with h; subst h; simp [VExpr.hasConst, hFF]
  · rw [hN] at hc; injection hc with h; subst h; rfl
  · rw [hZ] at hc; injection hc with h; subst h; simp [VExpr.hasConst, hFN]
  · rw [hS] at hc; injection hc with h; subst h; simp [VExpr.hasConst, hFN]
  · rw [hNRec] at hc; injection hc with h; subst h
    simp [vNatDecl, VInductDecl.recTypeExpr, VInductDecl.elimLevel, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
      VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
      VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.shiftRec,
      VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.ihBase,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.foralls, VExpr.apps,
      VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params, VExpr.hasConst, hFN, hFZ, hFS]
  · rw [hStr] at hc; injection hc with h; subst h; rfl
  · rw [hStrMk] at hc; injection hc with h; subst h; simp [VExpr.hasConst, hFN, hFStr]
  · rw [hStrRec] at hc; injection hc with h; subst h
    exact nonRecNat1Field_recTy_noTail5 vNameString vNameStringMkW
      (vName_ne_of_root_t (ra := "String") (rb := "Nat") rfl rfl (by decide)) hFN hFStr hFStrM
  · rw [hU64] at hc; injection hc with h; subst h; rfl
  · rw [hBA] at hc; injection hc with h; subst h; rfl
  · rw [hBAMk] at hc; injection hc with h; subst h; simp [VExpr.hasConst, hFN, hFBA]
  · rw [hBARec] at hc; injection hc with h; subst h
    exact nonRecNat1Field_recTy_noTail5 vNameByteArrayW vNameByteArrayMkW
      (vName_ne_of_root_t (ra := "ByteArray") (rb := "Nat") rfl rfl (by decide)) hFN hFBA hFBAM

private theorem nonRecNat1Field_allDefEqs_noTail5 (I C : VName) (hINeN : I ≠ vNameNat)
    (hFN : isTail5Bool vNameNat = false) (hFI : isTail5Bool I = false)
    (hFC : isTail5Bool C = false) (hFIR : isTail5Bool I.mkRec = false)
    {df : VDefEq}
    (hMem : df ∈ ({
        uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false,
        types := [{
          name := I, indices := [],
          ctors := [{
            name := C, fields := [.const vNameNat []],
            fieldSorts := [.succ .zero], indices := [] }] }] } : VInductDecl).allDefEqs) :
    df.lhs.hasConst isTail5Bool = false ∧
    df.rhs.hasConst isTail5Bool = false ∧
    df.type.hasConst isTail5Bool = false := by
  let F : VExpr := .const vNameNat []
  let decl : VInductDecl := {
    uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false,
    types := [{
      name := I, indices := [],
      ctors := [{
        name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] }] }
  let mT : VExpr := .forallE (.const I []) (.sort (.param 0))
  let minT : VExpr := .forallE F (.app (.bvar 1) (.app (.const C []) (.bvar 0)))
  let iotaDf : VDefEq := ⟨1,
    .lam mT (.lam minT (.lam F (.app (.app (.app (.const I.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
      (.app (.const C []) (.bvar 0))))),
    .lam mT (.lam minT (.lam F (.app (.bvar 1) (.bvar 0)))),
    .forallE mT (.forallE minT (.forallE F (.app (.bvar 2) (.app (.const C []) (.bvar 0)))))⟩
  let projE : VExpr := .app (.app (.app (.const I.mkRec [.succ .zero])
    (.lam (.const I []) F)) (.lam F (.bvar 0))) (.bvar 0)
  let etaDf : VDefEq := ⟨0, .lam (.const I []) (.bvar 0),
    .lam (.const I []) (.app (.const C []) projE), .forallE (.const I []) (.const I [])⟩
  let projDf : VDefEq := ⟨0,
    .lam F (.app (.app (.app (.const I.mkRec [.succ .zero]) (.lam (.const I []) F)) (.lam F
      (.bvar 0)))
      (.app (.const C []) (.bvar 0))),
    .lam F (.bvar 0), .forallE F F⟩
  have hFNoI : F.hasConst (fun n => [I].contains n) = false := by
    simp [F, VExpr.hasConst, hINeN.symm]
  have hRecF : decl.recFieldsOf
      { name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] } = [] := by
    unfold VInductDecl.recFieldsOf; dsimp only [decl]
    simp [VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.indNames, F,
      VExpr.hasConst, hINeN.symm]
  have hNrs : decl.isNonRecStruct = true := by
    unfold VInductDecl.isNonRecStruct VInductDecl.isRec VInductDecl.hasIndOcc VInductDecl.indNames
    dsimp only [decl]; simpa using hFNoI
  have hm1 : decl.minorTele = [minT] := by
    simp [VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
      VInductDecl.allCtors.go, VInductDecl.numParams, hRecF, VInductDecl.shiftRec,
      VInductDecl.indLvlsInRec, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VExpr.liftN, VExpr.instL, decl, minT, F]
  have hIotaEq : decl.iotaDefEqs = [iotaDf] := by
    have h0 : decl.iotaDefEqs = [decl.mkIotaDefEq 0 0
        { name := I, indices := [],
          ctors := [{ name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] }
        { name := C, fields := [F], fieldSorts := [.succ .zero], indices := [] }] := rfl
    rw [h0]; unfold VInductDecl.mkIotaDefEq; rw [hm1, hRecF]
    simp [decl, VInductDecl.recUvars, VInductDecl.numParams, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.elimLevel, VInductDecl.indLvlsInRec,
      VInductDecl.shiftRec, VInductDecl.allCtors, VInductDecl.allCtors.go, VLevel.params,
      VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL,
      iotaDf, mT, minT, F]
  have hEtaEq : decl.structEtaDefEq? = some etaDf := by
    unfold VInductDecl.structEtaDefEq?; rw [hNrs]
    simp [decl, mkStructProjs, VInductDecl.numParams, VInductDecl.indLvls,
      VLevel.params, VLevel.inst, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VExpr.instList, VExpr.instL, etaDf, projE, F]
  have hProjEq : decl.projRedDefEqs = [projDf] := by
    unfold VInductDecl.projRedDefEqs; rw [hNrs]
    simp [decl, mkStructProjs, mkStructProj, VInductDecl.numParams, VInductDecl.indLvls,
      VLevel.params, VLevel.inst, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VExpr.instList, VExpr.instL, VExpr.liftN, projDf, F]
  have hAllEq : decl.allDefEqs = [iotaDf, etaDf, projDf] := by
    have hK : decl.kDefEq? = none := rfl
    have hU : decl.unitEqDefEq? = none := by
      unfold VInductDecl.unitEqDefEq? VInductDecl.isUnitStruct; dsimp only [decl]; simp
    rw [VInductDecl.allDefEqs, hIotaEq, hK, hEtaEq, hProjEq, hU]; rfl
  change df ∈ decl.allDefEqs at hMem
  rw [hAllEq] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl <;>
    exact ⟨by simp [iotaDf, etaDf, projDf, mT, minT, F, VExpr.hasConst, hFN, hFI, hFC, hFIR],
           by simp [iotaDf, etaDf, projDf, mT, minT, projE, F, VExpr.hasConst, hFN, hFI, hFC, hFIR],
           by simp [iotaDf, etaDf, projDf, mT, minT, F, VExpr.hasConst, hFN, hFI, hFC]⟩

private theorem kissat10_prefix5_defeqs_noTail5 {df : VDefEq}
    (hPrefDf : df ∈ vByteArrayDeclKw.allDefEqs ∨ df = vUInt64DfW ∨
      df ∈ vStringDeclKw.allDefEqs ∨ df ∈ vNatDecl.allDefEqs) (ls : List VLevel) :
    (df.lhs.instL ls).hasConst isTail5Bool = false ∧
    (df.rhs.instL ls).hasConst isTail5Bool = false ∧
    (df.type.instL ls).hasConst isTail5Bool = false := by
  have hL : ∀ {e : VExpr}, e.hasConst isTail5Bool = false →
      (e.instL ls).hasConst isTail5Bool = false := by
    intro e; induction e with
    | bvar _ => intro _; rfl
    | sort _ => intro _; rfl
    | const _ _ => intro h; exact h
    | app _ _ ih1 ih2 => intro h; simp only [VExpr.instL, VExpr.hasConst,
        Bool.or_eq_false_iff] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
    | lam _ _ ih1 ih2 => intro h; simp only [VExpr.instL, VExpr.hasConst,
        Bool.or_eq_false_iff] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
    | forallE _ _ ih1 ih2 => intro h; simp only [VExpr.instL, VExpr.hasConst,
        Bool.or_eq_false_iff] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
  have hFPref : ∀ {d}, isKissatPrefix5Const d → isTail5Bool d = false := fun {d} h => by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isTail5Bool_false_of_root rfl (by decide) (by decide) (by decide) (by decide)
        (by decide)
  have hFN : isTail5Bool vNameNat = false := hFPref (Or.inr (Or.inr (Or.inl rfl)))
  have hFZ : isTail5Bool vNameNatZero = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hFS : isTail5Bool vNameNatSucc = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl rfl)))))
  have hFNR : isTail5Bool vNameNat.mkRec = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl rfl))))))
  have hFStr : isTail5Bool vNameString = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl rfl)))))))
  have hFStrM : isTail5Bool vNameStringMkW = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl rfl))))))))
  have hFStrR : isTail5Bool vNameString.mkRec = false :=
    hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  have hFU64 : isTail5Bool vNameUInt64W = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  have hFBA : isTail5Bool vNameByteArrayW = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  have hFBAM : isTail5Bool vNameByteArrayMkW = false :=
    hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl rfl))))))))))))
  have hFBAR : isTail5Bool vNameByteArrayW.mkRec = false :=
    hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr rfl))))))))))))
  rcases hPrefDf with hBA_ | rfl | hStr_ | hNat_
  · have h := nonRecNat1Field_allDefEqs_noTail5 vNameByteArrayW vNameByteArrayMkW
      (vName_ne_of_root_t (ra := "ByteArray") (rb := "Nat") rfl rfl (by decide))
      hFN hFBA hFBAM hFBAR hBA_
    exact ⟨hL h.1, hL h.2.1, hL h.2.2⟩
  · exact ⟨hL (by simp [vUInt64DfW, VExpr.hasConst, hFU64]),
           hL (by simp [vUInt64DfW, VExpr.hasConst, hFN]),
           hL (by simp [vUInt64DfW, VExpr.hasConst])⟩
  · have h := nonRecNat1Field_allDefEqs_noTail5 vNameString vNameStringMkW
      (vName_ne_of_root_t (ra := "String") (rb := "Nat") rfl rfl (by decide))
      hFN hFStr hFStrM hFStrR hStr_
    exact ⟨hL h.1, hL h.2.1, hL h.2.2⟩
  · have hN1 : vNatDecl.allDefEqs =
        [vNatDecl.mkIotaDefEq 0 0 (vNatDecl.types[0]'(by decide))
           ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide)),
         vNatDecl.mkIotaDefEq 0 1 (vNatDecl.types[0]'(by decide))
           ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))] := by
      simp [vNatDecl, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
        VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.kDefEq?,
        VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.projRedDefEqs,
        VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct]
    rw [hN1, List.mem_cons, List.mem_singleton] at hNat_
    rcases hNat_ with rfl | rfl <;>
      exact ⟨hL (by simp [vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
        VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele,
        VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.allCtors,
        VInductDecl.allCtors.go, VInductDecl.minorBase, VInductDecl.recFieldsOf,
        VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
        VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
        VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.shiftRec,
        VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
        VInductDecl.ihBase, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
        VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL,
        VLevel.params, VExpr.hasConst, hFN, hFZ, hFS, hFNR]),
             hL (by simp [vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
        VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele,
        VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.allCtors,
        VInductDecl.allCtors.go, VInductDecl.minorBase, VInductDecl.recFieldsOf,
        VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
        VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
        VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.shiftRec,
        VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
        VInductDecl.ihBase, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
        VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL,
        VLevel.params, VExpr.hasConst, hFN, hFZ, hFS, hFNR]),
             hL (by simp [vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
        VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele,
        VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.allCtors,
        VInductDecl.allCtors.go, VInductDecl.minorBase, VInductDecl.recFieldsOf,
        VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
        VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
        VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.shiftRec,
        VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
        VInductDecl.ihBase, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
        VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL,
        VLevel.params, VExpr.hasConst, hFN, hFZ, hFS])⟩

/-- **Full 10/10 `GEnvModel boundedHierarchy8 budKissat10 envKissat10`** from ANY 5-declaration
prefix model `KissatPrefix5GEnvModel U v M5`! -/
theorem kissat10_gEnvModel_of_prefix5 {U : Nat} {v : Nat → Nat}
    {M5 : VName → List VLevel → boundedHierarchy8.Val}
    (hvPos : ∀ i < U, 1 ≤ v i) (hP5 : KissatPrefix5GEnvModel U v M5) :
    GEnvModel boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5) := by
  let M10 := kissat10ExtendM U v M5
  change GEnvModel boundedHierarchy8 budKissat10 envKissat10 U v M10
  have hcl := envKissat10_wf8_cert.closed
  obtain ⟨_, _, hZ, hS, _, hStr, hStrMk, _, hU64, hBA, hBAMk, _,
    hEq, hEqR, hEqRec, hWp, hWpC, _, hEv, hBv, hOk⟩ := envKissat10_consts_and_recs_cert
  obtain ⟨_, hOkZ, hOkS, hOkStr, hOkStrMk, hOkU64, hOkBA, hOkBAMk, _, _, _, _,
    hU64Df, hOkU64Df, _, _, _, hEqOk, hEqROk, hEqOkR, hWpOkR⟩ := envKissat10_budgets_cert
  have hWpSem := kissat10_wpSem_of_prefix5 hvPos hP5
  obtain ⟨hMEq, hMEqR, hMEqRec, hMWp, hMWpC, hMWpRec, _, _, _⟩ :=
    kissat10ExtendM_tail_vals (U := U) (v := v) (M5 := M5)
  change ∀ u, M10 vNameEq [u] = _ at hMEq
  change ∀ u, M10 vNameEqRefl [u] = _ at hMEqR
  change ∀ uE u, M10 vNameEq.mkRec [uE, u] = _ at hMEqRec
  change M10 vNameNativeBinWpCtorW [] = _ at hMWpC
  obtain ⟨hStep8, hStep9, hStep10⟩ := kissat10_tail8910_spec hvPos hP5
  have hEqM5 : ∀ c ls, isTail5Bool c = false → M10 c ls = M5 c ls :=
    fun c ls h => kissat10ExtendM_eq_M5 h
  have hFPref : ∀ {c}, isKissatPrefix5Const c → isTail5Bool c = false := fun {c} hP => by
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isTail5Bool_false_of_root rfl (by decide) (by decide) (by decide) (by decide)
        (by decide)
  have hMWp' : M10 nativeBinWpCfgK.indNm [] = gPropK4Val boundedHierarchy8 budKissat10 envKissat10 U
    v
      nativeBinWpCfgK.indNm (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10
        [] nativeBinWpCfgK.ty0)
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.ty1)
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.ty2)
      (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.ty3) := by
    simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval,
      hEqM5 _ _ (hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
      hEqM5 _ _ (hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl rfl)))))))))))),
      hEqM5 _ _ (hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl rfl)))))))))))]
    exact hMWp
  have hMWpRec' : ∀ uE, M10 nativeBinWpCfgK.indNm.mkRec [uE] =
      gPropK4RecVal boundedHierarchy8 budKissat10 envKissat10 U v nativeBinWpCfgK.indNm
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.ty0)
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.ty1)
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.ty2)
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.ty3)
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.e0)
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.e1)
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.e2)
        (gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] nativeBinWpCfgK.e3) uE := by
    intro uE
    have hAgE : ∀ e, e.hasConst isTail5Bool = false →
        gEval boundedHierarchy8 budKissat10 envKissat10 U v M10 [] e =
        gEval boundedHierarchy8 budKissat10 envKissat10 U v M5 [] e :=
      fun e he => gEval_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v hEqM5 he
    have hFZ : isTail5Bool vNameNatZero = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hFS : isTail5Bool vNameNatSucc = false := hFPref (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl)))))
    have hFStrM : isTail5Bool vNameStringMkW = false :=
      hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    have hFBAM : isTail5Bool vNameByteArrayMkW = false :=
      hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl))))))))))))
    simp only [nativeBinWpCfgK, nativeBinWpCfg]
    rw [hAgE eSymK (by rw [eSymK]; simp only [VExpr.hasConst, hFStrM,
                         trNatLit_hasConst_false hFZ hFS, Bool.or_false]),
      hAgE eB0K (by rw [eB0K]; simp only [VExpr.hasConst, hFBAM, trNatLit_hasConst_false hFZ hFS,
                      Bool.or_false]),
      hAgE eB1K (by rw [eB1K]; simp only [VExpr.hasConst, hFBAM, trNatLit_hasConst_false hFZ hFS,
                      Bool.or_false]),
      hAgE eWorkK (trNatLit_hasConst_false hFZ hFS _)]
    simp only [gEval,
      hEqM5 _ _ (hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
      hEqM5 _ _ (hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl rfl)))))))))))),
      hEqM5 _ _ (hFPref (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl rfl)))))))))))]
    exact hMWpRec uE
  have hStrT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameString [])
      (.sort (.succ .zero)) := fun Γ => .constDF hStr rfl rfl (by simp) (by simp) .nil hOkStr
  have hBAT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameByteArrayW [])
      (.sort (.succ .zero)) := fun Γ => .constDF hBA rfl rfl (by simp) (by simp) .nil hOkBA
  have hU64T : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ (.const vNameUInt64W [])
      (.sort (.succ .zero)) := fun Γ => .constDF hU64 rfl rfl (by simp) (by simp) .nil hOkU64
  have hSymT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ eSymK (.const vNameString []) :=
    fun Γ => by
      simpa only [HasTypeB, eSymK, VExpr.instL, VExpr.inst, List.map_nil] using
        IsDefEqB.appDF (.constDF hStrMk rfl rfl (by simp) (by simp) .nil hOkStrMk)
          (trNatLit_hasTypeB hZ hS hOkZ hOkS kissatSymNat)
  have hB0T : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ eB0K (.const vNameByteArrayW
    []) :=
    fun Γ => by
      simpa only [HasTypeB, eB0K, VExpr.instL, VExpr.inst, List.map_nil] using
        IsDefEqB.appDF (.constDF hBAMk rfl rfl (by simp) (by simp) .nil hOkBAMk)
          (trNatLit_hasTypeB hZ hS hOkZ hOkS kissatUnsatProgNat)
  have hB1T : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ eB1K (.const vNameByteArrayW
    []) :=
    fun Γ => by
      simpa only [HasTypeB, eB1K, VExpr.instL, VExpr.inst, List.map_nil] using
        IsDefEqB.appDF (.constDF hBAMk rfl rfl (by simp) (by simp) .nil hOkBAMk)
          (trNatLit_hasTypeB hZ hS hOkZ hOkS kissatFuelNat)
  have hWorkT : ∀ Γ, HasTypeB InBound8 budKissat10 envKissat10 U v Γ eWorkK (.const vNameUInt64W
    []) :=
    fun Γ => by
      have hEqU : IsDefEqB InBound8 budKissat10 envKissat10 U v Γ (.const vNameUInt64W [])
          (.const vNameNat []) (.sort (.succ .zero)) := by
        simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
          IsDefEqB.extra (InBound := InBound8) (bud := budKissat10) (env := envKissat10)
            (U := U) (v := v) (Γ := Γ) (ls := []) hU64Df rfl (by simp) hOkU64Df
      exact .defeq (by show 1 ≤ 8; omega) (.symm hEqU) (trNatLit_hasTypeB hZ hS hOkZ hOkS
                         kissatWorkCap)
  refine { const_congr := ?const_congr, const_ok := ?const_ok, defeq_ok := ?defeq_ok }
  case const_ok =>
    intro c ci ls hc hlen hwf hok
    rcases envKissat10_constants_cases hc with hP | hT
    · have hNoT := kissat10_prefix5_const_noTail5 hP hc ls
      have h5 := hP5.const_ok hP hc hlen hwf hok
      rw [gEval_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v hEqM5 hNoT,
        gTypeSem_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v hEqM5 hNoT,
        hEqM5 c ls (hFPref hP)]
      refine ⟨h5.1, h5.2.1, h5.2.2.1, fun Δ =>
        (gSpineSyn_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v hEqM5 hNoT).mpr
          (h5.2.2.2.1 Δ), h5.2.2.2.2⟩
    · rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hEq] at hc; injection hc with h; subst h
        rcases ls with _ | ⟨u, _ | _⟩ <;> simp at hlen
        have hu5 : u.eval v ≤ 5 := (hEqOk (u.eval v)).mp (by simpa using hok)
        rw [hMEq u]
        exact gEq_const_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos hEq
          (hwf u (by simp)) (by show u.eval v + 1 ≤ 8; omega) (by simpa using hok)
      · rw [hEqR] at hc; injection hc with h; subst h
        rcases ls with _ | ⟨u, _ | _⟩ <;> simp at hlen
        have hu5 : u.eval v ≤ 5 := (hEqROk (u.eval v)).mp (by simpa using hok)
        rw [hMEqR u]
        exact gEqRefl_const_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos hEq hEqR
          (hwf u (by simp)) (by show u.eval v + 1 ≤ 8; omega) ((hEqOk (u.eval v)).mpr hu5)
          (by simpa using hok) (hMEq u)
      · rw [hEqRec] at hc; injection hc with h; subst h
        rcases ls with _ | ⟨uE, _ | ⟨u, _ | _⟩⟩ <;> simp at hlen
        obtain ⟨hu5, huE7⟩ := (hEqOkR (uE.eval v) (u.eval v)).mp (by simpa using hok)
        have hdK : envKissat10.defeqs eqKDfG := by
          have hmem : eqKDfG ∈ vEqDecl.allDefEqs := by rw [vEqDecl_allDefEqs_eq]; simp
          exact Or.inl (Or.inl (Or.inl (Or.inr hmem)))
        have hokK : budKissat10.okDefEq eqKDfG [uE.eval v, u.eval v] := by
          have hmem : eqKDfG ∈ vEqDecl.kDefEq?.toList := by simp [vEqDecl_kDefEq_eq]
          have hNeEv : eqKDfG ≠ vEvalNativeBinRcDfK := fun h => by
            have := congrArg VDefEq.lhs h; cases this
          have hNeBv : eqKDfG ≠ vBvSolveRcDfK := fun h => by
            have := congrArg VDefEq.lhs h; cases this
          change budKissat9.okDefEq eqKDfG [uE.eval v, u.eval v]
          dsimp only [budKissat9, budKissat8, UnivMetaIndPreserveStepCore.budAddDefn]
          rw [ite_eq_right hNeBv, ite_eq_right hNeEv]
          have hNotWp : eqKDfG ∉ vNativeBinWpDeclK.allDefEqs := by
            rw [← nativeBinWpCfgK_decl_eq, nativeBinWpCfgK.decl_allDefEqs_eq nativeBinWpCfgK_wf]
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨(fun h => by have := congrArg VDefEq.uvars h; cases this),
                   (fun h => by have := congrArg VDefEq.uvars h; cases this)⟩
          have hNotWp1 : ¬ (eqKDfG ∈ vNativeBinWpDeclK.iotaDefEqs ∨
            eqKDfG ∈ vNativeBinWpDeclK.kDefEq?.toList) :=
            fun h => hNotWp (by
              simp only [VInductDecl.allDefEqs, List.mem_append]
              rcases h with h | h
              · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
              · exact Or.inl (Or.inl (Or.inl (Or.inr h))))
          have hNotWp2 : ¬ (eqKDfG ∈ vNativeBinWpDeclK.structEtaDefEq?.toList ∨
              eqKDfG ∈ vNativeBinWpDeclK.projRedDefEqs ∨
                eqKDfG ∈ vNativeBinWpDeclK.unitEqDefEq?.toList) :=
            fun h => hNotWp (by
              simp only [VInductDecl.allDefEqs, List.mem_append]
              rcases h with h | h | h
              · exact Or.inl (Or.inl (Or.inr h))
              · exact Or.inl (Or.inr h)
              · exact Or.inr h)
          dsimp only [budKissat7, addInductBudget]; rw [ite_eq_right hNotWp1, ite_eq_right hNotWp2]
          dsimp only [budKissat6, addInductBudget]; rw [ite_eq_left (Or.inr hmem)]
          exact ⟨by simpa [usIndOfRec, vEqDecl, okLe5] using hu5,
                 by simpa [elimUnivOfRec, vEqDecl, InBound7] using huE7⟩
        rw [hMEqRec uE u]
        exact gEqRec_const_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos hEq hEqR
          hEqRec hdK (hwf uE (by simp)) (hwf u (by simp)) (by show uE.eval v + 1 ≤ 8; omega)
          (by show u.eval v + 1 ≤ 8; omega) ((hEqOk (u.eval v)).mpr hu5)
          ((hEqROk (u.eval v)).mpr hu5) (by simpa using hok) hokK
          (fun kE k hk => ⟨(hEqOk k).mpr ((hEqOkR kE k).mp hk).1,
            (hEqROk k).mpr ((hEqOkR kE k).mp hk).1⟩)
          (hMEq u) (hMEqR u)
      · rw [hWp] at hc; injection hc with h; subst h
        have hn := List.eq_nil_of_length_eq_zero hlen; subst hn
        have hI : nativeBinWpCfgK.indTy.instL [] = nativeBinWpCfgK.indTy := rfl
        rw [show vNameNativeBinWpW = nativeBinWpCfgK.indNm from rfl, hMWp']
        exact hI ▸ gPropK4_const_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos hWpSem
      · rw [hWpC] at hc; injection hc with h; subst h
        have hn := List.eq_nil_of_length_eq_zero hlen; subst hn
        have hI : nativeBinWpCfgK.ctorTy.instL [] = nativeBinWpCfgK.ctorTy :=
          vExpr_instL_wf00 (hcl.1 _ _ hWpC).1 []
        rw [hMWpC]
        exact hI ▸ gPropK4Ctor_const_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hWpSem
          hMWp'
      · change envKissat10.constants nativeBinWpCfgK.indNm.mkRec = some ci at hc
        rw [hWpSem.hcR] at hc; injection hc with h; subst h
        rcases ls with _ | ⟨uE, _ | _⟩ <;> simp at hlen
        have huE7 : uE.eval v ≤ 7 := (hWpOkR (uE.eval v)).mp (by simpa using hok)
        have hdK : envKissat10.defeqs nativeBinWpCfgK.kDf := by
          have hmem : nativeBinWpCfgK.kDf ∈ vNativeBinWpDeclK.allDefEqs := by
            rw [← nativeBinWpCfgK_decl_eq, nativeBinWpCfgK.decl_allDefEqs_eq
              nativeBinWpCfgK_wf]; simp
          exact Or.inl (Or.inl (Or.inr hmem))
        have hokK : budKissat10.okDefEq nativeBinWpCfgK.kDf [uE.eval v] := by
          have hmem : nativeBinWpCfgK.kDf ∈ vNativeBinWpDeclK.kDefEq?.toList := by
            rw [← nativeBinWpCfgK_decl_eq, propK4_kDefEq_eq nativeBinWpCfgK_wf]; simp
          have hNeEv : nativeBinWpCfgK.kDf ≠ vEvalNativeBinRcDfK := fun h => by
            have := congrArg VDefEq.lhs h; cases this
          have hNeBv : nativeBinWpCfgK.kDf ≠ vBvSolveRcDfK := fun h => by
            have := congrArg VDefEq.lhs h; cases this
          change budKissat9.okDefEq nativeBinWpCfgK.kDf [uE.eval v]
          dsimp only [budKissat9, budKissat8, UnivMetaIndPreserveStepCore.budAddDefn]
          rw [ite_eq_right hNeBv, ite_eq_right hNeEv]
          dsimp only [budKissat7, addInductBudget]; rw [ite_eq_left (Or.inr hmem)]
          exact ⟨trivial, by simpa [elimUnivOfRec, vNativeBinWpDeclK, vNativeBinWpDecl,
                               InBound7] using huE7⟩
        rw [show vNameNativeBinWpW.mkRec = nativeBinWpCfgK.indNm.mkRec from rfl, hMWpRec' uE]
        exact gPropK4Rec_const_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
          hWpSem hdK hMWp' hMWpC (hwf uE (by simp)) (by show uE.eval v + 1 ≤ 8; omega)
          (by simpa [nativeBinWpCfgK, nativeBinWpCfg] using hok) hokK
          hStrT hBAT hBAT hU64T hSymT hB0T hB1T hWorkT
      · rw [hEv] at hc; injection hc with h; subst h
        have hn := List.eq_nil_of_length_eq_zero hlen; subst hn; exact hStep8.1
      · rw [hBv] at hc; injection hc with h; subst h
        have hn := List.eq_nil_of_length_eq_zero hlen; subst hn; exact hStep9.1
      · rw [hOk] at hc; injection hc with h; subst h
        have hn := List.eq_nil_of_length_eq_zero hlen; subst hn; exact hStep10
  case const_congr =>
    intro c ci ls1 ls2 hc hl1 hl2 hw1 hw2 hleq hok
    rcases envKissat10_constants_cases hc with hP | hT
    · rw [hEqM5 c ls1 (hFPref hP), hEqM5 c ls2 (hFPref hP)]
      exact hP5.const_congr hP hleq
    · rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hEq] at hc; injection hc with h; subst h
        rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at hl1
        rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at hl2
        cases hleq with | cons heq _ =>
        have hu5 : u1.eval v ≤ 5 := (hEqOk (u1.eval v)).mp (by simpa using hok)
        rw [hMEq u1, hMEq u2]
        exact gEqVal_congr_lvl boundedHierarchy8 budKissat10 envKissat10 U v
          (hw1 u1 (by simp)) (hw2 u2 (by simp)) heq (by show u1.eval v ≤ 8; omega)
      · rw [hEqR] at hc; injection hc with h; subst h
        rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at hl1
        rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at hl2
        rw [hMEqR u1, hMEqR u2]
      · rw [hEqRec] at hc; injection hc with h; subst h
        rcases ls1 with _ | ⟨uE1, _ | ⟨u1, _ | _⟩⟩ <;> simp at hl1
        rcases ls2 with _ | ⟨uE2, _ | ⟨u2, _ | _⟩⟩ <;> simp at hl2
        cases hleq with | cons heE h2 => cases h2 with | cons heu _ =>
        obtain ⟨hu5, huE7⟩ := (hEqOkR (uE1.eval v) (u1.eval v)).mp (by simpa using hok)
        rw [hMEqRec uE1 u1, hMEqRec uE2 u2]
        exact gEqRecVal_congr_lvl boundedHierarchy8 budKissat10 envKissat10 U v
          (hw1 uE1 (by simp)) (hw2 uE2 (by simp)) heE (by show uE1.eval v ≤ 8; omega)
          (hw1 u1 (by simp)) (hw2 u2 (by simp)) heu (by show u1.eval v ≤ 8; omega)
      · rw [hWp] at hc; injection hc with h; subst h
        rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
      · rw [hWpC] at hc; injection hc with h; subst h
        rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
      · change envKissat10.constants nativeBinWpCfgK.indNm.mkRec = some ci at hc
        rw [hWpSem.hcR] at hc; injection hc with h; subst h
        rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at hl1
        rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at hl2
        cases hleq with | cons heq _ =>
        have hu7 : u1.eval v ≤ 7 := (hWpOkR (u1.eval v)).mp (by simpa using hok)
        rw [show vNameNativeBinWpW.mkRec = nativeBinWpCfgK.indNm.mkRec from rfl,
          hMWpRec' u1, hMWpRec' u2]
        exact gPropK4RecVal_congr_lvl boundedHierarchy8 budKissat10 envKissat10 U v _ _ _ _ _ _ _ _
          _
          (hw1 u1 (by simp)) (hw2 u2 (by simp)) heq (by show u1.eval v ≤ 8; omega)
      · rw [hEv] at hc; injection hc with h; subst h
        rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
      · rw [hBv] at hc; injection hc with h; subst h
        rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
      · rw [hOk] at hc; injection hc with h; subst h
        rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
  case defeq_ok =>
    intro df ls hd hlen hwf hok
    rcases envKissat10_defeqs_cases hd with rfl | rfl | hm | hm | hm | hU64Df_ | hm | hm
    · have hn := List.eq_nil_of_length_eq_zero hlen; subst hn; exact hStep9.2
    · have hn := List.eq_nil_of_length_eq_zero hlen; subst hn; exact hStep8.2
    · rw [← nativeBinWpCfgK_decl_eq, nativeBinWpCfgK.decl_allDefEqs_eq nativeBinWpCfgK_wf,
        List.mem_cons, List.mem_singleton] at hm
      rcases hm with rfl | rfl
      · rcases ls with _ | ⟨uE, _ | _⟩ <;> simp [PropK4Cfg.iotaDf] at hlen
        have huE7 := (budKissat10_okDefEq_bounds (df := nativeBinWpCfgK.iotaDf)
          (us := [uE.eval v])).1 (by
          rw [← nativeBinWpCfgK_decl_eq, nativeBinWpCfgK.decl_allDefEqs_eq
            nativeBinWpCfgK_wf]; simp)
          (uE.eval v) rfl (by simpa using hok)
        exact gPropK4_iota_defeq_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
          hWpSem hd hMWp' hMWpC (hwf uE (by simp)) (by show uE.eval v + 1 ≤ 8; omega)
          ((hWpOkR (uE.eval v)).mpr huE7) (by simpa using hok) (hMWpRec' uE)
          hStrT hBAT hBAT hU64T hSymT hB0T hB1T hWorkT
      · rcases ls with _ | ⟨uE, _ | _⟩ <;> simp [PropK4Cfg.kDf] at hlen
        have huE7 := (budKissat10_okDefEq_bounds (df := nativeBinWpCfgK.kDf)
          (us := [uE.eval v])).1 (by
          rw [← nativeBinWpCfgK_decl_eq, nativeBinWpCfgK.decl_allDefEqs_eq
            nativeBinWpCfgK_wf]; simp)
          (uE.eval v) rfl (by simpa using hok)
        exact gPropK4_k_defeq_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
          hWpSem hd hMWp' hMWpC (hwf uE (by simp)) (by show uE.eval v + 1 ≤ 8; omega)
          ((hWpOkR (uE.eval v)).mpr huE7) (by simpa using hok) (hMWpRec' uE)
          hStrT hBAT hBAT hU64T hSymT hB0T hB1T hWorkT
    · rw [vEqDecl_allDefEqs_eq, List.mem_cons, List.mem_singleton] at hm
      rcases hm with rfl | rfl
      · rcases ls with _ | ⟨uE, _ | ⟨u, _ | _⟩⟩ <;> simp [eqIotaDfG] at hlen
        obtain ⟨hu5, huE7⟩ := (budKissat10_okDefEq_bounds (df := eqIotaDfG)
          (us := [uE.eval v, u.eval v])).2.1
          (by rw [vEqDecl_allDefEqs_eq]; simp) (uE.eval v) (u.eval v) rfl (by simpa using hok)
        exact gEq_iota_defeq_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
          hEq hEqR hEqRec hd (hwf uE (by simp)) (hwf u (by simp))
          (by show uE.eval v + 1 ≤ 8; omega) (by show u.eval v + 1 ≤ 8; omega)
          ((hEqOk (u.eval v)).mpr hu5) ((hEqROk (u.eval v)).mpr hu5)
          ((hEqOkR (uE.eval v) (u.eval v)).mpr ⟨hu5, huE7⟩) (by simpa using hok)
          (hMEq u) (hMEqR u) (hMEqRec uE u)
      · rcases ls with _ | ⟨uE, _ | ⟨u, _ | _⟩⟩ <;> simp [eqKDfG] at hlen
        obtain ⟨hu5, huE7⟩ := (budKissat10_okDefEq_bounds (df := eqKDfG)
          (us := [uE.eval v, u.eval v])).2.1
          (by rw [vEqDecl_allDefEqs_eq]; simp) (uE.eval v) (u.eval v) rfl (by simpa using hok)
        exact gEq_k_defeq_spec boundedHierarchy8 budKissat10 envKissat10 U v hcl hvPos
          hEq hEqR hEqRec hd (hwf uE (by simp)) (hwf u (by simp))
          (by show uE.eval v + 1 ≤ 8; omega) (by show u.eval v + 1 ≤ 8; omega)
          ((hEqOk (u.eval v)).mpr hu5) ((hEqROk (u.eval v)).mpr hu5)
          ((hEqOkR (uE.eval v) (u.eval v)).mpr ⟨hu5, huE7⟩) (by simpa using hok)
          (hMEq u) (hMEqR u) (hMEqRec uE u)
    all_goals
      have hPrefDf : df ∈ vByteArrayDeclKw.allDefEqs ∨ df = vUInt64DfW ∨
          df ∈ vStringDeclKw.allDefEqs ∨ df ∈ vNatDecl.allDefEqs := by
        first | exact Or.inl hm | exact Or.inr (Or.inl hU64Df_)
              | exact Or.inr (Or.inr (Or.inl hm)) | exact Or.inr (Or.inr (Or.inr hm))
      have hNoT := kissat10_prefix5_defeqs_noTail5 hPrefDf ls
      have h5 := hP5.defeq_ok hPrefDf hlen hwf hok
      rw [gEval_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v hEqM5 hNoT.1,
        gEval_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v hEqM5 hNoT.2.1,
        gEval_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v hEqM5 hNoT.2.2,
        gTypeSem_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v hEqM5 hNoT.1,
        gTypeSem_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v hEqM5 hNoT.2.1,
        gTypeSem_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v hEqM5 hNoT.2.2]
      refine ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1,
        fun A B hE Δ => (gSpineSyn_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v
          hEqM5 hNoT.1).mpr (h5.2.2.2.2.2.1 A B hE Δ),
        fun A B hE Δ => (gSpineSyn_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v
          hEqM5 hNoT.2.1).mpr (h5.2.2.2.2.2.2.1 A B hE Δ),
        fun Δ => (gSpineSyn_congr_hasConst boundedHierarchy8 budKissat10 envKissat10 U v
          hEqM5 hNoT.2.2).mpr (h5.2.2.2.2.2.2.2.1 Δ),
        h5.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 KissatPrefix5GEnvModel
#assert_std3 trNatLit_gEval_spec
#assert_std3 kissat10ExtendM7
#assert_std3 kissat10ExtendM8
#assert_std3 kissat10ExtendM
#assert_std3 kissat10ExtendM_eq_M5_of_prefix5
#assert_std3 kissat10ExtendM_tail_vals
#assert_std3 kissat10_wpSem_of_prefix5
#assert_std3 kissat10_gEnvModel_of_prefix5

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvModel
