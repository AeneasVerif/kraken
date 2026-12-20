/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvModel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Steps 6–10 Master `GEnvModel` + `CrMetaBaseWfB` Composition
(`SingleFile/UnivKissat10TailGEnvTop`)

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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvTop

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvModel

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvTop leaked arch imports: {arch.toList}"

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

private theorem foralls_sort_len_eq :
    ∀ (tele : List VExpr) (l : VLevel) (doms : List VExpr) (l' : VLevel),
      VExpr.foralls tele (.sort l) = VExpr.foralls doms (.sort l') →
      tele.length = doms.length ∧ l = l'
  | [], _, [], _, h => by injection h with hl; exact ⟨rfl, hl⟩
  | [], _, _ :: _, _, h => by cases h
  | _ :: _, _, [], _, h => by cases h
  | _ :: t, l, _ :: d, l', h => by
    injection h with _ hB
    obtain ⟨hl, he⟩ := foralls_sort_len_eq t l d l' hB
    exact ⟨congrArg Nat.succ hl, he⟩

private theorem foralls_sort_ne_foralls_nonSort :
    ∀ (tele : List VExpr) (l : VLevel) (doms : List VExpr) (body : VExpr),
      (∀ l', body ≠ .sort l') → (∀ A B, body ≠ .forallE A B) →
      VExpr.foralls tele (.sort l) ≠ VExpr.foralls doms body
  | [], _, [], _, hns, _, h => hns _ h.symm
  | [], _, _ :: _, _, _, _, h => by cases h
  | _ :: _, _, [], _, _, hnp, h => hnp _ _ h.symm
  | _ :: t, l, _ :: d, b, hns, hnp, h => by
    injection h with _ hB
    exact foralls_sort_ne_foralls_nonSort t l d b hns hnp hB

/-- Helper: split a pairwise-defeq list equivalence on `ps1 ++ idxs1` vs `ps2 ++ idxs2` cleanly! -/
private theorem split_append_defeq {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {ps1 ps2 idxs1 idxs2 : List VExpr}
    (hp : ps1.length = ps2.length) (hi : idxs1.length = idxs2.length)
    (hall : ∀ (k : Nat) (hk : k < (ps1 ++ idxs1).length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        ((ps1 ++ idxs1)[k]'hk) ((ps2 ++ idxs2)[k]'(by simp [hp, hi] at hk ⊢; exact hk)) T) :
    (∀ (i : Nat) (h : i < ps1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (ps1[i]'h) (ps2[i]'(hp ▸ h)) T) ∧
    (∀ (j : Nat) (h : j < idxs1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (idxs1[j]'h) (idxs2[j]'(hi ▸ h)) T) := by
  refine ⟨fun i h => ?_, fun j h => ?_⟩
  · have hk : i < (ps1 ++ idxs1).length := by simp; omega
    obtain ⟨T, hEq⟩ := hall i hk
    rw [List.getElem_append_left h, List.getElem_append_left (hp ▸ h)] at hEq
    exact ⟨T, hEq⟩
  · have hk : ps1.length + j < (ps1 ++ idxs1).length := by simp; omega
    obtain ⟨T, hEq⟩ := hall (ps1.length + j) hk
    have h1 : (ps1 ++ idxs1)[ps1.length + j]'hk = idxs1[j]'h := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
    have h2 : (ps2 ++ idxs2)[ps1.length + j]'(by simp [hp]; omega) = idxs2[j]'(hi ▸ h) := by
      rw [List.getElem_append_right (by omega)]; simp [hp]
    rw [h1, h2] at hEq
    exact ⟨T, hEq⟩

public section

/-! ## 4. Tag-Separation (`hPiInd`, `hSortInd`, `hQuotInj`, `hIndInj`) & Headline Theorems -/

/-- Helper: classifies any `(decl, it)` whose `indTypeExpr` matches a constant in `envKissat10`
into the 7 actual type formers (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`,
`NativeBinWp`), ruling out all 15 non-type constants! -/
private theorem envKissat10_indType_cases {decl : VInductDecl} {d : Nat}
  {hd : d < decl.types.length}
    {I : VName} (hNm : (decl.types[d]'hd).name = I)
    (hc : envKissat10.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) :
    I = stdFalseName ∨ I = vNameNat ∨ I = vNameString ∨ I = vNameUInt64W ∨
    I = vNameByteArrayW ∨ I = vNameEq ∨ I = vNameNativeBinWpW := by
  obtain ⟨hF, hN, hZ, hS, hNRec, hStr, hStrMk, hStrRec, hU64, hBA, hBAMk, hBARec,
    hEq, hEqR, hEqRec, hWp, hWpC, hWpRec, hEv, hBv, hOk⟩ := envKissat10_consts_and_recs_cert
  obtain ⟨hFRec, _, _⟩ := envKissat10_falseRec_cert
  have hIT : decl.indTypeExpr (decl.types[d]'hd) =
      VExpr.foralls (decl.params ++ (decl.types[d]'hd).indices) (.sort decl.level) := by
    simp [VInductDecl.indTypeExpr, VExpr.foralls]
  have hKill : ∀ {doms : List VExpr} {body : VExpr},
      decl.indTypeExpr (decl.types[d]'hd) = VExpr.foralls doms body →
      (∀ l', body ≠ .sort l') → (∀ A B, body ≠ .forallE A B) → False :=
    fun heq hns hnp => foralls_sort_ne_foralls_nonSort _ _ _ _ hns hnp (hIT.symm.trans heq)
  have hNonRec1 : ∀ (I1 C1 : VName), I1 ≠ vNameNat →
      let F : VExpr := .const vNameNat []
      let it1 : VInductType := {
        name := I1, indices := [],
        ctors := [{ name := C1, fields := [F], fieldSorts := [.succ .zero], indices := [] }] }
      let d1 : VInductDecl := {
        uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false,
        types := [it1] }
      ∃ dA dB dC, d1.recTypeExpr 0 it1 = VExpr.foralls [dA, dB, dC] (.app (.bvar 2) (.bvar 0)) :=
    fun I1 C1 hNe => by
      intro F it1 d1
      let mT : VExpr := .forallE (.const I1 []) (.sort (.param 0))
      let minT : VExpr := .forallE F (.app (.bvar 1) (.app (.const C1 []) (.bvar 0)))
      have hRecF : d1.recFieldsOf
          { name := C1, fields := [F], fieldSorts := [.succ .zero], indices := [] } = [] := by
        unfold VInductDecl.recFieldsOf; dsimp only [d1, it1]
        simp [VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.indNames, F,
          VExpr.hasConst, hNe.symm]
      have hm1 : d1.minorTele = [minT] := by
        simp [VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.allCtors,
          VInductDecl.allCtors.go, VInductDecl.numParams, hRecF, VInductDecl.shiftRec,
          VInductDecl.indLvlsInRec, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars,
          VExpr.liftN, VExpr.instL, d1, it1, minT, F]
      refine ⟨mT, minT, .const I1 [], ?_⟩
      unfold VInductDecl.recTypeExpr; rw [hm1]; rfl
  have hPropK4Rec : ∀ {cfg : PropK4Cfg}, PropK4WF cfg →
      cfg.decl.recTypeExpr 0 (cfg.decl.types[0]'(by simp [PropK4Cfg.decl])) =
        VExpr.foralls [cfg.motTy (.param 0), cfg.minTy, cfg.ty0, cfg.ty1, cfg.ty2, cfg.ty3,
          cfg.app4]
          (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]) :=
    fun {cfg} hwf => by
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
        PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.app4]
  have hBvTy : ∀ e : VExpr, vBvSolveRcTy e =
      VExpr.foralls [.const vNameByteArrayW [], .const vNameByteArrayW [], .const vNameUInt64W [],
        VExpr.apps (.const vNameNativeBinWpW []) [e, .bvar 2, .bvar 1, .bvar 0]]
        (.const vNameUInt64W []) := fun _ => rfl
  rcases envKissat10_constants_cases hc with hP | hT
  · rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [hFRec] at hc; injection hc with h; injection h with _ hty
      exact False.elim (hKill
        (doms := [.forallE (.const stdFalseName []) (.sort (.param 0)), .const stdFalseName []])
        hty.symm (fun _ h => by cases h) (fun _ _ h => by cases h))
    · exact Or.inr (Or.inl rfl)
    · rw [hZ] at hc; injection hc with h; injection h with _ hty
      exact False.elim (hKill (doms := []) hty.symm (fun _ h => by
          cases h) (fun _ _ h => by cases h))
    · rw [hS] at hc; injection hc with h; injection h with _ hty
      exact False.elim (hKill (doms := [.const vNameNat []]) hty.symm
        (fun _ h => by cases h) (fun _ _ h => by cases h))
    · rw [hNRec] at hc; injection hc with h; injection h with _ hty
      exact False.elim (hKill
        (doms := [
          .forallE (.const vNameNat []) (.sort (.param 0)),
          .app (.bvar 0) (.const vNameNatZero []),
          .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))),
          .const vNameNat []])
        (hty.symm.trans UnivMetaWhnfRecWitness.vEq_nat_recTypes_wt.2.1) (fun _ h => by cases h)
          (fun _ _ h => by cases h))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hStrMk] at hc; injection hc with h; injection h with _ hty
      exact False.elim (hKill (doms := [.const vNameNat []]) hty.symm
        (fun _ h => by cases h) (fun _ _ h => by cases h))
    · rw [hStrRec] at hc; injection hc with h; injection h with _ hty
      obtain ⟨_, _, _, hRec⟩ := hNonRec1 vNameString vNameStringMkW
        (vName_ne_of_root_t (ra := "String") (rb := "Nat") rfl rfl (by decide))
      exact False.elim (hKill (hty.symm.trans hRec) (fun _ h => by
          cases h) (fun _ _ h => by cases h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [hBAMk] at hc; injection hc with h; injection h with _ hty
      exact False.elim (hKill (doms := [.const vNameNat []]) hty.symm
        (fun _ h => by cases h) (fun _ _ h => by cases h))
    · rw [hBARec] at hc; injection hc with h; injection h with _ hty
      obtain ⟨_, _, _, hRec⟩ := hNonRec1 vNameByteArrayW vNameByteArrayMkW
        (vName_ne_of_root_t (ra := "ByteArray") (rb := "Nat") rfl rfl (by decide))
      exact False.elim (hKill (hty.symm.trans hRec) (fun _ h => by
          cases h) (fun _ _ h => by cases h))
  · rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · rw [hEqR] at hc; injection hc with h; injection h with _ hty
      exact False.elim (hKill (doms := [.sort (.param 0), .bvar 0]) hty.symm
        (fun _ h => by cases h) (fun _ _ h => by cases h))
    · rw [hEqRec] at hc; injection hc with h; injection h with _ hty
      have hRec : vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide)) =
          VExpr.foralls [_, _, _, _, _, _] (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) := rfl
      exact False.elim (hKill (hty.symm.trans hRec) (fun _ h => by
          cases h) (fun _ _ h => by cases h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · rw [hWpC] at hc; injection hc with h; injection h with _ hty
      exact False.elim (hKill (doms := []) hty.symm (fun _ h => by
          cases h) (fun _ _ h => by cases h))
    · have hWpRec' : envKissat10.constants vNameNativeBinWpW.mkRec =
          some ⟨1, VExpr.foralls [nativeBinWpCfgK.motTy (.param 0), nativeBinWpCfgK.minTy,
            nativeBinWpCfgK.ty0, nativeBinWpCfgK.ty1, nativeBinWpCfgK.ty2, nativeBinWpCfgK.ty3,
            nativeBinWpCfgK.app4]
            (VExpr.apps (.bvar 6) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])⟩ :=
        (hPropK4Rec nativeBinWpCfgK_wf) ▸ hWpRec
      rw [hWpRec'] at hc; injection hc with h; injection h with _ hty
      exact False.elim (hKill hty.symm (fun _ h => by cases h) (fun _ _ h => by cases h))
    · rw [hEv] at hc; injection hc with h; injection h with _ hty
      exact False.elim (hKill
        (doms := [.const vNameString [], .const vNameByteArrayW [], .const vNameByteArrayW [],
          .const vNameUInt64W [], nativeBinWpCfgK.app4])
        hty.symm (fun _ h => by cases h) (fun _ _ h => by cases h))
    · rw [hBv] at hc; injection hc with h; injection h with _ hty
      exact False.elim (hKill (hty.symm.trans (hBvTy eSymK))
        (fun _ h => by cases h) (fun _ _ h => by cases h))
    · rw [hOk] at hc; injection hc with h; injection h with _ hty
      exact False.elim (hKill (doms := []) hty.symm (fun _ h => by
          cases h) (fun _ _ h => by cases h))

/-- **HEADLINE THEOREM (`kissat10_crMetaBaseWfB_of_prefix5_gEnvModel`):**
Takes ONLY the 5-declaration prefix `(False, Nat, String, UInt64, ByteArray)` `GEnvModel` from
`SF-E6-KissatGEnv4` (`KissatPrefix5GEnvModel`) and outputs FULL `GEnvModel` + `DefEqsSynInvB` +
**`CrMetaBaseWfB` (`0` `hStr2` residual at `Sort 0..8`!)** + **`StrengthenLcUninhWfB`** +
`CastBTypeTo13Wf` + `PiDomTransferCastBWf` + `BetaOneSoundCastBWf` + `SuccArgWf` across ALL
10/10 declarations of `bs_kissat` (`envKissat10`, `budKissat10`, `lkenvKissat10`, `<= std3`)! -/
theorem kissat10_crMetaBaseWfB_of_prefix5_gEnvModel
    (hP5 : ∀ U v, (∀ i, 1 ≤ v i) → ∃ M5, KissatPrefix5GEnvModel U v M5)
    {v : Nat → Nat} (hvPos : ∀ i, 1 ≤ v i) :
    (∀ U, ∃ M10, GEnvModel boundedHierarchy8 budKissat10 envKissat10 U v M10) ∧
    DefEqsSynInvB InBound8 budKissat10 envKissat10 ∧
    CrMetaBaseWfB InBound8 budKissat10 envKissat10 v ∧
    StrengthenLcUninhWfB InBound8 budKissat10 envKissat10 lkenvKissat10 v ∧
    CastBTypeTo13Wf InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) v ∧
    PiDomTransferCastBWf InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) v ∧
    BetaOneSoundCastBWf InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) v ∧
    (∀ {U Γ a A},
      CtxWfCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U v Γ →
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U v Γ
        (.app vNatSucc a) A →
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U v Γ
        a (.const vNameNat [])) := by
  have hcl := envKissat10_wf8_cert.closed
  have hSyn := defEqsSynInvB_kissat10
  have hM10 : ∀ U, ∃ M10, GEnvModel boundedHierarchy8 budKissat10 envKissat10 U v M10 := fun U => by
    obtain ⟨M5, h5⟩ := hP5 U v hvPos
    exact ⟨kissat10ExtendM U v M5, kissat10_gEnvModel_of_prefix5 (fun i _ => hvPos i) h5⟩
  obtain ⟨hF, hN, hZ, hS, _, hStr, _, _, hU64, hBA, _, _, hEq, _, _, hWp, _, _, _, _, _⟩ :=
    envKissat10_consts_and_recs_cert
  obtain ⟨hOkN, hOkZ, hOkS, _, _, _, _, _, _, _, _, _, hU64Df, hOkU64Df, _⟩ :=
    envKissat10_budgets_cert
  have hNoQuot : ¬ QuotInitialized envKissat10 := fun hQ => by
    have hq := hQ.1
    rcases envKissat10_constants_cases hq with hP | hT
    · rcases hP with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        exact vName_ne_of_root_t (ra := "Quot") rfl rfl (by decide) h
    · rcases hT with h | h | h | h | h | h | h | h | h <;>
        exact vName_ne_of_root_t (ra := "Quot") rfl rfl (by decide) h
  have hCrB : CrMetaBaseWfB InBound8 budKissat10 envKissat10 v := by
    refine crMetaBaseWfB_of_gEnvModel boundedHierarchy8 hcl hvPos hM10 hSyn ?_ ?_
      (fun _ hQ => False.elim (hNoQuot hQ)) ?_
    · -- `hPiInd`
      intro U Γ e A B I ls args hwf ⟨decl, d, hd, hNm, hcI⟩ hPi hI
      obtain ⟨M5, h5⟩ := hP5 U v hvPos
      have hM := kissat10_gEnvModel_of_prefix5 (fun i _ => hvPos i) h5
      obtain ⟨hMEq, _, _, hMWp, _⟩ := kissat10ExtendM_tail_vals (U := U) (v := v) (M5 := M5)
      have hU64Eq : M5 vNameUInt64W [] = M5 vNameNat [] := by
        have h := (h5.defeq_ok (df := vUInt64DfW) (ls :=
          []) (Or.inr (Or.inl rfl)) rfl (by simp) hOkU64Df).1
        simpa [vUInt64DfW, VExpr.instL, gEval] using h
      have h0Arg : ∀ {I0 l0}, envKissat10.constants I0 = some ⟨0, .sort l0⟩ →
          (∀ A' f', kissat10ExtendM U v M5 I0 [] ≠
            gPi boundedHierarchy8 budKissat10 envKissat10 U v A' f') →
          HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U v Γ e
            (VExpr.apps (.const I0 ls) args) → False := fun {I0 l0} hc0 hNe hI0 => by
        obtain ⟨hLenA, hLenL, _, _, _⟩ := apps_const_args_len_eq_of_hasTypeCastB boundedHierarchy8
          budKissat10 envKissat10 U v hcl (fun i _ => hvPos i) hM hSyn hwf
          (doms := []) (w := l0) hc0 hI0
        rw [List.eq_nil_of_length_eq_zero hLenL, List.eq_nil_of_length_eq_zero hLenA] at hI0
        exact pi_ind_disj_of_eval_ne_gPi boundedHierarchy8 budKissat10 envKissat10 U v hcl
          (fun i _ => hvPos i) hM hSyn hwf hPi hI0 (fun _ _ => hNe _ _)
      rcases envKissat10_indType_cases hNm hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0Arg hF (fun A' f' => by
          rw [kissat10ExtendM_eq_M5_of_prefix5 (Or.inl rfl)]
          exact h5.prefix_ne_gPi (Or.inl rfl)) hI
      · exact h0Arg hN (fun A' f' => by
          rw [kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inl rfl)))]
          exact h5.prefix_ne_gPi (Or.inr (Or.inl rfl))) hI
      · exact h0Arg hStr (fun A' f' => by
          rw [kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl rfl)))))))]
          exact h5.prefix_ne_gPi (Or.inr (Or.inr (Or.inl rfl)))) hI
      · exact h0Arg hU64 (fun A' f' => by
          rw [kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))), hU64Eq]
          exact h5.prefix_ne_gPi (Or.inr (Or.inl rfl))) hI
      · exact h0Arg hBA (fun A' f' => by
          rw [kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))]
          exact h5.prefix_ne_gPi (Or.inr (Or.inr (Or.inr rfl)))) hI
      · exact gEq_pi_ind_disj boundedHierarchy8 budKissat10 envKissat10 U v hcl
          (fun i _ => hvPos i) hM hSyn hEq hMEq hwf hPi hI
      · have hMWp' : kissat10ExtendM U v M5 nativeBinWpCfgK.indNm [] =
            gPropK4Val boundedHierarchy8 budKissat10 envKissat10 U v nativeBinWpCfgK.indNm
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5)
                [] nativeBinWpCfgK.ty0)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5)
                [] nativeBinWpCfgK.ty1)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5)
                [] nativeBinWpCfgK.ty2)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5)
                [] nativeBinWpCfgK.ty3) := by
          simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval,
            kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl rfl))))))),
            kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))),
            kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inl rfl))))))))))]
          exact hMWp
        exact gPropK4_pi_ind_disj boundedHierarchy8 budKissat10 envKissat10 U v hcl
          (fun i _ => hvPos i) hM hSyn nativeBinWpCfgK_wf hWp hMWp' hwf hPi hI
    · -- `hSortInd`
      intro U Γ u' I ls args hwf ⟨decl, d, hd, hNm, hcI⟩ hI
      obtain ⟨M5, h5⟩ := hP5 U v hvPos
      have hM := kissat10_gEnvModel_of_prefix5 (fun i _ => hvPos i) h5
      obtain ⟨hMEq, _, _, hMWp, _⟩ := kissat10ExtendM_tail_vals (U := U) (v := v) (M5 := M5)
      have hU64Eq : M5 vNameUInt64W [] = M5 vNameNat [] := by
        have h := (h5.defeq_ok (df := vUInt64DfW) (ls :=
          []) (Or.inr (Or.inl rfl)) rfl (by simp) hOkU64Df).1
        simpa [vUInt64DfW, VExpr.instL, gEval] using h
      have h0Arg : ∀ {I0 l0}, envKissat10.constants I0 = some ⟨0, .sort l0⟩ →
          (∀ l', kissat10ExtendM U v M5 I0 [] ≠
            gSort boundedHierarchy8 budKissat10 envKissat10 U v l') →
          HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
            (VExpr.apps (.const I0 ls) args) → False := fun {I0 l0} hc0 hNe hI0 => by
        obtain ⟨hLenA, hLenL, _, _, _⟩ := apps_const_args_len_eq_of_hasTypeCastB boundedHierarchy8
          budKissat10 envKissat10 U v hcl (fun i _ => hvPos i) hM hSyn hwf
          (doms := []) (w := l0) hc0 hI0
        rw [List.eq_nil_of_length_eq_zero hLenL, List.eq_nil_of_length_eq_zero hLenA] at hI0
        exact sort_ind_disj_of_eval_ne_gSort boundedHierarchy8 budKissat10 envKissat10 U v hcl
          (fun i _ => hvPos i) hM hSyn hwf hI0 (fun _ _ => hNe _)
      rcases envKissat10_indType_cases hNm hcI with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0Arg hF (fun l' => by
          rw [kissat10ExtendM_eq_M5_of_prefix5 (Or.inl rfl)]
          exact h5.prefix_ne_gSort (Or.inl rfl)) hI
      · exact h0Arg hN (fun l' => by
          rw [kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inl rfl)))]
          exact h5.prefix_ne_gSort (Or.inr (Or.inl rfl))) hI
      · exact h0Arg hStr (fun l' => by
          rw [kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl rfl)))))))]
          exact h5.prefix_ne_gSort (Or.inr (Or.inr (Or.inl rfl)))) hI
      · exact h0Arg hU64 (fun l' => by
          rw [kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))), hU64Eq]
          exact h5.prefix_ne_gSort (Or.inr (Or.inl rfl))) hI
      · exact h0Arg hBA (fun l' => by
          rw [kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))]
          exact h5.prefix_ne_gSort (Or.inr (Or.inr (Or.inr rfl)))) hI
      · exact gEq_sort_ind_disj boundedHierarchy8 budKissat10 envKissat10 U v hcl
          (fun i _ => hvPos i) hM hSyn hEq hMEq hwf hI
      · have hMWp' : kissat10ExtendM U v M5 nativeBinWpCfgK.indNm [] =
            gPropK4Val boundedHierarchy8 budKissat10 envKissat10 U v nativeBinWpCfgK.indNm
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5)
                [] nativeBinWpCfgK.ty0)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5)
                [] nativeBinWpCfgK.ty1)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5)
                [] nativeBinWpCfgK.ty2)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5)
                [] nativeBinWpCfgK.ty3) := by
          simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval,
            kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl rfl))))))),
            kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))),
            kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inl rfl))))))))))]
          exact hMWp
        exact gPropK4_sort_ind_disj boundedHierarchy8 budKissat10 envKissat10 U v hcl
          (fun i _ => hvPos i) hM hSyn nativeBinWpCfgK_wf hWp hMWp' hwf hI
    · -- `hIndInj` (vacuous for all 5 prefix decls, `gEq_ind_inj` for `Eq`,
      -- `gPropK4_ind_inj` for `NativeBinWp`!)
      intro U Γ x decl d hd us1 us2 ps1 ps2 idxs1 idxs2 it hwf _ hcI hP1 hI1 hP2 hI2 _ _ hx1 hx2
      dsimp only [it] at hcI hI1 hI2 hx1 hx2
      obtain ⟨M5, h5⟩ := hP5 U v hvPos
      have hM := kissat10_gEnvModel_of_prefix5 (fun i _ => hvPos i) h5
      obtain ⟨hMEq, _, _, hMWp, _⟩ := kissat10ExtendM_tail_vals (U := U) (v := v) (M5 := M5)
      have hIT : decl.indTypeExpr (decl.types[d]'hd) =
          VExpr.foralls (decl.params ++ (decl.types[d]'hd).indices) (.sort decl.level) := by
        simp [VInductDecl.indTypeExpr, VExpr.foralls]
      have h0Inj : ∀ {l0}, envKissat10.constants (decl.types[d]'hd).name = some ⟨0, .sort l0⟩ →
          VLevel.ListEquiv us1 us2 ∧
          (∀ (i : Nat) (hi : i < ps1.length), ∃ T,
            IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U v Γ
              (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
          (∀ (j : Nat) (hj : j < idxs1.length), ∃ T,
            IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U v Γ
              (idxs1[j]'hj) (idxs2[j]'(by omega)) T) := fun {l0} hc0 => by
        rw [hc0] at hcI; injection hcI with h; injection h with huv hty
        have hlen0 := (foralls_sort_len_eq _ _ [] l0 (hIT.symm.trans hty.symm)).1
        simp only [List.length_append, List.length_nil] at hlen0
        have hp0 : decl.numParams = 0 := by unfold VInductDecl.numParams; omega
        have hi0 : (decl.types[d]'hd).indices.length = 0 := by omega
        obtain ⟨_, hL1, _, _, _⟩ := apps_const_args_len_eq_of_hasTypeCastB boundedHierarchy8
          budKissat10 envKissat10 U v hcl (fun i _ => hvPos i) hM hSyn hwf (doms := []) (w :=
            l0) hc0 hx1
        obtain ⟨_, hL2, _, _, _⟩ := apps_const_args_len_eq_of_hasTypeCastB boundedHierarchy8
          budKissat10 envKissat10 U v hcl (fun i _ => hvPos i) hM hSyn hwf (doms := []) (w :=
            l0) hc0 hx2
        rw [List.eq_nil_of_length_eq_zero hL1, List.eq_nil_of_length_eq_zero hL2]
        exact ⟨.nil, fun _ hi => absurd hi (by omega), fun _ hj => absurd hj (by omega)⟩
      rcases hNmCase : envKissat10_indType_cases (decl := decl) (d := d) (hd := hd) rfl hcI with
        hNm | hNm | hNm | hNm | hNm | hNm | hNm
      · exact h0Inj (hNm ▸ hF)
      · exact h0Inj (hNm ▸ hN)
      · exact h0Inj (hNm ▸ hStr)
      · exact h0Inj (hNm ▸ hU64)
      · exact h0Inj (hNm ▸ hBA)
      · rw [hNm] at hcI hx1 hx2
        have hEqT := hEq; rw [hEqT] at hcI; injection hcI with h; injection h with _ hty
        have hlen3 := (foralls_sort_len_eq _ _ [.sort (.param 0), .bvar 0, .bvar 1] .zero
          (hIT.symm.trans hty.symm)).1
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen3
        have hTot1 : (ps1 ++ idxs1).length = 3 := by
          simp only [List.length_append]; unfold VInductDecl.numParams at hP1; omega
        have hTot2 : (ps2 ++ idxs2).length = 3 := by
          simp only [List.length_append]; unfold VInductDecl.numParams at hP2; omega
        rcases h1eq : ps1 ++ idxs1 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp [h1eq] at hTot1
        rcases h2eq : ps2 ++ idxs2 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> simp [h2eq] at hTot2
        have h1' : HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U v Γ x
            (VExpr.apps (.const vNameEq us1) ([a0, a1] ++ [a2])) := by
          change HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U v Γ x
            (VExpr.apps (.const vNameEq us1) [a0, a1, a2])
          rw [← h1eq]; exact hx1
        have h2' : HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U v Γ x
            (VExpr.apps (.const vNameEq us2) ([b0, b1] ++ [b2])) := by
          change HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U v Γ x
            (VExpr.apps (.const vNameEq us2) [b0, b1, b2])
          rw [← h2eq]; exact hx2
        obtain ⟨hUs, hPs, hIs⟩ := gEq_ind_inj boundedHierarchy8 budKissat10 envKissat10 U v hcl
          (fun i _ => hvPos i) hM hSyn hEq hMEq hwf rfl rfl rfl rfl h1' h2'
        have hGetEq : ∀ {l1 l2 : List VExpr} (heq : l1 = l2) (k : Nat) (h1 : k < l1.length),
            l1[k]'h1 = l2[k]'(heq ▸ h1) := fun heq _ _ => by subst heq; rfl
        refine ⟨hUs, split_append_defeq (by omega) (by omega) fun k hk => ?_⟩
        have hk3 : k < 3 := by rw [h1eq] at hk; exact hk
        have hk2 : k < (ps2 ++ idxs2).length := by rw [h2eq]; exact hk3
        have h1k : (ps1 ++ idxs1)[k]'hk = [a0, a1, a2][k]'hk3 := hGetEq h1eq k hk
        have h2k : (ps2 ++ idxs2)[k]'hk2 = [b0, b1, b2][k]'hk3 := hGetEq h2eq k hk2
        rw [h1k, h2k]
        cases k with
        | zero => exact hPs 0 (by simp)
        | succ k => cases k with
          | zero => exact hPs 1 (by simp)
          | succ k => cases k with
            | zero => exact hIs 0 (by simp)
            | succ k => omega
      · rw [hNm] at hcI hx1 hx2
        have hWpT := hWp; rw [hWpT] at hcI; injection hcI with h; injection h with _ hty
        have hlen4 := (foralls_sort_len_eq _ _ [.const vNameString [], .const vNameByteArrayW [],
          .const vNameByteArrayW [], .const vNameUInt64W []] .zero (hIT.symm.trans hty.symm)).1
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen4
        have hTot1 : (ps1 ++ idxs1).length = 4 := by
          simp only [List.length_append]; unfold VInductDecl.numParams at hP1; omega
        have hTot2 : (ps2 ++ idxs2).length = 4 := by
          simp only [List.length_append]; unfold VInductDecl.numParams at hP2; omega
        have h1' : HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U v Γ x
            (VExpr.apps (.const vNameNativeBinWpW us1) ([] ++ (ps1 ++ idxs1))) := hx1
        have h2' : HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U v Γ x
            (VExpr.apps (.const vNameNativeBinWpW us2) ([] ++ (ps2 ++ idxs2))) := hx2
        have hMWp' : kissat10ExtendM U v M5 nativeBinWpCfgK.indNm [] =
            gPropK4Val boundedHierarchy8 budKissat10 envKissat10 U v nativeBinWpCfgK.indNm
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5)
                [] nativeBinWpCfgK.ty0)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5)
                [] nativeBinWpCfgK.ty1)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5)
                [] nativeBinWpCfgK.ty2)
              (gEval boundedHierarchy8 budKissat10 envKissat10 U v (kissat10ExtendM U v M5)
                [] nativeBinWpCfgK.ty3) := by
          simp only [nativeBinWpCfgK, nativeBinWpCfg, gEval,
            kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl rfl))))))),
            kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))),
            kissat10ExtendM_eq_M5_of_prefix5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inl rfl))))))))))]
          exact hMWp
        obtain ⟨hUs, _, hIs⟩ := gPropK4_ind_inj boundedHierarchy8 budKissat10 envKissat10 U v hcl
          (fun i _ => hvPos i) hM hSyn (kissat10_wpSem_of_prefix5 (fun i _ => hvPos i) h5)
          hMWp' rfl hTot1 rfl hTot2 hwf h1' h2'
        exact ⟨hUs, split_append_defeq (by omega) (by omega) fun k hk => hIs k hk⟩
  have hUninh : StrengthenLcUninhWfB InBound8 budKissat10 envKissat10 lkenvKissat10 v :=
    fun hwf hnp hlc htr hT =>
      strengthenLcUninhWf_trExprSB_noProj_of_gEnvModel boundedHierarchy8 hcl hvPos hM10 hSyn
        hwf hnp hlc htr hT
  have hAppF : DefEqsAppInvCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) :=
    fun df _ hd _ _ => ⟨fun _ _ h => (hSyn.no_app df hd).1 _ _ h |>.elim,
                        fun _ _ h => (hSyn.no_app df hd).2 _ _ h |>.elim⟩
  have hConstB : DefEqsConstInvB budKissat10 envKissat10 :=
    envKissat10_allInv_cert.2.2.1
  have hLamF : DefEqsLamInvCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) :=
    fun df us hd hl hok =>
      let hL := hSyn.lam_ty df us hd hl hok
      ⟨fun A b h => by
         obtain ⟨u, B, _, hBu, _, hA, hb⟩ := hL.1 A b h
         exact ⟨u, B, hBu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩,
       fun A b h => by
         obtain ⟨u, B, _, hBu, _, hA, hb⟩ := hL.2 A b h
         exact ⟨u, B, hBu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩⟩
  have hNatOk : StdNatPreludeOk budKissat10 envKissat10 := fun _ =>
    ⟨hN, hOkN, hZ, hOkZ, hS, hOkS⟩
  exact ⟨hM10, hSyn, hCrB, hUninh, hCrB.to_castBTypeTo13Wf, hCrB.to_piDomTransferWf,
    hCrB.to_betaOneWf hcl hAppF hLamF,
    fun hwf h => hCrB.to_succArgWf hcl hAppF hConstB hNatOk hwf h⟩

/-- **General Zero-Residual `CrMetaBaseWfB` + `SfMetaIndWfMetaBundleB` Master Composition**
(`Sort 0..8` `boundedHierarchy8` or any `SemHierarchy`): combines `crMetaBaseWfB_of_gEnvModel`
and `sfMetaIndState_to_wfMetaBundleB_of_crMetaBaseWfB` (ZERO `hStr2` residual!) for any
`NoMultiFieldStruct`/`hasEta = false`/`hNoEtaEnv`-compatible environment! -/
theorem tail5_crMetaBaseWfB_and_wfMetaBundleB
    {InBound : Nat → Prop} {Hsem : SemHierarchy InBound}
    {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {Msem : VName → List Nat → Hsem.Val} {v : Nat → Nat}
    (S : SfMetaIndState InBound Hsem budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hvPos : ∀ i, 1 ≤ v i)
    (hMGAll : ∀ v0, (∀ i, 1 ≤ v0 i) → ∀ U, ∃ M, GEnvModel Hsem bud env U v0 M)
    (hSyn : DefEqsSynInvB InBound bud env)
    (hPiInd : ∀ v0, (∀ i, 1 ≤ v0 i) → ∀ {U Γ e A B I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ e (.forallE A B) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ e
        (VExpr.apps (.const I ls) args) → False)
    (hSortInd : ∀ v0, (∀ i, 1 ≤ v0 i) → ∀ {U Γ u' I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ (.sort u')
        (VExpr.apps (.const I ls) args) → False)
    (hQuotInj : ∀ v0, (∀ i, 1 ≤ v0 i) → ∀ {U Γ x u1 u2 α1 α2 r1 r2},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ → QuotInitialized env →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ α1 (.sort u1) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ r1
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ α2 (.sort u2) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ r2
        (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ x
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ x
        (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
      u1.Equiv u2 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ α1 α2 (.sort u1) ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ r1 r2
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))))
    (hIndInj : ∀ v0, (∀ i, 1 ≤ v0 i) → ∀ {U Γ x} {decl : VInductDecl} {d : Nat}
        {hd : d < decl.types.length} {us1 us2 ps1 ps2 idxs1 idxs2},
      let it := decl.types[d]'hd
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
      (∀ df ∈ decl.allDefEqs, env.defeqs df) →
      env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
      (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
      (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ (ps1[i]'hi) T) →
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ (idxs1[j]'hj) T) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ x
        (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ x
        (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ
          (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ
          (idxs1[j]'hj) (idxs2[j]'(by omega)) T))
    (hnm : NoMultiFieldStruct lkenv) (hNZI : NoZeroIndexOneCtor lkenv)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hNoEtaEnv : ∀ {decl : VInductDecl} {df : VDefEq},
      (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False) :
    CrMetaBaseWfB InBound bud env v ∧
    SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem := by
  have hCrAll : ∀ v0, (∀ i, 1 ≤ v0 i) → CrMetaBaseWfB InBound bud env v0 := fun v0 hv0 =>
    crMetaBaseWfB_of_gEnvModel Hsem S.hCl hv0 (hMGAll v0 hv0) hSyn
      (hPiInd v0 hv0) (hSortInd v0 hv0) (hQuotInj v0 hv0) (hIndInj v0 hv0)
  exact ⟨hCrAll v hvPos,
    sfMetaIndState_to_wfMetaBundleB_of_crMetaBaseWfB S hvPos (hMGAll v hvPos) hSyn
      hnm hNZI hnoEta hKLink hNoEtaEnv hCrAll⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 kissat10_crMetaBaseWfB_of_prefix5_gEnvModel
#assert_std3 tail5_crMetaBaseWfB_and_wfMetaBundleB

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvTop
