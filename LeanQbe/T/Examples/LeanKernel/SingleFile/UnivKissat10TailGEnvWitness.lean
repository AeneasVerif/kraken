/-
  UnivKissat10TailGEnvWitness.lean — Zero-Hypothesis (`isForall = false`, compile-time
  `#eval`-verified!)
  End-to-End Witness Instantiating ALL 5 Tail Combinators (Steps 6–10: `Eq.{u}`, 4-index `Prop`
  K-target `PropK4Cfg`, 5-arg `defn`, 4-arg `defn`, `Eq.{1}`-typed `thm`) over atomic `Bool : Type`
  into `GEnvModel` + `DefEqsSynInvB` + `CrMetaBaseWfB` + `SfMetaIndWfMetaBundleB` +
  `StrengthenLcUninhWfB` at `Sort 0..8` (`<= std3`, `0` `hStr2` residual, `0` hidden `→ False`!)

  Architecture-free: 0 X64 / Amd64 / Arm64 / AArch64 imports.
-/

module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Witness

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWitness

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Witness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqSep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRecConst
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvProp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvDefn
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvTop

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvWitness leaked arch imports: {arch.toList}"

private def vNameRootW : VName → Option (List UInt8)
  | .anonymous => none
  | .str .anonymous s => some s
  | .str p _ => vNameRootW p
  | .num p _ => vNameRootW p

private theorem toUTF8_ne_of_str_ne_w {a b : String} (h : a ≠ b) :
    a.toUTF8.toList ≠ b.toUTF8.toList := fun heq =>
  VName.mkStr1_ne_of_ne h (congrArg (VName.str .anonymous) heq)

private theorem vName_ne_of_root_w {a b : VName} {ra rb : String}
    (ha : vNameRootW a = some ra.toUTF8.toList) (hb : vNameRootW b = some rb.toUTF8.toList)
    (hne : ra ≠ rb) : a ≠ b :=
  fun h => toUTF8_ne_of_str_ne_w hne (Option.some.inj (by rw [← ha, h, hb]))

private theorem addInduct_defeqs_iff (d : VInductDecl) (e : Spec.VEnv) (df : VDefEq) :
    (d.addInduct e).defeqs df ↔ e.defeqs df ∨ df ∈ d.allDefEqs := by
  have hL : ∀ (ds : List VDefEq) (e0 : Spec.VEnv),
      (e0.addDefEqList ds).defeqs df ↔ e0.defeqs df ∨ df ∈ ds := fun ds e0 => by
    simp [Spec.VEnv.addDefEqList]
  have hInd : ∀ (ts : List VInductType) (e0 : Spec.VEnv),
      (ts.foldl (fun acc it => acc.addConstRaw it.name ⟨d.uvars, d.indTypeExpr it⟩) e0).defeqs =
        e0.defeqs := fun ts => by
    induction ts with
    | nil => intro _; rfl
    | cons _ _ ih => intro e0; exact ih _
  have hCt : ∀ (ts : List VInductType) (e0 : Spec.VEnv),
      (ts.foldl (fun acc it => it.ctors.foldl (fun acc' c =>
        acc'.addConstRaw c.name ⟨d.uvars, d.ctorTypeExpr it c⟩) acc) e0).defeqs = e0.defeqs :=
          fun ts => by
    have hC1 : ∀ (cs : List VInductCtor) (it : VInductType) (e0 : Spec.VEnv),
        (cs.foldl (fun acc' c => acc'.addConstRaw c.name ⟨d.uvars,
          d.ctorTypeExpr it c⟩) e0).defeqs =
          e0.defeqs := fun cs => by
      induction cs with
      | nil => intro _ _; rfl
      | cons _ _ ih => intro it e0; exact ih it _
    induction ts with
    | nil => intro _; rfl
    | cons it _ ih => intro e0; rw [List.foldl_cons, ih, hC1]
  have hRc : ∀ (ts : List VInductType) (idx : Nat) (e0 : Spec.VEnv),
      (VInductDecl.addRecs.go d idx e0 ts).defeqs = e0.defeqs := fun ts => by
    induction ts with
    | nil => intro _ _; rfl
    | cons _ _ ih => intro idx e0; exact ih _ _
  rw [VInductDecl.addInduct, hL]
  have heq : (d.addRecs (d.addCtors (d.addIndTypes e))).defeqs = e.defeqs := by
    unfold VInductDecl.addRecs VInductDecl.addCtors VInductDecl.addIndTypes
    rw [hRc, hCt, hInd]
  rw [heq]

private theorem foralls_sort_ne_nonSort_w : ∀ (ds1 ds2 : List VExpr) (l : VLevel) (body : VExpr),
    (∀ l', body ≠ .sort l') → (∀ A B, body ≠ .forallE A B) →
    VExpr.foralls ds1 (.sort l) ≠ VExpr.foralls ds2 body
  | [], [], _, _, hns, _ => fun h => hns _ h.symm
  | [], _ :: _, _, _, _, _ => fun h => by cases h
  | _ :: _, [], _, _, _, hnp => fun h => hnp _ _ h.symm
  | _ :: ds1, _ :: ds2, l, body, hns, hnp => fun h => by
    injection h with _ h2; exact foralls_sort_ne_nonSort_w ds1 ds2 l body hns hnp h2

private theorem foralls_sort_len_eq_w : ∀ (ds1 : List VExpr) (l1 : VLevel)
    (ds2 : List VExpr) (l2 : VLevel),
    VExpr.foralls ds1 (.sort l1) = VExpr.foralls ds2 (.sort l2) → ds1.length = ds2.length
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, h => by cases h
  | _ :: _, _, [], _, h => by cases h
  | _ :: ds1, l1, _ :: ds2, l2, h => by
    injection h with _ h2; exact congrArg Nat.succ (foralls_sort_len_eq_w ds1 l1 ds2 l2 h2)

public section

/-! ## 1. Self-Contained 5-Step Tail Witness Environment over Atomic `Bool : Type` -/

/-- Step 7 concrete 4-index `Prop` K-target configuration (`WitWp : Bool → Bool → Bool → Bool →
Prop`,
`WitWp.mk : WitWp true true true true`), mirroring `bs_kissat`'s `NativeBinWp`! -/
@[expose] def witWpCfg : PropK4Cfg where
  indNm := VName.mkStr1 "WitWp"
  ctorNm := VName.mkStr2 "WitWp" "mk"
  ty0 := .const vNameBool []
  ty1 := .const vNameBool []
  ty2 := .const vNameBool []
  ty3 := .const vNameBool []
  e0 := .const vNameBoolTrue []
  e1 := .const vNameBoolTrue []
  e2 := .const vNameBoolTrue []
  e3 := .const vNameBoolTrue []

@[expose] def witEvalNm : VName := VName.mkStr1 "witEval"
@[expose] def witSolveNm : VName := VName.mkStr1 "witSolve"
@[expose] def witOkNm : VName := VName.mkStr1 "witOk"

@[expose] def witEvalTy : VExpr :=
  .forallE (.const vNameBool []) (.forallE (.const vNameBool []) (.forallE (.const vNameBool [])
    (.forallE (.const vNameBool []) (.forallE witWpCfg.app4 (.const vNameBool [])))))

@[expose] def witEvalVal : VExpr :=
  .lam (.const vNameBool []) (.lam (.const vNameBool []) (.lam (.const vNameBool [])
    (.lam (.const vNameBool []) (.lam witWpCfg.app4 (.const vNameBoolTrue [])))))

@[expose] def witEvalDf : VDefEq := ⟨0, .const witEvalNm [], witEvalVal, witEvalTy⟩

@[expose] def witWp3 : VExpr :=
  VExpr.apps (.const witWpCfg.indNm []) [.const vNameBoolTrue [], .bvar 2, .bvar 1, .bvar 0]

@[expose] def witSolveTy : VExpr :=
  .forallE (.const vNameBool []) (.forallE (.const vNameBool []) (.forallE (.const vNameBool [])
    (.forallE witWp3 (.const vNameBool []))))

@[expose] def witSolveVal : VExpr :=
  .lam (.const vNameBool []) (.lam (.const vNameBool []) (.lam (.const vNameBool [])
    (.lam witWp3 (VExpr.apps (.const witEvalNm [])
      [.const vNameBoolTrue [], .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))

@[expose] def witSolveDf : VDefEq := ⟨0, .const witSolveNm [], witSolveVal, witSolveTy⟩

@[expose] def witOkTy : VExpr :=
  VExpr.apps (.const vNameEq [.succ .zero])
    [.const vNameBool [],
     VExpr.apps (.const witEvalNm [])
       [.const vNameBoolTrue [], .const vNameBoolTrue [], .const vNameBoolTrue [],
        .const vNameBoolTrue [], .const witWpCfg.ctorNm []],
     .const vNameBoolTrue []]

@[expose] def envTailW0 : Spec.VEnv :=
  (Spec.VEnv.empty.addConstRaw vNameBool ⟨0, .sort (.succ .zero)⟩).addConstRaw
    vNameBoolTrue ⟨0, .const vNameBool []⟩
@[expose] def envTailW1 : Spec.VEnv := vEqDecl.addInduct envTailW0
@[expose] def envTailW2 : Spec.VEnv := witWpCfg.decl.addInduct envTailW1
@[expose] def envTailW3 : Spec.VEnv := (envTailW2.addConstRaw witEvalNm ⟨0,
  witEvalTy⟩).addDefEq witEvalDf
@[expose] def envTailW4 : Spec.VEnv := (envTailW3.addConstRaw witSolveNm ⟨0,
  witSolveTy⟩).addDefEq witSolveDf
@[expose] def envTail5Wit : Spec.VEnv := envTailW4.addConstRaw witOkNm ⟨0, witOkTy⟩

@[expose] def budTailW0 : VBudget :=
  UnivMetaIndPreserveStepCore.budAddConst
    (UnivMetaIndPreserveStepCore.budAddConst VBudget.empty vNameBool (fun _ => True))
    vNameBoolTrue (fun _ => True)
@[expose] def budTailW1 : VBudget := addInductBudget (InBound := InBound7) budTailW0 vEqDecl okLe5
@[expose] def budTailW2 : VBudget := addInductBudget (InBound :=
  InBound7) budTailW1 witWpCfg.decl (fun _ => True)
@[expose] def budTailW3 : VBudget := UnivMetaIndPreserveStepCore.budAddDefn budTailW2 witEvalNm
  witEvalDf (fun _ => True)
@[expose] def budTailW4 : VBudget := UnivMetaIndPreserveStepCore.budAddDefn budTailW3 witSolveNm
  witSolveDf (fun _ => True)
@[expose] def budTail5Wit : VBudget := UnivMetaIndPreserveStepCore.budAddConst budTailW4 witOkNm
  (fun _ => True)

/-- Direct glued semantic constant model for all 11 constants (`Bool`, `Bool.true`, `Eq`,
`Eq.refl`, `Eq.rec`, `WitWp`, `WitWp.mk`, `WitWp.rec`, `witEval`, `witSolve`, `witOk`)! -/
@[expose] noncomputable def mTail5Wit7 (U : Nat) (v : Nat → Nat) :
    VName → List VLevel → boundedHierarchy8.Val := fun c ls =>
  if c = vNameBool then gBoolType boundedHierarchy8 budTail5Wit envTail5Wit U v
  else if c = vNameBoolTrue then gBoolTrue boundedHierarchy8
  else if c = vNameEq then gEqVal boundedHierarchy8 budTail5Wit envTail5Wit U v (ls.getD 0 .zero)
  else if c = vNameEqRefl then boundedHierarchy8.empty
  else if c = vNameEq.mkRec then
    gEqRecVal boundedHierarchy8 budTail5Wit envTail5Wit U v (ls.getD 0 .zero) (ls.getD 1 .zero)
  else if c = witWpCfg.indNm then
    let bT := gBoolType boundedHierarchy8 budTail5Wit envTail5Wit U v
    gPropK4Val boundedHierarchy8 budTail5Wit envTail5Wit U v witWpCfg.indNm bT bT bT bT
  else if c = witWpCfg.ctorNm then boundedHierarchy8.empty
  else if c = witWpCfg.indNm.mkRec then
    let bT := gBoolType boundedHierarchy8 budTail5Wit envTail5Wit U v
    let b1 := gBoolTrue boundedHierarchy8
    gPropK4RecVal boundedHierarchy8 budTail5Wit envTail5Wit U v witWpCfg.indNm
      bT bT bT bT b1 b1 b1 b1 (ls.getD 0 .zero)
  else boundedHierarchy8.empty

@[expose] noncomputable def mTail5Wit8 (U : Nat) (v : Nat → Nat) :
    VName → List VLevel → boundedHierarchy8.Val := fun c ls =>
  if c = witEvalNm then
    gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit7 U v) [] witEvalVal
  else mTail5Wit7 U v c ls

@[expose] noncomputable def mTail5Wit (U : Nat) (v : Nat → Nat) :
    VName → List VLevel → boundedHierarchy8.Val := fun c ls =>
  if c = witOkNm then boundedHierarchy8.empty
  else if c = witSolveNm then
    gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit8 U v) [] witSolveVal
  else mTail5Wit8 U v c ls

private theorem witWpCfg_wf : PropK4WF witWpCfg := by
  have hB : (VExpr.const vNameBool []).WF 0 0 := ⟨by simp [VExpr.LevelWF], trivial⟩
  have hT : (VExpr.const vNameBoolTrue []).WF 0 0 := ⟨by simp [VExpr.LevelWF], trivial⟩
  exact ⟨hB, hB, hB, hB, hT, hT, hT, hT⟩

private theorem witWpCfg_kDefEq_eq : witWpCfg.decl.kDefEq? = some witWpCfg.kDf := by
  simp [VInductDecl.kDefEq?, VInductDecl.recUvars, VInductDecl.elimLevel, VInductDecl.motiveBase,
    VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
    VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.numParams,
    PropK4Cfg.decl, PropK4Cfg.kDf, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.ctorTy,
    PropK4Cfg.app4, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.bvars, VLevel.params,
    witWpCfg, VExpr.liftN, VExpr.instL]

private theorem envTail5Wit_consts_eq (c : VName) :
    envTail5Wit.constants c =
      if c = witOkNm then some ⟨0, witOkTy⟩
      else if c = witSolveNm then some ⟨0, witSolveTy⟩
      else if c = witEvalNm then some ⟨0, witEvalTy⟩
      else if c = witWpCfg.indNm.mkRec then some ⟨1, witWpCfg.recTy⟩
      else if c = witWpCfg.ctorNm then some ⟨0, witWpCfg.ctorTy⟩
      else if c = witWpCfg.indNm then some ⟨0, witWpCfg.indTy⟩
      else if c = vNameEq.mkRec then some ⟨2, eqRecTyG⟩
      else if c = vNameEqRefl then some ⟨1, vEqReflType⟩
      else if c = vNameEq then some ⟨1, vEqType⟩
      else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
      else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
      else none := by
  simp only [envTail5Wit, envTailW4, envTailW3, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  by_cases h1 : c = witOkNm; · subst h1; simp only [↓reduceIte]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : c = witSolveNm; · subst h2; simp only [↓reduceIte]
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : c = witEvalNm; · subst h3; simp only [↓reduceIte]
  rw [ite_eq_right h3, ite_eq_right h3]
  simp only [envTailW2, envTailW1, envTailW0, witWpCfg.decl_constants_eq witWpCfg_wf,
    vEqDecl_constants_eq, Spec.VEnv.addConstRaw, Spec.VEnv.empty]

private theorem envTail5Wit_defeqs_iff (df : VDefEq) :
    envTail5Wit.defeqs df ↔
      df = witSolveDf ∨ df = witEvalDf ∨ df = witWpCfg.iotaDf ∨ df = witWpCfg.kDf ∨
      df = eqIotaDfG ∨ df = eqKDfG := by
  simp only [envTail5Wit, envTailW4, envTailW3, envTailW2, envTailW1, envTailW0,
    Spec.VEnv.addConstRaw, Spec.VEnv.addDefEq, addInduct_defeqs_iff,
    witWpCfg.decl_allDefEqs_eq witWpCfg_wf, vEqDecl_allDefEqs_eq, Spec.VEnv.empty,
    List.mem_cons, List.not_mem_nil, or_false, false_or]
  constructor
  · intro h
    rcases h with (((h | (h | h)) | h) | h)
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · intro h
    rcases h with h | h | h | h | h | h
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))

private theorem envTail5Wit_closed : envTail5Wit.Closed := by
  refine ⟨fun c ci hc => ?_, fun df hd => ?_⟩
  · rw [envTail5Wit_consts_eq] at hc
    repeat
      split at hc
      · injection hc with h; subst h
        simp [witOkTy, witSolveTy, witEvalTy, witWp3, PropK4Cfg.recTy, PropK4Cfg.motTy,
          PropK4Cfg.minTy, PropK4Cfg.ctorTy, PropK4Cfg.indTy, PropK4Cfg.app4, witWpCfg,
          eqRecTyG, vEqReflType, vEqType, VExpr.apps, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN,
          VLevel.WF]
    cases hc
  · rw [envTail5Wit_defeqs_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨by simp [witSolveDf, witEvalDf, PropK4Cfg.iotaDf, PropK4Cfg.kDf, PropK4Cfg.motTy,
                 PropK4Cfg.minTy, PropK4Cfg.ctorTy, PropK4Cfg.app4, witWpCfg, eqIotaDfG, eqKDfG,
                 VExpr.apps, VExpr.LevelWF, VLevel.WF],
              by simp [witSolveDf, witEvalDf, PropK4Cfg.iotaDf, PropK4Cfg.kDf, PropK4Cfg.motTy,
                 PropK4Cfg.minTy, PropK4Cfg.ctorTy, PropK4Cfg.app4, witWpCfg, eqIotaDfG, eqKDfG,
                 VExpr.apps, VExpr.ClosedN]⟩,
             ⟨by simp [witSolveDf, witSolveVal, witEvalDf, witEvalVal, witWp3, PropK4Cfg.iotaDf,
                 PropK4Cfg.kDf, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.ctorTy, PropK4Cfg.app4,
                 witWpCfg, eqIotaDfG, eqKDfG, VExpr.apps, VExpr.LevelWF, VLevel.WF],
              by simp [witSolveDf, witSolveVal, witEvalDf, witEvalVal, witWp3, PropK4Cfg.iotaDf,
                 PropK4Cfg.kDf, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.ctorTy, PropK4Cfg.app4,
                 witWpCfg, eqIotaDfG, eqKDfG, VExpr.apps, VExpr.ClosedN]⟩,
             ⟨by simp [witSolveDf, witSolveTy, witEvalDf, witEvalTy, witWp3, PropK4Cfg.iotaDf,
                 PropK4Cfg.kDf, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.ctorTy, PropK4Cfg.app4,
                 witWpCfg, eqIotaDfG, eqKDfG, VExpr.apps, VExpr.LevelWF, VLevel.WF],
              by simp [witSolveDf, witSolveTy, witEvalDf, witEvalTy, witWp3, PropK4Cfg.iotaDf,
                 PropK4Cfg.kDf, PropK4Cfg.motTy, PropK4Cfg.minTy, PropK4Cfg.ctorTy, PropK4Cfg.app4,
                 witWpCfg, eqIotaDfG, eqKDfG, VExpr.apps, VExpr.ClosedN]⟩⟩

private theorem envTail5Wit_consts_exact :
    envTail5Wit.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ ∧
    envTail5Wit.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ ∧
    envTail5Wit.constants vNameEq = some ⟨1, vEqType⟩ ∧
    envTail5Wit.constants vNameEqRefl = some ⟨1, vEqReflType⟩ ∧
    envTail5Wit.constants vNameEq.mkRec = some ⟨2, eqRecTyG⟩ ∧
    envTail5Wit.constants witWpCfg.indNm = some ⟨0, witWpCfg.indTy⟩ ∧
    envTail5Wit.constants witWpCfg.ctorNm = some ⟨0, witWpCfg.ctorTy⟩ ∧
    envTail5Wit.constants witWpCfg.indNm.mkRec = some ⟨1, witWpCfg.recTy⟩ ∧
    envTail5Wit.constants witEvalNm = some ⟨0, witEvalTy⟩ ∧
    envTail5Wit.constants witSolveNm = some ⟨0, witSolveTy⟩ ∧
    envTail5Wit.constants witOkNm = some ⟨0, witOkTy⟩ := by
  have hNe : ∀ (a b : VName) {ra rb : String},
      vNameRootW a = some ra.toUTF8.toList → vNameRootW b = some rb.toUTF8.toList → ra ≠ rb →
        a ≠ b :=
    fun _ _ {_ _} ha hb hne => vName_ne_of_root_w ha hb hne
  have hB0 : vNameBool ≠ vNameBoolTrue := fun h => by cases h
  have hEq0 : vNameEq ≠ vNameEqRefl := fun h => by cases h
  have hEq1 : vNameEq ≠ vNameEq.mkRec := fun h => by cases h
  have hEq2 : vNameEqRefl ≠ vNameEq.mkRec := fun h => by
    injection h with _ h2; exact toUTF8_ne_of_str_ne_w (a := "refl") (b := "rec") (by decide) h2
  have hWp0 : witWpCfg.indNm ≠ witWpCfg.ctorNm := fun h => by cases h
  have hWp1 : witWpCfg.indNm ≠ witWpCfg.indNm.mkRec := fun h => by cases h
  have hWp2 : witWpCfg.ctorNm ≠ witWpCfg.indNm.mkRec := fun h => by
    injection h with _ h2; exact toUTF8_ne_of_str_ne_w (a := "mk") (b := "rec") (by decide) h2
  refine ⟨by rw [envTail5Wit_consts_eq]
             simp only [ite_eq_right (hNe vNameBool witOkNm rfl rfl (by decide)),
               ite_eq_right (hNe vNameBool witSolveNm rfl rfl (by decide)),
               ite_eq_right (hNe vNameBool witEvalNm rfl rfl (by decide)),
               ite_eq_right (hNe vNameBool witWpCfg.indNm.mkRec rfl rfl (by decide)),
               ite_eq_right (hNe vNameBool witWpCfg.ctorNm rfl rfl (by decide)),
               ite_eq_right (hNe vNameBool witWpCfg.indNm rfl rfl (by decide)),
               ite_eq_right (hNe vNameBool vNameEq.mkRec rfl rfl (by decide)),
               ite_eq_right (hNe vNameBool vNameEqRefl rfl rfl (by decide)),
               ite_eq_right (hNe vNameBool vNameEq rfl rfl (by decide)),
               ite_eq_right hB0, ↓reduceIte],
    by rw [envTail5Wit_consts_eq]
       simp only [ite_eq_right (hNe vNameBoolTrue witOkNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameBoolTrue witSolveNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameBoolTrue witEvalNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameBoolTrue witWpCfg.indNm.mkRec rfl rfl (by decide)),
         ite_eq_right (hNe vNameBoolTrue witWpCfg.ctorNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameBoolTrue witWpCfg.indNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameBoolTrue vNameEq.mkRec rfl rfl (by decide)),
         ite_eq_right (hNe vNameBoolTrue vNameEqRefl rfl rfl (by decide)),
         ite_eq_right (hNe vNameBoolTrue vNameEq rfl rfl (by decide)), ↓reduceIte],
    by rw [envTail5Wit_consts_eq]
       simp only [ite_eq_right (hNe vNameEq witOkNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameEq witSolveNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameEq witEvalNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameEq witWpCfg.indNm.mkRec rfl rfl (by decide)),
         ite_eq_right (hNe vNameEq witWpCfg.ctorNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameEq witWpCfg.indNm rfl rfl (by decide)),
         ite_eq_right hEq1, ite_eq_right hEq0, ↓reduceIte],
    by rw [envTail5Wit_consts_eq]
       simp only [ite_eq_right (hNe vNameEqRefl witOkNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameEqRefl witSolveNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameEqRefl witEvalNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameEqRefl witWpCfg.indNm.mkRec rfl rfl (by decide)),
         ite_eq_right (hNe vNameEqRefl witWpCfg.ctorNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameEqRefl witWpCfg.indNm rfl rfl (by decide)),
         ite_eq_right hEq2, ↓reduceIte],
    by rw [envTail5Wit_consts_eq]
       simp only [ite_eq_right (hNe vNameEq.mkRec witOkNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameEq.mkRec witSolveNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameEq.mkRec witEvalNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameEq.mkRec witWpCfg.indNm.mkRec rfl rfl (by decide)),
         ite_eq_right (hNe vNameEq.mkRec witWpCfg.ctorNm rfl rfl (by decide)),
         ite_eq_right (hNe vNameEq.mkRec witWpCfg.indNm rfl rfl (by decide)), ↓reduceIte],
    by rw [envTail5Wit_consts_eq]
       simp only [ite_eq_right (hNe witWpCfg.indNm witOkNm rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.indNm witSolveNm rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.indNm witEvalNm rfl rfl (by decide)),
         ite_eq_right hWp1, ite_eq_right hWp0, ↓reduceIte],
    by rw [envTail5Wit_consts_eq]
       simp only [ite_eq_right (hNe witWpCfg.ctorNm witOkNm rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.ctorNm witSolveNm rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.ctorNm witEvalNm rfl rfl (by decide)),
         ite_eq_right hWp2, ↓reduceIte],
    by rw [envTail5Wit_consts_eq]
       simp only [ite_eq_right (hNe witWpCfg.indNm.mkRec witOkNm rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.indNm.mkRec witSolveNm rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.indNm.mkRec witEvalNm rfl rfl (by decide)), ↓reduceIte],
    by rw [envTail5Wit_consts_eq]
       simp only [ite_eq_right (hNe witEvalNm witOkNm rfl rfl (by decide)),
         ite_eq_right (hNe witEvalNm witSolveNm rfl rfl (by decide)), ↓reduceIte],
    by rw [envTail5Wit_consts_eq]
       simp only [ite_eq_right (hNe witSolveNm witOkNm rfl rfl (by decide)), ↓reduceIte],
    by rw [envTail5Wit_consts_eq]; simp only [↓reduceIte]⟩

private theorem budTail5Wit_okConst_iff :
    budTail5Wit.okConst vNameBool [] ∧
    budTail5Wit.okConst vNameBoolTrue [] ∧
    (∀ u, budTail5Wit.okConst vNameEq [u] ↔ u ≤ 5) ∧
    (∀ u, budTail5Wit.okConst vNameEqRefl [u] ↔ u ≤ 5) ∧
    (∀ uE u, budTail5Wit.okConst vNameEq.mkRec [uE, u] ↔ u ≤ 5 ∧ uE ≤ 7) ∧
    budTail5Wit.okConst witWpCfg.indNm [] ∧
    budTail5Wit.okConst witWpCfg.ctorNm [] ∧
    (∀ uE, budTail5Wit.okConst witWpCfg.indNm.mkRec [uE] ↔ uE ≤ 7) ∧
    budTail5Wit.okConst witEvalNm [] ∧
    budTail5Wit.okConst witSolveNm [] ∧
    budTail5Wit.okConst witOkNm [] := by
  have hNe : ∀ (a b : VName) {ra rb : String},
      vNameRootW a = some ra.toUTF8.toList → vNameRootW b = some rb.toUTF8.toList → ra ≠ rb →
        a ≠ b :=
    fun _ _ {_ _} ha hb hne => vName_ne_of_root_w ha hb hne
  have hNeEqRec0 : vNameEq.mkRec ≠ vNameEq := fun h => by cases h
  have hNeEqRec1 : vNameEq.mkRec ≠ vNameEqRefl := fun h => by
    injection h with _ h2; exact toUTF8_ne_of_str_ne_w (a := "rec") (b := "refl") (by decide) h2
  have hNeWpR0 : witWpCfg.indNm.mkRec ≠ witWpCfg.indNm := fun h => by cases h
  have hNeWpR1 : witWpCfg.indNm.mkRec ≠ witWpCfg.ctorNm := fun h => by
    injection h with _ h2; exact toUTF8_ne_of_str_ne_w (a := "rec") (b := "mk") (by decide) h2
  have hBase : ∀ {c : VName} {rc : String} {us : List Nat},
      vNameRootW c = some rc.toUTF8.toList → rc ≠ "witOk" → rc ≠ "witSolve" → rc ≠ "witEval" →
      budTail5Wit.okConst c us = budTailW2.okConst c us := fun {c rc us} hr h1 h2 h3 => by
    simp only [budTail5Wit, budTailW4, budTailW3, UnivMetaIndPreserveStepCore.budAddConst,
      UnivMetaIndPreserveStepCore.budAddDefn,
      ite_eq_right (hNe c witOkNm hr rfl h1),
      ite_eq_right (hNe c witSolveNm hr rfl h2),
      ite_eq_right (hNe c witEvalNm hr rfl h3)]
  have hNoWp : ∀ {c : VName} {rc : String} {us : List Nat},
      vNameRootW c = some rc.toUTF8.toList → rc ≠ "WitWp" →
      budTailW2.okConst c us = budTailW1.okConst c us := fun {c rc us} hr hne => by
    dsimp only [budTailW2, addInductBudget, PropK4Cfg.decl, VInductDecl.indNames]
    simp only [List.map, List.flatMap, List.flatten, List.append_eq, List.append_nil,
      List.contains_cons, List.contains_nil,
      beq_false_of_ne (hNe c witWpCfg.indNm hr rfl hne),
      beq_false_of_ne (hNe c witWpCfg.ctorNm hr rfl hne),
      beq_false_of_ne (hNe c witWpCfg.indNm.mkRec hr rfl hne),
      Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have hNoEq : ∀ {c : VName} {rc : String} {us : List Nat},
      vNameRootW c = some rc.toUTF8.toList → rc ≠ "Eq" →
      budTailW1.okConst c us = budTailW0.okConst c us := fun {c rc us} hr hne => by
    dsimp only [budTailW1, addInductBudget, vEqDecl, VInductDecl.indNames]
    simp only [List.map, List.flatMap, List.flatten, List.append_eq, List.append_nil,
      List.contains_cons, List.contains_nil,
      beq_false_of_ne (hNe c vNameEq hr rfl hne),
      beq_false_of_ne (hNe c vNameEqRefl hr rfl hne),
      beq_false_of_ne (hNe c vNameEq.mkRec hr rfl hne),
      Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by rw [hBase (rc := "Bool") rfl (by decide) (by decide) (by decide),
               hNoWp (rc := "Bool") rfl (by decide), hNoEq (rc := "Bool") rfl (by decide)]
             have hB0 : vNameBool ≠ vNameBoolTrue := fun h => by cases h
             simp only [budTailW0, UnivMetaIndPreserveStepCore.budAddConst, ite_eq_right hB0,
               ↓reduceIte],
    by rw [hBase (rc := "Bool") rfl (by decide) (by decide) (by decide),
         hNoWp (rc := "Bool") rfl (by decide), hNoEq (rc := "Bool") rfl (by decide)]
       simp only [budTailW0, UnivMetaIndPreserveStepCore.budAddConst, ↓reduceIte],
    fun u => by
      rw [hBase (rc := "Eq") rfl (by
          decide) (by decide) (by decide), hNoWp (rc := "Eq") rfl (by decide)]
      simp [budTailW1, addInductBudget, vEqDecl, VInductDecl.indNames, okLe5],
    fun u => by
      rw [hBase (rc := "Eq") rfl (by
          decide) (by decide) (by decide), hNoWp (rc := "Eq") rfl (by decide)]
      simp [budTailW1, addInductBudget, vEqDecl, VInductDecl.indNames, okLe5],
    fun uE u => by
      rw [hBase (rc := "Eq") rfl (by
          decide) (by decide) (by decide), hNoWp (rc := "Eq") rfl (by decide)]
      simp [budTailW1, addInductBudget, vEqDecl, VInductDecl.indNames, okLe5, InBound7,
        usIndOfRec, elimUnivOfRec, hNeEqRec0, hNeEqRec1],
    by rw [hBase (rc := "WitWp") rfl (by decide) (by decide) (by decide)]
       simp [budTailW2, addInductBudget, PropK4Cfg.decl, witWpCfg, VInductDecl.indNames],
    by rw [hBase (rc := "WitWp") rfl (by decide) (by decide) (by decide)]
       simp [budTailW2, addInductBudget, PropK4Cfg.decl, witWpCfg, VInductDecl.indNames],
    fun uE => by
      rw [hBase (rc := "WitWp") rfl (by decide) (by decide) (by decide)]
      dsimp only [budTailW2, addInductBudget, PropK4Cfg.decl, VInductDecl.indNames]
      simp [elimUnivOfRec, InBound7, hNeWpR0, hNeWpR1],
    by simp only [budTail5Wit, budTailW4, budTailW3, UnivMetaIndPreserveStepCore.budAddConst,
        UnivMetaIndPreserveStepCore.budAddDefn,
        ite_eq_right (hNe witEvalNm witOkNm rfl rfl (by decide)),
        ite_eq_right (hNe witEvalNm witSolveNm rfl rfl (by decide)), ↓reduceIte],
    by simp only [budTail5Wit, budTailW4, UnivMetaIndPreserveStepCore.budAddConst,
        UnivMetaIndPreserveStepCore.budAddDefn,
        ite_eq_right (hNe witSolveNm witOkNm rfl rfl (by decide)), ↓reduceIte],
    by simp only [budTail5Wit, UnivMetaIndPreserveStepCore.budAddConst, ↓reduceIte]⟩

private theorem budTail5Wit_okDefEq_iff :
    (∀ uE u, budTail5Wit.okDefEq eqIotaDfG [uE, u] ↔ u ≤ 5 ∧ uE ≤ 7) ∧
    (∀ uE u, budTail5Wit.okDefEq eqKDfG [uE, u] ↔ u ≤ 5 ∧ uE ≤ 7) ∧
    (∀ uE, budTail5Wit.okDefEq witWpCfg.iotaDf [uE] ↔ uE ≤ 7) ∧
    (∀ uE, budTail5Wit.okDefEq witWpCfg.kDf [uE] ↔ uE ≤ 7) ∧
    budTail5Wit.okDefEq witEvalDf [] ∧
    budTail5Wit.okDefEq witSolveDf [] := by
  have hNeEvSv : witEvalDf ≠ witSolveDf := fun h => by
    have h1 := congrArg VDefEq.lhs h; injection h1 with h2 _
    exact vName_ne_of_root_w (ra := "witEval") (rb := "witSolve") rfl rfl (by decide) h2
  have hLamNeEv : ∀ {df : VDefEq} {A b}, df.lhs = .lam A b → df ≠ witEvalDf := fun hl h => by
    have := congrArg VDefEq.lhs h; rw [hl] at this; cases this
  have hLamNeSv : ∀ {df : VDefEq} {A b}, df.lhs = .lam A b → df ≠ witSolveDf := fun hl h => by
    have := congrArg VDefEq.lhs h; rw [hl] at this; cases this
  have hWpAll := witWpCfg.decl_allDefEqs_eq witWpCfg_wf
  have hWpStep : ∀ {df : VDefEq} {us : List Nat}, df.uvars = 2 →
      budTailW2.okDefEq df us = budTailW1.okDefEq df us := fun {df us} h2 => by
    have hNot : df ∉ witWpCfg.decl.allDefEqs := fun hm => by
      simp only [hWpAll, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> cases h2
    have h1 : ¬ (df ∈ witWpCfg.decl.iotaDefEqs ∨ df ∈ witWpCfg.decl.kDefEq?.toList) := fun h =>
      hNot (by simp only [VInductDecl.allDefEqs, List.mem_append]; rcases h with h | h
               · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
               · exact Or.inl (Or.inl (Or.inl (Or.inr h))))
    have h2' : ¬ (df ∈ witWpCfg.decl.structEtaDefEq?.toList ∨ df ∈ witWpCfg.decl.projRedDefEqs ∨
        df ∈ witWpCfg.decl.unitEqDefEq?.toList) := fun h =>
      hNot (by simp only [VInductDecl.allDefEqs, List.mem_append]; rcases h with h | h | h
               · exact Or.inl (Or.inl (Or.inr h))
               · exact Or.inl (Or.inr h)
               · exact Or.inr h)
    dsimp only [budTailW2, addInductBudget]; rw [ite_eq_right h1, ite_eq_right h2']
  have hWpIotaMem : witWpCfg.iotaDf ∈ witWpCfg.decl.iotaDefEqs := by
    have hK := witWpCfg_kDefEq_eq
    have hns : witWpCfg.decl.structEtaDefEq? = none := by
      unfold VInductDecl.structEtaDefEq? VInductDecl.isNonRecStruct; simp [PropK4Cfg.decl]
    have hnp : witWpCfg.decl.projRedDefEqs = [] := by
      unfold VInductDecl.projRedDefEqs VInductDecl.isNonRecStruct; simp [PropK4Cfg.decl]
    have hnu : witWpCfg.decl.unitEqDefEq? = none := by
      unfold VInductDecl.unitEqDefEq? VInductDecl.isUnitStruct; simp [PropK4Cfg.decl]
    have h := hWpAll; rw [VInductDecl.allDefEqs, hK, hns, hnp, hnu] at h
    simp only [Option.toList_some, Option.toList_none, List.append_nil] at h
    have hmem : witWpCfg.iotaDf ∈ witWpCfg.decl.iotaDefEqs ++ [witWpCfg.kDf] := by rw [h]; simp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm | heq
    · exact hm
    · exfalso; have h1 := congrArg VDefEq.lhs heq
      dsimp only [PropK4Cfg.iotaDf, PropK4Cfg.kDf] at h1
      injection h1 with _ h2; injection h2 with _ h3; cases h3
  have hWpKMem : witWpCfg.kDf ∈ witWpCfg.decl.kDefEq?.toList := by rw [witWpCfg_kDefEq_eq]; simp
  refine ⟨fun uE u => by
      change budTailW4.okDefEq eqIotaDfG [uE, u] ↔ _
      dsimp only [budTailW4, budTailW3, UnivMetaIndPreserveStepCore.budAddDefn]
      rw [ite_eq_right (hLamNeSv (df := eqIotaDfG) rfl), ite_eq_right (hLamNeEv (df :=
        eqIotaDfG) rfl),
        hWpStep rfl]
      have hm : eqIotaDfG ∈ vEqDecl.iotaDefEqs := by
        have : vEqDecl.iotaDefEqs = [eqIotaDfG] := rfl; rw [this]; simp
      dsimp only [budTailW1, addInductBudget]; rw [ite_eq_left (Or.inl hm)]
      simp [usIndOfRec, elimUnivOfRec, vEqDecl, okLe5, InBound7],
    fun uE u => by
      change budTailW4.okDefEq eqKDfG [uE, u] ↔ _
      dsimp only [budTailW4, budTailW3, UnivMetaIndPreserveStepCore.budAddDefn]
      rw [ite_eq_right (hLamNeSv (df := eqKDfG) rfl), ite_eq_right (hLamNeEv (df := eqKDfG) rfl),
        hWpStep rfl]
      have hm : eqKDfG ∈ vEqDecl.kDefEq?.toList := by rw [vEqDecl_kDefEq_eq]; simp
      dsimp only [budTailW1, addInductBudget]; rw [ite_eq_left (Or.inr hm)]
      simp [usIndOfRec, elimUnivOfRec, vEqDecl, okLe5, InBound7],
    fun uE => by
      change budTailW4.okDefEq witWpCfg.iotaDf [uE] ↔ _
      dsimp only [budTailW4, budTailW3, UnivMetaIndPreserveStepCore.budAddDefn]
      rw [ite_eq_right (hLamNeSv (df := witWpCfg.iotaDf) rfl),
        ite_eq_right (hLamNeEv (df := witWpCfg.iotaDf) rfl)]
      dsimp only [budTailW2, addInductBudget]; rw [ite_eq_left (Or.inl hWpIotaMem)]
      simp [elimUnivOfRec, PropK4Cfg.decl, InBound7],
    fun uE => by
      change budTailW4.okDefEq witWpCfg.kDf [uE] ↔ _
      dsimp only [budTailW4, budTailW3, UnivMetaIndPreserveStepCore.budAddDefn]
      rw [ite_eq_right (hLamNeSv (df := witWpCfg.kDf) rfl),
        ite_eq_right (hLamNeEv (df := witWpCfg.kDf) rfl)]
      dsimp only [budTailW2, addInductBudget]; rw [ite_eq_left (Or.inr hWpKMem)]
      simp [elimUnivOfRec, PropK4Cfg.decl, InBound7],
    by change budTailW4.okDefEq witEvalDf []
       dsimp only [budTailW4, budTailW3, UnivMetaIndPreserveStepCore.budAddDefn]
       rw [ite_eq_right hNeEvSv]; simp,
    by change budTailW4.okDefEq witSolveDf []
       dsimp only [budTailW4, UnivMetaIndPreserveStepCore.budAddDefn]; simp⟩

private theorem defEqsSynInvB_tail5Wit : DefEqsSynInvB InBound8 budTail5Wit envTail5Wit := by
  obtain ⟨hB, hBT, hEq, hEqR, hEqRec, hWp, hWpC, hWpRec, hEv, hBv, hOk⟩ := envTail5Wit_consts_exact
  obtain ⟨hOkB, hOkBT, hOkEq, hOkEqR, hOkEqRec, hOkWp, hOkWpC, hOkWpRec, hOkEv, _, _⟩ :=
    budTail5Wit_okConst_iff
  obtain ⟨hDfEqI, hDfEqK, hDfWpI, hDfWpK, _, _⟩ := budTail5Wit_okDefEq_iff
  have hB0 : ∀ (v : Nat → Nat), InBound8 (VLevel.eval v .zero) := fun _ => by show 0 ≤ 8; omega
  have hB1 : ∀ (v : Nat → Nat), InBound8 (VLevel.eval v (.succ .zero)) := fun _ => by
    show 1 ≤ 8; omega
  have hBoolT : ∀ {U v Γ}, HasTypeB InBound8 budTail5Wit envTail5Wit U v Γ
      (.const vNameBool []) (.sort (.succ .zero)) :=
    fun {_ _ _} => .constDF hB rfl rfl (by simp) (by simp) .nil hOkB
  have hTrueT : ∀ {U v Γ}, HasTypeB InBound8 budTail5Wit envTail5Wit U v Γ
      (.const vNameBoolTrue []) (.const vNameBool []) :=
    fun {_ _ _} => .constDF hBT rfl rfl (by simp) (by simp) .nil hOkBT
  have hWpAppT : ∀ {U v Γ e0 e1 e2 e3},
      HasTypeB InBound8 budTail5Wit envTail5Wit U v Γ e0 (.const vNameBool []) →
      HasTypeB InBound8 budTail5Wit envTail5Wit U v Γ e1 (.const vNameBool []) →
      HasTypeB InBound8 budTail5Wit envTail5Wit U v Γ e2 (.const vNameBool []) →
      HasTypeB InBound8 budTail5Wit envTail5Wit U v Γ e3 (.const vNameBool []) →
      HasTypeB InBound8 budTail5Wit envTail5Wit U v Γ
        (VExpr.apps (.const witWpCfg.indNm []) [e0, e1, e2, e3]) (.sort .zero) :=
    fun {U v Γ e0 e1 e2 e3} h0 h1 h2 h3 => by
      have hc0 : HasTypeB InBound8 budTail5Wit envTail5Wit U v Γ (.const witWpCfg.indNm
        []) witWpCfg.indTy :=
        .constDF hWp rfl rfl (by simp) (by simp) .nil hOkWp
      have h1' := IsDefEqB.appDF hc0 h0; simp only [VExpr.inst] at h1'
      have h2' := IsDefEqB.appDF h1' h1; simp only [VExpr.inst] at h2'
      have h3' := IsDefEqB.appDF h2' h2; simp only [VExpr.inst] at h3'
      simpa only [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using
        IsDefEqB.appDF h3' h3
  have hAllDf : ∀ df, envTail5Wit.defeqs df →
      ((∀ l, df.lhs ≠ .sort l) ∧ (∀ l, df.rhs ≠ .sort l)) ∧
      ((∀ A B, df.lhs ≠ .forallE A B) ∧ (∀ A B, df.rhs ≠ .forallE A B)) ∧
      ((∀ f a, df.lhs ≠ .app f a) ∧ (∀ f a, df.rhs ≠ .app f a)) ∧
      (∀ us, us.length = df.uvars → budTail5Wit.okDefEq df us →
        ((∀ c ls, df.lhs = .const c ls → ∃ ci, envTail5Wit.constants c = some ci ∧
          ls.length = ci.uvars ∧
            (∀ l ∈ ls, l.WF df.uvars) ∧ df.type = ci.type.instL ls) ∧
         (∀ c ls, df.rhs = .const c ls → ∃ ci, envTail5Wit.constants c = some ci ∧
           ls.length = ci.uvars ∧
            (∀ l ∈ ls, l.WF df.uvars) ∧ df.type = ci.type.instL ls)) ∧
        (let v0 := fun i => us.getD i 0
         (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
            df.type = .forallE A B ∧ HasTypeB InBound8 budTail5Wit envTail5Wit df.uvars v0 [] A
              (.sort u) ∧
            HasTypeB InBound8 budTail5Wit envTail5Wit df.uvars v0 [A] b B) ∧
         (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
            df.type = .forallE A B ∧ HasTypeB InBound8 budTail5Wit envTail5Wit df.uvars v0 [] A
              (.sort u) ∧
            HasTypeB InBound8 budTail5Wit envTail5Wit df.uvars v0 [A] b B))) := by
    intro df hd; rw [envTail5Wit_defeqs_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩,
        ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩,
        ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩, fun us hl _ => ?_⟩
      have hn := List.eq_nil_of_length_eq_zero hl; subst hn
      let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
      refine ⟨⟨fun c ls h => by
          injection h with h1 h2; subst h1; subst h2
          exact ⟨_, hBv, rfl, by simp, (vExpr_instL_wf00 (envTail5Wit_closed.1 _ _ hBv).1 []).symm⟩,
        fun _ _ h => by cases h⟩, (fun _ _ h => by cases h), fun A b h => ?_⟩
      injection h with hA hb; subst hA; subst hb
      refine ⟨.succ .zero, .forallE (.const vNameBool []) (.forallE (.const vNameBool [])
        (.forallE witWp3 (.const vNameBool []))), trivial, hB1 v0, rfl, hBoolT, ?_⟩
      let Γ3 : List VExpr := [.const vNameBool [], .const vNameBool [], .const vNameBool []]
      have hW3 : HasTypeB InBound8 budTail5Wit envTail5Wit 0 v0 Γ3 witWp3 (.sort .zero) :=
        hWpAppT hTrueT (IsDefEqB.bvar (.succ (.succ .zero))) (IsDefEqB.bvar (.succ .zero))
          (IsDefEqB.bvar .zero)
      let Γ4 : List VExpr := witWp3 :: Γ3
      have hBody : HasTypeB InBound8 budTail5Wit envTail5Wit 0 v0 Γ4
          (VExpr.apps (.const witEvalNm []) [.const vNameBoolTrue [], .bvar 3, .bvar 2, .bvar 1,
            .bvar 0])
          (.const vNameBool []) := by
        have hcEv : HasTypeB InBound8 budTail5Wit envTail5Wit 0 v0 Γ4 (.const witEvalNm
          []) witEvalTy :=
          .constDF hEv rfl rfl (by simp) (by simp) .nil hOkEv
        have ha1 := IsDefEqB.appDF hcEv hTrueT; simp only [VExpr.inst, PropK4Cfg.app4,
          VExpr.apps] at ha1
        have ha2 := IsDefEqB.appDF ha1 (IsDefEqB.bvar (.succ (.succ
          (.succ .zero)))); simp only [VExpr.inst] at ha2
        have ha3 := IsDefEqB.appDF ha2 (IsDefEqB.bvar (.succ
          (.succ .zero))); simp only [VExpr.inst] at ha3
        have ha4 := IsDefEqB.appDF ha3 (IsDefEqB.bvar (.succ .zero)); simp only [VExpr.inst] at ha4
        have hLift3 : witWp3.liftN 1 0 =
            VExpr.apps (.const witWpCfg.indNm []) [.const vNameBoolTrue [], .bvar 3, .bvar 2,
              .bvar 1] := by
          simp [witWp3, witWpCfg, VExpr.apps, VExpr.liftN]
        have hb0 : HasTypeB InBound8 budTail5Wit envTail5Wit 0 v0 Γ4 (.bvar 0) (witWp3.liftN 1 0) :=
          IsDefEqB.bvar .zero
        rw [hLift3] at hb0
        have ha5 := IsDefEqB.appDF ha4 hb0
        simpa only [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using ha5
      exact .lamDF (u := .succ .zero) (hB1 v0) hBoolT
        (.lamDF (u := .succ .zero) (hB1 v0) hBoolT (.lamDF (u := .zero) (hB0 v0) hW3 hBody))
    · refine ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩,
        ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩,
        ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩, fun us hl _ => ?_⟩
      have hn := List.eq_nil_of_length_eq_zero hl; subst hn
      let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
      refine ⟨⟨fun c ls h => by
          injection h with h1 h2; subst h1; subst h2
          exact ⟨_, hEv, rfl, by simp, (vExpr_instL_wf00 (envTail5Wit_closed.1 _ _ hEv).1 []).symm⟩,
        fun _ _ h => by cases h⟩, (fun _ _ h => by cases h), fun A b h => ?_⟩
      injection h with hA hb; subst hA; subst hb
      refine ⟨.succ .zero, .forallE (.const vNameBool []) (.forallE (.const vNameBool [])
        (.forallE (.const vNameBool []) (.forallE witWpCfg.app4 (.const vNameBool [])))),
        trivial, hB1 v0, rfl, hBoolT, ?_⟩
      let Γ4 : List VExpr := [.const vNameBool [], .const vNameBool [], .const vNameBool [],
        .const vNameBool []]
      have hW4 : HasTypeB InBound8 budTail5Wit envTail5Wit 0 v0 Γ4 witWpCfg.app4 (.sort .zero) :=
        hWpAppT (IsDefEqB.bvar (.succ (.succ (.succ .zero)))) (IsDefEqB.bvar (.succ (.succ .zero)))
          (IsDefEqB.bvar (.succ .zero)) (IsDefEqB.bvar .zero)
      exact .lamDF (u := .succ .zero) (hB1 v0) hBoolT
        (.lamDF (u := .succ .zero) (hB1 v0) hBoolT
          (.lamDF (u := .succ .zero) (hB1 v0) hBoolT (.lamDF (u := .zero) (hB0 v0) hW4 hTrueT)))
    · exact vPropK4Decl_defeqs_synInvB boundedHierarchy8 budTail5Wit envTail5Wit witWpCfg_wf
        hWp hWpC hWpRec (fun _ _ => hBoolT) (fun _ _ => hBoolT) (fun _ _ => hBoolT) (fun _ _ =>
          hBoolT)
        (fun _ _ => hTrueT) (fun _ _ => hTrueT) (fun _ _ => hTrueT) (fun _ _ => hTrueT)
        (fun df uE hm hok => by
          rw [witWpCfg.decl_allDefEqs_eq witWpCfg_wf] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          have hu7 : uE ≤ 7 := by
            rcases hm with rfl | rfl; exact (hDfWpI uE).mp hok; exact (hDfWpK uE).mp hok
          exact ⟨by show uE + 1 ≤ 8; omega, hOkWp, hOkWpC, (hOkWpRec uE).mpr hu7⟩)
        (by rw [witWpCfg.decl_allDefEqs_eq witWpCfg_wf]; simp)
    · exact vPropK4Decl_defeqs_synInvB boundedHierarchy8 budTail5Wit envTail5Wit witWpCfg_wf
        hWp hWpC hWpRec (fun _ _ => hBoolT) (fun _ _ => hBoolT) (fun _ _ => hBoolT) (fun _ _ =>
          hBoolT)
        (fun _ _ => hTrueT) (fun _ _ => hTrueT) (fun _ _ => hTrueT) (fun _ _ => hTrueT)
        (fun df uE hm hok => by
          rw [witWpCfg.decl_allDefEqs_eq witWpCfg_wf] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          have hu7 : uE ≤ 7 := by
            rcases hm with rfl | rfl; exact (hDfWpI uE).mp hok; exact (hDfWpK uE).mp hok
          exact ⟨by show uE + 1 ≤ 8; omega, hOkWp, hOkWpC, (hOkWpRec uE).mpr hu7⟩)
        (by rw [witWpCfg.decl_allDefEqs_eq witWpCfg_wf]; simp)
    · exact vEqDecl_defeqs_synInvB boundedHierarchy8 budTail5Wit envTail5Wit hEq hEqR hEqRec
        (fun df uE u hm hok => by
          rw [vEqDecl_allDefEqs_eq] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          obtain ⟨hu5, huE7⟩ : u ≤ 5 ∧ uE ≤ 7 := by
            rcases hm with rfl | rfl; exact (hDfEqI uE u).mp hok; exact (hDfEqK uE u).mp hok
          exact ⟨by show uE + 1 ≤ 8; omega, by show u + 1 ≤ 8; omega,
            (hOkEq u).mpr hu5, (hOkEqR u).mpr hu5, (hOkEqRec uE u).mpr ⟨hu5, huE7⟩⟩)
        (by rw [vEqDecl_allDefEqs_eq]; simp)
    · exact vEqDecl_defeqs_synInvB boundedHierarchy8 budTail5Wit envTail5Wit hEq hEqR hEqRec
        (fun df uE u hm hok => by
          rw [vEqDecl_allDefEqs_eq] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          obtain ⟨hu5, huE7⟩ : u ≤ 5 ∧ uE ≤ 7 := by
            rcases hm with rfl | rfl; exact (hDfEqI uE u).mp hok; exact (hDfEqK uE u).mp hok
          exact ⟨by show uE + 1 ≤ 8; omega, by show u + 1 ≤ 8; omega,
            (hOkEq u).mpr hu5, (hOkEqR u).mpr hu5, (hOkEqRec uE u).mpr ⟨hu5, huE7⟩⟩)
        (by rw [vEqDecl_allDefEqs_eq]; simp)
  exact {
    pi_inv := fun df _ hd _ _ =>
      ⟨fun _ _ h => (hAllDf df hd).2.1.1 _ _ h |>.elim,
       fun _ _ h => (hAllDf df hd).2.1.2 _ _ h |>.elim⟩
    no_sort := fun df hd => (hAllDf df hd).1
    no_forallE := fun df hd => (hAllDf df hd).2.1
    no_app := fun df hd => (hAllDf df hd).2.2.1
    const_ty := fun df us hd hl hok => ((hAllDf df hd).2.2.2 us hl hok).1
    lam_ty := fun df us hd hl hok => ((hAllDf df hd).2.2.2 us hl hok).2
    const_ty_equiv := fun {c ci ls1 ls2 U v} hc hl1 hl2 hw1 hw2 hleq hok => by
      have hc' := hc; rw [envTail5Wit_consts_eq] at hc'
      by_cases h1 : c = witOkNm
      · subst h1; rw [hOk] at hc; injection hc with h; subst h
        rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
        refine ⟨.zero, hB0 v, ?_⟩
        rw [vExpr_instL_wf00 (envTail5Wit_closed.1 _ _ hOk).1 []]
        have hcEq1 : HasTypeB InBound8 budTail5Wit envTail5Wit U v [] (.const vNameEq [.succ .zero])
            (vEqType.instL [.succ .zero]) :=
          .constDF hEq rfl rfl (by simp [VLevel.WF]) (by simp [VLevel.WF])
            (.cons (VLevel.equiv_refl _) .nil) ((hOkEq 1).mpr (by omega))
        have hcEv : HasTypeB InBound8 budTail5Wit envTail5Wit U v [] (.const witEvalNm
          []) witEvalTy :=
          .constDF hEv rfl rfl (by simp) (by simp) .nil hOkEv
        have hcCtor : HasTypeB InBound8 budTail5Wit envTail5Wit U v [] (.const witWpCfg.ctorNm [])
            witWpCfg.ctorTy := .constDF hWpC rfl rfl (by simp) (by simp) .nil hOkWpC
        have ha1 := IsDefEqB.appDF hcEv hTrueT; simp only [VExpr.inst, PropK4Cfg.app4,
          VExpr.apps] at ha1
        have ha2 := IsDefEqB.appDF ha1 hTrueT; simp only [VExpr.inst] at ha2
        have ha3 := IsDefEqB.appDF ha2 hTrueT; simp only [VExpr.inst] at ha3
        have ha4 := IsDefEqB.appDF ha3 hTrueT; simp only [VExpr.inst] at ha4
        have ha5 := IsDefEqB.appDF ha4 hcCtor; simp only [VExpr.inst] at ha5
        have hcEq1' : IsDefEqB InBound8 budTail5Wit envTail5Wit U v []
            (.const vNameEq [.succ .zero]) (.const vNameEq [.succ .zero])
            (.forallE (.sort (.succ .zero))
              (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
          simpa [HasTypeB, vEqType, VExpr.instL, VLevel.inst] using hcEq1
        have he1 := IsDefEqB.appDF hcEq1' hBoolT
        simp only [VExpr.inst, VExpr.liftN] at he1
        have he2 := IsDefEqB.appDF he1 ha5
        simp only [VExpr.inst] at he2
        simpa only [HasTypeB, witOkTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
          VExpr.inst, VExpr.liftN] using IsDefEqB.appDF he2 hTrueT
      by_cases h2 : c = witSolveNm
      · subst h2; rw [hBv] at hc; injection hc with h; subst h
        rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
        rw [vExpr_instL_wf00 (envTail5Wit_closed.1 _ _ hBv).1 []]
        refine ⟨.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.imax .zero
          (.succ .zero)))),
          by simp [InBound8, VLevel.eval], ?_⟩
        exact .forallEDF (hB1 v) (by simp [InBound8, VLevel.eval]) hBoolT
          (.forallEDF (hB1 v) (by simp [InBound8, VLevel.eval]) hBoolT
            (.forallEDF (hB1 v) (by simp [InBound8, VLevel.eval]) hBoolT
              (.forallEDF (hB0 v) (hB1 v)
                (hWpAppT hTrueT (IsDefEqB.bvar (.succ (.succ .zero)))
                  (IsDefEqB.bvar (.succ .zero)) (IsDefEqB.bvar .zero)) hBoolT)))
      by_cases h3 : c = witEvalNm
      · subst h3; rw [hEv] at hc; injection hc with h; subst h
        rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
        rw [vExpr_instL_wf00 (envTail5Wit_closed.1 _ _ hEv).1 []]
        refine ⟨.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
            (.imax (.succ .zero) (.imax .zero (.succ .zero))))),
          by simp [InBound8, VLevel.eval], ?_⟩
        exact .forallEDF (hB1 v) (by simp [InBound8, VLevel.eval]) hBoolT
          (.forallEDF (hB1 v) (by simp [InBound8, VLevel.eval]) hBoolT
            (.forallEDF (hB1 v) (by simp [InBound8, VLevel.eval]) hBoolT
              (.forallEDF (hB1 v) (by simp [InBound8, VLevel.eval]) hBoolT
                (.forallEDF (hB0 v) (hB1 v)
                  (hWpAppT (IsDefEqB.bvar (.succ (.succ (.succ .zero))))
                    (IsDefEqB.bvar (.succ (.succ .zero))) (IsDefEqB.bvar (.succ .zero))
                    (IsDefEqB.bvar .zero)) hBoolT))))
      by_cases h4 : c = witWpCfg.indNm.mkRec ∨ c = witWpCfg.ctorNm ∨ c = witWpCfg.indNm
      · exact vPropK4Decl_const_ty_equiv boundedHierarchy8 budTail5Wit envTail5Wit U v witWpCfg_wf
          hWp hWpC hWpRec hOkWp hOkWpC (fun k hk => by
            have := (hOkWpRec k).mp hk; show k + 1 ≤ 8; omega)
          (fun _ => hBoolT) (fun _ => hBoolT) (fun _ => hBoolT) (fun _ => hBoolT)
          (fun _ => hTrueT) (fun _ => hTrueT) (fun _ => hTrueT) (fun _ => hTrueT)
          (by rcases h4 with h | h | h; exact Or.inr (Or.inr h); exact Or.inr
                (Or.inl h); exact Or.inl h)
          hc hl1 hl2 hw1 hw2 hleq hok
      by_cases h5 : c = vNameEq ∨ c = vNameEqRefl ∨ c = vNameEq.mkRec
      · exact vEqDecl_const_ty_equiv boundedHierarchy8 budTail5Wit envTail5Wit U v hEq hEqR hEqRec
          (fun k hk => by have := (hOkEq k).mp hk; show k + 1 ≤ 8; omega)
          (fun k hk => by
            have h5' := (hOkEqR k).mp hk; exact ⟨by show k + 1 ≤ 8; omega, (hOkEq k).mpr h5'⟩)
          (fun kE k hk => by
            obtain ⟨h5', h7'⟩ := (hOkEqRec kE k).mp hk
            exact ⟨by show kE + 1 ≤ 8; omega, by show k + 1 ≤ 8; omega,
              (hOkEq k).mpr h5', (hOkEqR k).mpr h5'⟩)
          h5 hc hl1 hl2 hw1 hw2 hleq hok
      by_cases h6 : c = vNameBoolTrue
      · subst h6; rw [hBT] at hc; injection hc with h; subst h
        rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
        exact ⟨.succ .zero, hB1 v, hBoolT⟩
      by_cases h7 : c = vNameBool
      · subst h7; rw [hB] at hc; injection hc with h; subst h
        rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
        exact ⟨.succ (.succ .zero), by show 2 ≤ 8; omega,
          .sortDF trivial trivial (VLevel.equiv_refl _) (by show 2 ≤ 8; omega)⟩
      rcases not_or.mp h4 with ⟨h4a, h4bc⟩; rcases not_or.mp h4bc with ⟨h4b, h4c⟩
      rcases not_or.mp h5 with ⟨h5a, h5bc⟩; rcases not_or.mp h5bc with ⟨h5b, h5c⟩
      simp [h1, h2, h3, h4a, h4b, h4c, h5a, h5b, h5c, h6, h7] at hc'
  }

private theorem mTail5Wit_vals {U : Nat} {v : Nat → Nat} :
    (mTail5Wit U v vNameBool [] = gBoolType boundedHierarchy8 budTail5Wit envTail5Wit U v) ∧
    (mTail5Wit U v vNameBoolTrue [] = gBoolTrue boundedHierarchy8) ∧
    (∀ u, mTail5Wit U v vNameEq [u] = gEqVal boundedHierarchy8 budTail5Wit envTail5Wit U v u) ∧
    (∀ u, mTail5Wit U v vNameEqRefl [u] = boundedHierarchy8.empty) ∧
    (∀ uE u, mTail5Wit U v vNameEq.mkRec [uE, u] =
      gEqRecVal boundedHierarchy8 budTail5Wit envTail5Wit U v uE u) ∧
    (mTail5Wit U v witWpCfg.indNm [] =
      let bT := gBoolType boundedHierarchy8 budTail5Wit envTail5Wit U v
      gPropK4Val boundedHierarchy8 budTail5Wit envTail5Wit U v witWpCfg.indNm bT bT bT bT) ∧
    (mTail5Wit U v witWpCfg.ctorNm [] = boundedHierarchy8.empty) ∧
    (∀ uE, mTail5Wit U v witWpCfg.indNm.mkRec [uE] =
      let bT := gBoolType boundedHierarchy8 budTail5Wit envTail5Wit U v
      let b1 := gBoolTrue boundedHierarchy8
      gPropK4RecVal boundedHierarchy8 budTail5Wit envTail5Wit U v witWpCfg.indNm
        bT bT bT bT b1 b1 b1 b1 uE) ∧
    (mTail5Wit U v witEvalNm [] =
      gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witEvalVal) ∧
    (mTail5Wit U v witSolveNm [] =
      gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witSolveVal) ∧
    (mTail5Wit U v witOkNm [] = boundedHierarchy8.empty) := by
  have hNe : ∀ (a b : VName) {ra rb : String},
      vNameRootW a = some ra.toUTF8.toList → vNameRootW b = some rb.toUTF8.toList → ra ≠ rb →
        a ≠ b :=
    fun _ _ {_ _} ha hb hne => vName_ne_of_root_w ha hb hne
  have hBT0 : vNameBoolTrue ≠ vNameBool := fun h => by cases h
  have hEqR : vNameEqRefl ≠ vNameEq := fun h => by cases h
  have hEqRec0 : vNameEq.mkRec ≠ vNameEq := fun h => by cases h
  have hEqRec1 : vNameEq.mkRec ≠ vNameEqRefl := fun h => by
    injection h with _ h2; exact toUTF8_ne_of_str_ne_w (a := "rec") (b := "refl") (by decide) h2
  have hWpC0 : witWpCfg.ctorNm ≠ witWpCfg.indNm := fun h => by cases h
  have hWpR0 : witWpCfg.indNm.mkRec ≠ witWpCfg.indNm := fun h => by cases h
  have hWpR1 : witWpCfg.indNm.mkRec ≠ witWpCfg.ctorNm := fun h => by
    injection h with _ h2; exact toUTF8_ne_of_str_ne_w (a := "rec") (b := "mk") (by decide) h2
  have h7Eq : ∀ c ls, c ≠ witOkNm → c ≠ witSolveNm → c ≠ witEvalNm →
      mTail5Wit U v c ls = mTail5Wit7 U v c ls := fun c ls h1 h2 h3 => by
    simp only [mTail5Wit, mTail5Wit8, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  have h8Eq : ∀ c ls, c ≠ witOkNm → c ≠ witSolveNm → mTail5Wit U v c ls = mTail5Wit8 U v c ls :=
    fun c ls h1 h2 => by simp only [mTail5Wit, ite_eq_right h1, ite_eq_right h2]
  have hEvAg : gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit7 U v) [] witEvalVal =
      gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witEvalVal := by
    refine gEval_congr_hasConst boundedHierarchy8 budTail5Wit envTail5Wit U v
      (p := fun c => c == witOkNm || c == witSolveNm || c == witEvalNm)
      (fun c ls hp => by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp
        exact (h7Eq c ls hp.1.1 hp.1.2 hp.2).symm) ?_
    simp only [witEvalVal, PropK4Cfg.app4, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.hasConst,
      beq_false_of_ne (hNe vNameBool witOkNm rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameBool witSolveNm rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameBool witEvalNm rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameBoolTrue witOkNm rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameBoolTrue witSolveNm rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameBoolTrue witEvalNm rfl rfl (by decide)),
      beq_false_of_ne (hNe witWpCfg.indNm witOkNm rfl rfl (by decide)),
      beq_false_of_ne (hNe witWpCfg.indNm witSolveNm rfl rfl (by decide)),
      beq_false_of_ne (hNe witWpCfg.indNm witEvalNm rfl rfl (by decide)), Bool.or_false]
  have hSvAg : gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit8 U v) [] witSolveVal =
      gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witSolveVal := by
    refine gEval_congr_hasConst boundedHierarchy8 budTail5Wit envTail5Wit U v
      (p := fun c => c == witOkNm || c == witSolveNm)
      (fun c ls hp => by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp
        exact (h8Eq c ls hp.1 hp.2).symm) ?_
    simp only [witSolveVal, witWp3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.hasConst,
      beq_false_of_ne (hNe vNameBool witOkNm rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameBool witSolveNm rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameBoolTrue witOkNm rfl rfl (by decide)),
      beq_false_of_ne (hNe vNameBoolTrue witSolveNm rfl rfl (by decide)),
      beq_false_of_ne (hNe witWpCfg.indNm witOkNm rfl rfl (by decide)),
      beq_false_of_ne (hNe witWpCfg.indNm witSolveNm rfl rfl (by decide)),
      beq_false_of_ne (hNe witEvalNm witOkNm rfl rfl (by decide)),
      beq_false_of_ne (hNe witEvalNm witSolveNm rfl rfl (by decide)), Bool.or_false]
  refine ⟨by
      rw [h7Eq _ _ (hNe vNameBool witOkNm rfl rfl (by decide))
        (hNe vNameBool witSolveNm rfl rfl (by decide))
        (hNe vNameBool witEvalNm rfl rfl (by decide))]
      simp only [mTail5Wit7, ↓reduceIte],
    by
      rw [h7Eq _ _ (hNe vNameBoolTrue witOkNm rfl rfl (by decide))
        (hNe vNameBoolTrue witSolveNm rfl rfl (by decide))
        (hNe vNameBoolTrue witEvalNm rfl rfl (by decide))]
      simp only [mTail5Wit7, ite_eq_right hBT0, ↓reduceIte],
    fun u => by
      rw [h7Eq _ _ (hNe vNameEq witOkNm rfl rfl (by decide))
        (hNe vNameEq witSolveNm rfl rfl (by decide)) (hNe vNameEq witEvalNm rfl rfl (by decide))]
      simp only [mTail5Wit7, ite_eq_right (hNe vNameEq vNameBool rfl rfl (by decide)),
        ite_eq_right (hNe vNameEq vNameBoolTrue rfl rfl (by decide)), ↓reduceIte,
        List.getD, List.getElem?_cons_zero, Option.getD_some],
    fun u => by
      rw [h7Eq _ _ (hNe vNameEqRefl witOkNm rfl rfl (by decide))
        (hNe vNameEqRefl witSolveNm rfl rfl (by
            decide)) (hNe vNameEqRefl witEvalNm rfl rfl (by decide))]
      simp only [mTail5Wit7, ite_eq_right (hNe vNameEqRefl vNameBool rfl rfl (by decide)),
        ite_eq_right (hNe vNameEqRefl vNameBoolTrue rfl rfl (by
            decide)), ite_eq_right hEqR, ↓reduceIte],
    fun uE u => by
      rw [h7Eq _ _ (hNe vNameEq.mkRec witOkNm rfl rfl (by decide))
        (hNe vNameEq.mkRec witSolveNm rfl rfl (by
            decide)) (hNe vNameEq.mkRec witEvalNm rfl rfl (by decide))]
      simp only [mTail5Wit7, ite_eq_right (hNe vNameEq.mkRec vNameBool rfl rfl (by decide)),
        ite_eq_right (hNe vNameEq.mkRec vNameBoolTrue rfl rfl (by decide)),
        ite_eq_right hEqRec0, ite_eq_right hEqRec1, ↓reduceIte,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some],
    by rw [h7Eq _ _ (hNe witWpCfg.indNm witOkNm rfl rfl (by decide))
        (hNe witWpCfg.indNm witSolveNm rfl rfl (by
            decide)) (hNe witWpCfg.indNm witEvalNm rfl rfl (by decide))]
       simp only [mTail5Wit7,
         ite_eq_right (hNe witWpCfg.indNm vNameBool rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.indNm vNameBoolTrue rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.indNm vNameEq rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.indNm vNameEqRefl rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.indNm vNameEq.mkRec rfl rfl (by decide)), ↓reduceIte],
    by rw [h7Eq _ _ (hNe witWpCfg.ctorNm witOkNm rfl rfl (by decide))
        (hNe witWpCfg.ctorNm witSolveNm rfl rfl (by
            decide)) (hNe witWpCfg.ctorNm witEvalNm rfl rfl (by decide))]
       simp only [mTail5Wit7,
         ite_eq_right (hNe witWpCfg.ctorNm vNameBool rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.ctorNm vNameBoolTrue rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.ctorNm vNameEq rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.ctorNm vNameEqRefl rfl rfl (by decide)),
         ite_eq_right (hNe witWpCfg.ctorNm vNameEq.mkRec rfl rfl (by decide)),
         ite_eq_right hWpC0, ↓reduceIte],
    fun uE => by
      rw [h7Eq _ _ (hNe witWpCfg.indNm.mkRec witOkNm rfl rfl (by decide))
        (hNe witWpCfg.indNm.mkRec witSolveNm rfl rfl (by decide))
        (hNe witWpCfg.indNm.mkRec witEvalNm rfl rfl (by decide))]
      simp only [mTail5Wit7,
        ite_eq_right (hNe witWpCfg.indNm.mkRec vNameBool rfl rfl (by decide)),
        ite_eq_right (hNe witWpCfg.indNm.mkRec vNameBoolTrue rfl rfl (by decide)),
        ite_eq_right (hNe witWpCfg.indNm.mkRec vNameEq rfl rfl (by decide)),
        ite_eq_right (hNe witWpCfg.indNm.mkRec vNameEqRefl rfl rfl (by decide)),
        ite_eq_right (hNe witWpCfg.indNm.mkRec vNameEq.mkRec rfl rfl (by decide)),
        ite_eq_right hWpR0, ite_eq_right hWpR1, ↓reduceIte,
        List.getD, List.getElem?_cons_zero, Option.getD_some],
    by
      rw [h8Eq _ _ (hNe witEvalNm witOkNm rfl rfl (by decide))
        (hNe witEvalNm witSolveNm rfl rfl (by decide))]
      simp only [mTail5Wit8, ↓reduceIte, hEvAg],
    by
      simp only [mTail5Wit,
        ite_eq_right (hNe witSolveNm witOkNm rfl rfl (by decide)), ↓reduceIte, hSvAg],
    by simp only [mTail5Wit, ↓reduceIte]⟩

private theorem witWpSem {U : Nat} {v : Nat → Nat} :
    PropK4Sem boundedHierarchy8 budTail5Wit envTail5Wit U v witWpCfg (mTail5Wit U v) := by
  have hcl := envTail5Wit_closed
  obtain ⟨hB, hBT, _, _, _, hWp, hWpC, hWpRec, _, _, _⟩ := envTail5Wit_consts_exact
  obtain ⟨hOkB, hOkBT, _, _, _, hOkWp, hOkWpC, _, _, _, _⟩ := budTail5Wit_okConst_iff
  obtain ⟨hMB, hMBT, _⟩ := mTail5Wit_vals (U := U) (v := v)
  have hBM := (gBoolType_mem_gSortCar boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hB hOkB).2
  have hBSyn : ∀ Δ, decKSet boundedHierarchy8
      (gSyn boundedHierarchy8 (gBoolType boundedHierarchy8 budTail5Wit envTail5Wit U v)) Δ
      (.const vNameBool []) := fun Δ => by
    unfold gBoolType; rw [gSyn_gType]
    exact gBoolSyn_self boundedHierarchy8 budTail5Wit envTail5Wit U v hB hOkB Δ
  have hTM : boundedHierarchy8.mem (gBoolTrue boundedHierarchy8)
      (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v
        (gBoolType boundedHierarchy8 budTail5Wit envTail5Wit U v)) := by
    rw [gEffCar_gBoolType boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hB hOkB,
      mem_gBoolCar_iff]; exact Or.inr (Or.inl rfl)
  have hTRel : ∀ Δ, gEffRel boundedHierarchy8 budTail5Wit envTail5Wit U v
      (gBoolType boundedHierarchy8 budTail5Wit envTail5Wit U v) (gBoolTrue boundedHierarchy8) Δ
      (.const vNameBoolTrue []) := fun Δ =>
    (gEffRel_gBoolTrue_iff boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hB hOkB).mpr
      (.constDF hBT rfl rfl (by simp) (by simp) .nil hOkBT)
  exact {
    wf := witWpCfg_wf, hcI := hWp, hcC := hWpC, hcR := hWpRec, hokI := hOkWp, hokC := hOkWpC
    hT0 := by simp only [witWpCfg, gEval, hMB]; exact hBM
    hT1 := by simp only [witWpCfg, gEval, hMB]; exact hBM
    hT2 := by simp only [witWpCfg, gEval, hMB]; exact hBM
    hT3 := by simp only [witWpCfg, gEval, hMB]; exact hBM
    hSyn0 := fun Δ => by simp only [witWpCfg, gEval, hMB]; exact hBSyn Δ
    hSyn1 := fun Δ => by simp only [witWpCfg, gEval, hMB]; exact hBSyn Δ
    hSyn2 := fun Δ => by simp only [witWpCfg, gEval, hMB]; exact hBSyn Δ
    hSyn3 := fun Δ => by simp only [witWpCfg, gEval, hMB]; exact hBSyn Δ
    hV0 := by simp only [witWpCfg, gEval, hMB, hMBT]; exact hTM
    hV1 := by simp only [witWpCfg, gEval, hMB, hMBT]; exact hTM
    hV2 := by simp only [witWpCfg, gEval, hMB, hMBT]; exact hTM
    hV3 := by simp only [witWpCfg, gEval, hMB, hMBT]; exact hTM
    hR0 := fun Δ => by simp only [witWpCfg, gEval, hMB, hMBT]; exact hTRel Δ
    hR1 := fun Δ => by simp only [witWpCfg, gEval, hMB, hMBT]; exact hTRel Δ
    hR2 := fun Δ => by simp only [witWpCfg, gEval, hMB, hMBT]; exact hTRel Δ
    hR3 := fun Δ => by simp only [witWpCfg, gEval, hMB, hMBT]; exact hTRel Δ
  }

private theorem gEnvModel_tail5Wit_evApp4 (U : Nat) (v : Nat → Nat)
    {x0 x1 x2 x3 : boundedHierarchy8.Val}
    (h0 : boundedHierarchy8.mem x0
      (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v vNameBool [])))
    (h1 : boundedHierarchy8.mem x1
      (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v vNameBool [])))
    (h2 : boundedHierarchy8.mem x2
      (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v vNameBool [])))
    (h3 : boundedHierarchy8.mem x3
      (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v vNameBool []))) :
    gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [x3, x2, x1,
      x0] witWpCfg.app4 =
      gPropK4App boundedHierarchy8 budTail5Wit envTail5Wit U v witWpCfg.indNm
        (mTail5Wit U v vNameBool []) (mTail5Wit U v vNameBool [])
        (mTail5Wit U v vNameBool []) (mTail5Wit U v vNameBool []) x0 x1 x2 x3 := by
  obtain ⟨hMB, _, _, _, _, hMWp, _⟩ := mTail5Wit_vals (U := U) (v := v)
  have hMWp' : mTail5Wit U v witWpCfg.indNm [] = gPropK4Val boundedHierarchy8 budTail5Wit
    envTail5Wit U v
      witWpCfg.indNm (mTail5Wit U v vNameBool []) (mTail5Wit U v vNameBool [])
      (mTail5Wit U v vNameBool []) (mTail5Wit U v vNameBool []) := by
    rw [hMB]; exact hMWp
  simp only [PropK4Cfg.app4, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hMWp', gPropK4Val]
  rw [gApp_gLam boundedHierarchy8 budTail5Wit envTail5Wit U v h0,
    gApp_gLam boundedHierarchy8 budTail5Wit envTail5Wit U v h1,
    gApp_gLam boundedHierarchy8 budTail5Wit envTail5Wit U v h2,
    gApp_gLam boundedHierarchy8 budTail5Wit envTail5Wit U v h3]

private theorem gEnvModel_tail5Wit_step10_call_abs
    {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
    (U : Nat) (v : Nat → Nat) (M : VName → List VLevel → H.Val)
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hB0 : InBound (VLevel.eval v .zero)) (hB1 : InBound (VLevel.eval v (.succ .zero)))
    (hT : H.mem (M vNameBool []) (gSortCar H bud env U v (.succ .zero)))
    (hV : H.mem (M vNameBoolTrue []) (gEffCar H bud env U v (M vNameBool [])))
    (hR : ∀ Δ, gEffRel H bud env U v (M vNameBool []) (M vNameBoolTrue []) Δ (.const vNameBoolTrue
      []))
    (hAppMAll : ∀ x0 x1 x2 x3,
      H.mem x0 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem x1 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem x2 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem x3 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem (gEval H bud env U v M [x3, x2, x1, x0] witWpCfg.app4) (gSortCar H bud env U v .zero))
    (hCtorM : H.mem (M witWpCfg.ctorNm [])
      (gEffCar H bud env U v
        (gEval H bud env U v M
          [M vNameBoolTrue [], M vNameBoolTrue [], M vNameBoolTrue [], M vNameBoolTrue []]
          witWpCfg.app4)))
    (hCtorR : ∀ Δ, gEffRel H bud env U v
      (gEval H bud env U v M
        [M vNameBoolTrue [], M vNameBoolTrue [], M vNameBoolTrue [], M vNameBoolTrue []]
        witWpCfg.app4)
      (M witWpCfg.ctorNm []) Δ (.const witWpCfg.ctorNm []))
    (hEvM : H.mem (M witEvalNm []) (gEffCar H bud env U v (gEval H bud env U v M [] witEvalTy)))
    (hEvR : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] witEvalTy)
      (M witEvalNm []) Δ (.const witEvalNm [])) :
    let callE := VExpr.apps (.const witEvalNm []) [.const vNameBoolTrue [], .const vNameBoolTrue [],
      .const vNameBoolTrue [], .const vNameBoolTrue [], .const witWpCfg.ctorNm []]
    H.mem (gEval H bud env U v M [] callE) (gEffCar H bud env U v (M vNameBool [])) ∧
    (∀ Δ, gEffRel H bud env U v (M vNameBool []) (gEval H bud env U v M [] callE) Δ callE) := by
  let u1 := VLevel.imax .zero (.succ .zero); let u2 := VLevel.imax (.succ .zero) u1
  let u3 := VLevel.imax (.succ .zero) u2; let u4 := VLevel.imax (.succ .zero) u3
  have hBu1 := inBound_imax H hB0 hB1; have hBu2 := inBound_imax H hB1 hBu1
  have hBu3 := inBound_imax H hB1 hBu2; have hBu4 := inBound_imax H hB1 hBu3
  have hFP5 : ∀ x0 x1 x2 x3,
      H.mem x0 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem x1 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem x2 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem x3 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem (gEval H bud env U v M [x3, x2, x1, x0] (.forallE witWpCfg.app4 (.const vNameBool [])))
        (gSortCar H bud env U v u1) := fun x0 x1 x2 x3 h0 h1 h2 h3 =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .zero) (w := .succ .zero)
      trivial trivial hB0 hB1 (hAppMAll x0 x1 x2 x3 h0 h1 h2 h3) (fun _ _ => hT)).2
  have hFP4 : ∀ x0 x1 x2,
      H.mem x0 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem x1 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem x2 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem (gEval H bud env U v M [x2, x1, x0]
        (.forallE (.const vNameBool []) (.forallE witWpCfg.app4 (.const vNameBool []))))
        (gSortCar H bud env U v u2) := fun x0 x1 x2 h0 h1 h2 =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := u1)
      trivial ⟨trivial, trivial⟩ hB1 hBu1 hT (fun x3 h3 => hFP5 x0 x1 x2 x3 h0 h1 h2 h3)).2
  have hFP3 : ∀ x0 x1,
      H.mem x0 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem x1 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem (gEval H bud env U v M [x1, x0]
        (.forallE (.const vNameBool []) (.forallE (.const vNameBool [])
          (.forallE witWpCfg.app4 (.const vNameBool [])))))
        (gSortCar H bud env U v u3) := fun x0 x1 h0 h1 =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := u2)
      trivial ⟨trivial, ⟨trivial, trivial⟩⟩ hB1 hBu2 hT (fun x2 h2 => hFP4 x0 x1 x2 h0 h1 h2)).2
  have hFP2 : ∀ x0,
      H.mem x0 (gEffCar H bud env U v (M vNameBool [])) →
      H.mem (gEval H bud env U v M [x0]
        (.forallE (.const vNameBool []) (.forallE (.const vNameBool [])
          (.forallE (.const vNameBool []) (.forallE witWpCfg.app4 (.const vNameBool []))))))
        (gSortCar H bud env U v u4) := fun x0 h0 =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := u3)
      trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ hB1 hBu3 hT (fun x1 h1 =>
        hFP3 x0 x1 h0 h1)).2
  have m1 := gApp_mem_gPi H bud env U v hcl hvPos
    (u := .succ .zero) (w := u4) trivial ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
    hB1 hBu4 hT hFP2 hEvM hV
  have m2 := gApp_mem_gPi H bud env U v hcl hvPos
    (u := .succ .zero) (w := u3) trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
    hB1 hBu3 hT (fun x1 h1 => hFP3 _ x1 hV h1) m1 hV
  have m3 := gApp_mem_gPi H bud env U v hcl hvPos
    (u := .succ .zero) (w := u2) trivial ⟨trivial, ⟨trivial, trivial⟩⟩
    hB1 hBu2 hT (fun x2 h2 => hFP4 _ _ x2 hV hV h2) m2 hV
  have m4 := gApp_mem_gPi H bud env U v hcl hvPos
    (u := .succ .zero) (w := u1) trivial ⟨trivial, trivial⟩
    hB1 hBu1 hT (fun x3 h3 => hFP5 _ _ _ x3 hV hV hV h3) m3 hV
  have hAppM := hAppMAll _ _ _ _ hV hV hV hV
  have m5 := gApp_mem_gPi H bud env U v hcl hvPos
    (u := .zero) (w := .succ .zero) trivial trivial hB0 hB1 hAppM (fun _ _ => hT) m4 hCtorM
  refine ⟨m5, fun Δ => ?_⟩
  have e1 := gEffRel_gPi_elim H bud env U v hcl hvPos
    (u := .succ .zero) (w := u4) trivial ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
    hB1 hBu4 hT hFP2 hEvM hV (hEvR Δ) (hR Δ)
  have e2 := gEffRel_gPi_elim H bud env U v hcl hvPos
    (u := .succ .zero) (w := u3) trivial ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
    hB1 hBu3 hT (fun x1 h1 => hFP3 _ x1 hV h1) m1 hV e1 (hR Δ)
  have e3 := gEffRel_gPi_elim H bud env U v hcl hvPos
    (u := .succ .zero) (w := u2) trivial ⟨trivial, ⟨trivial, trivial⟩⟩
    hB1 hBu2 hT (fun x2 h2 => hFP4 _ _ x2 hV hV h2) m2 hV e2 (hR Δ)
  have e4 := gEffRel_gPi_elim H bud env U v hcl hvPos
    (u := .succ .zero) (w := u1) trivial ⟨trivial, trivial⟩
    hB1 hBu1 hT (fun x3 h3 => hFP5 _ _ _ x3 hV hV hV h3) m3 hV e3 (hR Δ)
  exact gEffRel_gPi_elim H bud env U v hcl hvPos
    (u := .zero) (w := .succ .zero) trivial trivial hB0 hB1 hAppM (fun _ _ =>
      hT) m4 hCtorM e4 (hCtorR Δ)

private theorem gEnvModel_tail5Wit_step10 (U : Nat) (v : Nat → Nat)
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hEvM : boundedHierarchy8.mem (mTail5Wit U v witEvalNm [])
      (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witEvalTy)))
    (hEvR : ∀ Δ, gEffRel boundedHierarchy8 budTail5Wit envTail5Wit U v
      (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witEvalTy)
      (mTail5Wit U v witEvalNm []) Δ (.const witEvalNm [])) :
    (∃ l, l.WF U ∧ InBound8 (l.eval v) ∧
      boundedHierarchy8.mem (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) []
        (witOkTy.instL [])) (gSortCar boundedHierarchy8 budTail5Wit envTail5Wit U v l)) ∧
    GTypeSem boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (witOkTy.instL []) ∧
    boundedHierarchy8.mem (mTail5Wit U v witOkNm [])
      (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (witOkTy.instL
          []))) ∧
    (∀ Δ, gSpineSyn boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) []
      (witOkTy.instL []) Δ []) ∧
    (∀ Δ, gEffRel boundedHierarchy8 budTail5Wit envTail5Wit U v
      (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (witOkTy.instL []))
      (mTail5Wit U v witOkNm []) Δ (.const witOkNm [])) := by
  have hcl := envTail5Wit_closed
  obtain ⟨_, _, hEq, _, _, _, _, _, _, _, hOk⟩ := envTail5Wit_consts_exact
  obtain ⟨_, _, hOkEq, _, _, _, _, _, _, _, hOkOk⟩ := budTail5Wit_okConst_iff
  obtain ⟨_, _, hMEq, _, _, _, hMWpC, _, _, _, hMOk⟩ := mTail5Wit_vals (U := U) (v := v)
  have hWpSem := witWpSem (U := U) (v := v)
  have hB0 : InBound8 (VLevel.eval v .zero) := by show 0 ≤ 8; omega
  have hB1 : InBound8 (VLevel.eval v (.succ .zero)) := by show 1 ≤ 8; omega
  have hT : boundedHierarchy8.mem (mTail5Wit U v vNameBool [])
      (gSortCar boundedHierarchy8 budTail5Wit envTail5Wit U v (.succ .zero)) := by
    simpa [witWpCfg, gEval] using hWpSem.hT3
  have hSyn : ∀ Δ, gSpineSyn boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) []
      (.const vNameBool []) Δ [] := fun Δ => by
    simp only [gSpineSyn, gEval, vExprInstSub]
    simpa [witWpCfg, gEval] using hWpSem.hSyn3 Δ
  have hV : boundedHierarchy8.mem (mTail5Wit U v vNameBoolTrue [])
      (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v vNameBool [])) := by
    simpa [witWpCfg, gEval] using hWpSem.hV3
  have hR : ∀ Δ, gEffRel boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v vNameBool [])
      (mTail5Wit U v vNameBoolTrue []) Δ (.const vNameBoolTrue []) :=
    fun Δ => by simpa [witWpCfg, gEval] using hWpSem.hR3 Δ
  have hApp4V := gEnvModel_tail5Wit_evApp4 U v hV hV hV hV
  have hAppMAll : ∀ x0 x1 x2 x3,
      boundedHierarchy8.mem x0 (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v
        (mTail5Wit U v vNameBool [])) →
      boundedHierarchy8.mem x1 (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v
        (mTail5Wit U v vNameBool [])) →
      boundedHierarchy8.mem x2 (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v
        (mTail5Wit U v vNameBool [])) →
      boundedHierarchy8.mem x3 (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v
        (mTail5Wit U v vNameBool [])) →
      boundedHierarchy8.mem (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v)
        [x3, x2, x1, x0] witWpCfg.app4) (gSortCar boundedHierarchy8 budTail5Wit envTail5Wit U v
          .zero) :=
    fun x0 x1 x2 x3 h0 h1 h2 h3 => by
      rw [gEnvModel_tail5Wit_evApp4 U v h0 h1 h2 h3]
      have hm := (gPropK4App_mem_gSortCar boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hWpSem
        (by simpa [witWpCfg, gEval] using h0) (by simpa [witWpCfg, gEval] using h1)
        (by simpa [witWpCfg, gEval] using h2) (by simpa [witWpCfg, gEval] using h3)).2.2
      simpa [witWpCfg, gEval] using hm
  have hCtorM : boundedHierarchy8.mem (mTail5Wit U v witWpCfg.ctorNm [])
      (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v)
          [mTail5Wit U v vNameBoolTrue [], mTail5Wit U v vNameBoolTrue [],
           mTail5Wit U v vNameBoolTrue [], mTail5Wit U v vNameBoolTrue []] witWpCfg.app4)) := by
    have hCar := gEffCar_gPropK4App boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hWpSem
      hWpSem.hV0 hWpSem.hV1 hWpSem.hV2 hWpSem.hV3
    rw [hMWpC, hApp4V]; simp only [witWpCfg, gEval] at hCar ⊢
    rw [hCar, boundedHierarchy8.mem_singleton]
  have hCtorR : ∀ Δ, gEffRel boundedHierarchy8 budTail5Wit envTail5Wit U v
      (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v)
        [mTail5Wit U v vNameBoolTrue [], mTail5Wit U v vNameBoolTrue [],
         mTail5Wit U v vNameBoolTrue [], mTail5Wit U v vNameBoolTrue []] witWpCfg.app4)
      (mTail5Wit U v witWpCfg.ctorNm []) Δ (.const witWpCfg.ctorNm []) := fun Δ => by
    have hCR := gPropK4Ctor_rel_self boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hWpSem Δ
    rw [hMWpC, hApp4V]; simp only [witWpCfg, gEval] at hCR ⊢; exact hCR
  obtain ⟨m5, hCallR⟩ := gEnvModel_tail5Wit_step10_call_abs boundedHierarchy8 budTail5Wit
    envTail5Wit
    U v (mTail5Wit U v) hcl hvPos hB0 hB1 hT hV hR hAppMAll hCtorM hCtorR hEvM hEvR
  rw [hMOk]
  exact gEqPropThm0_const_spec boundedHierarchy8 budTail5Wit envTail5Wit U v (M := mTail5Wit U v)
    hcl hEq ((hOkEq 1).mpr (by omega)) (hMEq (.succ .zero)) hOk hOkOk (by show 2 ≤ 8; omega)
    hT hSyn m5 hV hCallR hR

private theorem envTail5Wit_const_cases {c : VName} {ci : VConstant}
    (hc : envTail5Wit.constants c = some ci) :
    c = witOkNm ∨ c = witSolveNm ∨ c = witEvalNm ∨ c = witWpCfg.indNm.mkRec ∨
    c = witWpCfg.ctorNm ∨ c = witWpCfg.indNm ∨ c = vNameEq.mkRec ∨ c = vNameEqRefl ∨
    c = vNameEq ∨ c = vNameBoolTrue ∨ c = vNameBool := by
  rw [envTail5Wit_consts_eq] at hc
  by_cases h1 : c = witOkNm; · exact Or.inl h1
  by_cases h2 : c = witSolveNm; · exact Or.inr (Or.inl h2)
  by_cases h3 : c = witEvalNm; · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : c = witWpCfg.indNm.mkRec; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  by_cases h5 : c = witWpCfg.ctorNm; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  by_cases h6 : c = witWpCfg.indNm; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  by_cases h7 : c = vNameEq.mkRec; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl h7))))))
  by_cases h8 : c = vNameEqRefl; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl h8)))))))
  by_cases h9 : c = vNameEq; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl h9))))))))
  by_cases h10 : c = vNameBoolTrue; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl h10)))))))))
  by_cases h11 : c = vNameBool; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr h11)))))))))
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at hc

private theorem gEnvModel_tail5Wit_const_congr (U : Nat) (v : Nat → Nat) :
    ∀ {c ci ls1 ls2}, envTail5Wit.constants c = some ci →
      ls1.length = ci.uvars → ls2.length = ci.uvars →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 → budTail5Wit.okConst c (ls1.map (VLevel.eval v)) →
      mTail5Wit U v c ls1 = mTail5Wit U v c ls2 := by
  obtain ⟨hB, hBT, hEq, hEqR, hEqRec, hWp, hWpC, hWpRec, hEv, hBv, hOk⟩ := envTail5Wit_consts_exact
  obtain ⟨_, _, hOkEq, _, hOkEqRec, _, _, hOkWpRec, _, _, _⟩ := budTail5Wit_okConst_iff
  obtain ⟨hMB, hMBT, hMEq, hMEqR, hMEqRec, _, _, hMWpRec, _, _, _⟩ := mTail5Wit_vals (U := U) (v :=
    v)
  have hMWpRec' : ∀ uE, mTail5Wit U v witWpCfg.indNm.mkRec [uE] =
      gPropK4RecVal boundedHierarchy8 budTail5Wit envTail5Wit U v witWpCfg.indNm
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty0)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty1)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty2)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty3)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.e0)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.e1)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.e2)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.e3) uE :=
    fun uE => by simp only [witWpCfg, gEval, hMB, hMBT]; exact hMWpRec uE
  intro c ci ls1 ls2 hc hl1 hl2 hw1 hw2 hleq hok
  rcases envTail5Wit_const_cases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl
  · rw [hOk] at hc; injection hc with h; subst h
    rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
  · rw [hBv] at hc; injection hc with h; subst h
    rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
  · rw [hEv] at hc; injection hc with h; subst h
    rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
  · rw [hWpRec] at hc; injection hc with h; subst h
    rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at hl1
    rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at hl2
    cases hleq with | cons heq _ =>
    have hu7 : u1.eval v ≤ 7 := (hOkWpRec (u1.eval v)).mp (by simpa using hok)
    rw [hMWpRec' u1, hMWpRec' u2]
    exact gPropK4RecVal_congr_lvl boundedHierarchy8 budTail5Wit envTail5Wit U v _ _ _ _ _ _ _ _ _
      (hw1 u1 (by simp)) (hw2 u2 (by simp)) heq (by show u1.eval v ≤ 8; omega)
  · rw [hWpC] at hc; injection hc with h; subst h
    rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
  · rw [hWp] at hc; injection hc with h; subst h
    rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
  · rw [hEqRec] at hc; injection hc with h; subst h
    rcases ls1 with _ | ⟨uE1, _ | ⟨u1, _ | _⟩⟩ <;> simp at hl1
    rcases ls2 with _ | ⟨uE2, _ | ⟨u2, _ | _⟩⟩ <;> simp at hl2
    cases hleq with | cons heE h2 => cases h2 with | cons heu _ =>
    obtain ⟨hu5, huE7⟩ := (hOkEqRec (uE1.eval v) (u1.eval v)).mp (by simpa using hok)
    rw [hMEqRec uE1 u1, hMEqRec uE2 u2]
    exact gEqRecVal_congr_lvl boundedHierarchy8 budTail5Wit envTail5Wit U v
      (hw1 uE1 (by simp)) (hw2 uE2 (by simp)) heE (by show uE1.eval v ≤ 8; omega)
      (hw1 u1 (by simp)) (hw2 u2 (by simp)) heu (by show u1.eval v ≤ 8; omega)
  · rw [hEqR] at hc; injection hc with h; subst h
    rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at hl1
    rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at hl2
    rw [hMEqR u1, hMEqR u2]
  · rw [hEq] at hc; injection hc with h; subst h
    rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at hl1
    rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at hl2
    cases hleq with | cons heq _ =>
    have hu5 : u1.eval v ≤ 5 := (hOkEq (u1.eval v)).mp (by simpa using hok)
    rw [hMEq u1, hMEq u2]
    exact gEqVal_congr_lvl boundedHierarchy8 budTail5Wit envTail5Wit U v
      (hw1 u1 (by simp)) (hw2 u2 (by simp)) heq (by show u1.eval v ≤ 8; omega)
  · rw [hBT] at hc; injection hc with h; subst h
    rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
  · rw [hB] at hc; injection hc with h; subst h
    rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]

private abbrev GDefEqOkTail5Wit (U : Nat) (v : Nat → Nat) (df : VDefEq) (ls : List VLevel) : Prop :=
  gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (df.lhs.instL ls) =
    gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (df.rhs.instL ls) ∧
  (∃ u, u.WF U ∧ InBound8 (u.eval v) ∧
    boundedHierarchy8.mem
      (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (df.type.instL ls))
      (gSortCar boundedHierarchy8 budTail5Wit envTail5Wit U v u)) ∧
  GTypeSem boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (df.type.instL ls) ∧
  boundedHierarchy8.mem
    (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (df.lhs.instL ls))
    (gEffCar boundedHierarchy8 budTail5Wit envTail5Wit U v
      (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (df.type.instL ls))) ∧
  (∀ l, l.WF U → InBound8 (l.eval v) →
    boundedHierarchy8.mem
      (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (df.lhs.instL ls))
      (gSortCar boundedHierarchy8 budTail5Wit envTail5Wit U v l) →
    GTypeSem boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (df.lhs.instL ls) ∧
    GTypeSem boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (df.rhs.instL ls)) ∧
  (∀ A B, df.lhs.instL ls = .forallE A B →
    ∀ Δ, gSpineSyn boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) []
      (df.lhs.instL ls) Δ []) ∧
  (∀ A B, df.rhs.instL ls = .forallE A B →
    ∀ Δ, gSpineSyn boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) []
      (df.rhs.instL ls) Δ []) ∧
  (∀ Δ, gSpineSyn boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) []
    (df.type.instL ls) Δ []) ∧
  (∀ Δ, gEffRel boundedHierarchy8 budTail5Wit envTail5Wit U v
    (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (df.type.instL ls))
    (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (df.lhs.instL ls))
    Δ (df.lhs.instL ls)) ∧
  (∀ Δ, gEffRel boundedHierarchy8 budTail5Wit envTail5Wit U v
    (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (df.type.instL ls))
    (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] (df.rhs.instL ls))
    Δ (df.rhs.instL ls))

private theorem gEnvModel_tail5Wit_defeq_ok (U : Nat) (v : Nat → Nat) (hvPos : ∀ i < U, 1 ≤ v i)
    (hStep8Df : GDefEqOkTail5Wit U v witEvalDf [])
    (hStep9Df : GDefEqOkTail5Wit U v witSolveDf []) :
    ∀ {df ls}, envTail5Wit.defeqs df → ls.length = df.uvars →
      (∀ l ∈ ls, l.WF U) → budTail5Wit.okDefEq df (ls.map (VLevel.eval v)) →
      GDefEqOkTail5Wit U v df ls := by
  have hcl := envTail5Wit_closed
  obtain ⟨hB, hBT, hEq, hEqR, hEqRec, _, _, _, _, _, _⟩ := envTail5Wit_consts_exact
  obtain ⟨hOkB, hOkBT, hOkEq, hOkEqR, hOkEqRec, _, _, hOkWpRec, _, _, _⟩ := budTail5Wit_okConst_iff
  obtain ⟨hDfEqI, hDfEqK, hDfWpI, hDfWpK, _, _⟩ := budTail5Wit_okDefEq_iff
  obtain ⟨hMB, hMBT, hMEq, hMEqR, hMEqRec, hMWp, hMWpC, hMWpRec, _, _, _⟩ := mTail5Wit_vals (U :=
    U) (v := v)
  have hWpSem := witWpSem (U := U) (v := v)
  have hMWp' : mTail5Wit U v witWpCfg.indNm [] = gPropK4Val boundedHierarchy8 budTail5Wit
    envTail5Wit U v
      witWpCfg.indNm (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v)
        [] witWpCfg.ty0)
      (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty1)
      (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty2)
      (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty3) := by
    simp only [witWpCfg, gEval, hMB]; exact hMWp
  have hMWpRec' : ∀ uE, mTail5Wit U v witWpCfg.indNm.mkRec [uE] =
      gPropK4RecVal boundedHierarchy8 budTail5Wit envTail5Wit U v witWpCfg.indNm
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty0)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty1)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty2)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty3)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.e0)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.e1)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.e2)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.e3) uE :=
    fun uE => by simp only [witWpCfg, gEval, hMB, hMBT]; exact hMWpRec uE
  have hBoolT : ∀ Γ, HasTypeB InBound8 budTail5Wit envTail5Wit U v Γ (.const vNameBool []) (.sort
    (.succ .zero)) :=
    fun _ => .constDF hB rfl rfl (by simp) (by simp) .nil hOkB
  have hTrueT : ∀ Γ, HasTypeB InBound8 budTail5Wit envTail5Wit U v Γ (.const vNameBoolTrue [])
    (.const vNameBool []) :=
    fun _ => .constDF hBT rfl rfl (by simp) (by simp) .nil hOkBT
  intro df ls hd hlen hwf hok
  have hd' := hd; rw [envTail5Wit_defeqs_iff] at hd'
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.eq_nil_of_length_eq_zero hlen]; exact hStep9Df
  · rw [List.eq_nil_of_length_eq_zero hlen]; exact hStep8Df
  · rcases ls with _ | ⟨uE, _ | _⟩ <;> simp [PropK4Cfg.iotaDf] at hlen
    have hu7 : uE.eval v ≤ 7 := (hDfWpI (uE.eval v)).mp (by simpa using hok)
    exact gPropK4_iota_defeq_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos hWpSem
      hd hMWp' hMWpC (hwf uE (by simp)) (by show uE.eval v + 1 ≤ 8; omega)
      ((hOkWpRec (uE.eval v)).mpr hu7) (by simpa using hok) (hMWpRec' uE)
      hBoolT hBoolT hBoolT hBoolT hTrueT hTrueT hTrueT hTrueT
  · rcases ls with _ | ⟨uE, _ | _⟩ <;> simp [PropK4Cfg.kDf] at hlen
    have hu7 : uE.eval v ≤ 7 := (hDfWpK (uE.eval v)).mp (by simpa using hok)
    exact gPropK4_k_defeq_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos hWpSem
      hd hMWp' hMWpC (hwf uE (by simp)) (by show uE.eval v + 1 ≤ 8; omega)
      ((hOkWpRec (uE.eval v)).mpr hu7) (by simpa using hok) (hMWpRec' uE)
      hBoolT hBoolT hBoolT hBoolT hTrueT hTrueT hTrueT hTrueT
  · rcases ls with _ | ⟨uE, _ | ⟨u, _ | _⟩⟩ <;> simp [eqIotaDfG] at hlen
    obtain ⟨hu5, huE7⟩ := (hDfEqI (uE.eval v) (u.eval v)).mp (by simpa using hok)
    exact gEq_iota_defeq_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos
      hEq hEqR hEqRec hd (hwf uE (by simp)) (hwf u (by simp))
      (by show uE.eval v + 1 ≤ 8; omega) (by show u.eval v + 1 ≤ 8; omega)
      ((hOkEq (u.eval v)).mpr hu5) ((hOkEqR (u.eval v)).mpr hu5)
      ((hOkEqRec (uE.eval v) (u.eval v)).mpr ⟨hu5, huE7⟩) (by simpa using hok)
      (hMEq u) (hMEqR u) (hMEqRec uE u)
  · rcases ls with _ | ⟨uE, _ | ⟨u, _ | _⟩⟩ <;> simp [eqKDfG] at hlen
    obtain ⟨hu5, huE7⟩ := (hDfEqK (uE.eval v) (u.eval v)).mp (by simpa using hok)
    exact gEq_k_defeq_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos
      hEq hEqR hEqRec hd (hwf uE (by simp)) (hwf u (by simp))
      (by show uE.eval v + 1 ≤ 8; omega) (by show u.eval v + 1 ≤ 8; omega)
      ((hOkEq (u.eval v)).mpr hu5) ((hOkEqR (u.eval v)).mpr hu5)
      ((hOkEqRec (uE.eval v) (u.eval v)).mpr ⟨hu5, huE7⟩) (by simpa using hok)
      (hMEq u) (hMEqR u) (hMEqRec uE u)

/-- Complete 5-step `GEnvModel boundedHierarchy8 budTail5Wit envTail5Wit` exercising ALL 5 tail
combinators (`Eq`, `PropK4`, `gConstLam5_spec`, `gApplyLam4_spec`, `gEqPropThm0_const_spec`)! -/
theorem gEnvModel_tail5Wit (U : Nat) (v : Nat → Nat) (hvPos : ∀ i < U, 1 ≤ v i) :
    GEnvModel boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) := by
  have hcl := envTail5Wit_closed
  obtain ⟨hB, hBT, hEq, hEqR, hEqRec, hWp, hWpC, hWpRec, hEv, hBv, hOk⟩ := envTail5Wit_consts_exact
  obtain ⟨hOkB, hOkBT, hOkEq, hOkEqR, hOkEqRec, _, _, hOkWpRec, hOkEv, _, hOkOk⟩ :=
    budTail5Wit_okConst_iff
  obtain ⟨hDfEqI, hDfEqK, hDfWpI, hDfWpK, hDfEv, hDfBv⟩ := budTail5Wit_okDefEq_iff
  obtain ⟨hMB, hMBT, hMEq, hMEqR, hMEqRec, hMWp, hMWpC, hMWpRec, hMEv, hMBv, hMOk⟩ :=
    mTail5Wit_vals (U := U) (v := v)
  have hWpSem := witWpSem (U := U) (v := v)
  have hB0 : InBound8 (VLevel.eval v .zero) := by show 0 ≤ 8; omega
  have hB1 : InBound8 (VLevel.eval v (.succ .zero)) := by show 1 ≤ 8; omega
  have hB2 : InBound8 (VLevel.eval v (.succ (.succ .zero))) := by show 2 ≤ 8; omega
  have hMWp' : mTail5Wit U v witWpCfg.indNm [] = gPropK4Val boundedHierarchy8 budTail5Wit
    envTail5Wit U v
      witWpCfg.indNm (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v)
        [] witWpCfg.ty0)
      (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty1)
      (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty2)
      (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty3) := by
    simp only [witWpCfg, gEval, hMB]; exact hMWp
  have hMWpRec' : ∀ uE, mTail5Wit U v witWpCfg.indNm.mkRec [uE] =
      gPropK4RecVal boundedHierarchy8 budTail5Wit envTail5Wit U v witWpCfg.indNm
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty0)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty1)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty2)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.ty3)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.e0)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.e1)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.e2)
        (gEval boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) [] witWpCfg.e3) uE :=
    fun uE => by simp only [witWpCfg, gEval, hMB, hMBT]; exact hMWpRec uE
  have hGT3 : ∀ ρ, GTypeSem boundedHierarchy8 budTail5Wit envTail5Wit U v
    (mTail5Wit U v) ρ witWpCfg.ty3 :=
    fun _ => ⟨.succ .zero, trivial, hB1, hWpSem.hT3⟩
  have hSp3 : ∀ ρ Δ σ, gSpineSyn boundedHierarchy8 budTail5Wit envTail5Wit U v (mTail5Wit U v) ρ
      witWpCfg.ty3 Δ σ := fun _ Δ _ => hWpSem.hSyn3 Δ
  have hBoolT : ∀ Γ, HasTypeB InBound8 budTail5Wit envTail5Wit U v Γ (.const vNameBool []) (.sort
    (.succ .zero)) :=
    fun _ => .constDF hB rfl rfl (by simp) (by simp) .nil hOkB
  have hTrueT : ∀ Γ, HasTypeB InBound8 budTail5Wit envTail5Wit U v Γ (.const vNameBoolTrue [])
    (.const vNameBool []) :=
    fun _ => .constDF hBT rfl rfl (by simp) (by simp) .nil hOkBT
  obtain ⟨hw8, hB8, hTyM8, hTyGT8, hValM8, hSp8, hRel8⟩ :=
    gConstLam5_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos hWpSem hMWp'
      (retExpr := .const vNameBoolTrue []) witWpCfg_wf.e0.2 hWpSem.hV3 hWpSem.hR3
      hBoolT hBoolT hBoolT hBoolT hTrueT hGT3 hSp3
  have hStep8 := gDefn0_const_defeq_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos
    hEv ((envTail5Wit_defeqs_iff _).mpr (Or.inr (Or.inl rfl))) hDfEv hMEv
    hw8 hB8 hTyM8 hTyGT8 hValM8 hSp8 hRel8 ⟨_, _, rfl⟩ (fun _ _ h => by cases h)
  obtain ⟨hw9, hB9, hTyM9, hTyGT9, hValM9, hSp9, hRel9⟩ :=
    gApplyLam4_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos hWpSem hMWp'
      (fNm := witEvalNm) hEv hOkEv hStep8.1.2.2.1 (fun Δ => hStep8.1.2.2.2.2 Δ)
      hBoolT hBoolT hBoolT hTrueT hGT3 hSp3
  have hStep9 := gDefn0_const_defeq_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos
    hBv ((envTail5Wit_defeqs_iff _).mpr (Or.inl rfl)) hDfBv hMBv
    hw9 hB9 hTyM9 hTyGT9 hValM9 hSp9 hRel9 ⟨_, _, rfl⟩ (fun _ _ h => by cases h)
  have hStep10 := gEnvModel_tail5Wit_step10 U v hvPos hStep8.1.2.2.1 (fun Δ => hStep8.1.2.2.2.2 Δ)
  refine {
    const_congr := fun hc hl1 hl2 hw1 hw2 hleq hok =>
      gEnvModel_tail5Wit_const_congr U v hc hl1 hl2 hw1 hw2 hleq hok
    const_ok := ?const_ok
    defeq_ok := fun hd hlen hwf hok =>
      gEnvModel_tail5Wit_defeq_ok U v hvPos hStep8.2 hStep9.2 hd hlen hwf hok
  }
  case const_ok =>
    intro c ci ls hc hlen hwf hok
    rcases envTail5Wit_const_cases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl
    · rw [hOk] at hc; injection hc with h; subst h; rw [List.eq_nil_of_length_eq_zero hlen]; exact
        hStep10
    · rw [hBv] at hc; injection hc with h; subst h; rw [List.eq_nil_of_length_eq_zero hlen]; exact
        hStep9.1
    · rw [hEv] at hc; injection hc with h; subst h; rw [List.eq_nil_of_length_eq_zero hlen]; exact
        hStep8.1
    · rw [hWpRec] at hc; injection hc with h; subst h
      rcases ls with _ | ⟨uE, _ | _⟩ <;> simp at hlen
      have hu7 : uE.eval v ≤ 7 := (hOkWpRec (uE.eval v)).mp (by simpa using hok)
      rw [hMWpRec' uE]
      exact gPropK4Rec_const_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos hWpSem
        ((envTail5Wit_defeqs_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hMWp' hMWpC
        (hwf uE (by simp)) (by show uE.eval v + 1 ≤ 8; omega) (by simpa using hok)
        ((hDfWpK (uE.eval v)).mpr hu7) hBoolT hBoolT hBoolT hBoolT hTrueT hTrueT hTrueT hTrueT
    · rw [hWpC] at hc; injection hc with h; subst h
      rw [List.eq_nil_of_length_eq_zero hlen, hMWpC]
      exact (vExpr_instL_wf00 (hcl.1 _ _ hWpC).1 []) ▸
        gPropK4Ctor_const_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hWpSem hMWp'
    · rw [hWp] at hc; injection hc with h; subst h
      rw [List.eq_nil_of_length_eq_zero hlen, hMWp']
      exact gPropK4_const_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos hWpSem
    · rw [hEqRec] at hc; injection hc with h; subst h
      rcases ls with _ | ⟨uE, _ | ⟨u, _ | _⟩⟩ <;> simp at hlen
      obtain ⟨hu5, huE7⟩ := (hOkEqRec (uE.eval v) (u.eval v)).mp (by simpa using hok)
      rw [hMEqRec uE u]
      exact gEqRec_const_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos hEq hEqR
        hEqRec
        ((envTail5Wit_defeqs_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        (hwf uE (by simp)) (hwf u (by simp)) (by show uE.eval v + 1 ≤ 8; omega)
        (by show u.eval v + 1 ≤ 8; omega) ((hOkEq (u.eval v)).mpr hu5) ((hOkEqR (u.eval v)).mpr hu5)
        (by simpa using hok) ((hDfEqK (uE.eval v) (u.eval v)).mpr ⟨hu5, huE7⟩)
        (fun kE k hk => ⟨(hOkEq k).mpr ((hOkEqRec kE k).mp hk).1,
          (hOkEqR k).mpr ((hOkEqRec kE k).mp hk).1⟩) (hMEq u) (hMEqR u)
    · rw [hEqR] at hc; injection hc with h; subst h
      rcases ls with _ | ⟨u, _ | _⟩ <;> simp at hlen
      have hu5 : u.eval v ≤ 5 := (hOkEqR (u.eval v)).mp (by simpa using hok)
      rw [hMEqR u]
      exact gEqRefl_const_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos hEq hEqR
        (hwf u (by simp)) (by show u.eval v + 1 ≤ 8; omega) ((hOkEq (u.eval v)).mpr hu5)
        (by simpa using hok) (hMEq u)
    · rw [hEq] at hc; injection hc with h; subst h
      rcases ls with _ | ⟨u, _ | _⟩ <;> simp at hlen
      have hu5 : u.eval v ≤ 5 := (hOkEq (u.eval v)).mp (by simpa using hok)
      rw [hMEq u]
      exact gEq_const_spec boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos hEq
        (hwf u (by simp)) (by show u.eval v + 1 ≤ 8; omega) (by simpa using hok)
    · rw [hBT] at hc; injection hc with h; subst h
      rw [List.eq_nil_of_length_eq_zero hlen]
      exact ⟨⟨.succ .zero, trivial, hB1, hWpSem.hT0⟩, ⟨.succ .zero, trivial, hB1, hWpSem.hT0⟩,
        hWpSem.hV0, fun Δ => hWpSem.hSyn0 Δ, fun Δ => hWpSem.hR0 Δ⟩
    · rw [hB] at hc; injection hc with h; subst h
      rw [List.eq_nil_of_length_eq_zero hlen]
      have hSCar1 := gEffCar_gSort boundedHierarchy8 budTail5Wit envTail5Wit U v (l :=
        .succ .zero) trivial hB1
      have hBM : boundedHierarchy8.mem (mTail5Wit U v vNameBool [])
          (gSortCar boundedHierarchy8 budTail5Wit envTail5Wit U v (.succ .zero)) := by
        simpa [witWpCfg, gEval] using hWpSem.hT0
      refine ⟨⟨.succ (.succ .zero), trivial, hB2,
          (isGTypeAt_gSort boundedHierarchy8 budTail5Wit envTail5Wit U v hcl hvPos
            (l := .succ .zero) trivial hB2).2⟩,
        ⟨trivial, hB1⟩, by simpa [VExpr.instL, VLevel.inst, gEval, hSCar1] using hBM,
        fun Δ => by
          simp only [VExpr.instL, VLevel.inst, gSpineSyn, gEval, vExprInstSub]
          unfold gSort; rw [gSyn_gType, decKSet_encKSet]
          exact gSortSyn_self InBound8 budTail5Wit envTail5Wit U v (l := .succ .zero) trivial Δ,
        fun Δ => by
          simp only [VExpr.instL, VLevel.inst, gEval]
          rw [gEffRel_gSort boundedHierarchy8 budTail5Wit envTail5Wit U v (l :=
            .succ .zero) trivial hB1 hBM]
          simpa [witWpCfg, gEval] using hWpSem.hSyn0 Δ⟩

private theorem envTail5Wit_indType_cases {decl : VInductDecl} {d : Nat}
  {hd : d < decl.types.length}
    {I : VName} (hc : envTail5Wit.constants I = some ⟨decl.uvars,
      decl.indTypeExpr (decl.types[d]'hd)⟩) :
    I = vNameBool ∨ I = vNameEq ∨ I = witWpCfg.indNm := by
  have hIT : decl.indTypeExpr (decl.types[d]'hd) =
      VExpr.foralls (decl.params ++ (decl.types[d]'hd).indices) (.sort decl.level) := by
    simp [VInductDecl.indTypeExpr, VExpr.foralls]
  have hKill : ∀ {doms : List VExpr} {body : VExpr},
      decl.indTypeExpr (decl.types[d]'hd) = VExpr.foralls doms body →
      (∀ l', body ≠ .sort l') → (∀ A B, body ≠ .forallE A B) → False :=
    fun heq hns hnp => foralls_sort_ne_nonSort_w _ _ _ _ hns hnp (hIT.symm.trans heq)
  rw [envTail5Wit_consts_eq] at hc
  by_cases h1 : I = witOkNm
  · subst h1; simp only [↓reduceIte] at hc; injection hc with h; injection h with _ hty
    exact False.elim (hKill (doms := []) hty.symm (fun _ h => by cases h) (fun _ _ h => by cases h))
  rw [ite_eq_right h1] at hc
  by_cases h2 : I = witSolveNm
  · subst h2; simp only [↓reduceIte] at hc; injection hc with h; injection h with _ hty
    exact False.elim (hKill (doms := [.const vNameBool [], .const vNameBool [], .const vNameBool [],
      witWp3])
      hty.symm (fun _ h => by cases h) (fun _ _ h => by cases h))
  rw [ite_eq_right h2] at hc
  by_cases h3 : I = witEvalNm
  · subst h3; simp only [↓reduceIte] at hc; injection hc with h; injection h with _ hty
    exact False.elim (hKill
      (doms := [.const vNameBool [], .const vNameBool [], .const vNameBool [],
        .const vNameBool [], witWpCfg.app4])
      hty.symm (fun _ h => by cases h) (fun _ _ h => by cases h))
  rw [ite_eq_right h3] at hc
  by_cases h4 : I = witWpCfg.indNm.mkRec
  · subst h4; simp only [↓reduceIte] at hc; injection hc with h; injection h with _ hty
    exact False.elim (hKill
      (doms := [witWpCfg.motTy (.param 0), witWpCfg.minTy, .const vNameBool [], .const vNameBool [],
        .const vNameBool [], .const vNameBool [], witWpCfg.app4])
      hty.symm (fun _ h => by cases h) (fun _ _ h => by cases h))
  rw [ite_eq_right h4] at hc
  by_cases h5 : I = witWpCfg.ctorNm
  · subst h5; simp only [↓reduceIte] at hc; injection hc with h; injection h with _ hty
    exact False.elim (hKill (doms := []) hty.symm (fun _ h => by cases h) (fun _ _ h => by cases h))
  rw [ite_eq_right h5] at hc
  by_cases h6 : I = witWpCfg.indNm; · exact Or.inr (Or.inr h6)
  rw [ite_eq_right h6] at hc
  by_cases h7 : I = vNameEq.mkRec
  · subst h7; simp only [↓reduceIte] at hc; injection hc with h; injection h with _ hty
    have hRec : eqRecTyG = VExpr.foralls [
        .sort (.param 1), .bvar 0,
        .forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1,
          .bvar 0])
          (.sort (.param 0))),
        .app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2,
          .bvar 1]),
        .bvar 3, VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 0]]
        (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) := rfl
    exact False.elim (hKill (hty.symm.trans hRec) (fun _ h => by cases h) (fun _ _ h => by cases h))
  rw [ite_eq_right h7] at hc
  by_cases h8 : I = vNameEqRefl
  · subst h8; simp only [↓reduceIte] at hc; injection hc with h; injection h with _ hty
    exact False.elim (hKill (doms := [.sort (.param 0), .bvar 0]) hty.symm
      (fun _ h => by cases h) (fun _ _ h => by cases h))
  rw [ite_eq_right h8] at hc
  by_cases h9 : I = vNameEq; · exact Or.inr (Or.inl h9)
  rw [ite_eq_right h9] at hc
  by_cases h10 : I = vNameBoolTrue
  · subst h10; simp only [↓reduceIte] at hc; injection hc with h; injection h with _ hty
    exact False.elim (hKill (doms := []) hty.symm (fun _ h => by cases h) (fun _ _ h => by cases h))
  rw [ite_eq_right h10] at hc
  by_cases h11 : I = vNameBool; · exact Or.inl h11
  rw [ite_eq_right h11] at hc; cases hc

/-! ## 2. Zero-Hypothesis (`isForall = false`) Headline Witnesses -/

/-- **ZERO-HYPOTHESIS (`isForall = false`) 5-STEP TAIL WITNESS**: instantiates Steps 6–10
(`Eq.{u}` + 4-index `Prop` K-target `WitWp` + 5-arg `defn witEval` + 4-arg `defn witSolve` +
`Eq.{1}`-typed `thm witOk`) directly into full `GEnvModel` + `DefEqsSynInvB` + **`CrMetaBaseWfB`
(`0` `hStr2` residual at `Sort 0..8`!)** + `StrengthenLcUninhWfB` + `CastBTypeTo13Wf` +
`PiDomTransferCastBWf` + `BetaOneSoundCastBWf` + live positive derivations! -/
theorem wit_tail5_steps6_to_10_crMetaBaseWfB_zero_hyp :
    (∀ U, GEnvModel boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) (mTail5Wit U (fun _ =>
      1))) ∧
    DefEqsSynInvB InBound8 budTail5Wit envTail5Wit ∧
    CrMetaBaseWfB InBound8 budTail5Wit envTail5Wit (fun _ => 1) ∧
    StrengthenLcUninhWfB InBound8 budTail5Wit envTail5Wit ({ constants := [] } : LkEnv) (fun _ =>
      1) ∧
    CastBTypeTo13Wf InBound8 budTail5Wit envTail5Wit (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    PiDomTransferCastBWf InBound8 budTail5Wit envTail5Wit (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    BetaOneSoundCastBWf InBound8 budTail5Wit envTail5Wit (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    HasTypeB InBound8 budTail5Wit envTail5Wit 0 (fun _ => 1) [] (.const witWpCfg.ctorNm [])
      witWpCfg.ctorTy ∧
    IsDefEqB InBound8 budTail5Wit envTail5Wit 0 (fun _ => 1) [] (.const witEvalNm []) witEvalVal
      witEvalTy ∧
    IsDefEqB InBound8 budTail5Wit envTail5Wit 0 (fun _ => 1) [] (.const witSolveNm []) witSolveVal
      witSolveTy ∧
    HasTypeB InBound8 budTail5Wit envTail5Wit 0 (fun _ => 1) [] (.const witOkNm []) witOkTy := by
  have hcl := envTail5Wit_closed
  have hSyn := defEqsSynInvB_tail5Wit
  obtain ⟨hB, _, hEq, _, _, hWp, hWpC, _, _, _, hOk⟩ := envTail5Wit_consts_exact
  obtain ⟨_, _, _, _, _, _, hOkWpC, _, _, _, hOkOk⟩ := budTail5Wit_okConst_iff
  obtain ⟨_, _, _, _, hDfEv, hDfBv⟩ := budTail5Wit_okDefEq_iff
  have hM : ∀ U, GEnvModel boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1)
      (mTail5Wit U (fun _ => 1)) := fun U => gEnvModel_tail5Wit U (fun _ => 1) (fun _ _ =>
        Nat.le_refl 1)
  have hNoQuot : ¬ QuotInitialized envTail5Wit := fun hQ => by
    have hq := hQ.1; rw [envTail5Wit_consts_eq] at hq
    simp only [
      ite_eq_right (vName_ne_of_root_w (a := vNameQuot) (b := witOkNm) (ra := "Quot") (rb :=
        "witOk") rfl rfl (by decide)),
      ite_eq_right (vName_ne_of_root_w (a := vNameQuot) (b := witSolveNm) (ra := "Quot") (rb :=
        "witSolve") rfl rfl (by decide)),
      ite_eq_right (vName_ne_of_root_w (a := vNameQuot) (b := witEvalNm) (ra := "Quot") (rb :=
        "witEval") rfl rfl (by decide)),
      ite_eq_right (vName_ne_of_root_w (a := vNameQuot) (b := witWpCfg.indNm.mkRec) (ra :=
        "Quot") (rb := "WitWp") rfl rfl (by decide)),
      ite_eq_right (vName_ne_of_root_w (a := vNameQuot) (b := witWpCfg.ctorNm) (ra := "Quot") (rb :=
        "WitWp") rfl rfl (by decide)),
      ite_eq_right (vName_ne_of_root_w (a := vNameQuot) (b := witWpCfg.indNm) (ra := "Quot") (rb :=
        "WitWp") rfl rfl (by decide)),
      ite_eq_right (vName_ne_of_root_w (a := vNameQuot) (b := vNameEq.mkRec) (ra := "Quot") (rb :=
        "Eq") rfl rfl (by decide)),
      ite_eq_right (vName_ne_of_root_w (a := vNameQuot) (b := vNameEqRefl) (ra := "Quot") (rb :=
        "Eq") rfl rfl (by decide)),
      ite_eq_right (vName_ne_of_root_w (a := vNameQuot) (b := vNameEq) (ra := "Quot") (rb :=
        "Eq") rfl rfl (by decide)),
      ite_eq_right (vName_ne_of_root_w (a := vNameQuot) (b := vNameBoolTrue) (ra := "Quot") (rb :=
        "Bool") rfl rfl (by decide)),
      ite_eq_right (vName_ne_of_root_w (a := vNameQuot) (b := vNameBool) (ra := "Quot") (rb :=
        "Bool") rfl rfl (by decide))] at hq
    cases hq
  have hBoolNePi : ∀ U A' f',
      gBoolType boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) ≠
        gPi boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) A' f' := fun U A' f' h => by
    have ht := congrArg (gTag boundedHierarchy8) h
    dsimp only [gBoolType, gPi] at ht
    split at ht <;> (
      rw [gTag_gType, gTag_gType] at ht
      have hn := boundedHierarchy8.natVal_inj (boundedHierarchy8.pair_inj ht).1
      omega)
  have hBoolNeSort : ∀ U l',
      gBoolType boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) ≠
        gSort boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) l' := fun U l' h => by
    have ht := congrArg (gTag boundedHierarchy8) h
    unfold gBoolType gSort at ht; rw [gTag_gType, gTag_gType] at ht
    have hn := boundedHierarchy8.natVal_inj (boundedHierarchy8.pair_inj ht).1; omega
  have hCrB : CrMetaBaseWfB InBound8 budTail5Wit envTail5Wit (fun _ => 1) := by
    refine crMetaBaseWfB_of_gEnvModel boundedHierarchy8 hcl (fun _ => Nat.le_refl 1)
      (fun U => ⟨_, hM U⟩) hSyn ?_ ?_ (fun _ hQ => False.elim (hNoQuot hQ)) ?_
    · intro U Γ e A B I ls args hwf ⟨decl, d, hd, hNm, hcI⟩ hPi hI
      obtain ⟨hMB, _, hMEq, _, _, hMWp, _⟩ := mTail5Wit_vals (U := U) (v := fun _ => 1)
      have hMWp' : mTail5Wit U (fun _ => 1) witWpCfg.indNm [] =
          gPropK4Val boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) witWpCfg.indNm
            (gEval boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) (mTail5Wit U (fun _ =>
              1)) [] witWpCfg.ty0)
            (gEval boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) (mTail5Wit U (fun _ =>
              1)) [] witWpCfg.ty1)
            (gEval boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) (mTail5Wit U (fun _ =>
              1)) [] witWpCfg.ty2)
            (gEval boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) (mTail5Wit U (fun _ =>
              1)) [] witWpCfg.ty3) := by
        simp only [witWpCfg, gEval, hMB]; exact hMWp
      rcases envTail5Wit_indType_cases hcI with rfl | rfl | rfl
      · obtain ⟨hLenA, hLenL, _, _, _⟩ := apps_const_args_len_eq_of_hasTypeCastB boundedHierarchy8
          budTail5Wit envTail5Wit U (fun _ => 1) hcl (fun _ _ => Nat.le_refl 1) (hM U) hSyn hwf
          (doms := []) (w := .succ .zero) hB hI
        rw [List.eq_nil_of_length_eq_zero hLenL, List.eq_nil_of_length_eq_zero hLenA] at hI
        exact pi_ind_disj_of_eval_ne_gPi boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ =>
          1) hcl
          (fun _ _ => Nat.le_refl 1) (hM U) hSyn hwf hPi hI (fun _ _ => by
            simp only [VExpr.apps, List.foldl_nil, gEval, hMB]; exact hBoolNePi U _ _)
      · exact gEq_pi_ind_disj boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) hcl
          (fun _ _ => Nat.le_refl 1) (hM U) hSyn hEq hMEq hwf hPi hI
      · exact gPropK4_pi_ind_disj boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) hcl
          (fun _ _ => Nat.le_refl 1) (hM U) hSyn witWpCfg_wf hWp hMWp' hwf hPi hI
    · intro U Γ u' I ls args hwf ⟨decl, d, hd, hNm, hcI⟩ hI
      obtain ⟨hMB, _, hMEq, _, _, hMWp, _⟩ := mTail5Wit_vals (U := U) (v := fun _ => 1)
      have hMWp' : mTail5Wit U (fun _ => 1) witWpCfg.indNm [] =
          gPropK4Val boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) witWpCfg.indNm
            (gEval boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) (mTail5Wit U (fun _ =>
              1)) [] witWpCfg.ty0)
            (gEval boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) (mTail5Wit U (fun _ =>
              1)) [] witWpCfg.ty1)
            (gEval boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) (mTail5Wit U (fun _ =>
              1)) [] witWpCfg.ty2)
            (gEval boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) (mTail5Wit U (fun _ =>
              1)) [] witWpCfg.ty3) := by
        simp only [witWpCfg, gEval, hMB]; exact hMWp
      rcases envTail5Wit_indType_cases hcI with rfl | rfl | rfl
      · obtain ⟨hLenA, hLenL, _, _, _⟩ := apps_const_args_len_eq_of_hasTypeCastB boundedHierarchy8
          budTail5Wit envTail5Wit U (fun _ => 1) hcl (fun _ _ => Nat.le_refl 1) (hM U) hSyn hwf
          (doms := []) (w := .succ .zero) hB hI
        rw [List.eq_nil_of_length_eq_zero hLenL, List.eq_nil_of_length_eq_zero hLenA] at hI
        exact sort_ind_disj_of_eval_ne_gSort boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ =>
          1) hcl
          (fun _ _ => Nat.le_refl 1) (hM U) hSyn hwf hI (fun _ _ => by
            simp only [VExpr.apps, List.foldl_nil, gEval, hMB]; exact hBoolNeSort U _)
      · exact gEq_sort_ind_disj boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) hcl
          (fun _ _ => Nat.le_refl 1) (hM U) hSyn hEq hMEq hwf hI
      · exact gPropK4_sort_ind_disj boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) hcl
          (fun _ _ => Nat.le_refl 1) (hM U) hSyn witWpCfg_wf hWp hMWp' hwf hI
    · intro U Γ x decl d hd us1 us2 ps1 ps2 idxs1 idxs2 it hwf _ hcI hP1 hI1 hP2 hI2 _ _ hx1 hx2
      dsimp only [it] at hcI hI1 hI2 hx1 hx2
      obtain ⟨hMB, _, hMEq, _, _, hMWp, _⟩ := mTail5Wit_vals (U := U) (v := fun _ => 1)
      have hIT : decl.indTypeExpr (decl.types[d]'hd) =
          VExpr.foralls (decl.params ++ (decl.types[d]'hd).indices) (.sort decl.level) := by
        simp [VInductDecl.indTypeExpr, VExpr.foralls]
      have hGetEq : ∀ {l1 l2 : List VExpr} (heq : l1 = l2) (k : Nat) (h1 : k < l1.length),
          l1[k]'h1 = l2[k]'(heq ▸ h1) := fun heq _ _ => by subst heq; rfl
      have split_append_defeq :
          ∀ {l1 r1 l2 r2 : List VExpr} (hl : l1.length = l2.length) (hr : r1.length = r2.length),
          (∀ (k : Nat) (hk : k < (l1 ++ r1).length),
            ∃ T, IsDefEqCastB InBound8 budTail5Wit envTail5Wit (fun _ _ _ _ _ _ => False)
              U (fun _ => 1) Γ ((l1 ++ r1)[k]'hk)
              ((l2 ++ r2)[k]'(by simp [List.length_append] at hk ⊢; omega)) T) →
          (∀ (i : Nat) (hi : i < l1.length),
            ∃ T, IsDefEqCastB InBound8 budTail5Wit envTail5Wit (fun _ _ _ _ _ _ => False)
              U (fun _ => 1) Γ (l1[i]'hi) (l2[i]'(by omega)) T) ∧
          (∀ (j : Nat) (hj : j < r1.length),
            ∃ T, IsDefEqCastB InBound8 budTail5Wit envTail5Wit (fun _ _ _ _ _ _ => False)
              U (fun _ => 1) Γ (r1[j]'hj) (r2[j]'(by omega)) T) :=
        fun {l1 r1 l2 r2} hl hr hall =>
          ⟨fun i hi => by
             have hk : i < (l1 ++ r1).length := by simp; omega
             simpa [List.getElem_append_left hi, List.getElem_append_left (hl ▸ hi)] using hall i
               hk,
           fun j hj => by
             have hk : l1.length + j < (l1 ++ r1).length := by simp; omega
             have hge1 : l1.length ≤ l1.length + j := Nat.le_add_right _ _
             have hge2 : l2.length ≤ l1.length + j := by omega
             have hsub : l1.length + j - l2.length = j := by omega
             simpa [List.getElem_append_right hge1, List.getElem_append_right hge2,
               Nat.add_sub_cancel_left, hsub] using hall (l1.length + j) hk⟩
      rcases envTail5Wit_indType_cases hcI with hNm | hNm | hNm
      · rw [hNm] at hcI hx1 hx2
        rw [hB] at hcI; injection hcI with h; injection h with _ hty
        have hlen0 := foralls_sort_len_eq_w _ _ [] (.succ .zero) (hIT.symm.trans hty.symm)
        simp only [List.length_append, List.length_nil] at hlen0
        have hp0 : decl.numParams = 0 := by unfold VInductDecl.numParams; omega
        have hi0 : (decl.types[d]'hd).indices.length = 0 := by omega
        obtain ⟨_, hL1, _, _, _⟩ := apps_const_args_len_eq_of_hasTypeCastB boundedHierarchy8
          budTail5Wit envTail5Wit U (fun _ => 1) hcl (fun _ _ => Nat.le_refl 1) (hM U) hSyn hwf
          (doms := []) (w := .succ .zero) hB hx1
        obtain ⟨_, hL2, _, _, _⟩ := apps_const_args_len_eq_of_hasTypeCastB boundedHierarchy8
          budTail5Wit envTail5Wit U (fun _ => 1) hcl (fun _ _ => Nat.le_refl 1) (hM U) hSyn hwf
          (doms := []) (w := .succ .zero) hB hx2
        rw [List.eq_nil_of_length_eq_zero hL1, List.eq_nil_of_length_eq_zero hL2]
        exact ⟨.nil, fun _ hi => absurd hi (by omega), fun _ hj => absurd hj (by omega)⟩
      · rw [hNm] at hcI hx1 hx2
        rw [hEq] at hcI; injection hcI with h; injection h with _ hty
        have hlen3 := foralls_sort_len_eq_w _ _ [.sort (.param 0), .bvar 0, .bvar 1] .zero
          (hIT.symm.trans hty.symm)
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen3
        have hTot1 : (ps1 ++ idxs1).length = 3 := by
          simp only [List.length_append]; unfold VInductDecl.numParams at hP1; omega
        have hTot2 : (ps2 ++ idxs2).length = 3 := by
          simp only [List.length_append]; unfold VInductDecl.numParams at hP2; omega
        rcases h1eq : ps1 ++ idxs1 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp [h1eq] at hTot1
        rcases h2eq : ps2 ++ idxs2 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> simp [h2eq] at hTot2
        have h1' : HasTypeCastB InBound8 budTail5Wit envTail5Wit (fun _ _ _ _ _ _ =>
          False) U (fun _ => 1) Γ x
            (VExpr.apps (.const vNameEq us1) ([a0, a1] ++ [a2])) := by
          change HasTypeCastB InBound8 budTail5Wit envTail5Wit (fun _ _ _ _ _ _ =>
            False) U (fun _ => 1) Γ x
            (VExpr.apps (.const vNameEq us1) [a0, a1, a2]); rw [← h1eq]; exact hx1
        have h2' : HasTypeCastB InBound8 budTail5Wit envTail5Wit (fun _ _ _ _ _ _ =>
          False) U (fun _ => 1) Γ x
            (VExpr.apps (.const vNameEq us2) ([b0, b1] ++ [b2])) := by
          change HasTypeCastB InBound8 budTail5Wit envTail5Wit (fun _ _ _ _ _ _ =>
            False) U (fun _ => 1) Γ x
            (VExpr.apps (.const vNameEq us2) [b0, b1, b2]); rw [← h2eq]; exact hx2
        obtain ⟨hUs, hPs, hIs⟩ := gEq_ind_inj boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ =>
          1) hcl
          (fun _ _ => Nat.le_refl 1) (hM U) hSyn hEq hMEq hwf rfl rfl rfl rfl h1' h2'
        refine ⟨hUs, split_append_defeq (by omega) (by omega) fun k hk => ?_⟩
        have hk3 : k < 3 := by rw [h1eq] at hk; exact hk
        have hk2 : k < (ps2 ++ idxs2).length := by rw [h2eq]; exact hk3
        rw [hGetEq h1eq k hk, hGetEq h2eq k hk2]
        cases k with
        | zero => exact hPs 0 (by simp)
        | succ k => cases k with
          | zero => exact hPs 1 (by simp)
          | succ k => cases k with
            | zero => exact hIs 0 (by simp)
            | succ k => omega
      · rw [hNm] at hcI hx1 hx2
        rw [hWp] at hcI; injection hcI with h; injection h with _ hty
        have hlen4 := foralls_sort_len_eq_w _ _ [.const vNameBool [], .const vNameBool [],
          .const vNameBool [], .const vNameBool []] .zero (hIT.symm.trans hty.symm)
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen4
        have hTot1 : (ps1 ++ idxs1).length = 4 := by
          simp only [List.length_append]; unfold VInductDecl.numParams at hP1; omega
        have hTot2 : (ps2 ++ idxs2).length = 4 := by
          simp only [List.length_append]; unfold VInductDecl.numParams at hP2; omega
        have hMWp' : mTail5Wit U (fun _ => 1) witWpCfg.indNm [] =
            gPropK4Val boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) witWpCfg.indNm
              (gEval boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) (mTail5Wit U (fun _ =>
                1)) [] witWpCfg.ty0)
              (gEval boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) (mTail5Wit U (fun _ =>
                1)) [] witWpCfg.ty1)
              (gEval boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) (mTail5Wit U (fun _ =>
                1)) [] witWpCfg.ty2)
              (gEval boundedHierarchy8 budTail5Wit envTail5Wit U (fun _ => 1) (mTail5Wit U (fun _ =>
                1)) [] witWpCfg.ty3) := by
          simp only [witWpCfg, gEval, hMB]; exact hMWp
        obtain ⟨hUs, _, hIs⟩ := gPropK4_ind_inj boundedHierarchy8 budTail5Wit envTail5Wit U
          (fun _ => 1) hcl
          (fun _ _ => Nat.le_refl 1) (hM U) hSyn (witWpSem (U := U) (v := fun _ => 1)) hMWp'
          (ps1 := []) (idxs1 := ps1 ++ idxs1) (ps2 := []) (idxs2 := ps2 ++ idxs2)
          rfl hTot1 rfl hTot2 hwf hx1 hx2
        exact ⟨hUs, split_append_defeq (by omega) (by omega) fun k hk => hIs k hk⟩
  have hUninh : StrengthenLcUninhWfB InBound8 budTail5Wit envTail5Wit ({ constants :=
    [] } : LkEnv) (fun _ => 1) :=
    fun hwf hnp hlc htr hT =>
      strengthenLcUninhWf_trExprSB_noProj_of_gEnvModel boundedHierarchy8 hcl (fun _ =>
        Nat.le_refl 1)
        (fun U => ⟨_, hM U⟩) hSyn hwf hnp hlc htr hT
  have hAppF : DefEqsAppInvCastB InBound8 budTail5Wit envTail5Wit (fun _ _ _ _ _ _ => False) :=
    fun df _ hd _ _ => ⟨fun _ _ h => (hSyn.no_app df hd).1 _ _ h |>.elim,
                        fun _ _ h => (hSyn.no_app df hd).2 _ _ h |>.elim⟩
  have hLamF : DefEqsLamInvCastB InBound8 budTail5Wit envTail5Wit (fun _ _ _ _ _ _ => False) :=
    fun df us hd hl hok =>
      let hL := hSyn.lam_ty df us hd hl hok
      ⟨fun A b h => by
         obtain ⟨u, B, _, hBu, _, hA, hb⟩ := hL.1 A b h
         exact ⟨u, B, hBu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩,
       fun A b h => by
         obtain ⟨u, B, _, hBu, _, hA, hb⟩ := hL.2 A b h
         exact ⟨u, B, hBu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩⟩
  refine ⟨hM, hSyn, hCrB, hUninh, hCrB.to_castBTypeTo13Wf, hCrB.to_piDomTransferWf,
    hCrB.to_betaOneWf hcl hAppF hLamF, ?_, ?_, ?_, ?_⟩
  · exact .constDF hWpC rfl rfl (by simp) (by simp) .nil hOkWpC
  · exact .extra (ls := []) ((envTail5Wit_defeqs_iff _).mpr (Or.inr (Or.inl rfl))) rfl
      (by simp) hDfEv
  · exact .extra (ls := []) ((envTail5Wit_defeqs_iff _).mpr (Or.inl rfl)) rfl (by simp) hDfBv
  · simpa [HasTypeB, witOkTy, witWpCfg, VExpr.apps, VExpr.instL, VLevel.inst, List.map_nil] using
      IsDefEqB.constDF (InBound := InBound8) (bud := budTail5Wit) (env := envTail5Wit)
        (U := 0) (v := fun _ => 1) (Γ := []) hOk rfl rfl (by simp) (by simp) .nil hOkOk

/-- **ZERO-HYPOTHESIS (`isForall = false`) `tail5_crMetaBaseWfB_and_wfMetaBundleB` WITNESS**:
exercises `tail5_crMetaBaseWfB_and_wfMetaBundleB` directly into **`CrMetaBaseWfB` +
`SfMetaIndWfMetaBundleB`** at `Sort 0..8` (`boundedHierarchy8`, `0` `hStr2` residual, `<= std3`)! -/
theorem wit_tail5_sfMetaIndWfMetaBundleB_zero_hyp :
    CrMetaBaseWfB InBound8 VBudget.empty Spec.VEnv.empty (fun _ => 1) ∧
    SfMetaIndWfMetaBundleB InBound8 VBudget.empty VBudget.empty Spec.VEnv.empty
      ({ constants := [] } : LkEnv) (fun _ => 1) boundedHierarchy8
      (fun _ _ => dDefault boundedHierarchy8) :=
  tail5_crMetaBaseWfB_and_wfMetaBundleB
    (sfMetaIndState_empty boundedHierarchy8 inBoundWf_le8 rfl (fun _ _ h => h))
    (fun _ => Nat.le_refl 1)
    (fun v0 _ U => ⟨_, gEnvModel_empty boundedHierarchy8 VBudget.empty U v0⟩)
    (defEqsSynInvB_empty InBound8 VBudget.empty)
    (fun _ _ {_ _ _ _ _ _ _ _} _ ⟨_, _, _, _, hc⟩ => by cases hc)
    (fun _ _ {_ _ _ _ _ _} _ ⟨_, _, _, _, hc⟩ => by cases hc)
    (fun _ _ {_ _ _ _ _ _ _ _ _} _ hQ => by have h := hQ.1; cases h)
    (fun _ _ {_ _ _ _ _ _ _ _ _ _ _ _} _ _ hc => by cases hc)
    (fun _ _ _ _ h => by simp [LkEnv.find?] at h)
    (fun _ _ _ h => by simp [LkEnv.find?] at h)
    (fun _ _ h => by simp [LkEnv.find?] at h)
    (fun h => by simp [LkEnv.find?] at h)
    (fun {_ df} hAll hSome => hAll df (by simp [VInductDecl.allDefEqs, hSome]))

end

/-! ## Compile-Time Zero-Hypothesis (`isForall = false`) Verification Guard -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nms := [
    ``wit_tail5_steps6_to_10_crMetaBaseWfB_zero_hyp,
    ``wit_tail5_sfMetaIndWfMetaBundleB_zero_hyp
  ]
  for nm in nms do
    let some ci := env.find? nm
      | throwError "missing witness declaration {nm}"
    if ci.type.isForall then
      throwError "witness {nm} MUST have 0 hypotheses (`isForall = false`), got: {ci.type}"

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 witWpCfg
#assert_std3 witEvalNm
#assert_std3 witSolveNm
#assert_std3 witOkNm
#assert_std3 witEvalTy
#assert_std3 witEvalVal
#assert_std3 witEvalDf
#assert_std3 witWp3
#assert_std3 witSolveTy
#assert_std3 witSolveVal
#assert_std3 witSolveDf
#assert_std3 witOkTy
#assert_std3 envTailW0
#assert_std3 envTailW1
#assert_std3 envTailW2
#assert_std3 envTailW3
#assert_std3 envTailW4
#assert_std3 envTail5Wit
#assert_std3 budTailW0
#assert_std3 budTailW1
#assert_std3 budTailW2
#assert_std3 budTailW3
#assert_std3 budTailW4
#assert_std3 budTail5Wit
#assert_std3 mTail5Wit7
#assert_std3 mTail5Wit8
#assert_std3 mTail5Wit
#assert_std3 gEnvModel_tail5Wit
#assert_std3 wit_tail5_steps6_to_10_crMetaBaseWfB_zero_hyp
#assert_std3 wit_tail5_sfMetaIndWfMetaBundleB_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWitness
