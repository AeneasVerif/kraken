/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicInfer
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `0`-Hypothesis Non-Empty Non-Vacuity Witnesses (`SingleFile/UnivMetaCicWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) concrete non-vacuity witnesses proving
that ALL 6 Wave-D/E pure CIC meta-theory structures AND every minimal residual hypothesis are
jointly inhabited with **`0` hypotheses** on genuine non-empty `VEnv`/`LkEnv` environments at
`Sort 0..8`:

1. **`nv_all_meta_boolId_sort8`** (`envBoolId`, `lkenvBoolId`, `budBoolId`, 7-term `domBoolId`):
   - Contains `Bool` (`Bool`, `Bool.false`, `Bool.true`, `Bool.rec` + both iota rules) AND
     universe-polymorphic `def myId.{u} : ∀ (A : Sort u), A → A := λ A a, a`!
   - `domBoolId` includes the genuine `.forallE` term `lkBoolArrowBool` (`Bool → Bool`), so
     `TcInferCastBMeta.pi_dom_eq` is non-vacuously exercised via `DepthModel` (`dEval_sound`).
   - Jointly inhabits with **`0` hypotheses**: `WFStd3CastB`, `TrEnvCastB`, `TrEnv'`,
     `SfUnifiedCicMeta` (14/14, live-exercising BOTH `delta_defn_castB` on `myId.{0}` AND
     `bool_true_no_us` on `Bool.true`), `TcDeltaCastMeta` (3/3), `TcInferCastBMeta` (4/4 +
     `TcCastMeta` on 7-term `domBoolId` containing `Bool → Bool`), `TcEnvProjCastBMeta` (5/5
     across all 5 constants), `TcDefEqStructCastBMetaCore` (8/8 + `TcCastMeta`), AND
     unconditional `pi_spine_bound` via `DepthModel`!
2. **`nv_nat_prelude_meta_sort8`** (`envNatBoolId`, `lkenvBoolId`, `budNatBoolId`):
   - Contains `Nat` (`Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec` + both iota rules) + `Bool` +
     `def myId.{u}`!
   - Jointly inhabits with **`0` hypotheses**: `WFStd3CastB`, `StdNatPreludeOk` + live
     `HasTypeCastB ... (trNatLit 3) Nat`, cumulative-budget `TcDeltaCastMeta` (3/3 on
     `lkenvBoolId` via `tcDeltaCastMeta_of_noMultiFieldStruct`), AND unconditional
     `pi_spine_bound` via `DepthModel` (`dEnvModel_addNat` + `dEnvModel_addBool` +
     `dEnvModel_addDefn`)!
3. **`nv_punit_unit_like_sort8`** (`envPUnitOnly`, `budPUnitOnly`):
   - Contains `PUnit.{u}` (`PUnit`, `PUnit.unit`, `PUnit.rec`, iota, struct-η, AND `unitEqDefEq?`)!
   - Proves `WFStd3CastB (fun k => k ≤ 8)`, `IsUnitLikeCastB` on BOTH `PUnit.{0}` and `PUnit.{1}`
     directly from `unit_like_of_unitEqDefEq`, AND unconditional `pi_spine_bound` via
     `dEnvModel_addPUnit`, all with **`0` hypotheses**!
4. **`nv_cum_builders_myId_sort8`** (`envMyIdOnly`, `lkenvMyIdOnly`, `budMyIdOnly`, `domMyIdOnly`):
   - Machine-checks non-vacuity of **EVERY** cumulative-budget builder at `Sort 0..8` (`0` hyps):
     `sfUnifiedCicMeta_of_wfStd3CastB`, `tcInferCastBMeta_of_wfStd3CastB_noMultiField`,
     `tcInferCastBMeta_of_wfStd3B_noMultiField` (with `oc = False` pinned!),
     `tcDefEqStructCastBMetaCore_of_wfStd3CastB_noEta`,
     `tcDefEqStructCastBMetaCore_of_wfStd3B_noEta` (with `oc = False` pinned!), AND
     `tcDeltaCastMeta_of_wfStd3B_noMultiFieldStruct`, firing every `DefEqsConstHeaded`,
     `vNameNatSucc = none`, `DefEqsLamInvCastB`, `pi_dom_eq` (with real `.forallE` `Prop → Prop`),
     and `delta_defn_castB` obligation!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicInfer
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCicWitness leaked arch imports: {arch.toList}"

private theorem lkName_eq_false {a b : LkName} (h : a ≠ b) : (a == b) = false :=
  beq_false_of_ne h

public section

/-! ## 1. Witness 1: `envBoolId` (`Bool` + Universe-Polymorphic `def myId.{u}`) -/

@[expose] def lkNmU : LkName := lkStrName1 "u"
@[expose] def lkNmBool : LkName := lkStrName1 "Bool"
@[expose] def lkNmBoolFalse : LkName := lkStrName2 "Bool" "false"
@[expose] def lkNmBoolTrue : LkName := lkStrName2 "Bool" "true"
@[expose] def lkNmBoolRec : LkName := lkStrName2 "Bool" "rec"
@[expose] def lkNmMyId : LkName := lkStrName1 "myId"

@[expose] def vNameMyId : VName := VName.mkStr1 "myId"

@[expose] def vMyIdTy : VExpr :=
  .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1))

@[expose] def vMyIdVal : VExpr :=
  .lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0))

@[expose] def vMyIdDf : VDefEq :=
  ⟨1, .const vNameMyId [.param 0], vMyIdVal, vMyIdTy⟩

@[expose] def lkMyIdTy : LkExpr :=
  .forallE .anonymous (.sort (.param lkNmU))
    (.forallE .anonymous (.bvar 0) (.bvar 1) .default) .default

@[expose] def lkMyIdVal : LkExpr :=
  .lam .anonymous (.sort (.param lkNmU))
    (.lam .anonymous (.bvar 0) (.bvar 0) .default) .default

@[expose] def envBoolOnly : Spec.VEnv := vBoolDecl.addInduct Spec.VEnv.empty

@[expose] def envBoolId : Spec.VEnv :=
  (envBoolOnly.addConstRaw vNameMyId ⟨1, vMyIdTy⟩).addDefEq vMyIdDf

@[expose] def budBoolId : VBudget where
  okConst := fun c us =>
    c = vNameBool ∨ c = vNameBoolFalse ∨ c = vNameBoolTrue ∨
    (c = vNameBool.mkRec ∧ us.getD 0 0 ≤ 6) ∨
    (c = vNameMyId ∧ us.getD 0 0 ≤ 6)
  okDefEq := fun df us =>
    (df ∈ vBoolDecl.iotaDefEqs ∧ us.getD 0 0 ≤ 6) ∨
    (df = vMyIdDf ∧ us.getD 0 0 ≤ 6)

@[expose] def lkBoolRecTy : LkExpr :=
  .forallE .anonymous (.forallE .anonymous (.const lkNmBool []) (.sort (.param lkNmU)) .default)
    (.forallE .anonymous (.app (.bvar 0) (.const lkNmBoolFalse []))
      (.forallE .anonymous (.app (.bvar 1) (.const lkNmBoolTrue []))
        (.forallE .anonymous (.const lkNmBool []) (.app (.bvar 3) (.bvar 0)) .default) .default)
      .default) .default

@[expose] def lkBoolEntries : List (LkName × LkConstInfo) :=
  [ (lkNmBool, .inductInfo
      { toConstantVal := ⟨lkNmBool, [], .sort (.succ .zero)⟩
        numParams := 0, numIndices := 0, all := [lkNmBool]
        ctors := [lkNmBoolFalse, lkNmBoolTrue]
        numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
        hasProjections := false, hasEta := false })
  , (lkNmBoolFalse, .ctorInfo
      { toConstantVal := ⟨lkNmBoolFalse, [], .const lkNmBool []⟩
        induct := lkNmBool, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false })
  , (lkNmBoolTrue, .ctorInfo
      { toConstantVal := ⟨lkNmBoolTrue, [], .const lkNmBool []⟩
        induct := lkNmBool, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false })
  , (lkNmBoolRec, .recInfo
      { toConstantVal := ⟨lkNmBoolRec, [lkNmU], lkBoolRecTy⟩
        all := [lkNmBool], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
        rules := [], k := false, isUnsafe := false }) ]

@[expose] def lkMyIdEntry : LkName × LkConstInfo :=
  (lkNmMyId, .defnInfo
    { toConstantVal := ⟨lkNmMyId, [lkNmU], lkMyIdTy⟩
      value := lkMyIdVal, hints := .abbrevHint, safety := .safeDef, all := [lkNmMyId] })

@[expose] def lkenvBoolId : LkEnv :=
  { constants := lkMyIdEntry :: lkBoolEntries }

/-- Real `.forallE` expression `Bool → Bool` in `LkExpr` for non-vacuous `pi_dom_eq` exercise. -/
@[expose] def lkBoolArrowBool : LkExpr :=
  .forallE .anonymous (.const lkNmBool []) (.const lkNmBool []) .default

/-- Genuine non-empty 7-expression `dom` for `TcInferCastBMeta` on `envBoolId`:
`Bool`, `Bool.false`, `Bool.true`, `myId.{0}`, `Prop`, `Type 0`, AND `Bool → Bool` (a real
`.forallE` term so `pi_dom_eq` is non-vacuously exercised!). -/
@[expose] def domBoolId : VLCtx → LkExpr → Prop := fun Δ e =>
  Δ = .empty ∧
  (e = .const lkNmBool [] ∨ e = .const lkNmBoolFalse [] ∨ e = .const lkNmBoolTrue [] ∨
   e = .const lkNmMyId [.zero] ∨ e = .sort .zero ∨ e = .sort (.succ .zero) ∨
   e = lkBoolArrowBool)

private def vBoolRecTyW : VExpr :=
  .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
    (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
      (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
        (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))

private theorem envBoolOnly_consts (c : VName) :
    envBoolOnly.constants c =
      if c = vNameBool.mkRec then some ⟨1, vBoolRecTyW⟩
      else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
      else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
      else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
      else none := rfl

private theorem vBoolDecl_hoc_false :
    (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vBoolDecl) I np ni nf nrecs curIdx) =
    (fun _ _ _ _ _ _ => False) := by
  funext I np ni nf nrecs curIdx
  simp only [false_or, eq_iff_iff, iff_false]
  rintro ⟨it, c, hts, hct, _⟩
  dsimp [vBoolDecl] at hts; injection hts with hiteq; subst hiteq; cases hct

private theorem vMyIdTy_wf : vMyIdTy.WF 1 0 := by
  simp [vMyIdTy, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF]

private theorem vMyIdVal_wf : vMyIdVal.WF 1 0 := by
  simp [vMyIdVal, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF]

private theorem vMyIdDf_not_mem_boolIota : vMyIdDf ∉ vBoolDecl.iotaDefEqs := by
  have hI : vBoolDecl.iotaDefEqs =
      [ vBoolDecl.mkIotaDefEq 0 0 { name := vNameBool, indices := [], ctors :=
          [ { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
          , { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] } ] }
          { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
      , vBoolDecl.mkIotaDefEq 0 1 { name := vNameBool, indices := [], ctors :=
          [ { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
          , { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] } ] }
          { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] } ] := rfl
  intro hmem; rw [hI] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h <;> cases h

private theorem myId_hasTypeB {bud : VBudget} {env : Spec.VEnv} {u : Nat} (hu : u ≤ 6) :
    HasTypeB (fun k => k ≤ 8) bud env 1 (fun i => ([u] : List Nat).getD i 0) []
      vMyIdVal vMyIdTy := by
  let v := fun i => ([u] : List Nat).getD i 0
  have hS : HasTypeB (fun k => k ≤ 8) bud env 1 v [] (.sort (.param 0))
      (.sort (.succ (.param 0))) :=
    .sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)
      (by simp only [VLevel.eval, v, List.getD_cons_zero]; omega)
  have hB0 : HasTypeB (fun k => k ≤ 8) bud env 1 v [.sort (.param 0)] (.bvar 0)
      (.sort (.param 0)) := by
    have h0 : VLookup [.sort (.param 0)] 0 ((VExpr.sort (.param 0)).liftN 1 0) := .zero
    simpa [HasTypeB, VExpr.liftN] using
      IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (U := 1) (v := v) h0
  have hInner : HasTypeB (fun k => k ≤ 8) bud env 1 v [.sort (.param 0)]
      (.lam (.bvar 0) (.bvar 0)) (.forallE (.bvar 0) (.bvar 1)) := by
    have hbv : HasTypeB (fun k => k ≤ 8) bud env 1 v [.bvar 0, .sort (.param 0)]
        (.bvar 0) (.bvar 1) := by
      have h0 : VLookup [.bvar 0, .sort (.param 0)] 0 ((VExpr.bvar 0).liftN 1 0) := .zero
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (U := 1) (v := v) h0
    exact .lamDF (by simp only [VLevel.eval, v, List.getD_cons_zero]; omega) hB0 hbv
  exact .lamDF (by simp only [VLevel.eval, List.getD_cons_zero]; omega) hS hInner

private theorem myIdTy_hasTypeCastB {bud : VBudget} {env : Spec.VEnv}
    {v : Nat → Nat} (hu : v 0 ≤ 6) :
    HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 1 v [] vMyIdTy
      (.sort (.imax (.succ (.param 0)) (.param 0))) := by
  have hS : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 1 v []
      (.sort (.param 0)) (.sort (.succ (.param 0))) :=
    .sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _) (by dsimp [VLevel.eval]; omega)
  have hB0 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 1 v
      [.sort (.param 0)] (.bvar 0) (.sort (.param 0)) := by
    have h0 : VLookup [.sort (.param 0)] 0 ((VExpr.sort (.param 0)).liftN 1 0) := .zero
    simpa [HasTypeCastB, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
        (oneCtor := fun _ _ _ _ _ _ => False) (U := 1) (v := v) h0
  have hB1 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 1 v
      [.bvar 0, .sort (.param 0)] (.bvar 1) (.sort (.param 0)) := by
    have h0 : VLookup [.bvar 0, .sort (.param 0)] 1 ((VExpr.sort (.param 0)).liftN 2 0) :=
      .succ .zero
    simpa [HasTypeCastB, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
        (oneCtor := fun _ _ _ _ _ _ => False) (U := 1) (v := v) h0
  have hIn : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 1 v
      [.sort (.param 0)] (.forallE (.bvar 0) (.bvar 1)) (.sort (.param 0)) :=
    HasTypeCastB.sort_equiv
      (.forallEDF (by dsimp [VLevel.eval]; omega) (by dsimp [VLevel.eval]; omega) hB0 hB1)
      ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩ Nat.zero_lt_one
      (fun w => by dsimp only [VLevel.eval]; by_cases h : w 0 = 0 <;> simp [h])
      (by dsimp only [VLevel.eval]; by_cases h : v 0 = 0 <;> simp [h] <;> omega)
  exact .forallEDF (by dsimp [VLevel.eval]; omega) (by dsimp [VLevel.eval]; omega) hS hIn

private theorem boolRecTy_hasTypeCastB {bud : VBudget} {env : Spec.VEnv}
    {v : Nat → Nat} (hu : v 0 ≤ 6)
    (hBT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 1 v []
      (.const vNameBool []) (.sort (.succ .zero)))
    (hFT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 1 v []
      (.const vNameBoolFalse []) (.const vNameBool []))
    (hTT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 1 v []
      (.const vNameBoolTrue []) (.const vNameBool []))
    (hcl : env.Closed) :
    HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 1 v [] vBoolRecTyW
      (.sort (.imax (.max (.succ .zero) (.succ (.param 0))) (.param 0))) := by
  let oc := fun (_ : VName) (_ _ _ _ _ : Nat) => False
  have hSu : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v Γ
      (.sort (.param 0)) (.sort (.succ (.param 0))) := fun _ =>
    .sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _) (by dsimp [VLevel.eval]; omega)
  have hMotTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v []
      (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
    .forallEDF (by dsimp [VLevel.eval]; decide) (by dsimp [VLevel.eval]; omega) hBT (hSu _)
  have hMotTy' : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v []
      (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.sort (.max (.succ .zero) (.succ (.param 0)))) :=
    HasTypeCastB.sort_equiv hMotTy ⟨trivial, Nat.zero_lt_one⟩ ⟨trivial, Nat.zero_lt_one⟩
      (fun w => by simp [VLevel.eval])
      (by
        dsimp only [VLevel.eval]
        by_cases h : v 0 + 1 = 0
        · omega
        · simp only [h, ↓reduceIte, Nat.max_def]; split <;> omega)
  let Mty : VExpr := .forallE (.const vNameBool []) (.sort (.param 0))
  have hLift : ∀ {Γ Δ0 e A}, HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v Γ e A →
      e.ClosedN 0 → A.ClosedN 0 →
      HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v (Δ0 ++ Γ) e A := by
    intro Γ Δ0 e A h he hA
    have h1 := h.liftN hcl (fun h => False.elim h) (CtxLift.zero (Δ := Δ0) rfl)
    rwa [VExpr.liftN_closed he, VExpr.liftN_closed hA] at h1
  have hM0 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [Mty] (.bvar 0) Mty := by
    have h0 : VLookup [Mty] 0 (Mty.liftN 1 0) := .zero
    simpa [HasTypeCastB, Mty, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (oneCtor := oc)
        (U := 1) (v := v) h0
  have hAppF : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [Mty]
      (.app (.bvar 0) (.const vNameBoolFalse [])) (.sort (.param 0)) := by
    have hF1 := hLift (Δ0 := [Mty]) hFT trivial trivial
    simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hM0 hF1
  let mfTy : VExpr := .app (.bvar 0) (.const vNameBoolFalse [])
  have hM1 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mfTy, Mty] (.bvar 1) Mty := by
    have h0 : VLookup [mfTy, Mty] 1 (Mty.liftN 2 0) := .succ .zero
    simpa [HasTypeCastB, Mty, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (oneCtor := oc)
        (U := 1) (v := v) h0
  have hAppT : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mfTy, Mty]
      (.app (.bvar 1) (.const vNameBoolTrue [])) (.sort (.param 0)) := by
    have hT2 := hLift (Δ0 := [mfTy, Mty]) hTT trivial trivial
    simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hM1 hT2
  let mtTy : VExpr := .app (.bvar 1) (.const vNameBoolTrue [])
  have hB3 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mtTy, mfTy, Mty]
      (.const vNameBool []) (.sort (.succ .zero)) :=
    hLift (Δ0 := [mtTy, mfTy, Mty]) hBT trivial trivial
  have hM3 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [.const vNameBool [], mtTy, mfTy, Mty]
      (.bvar 3) Mty := by
    have h0 : VLookup [.const vNameBool [], mtTy, mfTy, Mty] 3 (Mty.liftN 4 0) :=
      .succ (.succ (.succ .zero))
    simpa [HasTypeCastB, Mty, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (oneCtor := oc)
        (U := 1) (v := v) h0
  have hBv0 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [.const vNameBool [], mtTy, mfTy, Mty]
      (.bvar 0) (.const vNameBool []) := by
    have h0 : VLookup [.const vNameBool [], mtTy, mfTy, Mty] 0
        ((VExpr.const vNameBool []).liftN 1 0) := .zero
    simpa [HasTypeCastB, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (oneCtor := oc)
        (U := 1) (v := v) h0
  have hAppX : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [.const vNameBool [], mtTy, mfTy, Mty]
      (.app (.bvar 3) (.bvar 0)) (.sort (.param 0)) := by
    simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hM3 hBv0
  have hPi3 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mtTy, mfTy, Mty]
      (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0))) (.sort (.param 0)) :=
    HasTypeCastB.sort_equiv
      (.forallEDF (by dsimp [VLevel.eval]; decide) (by dsimp [VLevel.eval]; omega) hB3 hAppX)
      ⟨trivial, Nat.zero_lt_one⟩ Nat.zero_lt_one
      (fun w => by
        dsimp only [VLevel.eval]; by_cases h : w 0 = 0
        · simp [h]
        · simp only [h, ↓reduceIte, Nat.max_def]; split <;> omega)
      (by
        dsimp only [VLevel.eval]; by_cases h : v 0 = 0
        · simp [h]
        · simp only [h, ↓reduceIte, Nat.max_def]; split <;> omega)
  have hPi2 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mfTy, Mty]
      (.forallE mtTy (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0))))
      (.sort (.param 0)) :=
    HasTypeCastB.sort_equiv
      (.forallEDF (by dsimp [VLevel.eval]; omega) (by dsimp [VLevel.eval]; omega) hAppT hPi3)
      ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩ Nat.zero_lt_one
      (fun w => by dsimp only [VLevel.eval]; by_cases h : w 0 = 0 <;> simp [h])
      (by dsimp only [VLevel.eval]; by_cases h : v 0 = 0 <;> simp [h] <;> omega)
  have hPi1 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [Mty]
      (.forallE mfTy (.forallE mtTy (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))
      (.sort (.param 0)) :=
    HasTypeCastB.sort_equiv
      (.forallEDF (by dsimp [VLevel.eval]; omega) (by dsimp [VLevel.eval]; omega) hAppF hPi2)
      ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩ Nat.zero_lt_one
      (fun w => by dsimp only [VLevel.eval]; by_cases h : w 0 = 0 <;> simp [h])
      (by dsimp only [VLevel.eval]; by_cases h : v 0 = 0 <;> simp [h] <;> omega)
  exact .forallEDF
    (by simp only [VLevel.eval, Nat.max_def]; split <;> omega)
    (by dsimp [VLevel.eval]; omega) hMotTy' hPi1

private theorem boolRecTy_hasType13 {env : Spec.VEnv} (hcl : env.Closed)
    (hBT : env.HasType 1 [] (.const vNameBool []) (.sort (.succ .zero)))
    (hFT : env.HasType 1 [] (.const vNameBoolFalse []) (.const vNameBool []))
    (hTT : env.HasType 1 [] (.const vNameBoolTrue []) (.const vNameBool [])) :
    env.IsType 1 [] vBoolRecTyW := by
  have hLift : ∀ {Γ Δ0 e A}, env.HasType 1 Γ e A → e.ClosedN 0 → A.ClosedN 0 →
      env.HasType 1 (Δ0 ++ Γ) e A := by
    intro Γ Δ0 e A h he hA
    have h1 := h.liftN hcl (CtxLift.zero (Δ := Δ0) rfl)
    rwa [VExpr.liftN_closed he, VExpr.liftN_closed hA] at h1
  let Mty : VExpr := .forallE (.const vNameBool []) (.sort (.param 0))
  let mfTy : VExpr := .app (.bvar 0) (.const vNameBoolFalse [])
  let mtTy : VExpr := .app (.bvar 1) (.const vNameBoolTrue [])
  have hSu : ∀ Γ, env.HasType 1 Γ (.sort (.param 0)) (.sort (.succ (.param 0))) := fun _ =>
    .sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)
  have hMotTy : env.HasType 1 [] Mty (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
    .forallEDF hBT (hSu _)
  have hM0 : env.HasType 1 [Mty] (.bvar 0) Mty := by
    have h0 : VLookup [Mty] 0 (Mty.liftN 1 0) := .zero
    simpa [VEnv.HasType, Mty, VExpr.liftN] using Spec.VEnv.IsDefEq.bvar (env := env) (U := 1) h0
  have hAppF : env.HasType 1 [Mty] mfTy (.sort (.param 0)) := by
    simpa [VEnv.HasType, mfTy, VExpr.inst] using
      Spec.VEnv.IsDefEq.appDF hM0 (hLift (Δ0 := [Mty]) hFT trivial trivial)
  have hM1 : env.HasType 1 [mfTy, Mty] (.bvar 1) Mty := by
    have h0 : VLookup [mfTy, Mty] 1 (Mty.liftN 2 0) := .succ .zero
    simpa [VEnv.HasType, Mty, VExpr.liftN] using Spec.VEnv.IsDefEq.bvar (env := env) (U := 1) h0
  have hAppT : env.HasType 1 [mfTy, Mty] mtTy (.sort (.param 0)) := by
    simpa [VEnv.HasType, mtTy, VExpr.inst] using
      Spec.VEnv.IsDefEq.appDF hM1 (hLift (Δ0 := [mfTy, Mty]) hTT trivial trivial)
  have hM3 : env.HasType 1 [.const vNameBool [], mtTy, mfTy, Mty] (.bvar 3) Mty := by
    have h0 : VLookup [.const vNameBool [], mtTy, mfTy, Mty] 3 (Mty.liftN 4 0) :=
      .succ (.succ (.succ .zero))
    simpa [VEnv.HasType, Mty, VExpr.liftN] using Spec.VEnv.IsDefEq.bvar (env := env) (U := 1) h0
  have hBv0 : env.HasType 1 [.const vNameBool [], mtTy, mfTy, Mty] (.bvar 0)
      (.const vNameBool []) := by
    have h0 : VLookup [.const vNameBool [], mtTy, mfTy, Mty] 0
        ((VExpr.const vNameBool []).liftN 1 0) := .zero
    simpa [VEnv.HasType, VExpr.liftN] using Spec.VEnv.IsDefEq.bvar (env := env) (U := 1) h0
  have hAppX : env.HasType 1 [.const vNameBool [], mtTy, mfTy, Mty]
      (.app (.bvar 3) (.bvar 0)) (.sort (.param 0)) := by
    simpa [VEnv.HasType, VExpr.inst] using Spec.VEnv.IsDefEq.appDF hM3 hBv0
  have hPi3 :=
    Spec.VEnv.IsDefEq.forallEDF (hLift (Δ0 := [mtTy, mfTy, Mty]) hBT trivial trivial) hAppX
  have hPi2 := Spec.VEnv.IsDefEq.forallEDF hAppT hPi3
  have hPi1 := Spec.VEnv.IsDefEq.forallEDF hAppF hPi2
  exact ⟨_, .forallEDF hMotTy hPi1⟩

private theorem lkenvBoolId_find_cases {nm : LkName} {ci : LkConstInfo}
    (hf : lkenvBoolId.find? nm = some ci) :
    (nm = lkNmMyId ∧ ci = lkMyIdEntry.2) ∨
    (nm = lkNmBool ∧ ci = .inductInfo
      { toConstantVal := ⟨lkNmBool, [], .sort (.succ .zero)⟩
        numParams := 0, numIndices := 0, all := [lkNmBool]
        ctors := [lkNmBoolFalse, lkNmBoolTrue]
        numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
        hasProjections := false, hasEta := false }) ∨
    (nm = lkNmBoolFalse ∧ ci = .ctorInfo
      { toConstantVal := ⟨lkNmBoolFalse, [], .const lkNmBool []⟩
        induct := lkNmBool, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }) ∨
    (nm = lkNmBoolTrue ∧ ci = .ctorInfo
      { toConstantVal := ⟨lkNmBoolTrue, [], .const lkNmBool []⟩
        induct := lkNmBool, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false }) ∨
    (nm = lkNmBoolRec ∧ ci = .recInfo
      { toConstantVal := ⟨lkNmBoolRec, [lkNmU], lkBoolRecTy⟩
        all := [lkNmBool], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
        rules := [], k := false, isUnsafe := false }) := by
  simp only [LkEnv.find?, lkenvBoolId, lkMyIdEntry, lkBoolEntries, List.find?_cons,
    List.find?_nil] at hf
  by_cases h0 : (lkNmMyId == nm) = true
  · rw [h0] at hf; simp only [Option.map_some, Option.some.injEq] at hf
    exact Or.inl ⟨(eq_of_beq h0).symm, hf.symm⟩
  · have h0f : (lkNmMyId == nm) = false := by cases h : (lkNmMyId == nm) <;> simp_all
    rw [h0f] at hf; dsimp only at hf
    by_cases h1 : (lkNmBool == nm) = true
    · rw [h1] at hf; simp only [Option.map_some, Option.some.injEq] at hf
      exact Or.inr (Or.inl ⟨(eq_of_beq h1).symm, hf.symm⟩)
    · have h1f : (lkNmBool == nm) = false := by cases h : (lkNmBool == nm) <;> simp_all
      rw [h1f] at hf; dsimp only at hf
      by_cases h2 : (lkNmBoolFalse == nm) = true
      · rw [h2] at hf; simp only [Option.map_some, Option.some.injEq] at hf
        exact Or.inr (Or.inr (Or.inl ⟨(eq_of_beq h2).symm, hf.symm⟩))
      · have h2f : (lkNmBoolFalse == nm) = false := by
          cases h : (lkNmBoolFalse == nm) <;> simp_all
        rw [h2f] at hf; dsimp only at hf
        by_cases h3 : (lkNmBoolTrue == nm) = true
        · rw [h3] at hf; simp only [Option.map_some, Option.some.injEq] at hf
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(eq_of_beq h3).symm, hf.symm⟩)))
        · have h3f : (lkNmBoolTrue == nm) = false := by
            cases h : (lkNmBoolTrue == nm) <;> simp_all
          rw [h3f] at hf; dsimp only at hf
          by_cases h4 : (lkNmBoolRec == nm) = true
          · rw [h4] at hf; simp only [Option.map_some, Option.some.injEq] at hf
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(eq_of_beq h4).symm, hf.symm⟩)))
          · have h4f : (lkNmBoolRec == nm) = false := by
              cases h : (lkNmBoolRec == nm) <;> simp_all
            rw [h4f] at hf; simp at hf

private theorem lkenvBoolId_noMultiFieldStruct : NoMultiFieldStruct lkenvBoolId :=
    fun {_ _ _ _} hf hc _ => by
  rcases lkenvBoolId_find_cases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  · injection h with hiv; subst hiv; simp at hc
  · cases h
  · cases h
  · cases h

private theorem vLevel_inst_params_w {U : Nat} :
    ∀ {l : VLevel}, l.WF U → l.inst (VLevel.params U) = l
  | .zero, _ => rfl
  | .succ l, h => congrArg VLevel.succ (vLevel_inst_params_w h)
  | .max _ _, ⟨h1, h2⟩ => by simp [VLevel.inst, vLevel_inst_params_w h1, vLevel_inst_params_w h2]
  | .imax _ _, ⟨h1, h2⟩ => by simp [VLevel.inst, vLevel_inst_params_w h1, vLevel_inst_params_w h2]
  | .param i, hi => by
    have hlt : i < (List.range U).length := by rw [List.length_range]; exact hi
    simp [VLevel.inst, VLevel.params, List.getD, List.getElem?_eq_getElem hlt]

private theorem boolIota_lam_inv {bud : VBudget} {env : Spec.VEnv}
    (hcl : env.Closed)
    (hBT : ∀ {v}, HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 1 v []
      (.const vNameBool []) (.sort (.succ .zero)))
    (hFT : ∀ {v}, HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 1 v []
      (.const vNameBoolFalse []) (.const vNameBool []))
    (hTT : ∀ {v}, HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 1 v []
      (.const vNameBoolTrue []) (.const vNameBool []))
    (hRecT : ∀ {v}, v 0 ≤ 6 →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 1 v []
        (.const vNameBool.mkRec [.param 0]) vBoolRecTyW)
    {df : VDefEq} {us : List Nat}
    (hmem : df ∈ vBoolDecl.iotaDefEqs) (hu : us.getD 0 0 ≤ 6) :
    let v := fun i => us.getD i 0
    (∀ A b, df.lhs = .lam A b →
      ∃ uA B, uA.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) df.uvars v [] A
          (.sort uA) ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) df.uvars v [A] b B) ∧
    (∀ A b, df.rhs = .lam A b →
      ∃ uA B, uA.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) df.uvars v [] A
          (.sort uA) ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) df.uvars v [A] b B) := by
  let oc := fun (_ : VName) (_ _ _ _ _ : Nat) => False
  let v := fun i => us.getD i 0
  have hv0 : v 0 ≤ 6 := hu
  have hIotaEq : vBoolDecl.iotaDefEqs =
      [ ⟨1,
          .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
            (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
              (.lam (.app (.bvar 1) (.const vNameBoolTrue []))
                (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
                  (.bvar 0)) (.const vNameBoolFalse [])))),
          .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
            (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
              (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) (.bvar 1))),
          .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
            (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
              (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
                (.app (.bvar 2) (.const vNameBoolFalse []))))⟩
      , ⟨1,
          .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
            (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
              (.lam (.app (.bvar 1) (.const vNameBoolTrue []))
                (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
                  (.bvar 0)) (.const vNameBoolTrue [])))),
          .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
            (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
              (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) (.bvar 0))),
          .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
            (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
              (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
                (.app (.bvar 2) (.const vNameBoolTrue []))))⟩ ] := rfl
  rw [hIotaEq] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  let Mty : VExpr := .forallE (.const vNameBool []) (.sort (.param 0))
  let mfTy : VExpr := .app (.bvar 0) (.const vNameBoolFalse [])
  let mtTy : VExpr := .app (.bvar 1) (.const vNameBoolTrue [])
  have hLift : ∀ {Δ0 e A}, HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [] e A →
      e.ClosedN 0 → A.ClosedN 0 →
      HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v Δ0 e A := by
    intro Δ0 e A h he hA
    have h1 := h.liftN hcl (fun h => False.elim h) (CtxLift.zero (Δ := Δ0) rfl)
    simp only [List.append_nil] at h1
    rwa [VExpr.liftN_closed he, VExpr.liftN_closed hA] at h1
  have hMotTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [] Mty
      (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
    .forallEDF (by dsimp [VLevel.eval]; decide) (by dsimp [VLevel.eval]; omega) hBT
      (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)
        (by dsimp [VLevel.eval]; omega))
  have hBim : (VLevel.imax (.succ .zero) (.succ (.param 0))).eval v ≤ 8 := by
    dsimp only [VLevel.eval]
    by_cases h : v 0 + 1 = 0
    · omega
    · simp only [h, ↓reduceIte, Nat.max_def]; split <;> omega
  have hM0 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [Mty] (.bvar 0) Mty := by
    have h0 : VLookup [Mty] 0 (Mty.liftN 1 0) := .zero
    simpa [HasTypeCastB, Mty, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (oneCtor := oc)
        (U := 1) (v := v) h0
  have hAppF : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [Mty] mfTy (.sort (.param 0)) := by
    simpa [HasTypeCastB, mfTy, VExpr.inst] using
      IsDefEqCastB.appDF hM0 (hLift hFT trivial trivial)
  have hM1 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mfTy, Mty] (.bvar 1) Mty := by
    have h0 : VLookup [mfTy, Mty] 1 (Mty.liftN 2 0) := .succ .zero
    simpa [HasTypeCastB, Mty, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (oneCtor := oc)
        (U := 1) (v := v) h0
  have hAppT : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mfTy, Mty] mtTy
      (.sort (.param 0)) := by
    simpa [HasTypeCastB, mtTy, VExpr.inst] using
      IsDefEqCastB.appDF hM1 (hLift hTT trivial trivial)
  have hRec3 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mtTy, mfTy, Mty]
      (.const vNameBool.mkRec [.param 0]) vBoolRecTyW := by
    have hclR : vBoolRecTyW.ClosedN 0 := by simp [vBoolRecTyW, VExpr.ClosedN]
    exact hLift (hRecT hv0) trivial hclR
  have hM2 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mtTy, mfTy, Mty] (.bvar 2) Mty := by
    have h0 : VLookup [mtTy, mfTy, Mty] 2 (Mty.liftN 3 0) := .succ (.succ .zero)
    simpa [HasTypeCastB, Mty, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (oneCtor := oc)
        (U := 1) (v := v) h0
  have hCf1 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mtTy, mfTy, Mty]
      (.bvar 1) (.app (.bvar 2) (.const vNameBoolFalse [])) := by
    have h0 : VLookup [mtTy, mfTy, Mty] 1 (mfTy.liftN 2 0) := .succ .zero
    simpa [HasTypeCastB, mfTy, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (oneCtor := oc)
        (U := 1) (v := v) h0
  have hCt0 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mtTy, mfTy, Mty]
      (.bvar 0) (.app (.bvar 2) (.const vNameBoolTrue [])) := by
    have h0 : VLookup [mtTy, mfTy, Mty] 0 (mtTy.liftN 1 0) := .zero
    simpa [HasTypeCastB, mtTy, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := fun k => k ≤ 8) (bud := bud) (env := env) (oneCtor := oc)
        (U := 1) (v := v) h0
  have hR1 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mtTy, mfTy, Mty]
      (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2))
      (.forallE (.app (.bvar 2) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 3) (.const vNameBoolTrue []))
          (.forallE (.const vNameBool []) (.app (.bvar 5) (.bvar 0))))) := by
    simpa [HasTypeCastB, vBoolRecTyW, VExpr.inst, VExpr.liftN] using IsDefEqCastB.appDF hRec3 hM2
  have hR2 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mtTy, mfTy, Mty]
      (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
      (.forallE (.app (.bvar 2) (.const vNameBoolTrue []))
        (.forallE (.const vNameBool []) (.app (.bvar 4) (.bvar 0)))) := by
    simpa [HasTypeCastB, VExpr.inst, VExpr.liftN] using IsDefEqCastB.appDF hR1 hCf1
  have hR3 : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mtTy, mfTy, Mty]
      (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0))) := by
    simpa [HasTypeCastB, VExpr.inst, VExpr.liftN] using IsDefEqCastB.appDF hR2 hCt0
  rcases hmem with rfl | rfl
  · refine ⟨fun A b hEq => ?_, fun A b hEq => ?_⟩
    · injection hEq with hA hb; subst hA; subst hb
      have hApp : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mtTy, mfTy, Mty]
          (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const vNameBoolFalse []))
          (.app (.bvar 2) (.const vNameBoolFalse [])) := by
        simpa [HasTypeCastB, VExpr.inst, VExpr.liftN] using
          IsDefEqCastB.appDF hR3 (hLift hFT trivial trivial)
      exact ⟨_, _, hBim, hMotTy,
        .lamDF (by dsimp [VLevel.eval]; omega) hAppF
          (.lamDF (by dsimp [VLevel.eval]; omega) hAppT hApp)⟩
    · injection hEq with hA hb; subst hA; subst hb
      exact ⟨_, _, hBim, hMotTy,
        .lamDF (by dsimp [VLevel.eval]; omega) hAppF
          (.lamDF (by dsimp [VLevel.eval]; omega) hAppT hCf1)⟩
  · refine ⟨fun A b hEq => ?_, fun A b hEq => ?_⟩
    · injection hEq with hA hb; subst hA; subst hb
      have hApp : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 v [mtTy, mfTy, Mty]
          (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const vNameBoolTrue []))
          (.app (.bvar 2) (.const vNameBoolTrue [])) := by
        simpa [HasTypeCastB, VExpr.inst, VExpr.liftN] using
          IsDefEqCastB.appDF hR3 (hLift hTT trivial trivial)
      exact ⟨_, _, hBim, hMotTy,
        .lamDF (by dsimp [VLevel.eval]; omega) hAppF
          (.lamDF (by dsimp [VLevel.eval]; omega) hAppT hApp)⟩
    · injection hEq with hA hb; subst hA; subst hb
      exact ⟨_, _, hBim, hMotTy,
        .lamDF (by dsimp [VLevel.eval]; omega) hAppF
          (.lamDF (by dsimp [VLevel.eval]; omega) hAppT hCt0)⟩

private theorem envBoolId_wf_and_model :
    WFStd3CastB (fun k => k ≤ 8) budBoolId budBoolId envBoolId (fun _ _ _ _ _ _ => False) ∧
    envBoolId.WF ∧
    (∃ M, DEnvModel boundedHierarchy8 budBoolId envBoolId M ∧
      M vNameBool [] = dBoolVal boundedHierarchy8 ∧
      M vNameBoolFalse [] = dBoolFalseVal boundedHierarchy8 ∧
      M vNameBoolTrue [] = dBoolTrueVal boundedHierarchy8 ∧
      M vNameMyId [0] =
        dLam boundedHierarchy8 (dU boundedHierarchy8 0 (by decide))
          (fun A => dLam boundedHierarchy8 A (fun a => a))) ∧
    (∀ {e : Spec.VEnv}, e.HasType 1 [] vMyIdTy (.sort (.imax (.succ (.param 0)) (.param 0)))) := by
  let oc := fun (_ : VName) (_ _ _ _ _ : Nat) => False
  let bud1 := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vBoolDecl (fun _ => True)
  have hneBR : vNameBool ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"
  have hneFR : vNameBoolFalse ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneTR : vNameBoolTrue ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneIB : vNameMyId ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
  have hneIF : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have hneIT : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hneIR : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  have hwfbB : InductWFB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty vBoolDecl (fun _ => True) :=
    vBoolDecl_wfb_of_fresh (by decide) rfl rfl rfl rfl
  have hwf1 : WFStd3CastB (fun k => k ≤ 8) bud1 bud1 envBoolOnly (fun _ _ _ _ _ _ => False) :=
    vBoolDecl_hoc_false ▸ WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h))
      (AddDeclCastB.induct hwfbB vBoolDecl_respectsStdHooks)
  have hfreshId : envBoolOnly.constants vNameMyId = none := by
    rw [envBoolOnly_consts]; simp [hneIR, hneIT, hneIF, hneIB]
  have hRespId : RespectsStdHooks (.defn vNameMyId 1 vMyIdTy vMyIdVal) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro hm; simp only [declDeclaredNames, List.mem_singleton] at hm)
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_mkStr2 "myId" "Quot" "mk")
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
  have hC1 : ∀ c us, c ≠ vNameMyId → budBoolId.okConst c us → bud1.okConst c us :=
      fun c us hne h => by
    rcases h with rfl | rfl | rfl | ⟨rfl, hu⟩ | ⟨hEq, _⟩
    · simp [bud1, addInductBudget, VInductDecl.indNames, vBoolDecl]
    · simp [bud1, addInductBudget, VInductDecl.indNames, vBoolDecl]
    · simp [bud1, addInductBudget, VInductDecl.indNames, vBoolDecl]
    · dsimp only [bud1, addInductBudget, VInductDecl.indNames, vBoolDecl]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
        hneBR.symm, hneFR.symm, hneTR.symm, or_self, ↓reduceIte, elimUnivOfRec]
      exact ⟨trivial, by simpa [List.getD] using Nat.le_trans hu (by decide)⟩
    · exact absurd hEq hne
  have hD1 : ∀ df us, df ≠ vMyIdDf → budBoolId.okDefEq df us → bud1.okDefEq df us :=
      fun df us hne h => by
    rcases h with ⟨hmem, hu⟩ | ⟨hEq, _⟩
    · dsimp only [bud1, addInductBudget]; rw [ite_eq_left (Or.inl hmem)]
      exact ⟨trivial, by
        simpa [elimUnivOfRec, vBoolDecl, List.getD] using Nat.le_trans hu (by decide)⟩
    · exact absurd hEq hne
  have hIdValOk : ∀ us, us.length = 1 →
      (budBoolId.okConst vNameMyId us ∨ budBoolId.okDefEq vMyIdDf us) →
      HasTypeB (fun k => k ≤ 8) bud1 envBoolOnly 1 (fun i => us.getD i 0) [] vMyIdVal vMyIdTy := by
    intro us hlen hor
    cases us with
    | nil => cases hlen
    | cons u rest =>
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
      subst hr
      have hu : u ≤ 6 := by
        rcases hor with hC | hD
        · rcases hC with h | h | h | ⟨h, _⟩ | ⟨_, hu⟩
          · exact absurd h hneIB
          · exact absurd h hneIF
          · exact absurd h hneIT
          · exact absurd h hneIR
          · simpa [List.getD_cons_zero] using hu
        · rcases hD with ⟨hmem, _⟩ | ⟨_, hu⟩
          · exact absurd hmem vMyIdDf_not_mem_boolIota
          · simpa [List.getD_cons_zero] using hu
      exact myId_hasTypeB hu
  have hAddId : AddDeclCastB (fun k => k ≤ 8) bud1 bud1 envBoolOnly oc
      (.defn vNameMyId 1 vMyIdTy vMyIdVal) budBoolId budBoolId envBoolId :=
    .defn hfreshId hRespId vMyIdTy_wf vMyIdVal_wf rfl rfl rfl
      (fun _ _ h => h) hC1 hD1 hD1
      (fun us hlen hor => isDefEqB_to_castB (hIdValOk us hlen hor))
      (fun us hlen hok => hIdValOk us hlen (Or.inr hok))
  have hocId : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.defn vNameMyId 1 vMyIdTy vMyIdVal) I np ni nf nrecs curIdx) =
      oc := by funext _ _ _ _ _ _; simp [DeclOneCtorField, oc]
  have hwf : WFStd3CastB (fun k => k ≤ 8) budBoolId budBoolId envBoolId oc :=
    hocId ▸ WFStd3CastB.decl hwf1 hAddId
  have hIdTy13_on : ∀ {e : Spec.VEnv},
      e.HasType 1 [] vMyIdTy (.sort (.imax (.succ (.param 0)) (.param 0))) := by
    intro e
    have hS : e.HasType 1 [] (.sort (.param 0)) (.sort (.succ (.param 0))) :=
      .sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)
    have hB0 : e.HasType 1 [.sort (.param 0)] (.bvar 0) (.sort (.param 0)) := by
      have h1 : VLookup [.sort (.param 0)] 0 ((VExpr.sort (.param 0)).liftN 1 0) := .zero
      simpa [VEnv.HasType, VExpr.liftN] using Spec.VEnv.IsDefEq.bvar (env := e) (U := 1) h1
    have hB1 : e.HasType 1 [.bvar 0, .sort (.param 0)] (.bvar 1) (.sort (.param 0)) := by
      have h1 : VLookup [.bvar 0, .sort (.param 0)] 1 ((VExpr.sort (.param 0)).liftN 2 0) :=
        .succ .zero
      simpa [VEnv.HasType, VExpr.liftN] using Spec.VEnv.IsDefEq.bvar (env := e) (U := 1) h1
    have hIn : e.HasType 1 [.sort (.param 0)] (.forallE (.bvar 0) (.bvar 1)) (.sort (.param 0)) :=
      .defeq (A := .sort (.imax (.param 0) (.param 0))) (B := .sort (.param 0))
        (.sortDF ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩ Nat.zero_lt_one
          (fun w => by dsimp only [VLevel.eval]; by_cases h : w 0 = 0 <;> simp [h]))
        (.forallEDF hB0 hB1)
    exact .forallEDF hS hIn
  have hWF13 : envBoolId.WF := by
    have hwfB13 : envBoolOnly.WF := .decl .empty (.induct hwfbB.wf)
    have hIdVal13 : envBoolOnly.HasType 1 [] vMyIdVal vMyIdTy :=
      (myId_hasTypeB (bud := bud1) (env := envBoolOnly) (u := 0) (by decide)).toIsDefEq
    exact .decl hwfB13 (.defn hfreshId hIdTy13_on hIdVal13 vMyIdTy_wf vMyIdVal_wf)
  obtain ⟨M1, hM1, _, hM1B, hM1F, hM1T⟩ := dEnvModel_addBool boundedHierarchy8
    envUsesOnlyDeclared_empty (dEnvModel_empty boundedHierarchy8 VBudget.empty) rfl rfl rfl rfl
    (okInd := fun _ => True)
  have hM2 := dEnvModel_addDefn boundedHierarchy8 hwf1.closed (envUsesOnlyDeclared_addInduct
    envUsesOnlyDeclared_empty hwfbB.wf) hM1 hfreshId rfl rfl hC1 hD1
    (fun us hlen hor => isDefEqB_to_castB (hIdValOk us hlen hor))
  have hM2B : (fun c us => if c = vNameMyId then
        dEval boundedHierarchy8 M1 (fun i => us.getD i 0) [] vMyIdVal else M1 c us)
      vNameBool [] = dBoolVal boundedHierarchy8 := by
    simp only [hneIB.symm, ↓reduceIte]; exact hM1B
  have hM2F : (fun c us => if c = vNameMyId then
        dEval boundedHierarchy8 M1 (fun i => us.getD i 0) [] vMyIdVal else M1 c us)
      vNameBoolFalse [] = dBoolFalseVal boundedHierarchy8 := by
    simp only [hneIF.symm, ↓reduceIte]; exact hM1F
  have hM2T : (fun c us => if c = vNameMyId then
        dEval boundedHierarchy8 M1 (fun i => us.getD i 0) [] vMyIdVal else M1 c us)
      vNameBoolTrue [] = dBoolTrueVal boundedHierarchy8 := by
    simp only [hneIT.symm, ↓reduceIte]; exact hM1T
  have hM2I : (fun c us => if c = vNameMyId then
        dEval boundedHierarchy8 M1 (fun i => us.getD i 0) [] vMyIdVal else M1 c us)
      vNameMyId [0] =
      dLam boundedHierarchy8 (dU boundedHierarchy8 0 (by decide))
        (fun A => dLam boundedHierarchy8 A (fun a => a)) := by
    simp only [↓reduceIte, vMyIdVal, dEval, VLevel.eval, List.getD_cons_zero,
      dSort_pos boundedHierarchy8 (by decide : (0 : Nat) ≤ 8)]
  exact ⟨hwf, hWF13, ⟨_, hM2, hM2B, hM2F, hM2T, hM2I⟩, hIdTy13_on⟩

private theorem envBoolId_inversions (hcl : envBoolId.Closed)
    (hBT : ∀ {U v}, HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      U v [] (.const vNameBool []) (.sort (.succ .zero)))
    (hFT : ∀ {U v}, HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      U v [] (.const vNameBoolFalse []) (.const vNameBool []))
    (hTT : ∀ {U v}, HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      U v [] (.const vNameBoolTrue []) (.const vNameBool []))
    (hRecT : ∀ {v}, v 0 ≤ 6 →
      HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False) 1 v []
        (.const vNameBool.mkRec [.param 0]) vBoolRecTyW) :
    DefEqsPiInvCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False) ∧
    DefEqsAppInvCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False) ∧
    DefEqsConstInvB budBoolId envBoolId ∧
    DefEqsSortInvCastB (fun k => k ≤ 8) budBoolId envBoolId ∧
    DefEqsLamInvCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False) ∧
    DefnConstImpliesDefEqB budBoolId envBoolId := by
  let oc := fun (_ : VName) (_ _ _ _ _ : Nat) => False
  have hneIB : vNameMyId ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
  have hneIF : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have hneIT : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hneIR : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  have hCI : envBoolId.constants vNameMyId = some ⟨1, vMyIdTy⟩ := by
    simp [envBoolId, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  have hDefEqCases : ∀ df us, envBoolId.defeqs df → budBoolId.okDefEq df us →
      (df ∈ vBoolDecl.iotaDefEqs ∧ us.getD 0 0 ≤ 6) ∨ (df = vMyIdDf ∧ us.getD 0 0 ≤ 6) :=
    fun _ _ _ h => h
  have hBoolIotaEq : vBoolDecl.iotaDefEqs =
      [ vBoolDecl.mkIotaDefEq 0 0 { name := vNameBool, indices := [], ctors :=
          [ { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
          , { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] } ] }
          { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
      , vBoolDecl.mkIotaDefEq 0 1 { name := vNameBool, indices := [], ctors :=
          [ { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
          , { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] } ] }
          { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] } ] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro df us hd _ hok
    rcases hDefEqCases df us hd hok with ⟨hmem, _⟩ | ⟨rfl, _⟩
    · rw [hBoolIotaEq] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  · intro df us hd _ hok
    rcases hDefEqCases df us hd hok with ⟨hmem, _⟩ | ⟨rfl, _⟩
    · rw [hBoolIotaEq] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  · intro df us hd _ hok
    rcases hDefEqCases df us hd hok with ⟨hmem, _⟩ | ⟨rfl, hu⟩
    · rw [hBoolIotaEq] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · refine ⟨fun c ls h => ?_, (fun _ _ h => by cases h)⟩
      injection h with h1 h2; subst h1; subst h2
      exact ⟨⟨1, vMyIdTy⟩, hCI, rfl,
        Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, by simpa [List.map_cons, List.getD_cons_zero, VLevel.eval] using hu⟩)))⟩
  · intro df us hd _ hok
    rcases hDefEqCases df us hd hok with ⟨hmem, _⟩ | ⟨rfl, _⟩
    · rw [hBoolIotaEq] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  · intro df us hd _ hok
    rcases hDefEqCases df us hd hok with ⟨hmem, hu⟩ | ⟨rfl, hu⟩
    · exact boolIota_lam_inv hcl hBT hFT hTT hRecT hmem hu
    · refine ⟨(fun _ _ h => by cases h), fun A b hEq => ?_⟩
      injection hEq with hA hb; subst hA; subst hb
      let v := fun i => us.getD i 0
      have hv0 : v 0 ≤ 6 := hu
      have hS : HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId oc 1 v []
          (.sort (.param 0)) (.sort (.succ (.param 0))) :=
        .sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)
          (by dsimp [VLevel.eval]; omega)
      have hB0 : HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId oc 1 v [.sort (.param 0)]
          (.bvar 0) (.sort (.param 0)) := by
        have h0 : VLookup [.sort (.param 0)] 0 ((VExpr.sort (.param 0)).liftN 1 0) := .zero
        simpa [HasTypeCastB, VExpr.liftN] using
          IsDefEqCastB.bvar (InBound := fun k => k ≤ 8) (bud := budBoolId) (env := envBoolId)
            (oneCtor := oc) (U := 1) (v := v) h0
      have hbv : HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId oc 1 v
          [.bvar 0, .sort (.param 0)] (.bvar 0) (.bvar 1) := by
        have h0 : VLookup [.bvar 0, .sort (.param 0)] 0 ((VExpr.bvar 0).liftN 1 0) := .zero
        simpa [HasTypeCastB, VExpr.liftN] using
          IsDefEqCastB.bvar (InBound := fun k => k ≤ 8) (bud := budBoolId) (env := envBoolId)
            (oneCtor := oc) (U := 1) (v := v) h0
      exact ⟨.succ (.param 0), .forallE (.bvar 0) (.bvar 1), by dsimp [VLevel.eval]; omega, hS,
        .lamDF (by dsimp [VLevel.eval]; omega) hB0 hbv⟩
  · intro nm uv val ty us hdf hokC
    rcases hdf with hOld | hEq
    · rcases hOld with hE | hI
      · rw [addInduct_prefix_defeqs] at hE; exact False.elim hE
      · have hI0 : vBoolDecl.allDefEqs = vBoolDecl.iotaDefEqs := rfl
        rw [hI0, hBoolIotaEq] at hI; simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
        rcases hI with h1 | h1 <;> cases h1
    · injection hEq with huv hL hV hT
      injection hL with hnm _; subst huv; subst hnm; subst hV; subst hT
      have hu : us.getD 0 0 ≤ 6 := by
        rcases hokC with h | h | h | ⟨h, _⟩ | ⟨_, hu⟩
        · exact absurd h hneIB
        · exact absurd h hneIF
        · exact absurd h hneIT
        · exact absurd h hneIR
        · exact hu
      exact Or.inr ⟨rfl, hu⟩

private theorem pair_mem_rawPi_carB_ex {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {a b : H.Val}
    (hm : H.mem (H.pair a b)
      (H.rawPi (H.insert (dBoolFalseVal H) (H.singleton (dBoolTrueVal H)))
        (fun _ => H.insert (dBoolFalseVal H) (H.singleton (dBoolTrueVal H))))) :
    ∃ x, H.mem x (H.insert (dBoolFalseVal H) (H.singleton (dBoolTrueVal H))) ∧
      a = H.singleton x := by
  have hsa : H.mem (H.singleton a) (H.pair a b) :=
    H.mem_insert.mpr (Or.inl rfl)
  obtain ⟨x, hx, z, _, hEq⟩ := (H.mem_rawPi.mp hm).1 (H.singleton a) hsa
  have hsx : H.mem (H.singleton x) (H.singleton a) :=
    hEq ▸ H.mem_insert.mpr (Or.inl rfl)
  exact ⟨x, hx, (H.mem_singleton.mp hsx).symm⟩

private theorem singleton_empty_not_mem_carB {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    ¬ H.mem (H.singleton H.empty)
        (H.insert (dBoolFalseVal H) (H.singleton (dBoolTrueVal H))) := by
  intro hm
  rcases H.mem_insert.mp hm with hF | hT
  · have h0 : H.mem (H.singleton (H.natVal 0)) (H.singleton H.empty) := by
      rw [hF]; exact H.mem_insert.mpr (Or.inl rfl)
    exact H.not_mem_empty (H.natVal 0) (H.mem_singleton.mp h0 ▸ H.mem_singleton.mpr rfl)
  · have hT' := H.mem_singleton.mp hT
    have h1 : H.mem (H.singleton (H.natVal 1)) (H.singleton H.empty) := by
      rw [hT']; exact H.mem_insert.mpr (Or.inl rfl)
    exact H.not_mem_empty (H.natVal 1) (H.mem_singleton.mp h1 ▸ H.mem_singleton.mpr rfl)

private theorem dType_false_not_mem_rawPi_carB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (d : Nat) (c p : H.Val) :
    ¬ H.mem (dType H false d c p)
        (H.rawPi (H.insert (dBoolFalseVal H) (H.singleton (dBoolTrueVal H)))
          (fun _ => H.insert (dBoolFalseVal H) (H.singleton (dBoolTrueVal H)))) := by
  intro hm
  obtain ⟨x, hx, hEq⟩ := pair_mem_rawPi_carB_ex H hm
  have h0 : H.mem (H.singleton (H.natVal 0)) (H.singleton x) :=
    hEq ▸ H.mem_insert.mpr (Or.inl rfl)
  have hxEq : x = H.singleton H.empty := (H.mem_singleton.mp h0).symm
  exact singleton_empty_not_mem_carB H (hxEq ▸ hx)

private theorem envBoolId_pi_dom_eq (hcl : envBoolId.Closed)
    {M2 : VName → List Nat → boundedHierarchy8.Val}
    (hM2 : DEnvModel boundedHierarchy8 budBoolId envBoolId M2)
    (hM2B : M2 vNameBool [] = dBoolVal boundedHierarchy8)
    (hM2F : M2 vNameBoolFalse [] = dBoolFalseVal boundedHierarchy8)
    (hM2T : M2 vNameBoolTrue [] = dBoolTrueVal boundedHierarchy8)
    (hM2I : M2 vNameMyId [0] =
      dLam boundedHierarchy8 (dU boundedHierarchy8 0 (by decide))
        (fun A => dLam boundedHierarchy8 A (fun a => a))) :
    ∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
      {fE piE : LkExpr} {subst : List LkExpr} {nm domE bodyE bi} {f A1 A2 B1 B2},
      domBoolId Δ fE → domBoolId Δ piE → (∀ a ∈ subst, domBoolId Δ a) →
      piE.instantiatePure 0 subst true = .forallE nm domE bodyE bi →
      TrExprCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False) lkenvBoolId
        lps v Δ fE f →
      TrExprCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False) lkenvBoolId
        lps v Δ (.forallE nm domE bodyE bi) (.forallE A1 B1) →
      HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx f (.forallE A1 B1) →
      HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx f (.forallE A2 B2) →
      ∃ uA, uA.eval v ≤ 8 ∧
        IsDefEqCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False)
          lps.length v Δ.toVCtx A1 A2 (.sort uA) := by
  intro lps v Δ fE piE subst nm domE bodyE bi f A1 A2 B1 B2 hFDom hPiDom _ hInst htrF htrPi hf1 _
  rcases hPiDom with ⟨rfl, hPiC⟩
  rcases hPiC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [LkExpr.instantiatePure] at hInst; split at hInst <;> cases hInst
  · simp only [LkExpr.instantiatePure] at hInst; split at hInst <;> cases hInst
  · simp only [LkExpr.instantiatePure] at hInst; split at hInst <;> cases hInst
  · simp only [LkExpr.instantiatePure] at hInst; split at hInst <;> cases hInst
  · simp only [LkExpr.instantiatePure] at hInst; split at hInst <;> cases hInst
  · simp only [LkExpr.instantiatePure] at hInst; split at hInst <;> cases hInst
  · -- Genuine `.forallE` case (`piE = lkBoolArrowBool = Bool → Bool`): `hInst` succeeds!
    have hInstB : lkBoolArrowBool.instantiatePure 0 subst true = lkBoolArrowBool := by
      simp [lkBoolArrowBool, LkExpr.instantiatePure]
    rw [hInstB] at hInst; cases hInst
    cases htrPi with | forallE htrD htrB =>
    cases htrD with | const hlD =>
    cases hlD
    cases htrB with | const hlB =>
    cases hlB
    dsimp only [lkNmBool] at hf1; rw [lkNameToVName_lkStrName1] at hf1
    have hMem := (dEval_sound boundedHierarchy8 hcl hM2 hf1 (ρ := []) .nil).2
    let H := boundedHierarchy8
    let carB := H.insert (dBoolFalseVal H) (H.singleton (dBoolTrueVal H))
    have hdtB : IsDType H (dBoolVal H) :=
      ⟨false, 0, carB, dBoolFalseVal H, rfl, H.mem_insert.mpr (Or.inl rfl),
       fun h => Bool.noConfusion h, fun _ hm => (H.mem_insert.mp hm).elim
         (fun h => H.pair_ne_empty _ _ h.symm)
         (fun h => H.pair_ne_empty _ _ (H.mem_singleton.mp h).symm)⟩
    have hNotPropB : ¬ ∀ x, H.mem x (effCar H (dBoolVal H)) → effIsProp H (dBoolVal H) := by
      intro hp
      have hp0 := hp (dBoolFalseVal H)
        (by dsimp only [dBoolVal]; rw [effCar_dType H hdtB]; exact H.mem_insert.mpr (Or.inl rfl))
      have hff : false = true := (dIsProp_dType H false 0 _ _).mp hp0.2
      cases hff
    have hCarPi : effCar H (dEval H M2 v [] (.forallE (.const vNameBool []) (.const vNameBool [])))
        = H.rawPi carB (fun _ => carB) := by
      change effCar H (dPi H (M2 vNameBool []) (fun _ => M2 vNameBool [])) = _
      rw [hM2B, effCar_dPi, dPi, ite_eq_right hNotPropB, dCar_dType]
      dsimp only [dBoolVal]; rw [effCar_dType H hdtB]
    change H.mem (dEval H M2 v [] f)
      (effCar H (dEval H M2 v [] (.forallE (.const vNameBool []) (.const vNameBool [])))) at hMem
    rw [hCarPi] at hMem
    rcases hFDom.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases htrF with | const hl =>
      cases hl; dsimp only [lkNmBool] at hMem; rw [lkNameToVName_lkStrName1] at hMem
      change H.mem (M2 vNameBool []) _ at hMem; rw [hM2B] at hMem
      exact False.elim (dType_false_not_mem_rawPi_carB H 0 _ _ hMem)
    · cases htrF with | const hl =>
      cases hl; dsimp only [lkNmBoolFalse] at hMem; rw [lkNameToVName_lkStrName2] at hMem
      change H.mem (M2 vNameBoolFalse []) _ at hMem; rw [hM2F] at hMem
      obtain ⟨x, _, hEq⟩ := pair_mem_rawPi_carB_ex H hMem
      have h0 : H.mem x H.empty := by
        change H.mem x (H.natVal 0); rw [hEq]; exact H.mem_singleton.mpr rfl
      exact False.elim (H.not_mem_empty x h0)
    · cases htrF with | const hl =>
      cases hl; dsimp only [lkNmBoolTrue] at hMem; rw [lkNameToVName_lkStrName2] at hMem
      change H.mem (M2 vNameBoolTrue []) _ at hMem; rw [hM2T] at hMem
      obtain ⟨x, hx, hEq⟩ := pair_mem_rawPi_carB_ex H hMem
      have h1 : H.mem x (H.singleton H.empty) := by
        change H.mem x (H.natVal 1); rw [hEq]; exact H.mem_singleton.mpr rfl
      have hxEq : x = H.empty := H.mem_singleton.mp h1
      rcases H.mem_insert.mp (hxEq ▸ hx) with h1 | h2
      · exact False.elim (H.pair_ne_empty _ _ h1.symm)
      · exact False.elim (H.pair_ne_empty _ _ (H.mem_singleton.mp h2).symm)
    · cases htrF with | const hl =>
      simp only [lkLevelsToVLevels, lkLevelToVLevel, Option.some.injEq] at hl
      subst hl
      dsimp only [lkNmMyId] at hMem; rw [lkNameToVName_lkStrName1] at hMem
      change H.mem (M2 vNameMyId [0]) _ at hMem; rw [hM2I] at hMem
      have hAllEmpty : ∀ A, H.mem A (effCar H (dU H 0 (by decide))) →
          dLam H A (fun a => a) = H.empty := fun A hA => by
        rw [effCar_dU H 0 (by decide)] at hA
        obtain ⟨d, rfl⟩ := (mem_dPropSet_iff H).mp hA
        unfold dLam; rw [ite_eq_left fun a ha => H.mem_singleton.mp (effCar_dProp H d ▸ ha)]
      have hLamEq : dLam H (dU H 0 (by decide)) (fun A => dLam H A fun a => a) = H.empty := by
        rw [dLam, ite_eq_left hAllEmpty]
      rw [hLamEq] at hMem
      have hApp := (H.mem_rawPi.mp hMem).2 (dBoolFalseVal H) (H.mem_insert.mpr (Or.inl rfl))
      rw [H.rawApp_empty] at hApp
      rcases H.mem_insert.mp hApp with h1 | h2
      · exact False.elim (H.pair_ne_empty _ _ h1.symm)
      · exact False.elim (H.pair_ne_empty _ _ (H.mem_singleton.mp h2).symm)
    · cases htrF with | sort hl =>
      simp only [lkLevelToVLevel, Option.some.injEq] at hl; subst hl
      change H.mem (dSort H 0) _ at hMem
      rw [dSort_pos H (by decide : (0 : Nat) ≤ 8)] at hMem
      exact False.elim (dType_false_not_mem_rawPi_carB H 0 _ _ hMem)
    · cases htrF with | sort hl =>
      simp only [lkLevelToVLevel, Option.map_some, Option.some.injEq] at hl; subst hl
      change H.mem (dSort H 1) _ at hMem
      rw [dSort_pos H (by decide : (1 : Nat) ≤ 8)] at hMem
      exact False.elim (dType_false_not_mem_rawPi_carB H 0 _ _ hMem)
    · cases htrF with | forallE hD hB =>
      cases hD with | const hlD =>
      cases hlD; cases hB with | const hlB =>
      cases hlB
      dsimp only [lkNmBool] at hMem; rw [lkNameToVName_lkStrName1] at hMem
      change H.mem (dPi H (M2 vNameBool []) fun _ => M2 vNameBool []) _ at hMem
      rw [hM2B, dPi, ite_eq_right hNotPropB] at hMem
      exact False.elim (dType_false_not_mem_rawPi_carB H _ _ _ hMem)

/-- **Concrete `0`-Hypothesis Non-Vacuity Witness 1 (`nv_all_meta_boolId_sort8`)**:
On the genuine non-empty `(envBoolId, lkenvBoolId, budBoolId)` containing `Bool` (`Bool`,
`Bool.false`, `Bool.true`, `Bool.rec` + both iota rules) AND universe-polymorphic `def myId.{u}`
at `Sort 0..8` (`<= std3`), **jointly inhabits ALL 6 Wave-D/E meta structures** + live exercises:
1. `WFStd3CastB`, `TrEnvCastB`, `TrEnv'`,
2. `SfUnifiedCicMeta` (14/14 fields, live-exercising `delta_defn_castB` on `myId.{0}` AND
   `bool_true_no_us` on `Bool.true`),
3. `TcDeltaCastMeta` (3/3 fields),
4. `TcInferCastBMeta` (4/4 fields + `TcCastMeta` on 7-term `domBoolId` including real `.forallE`
   `lkBoolArrowBool := Bool → Bool`, non-vacuously proving `pi_dom_eq` via `DepthModel`),
5. `TcEnvProjCastBMeta` (5/5 fields across all 5 constants),
6. `TcDefEqStructCastBMetaCore` (8/8 fields + `TcCastMeta`),
7. Unconditional `pi_spine_bound` via `DepthModel` (`0` Church-Rosser, `0` `CtxWF`). -/
theorem nv_all_meta_boolId_sort8 :
    WFStd3CastB (fun k => k ≤ 8) budBoolId budBoolId envBoolId (fun _ _ _ _ _ _ => False) ∧
    TrEnvCastB (fun k => k ≤ 8) budBoolId budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      lkenvBoolId ∧
    TrEnv' lkenvBoolId envBoolId ∧
    SfUnifiedCicMeta (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False) lkenvBoolId ∧
    TcDeltaCastMeta (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False) lkenvBoolId ∧
    TcInferCastBMeta (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False) lkenvBoolId
      domBoolId ∧
    TcEnvProjCastBMeta (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      lkenvBoolId ∧
    TcDefEqStructCastBMetaCore (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      lkenvBoolId (fun _ => 0) ∧
    (∀ {U Γ T w}, w.eval (fun _ => 0) ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False) U (fun _ => 0)
        Γ T (.sort w) →
      ∃ d : Nat, PiSpineBoundCastB (fun k => k ≤ 8) budBoolId envBoolId
        (fun _ _ _ _ _ _ => False) U (fun _ => 0) d Γ T) ∧
    domBoolId .empty lkBoolArrowBool ∧
    IsDefEqCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.const vNameMyId [.zero]) (vMyIdVal.instL [.zero]) (vMyIdTy.instL [.zero]) ∧
    (∀ {U v Γ ls T},
      HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId (fun _ _ _ _ _ _ => False) U v Γ
        (.const vNameBoolTrue ls) T → ls = []) := by
  let oc := fun (_ : VName) (_ _ _ _ _ : Nat) => False
  have hIB : InBoundWf (fun k => k ≤ 8) := ⟨by decide, by decide, fun h12 h2 => Nat.le_trans h12 h2⟩
  have hneBF : vNameBool ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false"
  have hneBT : vNameBool ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true"
  have hneBR : vNameBool ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"
  have hneFT : vNameBoolFalse ≠ vNameBoolTrue := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneFR : vNameBoolFalse ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneTR : vNameBoolTrue ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneIB : vNameMyId ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
  have hneIF : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have hneIT : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hneIR : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  obtain ⟨hwf, hWF13, ⟨M2, hM2, hM2B, hM2F, hM2T, hM2I⟩, hIdTy13_on⟩ := envBoolId_wf_and_model
  have hcl := hwf.closed
  have hConstEq : ∀ c, envBoolId.constants c =
      if c = vNameMyId then some ⟨1, vMyIdTy⟩ else envBoolOnly.constants c := fun _ => rfl
  have hCB : envBoolId.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [hConstEq, ite_eq_right hneIB.symm, envBoolOnly_consts]; simp [hneBR, hneBT, hneBF]
  have hCF : envBoolId.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩ := by
    rw [hConstEq, ite_eq_right hneIF.symm, envBoolOnly_consts]; simp [hneFR, hneFT]
  have hCT : envBoolId.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    rw [hConstEq, ite_eq_right hneIT.symm, envBoolOnly_consts]; simp [hneTR]
  have hCR : envBoolId.constants vNameBool.mkRec = some ⟨1, vBoolRecTyW⟩ := by
    rw [hConstEq, ite_eq_right hneIR.symm, envBoolOnly_consts]; simp
  have hCI : envBoolId.constants vNameMyId = some ⟨1, vMyIdTy⟩ := by rw [hConstEq]; simp
  have hBT : ∀ {U v}, HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId oc U v []
      (.const vNameBool []) (.sort (.succ .zero)) := fun {_ _} =>
    .constDF hCB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (Or.inl rfl)
  have hFT : ∀ {U v}, HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId oc U v []
      (.const vNameBoolFalse []) (.const vNameBool []) := fun {_ _} =>
    .constDF hCF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (Or.inr (Or.inl rfl))
  have hTT : ∀ {U v}, HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId oc U v []
      (.const vNameBoolTrue []) (.const vNameBool []) := fun {_ _} =>
    .constDF hCT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (Or.inr (Or.inr (Or.inl rfl)))
  have hRecT : ∀ {v}, v 0 ≤ 6 →
      HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId oc 1 v []
        (.const vNameBool.mkRec [.param 0]) vBoolRecTyW := fun {v} hv0 => by
    have hwfL : ∀ x ∈ ([VLevel.param 0] : List VLevel), x.WF 1 := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact Nat.zero_lt_one
    have hEqTy : vBoolRecTyW.instL [.param 0] = vBoolRecTyW := by
      simp [vBoolRecTyW, VExpr.instL, VLevel.inst]
    rw [← hEqTy]
    exact .constDF hCR rfl rfl hwfL hwfL (VLevel.listEquiv_refl _)
      (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, by simpa [List.map_cons, List.getD_cons_zero, VLevel.eval] using hv0⟩))))
  have hBT13 : ∀ {U}, envBoolId.HasType U [] (.const vNameBool []) (.sort (.succ .zero)) :=
    fun {_} => .constDF hCB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hFT13 : ∀ {U}, envBoolId.HasType U [] (.const vNameBoolFalse []) (.const vNameBool []) :=
    fun {_} => .constDF hCF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hTT13 : ∀ {U}, envBoolId.HasType U [] (.const vNameBoolTrue []) (.const vNameBool []) :=
    fun {_} => .constDF hCT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hLvU : lkLevelToVLevel [lkNmU] (.param lkNmU) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  have htrB :
      TrExprS envBoolId lkenvBoolId [] .empty (.const lkNmBool []) (.const vNameBool []) := by
    dsimp only [lkNmBool, vNameBool]; rw [← lkNameToVName_lkStrName1]; exact .const rfl
  have htrBoolRec : TrExprS envBoolId lkenvBoolId [lkNmU] .empty lkBoolRecTy vBoolRecTyW := by
    have htrB' : ∀ Δ, TrExprS envBoolId lkenvBoolId [lkNmU] Δ (.const lkNmBool [])
        (.const vNameBool []) := fun _ => by
      dsimp only [lkNmBool, vNameBool]; rw [← lkNameToVName_lkStrName1]; exact .const rfl
    have htrBF' : ∀ Δ, TrExprS envBoolId lkenvBoolId [lkNmU] Δ (.const lkNmBoolFalse [])
        (.const vNameBoolFalse []) := fun _ => by
      dsimp only [lkNmBoolFalse, vNameBoolFalse]; rw [← lkNameToVName_lkStrName2]; exact .const rfl
    have htrBT' : ∀ Δ, TrExprS envBoolId lkenvBoolId [lkNmU] Δ (.const lkNmBoolTrue [])
        (.const vNameBoolTrue []) := fun _ => by
      dsimp only [lkNmBoolTrue, vNameBoolTrue]; rw [← lkNameToVName_lkStrName2]; exact .const rfl
    exact .forallE (.forallE (htrB' _) (.sort hLvU))
      (.forallE (.app (.bvar rfl) (htrBF' _))
        (.forallE (.app (.bvar rfl) (htrBT' _))
          (.forallE (htrB' _) (.app (.bvar rfl) (.bvar rfl)))))
  have htrMyIdTy : TrExprS envBoolId lkenvBoolId [lkNmU] .empty lkMyIdTy vMyIdTy :=
    .forallE (.sort hLvU) (.forallE (.bvar rfl) (.bvar rfl))
  have htrMyIdVal : TrExprS envBoolId lkenvBoolId [lkNmU] .empty lkMyIdVal vMyIdVal :=
    .lam (.sort hLvU) (.lam (.bvar rfl) (.bvar rfl))
  have hConstsAll : ∀ (nm : LkName) (ci : LkConstInfo), lkenvBoolId.find? nm = some ci →
      ∃ vc : VConstant, envBoolId.constants (lkNameToVName nm) = some vc ∧
        ci.toConstantVal.levelParams.Nodup ∧ vc.uvars = ci.toConstantVal.levelParams.length ∧
        TrExprS envBoolId lkenvBoolId ci.toConstantVal.levelParams .empty
          ci.toConstantVal.type vc.type ∧
        (∀ us, us.length = vc.uvars → budBoolId.okConst (lkNameToVName nm) us →
          let v0 := fun i => us.getD i 0
          ∃ uTy, uTy.eval v0 ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId oc vc.uvars v0 [] vc.type
              (.sort uTy)) ∧
        envBoolId.IsType vc.uvars [] vc.type := by
    intro nm ci hf
    rcases lkenvBoolId_find_cases hf with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨⟨1, vMyIdTy⟩, by dsimp only [lkNmMyId]; rw [lkNameToVName_lkStrName1]; exact hCI,
        List.Pairwise.cons (fun _ h => nomatch h) .nil, rfl, htrMyIdTy, fun us _ hok => ?_,
        ⟨_, hIdTy13_on⟩⟩
      have hu : us.getD 0 0 ≤ 6 := by
        dsimp only [lkNmMyId] at hok; rw [lkNameToVName_lkStrName1] at hok
        rcases hok with h | h | h | ⟨h, _⟩ | ⟨_, hu⟩
        · exact absurd h hneIB
        · exact absurd h hneIF
        · exact absurd h hneIT
        · exact absurd h hneIR
        · exact hu
      exact ⟨_, by
        dsimp only [VLevel.eval]; by_cases h : us.getD 0 0 = 0
        · simp only [h, ↓reduceIte]; exact Nat.zero_le 8
        · simp only [h, ↓reduceIte, Nat.max_def]; split <;> omega,
        myIdTy_hasTypeCastB hu⟩
    · refine ⟨⟨0, .sort (.succ .zero)⟩,
        by dsimp only [lkNmBool]; rw [lkNameToVName_lkStrName1]; exact hCB,
        List.nodup_nil, rfl, .sort rfl, fun _ _ _ => ⟨.succ (.succ .zero),
          by dsimp [VLevel.eval]; decide,
          .sortDF trivial trivial (VLevel.equiv_refl _) (by dsimp [VLevel.eval]; decide)⟩,
        ⟨.succ (.succ .zero), .sortDF trivial trivial (VLevel.equiv_refl _)⟩⟩
    · refine ⟨⟨0, .const vNameBool []⟩,
        by dsimp only [lkNmBoolFalse]; rw [lkNameToVName_lkStrName2]; exact hCF,
        List.nodup_nil, rfl, htrB, fun _ _ _ => ⟨.succ .zero, by dsimp [VLevel.eval]; decide,
          hBT⟩, ⟨.succ .zero, hBT13⟩⟩
    · refine ⟨⟨0, .const vNameBool []⟩,
        by dsimp only [lkNmBoolTrue]; rw [lkNameToVName_lkStrName2]; exact hCT,
        List.nodup_nil, rfl, htrB, fun _ _ _ => ⟨.succ .zero, by dsimp [VLevel.eval]; decide,
          hBT⟩, ⟨.succ .zero, hBT13⟩⟩
    · refine ⟨⟨1, vBoolRecTyW⟩,
        by dsimp only [lkNmBoolRec]; rw [lkNameToVName_lkStrName2]; exact hCR,
        List.Pairwise.cons (fun _ h => nomatch h) .nil, rfl, htrBoolRec,
        fun us _ hok => ?_, boolRecTy_hasType13 hcl hBT13 hFT13 hTT13⟩
      have hu : us.getD 0 0 ≤ 6 := by
        dsimp only [lkNmBoolRec] at hok; rw [lkNameToVName_lkStrName2] at hok
        rcases hok with h | h | h | ⟨_, hu⟩ | ⟨h, _⟩
        · exact absurd h.symm hneBR
        · exact absurd h.symm hneFR
        · exact absurd h.symm hneTR
        · exact hu
        · exact absurd h.symm hneIR
      exact ⟨_, by
        dsimp only [VLevel.eval]; by_cases h : us.getD 0 0 = 0
        · simp only [h, ↓reduceIte]; exact Nat.zero_le 8
        · simp only [h, ↓reduceIte, Nat.max_def]; split <;> split <;> omega,
        boolRecTy_hasTypeCastB hu hBT hFT hTT hcl⟩
  have hTrCastB : TrEnvCastB (fun k => k ≤ 8) budBoolId budBoolId envBoolId oc lkenvBoolId := by
    refine ⟨hwf, fun nm ci hf => ?_, (fun h => Bool.noConfusion h), fun nm dv hfd _ => ?_⟩
    · obtain ⟨vc, hvc, hnd, huv, htrS, _, _⟩ := hConstsAll nm ci hf
      exact ⟨vc, hvc, hnd, huv, htrS⟩
    · unfold LkEnv.findDefn? at hfd
      cases hfl : lkenvBoolId.find? nm with
      | none => rw [hfl] at hfd; cases hfd
      | some ci =>
        rw [hfl] at hfd
        rcases lkenvBoolId_find_cases hfl with
          ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · injection hfd with hdv; subst hdv
          exact ⟨⟨1, vMyIdTy⟩, vMyIdVal,
            by dsimp only [lkNmMyId]; rw [lkNameToVName_lkStrName1]; exact hCI,
            htrMyIdVal, by dsimp only [lkNmMyId]; rw [lkNameToVName_lkStrName1]; exact Or.inr rfl⟩
        · cases hfd
        · cases hfd
        · cases hfd
        · cases hfd
  have hTrEnv' : TrEnv' lkenvBoolId envBoolId := by
    refine ⟨hWF13, fun nm ci hf => ?_, (fun h => Bool.noConfusion h), fun nm dv hfd hsafe => ?_⟩
    · obtain ⟨vc, hvc, hnd, huv, htrS, _, hIsTy⟩ := hConstsAll nm ci hf
      exact ⟨vc, hvc, hnd, huv, htrS, hIsTy⟩
    · obtain ⟨vc, val', hvc, htrVal, hdf⟩ := hTrCastB.defns_tr nm dv hfd hsafe
      have hEx := Spec.VEnv.IsDefEq.extra (U := vc.uvars) (Γ := []) hdf
        (by simp [VLevel.params]) (VLevel.params_wf vc.uvars)
      have hInst0 : ∀ e : VExpr, e.LevelWF vc.uvars → e.instL (VLevel.params vc.uvars) = e :=
        fun e hlw => by
          induction e with
          | bvar _ => rfl
          | sort l => simp [VExpr.instL, vLevel_inst_params_w hlw]
          | const c ls =>
            simp only [VExpr.instL]; congr 1
            induction ls with
            | nil => rfl
            | cons l rest ih =>
              simp only [List.map_cons, vLevel_inst_params_w (hlw l List.mem_cons_self),
                ih fun x hx => hlw x (List.mem_cons_of_mem _ hx)]
          | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
            simp [VExpr.instL, ih1 hlw.1, ih2 hlw.2]
      have hwfD := hcl.2 _ hdf
      rw [hInst0 _ hwfD.1.1, hInst0 _ hwfD.2.1.1, hInst0 _ hwfD.2.2.1] at hEx
      exact ⟨vc, val', hvc, htrVal, hEx⟩
  obtain ⟨hPiInv, hAppInv, hConstInv, hSortInv, hLamInv, hDefnBud⟩ :=
    envBoolId_inversions hcl hBT hFT hTT hRecT
  have hnm : NoMultiFieldStruct lkenvBoolId := lkenvBoolId_noMultiFieldStruct
  have hNoHP : ∀ sn iv, lkenvBoolId.find? sn = some (.inductInfo iv) → iv.hasProjections = false :=
      fun _ _ hf => by
    rcases lkenvBoolId_find_cases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · injection h with hiv; subst hiv; rfl
    · cases h
    · cases h
    · cases h
  have hNoEta : ∀ sn iv, lkenvBoolId.find? sn = some (.inductInfo iv) → iv.hasEta = false :=
      fun _ _ hf => by
    rcases lkenvBoolId_find_cases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · injection h with hiv; subst hiv; rfl
    · cases h
    · cases h
    · cases h
  have hSafe : ∀ nm dv, lkenvBoolId.findDefn? nm = some dv → dv.safety = .safeDef :=
      fun nm dv h => by
    unfold LkEnv.findDefn? at h
    cases hfl : lkenvBoolId.find? nm with
    | none => rw [hfl] at h; cases h
    | some ci =>
      rw [hfl] at h
      rcases lkenvBoolId_find_cases hfl with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · injection h with hdv; subst hdv; rfl
      · cases h
      · cases h
      · cases h
      · cases h
  have hNoLP : ∀ nm dv, lkenvBoolId.find? nm = some (.defnInfo dv) → lkExprNoLetProj dv.value :=
      fun _ _ h => by
    rcases lkenvBoolId_find_cases h with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩
    · injection h0 with hdv; subst hdv; trivial
    · cases h0
    · cases h0
    · cases h0
    · cases h0
  have hNoNat : envBoolId.constants vNameNat = none := by
    have h1 : vNameNat ≠ vNameMyId := VName.mkStr1_ne_of_ne (by decide)
    have h2 : vNameNat ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
    have h3 : vNameNat ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Nat" "Bool" "false"
    have h4 : vNameNat ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Nat" "Bool" "true"
    have h5 : vNameNat ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Nat" "Bool" "rec"
    rw [hConstEq, ite_eq_right h1, envBoolOnly_consts]; simp [h2, h3, h4, h5]
  have hNoNatZ : envBoolId.constants vNameNatZero = none := by
    have h1 : vNameNatZero ≠ vNameMyId := VName.mkStr2_ne_mkStr1 "Nat" "zero" "myId"
    have h2 : vNameNatZero ≠ vNameBool := VName.mkStr2_ne_mkStr1 "Nat" "zero" "Bool"
    have h3 : vNameNatZero ≠ vNameBoolFalse := VName.mkStr2_ne_of_fst_ne (by decide)
    have h4 : vNameNatZero ≠ vNameBoolTrue := VName.mkStr2_ne_of_fst_ne (by decide)
    have h5 : vNameNatZero ≠ vNameBool.mkRec := VName.mkStr2_ne_of_fst_ne (by decide)
    rw [hConstEq, ite_eq_right h1, envBoolOnly_consts]; simp [h2, h3, h4, h5]
  have hNoNatS : envBoolId.constants vNameNatSucc = none := by
    have h1 : vNameNatSucc ≠ vNameMyId := VName.mkStr2_ne_mkStr1 "Nat" "succ" "myId"
    have h2 : vNameNatSucc ≠ vNameBool := VName.mkStr2_ne_mkStr1 "Nat" "succ" "Bool"
    have h3 : vNameNatSucc ≠ vNameBoolFalse := VName.mkStr2_ne_of_fst_ne (by decide)
    have h4 : vNameNatSucc ≠ vNameBoolTrue := VName.mkStr2_ne_of_fst_ne (by decide)
    have h5 : vNameNatSucc ≠ vNameBool.mkRec := VName.mkStr2_ne_of_fst_ne (by decide)
    rw [hConstEq, ite_eq_right h1, envBoolOnly_consts]; simp [h2, h3, h4, h5]
  have hNoStr : envBoolId.constants vNameString = none := by
    have h1 : vNameString ≠ vNameMyId := VName.mkStr1_ne_of_ne (by decide)
    have h2 : vNameString ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
    have h3 : vNameString ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "String" "Bool" "false"
    have h4 : vNameString ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "String" "Bool" "true"
    have h5 : vNameString ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "String" "Bool" "rec"
    rw [hConstEq, ite_eq_right h1, envBoolOnly_consts]; simp [h2, h3, h4, h5]
  have hLit : StdLitPreludeOk budBoolId envBoolId :=
    ⟨fun h => False.elim (h.elim (fun h1 => h1 hNoNat)
        (fun h2 => h2.elim (fun h3 => h3 hNoNatZ) (fun h4 => h4 hNoNatS))),
     fun h => False.elim (h hNoStr),
     fun ci hc => by rw [hCT] at hc; injection hc with h; subst h; rfl⟩
  have hSfMeta := sfUnifiedCicMeta_of_wfStd3CastB_exact hIB hTrCastB hPiInv hAppInv hConstInv
    hSortInv hLamInv hDefnBud hTrEnv' hSafe hLit
    (fun h => nat_succ_arg_ty_of_absent hcl hAppInv hConstInv (fun h => False.elim h) hNoNatS h)
    hNoLP
  have hDeltaMeta := tcDeltaCastMeta_of_noMultiFieldStruct_exact hIB hwf hPiInv hAppInv hConstInv
    hSortInv hnm
  have hInferMeta : TcInferCastBMeta (fun k => k ≤ 8) budBoolId envBoolId oc lkenvBoolId
      domBoolId :=
    tcInferCastBMeta_of_wfStd3CastB_exact hIB hwf hPiInv hAppInv hConstInv hSortInv hLamInv
      (tr_defeq_castB_of_noMultiFieldStruct hnm)
      (envBoolId_pi_dom_eq hcl hM2 hM2B hM2F hM2T hM2I)
  have hProjMeta : TcEnvProjCastBMeta (fun k => k ≤ 8) budBoolId envBoolId oc lkenvBoolId :=
    tcEnvProjCastBMeta_of_noProj hnm hNoHP fun nm ci hf => by
      obtain ⟨vc, hvc, hnd, huv, htrS, hTy, _⟩ := hConstsAll nm ci hf
      refine ⟨vc, hvc, hnd, huv, fun us hlen hok => ⟨?_, hTy us hlen hok⟩⟩
      have hnlp : lkExprNoLetProj ci.toConstantVal.type := by
        rcases lkenvBoolId_find_cases hf with
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
      exact (trExprCastB_iff_trExprS_of_noLetProj hnlp).mpr htrS
  have hDefEqCore := tcDefEqStructCastBMetaCore_of_noEta_exact (v := fun _ => 0) hIB hwf hPiInv
    hAppInv hConstInv hSortInv hLamInv hnm hNoEta
  have hwf0 : ∀ l ∈ ([VLevel.zero] : List VLevel), l.WF 0 := fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; trivial
  have hId0Ty : HasTypeCastB (fun k => k ≤ 8) budBoolId envBoolId oc 0 (fun _ => 0) []
      (.const (lkNameToVName lkNmMyId) [.zero]) (vMyIdTy.instL [.zero]) := by
    dsimp only [lkNmMyId]; rw [lkNameToVName_lkStrName1]
    exact .constDF hCI rfl rfl hwf0 hwf0 (VLevel.listEquiv_refl _)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))))
  have hFindMyId : lkenvBoolId.find? lkNmMyId = some (.defnInfo
      { toConstantVal := ⟨lkNmMyId, [lkNmU], lkMyIdTy⟩
        value := lkMyIdVal, hints := .abbrevHint, safety := .safeDef, all := [lkNmMyId] }) := by
    simp [LkEnv.find?, lkenvBoolId, lkMyIdEntry, lkNmMyId]
  obtain ⟨r', _, _, htrR', hdeqR'⟩ := hSfMeta.delta_defn_castB (lps := []) (v := fun _ => 0)
    (nm := lkNmMyId) (us := [.zero]) (us' := [.zero]) hFindMyId rfl rfl hId0Ty
  have hrEq : r' = vMyIdVal.instL [.zero] := by
    have hInstLk : lkMyIdVal.instantiateLParamsPure [lkNmU] [.zero] =
        .lam .anonymous (.sort .zero) (.lam .anonymous (.bvar 0) (.bvar 0) .default) .default := by
      simp [lkMyIdVal, LkExpr.instantiateLParamsPure, LkLevel.substParams, LkLevel.structHasParam,
        lkLookupParam, lkNmU]
    rw [hInstLk] at htrR'
    cases htrR' with | lam hT1 hB1 =>
    cases hT1 with | sort hl0 =>
    simp only [lkLevelToVLevel, Option.some.injEq] at hl0; subst hl0
    cases hB1 with | lam hT2 hB2 =>
    cases hT2 with | bvar h1 =>
    simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar, Option.some.injEq] at h1; subst h1
    cases hB2 with | bvar h2 =>
    simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar, Option.some.injEq] at h2; subst h2
    rfl
  have hId0Eq : IsDefEqCastB (fun k => k ≤ 8) budBoolId envBoolId oc 0 (fun _ => 0) []
      (.const vNameMyId [.zero]) (vMyIdVal.instL [.zero]) (vMyIdTy.instL [.zero]) := by
    rw [← hrEq]; dsimp only [lkNmMyId] at hdeqR'; rwa [lkNameToVName_lkStrName1] at hdeqR'
  exact ⟨hwf, hTrCastB, hTrEnv', hSfMeta, hDeltaMeta, hInferMeta, hProjMeta, hDefEqCore,
    fun _ _ => pi_spine_bound_bounded8_of_dEnvModel hcl hM2,
    ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩, hId0Eq,
    fun h => hSfMeta.bool_true_no_us h⟩

/-! ## 2. Witness 2: `envNatBoolId` (`Nat` + `Bool` + `myId.{u}`, Live `StdNatPreludeOk`) -/

@[expose] def envNatOnly : Spec.VEnv := vNatDecl.addInduct Spec.VEnv.empty

@[expose] def envNatBool : Spec.VEnv := vBoolDecl.addInduct envNatOnly

@[expose] def envNatBoolId : Spec.VEnv :=
  (envNatBool.addConstRaw vNameMyId ⟨1, vMyIdTy⟩).addDefEq vMyIdDf

@[expose] def budNatBoolId : VBudget where
  okConst := fun c us =>
    c = vNameNat ∨ c = vNameNatZero ∨ c = vNameNatSucc ∨
    (c = vNameNat.mkRec ∧ us.getD 0 0 ≤ 6) ∨
    c = vNameBool ∨ c = vNameBoolFalse ∨ c = vNameBoolTrue ∨
    (c = vNameBool.mkRec ∧ us.getD 0 0 ≤ 6) ∨
    (c = vNameMyId ∧ us.getD 0 0 ≤ 6)
  okDefEq := fun df us =>
    (df ∈ vNatDecl.iotaDefEqs ∧ us.getD 0 0 ≤ 6) ∨
    (df ∈ vBoolDecl.iotaDefEqs ∧ us.getD 0 0 ≤ 6) ∨
    (df = vMyIdDf ∧ us.getD 0 0 ≤ 6)

private def vNatSuccMinorTyW : VExpr :=
  .forallE (.const vNameNat [])
    (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))

private def vNatRecTyW : VExpr :=
  .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
    (.forallE (.app (.bvar 0) (.const vNameNatZero []))
      (.forallE vNatSuccMinorTyW
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))))

private theorem vNatDecl_wf_empty : vNatDecl.WF Spec.VEnv.empty := by
  let natZeroCtor : VInductCtor :=
    { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] }
  let natSuccCtor : VInductCtor :=
    { name := vNameNatSucc, fields := [.const vNameNat []],
      fieldSorts := [.succ .zero], indices := [] }
  have hRecTrue : vNatDecl.isRec = true := by
    simp [VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, vNatDecl]
  have hRf0 : vNatDecl.recFieldsOf natZeroCtor = [] := rfl
  have hRf1 : vNatDecl.recFieldsOf natSuccCtor = [(0, [], 0, [])] := by
    simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
      VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl, natSuccCtor]
  have hNatSynth : vNatDecl.synthClosedBool = true := by
    have hNonRec : vNatDecl.isNonRecStruct = false := by
      simp [VInductDecl.isNonRecStruct, hRecTrue]
    have hUnit : vNatDecl.isUnitStruct = false := by
      simp [VInductDecl.isUnitStruct, hRecTrue]
    have hMinor : vNatDecl.minorTele =
        [vNatDecl.minorBase 0 natZeroCtor, (vNatDecl.minorBase 0 natSuccCtor).liftN 1 0] := rfl
    have hMinorBase0 : vNatDecl.minorBase 0 natZeroCtor =
        .app (.bvar 0) (.const vNameNatZero []) := rfl
    have hMinorBase1 : vNatDecl.minorBase 0 natSuccCtor =
        .forallE (.const vNameNat [])
          (.forallE (.app (.bvar 1) (.bvar 0))
            (.app (.bvar 2) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
      unfold VInductDecl.minorBase; rw [hRf1]; rfl
    have hIota : vNatDecl.iotaDefEqs =
        [vNatDecl.mkIotaDefEq 0 0
          { name := vNameNat, indices := [], ctors := [natZeroCtor, natSuccCtor] } natZeroCtor,
         vNatDecl.mkIotaDefEq 0 1
          { name := vNameNat, indices := [], ctors := [natZeroCtor, natSuccCtor] } natSuccCtor] :=
      rfl
    unfold VInductDecl.synthClosedBool
    rw [VInductDecl.allDefEqs, hIota]
    simp only [VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, hNonRec, hUnit, VInductDecl.recTypeExpr, VInductDecl.mkIotaDefEq,
      hMinor, hMinorBase0, hMinorBase1, hRf0, hRf1]
    decide
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := fun _ _ => rfl
    , params_wf := .nil
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by have := h.1 (fun _ => 0); cases this)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool hNatSynth }
  · simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero",
      VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ",
      VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"⟩,
      ⟨VName.mkStr2_ne_of_snd_ne (by decide), VName.mkStr2_ne_of_snd_ne (by decide)⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro it hit; simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil
  · intro it hit c hc; simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
    · have hNatTy : (vNatDecl.addIndTypes Spec.VEnv.empty).HasType 0 []
          (.const vNameNat []) (.sort (.succ .zero)) := by
        simpa [VEnv.HasType, VExpr.instL, VLevel.inst] using
          Spec.VEnv.IsDefEq.constDF (env := vNatDecl.addIndTypes Spec.VEnv.empty) (U := 0) (Γ := [])
            (ls1 := []) (ls2 := [])
            (by simp [VInductDecl.addIndTypes, vNatDecl, VEnv.addConstRaw,
              VInductDecl.indTypeExpr, VExpr.foralls] :
              (vNatDecl.addIndTypes Spec.VEnv.empty).constants vNameNat =
                some ⟨0, .sort (.succ .zero)⟩)
            rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      have hpos : vNatDecl.IsPosField 0 (.const vNameNat []) := by
        right
        simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
          VInductDecl.parseValidIndApp, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
          VInductDecl.indLvls, VLevel.params, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
          VInductDecl.numParams, VExpr.bvars, vNatDecl]
      exact ⟨.cons trivial (Or.inl (fun _ => Nat.le_refl _)) hNatTy hpos .nil,
        (fun _ h => nomatch h), .nil⟩

private theorem vNatDecl_respectsStdHooks : RespectsStdHooks (.induct vNatDecl) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro hm; simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vNatDecl,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm;
     rcases hm with h | h | h | h)
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Eq")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Eq")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Eq")
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Iff")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Iff")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Iff")
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Nonempty")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Nonempty")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Nonempty")
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Quot")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Quot")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Quot")
  · exact absurd h.symm (VName.mkStr1_ne_mkStr2 "Nat" "Quot" "mk")
  · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "False")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "False")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "False")

/-- **Concrete `0`-Hypothesis Non-Vacuity Witness 2 (`nv_nat_prelude_meta_sort8`)**:
On the genuine non-empty `envNatBoolId` containing `Nat` (`Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`
+ both iota rules) + `Bool` + universe-polymorphic `def myId.{u}` at `Sort 0..8` (`<= std3`),
proves with **`0` hypotheses** the exact 5 conjuncts:
1. `WFStd3CastB (fun k => k ≤ 8)` on `envNatBoolId`,
2. `StdNatPreludeOk budNatBoolId envNatBoolId`,
3. Live `HasTypeCastB ... (trNatLit 3) (.const vNameNat [])`,
4. Cumulative-budget `TcDeltaCastMeta` (3/3 fields on `lkenvBoolId` via
   `tcDeltaCastMeta_of_noMultiFieldStruct`),
5. **Unconditional `pi_spine_bound`** via `DepthModel` (`dEnvModel_addNat` + `dEnvModel_addBool` +
   `dEnvModel_addDefn`)! -/
theorem nv_nat_prelude_meta_sort8 :
    WFStd3CastB (fun k => k ≤ 8) budNatBoolId budNatBoolId envNatBoolId
      (fun _ _ _ _ _ _ => False) ∧
    StdNatPreludeOk budNatBoolId envNatBoolId ∧
    HasTypeCastB (fun k => k ≤ 8) budNatBoolId envNatBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (trNatLit 3) (.const vNameNat []) ∧
    (∃ budSubC budC : VBudget,
      (∀ c us, budNatBoolId.okConst c us → budC.okConst c us) ∧
      (∀ df us, budNatBoolId.okDefEq df us → budC.okDefEq df us) ∧
      WFStd3CastB (fun k => k ≤ 8) budSubC budC envNatBoolId (fun _ _ _ _ _ _ => False) ∧
      TcDeltaCastMeta (fun k => k ≤ 8) budC envNatBoolId (fun _ _ _ _ _ _ => False) lkenvBoolId) ∧
    (∀ {U Γ T w}, w.eval (fun _ => 0) ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) budNatBoolId envNatBoolId (fun _ _ _ _ _ _ => False)
        U (fun _ => 0) Γ T (.sort w) →
      ∃ d : Nat, PiSpineBoundCastB (fun k => k ≤ 8) budNatBoolId envNatBoolId
        (fun _ _ _ _ _ _ => False) U (fun _ => 0) d Γ T) := by
  let oc := fun (_ : VName) (_ _ _ _ _ : Nat) => False
  let budN := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vNatDecl (fun _ => True)
  let budNB := addInductBudget (InBound := fun k => k ≤ 8) budN vBoolDecl (fun _ => True)
  have hIB : InBoundWf (fun k => k ≤ 8) := ⟨by decide, by decide, fun h12 h2 => Nat.le_trans h12 h2⟩
  have hneNZ : vNameNat ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero"
  have hneNS : vNameNat ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ"
  have hneNR : vNameNat ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"
  have hneZS : vNameNatZero ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneZR : vNameNatZero ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneSR : vNameNatSucc ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneBF : vNameBool ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false"
  have hneBT : vNameBool ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true"
  have hneBR : vNameBool ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"
  have hneFT : vNameBoolFalse ≠ vNameBoolTrue := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneFR : vNameBoolFalse ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneTR : vNameBoolTrue ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hwfbN : InductWFB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty vNatDecl
      (fun _ => True) := by
    refine ⟨vNatDecl_wf_empty, fun us _ _ =>
      ⟨by dsimp [vNatDecl, VLevel.eval]; decide, .nil, ?_, ?_⟩⟩
    · intro it hit; simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; exact .nil
    · intro it hit c hc; simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨.nil, .nil⟩
      · have hNatTyB : HasTypeB (fun k => k ≤ 8)
            (addIndTypesBudget VBudget.empty vNatDecl (fun _ => True))
            (vNatDecl.addIndTypes Spec.VEnv.empty) 0 (fun i => us.getD i 0) []
            (.const vNameNat []) (.sort (.succ .zero)) := by
          simpa [HasTypeB, VExpr.instL, VLevel.inst] using
            IsDefEqB.constDF (InBound := fun k => k ≤ 8)
              (bud := addIndTypesBudget VBudget.empty vNatDecl (fun _ => True))
              (env := vNatDecl.addIndTypes Spec.VEnv.empty) (U := 0) (v := fun i => us.getD i 0)
              (Γ := []) (ls1 := []) (ls2 := [])
              (by simp [VInductDecl.addIndTypes, vNatDecl, VEnv.addConstRaw,
                VInductDecl.indTypeExpr, VExpr.foralls] :
                (vNatDecl.addIndTypes Spec.VEnv.empty).constants vNameNat =
                  some ⟨0, .sort (.succ .zero)⟩)
              rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
              (by simp [addIndTypesBudget, VInductDecl.indNames, vNatDecl])
        have hpos : vNatDecl.IsPosField 0 (.const vNameNat []) := by
          right
          simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
            VInductDecl.parseValidIndApp, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
            VInductDecl.indLvls, VLevel.params, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
            VInductDecl.numParams, VExpr.bvars, vNatDecl]
        exact ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) (by dsimp [VLevel.eval]; decide)
          hNatTyB hpos .nil, .nil⟩
  have hocN : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vNatDecl) I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by
    funext I np ni nf nrecs curIdx
    simp only [false_or, eq_iff_iff, iff_false]
    rintro ⟨it, c, hts, hct, _⟩
    dsimp [vNatDecl] at hts; injection hts with hiteq; subst hiteq; cases hct
  have hwfN : WFStd3CastB (fun k => k ≤ 8) budN budN envNatOnly (fun _ _ _ _ _ _ => False) :=
    hocN ▸ WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h))
      (AddDeclCastB.induct hwfbN vNatDecl_respectsStdHooks)
  have hNatNone : ∀ c, c ≠ vNameNat → c ≠ vNameNatZero → c ≠ vNameNatSucc → c ≠ vNameNat.mkRec →
      envNatOnly.constants c = none := fun c h1 h2 h3 h4 => by
    simp [envNatOnly, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, h1, h2, h3, h4, Spec.VEnv.empty]
  have hfB : envNatOnly.constants vNameBool = none := hNatNone _
    (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_mkStr2 "Bool" "Nat" "zero")
    (VName.mkStr1_ne_mkStr2 "Bool" "Nat" "succ") (VName.mkStr1_ne_mkStr2 "Bool" "Nat" "rec")
  have hfF : envNatOnly.constants vNameBoolFalse = none := hNatNone _
    (VName.mkStr2_ne_mkStr1 "Bool" "false" "Nat") (VName.mkStr2_ne_of_fst_ne (by decide))
    (VName.mkStr2_ne_of_fst_ne (by decide)) (VName.mkStr2_ne_of_fst_ne (by decide))
  have hfT : envNatOnly.constants vNameBoolTrue = none := hNatNone _
    (VName.mkStr2_ne_mkStr1 "Bool" "true" "Nat") (VName.mkStr2_ne_of_fst_ne (by decide))
    (VName.mkStr2_ne_of_fst_ne (by decide)) (VName.mkStr2_ne_of_fst_ne (by decide))
  have hfR : envNatOnly.constants vNameBool.mkRec = none := hNatNone _
    (VName.mkStr2_ne_mkStr1 "Bool" "rec" "Nat") (VName.mkStr2_ne_of_fst_ne (by decide))
    (VName.mkStr2_ne_of_fst_ne (by decide)) (VName.mkStr2_ne_of_fst_ne (by decide))
  have hwfbB : InductWFB (fun k => k ≤ 8) budN envNatOnly vBoolDecl (fun _ => True) :=
    vBoolDecl_wfb_of_fresh (by decide) hfB hfF hfT hfR
  have hwfNB : WFStd3CastB (fun k => k ≤ 8) budNB budNB envNatBool (fun _ _ _ _ _ _ => False) :=
    vBoolDecl_hoc_false ▸ WFStd3CastB.decl hwfN
      (AddDeclCastB.induct hwfbB vBoolDecl_respectsStdHooks)
  have hfreshId : envNatBool.constants vNameMyId = none := by
    have hIdNat : envNatOnly.constants vNameMyId = none := hNatNone _
      (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_mkStr2 "myId" "Nat" "zero")
      (VName.mkStr1_ne_mkStr2 "myId" "Nat" "succ") (VName.mkStr1_ne_mkStr2 "myId" "Nat" "rec")
    have h1 : vNameMyId ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
    have h2 : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
    have h3 : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
    have h4 : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
    simp [envNatBool, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vBoolDecl,
      VEnv.addConstRaw, h1, h2, h3, h4, hIdNat]
  have hRespId : RespectsStdHooks (.defn vNameMyId 1 vMyIdTy vMyIdVal) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro hm; simp only [declDeclaredNames, List.mem_singleton] at hm)
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_mkStr2 "myId" "Quot" "mk")
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
  have hC1 : ∀ c us, c ≠ vNameMyId → budNatBoolId.okConst c us → budNB.okConst c us :=
      fun c us hne h => by
    rcases h with rfl | rfl | rfl | ⟨rfl, hu⟩ | rfl | rfl | rfl | ⟨rfl, hu⟩ | ⟨hEq, _⟩
    · have h1 : vNameNat ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
      have h2 : vNameNat ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Nat" "Bool" "false"
      have h3 : vNameNat ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Nat" "Bool" "true"
      have h4 : vNameNat ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Nat" "Bool" "rec"
      simp [budNB, budN, addInductBudget, VInductDecl.indNames, vBoolDecl, vNatDecl, h1, h2, h3, h4]
    · have h1 : vNameNatZero ≠ vNameBool := VName.mkStr2_ne_mkStr1 "Nat" "zero" "Bool"
      have h2 : vNameNatZero ≠ vNameBoolFalse := VName.mkStr2_ne_of_fst_ne (by decide)
      have h3 : vNameNatZero ≠ vNameBoolTrue := VName.mkStr2_ne_of_fst_ne (by decide)
      have h4 : vNameNatZero ≠ vNameBool.mkRec := VName.mkStr2_ne_of_fst_ne (by decide)
      simp [budNB, budN, addInductBudget, VInductDecl.indNames, vBoolDecl, vNatDecl, h1, h2, h3, h4]
    · have h1 : vNameNatSucc ≠ vNameBool := VName.mkStr2_ne_mkStr1 "Nat" "succ" "Bool"
      have h2 : vNameNatSucc ≠ vNameBoolFalse := VName.mkStr2_ne_of_fst_ne (by decide)
      have h3 : vNameNatSucc ≠ vNameBoolTrue := VName.mkStr2_ne_of_fst_ne (by decide)
      have h4 : vNameNatSucc ≠ vNameBool.mkRec := VName.mkStr2_ne_of_fst_ne (by decide)
      simp [budNB, budN, addInductBudget, VInductDecl.indNames, vBoolDecl, vNatDecl, h1, h2, h3, h4]
    · have h1 : vNameNat.mkRec ≠ vNameBool := VName.mkStr2_ne_mkStr1 "Nat" "rec" "Bool"
      have h2 : vNameNat.mkRec ≠ vNameBoolFalse := VName.mkStr2_ne_of_fst_ne (by decide)
      have h3 : vNameNat.mkRec ≠ vNameBoolTrue := VName.mkStr2_ne_of_fst_ne (by decide)
      have h4 : vNameNat.mkRec ≠ vNameBool.mkRec := VName.mkStr2_ne_of_fst_ne (by decide)
      dsimp only [budNB, budN, addInductBudget, VInductDecl.indNames, vBoolDecl, vNatDecl]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
        h1, h2, h3, h4, hneNR.symm, hneZR.symm, hneSR.symm, or_self, ↓reduceIte, elimUnivOfRec]
      exact ⟨trivial, by simpa [List.getD] using Nat.le_trans hu (by decide)⟩
    · simp [budNB, addInductBudget, VInductDecl.indNames, vBoolDecl]
    · simp [budNB, addInductBudget, VInductDecl.indNames, vBoolDecl]
    · simp [budNB, addInductBudget, VInductDecl.indNames, vBoolDecl]
    · dsimp only [budNB, addInductBudget, VInductDecl.indNames, vBoolDecl]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
        hneBR.symm, hneFR.symm, hneTR.symm, or_self, ↓reduceIte, elimUnivOfRec]
      exact ⟨trivial, by simpa [List.getD] using Nat.le_trans hu (by decide)⟩
    · exact absurd hEq hne
  have hD1 : ∀ df us, df ≠ vMyIdDf → budNatBoolId.okDefEq df us → budNB.okDefEq df us :=
      fun df us hne h => by
    rcases h with ⟨hmemN, hu⟩ | ⟨hmemB, hu⟩ | ⟨hEq, _⟩
    · dsimp only [budNB, budN, addInductBudget]
      by_cases hB : df ∈ vBoolDecl.iotaDefEqs ∨ df ∈ vBoolDecl.kDefEq?.toList
      · rw [ite_eq_left hB]
        exact ⟨trivial, by
          simpa [elimUnivOfRec, vBoolDecl, List.getD] using Nat.le_trans hu (by decide)⟩
      · rw [ite_eq_right hB]
        have hB2 : ¬ (df ∈ vBoolDecl.structEtaDefEq?.toList ∨ df ∈ vBoolDecl.projRedDefEqs ∨
            df ∈ vBoolDecl.unitEqDefEq?.toList) := by
          have h1 : vBoolDecl.structEtaDefEq? = none := by
            simp [VInductDecl.structEtaDefEq?, vBoolDecl]
          have h2 : vBoolDecl.projRedDefEqs = [] := rfl
          have h3 : vBoolDecl.unitEqDefEq? = none := rfl
          simp [h1, h2, h3]
        rw [ite_eq_right hB2, ite_eq_left (Or.inl hmemN)]
        exact ⟨trivial, by
          simpa [elimUnivOfRec, vNatDecl, List.getD] using Nat.le_trans hu (by decide)⟩
    · dsimp only [budNB, addInductBudget]; rw [ite_eq_left (Or.inl hmemB)]
      exact ⟨trivial, by
        simpa [elimUnivOfRec, vBoolDecl, List.getD] using Nat.le_trans hu (by decide)⟩
    · exact absurd hEq hne
  have hIdValOk : ∀ us, us.length = 1 →
      (budNatBoolId.okConst vNameMyId us ∨ budNatBoolId.okDefEq vMyIdDf us) →
      HasTypeB (fun k => k ≤ 8) budNB envNatBool 1 (fun i => us.getD i 0) [] vMyIdVal vMyIdTy := by
    intro us hlen hor
    cases us with
    | nil => cases hlen
    | cons u rest =>
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
      subst hr
      have hu : u ≤ 6 := by
        rcases hor with hC | hD
        · rcases hC with h | h | h | ⟨h, _⟩ | h | h | h | ⟨h, _⟩ | ⟨_, hu⟩
          · exact absurd h (VName.mkStr1_ne_of_ne (by decide))
          · exact absurd h (VName.mkStr1_ne_mkStr2 "myId" "Nat" "zero")
          · exact absurd h (VName.mkStr1_ne_mkStr2 "myId" "Nat" "succ")
          · exact absurd h (VName.mkStr1_ne_mkStr2 "myId" "Nat" "rec")
          · exact absurd h (VName.mkStr1_ne_of_ne (by decide))
          · exact absurd h (VName.mkStr1_ne_mkStr2 "myId" "Bool" "false")
          · exact absurd h (VName.mkStr1_ne_mkStr2 "myId" "Bool" "true")
          · exact absurd h (VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec")
          · simpa [List.getD_cons_zero] using hu
        · rcases hD with ⟨hmemN, _⟩ | ⟨hmemB, _⟩ | ⟨_, hu⟩
          · exfalso
            let natZeroC : VInductCtor :=
              { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] }
            let natSuccC : VInductCtor :=
              { name := vNameNatSucc, fields := [.const vNameNat []],
                fieldSorts := [.succ .zero], indices := [] }
            let natIt : VInductType :=
              { name := vNameNat, indices := [], ctors := [natZeroC, natSuccC] }
            have hIota : vNatDecl.iotaDefEqs =
                [vNatDecl.mkIotaDefEq 0 0 natIt natZeroC,
                 vNatDecl.mkIotaDefEq 0 1 natIt natSuccC] := rfl
            rw [hIota] at hmemN
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemN
            rcases hmemN with h1 | h1
            · have hL := congrArg VDefEq.lhs h1; cases hL
            · have hL := congrArg VDefEq.lhs h1; cases hL
          · exact absurd hmemB vMyIdDf_not_mem_boolIota
          · simpa [List.getD_cons_zero] using hu
      exact myId_hasTypeB hu
  have hAddId : AddDeclCastB (fun k => k ≤ 8) budNB budNB envNatBool oc
      (.defn vNameMyId 1 vMyIdTy vMyIdVal) budNatBoolId budNatBoolId envNatBoolId :=
    .defn hfreshId hRespId vMyIdTy_wf vMyIdVal_wf rfl rfl rfl
      (fun _ _ h => h) hC1 hD1 hD1
      (fun us hlen hor => isDefEqB_to_castB (hIdValOk us hlen hor))
      (fun us hlen hok => hIdValOk us hlen (Or.inr hok))
  have hocId : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.defn vNameMyId 1 vMyIdTy vMyIdVal) I np ni nf nrecs curIdx) =
      oc := by funext _ _ _ _ _ _; simp [DeclOneCtorField, oc]
  have hwf : WFStd3CastB (fun k => k ≤ 8) budNatBoolId budNatBoolId envNatBoolId oc :=
    hocId ▸ WFStd3CastB.decl hwfNB hAddId
  -- `StdNatPreludeOk budNatBoolId envNatBoolId`:
  have hLeN : envNatOnly.LE envNatBoolId :=
    Spec.VEnv.le_trans (VInductDecl.le_addInduct hwfbB.wf)
      ⟨(Spec.VEnv.le_addConstRaw hfreshId).1, fun _ hd => Or.inl hd⟩
  have hCN0 : envNatOnly.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    simp [envNatOnly, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, hneNR, hneNS, hneNZ, VInductDecl.indTypeExpr, VExpr.foralls]
  have hCZ0 : envNatOnly.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    simp [envNatOnly, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, hneZR, hneZS, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps,
      VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams]
  have hCS0 : envNatOnly.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    simp [envNatOnly, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, hneSR, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps,
      VExpr.bvars, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams]
  have hStdNat : StdNatPreludeOk budNatBoolId envNatBoolId := fun _ =>
    ⟨hLeN.1 _ _ hCN0, Or.inl rfl, hLeN.1 _ _ hCZ0, Or.inr (Or.inl rfl),
     hLeN.1 _ _ hCS0, Or.inr (Or.inr (Or.inl rfl))⟩
  have hLit3 : HasTypeCastB (fun k => k ≤ 8) budNatBoolId envNatBoolId oc 0 (fun _ => 0) []
      (trNatLit 3) (.const vNameNat []) :=
    nat_lit_ty_of_stdNat hStdNat (by rw [hLeN.1 _ _ hCN0]; intro h; cases h) 3 (fun _ => 0)
  obtain ⟨budSubC, budC, hC, hD, _, hwfC, hDeltaC⟩ :=
    tcDeltaCastMeta_of_noMultiFieldStruct hIB hwf lkenvBoolId_noMultiFieldStruct
  -- `DEnvModel` on `envNatBoolId` at `boundedHierarchy8` → unconditional `pi_spine_bound`!
  obtain ⟨MN, hMN, _⟩ := dEnvModel_addNat boundedHierarchy8 envUsesOnlyDeclared_empty
    (dEnvModel_empty boundedHierarchy8 VBudget.empty) rfl rfl rfl rfl (okInd := fun _ => True)
  have hUsesN := envUsesOnlyDeclared_addInduct envUsesOnlyDeclared_empty hwfbN.wf
  obtain ⟨MNB, hMNB, _⟩ := dEnvModel_addBool boundedHierarchy8 hUsesN hMN hfB hfF hfT hfR
    (okInd := fun _ => True)
  have hUsesNB := envUsesOnlyDeclared_addInduct hUsesN hwfbB.wf
  have hMNBId := dEnvModel_addDefn boundedHierarchy8 hwfNB.closed hUsesNB hMNB hfreshId rfl rfl
    hC1 hD1 (fun us hlen hor => isDefEqB_to_castB (hIdValOk us hlen hor))
  exact ⟨hwf, hStdNat, hLit3, ⟨budSubC, budC, hC, hD, hwfC, hDeltaC⟩,
    fun _ _ => pi_spine_bound_bounded8_of_dEnvModel hwf.closed hMNBId⟩

/-! ## 3. Witness 3: `envPUnitOnly` (`PUnit.{u}` Unit-Like Discharge via `unitEqDefEq?`) -/

@[expose] def envPUnitOnly : Spec.VEnv := vPUnitDecl.addInduct Spec.VEnv.empty

@[expose] def budPUnitOnly : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vPUnitDecl (fun us => us.getD 0 0 ≤ 7)

/-- **Concrete `0`-Hypothesis Non-Vacuity Witness 3 (`nv_punit_unit_like_sort8`)**:
On the genuine non-empty universe-polymorphic `PUnit.{u}` environment (`envPUnitOnly`, `Sort 0..8`,
`<= std3`), proves with **`0` hypotheses**:
1. `WFStd3CastB (fun k => k ≤ 8)` on `envPUnitOnly`,
2. `IsUnitLikeCastB` on BOTH `PUnit.{0}` and `PUnit.{1}` directly from `vPUnitDecl.unitEqDefEq?`
   via `unit_like_of_unitEqDefEq`,
3. Unconditional `pi_spine_bound` on `envPUnitOnly` via `dEnvModel_addPUnit`! -/
theorem nv_punit_unit_like_sort8 :
    WFStd3CastB (fun k => k ≤ 8) budPUnitOnly budPUnitOnly envPUnitOnly
      (fun _ _ _ _ _ _ => False) ∧
    IsUnitLikeCastB (fun k => k ≤ 8) budPUnitOnly envPUnitOnly (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.const vNamePUnit [.zero]) ∧
    IsUnitLikeCastB (fun k => k ≤ 8) budPUnitOnly envPUnitOnly (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.const vNamePUnit [.succ .zero]) ∧
    (∀ {U Γ T w}, w.eval (fun _ => 0) ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) budPUnitOnly envPUnitOnly (fun _ _ _ _ _ _ => False)
        U (fun _ => 0) Γ T (.sort w) →
      ∃ d : Nat, PiSpineBoundCastB (fun k => k ≤ 8) budPUnitOnly envPUnitOnly
        (fun _ _ _ _ _ _ => False) U (fun _ => 0) d Γ T) := by
  let oc := fun (_ : VName) (_ _ _ _ _ : Nat) => False
  have hwfP : vPUnitDecl.WF Spec.VEnv.empty := by
    refine
      { nonempty := by decide
      , level_wf := Nat.zero_lt_one
      , names_nodup := ?_
      , names_fresh := fun _ _ => rfl
      , params_wf := .nil
      , indices_wf := ?_
      , ctors_wf := ?_
      , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
      , isK_iff := ⟨(fun h => by cases h), (fun h => by have := h.1 (fun _ => 0); cases this)⟩
      , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
    · simp only [VInductDecl.allDeclaredNames, vPUnitDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨⟨VName.mkStr1_ne_mkStr2 "PUnit" "PUnit" "unit",
        VName.mkStr1_ne_mkStr2 "PUnit" "PUnit" "rec"⟩,
        VName.mkStr2_ne_of_snd_ne (by decide)⟩
    · intro it hit; simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; exact .nil
    · intro it hit c hc; simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
  have hwfbP : InductWFB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty vPUnitDecl
      (fun us => us.getD 0 0 ≤ 7) := by
    refine ⟨hwfP, fun us _ hu => ⟨by dsimp [vPUnitDecl, VLevel.eval]; omega, .nil, ?_, ?_⟩⟩
    · intro it hit; simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; exact .nil
    · intro it hit c hc; simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact ⟨.nil, .nil⟩
  have hRespP : RespectsStdHooks (.induct vPUnitDecl) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro hm; simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vPUnitDecl,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm;
       rcases hm with h | h | h)
    · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "PUnit" "unit" "Eq")
    · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "PUnit" "rec" "Eq")
    · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "PUnit" "unit" "Iff")
    · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "PUnit" "rec" "Iff")
    · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "PUnit" "unit" "Nonempty")
    · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "PUnit" "rec" "Nonempty")
    · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "PUnit" "unit" "Quot")
    · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "PUnit" "rec" "Quot")
    · exact absurd h.symm (VName.mkStr1_ne_mkStr2 "PUnit" "Quot" "mk")
    · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
    · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
    · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "PUnit" "unit" "False")
    · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "PUnit" "rec" "False")
  have hocP : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vPUnitDecl) I np ni nf nrecs curIdx) = oc := by
    funext I np ni nf nrecs curIdx
    simp only [false_or, eq_iff_iff, iff_false, oc]
    rintro ⟨it, c, hts, hct, _, _, _, _, _, hlt, _⟩
    dsimp [vPUnitDecl] at hts; injection hts with hiteq; subst hiteq
    injection hct with hceq; subst hceq; cases hlt
  have hwf : WFStd3CastB (fun k => k ≤ 8) budPUnitOnly budPUnitOnly envPUnitOnly oc :=
    hocP ▸ WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h))
      (AddDeclCastB.induct hwfbP hRespP)
  have hnePU : vNamePUnit ≠ vNamePUnitUnit := VName.mkStr1_ne_mkStr2 "PUnit" "PUnit" "unit"
  have hnePR : vNamePUnit ≠ vNamePUnit.mkRec := VName.mkStr1_ne_mkStr2 "PUnit" "PUnit" "rec"
  have hCP : envPUnitOnly.constants vNamePUnit = some ⟨1, .sort (.succ (.param 0))⟩ := by
    simp [envPUnitOnly, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vPUnitDecl,
      VEnv.addConstRaw, hnePR, hnePU, VInductDecl.indTypeExpr, VExpr.foralls]
  let dfUnit : VDefEq := ⟨1,
    .lam (.const vNamePUnit (VLevel.params 1))
      (.lam (.const vNamePUnit (VLevel.params 1)) (.bvar 1)),
    .lam (.const vNamePUnit (VLevel.params 1))
      (.lam (.const vNamePUnit (VLevel.params 1)) (.bvar 0)),
    .forallE (.const vNamePUnit (VLevel.params 1))
      (.forallE (.const vNamePUnit (VLevel.params 1))
        (.const vNamePUnit (VLevel.params 1)))⟩
  have hUnitEq : vPUnitDecl.unitEqDefEq? = some dfUnit := rfl
  have hdfMem : envPUnitOnly.defeqs dfUnit := by
    right; simp [VInductDecl.allDefEqs, hUnitEq]
  have hokUnit : ∀ u, u ≤ 7 → budPUnitOnly.okDefEq dfUnit [u] := fun u hu => by
    dsimp only [budPUnitOnly, addInductBudget]
    have hnotI : ¬ (dfUnit ∈ vPUnitDecl.iotaDefEqs ∨ dfUnit ∈ vPUnitDecl.kDefEq?.toList) := by
      have h1 : vPUnitDecl.kDefEq? = none := rfl
      have hI : vPUnitDecl.iotaDefEqs =
          [ vPUnitDecl.mkIotaDefEq 0 0 { name := vNamePUnit, indices := [], ctors :=
              [ { name := vNamePUnitUnit, fields := [], fieldSorts := [], indices := [] } ] }
              { name := vNamePUnitUnit, fields := [], fieldSorts := [], indices := [] } ] := rfl
      have h2 : dfUnit ∉ vPUnitDecl.iotaDefEqs := fun hm => by
        rw [hI] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        have huEq := congrArg VDefEq.uvars hm; cases huEq
      simp [h1, h2]
    rw [ite_eq_right hnotI, ite_eq_left (Or.inr (Or.inr (by simp [hUnitEq])))]
    simpa [List.getD_cons_zero] using hu
  have hPUnitTy : ∀ (l : VLevel), l.WF 0 → l.eval (fun _ => 0) ≤ 7 →
      HasTypeCastB (fun k => k ≤ 8) budPUnitOnly envPUnitOnly oc 0 (fun _ => 0) []
        (.const vNamePUnit [l]) (.sort (.succ l)) := fun l hlWF hlLe => by
    have hwfL : ∀ x ∈ ([l] : List VLevel), x.WF 0 := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact hlWF
    have hokC : budPUnitOnly.okConst vNamePUnit [l.eval (fun _ => 0)] := by
      simp [budPUnitOnly, addInductBudget, VInductDecl.indNames, vPUnitDecl, hlLe]
    simpa [HasTypeCastB, VExpr.instL, VLevel.inst, List.getD_cons_zero] using
      IsDefEqCastB.constDF (InBound := fun k => k ≤ 8) (bud := budPUnitOnly) (env := envPUnitOnly)
        (oneCtor := oc) (U := 0) (v := fun _ => 0) (Γ := []) hCP rfl rfl hwfL hwfL
        (VLevel.listEquiv_refl _) hokC
  have hUL0 : IsUnitLikeCastB (fun k => k ≤ 8) budPUnitOnly envPUnitOnly oc 0 (fun _ => 0) []
      (.const vNamePUnit [.zero]) :=
    unit_like_of_unitEqDefEq hwf.closed (fun h => False.elim h) (by dsimp [VLevel.eval]; decide) rfl
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; trivial)
      hdfMem (hokUnit 0 (by decide)) (hPUnitTy .zero trivial (by decide))
  have hUL1 : IsUnitLikeCastB (fun k => k ≤ 8) budPUnitOnly envPUnitOnly oc 0 (fun _ => 0) []
      (.const vNamePUnit [.succ .zero]) :=
    unit_like_of_unitEqDefEq hwf.closed (fun h => False.elim h) (by dsimp [VLevel.eval]; decide) rfl
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; trivial)
      hdfMem (hokUnit 1 (by decide)) (hPUnitTy (.succ .zero) trivial (by decide))
  obtain ⟨MP, hMP, _⟩ := dEnvModel_addPUnit boundedHierarchy8 envUsesOnlyDeclared_empty
    (dEnvModel_empty boundedHierarchy8 VBudget.empty) rfl rfl rfl
    (okInd := fun us => us.getD 0 0 ≤ 7) (fun _ hu => by omega)
  exact ⟨hwf, hUL0, hUL1, fun _ _ => pi_spine_bound_bounded8_of_dEnvModel hwf.closed hMP⟩

/-! ## 4. Witness 4: `envMyIdOnly` (Non-Vacuity of ALL 5 Cumulative-Budget Builders!) -/

@[expose] def envMyIdOnly : Spec.VEnv :=
  (Spec.VEnv.empty.addConstRaw vNameMyId ⟨1, vMyIdTy⟩).addDefEq vMyIdDf

@[expose] def budMyIdOnly : VBudget where
  okConst := fun c us => c = vNameMyId ∧ us.getD 0 0 ≤ 6
  okDefEq := fun df us => df = vMyIdDf ∧ us.getD 0 0 ≤ 6

@[expose] def lkenvMyIdOnly : LkEnv :=
  { constants := [lkMyIdEntry] }

/-- Real `.forallE` expression `Prop → Prop` in `LkExpr` for non-vacuous `pi_dom_eq` exercise on
`envMyIdOnly`. -/
@[expose] def lkPropArrowProp : LkExpr :=
  .forallE .anonymous (.sort .zero) (.sort .zero) .default

/-- Genuine non-empty 4-expression `dom` on `envMyIdOnly`: `myId.{0}`, `Prop`, `Type 0`, AND
`Prop → Prop` (real `.forallE` term). -/
@[expose] def domMyIdOnly : VLCtx → LkExpr → Prop := fun Δ e =>
  Δ = .empty ∧
  (e = .const lkNmMyId [.zero] ∨ e = .sort .zero ∨ e = .sort (.succ .zero) ∨
   e = lkPropArrowProp)

private theorem typeCompat_sPi_USetoid_false_w {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {S : H.Val} {B : H.Val → H.Val} {k : Nat} {hk : InBound k}
    (hR : H.IsRespFam S B) (hc : TypeCompat H (H.sPi S B) (H.USetoid k hk)) : False := by
  generalize hE1 : H.sPi S B = T1 at hc
  generalize hE2 : H.USetoid k hk = T2 at hc
  cases hc with
  | refl => exact sPi_ne_USetoid hR (hE1.trans hE2.symm)
  | sort => exact sPi_ne_USetoid hR hE1
  | sPi _ hRb _ _ _ _ _ => exact sPi_ne_USetoid hRb hE2.symm

private theorem envMyIdOnly_pi_dom_eq {budSubC budC : VBudget}
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSubC budC envMyIdOnly (fun _ _ _ _ _ _ => False)) :
    ∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
      {fE piE : LkExpr} {subst : List LkExpr} {nm domE bodyE bi} {f A1 A2 B1 B2},
      domMyIdOnly Δ fE → domMyIdOnly Δ piE → (∀ a ∈ subst, domMyIdOnly Δ a) →
      piE.instantiatePure 0 subst true = .forallE nm domE bodyE bi →
      TrExprCastB (fun k => k ≤ 8) budC envMyIdOnly (fun _ _ _ _ _ _ => False) lkenvMyIdOnly
        lps v Δ fE f →
      TrExprCastB (fun k => k ≤ 8) budC envMyIdOnly (fun _ _ _ _ _ _ => False) lkenvMyIdOnly
        lps v Δ (.forallE nm domE bodyE bi) (.forallE A1 B1) →
      HasTypeCastB (fun k => k ≤ 8) budC envMyIdOnly (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx f (.forallE A1 B1) →
      HasTypeCastB (fun k => k ≤ 8) budC envMyIdOnly (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx f (.forallE A2 B2) →
      ∃ uA, uA.eval v ≤ 8 ∧
        IsDefEqCastB (fun k => k ≤ 8) budC envMyIdOnly (fun _ _ _ _ _ _ => False)
          lps.length v Δ.toVCtx A1 A2 (.sort uA) := by
  intro lps v Δ fE piE subst nm domE bodyE bi f A1 A2 B1 B2 hFDom hPiDom _ hInst htrF htrPi hf1 _
  rcases hPiDom with ⟨rfl, hPiC⟩
  rcases hPiC with rfl | rfl | rfl | rfl
  · simp only [LkExpr.instantiatePure] at hInst; split at hInst <;> cases hInst
  · simp only [LkExpr.instantiatePure] at hInst; split at hInst <;> cases hInst
  · simp only [LkExpr.instantiatePure] at hInst; split at hInst <;> cases hInst
  · have hInstP : lkPropArrowProp.instantiatePure 0 subst true = lkPropArrowProp := by
      simp [lkPropArrowProp, LkExpr.instantiatePure]
    rw [hInstP] at hInst; cases hInst
    cases htrPi with | forallE htrD htrB =>
    cases htrD with | sort huD =>
    cases huD
    cases htrB with | sort huB =>
    cases huB
    obtain ⟨hclM, husesM, _, M, hM, _, _, hDefM, h1cM⟩ :=
      wfStd3CastB_model_exists_cast boundedHierarchy8 hwfC
    have hSem := (hf1.sound hclM husesM hM hDefM h1cM
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil).2.2.2.1
    let H := boundedHierarchy8
    have h0 : (0 : Nat) ≤ 8 := by decide
    have hEvalPP : evalExpr H M v [] (.forallE (.sort .zero) (.sort .zero)) =
        H.sPi (H.USetoid 0 h0) (fun _ => H.USetoid 0 h0) := by
      change H.sPi (evalExpr H M v [] (.sort .zero))
        (fun x => evalExpr H M v [x] (.sort .zero)) = _
      rw [evalExpr_sort_inBound H M v [] .zero (by simp [VLevel.eval])]
      congr 1; funext x; exact evalExpr_sort_inBound H M v [x] .zero (by simp [VLevel.eval])
    rw [hEvalPP] at hSem
    have hR1 : H.IsRespFam (H.USetoid 0 h0) (fun _ => H.USetoid 0 h0) :=
      ⟨H.isSetoid_USetoid 0 h0, fun _ _ => H.isSetoid_USetoid 0 h0, fun _ _ _ => rfl⟩
    rcases hFDom.2 with rfl | rfl | rfl | rfl
    · cases htrF with | const hl =>
      simp only [lkLevelsToVLevels, lkLevelToVLevel, Option.some.injEq] at hl
      subst hl
      dsimp only [lkNmMyId] at hSem; rw [lkNameToVName_lkStrName1] at hSem
      simp only [SemHasType, envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, vNameMyId,
        ↓reduceIte, vMyIdTy, VExpr.instL, VLevel.inst, List.getD_cons_zero] at hSem
      have hEvalId : evalExpr H M v [] (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) =
          H.sPi (H.USetoid 0 h0) (fun A => H.sPi A (fun _ => A)) := by
        change H.sPi (evalExpr H M v [] (.sort .zero))
          (fun A => H.sPi (evalExpr H M v [A] (.bvar 0))
            (fun a => evalExpr H M v [a, A] (.bvar 1))) = _
        rw [evalExpr_sort_inBound H M v [] .zero (by simp [VLevel.eval])]
        rfl
      rw [hEvalId] at hSem
      have hR2 : H.IsRespFam (H.USetoid 0 h0) (fun A => H.sPi A (fun _ => A)) := by
        refine ⟨H.isSetoid_USetoid 0 h0, fun A hA => ?_, fun A1 A2 hEq => ?_⟩
        · have hAS := H.isSetoid_of_mem_USetoid hA
          exact H.isSetoid_sPi_of_resp ⟨hAS, fun _ _ => hAS, fun _ _ _ => rfl⟩
        · rw [H.sEq_USetoid] at hEq; rw [hEq.2]
      have hPTMem : H.mem H.propTrue (H.car (H.USetoid 0 h0)) :=
        H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inr rfl))
      have hg1 : H.mem (H.rawLam (H.car (H.USetoid 0 h0)) fun _ => H.propTrue)
          (H.car (H.sPi (H.USetoid 0 h0) fun _ => H.USetoid 0 h0)) :=
        H.sLam_mem_sPi hR1 fun _ _ _ => (H.isSetoid_USetoid 0 h0).sEq_refl hPTMem
      have hg2 : H.mem (H.rawLam (H.car (H.USetoid 0 h0)) fun A => H.rawLam (H.car A) fun a => a)
          (H.car (H.sPi (H.USetoid 0 h0) fun A => H.sPi A fun _ => A)) :=
        H.sLam_mem_sPi hR2 fun A1 A2 hEq => by
          rw [H.sEq_USetoid] at hEq; rcases hEq with ⟨hA1, rfl⟩
          have hAS := H.isSetoid_of_mem_USetoid hA1
          exact (H.isSetoid_sPi_of_resp ⟨hAS, fun _ _ => hAS, fun _ _ _ => rfl⟩).sEq_refl
            (H.sLam_mem_sPi ⟨hAS, fun _ _ => hAS, fun _ _ _ => rfl⟩ fun _ _ hxy => hxy)
      have hCod := TypeCompat.sPi_codomain hR1 hR2 hSem hg1 hg2 hPTMem hPTMem
      have hRPT : H.IsRespFam H.propTrue (fun _ => H.propTrue) :=
        ⟨H.isSetoid_propTrue, fun _ _ => H.isSetoid_propTrue, fun _ _ _ => rfl⟩
      exact False.elim (typeCompat_sPi_USetoid_false_w hRPT hCod.symm)
    · cases htrF with | sort _ =>
      obtain ⟨_, _, hc⟩ := hSem; exact False.elim (typeCompat_sPi_USetoid_false_w hR1 hc)
    · cases htrF with | sort _ =>
      obtain ⟨_, _, hc⟩ := hSem; exact False.elim (typeCompat_sPi_USetoid_false_w hR1 hc)
    · cases htrF with | forallE _ _ =>
      obtain ⟨_, _, hc⟩ := hSem; exact False.elim (typeCompat_sPi_USetoid_false_w hR1 hc)

/-- **Concrete `0`-Hypothesis Non-Vacuity Witness 4 (`nv_cum_builders_myId_sort8`)**:
On the genuine non-empty pure-`defn` environment `(envMyIdOnly, lkenvMyIdOnly, budMyIdOnly)`
containing universe-polymorphic `def myId.{u} : ∀ (A : Sort u), A → A := λ A a, a` at `Sort 0..8`
(`<= std3`), directly invokes and **inhabits EVERY cumulative-budget builder** with **`0`
hypotheses** (firing every `DefEqsConstHeaded`, `oc = False`, `vNameNatSucc = none`,
`DefEqsLamInvCastB`, `pi_dom_eq` on real `.forallE` `Prop → Prop`, and `delta_defn_castB`
obligation!):
1. `sfUnifiedCicMeta_of_wfStd3CastB` → concrete `SfUnifiedCicMeta` + live `delta_defn_castB` on
   `myId.{0}`,
2. `tcInferCastBMeta_of_wfStd3CastB_noMultiField` → concrete `TcInferCastBMeta` on 4-term
   `domMyIdOnly` containing `lkPropArrowProp := Prop → Prop`,
3. `tcInferCastBMeta_of_wfStd3B_noMultiField` → concrete `TcInferCastBMeta` with `oc = False`
   pinned automatically,
4. `tcDefEqStructCastBMetaCore_of_wfStd3CastB_noEta` → concrete `TcDefEqStructCastBMetaCore`,
5. `tcDefEqStructCastBMetaCore_of_wfStd3B_noEta` → concrete `TcDefEqStructCastBMetaCore` with
   `oc = False` pinned automatically,
6. `tcDeltaCastMeta_of_wfStd3B_noMultiFieldStruct` → concrete `TcDeltaCastMeta`! -/
theorem nv_cum_builders_myId_sort8 :
    let oc := fun (_ : VName) (_ _ _ _ _ : Nat) => False
    (∃ budC : VBudget,
      SfUnifiedCicMeta (fun k => k ≤ 8) budC envMyIdOnly oc lkenvMyIdOnly ∧
      IsDefEqCastB (fun k => k ≤ 8) budC envMyIdOnly oc 0 (fun _ => 0) []
        (.const vNameMyId [.zero]) (vMyIdVal.instL [.zero]) (vMyIdTy.instL [.zero])) ∧
    (∃ budC : VBudget,
      TcInferCastBMeta (fun k => k ≤ 8) budC envMyIdOnly oc lkenvMyIdOnly domMyIdOnly) ∧
    (∃ budC : VBudget,
      TcInferCastBMeta (fun k => k ≤ 8) budC envMyIdOnly oc lkenvMyIdOnly domMyIdOnly ∧
      domMyIdOnly .empty lkPropArrowProp) ∧
    (∃ budC : VBudget,
      TcDefEqStructCastBMetaCore (fun k => k ≤ 8) budC envMyIdOnly oc lkenvMyIdOnly
        (fun _ => 0)) ∧
    (∃ budC : VBudget,
      TcDefEqStructCastBMetaCore (fun k => k ≤ 8) budC envMyIdOnly oc lkenvMyIdOnly
        (fun _ => 0)) ∧
    (∃ budC oc',
      TcDeltaCastMeta (fun k => k ≤ 8) budC envMyIdOnly oc' lkenvMyIdOnly) := by
  intro oc
  have hIB : InBoundWf (fun k => k ≤ 8) := ⟨by decide, by decide, fun h12 h2 => Nat.le_trans h12 h2⟩
  have hRespId : RespectsStdHooks (.defn vNameMyId 1 vMyIdTy vMyIdVal) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro hm; simp only [declDeclaredNames, List.mem_singleton] at hm)
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_mkStr2 "myId" "Quot" "mk")
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
  have hIdValOk : ∀ us, us.length = 1 →
      (budMyIdOnly.okConst vNameMyId us ∨ budMyIdOnly.okDefEq vMyIdDf us) →
      HasTypeB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty 1 (fun i => us.getD i 0) []
        vMyIdVal vMyIdTy := by
    intro us hlen hor
    cases us with
    | nil => cases hlen
    | cons u rest =>
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
      subst hr
      have hu : u ≤ 6 := by
        rcases hor with ⟨_, h⟩ | ⟨_, h⟩ <;> simpa [List.getD_cons_zero] using h
      exact myId_hasTypeB hu
  have hC0 : ∀ c us, c ≠ vNameMyId → budMyIdOnly.okConst c us → VBudget.empty.okConst c us :=
    fun _ _ hne ⟨hEq, _⟩ => absurd hEq hne
  have hD0 : ∀ df us, df ≠ vMyIdDf → budMyIdOnly.okDefEq df us → VBudget.empty.okDefEq df us :=
    fun _ _ hne ⟨hEq, _⟩ => absurd hEq hne
  have hocId : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.defn vNameMyId 1 vMyIdTy vMyIdVal) I np ni nf nrecs curIdx) =
      oc := by funext _ _ _ _ _ _; simp [DeclOneCtorField, oc]
  have hwfCast : WFStd3CastB (fun k => k ≤ 8) budMyIdOnly budMyIdOnly envMyIdOnly oc :=
    hocId ▸ WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h))
      (.defn rfl hRespId vMyIdTy_wf vMyIdVal_wf rfl rfl rfl (fun _ _ h => h) hC0 hD0 hD0
        (fun us hlen hor => isDefEqB_to_castB (hIdValOk us hlen hor))
        (fun us hlen hok => hIdValOk us hlen (Or.inr hok)))
  have hwf13B : WFStd3B (fun k => k ≤ 8) budMyIdOnly envMyIdOnly :=
    .decl .empty (.defn rfl hRespId vMyIdTy_wf vMyIdVal_wf rfl rfl hC0 hD0 hIdValOk)
  have hch : DefEqsConstHeaded envMyIdOnly := fun df hd => by
    rcases hd with hd | rfl
    · exact False.elim hd
    · exact ⟨vNameMyId, VLevel.params 1, rfl⟩
  have hFindEq : ∀ nm ci, lkenvMyIdOnly.find? nm = some ci →
      nm = lkNmMyId ∧ ci = lkMyIdEntry.2 := fun nm ci hf => by
    simp only [LkEnv.find?, lkenvMyIdOnly, List.find?] at hf
    by_cases h : (lkMyIdEntry.1 == nm) = true
    · rw [h] at hf; simp only [Option.map_some, Option.some.injEq] at hf
      exact ⟨(beq_iff_eq.mp h).symm, hf.symm⟩
    · have hf0 : (lkMyIdEntry.1 == nm) = false := Bool.eq_false_iff.mpr h
      rw [hf0] at hf; cases hf
  have hnm : NoMultiFieldStruct lkenvMyIdOnly := fun _ _ _ _ hf _ _ => by
    obtain ⟨_, hci⟩ := hFindEq _ _ hf; cases hci
  have hNoEta : ∀ sn iv, lkenvMyIdOnly.find? sn = some (.inductInfo iv) → iv.hasEta = false :=
    fun _ _ hf => by obtain ⟨_, hci⟩ := hFindEq _ _ hf; cases hci
  have hSafe : ∀ nm dv, lkenvMyIdOnly.findDefn? nm = some dv → dv.safety = .safeDef :=
      fun nm dv h => by
    unfold LkEnv.findDefn? at h
    cases hfl : lkenvMyIdOnly.find? nm with
    | none => rw [hfl] at h; cases h
    | some ci =>
      rw [hfl] at h; obtain ⟨_, rfl⟩ := hFindEq _ _ hfl; injection h with hdv; subst hdv; rfl
  have hNoLP : ∀ nm dv, lkenvMyIdOnly.find? nm = some (.defnInfo dv) → lkExprNoLetProj dv.value :=
      fun _ _ hf => by
    obtain ⟨_, hci⟩ := hFindEq _ _ hf; injection hci with hdv; subst hdv; trivial
  have hLvU : lkLevelToVLevel [lkNmU] (.param lkNmU) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  have hCI : envMyIdOnly.constants vNameMyId = some ⟨1, vMyIdTy⟩ := by
    simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  have hTrCast : TrEnvCastB (fun k => k ≤ 8) budMyIdOnly budMyIdOnly envMyIdOnly oc lkenvMyIdOnly :=
    ⟨hwfCast, fun nm ci hf => by
      obtain ⟨rfl, rfl⟩ := hFindEq nm ci hf
      exact ⟨⟨1, vMyIdTy⟩, by dsimp only [lkNmMyId]; rw [lkNameToVName_lkStrName1]; exact hCI,
        List.Pairwise.cons (fun _ h => nomatch h) .nil, rfl,
        .forallE (.sort hLvU) (.forallE (.bvar rfl) (.bvar rfl))⟩,
     fun h => Bool.noConfusion h,
     fun nm dv hfd _ => by
      unfold LkEnv.findDefn? at hfd
      cases hfl : lkenvMyIdOnly.find? nm with
      | none => rw [hfl] at hfd; cases hfd
      | some ci =>
        rw [hfl] at hfd; obtain ⟨rfl, rfl⟩ := hFindEq _ _ hfl; injection hfd with hdv; subst hdv
        exact ⟨⟨1, vMyIdTy⟩, vMyIdVal,
          by dsimp only [lkNmMyId]; rw [lkNameToVName_lkStrName1]; exact hCI,
          .lam (.sort hLvU) (.lam (.bvar rfl) (.bvar rfl)),
          by dsimp only [lkNmMyId]; rw [lkNameToVName_lkStrName1]; exact Or.inr rfl⟩⟩
  have hIdTy13 : Spec.VEnv.empty.HasType 1 [] vMyIdTy
      (.sort (.imax (.succ (.param 0)) (.param 0))) := envBoolId_wf_and_model.2.2.2
  have hWF13 : envMyIdOnly.WF := .decl .empty (.defn rfl hIdTy13
    (myId_hasTypeB (bud := VBudget.empty) (env := Spec.VEnv.empty) (u := 0) (by decide)).toIsDefEq
    vMyIdTy_wf vMyIdVal_wf)
  have hTrEnv' : TrEnv' lkenvMyIdOnly envMyIdOnly := by
    refine ⟨hWF13, fun nm ci hf => ?_, (fun h => Bool.noConfusion h), fun nm dv hfd hsafe => ?_⟩
    · obtain ⟨rfl, rfl⟩ := hFindEq nm ci hf
      exact ⟨⟨1, vMyIdTy⟩, by dsimp only [lkNmMyId]; rw [lkNameToVName_lkStrName1]; exact hCI,
        List.Pairwise.cons (fun _ h => nomatch h) .nil, rfl,
        .forallE (.sort hLvU) (.forallE (.bvar rfl) (.bvar rfl)),
        ⟨_, envBoolId_wf_and_model.2.2.2⟩⟩
    · obtain ⟨vc, val', hvc, htrVal, hdf⟩ := hTrCast.defns_tr nm dv hfd hsafe
      have hEx := Spec.VEnv.IsDefEq.extra (U := vc.uvars) (Γ := []) hdf
        (by simp [VLevel.params]) (VLevel.params_wf vc.uvars)
      have hInst0 : ∀ e : VExpr, e.LevelWF vc.uvars → e.instL (VLevel.params vc.uvars) = e :=
        fun e hlw => by
          induction e with
          | bvar _ => rfl
          | sort l => simp [VExpr.instL, vLevel_inst_params_w hlw]
          | const c ls =>
            simp only [VExpr.instL]; congr 1
            induction ls with
            | nil => rfl
            | cons l rest ih =>
              simp only [List.map_cons, vLevel_inst_params_w (hlw l List.mem_cons_self),
                ih fun x hx => hlw x (List.mem_cons_of_mem _ hx)]
          | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
            simp [VExpr.instL, ih1 hlw.1, ih2 hlw.2]
      have hwfD := hwfCast.closed.2 _ hdf
      rw [hInst0 _ hwfD.1.1, hInst0 _ hwfD.2.1.1, hInst0 _ hwfD.2.2.1] at hEx
      exact ⟨vc, val', hvc, htrVal, hEx⟩
  have hNoNat : envMyIdOnly.constants vNameNat = none := by
    have hne : vNameNat ≠ vNameMyId := VName.mkStr1_ne_of_ne (by decide)
    simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty,
      ite_eq_right hne]
  have hNoNatZ : envMyIdOnly.constants vNameNatZero = none := by
    have hne : vNameNatZero ≠ vNameMyId := VName.mkStr2_ne_mkStr1 "Nat" "zero" "myId"
    simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty,
      ite_eq_right hne]
  have hNoNatS : envMyIdOnly.constants vNameNatSucc = none := by
    have hne : vNameNatSucc ≠ vNameMyId := VName.mkStr2_ne_mkStr1 "Nat" "succ" "myId"
    simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty,
      ite_eq_right hne]
  have hNoStr : envMyIdOnly.constants vNameString = none := by
    have hne : vNameString ≠ vNameMyId := VName.mkStr1_ne_of_ne (by decide)
    simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty,
      ite_eq_right hne]
  have hNoBT : envMyIdOnly.constants vNameBoolTrue = none := by
    have hne : vNameBoolTrue ≠ vNameMyId := VName.mkStr2_ne_mkStr1 "Bool" "true" "myId"
    simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty,
      ite_eq_right hne]
  have hLit : StdLitPreludeOk budMyIdOnly envMyIdOnly :=
    ⟨fun h => False.elim (h.elim (fun h1 => h1 hNoNat)
        (fun h2 => h2.elim (fun h3 => h3 hNoNatZ) (fun h4 => h4 hNoNatS))),
     fun h => False.elim (h hNoStr),
     fun _ hc => by rw [hNoBT] at hc; cases hc⟩
  -- 1. Fire `sfUnifiedCicMeta_of_wfStd3CastB`:
  obtain ⟨_, budC1, hC1, _, _, _, hLam1, hSucc1, hMkSf1⟩ :=
    sfUnifiedCicMeta_of_wfStd3CastB hIB hTrCast hTrEnv' hSafe hLit hNoLP
  have hSf1 := hMkSf1 (hLam1 hch) (hSucc1 hNoNatS)
  have hwf0 : ∀ l ∈ ([VLevel.zero] : List VLevel), l.WF 0 := fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; trivial
  have hId0Ty1 : HasTypeCastB (fun k => k ≤ 8) budC1 envMyIdOnly oc 0 (fun _ => 0) []
      (.const (lkNameToVName lkNmMyId) [.zero]) (vMyIdTy.instL [.zero]) := by
    dsimp only [lkNmMyId]; rw [lkNameToVName_lkStrName1]
    exact .constDF hCI rfl rfl hwf0 hwf0 (VLevel.listEquiv_refl _)
      (hC1 vNameMyId [0] ⟨rfl, by decide⟩)
  have hFindMyId1 : lkenvMyIdOnly.find? lkNmMyId = some (.defnInfo
      { toConstantVal := ⟨lkNmMyId, [lkNmU], lkMyIdTy⟩
        value := lkMyIdVal, hints := .abbrevHint, safety := .safeDef, all := [lkNmMyId] }) := by
    simp [LkEnv.find?, lkenvMyIdOnly, lkMyIdEntry, lkNmMyId]
  obtain ⟨r1, _, _, htrR1, hdeqR1⟩ := hSf1.delta_defn_castB (lps := []) (v := fun _ => 0)
    (nm := lkNmMyId) (us := [.zero]) (us' := [.zero]) hFindMyId1 rfl rfl hId0Ty1
  have hr1Eq : r1 = vMyIdVal.instL [.zero] := by
    have hInstLk : lkMyIdVal.instantiateLParamsPure [lkNmU] [.zero] =
        .lam .anonymous (.sort .zero) (.lam .anonymous (.bvar 0) (.bvar 0) .default) .default := by
      simp [lkMyIdVal, LkExpr.instantiateLParamsPure, LkLevel.substParams, LkLevel.structHasParam,
        lkLookupParam, lkNmU]
    rw [hInstLk] at htrR1
    cases htrR1 with | lam hT1 hB1 =>
    cases hT1 with | sort hl0 =>
    simp only [lkLevelToVLevel, Option.some.injEq] at hl0; subst hl0
    cases hB1 with | lam hT2 hB2 =>
    cases hT2 with | bvar h1 =>
    simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar, Option.some.injEq] at h1; subst h1
    cases hB2 with | bvar h2 =>
    simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar, Option.some.injEq] at h2; subst h2
    rfl
  have hId0Eq1 : IsDefEqCastB (fun k => k ≤ 8) budC1 envMyIdOnly oc 0 (fun _ => 0) []
      (.const vNameMyId [.zero]) (vMyIdVal.instL [.zero]) (vMyIdTy.instL [.zero]) := by
    rw [← hr1Eq]; dsimp only [lkNmMyId] at hdeqR1; rwa [lkNameToVName_lkStrName1] at hdeqR1
  -- 2. Fire `tcInferCastBMeta_of_wfStd3CastB_noMultiField`:
  obtain ⟨_, budC2, _, _, _, hwfC2, hLam2, hMkInf2⟩ :=
    tcInferCastBMeta_of_wfStd3CastB_noMultiField (dom := domMyIdOnly) hIB hwfCast hnm
  have hInf2 := hMkInf2 (hLam2 hch) (envMyIdOnly_pi_dom_eq hwfC2)
  -- 3. Fire `tcInferCastBMeta_of_wfStd3B_noMultiField` (with `oc = False` pinned!):
  obtain ⟨_, budC3, oc3, _, _, hwfC3, hoc3, hLam3, hMkInf3⟩ :=
    tcInferCastBMeta_of_wfStd3B_noMultiField (dom := domMyIdOnly) hIB hwf13B hnm
  have hoc3Eq : oc3 = oc := hoc3 hch
  subst hoc3Eq
  have hInf3 := hMkInf3 (hLam3 hch) (envMyIdOnly_pi_dom_eq hwfC3)
  -- 4. Fire `tcDefEqStructCastBMetaCore_of_wfStd3CastB_noEta`:
  obtain ⟨_, budC4, _, _, _, _, hLam4, hMkDeq4⟩ :=
    tcDefEqStructCastBMetaCore_of_wfStd3CastB_noEta (v := fun _ => 0) hIB hwfCast hnm hNoEta
  have hDeq4 := hMkDeq4 (hLam4 hch)
  -- 5. Fire `tcDefEqStructCastBMetaCore_of_wfStd3B_noEta` (with `oc = False` pinned!):
  obtain ⟨_, budC5, oc5, _, _, _, hoc5, hLam5, hMkDeq5⟩ :=
    tcDefEqStructCastBMetaCore_of_wfStd3B_noEta (v := fun _ => 0) hIB hwf13B hnm hNoEta
  have hoc5Eq : oc5 = oc := hoc5 hch
  subst hoc5Eq
  have hDeq5 := hMkDeq5 (hLam5 hch)
  -- 6. Fire `tcDeltaCastMeta_of_wfStd3B_noMultiFieldStruct`:
  obtain ⟨_, budC6, oc6, _, _, _, hDelta6⟩ :=
    tcDeltaCastMeta_of_wfStd3B_noMultiFieldStruct hIB hwf13B hnm
  exact ⟨⟨budC1, hSf1, hId0Eq1⟩, ⟨budC2, hInf2⟩,
    ⟨budC3, hInf3, ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩⟩,
    ⟨budC4, hDeq4⟩, ⟨budC5, hDeq5⟩, ⟨budC6, oc6, hDelta6⟩⟩

end

/-! ## 5. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 lkNmU
#assert_std3 lkNmBool
#assert_std3 lkNmBoolFalse
#assert_std3 lkNmBoolTrue
#assert_std3 lkNmBoolRec
#assert_std3 lkNmMyId
#assert_std3 vNameMyId
#assert_std3 vMyIdTy
#assert_std3 vMyIdVal
#assert_std3 vMyIdDf
#assert_std3 lkMyIdTy
#assert_std3 lkMyIdVal
#assert_std3 envBoolOnly
#assert_std3 envBoolId
#assert_std3 budBoolId
#assert_std3 lkBoolRecTy
#assert_std3 lkBoolEntries
#assert_std3 lkMyIdEntry
#assert_std3 lkenvBoolId
#assert_std3 lkBoolArrowBool
#assert_std3 domBoolId
#assert_std3 nv_all_meta_boolId_sort8
#assert_std3 envNatOnly
#assert_std3 envNatBool
#assert_std3 envNatBoolId
#assert_std3 budNatBoolId
#assert_std3 nv_nat_prelude_meta_sort8
#assert_std3 envPUnitOnly
#assert_std3 budPUnitOnly
#assert_std3 nv_punit_unit_like_sort8
#assert_std3 envMyIdOnly
#assert_std3 budMyIdOnly
#assert_std3 lkenvMyIdOnly
#assert_std3 lkPropArrowProp
#assert_std3 domMyIdOnly
#assert_std3 nv_cum_builders_myId_sort8

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
