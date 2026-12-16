/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.Quot
public import LeanQbe.T.Examples.LeanKernel.Env.AddDecl
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
public import LeanQbe.T.Examples.LeanKernel.Env.CertSegs
public import LeanQbe.T.Examples.LeanKernel.Env.Cert
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
public import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.VDecl
public import LeanQbe.T.Examples.LeanKernel.Spec.Typing
public import LeanQbe.T.Examples.LeanKernel.Spec.TrExpr
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# `Env/AddDecl` FrameCalc WP Proofs, Closed `ModuleOk`, & `Spec/TrEnv` Bridge

Zero-`sorry`, `0`-`Accel/`-import, `0`-ISA-import, `XPost := False`, `<= std3` verification of all
`29/29 = 100%` functions in `Env/AddDecl.lean` (`c0++1` `AddDeclTc` + `P1-13` `check == 0`
overwrite + incremental `std3Clean` update/invalidation in `env_store_const`):
1. Pure `Spec/TrEnv.lean` soundness bridge (`Add{Axiom,Defn,Thm,Opaque,Mutual,Quot}`).
2. Closed `246`-fn `ModuleOk` for `lkAddDeclChecks_fns` (`6/6`).
3. Open-world `Func.wpRoInd` proofs for all `23/23` `lkAddDeclCore_fns`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
  LeanQbe.T.Examples.LeanKernel.Core.Expr LeanQbe.T.Examples.LeanKernel.Core.Spec
  LeanQbe.T.Examples.LeanKernel.Core.ProofsData LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
  LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Env.Decl LeanQbe.T.Examples.LeanKernel.Env.Environment
  LeanQbe.T.Examples.LeanKernel.Env.Quot LeanQbe.T.Examples.LeanKernel.Env.AddDecl
  LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
  LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
  LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
  LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
  LeanQbe.T.Examples.LeanKernel.Env.CertSegs LeanQbe.T.Examples.LeanKernel.Env.Cert
  LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
  LeanQbe.T.Examples.LeanKernel.Env.QuotProofs LeanQbe.T.Examples.LeanKernel.Spec
open scoped LeanQbe.T.FC

-- Architecture & Accel isolation guard: 0 ISA / 0 Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.AddDeclProofs leaked forbidden imports: {bad.toList}"

/-! ## 1. Pure Validation, `LkTcOracle`, & `Spec/TrEnv.lean` Soundness Bridge -/

public section
/-- Pure `lk_check_dup_univ_params` ($O(k^2)$ tail scan). -/
@[expose] def lkCheckDupUnivParamsPure : List LkName → Bool
  | [] => true
  | p :: rest => !rest.any (fun q => p == q) && lkCheckDupUnivParamsPure rest
theorem lkCheckDupUnivParamsPure_iff_nodup (lps : List LkName) :
    lkCheckDupUnivParamsPure lps = true ↔ lps.Nodup := by
  induction lps with
  | nil => simp [lkCheckDupUnivParamsPure]
  | cons p rest ih =>
    simp only [lkCheckDupUnivParamsPure, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq, List.nodup_cons, ih]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun hm => h1 p hm rfl, h2⟩,
      fun ⟨h1, h2⟩ => ⟨fun q hq heq => h1 (heq ▸ hq), h2⟩⟩
/-- Pure `lk_check_no_mvar_no_fvar` (`LK_ERR_DECL_HAS_MVARS = 4` before `FVARS = 5`). -/
@[expose] def lkCheckNoMVarNoFVarPure (e : LkExpr) : Nat :=
  if e.structHasExprMVar || e.structHasLevelMVar then 4
  else if e.structHasFVar then 5 else 0
/-- Pure `lk_check_no_loose_bvars` (Lean `4.38.0` safeguard). -/
@[expose] def lkCheckNoLooseBVarsPure (e : LkExpr) : Bool :=
  e.structLooseBVarRange == 0
/-- Cached `Expr.Data` check matches pure structural `lkCheckNoMVarNoFVarPure`. -/
theorem lkCheckNoMVarNoFVar_data_sound (e : LkExpr) (hb : e.BVarRangeBounded) :
    (if lkDataHasExprMVar e.data || lkDataHasLevelMVar e.data then 4
     else if lkDataHasFVar e.data then 5 else 0) = lkCheckNoMVarNoFVarPure e := by
  have hinv := lkExpr_data_invariant e hb
  simp only [lkCheckNoMVarNoFVarPure, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1]
/-- Cached `Expr.Data` loose-bvar check implies `structLooseBVarRange = 0`. -/
theorem lkCheckNoLooseBVars_data_sound {e : LkExpr} (hb : e.BVarRangeBounded)
    (h : lkDataLooseBVarRange e.data = 0) : e.structLooseBVarRange = 0 :=
  (lkExpr_data_invariant e hb).1.symm.trans h
/-- Check flag matching upstream `environment.cpp:275-307`: always obeys `check`
unconditionally (never consults `LEAN_BELIEVER_TRUST_LEVEL`). -/
@[expose] def lkAddDeclCheckFlag (_trustLevel : Nat) (check : Bool) : Bool :=
  check
/-- Abstract pure type-checker oracle modeling `LkAddDeclTcOps`. -/
structure LkTcOracle where
  checkTy  : LkEnv → LkDefSafety → List LkName → LkExpr → Bool
  isProp   : LkEnv → LkExpr → Bool
  checkVal : LkEnv → LkDefSafety → List LkName → LkExpr → LkExpr → Bool
/-- Soundness contract of an `LkTcOracle` against declarative `Spec/VEnv` & `Spec/TrExpr`. -/
structure LkTcOracleSound (tc : LkTcOracle) : Prop where
  checkTy_sound :
    ∀ {lkenv : LkEnv} {env : VEnv} {lps : List LkName} {ty : LkExpr},
      TrEnv' lkenv env → lps.Nodup →
      lkCheckNoMVarNoFVarPure ty = 0 → lkCheckNoLooseBVarsPure ty = true →
      tc.checkTy lkenv .safeDef lps ty = true →
      ∃ (ty' : VExpr) (u : VLevel),
        TrExprS env lkenv lps .empty ty ty' ∧
        env.HasType lps.length [] ty' (.sort u) ∧ ty'.WF lps.length 0
  isProp_sound :
    ∀ {lkenv : LkEnv} {env : VEnv} {lps : List LkName} {ty : LkExpr} {ty' : VExpr},
      TrEnv' lkenv env → TrExprS env lkenv lps .empty ty ty' →
      tc.isProp lkenv ty = true → env.HasType lps.length [] ty' (.sort .zero)
  checkVal_sound :
    ∀ {lkenv : LkEnv} {env : VEnv} {lps : List LkName} {ty val : LkExpr} {ty' : VExpr},
      TrEnv' lkenv env → lps.Nodup →
      lkCheckNoMVarNoFVarPure val = 0 → lkCheckNoLooseBVarsPure val = true →
      TrExprS env lkenv lps .empty ty ty' →
      tc.checkVal lkenv .safeDef lps val ty = true →
      ∃ (val' : VExpr),
        TrExprS env lkenv lps .empty val val' ∧
        env.HasType lps.length [] val' ty' ∧ val'.WF lps.length 0
@[expose] def lkCheckCValPure (tc : LkTcOracle) (lkenv : LkEnv) (cv : LkConstantVal)
    (safety : LkDefSafety) : Nat :=
  if lkenv.contains cv.name then 2
  else if !lkCheckDupUnivParamsPure cv.levelParams then 13
  else
    let e := lkCheckNoMVarNoFVarPure cv.type
    if e ≠ 0 then e
    else if !lkCheckNoLooseBVarsPure cv.type then 13
    else if !tc.checkTy lkenv safety cv.levelParams cv.type then 13
    else 0
@[expose] def lkCheckValPure (tc : LkTcOracle) (lkenv : LkEnv) (cv : LkConstantVal)
    (val : LkExpr) (safety : LkDefSafety) : Nat :=
  let e := lkCheckNoMVarNoFVarPure val
  if e ≠ 0 then e
  else if !lkCheckNoLooseBVarsPure val then 13
  else if !tc.checkVal lkenv safety cv.levelParams val cv.type then 3
  else 0
@[expose] def lkEnvAddAxiomPure (tc : LkTcOracle) (lkenv : LkEnv) (av : LkAxiomVal)
    (check : Bool) : Except Nat LkEnv :=
  let safety : LkDefSafety := if av.isUnsafe then .unsafeDef else .safeDef
  if check then
    let e := lkCheckCValPure tc lkenv av.toConstantVal safety
    if e ≠ 0 then .error e
    else match lkenv.addConst (.axInfo av) with | some e' => .ok e' | none => .error 2
  else .ok (lkenv.setConst (.axInfo av))
@[expose] def lkEnvAddDefnPure (tc : LkTcOracle) (lkenv : LkEnv) (dv : LkDefinitionVal)
    (check : Bool) : Except Nat LkEnv :=
  if dv.safety == .unsafeDef then
    if check then
      let e := lkCheckCValPure tc lkenv dv.toConstantVal .unsafeDef
      if e ≠ 0 then .error e
      else match lkenv.addConst (.defnInfo dv) with
        | none => .error 2
        | some e1 =>
          let b := lkCheckValPure tc e1 dv.toConstantVal dv.value .unsafeDef
          if b ≠ 0 then .error b else .ok e1
    else .ok (lkenv.setConst (.defnInfo dv))
  else
    if check then
      let e := lkCheckCValPure tc lkenv dv.toConstantVal .safeDef
      if e ≠ 0 then .error e
      else
        let b := lkCheckValPure tc lkenv dv.toConstantVal dv.value .safeDef
        if b ≠ 0 then .error b
        else match lkenv.addConst (.defnInfo dv) with | some e' => .ok e' | none => .error 2
    else .ok (lkenv.setConst (.defnInfo dv))
@[expose] def lkEnvAddThmPure (tc : LkTcOracle) (lkenv : LkEnv) (tv : LkTheoremVal)
    (check : Bool) : Except Nat LkEnv :=
  if check then
    let e := lkCheckCValPure tc lkenv tv.toConstantVal .safeDef
    if e ≠ 0 then .error e
    else if !tc.isProp lkenv tv.toConstantVal.type then .error 12
    else
      let b := lkCheckValPure tc lkenv tv.toConstantVal tv.value .safeDef
      if b ≠ 0 then .error b
      else match lkenv.addConst (.thmInfo tv) with | some e' => .ok e' | none => .error 2
  else .ok (lkenv.setConst (.thmInfo tv))
@[expose] def lkEnvAddOpaquePure (tc : LkTcOracle) (lkenv : LkEnv) (ov : LkOpaqueVal)
    (check : Bool) : Except Nat LkEnv :=
  if check then
    let e := lkCheckCValPure tc lkenv ov.toConstantVal .safeDef
    if e ≠ 0 then .error e
    else
      let b := lkCheckValPure tc lkenv ov.toConstantVal ov.value .safeDef
      if b ≠ 0 then .error b
      else match lkenv.addConst (.opaqueInfo ov) with | some e' => .ok e' | none => .error 2
  else .ok (lkenv.setConst (.opaqueInfo ov))
/-- Pure `add_mutual`: ALWAYS rejects `vs = []` and `first.safety = .safeDef` even when
`check = false` (`src/kernel/environment.cpp:229-273`), enforces uniform safety/lparams &
nodup intra-block names, provisionally inserts all `vs` (overwriting when `check = false`, P1-13),
then validates bodies (atomic on error). -/
@[expose] def lkEnvAddMutualPure (tc : LkTcOracle) (lkenv : LkEnv) (vs : List LkDefinitionVal)
    (check : Bool) : Except Nat LkEnv :=
  match vs with
  | [] => .error 13
  | first :: _ =>
    if first.safety == .safeDef then .error 13
    else
      let safety := first.safety
      let lps := first.toConstantVal.levelParams
      let hdrOk : Bool :=
        if !check then true
        else
          lkCheckDupUnivParamsPure (vs.map fun v => v.toConstantVal.name) &&
          vs.all fun v =>
            v.safety == safety && v.toConstantVal.levelParams == lps &&
            lkCheckCValPure tc lkenv v.toConstantVal safety == 0
      if !hdrOk then .error 13
      else if check && vs.any (fun v => lkenv.contains v.toConstantVal.name) then .error 2
      else
        let e1 := vs.foldl (fun acc v => acc.setConst (.defnInfo v)) lkenv
        if !check then .ok e1
        else if vs.all (fun v => lkCheckValPure tc e1 v.toConstantVal v.value safety == 0) then
          .ok e1
        else .error 3
/-- Unified pure 7-tag dispatcher matching `lk_env_add_decl` (`environment.cpp:270-300`). -/
@[expose] def lkEnvAddDeclPure (tc : LkTcOracle) (lkenv : LkEnv) (decl : LkDecl)
    (check : Bool) : Except Nat LkEnv :=
  let doCheck := lkAddDeclCheckFlag lkenv.trustLevel check
  match decl with
  | .quotDecl => lkEnvAddQuotPure lkenv
  | .axDecl av => lkEnvAddAxiomPure tc lkenv av doCheck
  | .defnDecl dv => lkEnvAddDefnPure tc lkenv dv doCheck
  | .thmDecl tv => lkEnvAddThmPure tc lkenv tv doCheck
  | .opaqueDecl ov => lkEnvAddOpaquePure tc lkenv ov doCheck
  | .mutualDefnDecl vs => lkEnvAddMutualPure tc lkenv vs doCheck
  | .inductDecl _ _ _ _ => .error 13
end
private theorem lkEnv_addConst_pres {lkenv lkenv' : LkEnv} {ci : LkConstInfo}
    (hadd : lkenv.addConst ci = some lkenv') :
    lkenv.find? ci.name = none ∧ lkenv'.quotInit = lkenv.quotInit ∧
    lkenv'.trustLevel = lkenv.trustLevel ∧ lkenv'.find? ci.name = some ci ∧
    ∀ nm c, lkenv.find? nm = some c → lkenv'.find? nm = some c := by
  unfold LkEnv.addConst at hadd; by_cases hc : lkenv.contains ci.name = true; · simp [hc] at hadd
  have hcF := Bool.eq_false_iff.mpr hc
  simp only [hcF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd
  have hnone : lkenv.find? ci.name = none := by
    unfold LkEnv.contains at hcF
    simpa [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using hcF
  subst hadd; refine ⟨hnone, rfl, rfl, by unfold LkEnv.find?; simp, fun nm c hf => ?_⟩
  have hne : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr fun h => by
    subst h; rw [hnone] at hf; cases hf
  unfold LkEnv.find? at hf ⊢; simp only [List.find?_cons, hne]; exact hf
private theorem lkCheckCValPure_ok {tc : LkTcOracle} {lkenv : LkEnv} {cv : LkConstantVal}
    {s : LkDefSafety} (h : lkCheckCValPure tc lkenv cv s = 0) :
    lkenv.contains cv.name = false ∧ cv.levelParams.Nodup ∧
    lkCheckNoMVarNoFVarPure cv.type = 0 ∧ lkCheckNoLooseBVarsPure cv.type = true ∧
    tc.checkTy lkenv s cv.levelParams cv.type = true := by
  unfold lkCheckCValPure at h; dsimp only at h
  by_cases h1 : lkenv.contains cv.name = true; · simp [h1] at h
  have h1F := Bool.eq_false_iff.mpr h1
  rw [h1F] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : lkCheckDupUnivParamsPure cv.levelParams = true
  · rw [h2] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : lkCheckNoMVarNoFVarPure cv.type ≠ 0; · rw [ite_eq_left h3] at h; exact absurd h h3
    have h3z := Classical.not_not.mp h3; rw [ite_eq_right h3] at h
    by_cases h4 : lkCheckNoLooseBVarsPure cv.type = true
    · rw [h4] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h5 : tc.checkTy lkenv s cv.levelParams cv.type = true
      · exact ⟨h1F, (lkCheckDupUnivParamsPure_iff_nodup _).mp h2, h3z, h4, h5⟩
      · simp [Bool.eq_false_iff.mpr h5] at h
    · simp [Bool.eq_false_iff.mpr h4] at h
  · simp [Bool.eq_false_iff.mpr h2] at h
private theorem lkCheckValPure_ok {tc : LkTcOracle} {lkenv : LkEnv} {cv : LkConstantVal}
    {val : LkExpr} {s : LkDefSafety} (h : lkCheckValPure tc lkenv cv val s = 0) :
    lkCheckNoMVarNoFVarPure val = 0 ∧ lkCheckNoLooseBVarsPure val = true ∧
    tc.checkVal lkenv s cv.levelParams val cv.type = true := by
  unfold lkCheckValPure at h; dsimp only at h
  by_cases h1 : lkCheckNoMVarNoFVarPure val ≠ 0; · rw [ite_eq_left h1] at h; exact absurd h h1
  have h1z := Classical.not_not.mp h1; rw [ite_eq_right h1] at h
  by_cases h2 : lkCheckNoLooseBVarsPure val = true
  · rw [h2] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : tc.checkVal lkenv s cv.levelParams val cv.type = true; · exact ⟨h1z, h2, h3⟩
    · simp [Bool.eq_false_iff.mpr h3] at h
  · simp [Bool.eq_false_iff.mpr h2] at h
private theorem trEnv'_addConst_common {lkenv lkenv' : LkEnv} {env env' : VEnv}
    {ci : LkConstInfo} {ty' : VExpr}
    (htr : TrEnv' lkenv env) (hwf' : env'.WF) (hle : env.LE env')
    (hadd : lkenv.addConst ci = some lkenv')
    (hnd : ci.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type ty')
    (hisTy : env'.IsType ci.toConstantVal.levelParams.length [] ty')
    (hcIn' : env'.constants (lkNameToVName ci.name) =
      some ⟨ci.toConstantVal.levelParams.length, ty'⟩)
    (hNewDefn : ∀ dv, ci = .defnInfo dv → dv.safety = .safeDef →
      ∃ val', TrExprS env' lkenv' dv.toConstantVal.levelParams .empty dv.value val' ∧
        env'.IsDefEq dv.toConstantVal.levelParams.length []
          (.const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length)) val' ty') :
    TrEnv' lkenv' env' := by
  obtain ⟨hnone, hqi', _, hfindSelf, hpres⟩ := lkEnv_addConst_pres hadd
  have hciTr : TrConstVal env' lkenv' ci.toConstantVal ⟨ci.toConstantVal.levelParams.length, ty'⟩ :=
    ⟨hnd, rfl, trExprS_mono_env hle hpres htrTy, hisTy⟩
  have hadd' : lkenv' =
      { constants := (ci.name, ci) :: lkenv.constants, quotInit := lkenv.quotInit,
        trustLevel := lkenv.trustLevel } := by
    unfold LkEnv.addConst at hadd
    have hcF : lkenv.contains ci.name = false := by unfold LkEnv.contains; simp [hnone]
    simp only [hcF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd; exact hadd.symm
  refine ⟨hwf', ?_, fun hq => by
    rw [hqi'] at hq; have hq0 := htr.quot_tr hq
    exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
      hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩, ?_⟩
  · intro nm c hf; rw [hadd'] at hf; unfold LkEnv.find? at hf
    by_cases heq : ci.name = nm; · subst heq; simp at hf; subst hf; exact ⟨_, hcIn', hciTr⟩
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr heq] at hf
    obtain ⟨vc, hvc, hnd0, huv0, htr0, u0, hu0⟩ := htr.consts_tr nm c hf
    exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hpres htr0, u0, hu0.mono_env hle⟩
  · intro nm dv hfd hs; rw [hadd'] at hfd; unfold LkEnv.findDefn? LkEnv.find? at hfd
    by_cases heq : ci.name = nm
    · subst heq; simp only [List.find?_cons, beq_self_eq_true, Option.map_some] at hfd
      cases ci with
      | defnInfo dv0 =>
        simp only [Option.some.injEq] at hfd; subst hfd
        obtain ⟨val', htrV, hdeq⟩ := hNewDefn dv0 rfl hs
        exact ⟨⟨dv0.toConstantVal.levelParams.length, ty'⟩, val', hcIn', htrV, hdeq⟩
      | _ => simp at hfd
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr heq] at hfd
    obtain ⟨vc, val', hvc, htrV, hdeq⟩ := htr.defns_tr nm dv hfd hs
    exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hpres htrV, hdeq.mono_env hle⟩
public section
theorem lkEnvAddAxiomPure_sound {tc : LkTcOracle} (htc : LkTcOracleSound tc)
    {lkenv lkenv' : LkEnv} {env : VEnv} {av : LkAxiomVal} (htr : TrEnv' lkenv env)
    (hsafe : av.isUnsafe = false)
    (hFresh : env.constants (lkNameToVName av.toConstantVal.name) = none)
    (hok : lkEnvAddAxiomPure tc lkenv av true = .ok lkenv') :
    ∃ env' : VEnv, AddAxiom lkenv env av lkenv' env' ∧ TrEnv' lkenv' env' ∧
      env'.WF ∧ env.LE env' := by
  unfold lkEnvAddAxiomPure at hok; simp only [hsafe, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases he : lkCheckCValPure tc lkenv av.toConstantVal .safeDef ≠ 0; · simp [he] at hok
  have he0 := Classical.not_not.mp he; rw [ite_eq_right he] at hok
  cases hadd : lkenv.addConst (.axInfo av) with
  | none => simp [hadd] at hok
  | some e' =>
    simp only [hadd, Except.ok.injEq] at hok; subst hok
    obtain ⟨_, hnd, hnm, hlb, htyOk⟩ := lkCheckCValPure_ok he0
    obtain ⟨ty', u, htrTy, hhasTy, hwfTy⟩ := htc.checkTy_sound htr hnd hnm hlb htyOk
    have hvd : VEnv.AddDecl env
        (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
        (env.addConstRaw (lkNameToVName av.toConstantVal.name)
          ⟨av.toConstantVal.levelParams.length, ty'⟩) := .ax hFresh hhasTy hwfTy
    have hAx : AddAxiom lkenv env av e' _ := ⟨hsafe, hnd, hadd, ty', htrTy, hvd⟩
    have hWfLe := AddLkDecl.preserves_wf_safe htr.env_wf (decl := .axDecl av) trivial hAx
    exact ⟨_, hAx, trEnv'_addConst_common htr hWfLe.1 hWfLe.2 hadd hnd htrTy
      ⟨u, hhasTy.mono_env hWfLe.2⟩
      (by simp [VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc), hWfLe.1, hWfLe.2⟩
theorem lkEnvAddDefnPure_safe_sound {tc : LkTcOracle} (htc : LkTcOracleSound tc)
    {lkenv lkenv' : LkEnv} {env : VEnv} {dv : LkDefinitionVal} (htr : TrEnv' lkenv env)
    (hsafe : dv.safety = .safeDef)
    (hFresh : env.constants (lkNameToVName dv.toConstantVal.name) = none)
    (hok : lkEnvAddDefnPure tc lkenv dv true = .ok lkenv') :
    ∃ env' : VEnv, AddDefn lkenv env dv lkenv' env' ∧ TrEnv' lkenv' env' ∧
      env'.WF ∧ env.LE env' := by
  unfold lkEnvAddDefnPure at hok; simp only [hsafe, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hok
  by_cases he : lkCheckCValPure tc lkenv dv.toConstantVal .safeDef ≠ 0; · simp [he] at hok
  have he0 := Classical.not_not.mp he; rw [ite_eq_right he] at hok
  by_cases hb : lkCheckValPure tc lkenv dv.toConstantVal dv.value .safeDef ≠ 0; · simp [hb] at hok
  have hb0 := Classical.not_not.mp hb; rw [ite_eq_right hb] at hok
  cases hadd : lkenv.addConst (.defnInfo dv) with
  | none => simp [hadd] at hok
  | some e' =>
    simp only [hadd, Except.ok.injEq] at hok; subst hok
    obtain ⟨_, hnd, hnm, hlb, htyOk⟩ := lkCheckCValPure_ok he0
    obtain ⟨hnmV, hlbV, hvalOk⟩ := lkCheckValPure_ok hb0
    obtain ⟨ty', u, htrTy, hhasTy, hwfTy⟩ := htc.checkTy_sound htr hnd hnm hlb htyOk
    obtain ⟨val', htrV, hhasV, hwfV⟩ := htc.checkVal_sound htr hnd hnmV hlbV htrTy hvalOk
    let env' := (env.addConstRaw (lkNameToVName dv.toConstantVal.name)
      ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
      ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩
    have hvd : VEnv.AddDecl env
        (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
        env' := .defn hFresh hhasTy hhasV hwfTy hwfV
    have hDef : AddDefn lkenv env dv e' env' := ⟨hsafe, hnd, hadd, ty', val', htrTy, htrV, hvd⟩
    have hWfLe := AddLkDecl.preserves_wf_safe htr.env_wf (decl := .defnDecl dv) trivial hDef
    obtain ⟨_, _, _, _, hpres⟩ := lkEnv_addConst_pres hadd
    refine ⟨env', hDef, trEnv'_addConst_common htr hWfLe.1 hWfLe.2 hadd hnd htrTy
      ⟨u, hhasTy.mono_env hWfLe.2⟩
      (by simp [env', VEnv.addDefEq, VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun dv0 hci _ => by
        cases hci; refine ⟨val', trExprS_mono_env hWfLe.2 hpres htrV, ?_⟩
        have hEx := VEnv.IsDefEq.extra (env := env') (U := dv.toConstantVal.levelParams.length)
          (Γ := []) (df := ⟨dv.toConstantVal.levelParams.length,
            .const (lkNameToVName dv.toConstantVal.name)
              (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩)
          (ls := VLevel.params dv.toConstantVal.levelParams.length)
          (Or.inr rfl) (VLevel.params_length _) (VLevel.params_wf _)
        have hCId : (VExpr.const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length)).instL
            (VLevel.params dv.toConstantVal.levelParams.length) =
            .const (lkNameToVName dv.toConstantVal.name)
              (VLevel.params dv.toConstantVal.levelParams.length) :=
          VExpr.instL_id (VLevel.params_wf _)
        rwa [hCId, VExpr.instL_id hwfV.1, VExpr.instL_id hwfTy.1] at hEx), hWfLe.1, hWfLe.2⟩
theorem lkEnvAddThmPure_sound {tc : LkTcOracle} (htc : LkTcOracleSound tc)
    {lkenv lkenv' : LkEnv} {env : VEnv} {tv : LkTheoremVal} (htr : TrEnv' lkenv env)
    (hFresh : env.constants (lkNameToVName tv.toConstantVal.name) = none)
    (hok : lkEnvAddThmPure tc lkenv tv true = .ok lkenv') :
    ∃ env' : VEnv, AddThm lkenv env tv lkenv' env' ∧ TrEnv' lkenv' env' ∧
      env'.WF ∧ env.LE env' := by
  unfold lkEnvAddThmPure at hok; simp only [↓reduceIte] at hok
  by_cases he : lkCheckCValPure tc lkenv tv.toConstantVal .safeDef ≠ 0; · simp [he] at hok
  have he0 := Classical.not_not.mp he; rw [ite_eq_right he] at hok
  cases hp : tc.isProp lkenv tv.toConstantVal.type; · simp [hp] at hok
  simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hb : lkCheckValPure tc lkenv tv.toConstantVal tv.value .safeDef ≠ 0; · simp [hb] at hok
  have hb0 := Classical.not_not.mp hb; rw [ite_eq_right hb] at hok
  cases hadd : lkenv.addConst (.thmInfo tv) with
  | none => simp [hadd] at hok
  | some e' =>
    simp only [hadd, Except.ok.injEq] at hok; subst hok
    obtain ⟨_, hnd, hnm, hlb, htyOk⟩ := lkCheckCValPure_ok he0
    obtain ⟨hnmV, hlbV, hvalOk⟩ := lkCheckValPure_ok hb0
    obtain ⟨ty', _, htrTy, _, hwfTy⟩ := htc.checkTy_sound htr hnd hnm hlb htyOk
    have hPropTy := htc.isProp_sound htr htrTy hp
    obtain ⟨val', htrV, hhasV, hwfV⟩ := htc.checkVal_sound htr hnd hnmV hlbV htrTy hvalOk
    have hvd : VEnv.AddDecl env
        (.thm (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty' val')
        (env.addConstRaw (lkNameToVName tv.toConstantVal.name)
          ⟨tv.toConstantVal.levelParams.length, ty'⟩) := .thm hFresh hPropTy hhasV hwfTy hwfV
    have hThm : AddThm lkenv env tv e' _ := ⟨hnd, hadd, ty', val', htrTy, htrV, hvd⟩
    have hWfLe := AddLkDecl.preserves_wf_safe htr.env_wf (decl := .thmDecl tv) trivial hThm
    exact ⟨_, hThm, trEnv'_addConst_common htr hWfLe.1 hWfLe.2 hadd hnd htrTy
      ⟨.zero, hPropTy.mono_env hWfLe.2⟩
      (by simp [VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc), hWfLe.1, hWfLe.2⟩
theorem lkEnvAddOpaquePure_sound {tc : LkTcOracle} (htc : LkTcOracleSound tc)
    {lkenv lkenv' : LkEnv} {env : VEnv} {ov : LkOpaqueVal} (htr : TrEnv' lkenv env)
    (hsafe : ov.isUnsafe = false)
    (hFresh : env.constants (lkNameToVName ov.toConstantVal.name) = none)
    (hok : lkEnvAddOpaquePure tc lkenv ov true = .ok lkenv') :
    ∃ env' : VEnv, AddOpaque lkenv env ov lkenv' env' ∧ TrEnv' lkenv' env' ∧
      env'.WF ∧ env.LE env' := by
  unfold lkEnvAddOpaquePure at hok; simp only [↓reduceIte] at hok
  by_cases he : lkCheckCValPure tc lkenv ov.toConstantVal .safeDef ≠ 0; · simp [he] at hok
  have he0 := Classical.not_not.mp he; rw [ite_eq_right he] at hok
  by_cases hb : lkCheckValPure tc lkenv ov.toConstantVal ov.value .safeDef ≠ 0; · simp [hb] at hok
  have hb0 := Classical.not_not.mp hb; rw [ite_eq_right hb] at hok
  cases hadd : lkenv.addConst (.opaqueInfo ov) with
  | none => simp [hadd] at hok
  | some e' =>
    simp only [hadd, Except.ok.injEq] at hok; subst hok
    obtain ⟨_, hnd, hnm, hlb, htyOk⟩ := lkCheckCValPure_ok he0
    obtain ⟨hnmV, hlbV, hvalOk⟩ := lkCheckValPure_ok hb0
    obtain ⟨ty', u, htrTy, hhasTy, hwfTy⟩ := htc.checkTy_sound htr hnd hnm hlb htyOk
    obtain ⟨val', htrV, hhasV, hwfV⟩ := htc.checkVal_sound htr hnd hnmV hlbV htrTy hvalOk
    have hvd : VEnv.AddDecl env
        (.opaq (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val')
        (env.addConstRaw (lkNameToVName ov.toConstantVal.name)
          ⟨ov.toConstantVal.levelParams.length, ty'⟩) := .opaq hFresh hhasTy hhasV hwfTy hwfV
    have hOp : AddOpaque lkenv env ov e' _ := ⟨hsafe, hnd, hadd, ty', val', htrTy, htrV, hvd⟩
    have hWfLe := AddLkDecl.preserves_wf_safe htr.env_wf (decl := .opaqueDecl ov) trivial hOp
    exact ⟨_, hOp, trEnv'_addConst_common htr hWfLe.1 hWfLe.2 hadd hnd htrTy
      ⟨u, hhasTy.mono_env hWfLe.2⟩
      (by simp [VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc), hWfLe.1, hWfLe.2⟩
/-- `lkEnvAddMutualPure` ALWAYS rejects empty `vs` and `first.safety = .safeDef`, even when
`check = false` or `trustLevel > 1024` (`src/kernel/environment.cpp:227-231`). -/
theorem lkEnvAddMutualPure_rejects_empty_and_safe (tc : LkTcOracle) (lkenv : LkEnv)
    (check : Bool) :
    lkEnvAddMutualPure tc lkenv [] check = .error 13 ∧
    ∀ v rest, v.safety = .safeDef →
      lkEnvAddMutualPure tc lkenv (v :: rest) check = .error 13 := by
  exact ⟨rfl, fun v rest hs => by simp [lkEnvAddMutualPure, hs]⟩
/-- Structural preconditions extracted from any successful checked `lkEnvAddMutualPure`, bridging
directly to `Spec/TrEnv.lean`'s `AddMutual` header invariants! -/
theorem lkEnvAddMutualPure_checked_inv {tc : LkTcOracle} {lkenv lkenv' : LkEnv}
    {vs : List LkDefinitionVal} (hok : lkEnvAddMutualPure tc lkenv vs true = .ok lkenv') :
    ∃ (first : LkDefinitionVal) (rest : List LkDefinitionVal),
      vs = first :: rest ∧ first.safety ≠ .safeDef ∧
      first.toConstantVal.levelParams.Nodup ∧ (vs.map fun v => v.toConstantVal.name).Nodup ∧
      (∀ v ∈ vs, v.safety = first.safety ∧
        v.toConstantVal.levelParams = first.toConstantVal.levelParams ∧
        lkenv.contains v.toConstantVal.name = false) ∧
      lkenv' = vs.foldl (fun acc v => acc.setConst (.defnInfo v)) lkenv := by
  cases vs with
  | nil => simp [lkEnvAddMutualPure] at hok
  | cons first rest =>
    unfold lkEnvAddMutualPure at hok; dsimp only at hok
    by_cases hs : (first.safety == .safeDef) = true; · simp [hs] at hok
    have hneS : first.safety ≠ .safeDef := by simpa [beq_iff_eq] using hs
    have hsF := Bool.eq_false_iff.mpr hs
    rw [hsF] at hok; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hok
    cases hndB : lkCheckDupUnivParamsPure ((first :: rest).map fun v => v.toConstantVal.name)
    · rw [hndB] at hok; simp at hok
    rw [hndB] at hok; simp only [Bool.true_and] at hok
    cases hall : (first :: rest).all (fun v => v.safety == first.safety &&
        v.toConstantVal.levelParams == first.toConstantVal.levelParams &&
        lkCheckCValPure tc lkenv v.toConstantVal first.safety == 0)
    · rw [hall] at hok; simp at hok
    rw [hall] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hany : (first :: rest).any (fun v => lkenv.contains v.toConstantVal.name) = true
    · rw [hany] at hok; simp at hok
    have hanyF := Bool.eq_false_iff.mpr hany
    rw [hanyF] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
    cases hval : (first :: rest).all (fun v =>
        lkCheckValPure tc ((first :: rest).foldl (fun acc v => acc.setConst (.defnInfo v)) lkenv)
          v.toConstantVal v.value first.safety == 0)
    · rw [hval] at hok; simp at hok
    rw [hval] at hok; simp only [↓reduceIte, Except.ok.injEq] at hok
    have hallP := List.all_eq_true.mp hall
    have hfirst := hallP first List.mem_cons_self
    simp only [Bool.and_eq_true, beq_iff_eq] at hfirst
    obtain ⟨_, hndLp, _, _, _⟩ := lkCheckCValPure_ok hfirst.2
    refine ⟨first, rest, rfl, hneS, hndLp, (lkCheckDupUnivParamsPure_iff_nodup _).mp hndB,
      fun v hv => ?_, hok.symm⟩
    have hvP := hallP v hv; simp only [Bool.and_eq_true, beq_iff_eq] at hvP
    exact ⟨hvP.1.1, hvP.1.2, (lkCheckCValPure_ok hvP.2).1⟩
/-! ## 2. FrameCalc WP Proofs for All `6/6` `lkAddDeclChecks_fns` & Closed `ModuleOk` -/
/-- Direct read-only list of `UpNameAt` names in memory `m`. -/
@[expose] def lkUpNameListAt (m : Mem 64) : List LkName → BitVec 64 → Prop
  | [], p => isTaggedScalar p = true
  | x :: xs, p =>
    isTaggedScalar p = false ∧
    ∃ (hp tp : BitVec 64) (Rh Rt : Mem 64 → Prop),
      (cell64 (p + 8#64) hp ⋆ Rh) m ∧ (cell64 (p + 16#64) tp ⋆ Rt) m ∧
      UpNameAt m hp x ∧ lkUpNameListAt m xs tp
theorem lkUpNameListAt_det {m : Mem 64} {xs ys : List LkName} {p : BitVec 64}
    (hx : lkUpNameListAt m xs p) (hy : lkUpNameListAt m ys p) : xs = ys := by
  induction xs generalizing ys p with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => dsimp only [lkUpNameListAt] at hx hy; rw [hy.1] at hx; cases hx
  | cons x xs ih =>
    cases ys with
    | nil => dsimp only [lkUpNameListAt] at hx hy; rw [hx.1] at hy; cases hy
    | cons y ys =>
      rcases hx with ⟨_, hpx, tpx, Rhx, Rtx, hmhx, hmtx, hnx, hxs⟩
      rcases hy with ⟨_, hpy, tpy, Rhy, Rty, hmhy, hmty, hny, hys⟩
      have hh : hpx = hpy :=
        Option.some.inj ((loadVal_cell64 hmhx).symm.trans (loadVal_cell64 hmhy))
      have ht : tpx = tpy :=
        Option.some.inj ((loadVal_cell64 hmtx).symm.trans (loadVal_cell64 hmty))
      subst hh; subst ht; rw [upNameAt_det hnx hny, ih hxs hys]
@[expose] def lkCheckNameSpec : Spec [i64, i64, i64] [i32] :=
  fun (pool, env, nm, ()) m Q _ =>
    if env = 0#64 ∨ nm = 0#64 then Q (13#32, ()) m
    else lkCps lkEnvContainsSpec (pool, env, nm, ())
      (fun (c, ()) m1 => Q (if c ≠ 0#32 then 2#32 else 0#32, ()) m1) m
@[expose] def lkCheckDupUnivParamsSpec : Spec [i64, i64] [i32] :=
  fun (_pool, lps, ()) m Q _ =>
    if lps = 0#64 then Q (13#32, ()) m
    else ∃ xs : List LkName, lkUpNameListAt m xs lps ∧
      Q (if xs.Nodup then 0#32 else 13#32, ()) m
@[expose] def lkCheckNoMVarNoFVarSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    if e = 0#64 ∨ isTaggedScalar e = true then Q (13#32, ()) m
    else ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr e hdr ⋆ Rh) m ∧
      if hdr.tag.setWidth 32 = 2#32 then Q (4#32, ()) m
      else if (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) then Q (13#32, ()) m
      else if hdr.csSz.toNat < 16 + hdr.other.toNat * 8 then
        Q (if hdr.tag.setWidth 32 = 1#32 then 5#32 else 13#32, ()) m
      else ∃ (d : BitVec 64) (Rd : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr e hdr ⋆
         cell64 (e + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ Rd) m ∧
        Q (if lkDataHasExprMVar d || lkDataHasLevelMVar d then 4#32
           else if hdr.tag.setWidth 32 = 1#32 || lkDataHasFVar d then 5#32 else 0#32, ()) m
@[expose] def lkCheckNoLooseBVarsSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    if e = 0#64 ∨ isTaggedScalar e = true then Q (13#32, ()) m
    else ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr e hdr ⋆ Rh) m ∧
      if hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) then
        Q (13#32, ()) m
      else if hdr.csSz.toNat < 16 + hdr.other.toNat * 8 then Q (13#32, ()) m
      else ∃ (d : BitVec 64) (Rd : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr e hdr ⋆
         cell64 (e + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ Rd) m ∧
        Q (if lkDataLooseBVarRange d ≠ 0 then 13#32 else 0#32, ()) m
@[expose] def lkNameListEqSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ xs ys : List LkName, lkUpNameListAt m xs a ∧ lkUpNameListAt m ys b ∧
      Q (if xs = ys then 1#32 else 0#32, ()) m
/-- Inductive CPS contract for `lk_env_rollback_mutual` erasing up to `stop` or scalar nil. -/
@[expose] def lkRollbackListSeg (rt pool env stop : BitVec 64) :
    Nat → BitVec 64 → Mem 64 → Post [] → Prop
  | 0, cur, m, Q => (cur = stop ∨ isTaggedScalar cur = true) ∧ Q () m
  | n + 1, cur, m, Q =>
    cur ≠ stop ∧ isTaggedScalar cur = false ∧
    lkCps lkListHeadSpec (cur, ()) (fun (v, ()) =>
    lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cv, ()) =>
    lkCps (lkFieldGetSpec 0) (cv, ()) (fun (nm, ()) =>
    lkCps lkEnvEraseSpec (rt, pool, env, nm, ()) (fun _ =>
    lkCps lkListTailSpec (cur, ()) (fun (nxt, ()) m' =>
      lkRollbackListSeg rt pool env stop n nxt m' Q))))) m
@[expose] def lkEnvRollbackMutualSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (rt, pool, env, vs, stop, ()) m Q _ => ∃ n : Nat, lkRollbackListSeg rt pool env stop n vs m Q
theorem lk_check_name_wp (Γ : Env) (hCont : Γ.Has "lk_env_contains" lkEnvContainsSpec) :
    ∀ xs m Q X, lkCheckNameSpec xs m Q X → Func.wp Γ lk_check_name.body xs m Q X := by
  dsimp [lk_check_name]; rintro ⟨pool, env, nm, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_check_name_body; dsimp only [lkCheckNameSpec] at h
  by_cases hb : env = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases he : env = 0#64; · subst he; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have he : env ≠ 0#64 := fun hx => hb (Or.inl hx); have hn : nm ≠ 0#64 := fun hx => hb (Or.inr hx)
  sym => fsteps; ftactic =>
  refine wp_call_m hCont lkEnvContainsSpec_mono h ?_; clear h; rintro ⟨c, ⟨⟩⟩ _ h
  by_cases hc : c ≠ 0#32; · rw [ite_eq_left hc] at h; sym => fsteps
  rw [ite_eq_right hc] at h; have hc0 : c = 0#32 := Classical.not_not.mp hc
  subst hc0; sym => fsteps
theorem lk_check_dup_univ_params_wp (Γ : Env)
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec) (hTail : Γ.Has "lk_list_tail" lkListTailSpec)
    (hNeq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec) :
    ∀ xs m Q X, lkCheckDupUnivParamsSpec xs m Q X →
      Func.wp Γ lk_check_dup_univ_params.body xs m Q X := by
  dsimp [lk_check_dup_univ_params]; rintro ⟨pool, lps, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_check_dup_univ_params_body; dsimp only [lkCheckDupUnivParamsSpec] at h
  by_cases h0 : lps = 0#64; · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  rw [ite_eq_right h0] at h; rcases h with ⟨xs0, hxs0, hQ0⟩
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record_pure (ts := [i64]) (α := BitVec 64 × List LkName)
    (fun s => (s.1, ())) (fun s => s.2.length)
    (fun s => lkUpNameListAt m s.2 s.1 ∧ (s.2.Nodup ↔ xs0.Nodup))
    (fun _L hL => hL (lps, xs0) ⟨hxs0, Iff.rfl⟩)
    fun _L ⟨cur, xs⟩ ⟨hcur, hiff⟩ ih => ?_
  dsimp only [Blocks.get] at hcur hiff ⊢
  cases xs with
  | nil =>
    have hand := (isTaggedScalar_iff_and1_ne cur).mp hcur
    have hnd : xs0.Nodup := hiff.mp List.nodup_nil
    rw [ite_eq_left hnd] at hQ0; clear ih; sym => fsteps
  | cons x rest =>
    rcases hcur with ⟨hns, hp, tp, Rh, Rt, hmh, hmt, hnx, hrest⟩
    have hand0 := (isTaggedScalar_false_iff_and1_eq cur).mp hns
    sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val, lkListHeadSpec]
    refine ⟨hp, Rh, hmh, ?_⟩
    apply wp_call_of_spec; apply hTail; dsimp only [vals, Arg.val, lkListTailSpec]
    refine ⟨tp, Rt, hmt, ?_⟩
    sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_pure (ts := [i64]) (α := BitVec 64 × List LkName)
      (fun s => (s.1, ())) (fun s => s.2.length)
      (fun s => lkUpNameListAt m s.2 s.1 ∧ (x ∈ s.2 ↔ x ∈ rest))
      (fun _L2 hL2 => hL2 (tp, rest) ⟨hrest, Iff.rfl⟩)
      fun _L2 ⟨ysP, ys⟩ ⟨hys, hmem⟩ ih2 => ?_
    dsimp only [Blocks.get] at hys hmem ⊢
    cases ys with
    | nil =>
      have handY := (isTaggedScalar_iff_and1_ne ysP).mp hys
      have hxNot : x ∉ rest := fun hm => List.not_mem_nil (hmem.mpr hm)
      have hiff' : rest.Nodup ↔ xs0.Nodup := by
        rw [← hiff, List.nodup_cons]; exact ⟨fun hr => ⟨hxNot, hr⟩, fun h => h.2⟩
      clear ih2; sym => fsteps; ftactic => exact ih (tp, rest) (by simp) ⟨hrest, hiff'⟩
    | cons y ys' =>
      rcases hys with ⟨hnsY, hq, tq, Rhq, Rtq, hmhq, hmtq, hny, hys'⟩
      have handY0 := (isTaggedScalar_false_iff_and1_eq ysP).mp hnsY
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val, lkListHeadSpec]
      refine ⟨hq, Rhq, hmhq, ?_⟩
      by_cases hpq : hp = hq
      · subst hpq; have hxy : x = y := upNameAt_det hnx hny
        have hxIn : x ∈ rest := hmem.mp (hxy ▸ List.mem_cons_self)
        have hnotNd : ¬ xs0.Nodup := fun hnd => (List.nodup_cons.mp (hiff.mpr hnd)).1 hxIn
        rw [ite_eq_right hnotNd] at hQ0; clear ih ih2; sym => fsteps
      · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hNeq
        dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
        refine ⟨x, y, hnx, hny, ?_⟩
        by_cases hxy : x = y
        · rw [ite_eq_left hxy]; have hxIn : x ∈ rest := hmem.mp (hxy ▸ List.mem_cons_self)
          have hnotNd : ¬ xs0.Nodup := fun hnd => (List.nodup_cons.mp (hiff.mpr hnd)).1 hxIn
          rw [ite_eq_right hnotNd] at hQ0; clear ih ih2; sym => fsteps
        · rw [ite_eq_right hxy]; sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTail; dsimp only [vals, Arg.val, lkListTailSpec]
          refine ⟨tq, Rtq, hmtq, ?_⟩
          have hmem' : x ∈ ys' ↔ x ∈ rest := by
            rw [← hmem, List.mem_cons]; exact ⟨fun h => Or.inr h, fun h => h.resolve_left hxy⟩
          exact ih2 (tq, ys') (by simp) ⟨hys', hmem'⟩
private theorem ad_hdr_bits (h : LeanObjHdr) :
    (h.toWord >>> 56).setWidth 32 = h.tag.setWidth 32 ∧
    ((11#32 : BitVec 32).toNat < (h.toWord >>> 56).toNat % 2 ^ 32 ↔
      (11#32 : BitVec 32).ult (h.tag.setWidth 32) = true) ∧
    (((h.toWord >>> 32) &&& 0xFFFF#64).toNat <
      (16#64 + (((h.toWord >>> 48) &&& 255#64) <<< 3)).toNat ↔
      h.csSz.toNat < 16 + h.other.toNat * 8) := by
  have hfw := LeanObjHdr.fromWord_toWord h
  have htag : (h.toWord >>> 56).setWidth 32 = h.tag.setWidth 32 := by
    have ht : (h.toWord >>> 56).setWidth 8 = h.tag := congrArg LeanObjHdr.tag hfw
    apply BitVec.eq_of_getLsbD_eq; intro i hi; by_cases h8 : i < 8
    · simpa [BitVec.getLsbD_setWidth, hi, h8] using congrArg (fun x => x.getLsbD i) ht
    · simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        BitVec.getLsbD_of_ge h.tag i (by omega)]
      rw [BitVec.getLsbD_ushiftRight]; exact BitVec.getLsbD_of_ge h.toWord _ (by omega)
  have hcs64 : (h.toWord >>> 32) &&& 0xFFFF#64 = h.csSz.setWidth 64 := by
    have hc : (h.toWord >>> 32).setWidth 16 = h.csSz := congrArg LeanObjHdr.csSz hfw
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : (0xFFFF#64 : BitVec 64).getLsbD i = decide (i < 16) := by
      rw [show (0xFFFF#64 : BitVec 64) = (BitVec.allOnes 16).setWidth 64 by decide]
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
    by_cases h16 : i < 16
    · have := congrArg (fun x => x.getLsbD i) hc
      simp only [BitVec.getLsbD_setWidth, h16, decide_true, Bool.true_and] at this
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, h16, decide_true, Bool.true_and,
        hm, this, Bool.and_true]
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, h16, decide_false,
        Bool.and_false, hm, BitVec.getLsbD_of_ge h.csSz i (by omega)]
  have hno64 : (h.toWord >>> 48) &&& 255#64 = h.other.setWidth 64 := by
    have ho : (h.toWord >>> 48).setWidth 8 = h.other := congrArg LeanObjHdr.other hfw
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : (255#64 : BitVec 64).getLsbD i = decide (i < 8) := by
      rw [show (255#64 : BitVec 64) = (BitVec.allOnes 8).setWidth 64 by decide]
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have := congrArg (fun x => x.getLsbD i) ho
      simp only [BitVec.getLsbD_setWidth, h8, decide_true, Bool.true_and] at this
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, h8, decide_true, Bool.true_and,
        hm, this, Bool.and_true]
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, h8, decide_false,
        Bool.and_false, hm, BitVec.getLsbD_of_ge h.other i (by omega)]
  refine ⟨htag, ?_, ?_⟩
  · have hlt32 : h.tag.toNat < 2 ^ 32 := Nat.lt_trans h.tag.isLt (by decide)
    have ht : (h.toWord >>> 56).toNat % 2 ^ 32 = h.tag.toNat := by
      have := congrArg BitVec.toNat htag
      simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32] at this; exact this
    rw [ht, BitVec.ult, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32]; simp
  · rw [hcs64, hno64]; have hcs := h.csSz.isLt; have hno := h.other.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 by decide,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
theorem lk_check_no_mvar_no_fvar_wp (Γ : Env)
    (hMv : Γ.Has "lk_expr_has_mvar" lkExprHasMVarSpec)
    (hFv : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec) :
    ∀ xs m Q X, lkCheckNoMVarNoFVarSpec xs m Q X →
      Func.wp Γ lk_check_no_mvar_no_fvar.body xs m Q X := by
  dsimp [lk_check_no_mvar_no_fvar]; rintro ⟨e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_check_no_mvar_no_fvar_body; dsimp only [lkCheckNoMVarNoFVarSpec] at h
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb] at h; rcases hb with rfl | hsc; · sym => fsteps
    have hand := (isTaggedScalar_iff_and1_ne e).mp hsc
    by_cases he0 : e = 0#64; · subst he0; sym => fsteps
    sym => fsteps
  rw [ite_eq_right hb] at h; have he0 : e ≠ 0#64 := fun hx => hb (Or.inl hx)
  have hscF : isTaggedScalar e = false := Bool.eq_false_iff.mpr fun hx => hb (Or.inr hx)
  have hand0 := (isTaggedScalar_false_iff_and1_eq e).mp hscF
  rcases h with ⟨hdr, Rh, hmH, hbr⟩
  have hmC : (cell64 e hdr.toWord ⋆ Rh) m := by rwa [← LeanObjHdr.bytesRep_atPtr_eq_cell64]
  obtain ⟨htag, hgtIff, hltIff⟩ := ad_hdr_bits hdr
  by_cases ht2 : hdr.tag.setWidth 32 = 2#32
  · rw [ite_eq_left ht2] at hbr
    have ht2' : (hdr.toWord >>> 56).setWidth 32 = 2#32 := htag.trans ht2; sym => fsteps
  have ht2' : (hdr.toWord >>> 56).setWidth 32 ≠ 2#32 := fun hx => ht2 (htag.symm.trans hx)
  rw [ite_eq_right ht2] at hbr
  by_cases htgt : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left htgt] at hbr; have hgt' := hgtIff.mpr htgt; sym => fsteps
  have hgtN : ¬ ((11#32 : BitVec 32).toNat < (hdr.toWord >>> 56).toNat % 2 ^ 32) :=
    fun hx => htgt (hgtIff.mp hx)
  rw [ite_eq_right htgt] at hbr
  by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hlt] at hbr; have hlt' := hltIff.mpr hlt
    by_cases ht1 : hdr.tag.setWidth 32 = 1#32
    · rw [ite_eq_left ht1] at hbr
      have ht1' : (hdr.toWord >>> 56).setWidth 32 = 1#32 := htag.trans ht1; sym => fsteps
    have ht1' : (hdr.toWord >>> 56).setWidth 32 ≠ 1#32 := fun hx => ht1 (htag.symm.trans hx)
    rw [ite_eq_right ht1] at hbr; sym => fsteps
  have hltN : ¬ (((hdr.toWord >>> 32) &&& 0xFFFF#64).toNat <
      (16#64 + (((hdr.toWord >>> 48) &&& 255#64) <<< 3)).toNat) := fun hx => hlt (hltIff.mp hx)
  rw [ite_eq_right hlt] at hbr
  rcases hbr with ⟨d, Rd, hmD, hQ⟩; sym => fsteps; ftactic =>
  apply wp_call_of_spec; apply hMv; dsimp only [vals, Arg.val, lkExprHasMVarSpec, lkExprDataSpec]
  refine ⟨hdr, d, Rd, hmD, ?_⟩; cases hmv : (lkDataHasExprMVar d || lkDataHasLevelMVar d)
  · simp only [hmv, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
    by_cases ht1 : hdr.tag.setWidth 32 = 1#32
    · simp only [ht1, decide_true, Bool.true_or, ↓reduceIte] at hQ
      have ht1' : (hdr.toWord >>> 56).setWidth 32 = 1#32 := htag.trans ht1; sym => fsteps
    have ht1' : (hdr.toWord >>> 56).setWidth 32 ≠ 1#32 := fun hx => ht1 (htag.symm.trans hx)
    simp only [ht1, decide_false, Bool.false_or] at hQ; sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hFv
    dsimp only [vals, Arg.val, lkExprHasFVarSpec, lkExprDataSpec]
    refine ⟨hdr, d, Rd, hmD, ?_⟩; cases hfv : lkDataHasFVar d
    · simp only [hfv, Bool.false_eq_true, ↓reduceIte] at hQ ⊢; sym => fsteps
    simp only [hfv, ↓reduceIte] at hQ ⊢; have h10 : (1#32 : BitVec 32) ≠ 0#32 := by decide
    sym => fsteps
  simp only [hmv, ↓reduceIte] at hQ ⊢; sym => fsteps
theorem lk_check_no_loose_bvars_wp (Γ : Env)
    (hLb : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec) :
    ∀ xs m Q X, lkCheckNoLooseBVarsSpec xs m Q X →
      Func.wp Γ lk_check_no_loose_bvars.body xs m Q X := by
  dsimp [lk_check_no_loose_bvars]; rintro ⟨e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_check_no_loose_bvars_body; dsimp only [lkCheckNoLooseBVarsSpec] at h
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb] at h; rcases hb with rfl | hsc; · sym => fsteps
    have hand := (isTaggedScalar_iff_and1_ne e).mp hsc
    by_cases he0 : e = 0#64; · subst he0; sym => fsteps
    sym => fsteps
  rw [ite_eq_right hb] at h; have he0 : e ≠ 0#64 := fun hx => hb (Or.inl hx)
  have hscF : isTaggedScalar e = false := Bool.eq_false_iff.mpr fun hx => hb (Or.inr hx)
  have hand0 := (isTaggedScalar_false_iff_and1_eq e).mp hscF
  rcases h with ⟨hdr, Rh, hmH, hbr⟩
  have hmC : (cell64 e hdr.toWord ⋆ Rh) m := by rwa [← LeanObjHdr.bytesRep_atPtr_eq_cell64]
  obtain ⟨htag, hgtIff, hltIff⟩ := ad_hdr_bits hdr
  by_cases ht0 : hdr.tag.setWidth 32 = 0#32
  · rw [ite_eq_left (Or.inl ht0)] at hbr
    have ht0' : (hdr.toWord >>> 56).setWidth 32 = 0#32 := htag.trans ht0; sym => fsteps
  have ht0' : (hdr.toWord >>> 56).setWidth 32 ≠ 0#32 := fun hx => ht0 (htag.symm.trans hx)
  by_cases htgt : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left (Or.inr htgt)] at hbr; have hgt' := hgtIff.mpr htgt; sym => fsteps
  have hgtN : ¬ ((11#32 : BitVec 32).toNat < (hdr.toWord >>> 56).toNat % 2 ^ 32) :=
    fun hx => htgt (hgtIff.mp hx)
  rw [ite_eq_right (not_or.mpr ⟨ht0, htgt⟩)] at hbr
  by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hlt] at hbr; have hlt' := hltIff.mpr hlt; sym => fsteps
  have hltN : ¬ (((hdr.toWord >>> 32) &&& 0xFFFF#64).toNat <
      (16#64 + (((hdr.toWord >>> 48) &&& 255#64) <<< 3)).toNat) := fun hx => hlt (hltIff.mp hx)
  rw [ite_eq_right hlt] at hbr
  rcases hbr with ⟨d, Rd, hmD, hQ⟩; sym => fsteps; ftactic =>
  apply wp_call_of_spec; apply hLb
  dsimp only [vals, Arg.val, lkExprHasLooseBVarsSpec, lkExprDataSpec]
  refine ⟨hdr, d, Rd, hmD, ?_⟩
  by_cases hlb : lkDataLooseBVarRange d ≠ 0; · rw [ite_eq_left hlb] at hQ ⊢; sym => fsteps
  rw [ite_eq_right hlb] at hQ ⊢; sym => fsteps
theorem lk_name_list_eq_wp (Γ : Env)
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec) (hTail : Γ.Has "lk_list_tail" lkListTailSpec)
    (hNeq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec) :
    ∀ xs m Q X, lkNameListEqSpec xs m Q X → Func.wp Γ lk_name_list_eq.body xs m Q X := by
  dsimp [lk_name_list_eq]; rintro ⟨pool, a0, b0, ⟨⟩⟩ m Q X ⟨xs0, ys0, hxs0, hys0, hQ0⟩
  unfold Func.wp lk_name_list_eq_body
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record_pure (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkName × List LkName)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.length)
    (fun s => lkUpNameListAt m s.2.2.1 s.1 ∧ lkUpNameListAt m s.2.2.2 s.2.1 ∧
      (s.2.2.1 = s.2.2.2 ↔ xs0 = ys0))
    (fun _L hL => hL (a0, b0, xs0, ys0) ⟨hxs0, hys0, Iff.rfl⟩)
    fun _L ⟨a, b, xs, ys⟩ ⟨ha, hb, hiff⟩ ih => ?_
  dsimp only [Blocks.get] at ha hb hiff ⊢
  by_cases hab : a = b
  · subst hab; have hxy : xs = ys := lkUpNameListAt_det ha hb
    rw [ite_eq_left (hiff.mp hxy)] at hQ0; clear ih; sym => fsteps
  cases xs with
  | nil =>
    have ha1 := (isTaggedScalar_iff_and1_ne a).mp ha
    cases ys with
    | nil =>
      have hb1 := (isTaggedScalar_iff_and1_ne b).mp hb
      rw [ite_eq_left (hiff.mp rfl)] at hQ0; clear ih; sym => fsteps
    | cons _ _ =>
      have hb0 := (isTaggedScalar_false_iff_and1_eq b).mp hb.1
      have hne : xs0 ≠ ys0 := fun heq => by have hc := hiff.mpr heq; cases hc
      rw [ite_eq_right hne] at hQ0; clear ih; sym => fsteps
  | cons x xs' =>
    have ha0 := (isTaggedScalar_false_iff_and1_eq a).mp ha.1
    cases ys with
    | nil =>
      have hb1 := (isTaggedScalar_iff_and1_ne b).mp hb
      have hne : xs0 ≠ ys0 := fun heq => by have hc := hiff.mpr heq; cases hc
      rw [ite_eq_right hne] at hQ0; clear ih; sym => fsteps
    | cons y ys' =>
      rcases ha with ⟨_, hpa, tpa, Rha, Rta, hmha, hmta, hna, hxs'⟩
      rcases hb with ⟨hnsb, hpb, tpb, Rhb, Rtb, hmhb, hmtb, hnb, hys'⟩
      have hb0 := (isTaggedScalar_false_iff_and1_eq b).mp hnsb
      sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val, lkListHeadSpec]
      refine ⟨hpa, Rha, hmha, ?_⟩
      apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val, lkListHeadSpec]
      refine ⟨hpb, Rhb, hmhb, ?_⟩
      by_cases hpab : hpa = hpb
      · subst hpab; have hxy : x = y := upNameAt_det hna hnb; subst hxy
        sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hTail; dsimp only [vals, Arg.val, lkListTailSpec]
        refine ⟨tpa, Rta, hmta, ?_⟩
        apply wp_call_of_spec; apply hTail; dsimp only [vals, Arg.val, lkListTailSpec]
        refine ⟨tpb, Rtb, hmtb, ?_⟩
        have hiff' : xs' = ys' ↔ xs0 = ys0 := by
          rw [← hiff]; exact ⟨congrArg (List.cons x), fun h => List.cons.inj h |>.2⟩
        exact ih (tpa, tpb, xs', ys') (by simp) ⟨hxs', hys', hiff'⟩
      · sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hNeq
        dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
        refine ⟨x, y, hna, hnb, ?_⟩
        by_cases hxy : x = y
        · subst hxy; rw [ite_eq_left rfl]; sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hTail; dsimp only [vals, Arg.val, lkListTailSpec]
          refine ⟨tpa, Rta, hmta, ?_⟩
          apply wp_call_of_spec; apply hTail; dsimp only [vals, Arg.val, lkListTailSpec]
          refine ⟨tpb, Rtb, hmtb, ?_⟩
          have hiff' : xs' = ys' ↔ xs0 = ys0 := by
            rw [← hiff]; exact ⟨congrArg (List.cons x), fun h => List.cons.inj h |>.2⟩
          exact ih (tpa, tpb, xs', ys') (by simp) ⟨hxs', hys', hiff'⟩
        · rw [ite_eq_right hxy]
          have hne : xs0 ≠ ys0 := fun heq => hxy (List.cons.inj (hiff.mpr heq)).1
          rw [ite_eq_right hne] at hQ0; clear ih; sym => fsteps
theorem lk_env_rollback_mutual_wp (Γ : Env)
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec) (hTail : Γ.Has "lk_list_tail" lkListTailSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseSpec) :
    ∀ xs m Q X, lkEnvRollbackMutualSpec xs m Q X →
      Func.wp Γ lk_env_rollback_mutual.body xs m Q X := by
  dsimp [lk_env_rollback_mutual]; rintro ⟨rt, pool, env, vs, stop, ⟨⟩⟩ m Q X ⟨n0, hseg0⟩
  unfold Func.wp lk_env_rollback_mutual_body
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
    (fun s => (s.2, ())) (fun s => s.1)
    (fun s m1 => lkRollbackListSeg rt pool env stop s.1 s.2 m1 Q)
    (fun _L hL => hL (n0, vs) m hseg0)
    fun _L ⟨n, cur⟩ m1 hseg ih => ?_
  dsimp only [Blocks.get] at hseg ⊢
  cases n with
  | zero =>
    rcases hseg with ⟨hdone, hQ⟩; clear ih
    rcases hdone with rfl | hsc
    · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne cur).mp hsc
      by_cases hst : cur = stop; · subst hst; sym => fsteps
      sym => fsteps
  | succ k =>
    rcases hseg with ⟨hne, hns, hbody⟩
    have hand0 := (isTaggedScalar_false_iff_and1_eq cur).mp hns
    sym => fsteps; ftactic =>
    refine wp_call_m hHead lkListHeadSpec_mono hbody ?_; clear hbody; rintro ⟨v, ⟨⟩⟩ _ h1
    refine wp_call_m hGet (fun _ _ _ _ _ _ ⟨val, R, hm, hq⟩ himp => ⟨val, R, hm, himp _ _ hq⟩)
      h1 ?_; clear h1; rintro ⟨cv, ⟨⟩⟩ _ h2
    refine wp_call_m hNm (lkFieldGetSpec_mono 0) h2 ?_; clear h2; rintro ⟨nm, ⟨⟩⟩ _ h3
    refine wp_call_m hErase lkEnvEraseSpec_mono h3 ?_; clear h3; rintro _ _ h4
    refine wp_call_m hTail (fun _ _ _ _ _ _ ⟨val, R, hm, hq⟩ himp => ⟨val, R, hm, himp _ _ hq⟩)
      h4 ?_; clear h4; rintro ⟨nxt, ⟨⟩⟩ m2 hnext
    exact ih (k, nxt) m2 (Nat.lt_succ_self k) hnext
/-- Core helpers needed by `lkAddDeclChecks_fns` beyond `lkEnvCertMod` (`5` fns). -/
@[expose] def lkAddDeclCoreDeps_fns : List Fn :=
  [ lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar, lk_expr_has_loose_bvars ]
@[expose] def lkAddDeclCoreDepsSpecs : List SpecEntry :=
  [ ⟨"lk_list_head", [i64], [i64], lkListHeadSpec, false⟩
  , ⟨"lk_list_tail", [i64], [i64], lkListTailSpec, false⟩
  , ⟨"lk_expr_has_fvar", [i64], [i32], lkExprHasFVarSpec, false⟩
  , ⟨"lk_expr_has_mvar", [i64], [i32], lkExprHasMVarSpec, false⟩
  , ⟨"lk_expr_has_loose_bvars", [i64], [i32], lkExprHasLooseBVarsSpec, false⟩ ]
@[expose] def lkAddDeclChecksOwnSpecs : List SpecEntry :=
  [ ⟨"lk_check_name", [i64, i64, i64], [i32], lkCheckNameSpec, false⟩
  , ⟨"lk_check_dup_univ_params", [i64, i64], [i32], lkCheckDupUnivParamsSpec, false⟩
  , ⟨"lk_check_no_mvar_no_fvar", [i64], [i32], lkCheckNoMVarNoFVarSpec, false⟩
  , ⟨"lk_check_no_loose_bvars", [i64], [i32], lkCheckNoLooseBVarsSpec, false⟩
  , ⟨"lk_name_list_eq", [i64, i64, i64], [i32], lkNameListEqSpec, false⟩
  , ⟨"lk_env_rollback_mutual", [i64, i64, i64, i64, i64], [], lkEnvRollbackMutualSpec, false⟩ ]
@[expose] def lkAddDeclChecksCertSpecs : List SpecEntry :=
  lkEnvCertSpecs ++ lkAddDeclCoreDepsSpecs ++ lkAddDeclChecksOwnSpecs
/-- Closed acyclic `246`-function module (`235` `lkEnvCertMod` + `5` Core + `6` checks). -/
@[expose] def lkAddDeclChecksCertMod : LeanQbe.T.Module :=
  { fns := lkEnvCertMod.fns ++ lkAddDeclCoreDeps_fns ++ lkAddDeclChecks_fns
    externs := [], exits := [] }
abbrev lkAddDeclChecksCertEnv : Env := Env.ofTable lkAddDeclChecksCertSpecs
end
private theorem tableImpl_app {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hl : fs1.length = ss1.length) (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil => cases ss1 with | nil => exact h2 | cons _ _ => simp at hl
  | cons _ _ ih =>
    cases ss1 with | nil => simp at hl | cons _ _ => exact ⟨h1.1, ih (by simpa using hl) h1.2⟩
private theorem allFns_app {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with | nil => exact h2 | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩
private theorem sat_split {Γ : Env} {s1 s2 : List SpecEntry} (h : Γ.Sat (s1 ++ s2)) :
    Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩
private theorem has_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs} (hm : ⟨nm, as, bs, S, false⟩ ∈ tbl) :
    Γ.Has nm S := Env.Sat.has_of_noExit_false hSat hm rfl
local macro "ad_mem" tbl:ident : tactic =>
  `(tactic| dsimp only [$tbl:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
public section
theorem lkAddDeclChecksCertMod_checkAcyclicTrie :
    lkAddDeclChecksCertMod.checkAcyclicTrie = true := by t_kernel_rfl
theorem lkAddDeclChecksCertSpecs_sigs :
    lkAddDeclChecksCertSpecs.map SpecEntry.sig = lkAddDeclChecksCertMod.fns.map Fn.sig := by
  simp only [lkAddDeclChecksCertSpecs, lkAddDeclChecksCertMod, List.map_append]
  rw [lkEnvCertSpecs_sigs]; rfl
theorem lkAddDeclChecksCert :
    SegCert [] lkAddDeclChecksCertMod.fns lkAddDeclChecksCertSpecs := by
  intro Γ _ hOwn
  obtain ⟨hED, hChk⟩ := sat_split hOwn; obtain ⟨hEnv, hDeps⟩ := sat_split hED
  obtain ⟨h0, _⟩ := sat_split hEnv; obtain ⟨h1, hTbl⟩ := sat_split h0
  obtain ⟨h2, _⟩ := sat_split h1; obtain ⟨h3, hDecl⟩ := sat_split h2
  obtain ⟨_, hRt⟩ := sat_split h3
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := has_mem hRt (by ad_mem lkEnvRuntimeSpecs)
  have hEDat : Γ.Has "lk_expr_data" lkExprDataSpec := has_mem hRt (by ad_mem lkEnvRuntimeSpecs)
  have hNeq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec :=
    has_mem hRt (by ad_mem lkEnvRuntimeSpecs)
  have hHead : Γ.Has "lk_list_head" lkListHeadSpec :=
    has_mem hDeps (by ad_mem lkAddDeclCoreDepsSpecs)
  have hTail : Γ.Has "lk_list_tail" lkListTailSpec :=
    has_mem hDeps (by ad_mem lkAddDeclCoreDepsSpecs)
  have hDepsImpl : TableImpl Γ lkAddDeclCoreDeps_fns lkAddDeclCoreDepsSpecs := by
    simp only [TableImpl, lkAddDeclCoreDeps_fns, lkAddDeclCoreDepsSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_list_head_wp Γ hGet⟩, ⟨⟨rfl, rfl, rfl⟩, lk_list_tail_wp Γ hGet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_fvar_wp Γ hEDat⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_mvar_wp Γ hEDat⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_loose_bvars_wp Γ hEDat⟩, trivial⟩
  have hChkImpl : TableImpl Γ lkAddDeclChecks_fns lkAddDeclChecksOwnSpecs := by
    simp only [TableImpl, lkAddDeclChecks_fns, lkAddDeclChecksOwnSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_check_name_wp Γ (has_mem hTbl (by ad_mem lkEnvTableFullSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_check_dup_univ_params_wp Γ hHead hTail hNeq⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_check_no_mvar_no_fvar_wp Γ
        (has_mem hDeps (by ad_mem lkAddDeclCoreDepsSpecs))
        (has_mem hDeps (by ad_mem lkAddDeclCoreDepsSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_check_no_loose_bvars_wp Γ
        (has_mem hDeps (by ad_mem lkAddDeclCoreDepsSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_name_list_eq_wp Γ hHead hTail hNeq⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_env_rollback_mutual_wp Γ hHead hTail hGet
        (has_mem hDecl (by ad_mem lkEnvDeclFullSpecs))
        (has_mem hTbl (by ad_mem lkEnvTableFullSpecs))⟩, trivial⟩
  have hlEnv : lkEnvCertMod.fns.length = lkEnvCertSpecs.length := by
    have h := congrArg List.length lkEnvCertSpecs_sigs
    simp only [List.length_map] at h; exact h.symm
  exact tableImpl_app (by simp [hlEnv, lkAddDeclCoreDeps_fns, lkAddDeclCoreDepsSpecs])
    (tableImpl_app hlEnv (lkEnvCert Γ (Env.Sat.nil Γ) hEnv) hDepsImpl) hChkImpl
theorem lkAddDeclChecksCertMod_allFns_wf : AllFns Fn.Wf lkAddDeclChecksCertMod.fns := by
  have aux : ∀ {fs : List Fn}, (∀ f ∈ fs, f.Wf) → AllFns Fn.Wf fs := by
    intro fs h; induction fs with
    | nil => trivial
    | cons g gs ih => exact ⟨h g List.mem_cons_self, ih fun f hf => h f (List.mem_cons_of_mem _ hf)⟩
  have hDWf : AllFns Fn.Wf lkAddDeclCoreDeps_fns := by
    simp only [AllFns, lkAddDeclCoreDeps_fns]
    exact ⟨lk_list_head_wf, lk_list_tail_wf, lk_expr_has_fvar_wf, lk_expr_has_mvar_wf,
      lk_expr_has_loose_bvars_wf, trivial⟩
  exact allFns_app (allFns_app lkEnvCertMod_allFns_wf hDWf) (aux lkAddDeclChecks_fns_wf)
theorem lkAddDeclChecksCertMod_moduleOk :
    ModuleOk lkAddDeclChecksCertEnv lkAddDeclChecksCertMod :=
  ModuleOk.ofCanonicalTrie lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkAddDeclChecksCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkAddDeclChecksCert Γ (Env.Sat.nil Γ) hOwn)
@[expose] def lkAddDeclChecksCertUnit : QbeUnit :=
  ⟨lkAddDeclChecksCertMod, lkAddDeclChecksCertEnv, lkAddDeclChecksCertMod_moduleOk⟩
/-! ## 3. Spatial `LkAddDeclTcOps` (`56` B) & `Func.wpRoInd` Proofs (`23/23` `lkAddDeclCore_fns`) -/
/-- Unconditional lift from `Func.wp` into `Func.wpRoInd ro Γ Ψ`. -/
theorem func_wp_to_wpRoInd' {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X := by
  have h0 : Func.wpRoInd RoState.empty Γ (fun _ _ _ _ _ _ _ => False) f xs m Q X :=
    (wp_iff_wpRoInd_empty (f Val Cont xs) m).mp h
  have hce : RoState.empty.CodeExtends ro :=
    { toExtends :=
        { addr_mono := fun _ _ hp => nomatch hp
          mem_mono := fun _ _ hm => by
            simp only [RoState.empty, Std.ExtHashMap.getElem?_empty] at hm; exact nomatch hm }
      codeAddr_mono := fun _ _ hc => nomatch hc }
  exact wpRoInd_conseq hce (fun _ _ _ _ _ _ _ g => g) (fun _ _ _ _ _ _ _ hf => False.elim hf)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) (f Val Cont xs) m h0
theorem wpRoInd_call_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs}
    (hS : Γ.Has f S) (hM : SpecMono S) {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : lkCps S (vals args) Q' m)
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ (hM _ _ _ _ _ _ hpre hcont), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
theorem wpRoInd_call_of_spec' {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Γ f as bs (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
theorem wpRoInd_callInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {fn : Arg Val i64} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : Ψ fn.val as bs (vals args) m Q' (fun _ _ _ _ => False))
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.callInd fn args k) m :=
  ⟨Q', _, hpre, hcont, fun _ _ _ _ hf => False.elim hf⟩
/-- `wpRoInd` record-state loop combinator (strong induction on `μ : α → Nat`). -/
theorem wpRoInd_while_record_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ st ml, Inv st ml → J (proj st) ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α) (ml : Mem 64), Inv st ml →
      (∀ st' ml', μ st' < μ st → Inv st' ml' → J (proj st') ml') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here (proj st)) ml) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  simp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  cases hcons : bodies (J, ()) with
  | cons b bs =>
    have hc' : ∀ xs ml, wpRoInd ro Γ Ψ Q X (b xs) ml → J xs ml := by rw [hcons] at hc; exact hc.1
    have hP : ∀ n st ml, μ st = n → Inv st ml → J (proj st) ml := by
      intro n; induction n using Nat.strongRecOn with
      | _ n ih =>
        intro st ml hμ hi; refine hc' (proj st) ml ?_
        have hb := hbody J st ml hi fun st' ml' hlt hi' => ih (μ st') (hμ ▸ hlt) st' ml' rfl hi'
        simpa only [hcons, Blocks.get] using hb
    exact hentry J fun st ml hi => hP (μ st) st ml rfl hi
/-- Spatial layout of `LkAddDeclTcOps` (`56` B: 5 fn pointers + `tc_ctx` + `err_buf` + `_pad`). -/
@[expose] def lkAddDeclTcOpsMem (ops checkFn ensureSortFn isPropFn isDefEqFn addIndFn tcCtx :
    BitVec 64) (errBuf pad : BitVec 32) : Mem 64 → Prop :=
  cell64 ops checkFn ⋆ cell64 (ops + 8#64) ensureSortFn ⋆
  cell64 (ops + 16#64) isPropFn ⋆ cell64 (ops + 24#64) isDefEqFn ⋆
  cell64 (ops + 32#64) addIndFn ⋆ cell64 (ops + 40#64) tcCtx ⋆
  cell (t := i32) (ops + 48#64) errBuf ⋆ cell (t := i32) (ops + 52#64) pad
/-- Flat CPS combinator for `c0++1` `expected<bool, KernelErr>` (`[.bool, .bool, i32]`). -/
@[expose] def lkExpBoolCps {as : List Ty} (S : Spec as [.bool, .bool, i32]) (xs : Tup Val as)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Bool → Mem 64 → Prop) (m : Mem 64) : Prop :=
  lkCps S xs (fun (ok, b, e, ()) m' => if ok = false then onErr e m' else onOk b m') m
theorem lkExpBoolCps_mono {as : List Ty} {S : Spec as [.bool, .bool, i32]} (hM : SpecMono S)
    {xs : Tup Val as} {m : Mem 64} {e1 e2 : BitVec 32 → Mem 64 → Prop}
    {k1 k2 : Bool → Mem 64 → Prop} (h : lkExpBoolCps S xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ b m', k1 b m' → k2 b m') :
    lkExpBoolCps S xs e2 k2 m :=
  lkCps_mono hM h fun ⟨ok, b, e, ⟨⟩⟩ m' h1 => by
    cases ok <;> simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    · exact he e m' h1
    · exact hk b m' h1
/-- Monotonicity predicate on open-world indirect-call spec environments `Ψ` (`XPost := False`). -/
abbrev CodeSpecMono (Ψ : CodeSpecEnv) : Prop :=
  ∀ fn as bs xs m Q1 Q2, Ψ fn as bs xs m Q1 (fun _ _ _ _ => False) →
    (∀ r m', Q1 r m' → Q2 r m') → Ψ fn as bs xs m Q2 (fun _ _ _ _ => False)
/-- CPS contract for `lean::expect_ok_rc`. -/
@[expose] def lkExpectOkRcSpec : Spec [i64, i32] [.bool, i32] :=
  fun (_rt, err, ()) m Q _ =>
    if err ≠ 0#32 then Q (false, err, ()) m else Q (true, 0#32, ()) m
/-- CPS contract for `lean::env_store_const` (`P1-13`: `S_add` when `check ≠ 0`, `S_set` when
`check = 0`). -/
@[expose] def lkEnvStoreConstSpec (S_add S_set S_upd : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32] [.bool, i32] :=
  fun (rt, pool, env, ci, check, ()) m Q _ =>
    let fin : Post [i32] := fun (rc, ()) m' =>
      if rc ≠ 0#32 then Q (false, lkQuotErrOfEnvRc rc, ()) m'
      else if check ≠ 0#32 then
        lkCps S_upd (rt, pool, env, ci, ()) (fun _ m'' => Q (true, 0#32, ()) m'') m'
      else lkCps lkEnvInvalidateCleanSpec (env, ()) (fun () m'' => Q (true, 0#32, ()) m'') m'
    if check ≠ 0#32 then lkCps S_add (rt, pool, env, ci, ()) fin m
    else lkCps S_set (rt, pool, env, ci, ()) fin m
/-- Shared CPS contract for `AddDeclTc::check` (`off = 0, fb = 13`) and `ensure_sort`
(`off = 8, fb = 7`). -/
@[expose] def lkTcExprCallSpec (Ψ : CodeSpecEnv) (off : BitVec 64) (fb : BitVec 32) :
    Spec [i64, i64, i64, i32, i64, i64] [.bool, i64, i32] :=
  fun (rt, ops, env, safety, a0, a1, ()) m Q _ =>
    ∃ (fnPtr tcCtx : BitVec 64) (oldErr : BitVec 32) (R1 : Mem 64 → Prop),
      (cell64 (ops + off) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
       cell (t := i32) (ops + 48#64) oldErr ⋆ R1) m ∧
      ∀ mw, (cell64 (ops + off) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
             cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
        Ψ fnPtr [i64, i64, i32, i64, i64, i64] [i64]
          (tcCtx, env, safety, a0, a1, ops + 48#64, ()) mw
          (fun (raw, ()) m1 =>
            ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
              (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
              if err ≠ 0#32 ∨ raw = 0#64 then
                let ec := if err ≠ 0#32 then err else fb
                if raw ≠ 0#64 then
                  lkCps lkDecCoreSpec (rt, raw, ()) (fun _ m2 => Q (false, 0#64, ec, ()) m2) m1
                else Q (false, 0#64, ec, ()) m1
              else Q (true, raw, 0#32, ()) m1) (fun _ _ _ _ => False)
/-- CPS contract for `AddDeclTc::is_prop`. -/
@[expose] def lkTcIsPropSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i32, i64] [.bool, .bool, i32] :=
  fun (_rt, ops, env, safety, ty, ()) m Q _ =>
    ∃ (propFn tcCtx : BitVec 64) (oldErr : BitVec 32) (R1 : Mem 64 → Prop),
      (cell64 (ops + 16#64) propFn ⋆ cell64 (ops + 40#64) tcCtx ⋆
       cell (t := i32) (ops + 48#64) oldErr ⋆ R1) m ∧
      ∀ mw, (cell64 (ops + 16#64) propFn ⋆ cell64 (ops + 40#64) tcCtx ⋆
             cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
        Ψ propFn [i64, i64, i32, i64, i64] [i32]
          (tcCtx, env, safety, ty, ops + 48#64, ()) mw
          (fun (r, ()) m1 =>
            ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
              (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
              if err ≠ 0#32 then Q (false, false, err, ()) m1
              else Q (true, decide (r ≠ 0#32), 0#32, ()) m1) (fun _ _ _ _ => False)
/-- CPS contract for `AddDeclTc::is_def_eq`. -/
@[expose] def lkTcIsDefEqSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i32, i64, i64] [.bool, .bool, i32] :=
  fun (_rt, ops, env, safety, t, s, ()) m Q _ =>
    ∃ (deqFn tcCtx : BitVec 64) (oldErr : BitVec 32) (R1 : Mem 64 → Prop),
      (cell64 (ops + 24#64) deqFn ⋆ cell64 (ops + 40#64) tcCtx ⋆
       cell (t := i32) (ops + 48#64) oldErr ⋆ R1) m ∧
      ∀ mw, (cell64 (ops + 24#64) deqFn ⋆ cell64 (ops + 40#64) tcCtx ⋆
             cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
        Ψ deqFn [i64, i64, i32, i64, i64, i64] [i32]
          (tcCtx, env, safety, t, s, ops + 48#64, ()) mw
          (fun (r, ()) m1 =>
            ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
              (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
              if err ≠ 0#32 then Q (false, false, err, ()) m1
              else Q (true, decide (r ≠ 0#32), 0#32, ()) m1) (fun _ _ _ _ => False)
/-- CPS contract for `AddDeclTc::add_inductive`. -/
@[expose] def lkTcAddInductiveSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i64] [.bool, i32] :=
  fun (rt, ops, pool, env, decl, ()) m Q _ =>
    if ops = 0#64 then Q (false, 13#32, ()) m
    else ∃ (indFn : BitVec 64) (Ri : Mem 64 → Prop),
      (cell64 (ops + 32#64) indFn ⋆ Ri) m ∧
      if indFn = 0#64 then Q (false, 13#32, ()) m
      else ∃ (tcCtx : BitVec 64) (oldErr : BitVec 32) (R1 : Mem 64 → Prop),
        (cell64 (ops + 40#64) tcCtx ⋆ cell (t := i32) (ops + 48#64) oldErr ⋆ R1) m ∧
        ∀ mw, (cell64 (ops + 40#64) tcCtx ⋆ cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
          Ψ indFn [i64, i64, i64, i64, i64, i64] [i32]
            (tcCtx, rt, pool, env, decl, ops + 48#64, ()) mw
            (fun (rc, ()) m1 =>
              if rc ≠ 0#32 then Q (false, rc, ()) m1
              else ∃ (eb : BitVec 32) (R2 : Mem 64 → Prop),
                (cell (t := i32) (ops + 48#64) eb ⋆ R2) m1 ∧
                if eb ≠ 0#32 then Q (false, eb, ()) m1 else Q (true, 0#32, ()) m1)
            (fun _ _ _ _ => False)
/-- CPS contract for `lean::check_constant_val` (`environment.cpp:131-146`). -/
@[expose] def lkLeanCheckConstantValSpec (Ψ : CodeSpecEnv) (S_st : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, cval, safety, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true then Q (false, 13#32, ()) m
    else if ops = 0#64 then Q (false, 13#32, ()) m
    else ∃ (chkFn esFn : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 ops chkFn ⋆ cell64 (ops + 8#64) esFn ⋆ R0) m ∧
      if chkFn = 0#64 ∨ esFn = 0#64 then Q (false, 13#32, ()) m
      else lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) =>
      lkCps (lkFieldGetSpec 1) (cval, ()) (fun (lps, ()) =>
      lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
      lkCps lkCheckNameSpec (pool, env, nm, ()) (fun (e1, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) errQ
      (lkCps lkCheckDupUnivParamsSpec (pool, lps, ()) (fun (e2, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e2, ()) errQ
      (lkCps S_st (rt, ty, ()) (fun (e3s, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e3s, ()) errQ
      (lkCps lkCheckNoMVarNoFVarSpec (ty, ()) (fun (e3, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e3, ()) errQ
      (lkCps lkCheckNoLooseBVarsSpec (ty, ()) (fun (e4, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e4, ()) errQ
      (lkExpValCps (lkTcExprCallSpec Ψ 0#64 13#32) (rt, ops, env, safety, ty, lps, ()) errQ
        fun sortE =>
      lkExpValCps (lkTcExprCallSpec Ψ 8#64 7#32) (rt, ops, env, safety, sortE, ty, ())
        (fun e m' => lkCps lkDecCoreSpec (rt, sortE, ()) (fun _ m'' => Q (false, e, ()) m'') m')
        fun ens =>
          lkCps lkDecCoreSpec (rt, ens, ()) (fun _ =>
          lkCps lkDecCoreSpec (rt, sortE, ()) (fun _ m'' => Q (true, 0#32, ()) m''))))))))))))))) m
/-- Thin `extern "C"` wrapper spec for `lk_check_constant_val`. -/
@[expose] def lkCheckConstantValSpec (Ψ : CodeSpecEnv) (S_st : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun xs m Q _ =>
    lkCps (lkLeanCheckConstantValSpec Ψ S_st) xs
      (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') m
/-- CPS contract for `lean::check_val_has_type` (`environment.cpp:177-269`). -/
@[expose] def lkLeanCheckValHasTypeSpec (Ψ : CodeSpecEnv) (S_st : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, env, cval, val, safety, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true then Q (false, 13#32, ()) m
    else if ops = 0#64 then Q (false, 13#32, ()) m
    else ∃ (chkFn deqFn : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 ops chkFn ⋆ cell64 (ops + 24#64) deqFn ⋆ R0) m ∧
      if chkFn = 0#64 ∨ deqFn = 0#64 then Q (false, 13#32, ()) m
      else lkCps S_st (rt, val, ()) (fun (e1s, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1s, ()) errQ
      (lkCps lkCheckNoMVarNoFVarSpec (val, ()) (fun (e1, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) errQ
      (lkCps lkCheckNoLooseBVarsSpec (val, ()) (fun (e2, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e2, ()) errQ
      (lkCps (lkFieldGetSpec 1) (cval, ()) (fun (lps, ()) =>
      lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
      lkExpValCps (lkTcExprCallSpec Ψ 0#64 13#32) (rt, ops, env, safety, val, lps, ()) errQ
        fun valTy =>
      lkExpBoolCps (lkTcIsDefEqSpec Ψ) (rt, ops, env, safety, valTy, ty, ())
        (fun e m' => lkCps lkDecCoreSpec (rt, valTy, ()) (fun _ m'' => Q (false, e, ()) m'') m')
        fun deq =>
          lkCps lkDecCoreSpec (rt, valTy, ()) (fun _ m'' =>
            if deq = false then Q (false, 3#32, ()) m'' else Q (true, 0#32, ()) m''))))))))) m
/-- Thin `extern "C"` wrapper spec for `lk_check_val_has_type`. -/
@[expose] def lkCheckValHasTypeSpec (Ψ : CodeSpecEnv) (S_st : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun xs m Q _ =>
    lkCps (lkLeanCheckValHasTypeSpec Ψ S_st) xs
      (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') m
/-- CPS contract for `lean::add_axiom` (`environment.cpp:156-162`, `P1-13` via `S_store`). -/
@[expose] def lkLeanAddAxiomSpec (Ψ : CodeSpecEnv) (S_st : Spec [i64, i64] [i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 0#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let store := fun m' => lkCps S_store (rt, pool, env, decl, check, ()) Q m'
      if check ≠ 0#32 then
        lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
        lkCps (lkScalarU8GetSpec 8) (v, ()) (fun (iu, ()) =>
        lkExpVoidCps (lkLeanCheckConstantValSpec Ψ S_st)
          (rt, pool, env, cval, if iu ≠ 0#32 then 0#32 else 1#32, ops, ())
          (fun e m' => Q (false, e, ()) m') store)) m2
      else store m2) m1) m
/-- Generic thin `extern "C"` `expected<void, KernelErr>` -> `u32` wrapper spec. -/
@[expose] def lkCWrapVoidSpec {as : List Ty} (S : Spec as [.bool, i32]) : Spec as [i32] :=
  fun xs m Q _ =>
    lkCps S xs (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') m
/-- CPS contract for `lean::add_defn` (2-stage pre-add + rollback for `unsafe`, `P1-13`). -/
@[expose] def lkLeanAddDefnSpec (Ψ : CodeSpecEnv) (S_st : Spec [i64, i64] [i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 1#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) =>
    lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
    lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
    lkCps (lkScalarU8GetSpec 32) (v, ()) (fun (safety, ()) m2 =>
      if safety = 0#32 then
        let postHdr := fun m3 =>
          lkExpVoidCps S_store (rt, pool, env, decl, check, ()) errQ
            (fun m4 => if check ≠ 0#32 then
              lkExpVoidCps (lkLeanCheckValHasTypeSpec Ψ S_st) (rt, env, cval, val, 0#32, ops, ())
                (fun e m5 => lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) =>
                  lkCps lkEnvEraseSpec (rt, pool, env, nm, ()) (fun _ m6 =>
                    Q (false, e, ()) m6)) m5)
                (fun m5 => Q (true, 0#32, ()) m5) m4
            else Q (true, 0#32, ()) m4) m3
        if check ≠ 0#32 then
          lkExpVoidCps (lkLeanCheckConstantValSpec Ψ S_st)
            (rt, pool, env, cval, 0#32, ops, ()) errQ postHdr m2
        else postHdr m2
      else
        let store := fun m3 => lkCps S_store (rt, pool, env, decl, check, ()) Q m3
        if check ≠ 0#32 then
          lkExpVoidCps (lkLeanCheckConstantValSpec Ψ S_st) (rt, pool, env, cval, 1#32, ops, ()) errQ
            (lkExpVoidCps (lkLeanCheckValHasTypeSpec Ψ S_st)
              (rt, env, cval, val, 1#32, ops, ()) errQ store) m2
        else store m2)))) m1) m
/-- CPS contract for `lean::add_thm` (`is_prop` -> `LK_ERR_THM_TYPE_IS_NOT_PROP`, `P1-13`). -/
@[expose] def lkLeanAddThmSpec (Ψ : CodeSpecEnv) (S_st : Spec [i64, i64] [i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 2#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let store := fun m' => lkCps S_store (rt, pool, env, decl, check, ()) Q m'
      if check ≠ 0#32 then
        if ops = 0#64 then Q (false, 13#32, ()) m2
        else ∃ (propFn : BitVec 64) (Rp : Mem 64 → Prop),
          (cell64 (ops + 16#64) propFn ⋆ Rp) m2 ∧
          if propFn = 0#64 then Q (false, 13#32, ()) m2
          else lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
          lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
          lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
          lkExpVoidCps (lkLeanCheckConstantValSpec Ψ S_st) (rt, pool, env, cval, 1#32, ops, ()) errQ
          (lkExpBoolCps (lkTcIsPropSpec Ψ) (rt, ops, env, 1#32, ty, ()) errQ fun isP m3 =>
            if isP = false then Q (false, 12#32, ()) m3
            else lkExpVoidCps (lkLeanCheckValHasTypeSpec Ψ S_st)
              (rt, env, cval, val, 1#32, ops, ()) errQ store m3)))) m2
      else store m2) m1) m
/-- CPS contract for `lean::add_opaque` (`environment.cpp:215-227`, `P1-13`). -/
@[expose] def lkLeanAddOpaqueSpec (Ψ : CodeSpecEnv) (S_st : Spec [i64, i64] [i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 3#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let store := fun m' => lkCps S_store (rt, pool, env, decl, check, ()) Q m'
      if check ≠ 0#32 then
        lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
        lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
        lkExpVoidCps (lkLeanCheckConstantValSpec Ψ S_st) (rt, pool, env, cval, 1#32, ops, ()) errQ
        (lkExpVoidCps (lkLeanCheckValHasTypeSpec Ψ S_st)
          (rt, env, cval, val, 1#32, ops, ()) errQ store))) m2
      else store m2) m1) m
/-- Inner intra-block duplicate-name scan loop spec for `lean::add_mutual`. -/
@[expose] def lkMutualDupSeg (pool cur vnm : BitVec 64) :
    Nat → BitVec 64 → Mem 64 → Post [.bool, i32] → (Mem 64 → Prop) → Prop
  | 0, prev, m, _, K => prev = cur ∧ K m
  | n + 1, prev, m, Q, K =>
    prev ≠ cur ∧
    lkCps lkListHeadSpec (prev, ()) (fun (pv, ()) =>
    lkCps lkCtorGetSpec (pv, 0#32, ()) (fun (pcv, ()) =>
    lkCps (lkFieldGetSpec 0) (pcv, ()) (fun (pnm, ()) m1 =>
      if pnm = vnm then Q (false, 13#32, ()) m1
      else lkCps Env.ProofsUpstreamBase.lkNameEqSpec (pool, pnm, vnm, ()) (fun (eq, ()) m2 =>
        if eq ≠ 0#32 then Q (false, 13#32, ()) m2
        else lkCps lkListTailSpec (prev, ()) (fun (nxt, ()) m3 =>
          lkMutualDupSeg pool cur vnm n nxt m3 Q K) m2) m1))) m
/-- Header validation loop spec for `lean::add_mutual`. -/
@[expose] def lkMutualHdrSeg (S_chkCv : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (rt pool env vs lparams ops : BitVec 64) (safety : BitVec 32) :
    Nat → BitVec 64 → Mem 64 → Post [.bool, i32] → (Mem 64 → Prop) → Prop
  | 0, cur, m, _, K => isTaggedScalar cur = true ∧ K m
  | n + 1, cur, m, Q, K =>
    isTaggedScalar cur = false ∧
    lkCps lkListHeadSpec (cur, ()) (fun (v, ()) =>
    lkCps (lkScalarU8GetSpec 32) (v, ()) (fun (vsaf, ()) m1 =>
      if vsaf ≠ safety then Q (false, 13#32, ()) m1
      else lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
      lkCps (lkFieldGetSpec 1) (cval, ()) (fun (vlps, ()) =>
      lkCps lkNameListEqSpec (pool, vlps, lparams, ()) (fun (leq, ()) m2 =>
        if leq = 0#32 then Q (false, 13#32, ()) m2
        else lkCps (lkFieldGetSpec 0) (cval, ()) (fun (vnm, ()) m3 =>
          ∃ d : Nat, lkMutualDupSeg pool cur vnm d vs m3 Q fun m4 =>
            lkExpVoidCps S_chkCv (rt, pool, env, cval, safety, ops, ())
              (fun e m5 => Q (false, e, ()) m5)
              (lkCps lkListTailSpec (cur, ()) fun (nxt, ()) m6 =>
                lkMutualHdrSeg S_chkCv rt pool env vs lparams ops safety n nxt m6 Q K) m4)
          m2))) m1)) m
/-- Provisional insertion loop spec (with `P1-13` `S_store`, exact RAII `lk_dec`, & rollback). -/
@[expose] def lkMutualAddSeg (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32])
    (rt pool env vs : BitVec 64) (check : BitVec 32) :
    Nat → BitVec 64 → Mem 64 → Post [.bool, i32] → (Mem 64 → Prop) → Prop
  | 0, cur, m, _, K => isTaggedScalar cur = true ∧ K m
  | n + 1, cur, m, Q, K =>
    isTaggedScalar cur = false ∧
    lkCps lkListHeadSpec (cur, ()) (fun (v, ()) =>
    lkCps lkIncSpec (v, ()) (fun () =>
    lkCps (lkWrap1Spec 1) (rt, v, ()) (fun (ci, ()) m1 =>
      if ci = 0#64 then
        lkCps lkEnvRollbackMutualSpec (rt, pool, env, vs, cur, ())
          (fun () m2 => Q (false, 15#32, ()) m2) m1
      else lkExpVoidCps S_store (rt, pool, env, ci, check, ())
        (fun e m2 => lkCps lkEnvRollbackMutualSpec (rt, pool, env, vs, cur, ()) (fun () =>
          lkCps lkDecCoreSpec (rt, ci, ()) (fun _ m3 => Q (false, e, ()) m3)) m2)
        (lkCps lkListTailSpec (cur, ()) (fun (nxt, ()) =>
          lkCps lkDecCoreSpec (rt, ci, ()) (fun _ m3 =>
            lkMutualAddSeg S_store rt pool env vs check n nxt m3 Q K))) m1))) m
/-- Body-check loop spec (with full `lk_env_rollback_mutual(..., LK_LIST_NIL)` on error). -/
@[expose] def lkMutualBodySeg (S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (rt pool env vs ops : BitVec 64) (safety : BitVec 32) :
    Nat → BitVec 64 → Mem 64 → Post [.bool, i32] → Prop
  | 0, cur, m, Q => isTaggedScalar cur = true ∧ Q (true, 0#32, ()) m
  | n + 1, cur, m, Q =>
    isTaggedScalar cur = false ∧
    lkCps lkListHeadSpec (cur, ()) (fun (v, ()) =>
    lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
    lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
    lkExpVoidCps S_chkVal (rt, env, cval, val, safety, ops, ())
      (fun e m1 => lkCps lkEnvRollbackMutualSpec (rt, pool, env, vs, 1#64, ())
        (fun () m2 => Q (false, e, ()) m2) m1)
      (lkCps lkListTailSpec (cur, ()) fun (nxt, ()) m2 =>
        lkMutualBodySeg S_chkVal rt pool env vs ops safety n nxt m2 Q)))) m
/-- Modular CPS contract for `lean::add_mutual`. -/
@[expose] def lkLeanAddMutualSpec
    (S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 5#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (vs, ()) m2 =>
    if vs = 0#64 ∨ isTaggedScalar vs = true then Q (false, 13#32, ()) m2
    else lkCps lkListHeadSpec (vs, ()) (fun (first, ()) =>
    lkCps (lkScalarU8GetSpec 32) (first, ()) (fun (safety, ()) m3 =>
    if safety = 1#32 then Q (false, 13#32, ()) m3
    else lkCps lkCtorGetSpec (first, 0#32, ()) (fun (fcv, ()) =>
    lkCps (lkFieldGetSpec 1) (fcv, ()) (fun (lparams, ()) m4 =>
      let addAndBody := fun m5 =>
        ∃ na : Nat, lkMutualAddSeg S_store rt pool env vs check na vs m5 Q fun m6 =>
          if check ≠ 0#32 then
            ∃ nb : Nat, lkMutualBodySeg S_chkVal rt pool env vs ops safety nb vs m6 Q
          else Q (true, 0#32, ()) m6
      if check ≠ 0#32 then
        ∃ nh : Nat, lkMutualHdrSeg S_chkCv rt pool env vs lparams ops safety nh vs m4 Q addAndBody
      else addAndBody m4)) m3)) m2) m1) m
/-- Post-`do_check` 7-tag dispatcher contract for `lean::add_decl`. -/
@[expose] def lkLeanAddDeclDispatchSpec (Ψ : CodeSpecEnv)
    (S_quot : Spec [i64, i64, i64] [i32])
    (S_ax S_def S_thm S_opq S_mut : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (rt pool env decl ops : BitVec 64) (doCheck : BitVec 32) (Q : Post [.bool, i32])
    (m1 : Mem 64) : Prop :=
  lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m2 =>
    if k = 4#32 then
      if decl ≠ 9#64 then Q (false, 13#32, ()) m2
      else lkCps S_quot (rt, pool, env, ()) (fun (rc, ()) =>
        lkCps lkExpectOkRcSpec (rt, rc, ()) Q) m2
    else if isTaggedScalar decl = true then Q (false, 13#32, ()) m2
    else if k = 0#32 then lkCps S_ax (rt, pool, env, decl, doCheck, ops, ()) Q m2
    else if k = 1#32 then lkCps S_def (rt, pool, env, decl, doCheck, ops, ()) Q m2
    else if k = 2#32 then lkCps S_thm (rt, pool, env, decl, doCheck, ops, ()) Q m2
    else if k = 3#32 then lkCps S_opq (rt, pool, env, decl, doCheck, ops, ()) Q m2
    else if k = 5#32 then lkCps S_mut (rt, pool, env, decl, doCheck, ops, ()) Q m2
    else if k = 6#32 then lkCps (lkTcAddInductiveSpec Ψ) (rt, ops, pool, env, decl, ()) Q m2
    else Q (false, 13#32, ()) m2) m1
/-- Top-level 7-tag dispatcher CPS contract for `lean::add_decl` (`environment.cpp:275-307`). -/
@[expose] def lkLeanAddDeclSpec (Ψ : CodeSpecEnv)
    (S_quot : Spec [i64, i64, i64] [i32])
    (S_ax S_def S_thm S_opq S_mut : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 then Q (false, 13#32, ()) m
    else lkLeanAddDeclDispatchSpec Ψ S_quot S_ax S_def S_thm S_opq S_mut
      rt pool env decl ops check Q m
end
/-! ### `SpecMono` Helpers & `wpRoInd` Macros -/
private theorem lkCtorGetSpec_mono' : SpecMono lkCtorGetSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
private theorem lkListTailSpec_mono' : SpecMono lkListTailSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
private theorem lkScalarU8GetSpec_mono' (off : Nat) : SpecMono (lkScalarU8GetSpec off) :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
private theorem lkWrap1Spec_mono' (tag : Nat) : SpecMono (lkWrap1Spec tag) :=
  fun _ _ _ _ _ _ h hi => lkMkCtorSpecCore_mono h hi
private theorem lkNameEqSpec_mono' : SpecMono Env.ProofsUpstreamBase.lkNameEqSpec :=
  fun _ _ _ _ _ _ ⟨a, b, ha, hb, hq⟩ hi => ⟨a, b, ha, hb, hi _ _ hq⟩
private theorem lkNameListEqSpec_mono' : SpecMono lkNameListEqSpec :=
  fun _ _ _ _ _ _ ⟨a, b, ha, hb, hq⟩ hi => ⟨a, b, ha, hb, hi _ _ hq⟩
private theorem lkCheckNameSpec_mono' : SpecMono lkCheckNameSpec := by
  rintro ⟨p, e, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNameSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ n = 0#64; · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢; exact lkCps_mono lkEnvContainsSpec_mono h fun _ _ => hi _ _
private theorem lkCheckDupUnivParamsSpec_mono' : SpecMono lkCheckDupUnivParamsSpec := by
  rintro ⟨p, l, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckDupUnivParamsSpec] at h ⊢
  by_cases h0 : l = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨xs, hxs, hq⟩; exact ⟨xs, hxs, hi _ _ hq⟩
private theorem lkCheckNoMVarNoFVarSpec_mono' : SpecMono lkCheckNoMVarNoFVarSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoMVarNoFVarSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true; · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  by_cases ht2 : hdr.tag.setWidth 32 = 2#32; · rw [ite_eq_left ht2] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right ht2] at hbr ⊢
  by_cases hgt : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left hgt] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hgt] at hbr ⊢
  by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hlt] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hlt] at hbr ⊢; rcases hbr with ⟨d, Rd, hmD, hq⟩; exact ⟨d, Rd, hmD, hi _ _ hq⟩
private theorem lkCheckNoLooseBVarsSpec_mono' : SpecMono lkCheckNoLooseBVarsSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoLooseBVarsSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true; · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  by_cases ht : hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left ht] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right ht] at hbr ⊢
  by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hlt] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hlt] at hbr ⊢; rcases hbr with ⟨d, Rd, hmD, hq⟩; exact ⟨d, Rd, hmD, hi _ _ hq⟩
private theorem lkRollbackListSeg_mono {rt p e stop : BitVec 64} {n : Nat} {cur : BitVec 64}
    {m : Mem 64} {Q1 Q2 : Post []} (h : lkRollbackListSeg rt p e stop n cur m Q1)
    (hi : ∀ r m', Q1 r m' → Q2 r m') : lkRollbackListSeg rt p e stop n cur m Q2 := by
  induction n generalizing cur m with
  | zero => exact ⟨h.1, hi _ _ h.2⟩
  | succ k ih =>
    rcases h with ⟨hne, hns, hbody⟩
    refine ⟨hne, hns, lkCps_mono lkListHeadSpec_mono hbody fun _ _ h1 =>
      lkCps_mono lkCtorGetSpec_mono' h1 fun _ _ h2 =>
      lkCps_mono (lkFieldGetSpec_mono 0) h2 fun _ _ h3 =>
      lkCps_mono lkEnvEraseSpec_mono h3 fun _ _ h4 =>
      lkCps_mono lkListTailSpec_mono' h4 fun _ _ h5 => ih h5⟩
private theorem lkEnvRollbackMutualSpec_mono' : SpecMono lkEnvRollbackMutualSpec :=
  fun _ _ _ _ _ _ ⟨n, hn⟩ hi => ⟨n, lkRollbackListSeg_mono hn hi⟩
private theorem lkExpectOkRcSpec_mono' : SpecMono lkExpectOkRcSpec := by
  rintro ⟨_, err, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkExpectOkRcSpec] at h ⊢
  by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at h ⊢; exact hi _ _ h
  rw [ite_eq_right he] at h ⊢; exact hi _ _ h
private theorem lkEnvStoreConstSpec_mono'
    {S_add S_set S_upd : Spec [i64, i64, i64, i64] [i32]}
    (hAddM : SpecMono S_add) (hSetM : SpecMono S_set) (hUpdM : SpecMono S_upd) :
    SpecMono (lkEnvStoreConstSpec S_add S_set S_upd) := by
  rintro ⟨rt, pool, env, ci, check, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkEnvStoreConstSpec] at h ⊢
  have hfin : ∀ (r : Tup Val [i32]) m',
      (if r.1 ≠ 0#32 then Q1 (false, lkQuotErrOfEnvRc r.1, ()) m'
       else if check ≠ 0#32 then
         lkCps S_upd (rt, pool, env, ci, ()) (fun _ m'' => Q1 (true, 0#32, ()) m'') m'
       else lkCps lkEnvInvalidateCleanSpec (env, ()) (fun _ m2 => Q1 (true, 0#32, ()) m2) m') →
      (if r.1 ≠ 0#32 then Q2 (false, lkQuotErrOfEnvRc r.1, ()) m'
       else if check ≠ 0#32 then
         lkCps S_upd (rt, pool, env, ci, ()) (fun _ m'' => Q2 (true, 0#32, ()) m'') m'
       else lkCps lkEnvInvalidateCleanSpec (env, ()) (fun _ m2 => Q2 (true, 0#32, ()) m2) m') := by
    rintro ⟨rc, ⟨⟩⟩ m' hr; by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc] at hr ⊢; exact hi _ _ hr
    rw [ite_eq_right hrc] at hr ⊢; by_cases hc : check ≠ 0#32
    · rw [ite_eq_left hc] at hr ⊢; exact lkCps_mono hUpdM hr fun _ _ => hi _ _
    rw [ite_eq_right hc] at hr ⊢
    exact lkCps_mono lkEnvInvalidateCleanSpec_mono hr fun _ _ => hi _ _
  by_cases hc : check ≠ 0#32
  · rw [ite_eq_left hc] at h ⊢; exact lkCps_mono hAddM h fun ⟨rc, ⟨⟩⟩ m' hr => hfin (rc, ()) m' hr
  rw [ite_eq_right hc] at h ⊢; exact lkCps_mono hSetM h fun ⟨rc, ⟨⟩⟩ m' hr => hfin (rc, ()) m' hr
private theorem lkTcExprCallSpec_mono' {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ)
    (off : BitVec 64) (fb : BitVec 32) : SpecMono (lkTcExprCallSpec Ψ off fb) := by
  rintro ⟨rt, ops, env, safety, a0, a1, ⟨⟩⟩ m Q1 Q2 _ _ ⟨fnP, tc, oe, R1, hm, hk⟩ hi
  refine ⟨fnP, tc, oe, R1, hm, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk mw hmw) ?_⟩
  rintro ⟨raw, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩; refine ⟨err, R2, hm2, ?_⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr ⊢; by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr] at hbr ⊢; exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ => hi _ _
    rw [ite_eq_right hr] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hb] at hbr ⊢; exact hi _ _ hbr
private theorem lkTcIsPropSpec_mono' {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (lkTcIsPropSpec Ψ) := by
  rintro ⟨_, ops, env, safety, ty, ⟨⟩⟩ m Q1 Q2 _ _ ⟨fnP, tc, oe, R1, hm, hk⟩ hi
  refine ⟨fnP, tc, oe, R1, hm, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk mw hmw) ?_⟩
  rintro ⟨r, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩; refine ⟨err, R2, hm2, ?_⟩
  by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right he] at hbr ⊢; exact hi _ _ hbr
private theorem lkTcIsDefEqSpec_mono' {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (lkTcIsDefEqSpec Ψ) := by
  rintro ⟨_, ops, env, safety, t, s, ⟨⟩⟩ m Q1 Q2 _ _ ⟨fnP, tc, oe, R1, hm, hk⟩ hi
  refine ⟨fnP, tc, oe, R1, hm, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk mw hmw) ?_⟩
  rintro ⟨r, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩; refine ⟨err, R2, hm2, ?_⟩
  by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right he] at hbr ⊢; exact hi _ _ hbr
private theorem lkTcAddInductiveSpec_mono' {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) :
    SpecMono (lkTcAddInductiveSpec Ψ) := by
  rintro ⟨rt, ops, pool, env, decl, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkTcAddInductiveSpec] at h ⊢
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨indFn, Ri, hmi, hbr⟩
  refine ⟨indFn, Ri, hmi, ?_⟩
  by_cases hi0 : indFn = 0#64; · rw [ite_eq_left hi0] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hi0] at hbr ⊢; rcases hbr with ⟨tc, oe, R1, hm1, hk⟩
  refine ⟨tc, oe, R1, hm1, fun mw hmw => hΨm _ _ _ _ _ _ _ (hk mw hmw) ?_⟩
  rintro ⟨rc, ⟨⟩⟩ m1 h1; by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hrc] at h1 ⊢; rcases h1 with ⟨eb, R2, hm2, h2⟩; refine ⟨eb, R2, hm2, ?_⟩
  by_cases heb : eb ≠ 0#32; · rw [ite_eq_left heb] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right heb] at h2 ⊢; exact hi _ _ h2
private theorem lkLeanCheckConstantValSpec_mono' {Ψ : CodeSpecEnv} {S_st : Spec [i64, i64] [i32]}
    (hΨm : CodeSpecMono Ψ) (hStM : SpecMono S_st) :
    SpecMono (lkLeanCheckConstantValSpec Ψ S_st) := by
  rintro ⟨rt, pool, env, cval, safety, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanCheckConstantValSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢; by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨chkFn, esFn, R0, hm0, hbr⟩
  refine ⟨chkFn, esFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64; · rw [ite_eq_left hfn] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hfn] at hbr ⊢
  exact lkCps_mono (lkFieldGetSpec_mono 0) hbr fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 2) h fun _ _ h =>
    lkCps_mono lkCheckNameSpec_mono' h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono' h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckDupUnivParamsSpec_mono' h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono' h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono hStM h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono' h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoMVarNoFVarSpec_mono' h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono' h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoLooseBVarsSpec_mono' h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono' h (fun _ _ => hi _ _) fun _ h =>
    lkExpValCps_mono (lkTcExprCallSpec_mono' hΨm 0#64 13#32) h (fun _ _ => hi _ _) fun _ _ h =>
    lkExpValCps_mono (lkTcExprCallSpec_mono' hΨm 8#64 7#32) h
      (fun _ _ h => lkCps_mono lkDecCoreSpec_mono h fun _ _ => hi _ _)
      fun _ _ h => lkCps_mono lkDecCoreSpec_mono h fun _ _ h =>
        lkCps_mono lkDecCoreSpec_mono h fun _ _ => hi _ _
private theorem lkLeanCheckValHasTypeSpec_mono' {Ψ : CodeSpecEnv} {S_st : Spec [i64, i64] [i32]}
    (hΨm : CodeSpecMono Ψ) (hStM : SpecMono S_st) :
    SpecMono (lkLeanCheckValHasTypeSpec Ψ S_st) := by
  rintro ⟨rt, env, cval, val, safety, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanCheckValHasTypeSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢; by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨chkFn, deqFn, R0, hm0, hbr⟩
  refine ⟨chkFn, deqFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64; · rw [ite_eq_left hfn] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hfn] at hbr ⊢
  exact lkCps_mono hStM hbr fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono' h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoMVarNoFVarSpec_mono' h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono' h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoLooseBVarsSpec_mono' h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono' h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 2) h fun _ _ h =>
    lkExpValCps_mono (lkTcExprCallSpec_mono' hΨm 0#64 13#32) h (fun _ _ => hi _ _) fun _ _ h =>
    lkExpBoolCps_mono (lkTcIsDefEqSpec_mono' hΨm) h
      (fun _ _ h => lkCps_mono lkDecCoreSpec_mono h fun _ _ => hi _ _)
      fun deq _ h => lkCps_mono lkDecCoreSpec_mono h fun _ _ h => by
        cases deq
        · simp only [↓reduceIte] at h ⊢; exact hi _ _ h
        simp only [Bool.true_eq_false, ↓reduceIte] at h ⊢; exact hi _ _ h
local macro "rstep" h:ident hm:term:max hs:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $h $hm $hs ?_; clear $hs; rintro _ _ $hs))
local macro "rbind" h:ident hm:term:max hs:ident v:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $h $hm $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs;
             try dsimp only at $hs:ident))
private theorem ad_guard4_split {rt env decl : BitVec 64} {P Q G : Prop}
    (h : if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then P else Q)
    (h1 : rt = 0#64 → P → G)
    (h2 : rt ≠ 0#64 → env = 0#64 → P → G)
    (h3 : rt ≠ 0#64 → env ≠ 0#64 → decl = 0#64 → P → G)
    (h4 : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 ≠ 0#64 → P → G)
    (hok : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 = 0#64 → Q → G) : G := by
  by_cases hr : rt = 0#64; · exact h1 hr (by rwa [ite_eq_left (Or.inl hr)] at h)
  by_cases he : env = 0#64; · exact h2 hr he (by rwa [ite_eq_left (Or.inr (.inl he))] at h)
  by_cases hd : decl = 0#64
  · exact h3 hr he hd (by rwa [ite_eq_left (Or.inr (.inr (.inl hd)))] at h)
  by_cases hs : isTaggedScalar decl = true
  · exact h4 hr he hd ((isTaggedScalar_iff_and1_ne decl).mp hs)
      (by rwa [ite_eq_left (Or.inr (.inr (.inr hs)))] at h)
  have hnot : ¬ (rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true) := by
    rintro (rfl | rfl | rfl | hs'); · exact hr rfl
    · exact he rfl
    · exact hd rfl
    · exact hs hs'
  exact hok hr he hd ((isTaggedScalar_false_iff_and1_eq decl).mp (Bool.eq_false_iff.mpr hs))
    (by rwa [ite_eq_right hnot] at h)
local macro "ad_guard4" h:ident : tactic =>
  `(tactic|
    (refine ad_guard4_split $h (fun hr hp => by subst hr; sym => fsteps)
       (fun h1 he hp => by subst he; sym => fsteps)
       (fun h1 h2 hd hp => by subst hd; sym => fsteps)
       (fun h1 h2 h3 hand hp => by sym => fsteps) ?_;
     clear $h; intro h1 h2 h3 h4 $h:ident))
local macro "rtry_void" hFn:ident hM:term:max h:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "rtry_val" hFn:ident hM:term:max h:ident v:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $v, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "rtry_bool" hFn:ident hM:term:max h:ident b:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $b, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
public section
theorem lean__expect_ok_rc_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkExpectOkRcSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__expect_ok_rc.body xs m Q X := by
  dsimp [lean__expect_ok_rc]; rintro ⟨_, err, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__expect_ok_rc_body; dsimp only [lkExpectOkRcSpec] at h
  by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at h; sym => fsteps
  rw [ite_eq_right he] at h; have h0 : err = 0#32 := Classical.not_not.mp he; subst h0
  sym => fsteps
/-- FrameCalc `wpRoInd` proof for `lean::env_store_const` (`P1-13`: `lk_env_add_const` vs
`lk_env_set_const`). -/
theorem lean__env_store_const_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_add S_set S_upd : Spec [i64, i64, i64, i64] [i32])
    (hAddM : SpecMono S_add) (hSetM : SpecMono S_set) (hUpdM : SpecMono S_upd)
    (hAdd : Γ.Has "lk_env_add_const" S_add) (hSet : Γ.Has "lk_env_set_const" S_set)
    (hUpd : Γ.Has "lk_env_update_clean_single" S_upd)
    (hInv : Γ.Has "lk_env_invalidate_clean" lkEnvInvalidateCleanSpec)
    (hErrRc : Γ.Has "lk_quot_err_of_env_rc" lkQuotErrOfEnvRcSpec) :
    ∀ xs m Q X, lkEnvStoreConstSpec S_add S_set S_upd xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__env_store_const.body xs m Q X := by
  dsimp [lean__env_store_const]; rintro ⟨rt, pool, env, ci, check, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__env_store_const_body; dsimp only [lkEnvStoreConstSpec] at h
  refine FC.Head.wpRoInd_join_group (ts := [i32])
    (fun (rc, ()) m' =>
      if rc ≠ 0#32 then Q (false, lkQuotErrOfEnvRc rc, ()) m'
      else if check ≠ 0#32 then
        lkCps S_upd (rt, pool, env, ci, ()) (fun _ m'' => Q (true, 0#32, ()) m'') m'
      else lkCps lkEnvInvalidateCleanSpec (env, ()) (fun () m'' => Q (true, 0#32, ()) m'') m') ?_ ?_
  · rintro _J ⟨rc, ⟨⟩⟩ m' hrc; dsimp only at hrc; by_cases hne : rc ≠ 0#32
    · rw [ite_eq_left hne] at hrc; sym => fsteps; ftactic =>
        apply wpRoInd_call_of_spec'; apply hErrRc; dsimp only [vals, Arg.val, lkQuotErrOfEnvRcSpec]
        sym => fsteps
    rw [ite_eq_right hne] at hrc; have hr0 : rc = 0#32 := Classical.not_not.mp hne; subst hr0
    by_cases hc : check ≠ 0#32
    · rw [ite_eq_left hc] at hrc; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hUpd hUpdM hrc fun _ _ _ => by sym => fsteps
    rw [ite_eq_right hc] at hrc; have hc0 : check = 0#32 := Classical.not_not.mp hc; subst hc0
    sym => fsteps; ftactic =>
      exact wpRoInd_call_m hInv lkEnvInvalidateCleanSpec_mono hrc fun () _ _ => by sym => fsteps
  · intro J hJ; by_cases hc : check ≠ 0#32
    · rw [ite_eq_left hc] at h; sym => fsteps; ftactic =>
        exact wpRoInd_call_m hAdd hAddM h fun r m' hr => hJ r m' hr
    rw [ite_eq_right hc] at h; have hc0 : check = 0#32 := Classical.not_not.mp hc
    subst hc0; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hSet hSetM h fun r m' hr => hJ r m' hr

theorem lean__add_decl_tc_check_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkTcExprCallSpec Ψ 0#64 13#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_check.body xs m Q X := by
  dsimp [lean__add_decl_tc_check]; rintro ⟨rt, ops, env, safety, e, lps, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_check_body
  rcases h with ⟨chkFn, tcCtx, oldE, R1, hm1, hk1⟩; rw [BitVec.add_zero] at hm1
  sym => fsteps; ftactic =>
  rename_i mw hmw
  refine wpRoInd_callInd (hk1 mw (by rw [BitVec.add_zero]; framecalc using hmw)) ?_
  clear hk1 hm1 hmw R1 tcCtx oldE chkFn; rintro ⟨raw, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr; rcases hb with he | rfl
    · by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at hbr; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec lkDecCoreSpec_mono hbr fun _ _ hq => by
            rw [ite_eq_left he] at hq; sym => fsteps
      rw [ite_eq_right hr] at hbr; have hr0 : raw = 0#64 := Classical.not_not.mp hr
      subst hr0; rw [ite_eq_left he] at hbr; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr
      by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      rw [ite_eq_right he] at hbr; sym => fsteps
  rw [ite_eq_right hb] at hbr
  have he0 : err = 0#32 := Classical.not_not.mp fun hx => hb (Or.inl hx)
  have hrne : raw ≠ 0#64 := fun hx => hb (Or.inr hx)
  subst he0; sym => fsteps

theorem lean__add_decl_tc_ensure_sort_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkTcExprCallSpec Ψ 8#64 7#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_ensure_sort.body xs m Q X := by
  dsimp [lean__add_decl_tc_ensure_sort]; rintro ⟨rt, ops, env, safety, se, oe, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_ensure_sort_body
  rcases h with ⟨esFn, tcCtx, oldE, R1, hm1, hk1⟩
  sym => fsteps; ftactic =>
  rename_i mw hmw; refine wpRoInd_callInd (hk1 mw (by framecalc using hmw)) ?_
  clear hk1 hm1 hmw R1 tcCtx oldE esFn; rintro ⟨raw, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr; rcases hb with he | rfl
    · by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at hbr; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec lkDecCoreSpec_mono hbr fun _ _ hq => by
            rw [ite_eq_left he] at hq; sym => fsteps
      rw [ite_eq_right hr] at hbr; have hr0 : raw = 0#64 := Classical.not_not.mp hr
      subst hr0; rw [ite_eq_left he] at hbr; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr
      by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      rw [ite_eq_right he] at hbr; sym => fsteps
  rw [ite_eq_right hb] at hbr
  have he0 : err = 0#32 := Classical.not_not.mp fun hx => hb (Or.inl hx)
  have hrne : raw ≠ 0#64 := fun hx => hb (Or.inr hx)
  subst he0; sym => fsteps

theorem lean__add_decl_tc_is_prop_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkTcIsPropSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_is_prop.body xs m Q X := by
  dsimp [lean__add_decl_tc_is_prop]; rintro ⟨rt, ops, env, safety, ty, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_is_prop_body
  rcases h with ⟨pFn, tcCtx, oldE, R1, hm1, hk1⟩
  sym => fsteps; ftactic =>
  rename_i mw hmw; refine wpRoInd_callInd (hk1 mw (by framecalc using hmw)) ?_
  clear hk1 hm1 hmw R1 tcCtx oldE pFn; rintro ⟨r, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩
  by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
  rw [ite_eq_right he] at hbr; have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
  by_cases hr : r = 0#32; · subst hr; sym => fsteps
  sym => fsteps

theorem lean__add_decl_tc_is_def_eq_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkTcIsDefEqSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_is_def_eq.body xs m Q X := by
  dsimp [lean__add_decl_tc_is_def_eq]; rintro ⟨rt, ops, env, safety, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_is_def_eq_body
  rcases h with ⟨dFn, tcCtx, oldE, R1, hm1, hk1⟩
  sym => fsteps; ftactic =>
  rename_i mw hmw; refine wpRoInd_callInd (hk1 mw (by framecalc using hmw)) ?_
  clear hk1 hm1 hmw R1 tcCtx oldE dFn; rintro ⟨r, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩
  by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
  rw [ite_eq_right he] at hbr; have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
  by_cases hr : r = 0#32; · subst hr; sym => fsteps
  sym => fsteps

theorem lean__add_decl_tc_add_inductive_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkTcAddInductiveSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_add_inductive.body xs m Q X := by
  dsimp [lean__add_decl_tc_add_inductive]; rintro ⟨rt, ops, pool, env, decl, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_add_inductive_body; dsimp only [lkTcAddInductiveSpec] at h
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨indFn, Ri, hmi, hbr⟩
  by_cases hi : indFn = 0#64; · rw [ite_eq_left hi] at hbr; subst hi; sym => fsteps
  rw [ite_eq_right hi] at hbr; rcases hbr with ⟨tcCtx, oldE, R1, hm1, hk1⟩
  sym => fsteps; ftactic =>
  clear Ri hmi; rename_i mw hmw; refine wpRoInd_callInd (hk1 mw (by framecalc using hmw)) ?_
  clear hk1 hm1 hmw R1 tcCtx oldE; rintro ⟨rc, ⟨⟩⟩ m1 h1
  by_cases hrc : rc ≠ 0#32; · rw [ite_eq_left hrc] at h1; sym => fsteps
  rw [ite_eq_right hrc] at h1; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc
  subst hrc0; rcases h1 with ⟨eb, R2, hm2, h2⟩
  by_cases heb : eb ≠ 0#32; · rw [ite_eq_left heb] at h2; sym => fsteps
  rw [ite_eq_right heb] at h2; have heb0 : eb = 0#32 := Classical.not_not.mp heb
  subst heb0; sym => fsteps

/-- FrameCalc `wpRoInd` proof for `lean::check_constant_val` (`environment.cpp:131-146`). -/
theorem lean__check_constant_val_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_st : Spec [i64, i64] [i32]) (hΨm : CodeSpecMono Ψ) (hStM : SpecMono S_st)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2)) (hChkNm : Γ.Has "lk_check_name" lkCheckNameSpec)
    (hDup : Γ.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec)
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" S_st)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (lkTcExprCallSpec Ψ 0#64 13#32))
    (hEs : Γ.Has "lean__add_decl_tc_ensure_sort" (lkTcExprCallSpec Ψ 8#64 7#32)) :
    ∀ xs m Q X, lkLeanCheckConstantValSpec Ψ S_st xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_constant_val.body xs m Q X := by
  dsimp [lean__check_constant_val]; rintro ⟨rt, pool, env, cval, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__check_constant_val_body; dsimp only [lkLeanCheckConstantValSpec] at h
  ad_guard4 h
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨chkFn, esFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hef : esFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hfn R0 hm0
  rstep hNm (lkFieldGetSpec_mono 0) hbr; rstep hLps (lkFieldGetSpec_mono 1) hbr
  rstep hTy (lkFieldGetSpec_mono 2) hbr
  rstep hChkNm lkCheckNameSpec_mono' hbr
  rtry_void hOk lkExpectOkRcSpec_mono' hbr; sym => fsteps; ftactic =>
  rstep hDup lkCheckDupUnivParamsSpec_mono' hbr
  rtry_void hOk lkExpectOkRcSpec_mono' hbr; sym => fsteps; ftactic =>
  rstep hStruct hStM hbr; rtry_void hOk lkExpectOkRcSpec_mono' hbr; sym => fsteps; ftactic =>
  rstep hMv lkCheckNoMVarNoFVarSpec_mono' hbr
  rtry_void hOk lkExpectOkRcSpec_mono' hbr; sym => fsteps; ftactic =>
  rstep hLb lkCheckNoLooseBVarsSpec_mono' hbr
  rtry_void hOk lkExpectOkRcSpec_mono' hbr; sym => fsteps; ftactic =>
  rtry_val hChk (lkTcExprCallSpec_mono' hΨm 0#64 13#32) hbr sortE; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hEs (lkTcExprCallSpec_mono' hΨm 8#64 7#32) hbr ?_; clear hbr
  rintro ⟨ok2, ens, e2, ⟨⟩⟩ _ hbr; cases ok2
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec lkDecCoreSpec_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  rstep hDec lkDecCoreSpec_mono hbr
  exact wpRoInd_call_m hDec lkDecCoreSpec_mono hbr fun _ _ _ => by sym => fsteps

theorem lk_check_constant_val_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_st : Spec [i64, i64] [i32]) (hΨm : CodeSpecMono Ψ) (hStM : SpecMono S_st)
    (hLean : Γ.Has "lean__check_constant_val" (lkLeanCheckConstantValSpec Ψ S_st)) :
    ∀ xs m Q X, lkCheckConstantValSpec Ψ S_st xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_check_constant_val.body xs m Q X := by
  dsimp [lk_check_constant_val]; rintro ⟨rt, pool, env, cval, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_check_constant_val_body; dsimp only [lkCheckConstantValSpec] at h
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hLean (lkLeanCheckConstantValSpec_mono' hΨm hStM) h ?_
  rintro ⟨ok, err, ⟨⟩⟩ _ h; cases ok <;> sym => fsteps

/-- FrameCalc `wpRoInd` proof for `lean::check_val_has_type`. -/
theorem lean__check_val_has_type_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_st : Spec [i64, i64] [i32]) (hΨm : CodeSpecMono Ψ) (hStM : SpecMono S_st)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" S_st)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (lkTcExprCallSpec Ψ 0#64 13#32))
    (hDeq : Γ.Has "lean__add_decl_tc_is_def_eq" (lkTcIsDefEqSpec Ψ)) :
    ∀ xs m Q X, lkLeanCheckValHasTypeSpec Ψ S_st xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_val_has_type.body xs m Q X := by
  dsimp [lean__check_val_has_type]; rintro ⟨rt, env, cval, val, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__check_val_has_type_body; dsimp only [lkLeanCheckValHasTypeSpec] at h
  ad_guard4 h
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨chkFn, deqFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hdf : deqFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hfn R0 hm0
  rstep hStruct hStM hbr; rtry_void hOk lkExpectOkRcSpec_mono' hbr; sym => fsteps; ftactic =>
  rstep hMv lkCheckNoMVarNoFVarSpec_mono' hbr
  rtry_void hOk lkExpectOkRcSpec_mono' hbr; sym => fsteps; ftactic =>
  rstep hLb lkCheckNoLooseBVarsSpec_mono' hbr
  rtry_void hOk lkExpectOkRcSpec_mono' hbr; sym => fsteps; ftactic =>
  rstep hLps (lkFieldGetSpec_mono 1) hbr; rstep hTy (lkFieldGetSpec_mono 2) hbr
  rtry_val hChk (lkTcExprCallSpec_mono' hΨm 0#64 13#32) hbr valTy; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDeq (lkTcIsDefEqSpec_mono' hΨm) hbr ?_; clear hbr
  rintro ⟨ok2, deq, e2, ⟨⟩⟩ _ hbr; cases ok2
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec lkDecCoreSpec_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; cases deq
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec lkDecCoreSpec_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hDec lkDecCoreSpec_mono hbr fun _ _ _ => by sym => fsteps

theorem lk_check_val_has_type_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_st : Spec [i64, i64] [i32]) (hΨm : CodeSpecMono Ψ) (hStM : SpecMono S_st)
    (hLean : Γ.Has "lean__check_val_has_type" (lkLeanCheckValHasTypeSpec Ψ S_st)) :
    ∀ xs m Q X, lkCheckValHasTypeSpec Ψ S_st xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_check_val_has_type.body xs m Q X := by
  dsimp [lk_check_val_has_type]; rintro ⟨rt, env, cval, val, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_check_val_has_type_body; dsimp only [lkCheckValHasTypeSpec] at h
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hLean (lkLeanCheckValHasTypeSpec_mono' hΨm hStM) h ?_
  rintro ⟨ok, err, ⟨⟩⟩ _ h; cases ok <;> sym => fsteps

theorem lean__add_axiom_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_st : Spec [i64, i64] [i32]) (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32])
    (hStM : SpecMono S_store) (hΨm : CodeSpecMono Ψ) (hStcM : SpecMono S_st)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hAxU : Γ.Has "lk_ax_val_is_unsafe" (lkScalarU8GetSpec 8))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" S_store)
    (hChkCv : Γ.Has "lean__check_constant_val" (lkLeanCheckConstantValSpec Ψ S_st)) :
    ∀ xs m Q X, lkLeanAddAxiomSpec Ψ S_st S_store xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_axiom.body xs m Q X := by
  dsimp [lean__add_axiom]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_axiom_body; dsimp only [lkLeanAddAxiomSpec] at h
  ad_guard4 h; sym => fsteps; ftactic =>
  rbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 0#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk0 : k = 0#32 := Classical.not_not.mp hk; subst hk0
  sym => fsteps; ftactic =>
  rstep hVal (lkFieldGetSpec_mono 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    rstep hGet lkCtorGetSpec_mono' h; sym => fsteps; ftactic =>
    rbind hAxU (lkScalarU8GetSpec_mono' 8) h iu
    by_cases hiu : iu ≠ 0#32
    · rw [ite_eq_left hiu] at h; sym => fsteps; ftactic =>
      rtry_void hChkCv (lkLeanCheckConstantValSpec_mono' hΨm hStcM) h; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq
    rw [ite_eq_right hiu] at h; have hiu0 : iu = 0#32 := Classical.not_not.mp hiu; subst hiu0
    sym => fsteps; ftactic =>
    rtry_void hChkCv (lkLeanCheckConstantValSpec_mono' hΨm hStcM) h; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hchk0 : check = 0#32 := Classical.not_not.mp hchk
  subst hchk0; sym => fsteps; ftactic => exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq

theorem lk_env_add_axiom_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_lean : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]) (hM : SpecMono S_lean)
    (hLean : Γ.Has "lean__add_axiom" S_lean) :
    ∀ xs m Q X, lkCWrapVoidSpec S_lean xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_env_add_axiom.body xs m Q X := by
  dsimp [lk_env_add_axiom]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_env_add_axiom_body; dsimp only [lkCWrapVoidSpec] at h
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hLean hM h ?_; rintro ⟨ok, err, ⟨⟩⟩ _ h; cases ok <;> sym => fsteps
theorem lean__add_defn_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_st : Spec [i64, i64] [i32]) (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32])
    (hStM : SpecMono S_store) (hΨm : CodeSpecMono Ψ) (hStcM : SpecMono S_st)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hCvNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hDefV : Γ.Has "lk_defn_val_value" (lkFieldGetSpec 1))
    (hSaf : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" S_store) (hErase : Γ.Has "lk_env_erase" lkEnvEraseSpec)
    (hChkCv : Γ.Has "lean__check_constant_val" (lkLeanCheckConstantValSpec Ψ S_st))
    (hChkVal : Γ.Has "lean__check_val_has_type" (lkLeanCheckValHasTypeSpec Ψ S_st)) :
    ∀ xs m Q X, lkLeanAddDefnSpec Ψ S_st S_store xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_defn.body xs m Q X := by
  dsimp [lean__add_defn]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_defn_body; dsimp only [lkLeanAddDefnSpec] at h
  ad_guard4 h; sym => fsteps; ftactic =>
  rbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 1#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk1 : k = 1#32 := Classical.not_not.mp hk; subst hk1
  sym => fsteps; ftactic =>
  rstep hVal (lkFieldGetSpec_mono 0) h; rstep hGet lkCtorGetSpec_mono' h
  rstep hDefV (lkFieldGetSpec_mono 1) h; rbind hSaf (lkScalarU8GetSpec_mono' 32) h safety
  by_cases hs0 : safety = 0#32
  · rw [ite_eq_left hs0] at h; subst hs0
    by_cases hchk : check ≠ 0#32
    · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
      rtry_void hChkCv (lkLeanCheckConstantValSpec_mono' hΨm hStcM) h; sym => fsteps; ftactic =>
      rtry_void hStore hStM h; rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hChkVal (lkLeanCheckValHasTypeSpec_mono' hΨm hStcM) h ?_; clear h
      rintro ⟨ok, e, ⟨⟩⟩ _ h; cases ok
      · simp only [↓reduceIte] at h; sym => fsteps; ftactic =>
          rstep hCvNm (lkFieldGetSpec_mono 0) h
          exact wpRoInd_call_m hErase lkEnvEraseSpec_mono h fun _ _ _ => by sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps
    rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
    sym => fsteps; ftactic =>
    rtry_void hStore hStM h; simp only [not_true_eq_false, ↓reduceIte] at h; sym => fsteps
  rw [ite_eq_right hs0] at h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    rtry_void hChkCv (lkLeanCheckConstantValSpec_mono' hΨm hStcM) h; sym => fsteps; ftactic =>
    rtry_void hChkVal (lkLeanCheckValHasTypeSpec_mono' hΨm hStcM) h; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic => exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq

theorem lk_env_add_defn_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_lean : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]) (hM : SpecMono S_lean)
    (hLean : Γ.Has "lean__add_defn" S_lean) :
    ∀ xs m Q X, lkCWrapVoidSpec S_lean xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_env_add_defn.body xs m Q X := by
  dsimp [lk_env_add_defn]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_env_add_defn_body; dsimp only [lkCWrapVoidSpec] at h
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hLean hM h ?_; rintro ⟨ok, err, ⟨⟩⟩ _ h; cases ok <;> sym => fsteps

theorem lean__add_thm_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_st : Spec [i64, i64] [i32]) (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32])
    (hStM : SpecMono S_store) (hΨm : CodeSpecMono Ψ) (hStcM : SpecMono S_st)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hThmV : Γ.Has "lk_thm_val_value" (lkFieldGetSpec 1))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" S_store)
    (hIsProp : Γ.Has "lean__add_decl_tc_is_prop" (lkTcIsPropSpec Ψ))
    (hChkCv : Γ.Has "lean__check_constant_val" (lkLeanCheckConstantValSpec Ψ S_st))
    (hChkVal : Γ.Has "lean__check_val_has_type" (lkLeanCheckValHasTypeSpec Ψ S_st)) :
    ∀ xs m Q X, lkLeanAddThmSpec Ψ S_st S_store xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_thm.body xs m Q X := by
  dsimp [lean__add_thm]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_thm_body; dsimp only [lkLeanAddThmSpec] at h
  ad_guard4 h; sym => fsteps; ftactic =>
  rbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 2#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk2 : k = 2#32 := Classical.not_not.mp hk; subst hk2
  sym => fsteps; ftactic =>
  rstep hVal (lkFieldGetSpec_mono 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h
    by_cases hops : ops = 0#64; · rw [ite_eq_left hops] at h; subst hops; sym => fsteps
    rw [ite_eq_right hops] at h; rcases h with ⟨propFn, Rp, hmp, hbr⟩
    by_cases hpf : propFn = 0#64; · rw [ite_eq_left hpf] at hbr; subst hpf; sym => fsteps
    rw [ite_eq_right hpf] at hbr; sym => fsteps; ftactic =>
    clear Rp hmp
    rstep hGet lkCtorGetSpec_mono' hbr; rstep hTy (lkFieldGetSpec_mono 2) hbr
    rstep hThmV (lkFieldGetSpec_mono 1) hbr
    rtry_void hChkCv (lkLeanCheckConstantValSpec_mono' hΨm hStcM) hbr; sym => fsteps; ftactic =>
    rtry_bool hIsProp (lkTcIsPropSpec_mono' hΨm) hbr isP
    cases isP; · simp only [↓reduceIte] at hbr; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
    rtry_void hChkVal (lkLeanCheckValHasTypeSpec_mono' hΨm hStcM) hbr; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore hStM hbr fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic => exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq

theorem lk_env_add_thm_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_lean : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]) (hM : SpecMono S_lean)
    (hLean : Γ.Has "lean__add_thm" S_lean) :
    ∀ xs m Q X, lkCWrapVoidSpec S_lean xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_env_add_thm.body xs m Q X := by
  dsimp [lk_env_add_thm]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_env_add_thm_body; dsimp only [lkCWrapVoidSpec] at h
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hLean hM h ?_; rintro ⟨ok, err, ⟨⟩⟩ _ h; cases ok <;> sym => fsteps

theorem lean__add_opaque_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_st : Spec [i64, i64] [i32]) (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32])
    (hStM : SpecMono S_store) (hΨm : CodeSpecMono Ψ) (hStcM : SpecMono S_st)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hOpV : Γ.Has "lk_opaque_val_value" (lkFieldGetSpec 1))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" S_store)
    (hChkCv : Γ.Has "lean__check_constant_val" (lkLeanCheckConstantValSpec Ψ S_st))
    (hChkVal : Γ.Has "lean__check_val_has_type" (lkLeanCheckValHasTypeSpec Ψ S_st)) :
    ∀ xs m Q X, lkLeanAddOpaqueSpec Ψ S_st S_store xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_opaque.body xs m Q X := by
  dsimp [lean__add_opaque]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_opaque_body; dsimp only [lkLeanAddOpaqueSpec] at h
  ad_guard4 h; sym => fsteps; ftactic =>
  rbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 3#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk3 : k = 3#32 := Classical.not_not.mp hk; subst hk3
  sym => fsteps; ftactic =>
  rstep hVal (lkFieldGetSpec_mono 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    rstep hGet lkCtorGetSpec_mono' h; rstep hOpV (lkFieldGetSpec_mono 1) h
    rtry_void hChkCv (lkLeanCheckConstantValSpec_mono' hΨm hStcM) h; sym => fsteps; ftactic =>
    rtry_void hChkVal (lkLeanCheckValHasTypeSpec_mono' hΨm hStcM) h; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic => exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq

theorem lk_env_add_opaque_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_lean : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]) (hM : SpecMono S_lean)
    (hLean : Γ.Has "lean__add_opaque" S_lean) :
    ∀ xs m Q X, lkCWrapVoidSpec S_lean xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_env_add_opaque.body xs m Q X := by
  dsimp [lk_env_add_opaque]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_env_add_opaque_body; dsimp only [lkCWrapVoidSpec] at h
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hLean hM h ?_; rintro ⟨ok, err, ⟨⟩⟩ _ h; cases ok <;> sym => fsteps

theorem lean__add_mutual_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32])
    (hCvM : SpecMono S_chkCv) (hValM : SpecMono S_chkVal) (hStM : SpecMono S_store)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNeq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec) (hTail : Γ.Has "lk_list_tail" lkListTailSpec)
    (hCvNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hCvLp : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hDefV : Γ.Has "lk_defn_val_value" (lkFieldGetSpec 1))
    (hSaf : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32))
    (hMkDef : Γ.Has "lk_cinfo_mk_defn" (lkWrap1Spec 1))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" S_store)
    (hLpsEq : Γ.Has "lk_name_list_eq" lkNameListEqSpec)
    (hRb : Γ.Has "lk_env_rollback_mutual" lkEnvRollbackMutualSpec)
    (hChkCv : Γ.Has "lean__check_constant_val" S_chkCv)
    (hChkVal : Γ.Has "lean__check_val_has_type" S_chkVal) :
    ∀ xs m Q X, lkLeanAddMutualSpec S_chkCv S_chkVal S_store xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_mutual.body xs m Q X := by
  dsimp [lean__add_mutual]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_mutual_body; dsimp only [lkLeanAddMutualSpec] at h
  ad_guard4 h; sym => fsteps; ftactic =>
  rbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 5#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk5 : k = 5#32 := Classical.not_not.mp hk; subst hk5
  sym => fsteps; ftactic =>
  rbind hVal (lkFieldGetSpec_mono 0) h vs
  by_cases hvs : vs = 0#64 ∨ isTaggedScalar vs = true
  · rw [ite_eq_left hvs] at h; rcases hvs with rfl | hsc
    · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne vs).mp hsc
      by_cases h1 : vs = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hvs] at h
  have hvs0 : vs ≠ 0#64 := fun hx => hvs (Or.inl hx)
  have hvsNs := (isTaggedScalar_false_iff_and1_eq vs).mp
    (Bool.eq_false_iff.mpr fun hx => hvs (Or.inr hx))
  sym => fsteps; ftactic =>
  rstep hHead lkListHeadSpec_mono h; rbind hSaf (lkScalarU8GetSpec_mono' 32) h safety
  by_cases hs1 : safety = 1#32; · rw [ite_eq_left hs1] at h; subst hs1; sym => fsteps
  rw [ite_eq_right hs1] at h; sym => fsteps; ftactic =>
  rstep hGet lkCtorGetSpec_mono' h; rbind hCvLp (lkFieldGetSpec_mono 1) h lparams
  refine FC.Head.wpRoInd_join_group (ts := [])
    (fun _ m5 => ∃ na : Nat, lkMutualAddSeg S_store rt pool env vs check na vs m5 Q fun m6 =>
      if check ≠ 0#32 then
        ∃ nb : Nat, lkMutualBodySeg S_chkVal rt pool env vs ops safety nb vs m6 Q
      else Q (true, 0#32, ()) m6) ?_ ?_
  · rintro _J ⟨⟩ m5 ⟨na0, hadd0⟩
    clear h hKind hVal hLpsEq hSaf hCvLp hNeq hCvNm hChkCv hCvM
    sym => fsteps_nogrp; ftactic =>
    refine wpRoInd_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
      (fun s => (s.2, ())) (fun s => s.1)
      (fun s ma => lkMutualAddSeg S_store rt pool env vs check s.1 s.2 ma Q fun m6 =>
        if check ≠ 0#32 then
          ∃ nb : Nat, lkMutualBodySeg S_chkVal rt pool env vs ops safety nb vs m6 Q
        else Q (true, 0#32, ()) m6)
      (fun _L hL => hL (na0, vs) m5 hadd0) fun _L ⟨na, curA⟩ ma haSeg ihA => ?_
    dsimp only [Blocks.get] at haSeg ⊢
    cases na with
    | zero =>
      rcases haSeg with ⟨hsc, hK⟩; clear ihA
      have hand := (isTaggedScalar_iff_and1_ne curA).mp hsc
      by_cases hchk2 : check ≠ 0#32
      · rw [ite_eq_left hchk2] at hK; rcases hK with ⟨nb0, hbod0⟩
        sym => fsteps_nogrp; ftactic =>
        refine wpRoInd_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
          (fun s => (s.2, ())) (fun s => s.1)
          (fun s mb => lkMutualBodySeg S_chkVal rt pool env vs ops safety s.1 s.2 mb Q)
          (fun _LB hLB => hLB (nb0, vs) ma hbod0) fun _LB ⟨nb, curB⟩ mb hbSeg ihB => ?_
        dsimp only [Blocks.get] at hbSeg ⊢
        cases nb with
        | zero =>
          rcases hbSeg with ⟨hscB, hqB⟩; clear ihB
          have handB := (isTaggedScalar_iff_and1_ne curB).mp hscB; sym => fsteps
        | succ kb =>
          rcases hbSeg with ⟨hnsB, hbod⟩
          have handB0 := (isTaggedScalar_false_iff_and1_eq curB).mp hnsB
          sym => fsteps; ftactic =>
          rstep hHead lkListHeadSpec_mono hbod; rstep hGet lkCtorGetSpec_mono' hbod
          rstep hDefV (lkFieldGetSpec_mono 1) hbod; dsimp only [lkExpVoidCps] at hbod
          refine wpRoInd_call_m hChkVal hValM hbod ?_; clear hbod
          rintro ⟨okB, eB, ⟨⟩⟩ _ hbod; cases okB
          · simp only [↓reduceIte] at hbod; sym => fsteps; ftactic =>
              exact wpRoInd_call_m hRb lkEnvRollbackMutualSpec_mono' hbod
                fun () _ _ => by sym => fsteps
          simp only [Bool.true_eq_false, ↓reduceIte] at hbod; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hTail lkListTailSpec_mono' hbod ?_; clear hbod
          rintro ⟨nxtB, ⟨⟩⟩ mb2 hnxtB; exact ihB (kb, nxtB) mb2 (Nat.lt_succ_self kb) hnxtB
      rw [ite_eq_right hchk2] at hK; have hc0' : check = 0#32 := Classical.not_not.mp hchk2
      subst hc0'; sym => fsteps
    | succ ka =>
      rcases haSeg with ⟨hnsA, hadd⟩
      have handA0 := (isTaggedScalar_false_iff_and1_eq curA).mp hnsA
      sym => fsteps; ftactic =>
      rstep hHead lkListHeadSpec_mono hadd; rstep hInc lkIncSpec_mono hadd
      rbind hMkDef (lkWrap1Spec_mono' 1) hadd ci
      by_cases hci0 : ci = 0#64
      · rw [ite_eq_left hci0] at hadd; subst hci0; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hRb lkEnvRollbackMutualSpec_mono' hadd fun () _ _ => by sym => fsteps
      rw [ite_eq_right hci0] at hadd; dsimp only [lkExpVoidCps] at hadd; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hStore hStM hadd ?_; clear hadd
      rintro ⟨okA, eA, ⟨⟩⟩ _ hadd; cases okA
      · simp only [↓reduceIte] at hadd; sym => fsteps; ftactic =>
          rstep hRb lkEnvRollbackMutualSpec_mono' hadd; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec lkDecCoreSpec_mono hadd fun _ _ _ => by sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at hadd; sym => fsteps; ftactic =>
      rbind hTail lkListTailSpec_mono' hadd nxtA; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec lkDecCoreSpec_mono hadd ?_; clear hadd
      rintro _ ma2 hnxtA; exact ihA (ka, nxtA) ma2 (Nat.lt_succ_self ka) hnxtA
  · intro J hJ
    clear hKind hVal hInc hDec hDefV hMkDef hStore hStM hRb hChkVal hValM
    by_cases hchk : check ≠ 0#32
    · rw [ite_eq_left hchk] at h; rcases h with ⟨nh0, hhdr0⟩
      sym => fsteps_nogrp; ftactic =>
      refine wpRoInd_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
        (fun s => (s.2, ())) (fun s => s.1)
        (fun s mh => lkMutualHdrSeg S_chkCv rt pool env vs lparams ops safety s.1 s.2 mh Q
          fun m5 => ∃ na : Nat, lkMutualAddSeg S_store rt pool env vs check na vs m5 Q fun m6 =>
            if check ≠ 0#32 then
              ∃ nb : Nat, lkMutualBodySeg S_chkVal rt pool env vs ops safety nb vs m6 Q
            else Q (true, 0#32, ()) m6)
        (fun _LH hLH => hLH (nh0, vs) _ hhdr0) fun _LH ⟨nh, curH⟩ mh hhSeg ihH => ?_
      dsimp only [Blocks.get] at hhSeg ⊢
      cases nh with
      | zero =>
        rcases hhSeg with ⟨hscH, hPost⟩; clear ihH
        have handH := (isTaggedScalar_iff_and1_ne curH).mp hscH
        sym => fsteps; ftactic => exact hPost
      | succ kh =>
        rcases hhSeg with ⟨hnsH, hhdr⟩
        have handH0 := (isTaggedScalar_false_iff_and1_eq curH).mp hnsH
        sym => fsteps; ftactic =>
        rstep hHead lkListHeadSpec_mono hhdr; rbind hSaf (lkScalarU8GetSpec_mono' 32) hhdr vsaf
        by_cases hvsaf : vsaf ≠ safety; · rw [ite_eq_left hvsaf] at hhdr; sym => fsteps
        rw [ite_eq_right hvsaf] at hhdr; have hvsafE : vsaf = safety := Classical.not_not.mp hvsaf
        subst vsaf; sym => fsteps; ftactic =>
        rbind hGet lkCtorGetSpec_mono' hhdr cval; rstep hCvLp (lkFieldGetSpec_mono 1) hhdr
        rbind hLpsEq lkNameListEqSpec_mono' hhdr leq
        by_cases hleq : leq = 0#32; · rw [ite_eq_left hleq] at hhdr; subst hleq; sym => fsteps
        rw [ite_eq_right hleq] at hhdr; sym => fsteps; ftactic =>
        rbind hCvNm (lkFieldGetSpec_mono 0) hhdr vnm; rcases hhdr with ⟨d0, hdup0⟩
        sym => fsteps_nogrp; ftactic =>
        refine wpRoInd_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
          (fun s => (s.2, ())) (fun s => s.1)
          (fun s md => lkMutualDupSeg pool curH vnm s.1 s.2 md Q fun m4 =>
            @lkExpVoidCps [i64, i64, i64, i64, i32, i64] S_chkCv
              (rt, pool, env, cval, safety, ops, ()) (fun e m5 => Q (false, e, ()) m5)
              (@lkCps [i64] [i64] lkListTailSpec (curH, ()) fun (nxt, ()) m6 =>
                lkMutualHdrSeg S_chkCv rt pool env vs lparams ops safety kh nxt m6 Q fun m5' =>
                  ∃ na : Nat, lkMutualAddSeg S_store rt pool env vs check na vs m5' Q fun m6' =>
                    if check ≠ 0#32 then
                      ∃ nb : Nat, lkMutualBodySeg S_chkVal rt pool env vs ops safety nb vs m6' Q
                    else Q (true, 0#32, ()) m6') m4)
          (fun _LD hLD => hLD (d0, vs) _ hdup0) fun _LD ⟨d, prev⟩ md hdSeg ihD => ?_
        dsimp only [Blocks.get] at hdSeg ⊢
        cases d with
        | zero =>
          rcases hdSeg with ⟨rfl, hCv⟩; clear ihD; dsimp only [lkExpVoidCps] at hCv
          sym => fsteps; ftactic =>
          rtry_void hChkCv hCvM hCv; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hTail lkListTailSpec_mono' hCv ?_; clear hCv
          rintro ⟨nxtH, ⟨⟩⟩ mh2 hnxtH; exact ihH (kh, nxtH) mh2 (Nat.lt_succ_self kh) hnxtH
        | succ kd =>
          rcases hdSeg with ⟨hneP, hdp⟩; sym => fsteps; ftactic =>
          rstep hHead lkListHeadSpec_mono hdp; rstep hGet lkCtorGetSpec_mono' hdp
          rbind hCvNm (lkFieldGetSpec_mono 0) hdp pnm
          by_cases hpeq : pnm = vnm; · rw [ite_eq_left hpeq] at hdp; subst hpeq; sym => fsteps
          rw [ite_eq_right hpeq] at hdp; sym => fsteps; ftactic =>
          rbind hNeq lkNameEqSpec_mono' hdp eq
          by_cases heq : eq ≠ 0#32; · rw [ite_eq_left heq] at hdp; sym => fsteps
          rw [ite_eq_right heq] at hdp; have heq0 : eq = 0#32 := Classical.not_not.mp heq
          subst heq0; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hTail lkListTailSpec_mono' hdp ?_; clear hdp
          rintro ⟨nxtP, ⟨⟩⟩ md2 hnxtP; exact ihD (kd, nxtP) md2 (Nat.lt_succ_self kd) hnxtP
    rw [ite_eq_right hchk] at h; have hchk0 : check = 0#32 := Classical.not_not.mp hchk
    subst hchk0; sym => fsteps_nogrp; ftactic => exact h

theorem lk_env_add_mutual_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_lean : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]) (hM : SpecMono S_lean)
    (hLean : Γ.Has "lean__add_mutual" S_lean) :
    ∀ xs m Q X, lkCWrapVoidSpec S_lean xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_env_add_mutual.body xs m Q X := by
  dsimp [lk_env_add_mutual]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_env_add_mutual_body; dsimp only [lkCWrapVoidSpec] at h
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hLean hM h ?_; rintro ⟨ok, err, ⟨⟩⟩ _ h; cases ok <;> sym => fsteps

theorem lean__add_decl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) (hΨm : CodeSpecMono Ψ)
    (S_quot : Spec [i64, i64, i64] [i32])
    (S_ax S_def S_thm S_opq S_mut : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (hQM : SpecMono S_quot) (hAM : SpecMono S_ax) (hDM : SpecMono S_def) (hTM : SpecMono S_thm)
    (hOM : SpecMono S_opq) (hMM : SpecMono S_mut)
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hQuot : Γ.Has "lk_env_add_quot" S_quot) (hAx : Γ.Has "lean__add_axiom" S_ax)
    (hDef : Γ.Has "lean__add_defn" S_def) (hThm : Γ.Has "lean__add_thm" S_thm)
    (hOpq : Γ.Has "lean__add_opaque" S_opq) (hMut : Γ.Has "lean__add_mutual" S_mut)
    (hInd : Γ.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ)) :
    ∀ xs m Q X, lkLeanAddDeclSpec Ψ S_quot S_ax S_def S_thm S_opq S_mut xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl.body xs m Q X := by
  dsimp [lean__add_decl]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_body; dsimp only [lkLeanAddDeclSpec] at h
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl | rfl
    · sym => fsteps
    · by_cases h1 : rt = 0#64; · subst h1; sym => fsteps
      sym => fsteps
    · by_cases h1 : rt = 0#64; · subst h1; sym => fsteps
      by_cases h2 : env = 0#64; · subst h2; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have hrt : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  have henv : env ≠ 0#64 := fun hx => hb (Or.inr (.inl hx))
  have hd0 : decl ≠ 0#64 := fun hx => hb (Or.inr (.inr hx))
  dsimp only [lkLeanAddDeclDispatchSpec] at h; sym => fsteps; ftactic =>
  rbind hKind lkCinfoKindSpec_mono h k
  by_cases hk4 : k = 4#32
  · rw [ite_eq_left hk4] at h; subst hk4; by_cases hd9 : decl ≠ 9#64
    · rw [ite_eq_left hd9] at h; sym => fsteps
    rw [ite_eq_right hd9] at h; have hd9e : decl = 9#64 := Classical.not_not.mp hd9; subst hd9e
    sym => fsteps; ftactic =>
    rstep hQuot hQM h; exact wpRoInd_call_m hOk lkExpectOkRcSpec_mono' h fun _ _ hq => hq
  rw [ite_eq_right hk4] at h
  by_cases hsc : isTaggedScalar decl = true
  · rw [ite_eq_left hsc] at h; have hand := (isTaggedScalar_iff_and1_ne decl).mp hsc; sym => fsteps
  rw [ite_eq_right hsc] at h
  have hand0 := (isTaggedScalar_false_iff_and1_eq decl).mp (Bool.eq_false_iff.mpr hsc)
  by_cases hk0 : k = 0#32
  · rw [ite_eq_left hk0] at h; subst hk0; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hAx hAM h fun _ _ hq => hq
  rw [ite_eq_right hk0] at h; by_cases hk1 : k = 1#32
  · rw [ite_eq_left hk1] at h; subst hk1; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDef hDM h fun _ _ hq => hq
  rw [ite_eq_right hk1] at h; by_cases hk2 : k = 2#32
  · rw [ite_eq_left hk2] at h; subst hk2; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hThm hTM h fun _ _ hq => hq
  rw [ite_eq_right hk2] at h; by_cases hk3 : k = 3#32
  · rw [ite_eq_left hk3] at h; subst hk3; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hOpq hOM h fun _ _ hq => hq
  rw [ite_eq_right hk3] at h; by_cases hk5 : k = 5#32
  · rw [ite_eq_left hk5] at h; subst hk5; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hMut hMM h fun _ _ hq => hq
  rw [ite_eq_right hk5] at h; by_cases hk6 : k = 6#32
  · rw [ite_eq_left hk6] at h; subst hk6; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hInd (lkTcAddInductiveSpec_mono' hΨm) h fun _ _ hq => hq
  rw [ite_eq_right hk6] at h; sym => fsteps

theorem lk_env_add_decl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_lean : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]) (hM : SpecMono S_lean)
    (hLean : Γ.Has "lean__add_decl" S_lean) :
    ∀ xs m Q X, lkCWrapVoidSpec S_lean xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_env_add_decl.body xs m Q X := by
  dsimp [lk_env_add_decl]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_env_add_decl_body; dsimp only [lkCWrapVoidSpec] at h
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hLean hM h ?_; rintro ⟨ok, err, ⟨⟩⟩ _ h; cases ok <;> sym => fsteps

end

private theorem lkAddDeclProofs_std3_bundle : True := by
  let _ := @lkAddDeclMod_checkAcyclic; let _ := @lkAddDeclChecksCertMod_moduleOk
  let _ := @lkAddDeclChecksCertUnit; let _ := @lkCheckDupUnivParamsPure_iff_nodup
  let _ := @lkCheckNoMVarNoFVar_data_sound; let _ := @lkCheckNoLooseBVars_data_sound
  let _ := @lkEnvAddAxiomPure_sound; let _ := @lkEnvAddDefnPure_safe_sound
  let _ := @lkEnvAddThmPure_sound; let _ := @lkEnvAddOpaquePure_sound
  let _ := @lkEnvAddMutualPure_rejects_empty_and_safe; let _ := @lkEnvAddMutualPure_checked_inv
  let _ := @lean__expect_ok_rc_wp; let _ := @lean__env_store_const_wp
  let _ := @lean__add_decl_tc_check_wp; let _ := @lean__add_decl_tc_ensure_sort_wp
  let _ := @lean__add_decl_tc_is_prop_wp; let _ := @lean__add_decl_tc_is_def_eq_wp
  let _ := @lean__add_decl_tc_add_inductive_wp; let _ := @lean__check_constant_val_wp
  let _ := @lk_check_constant_val_wp; let _ := @lean__check_val_has_type_wp
  let _ := @lk_check_val_has_type_wp; let _ := @lean__add_axiom_wp; let _ := @lk_env_add_axiom_wp
  let _ := @lean__add_defn_wp; let _ := @lk_env_add_defn_wp; let _ := @lean__add_thm_wp
  let _ := @lk_env_add_thm_wp; let _ := @lean__add_opaque_wp; let _ := @lk_env_add_opaque_wp
  let _ := @lean__add_mutual_wp; let _ := @lk_env_add_mutual_wp
  let _ := @lean__add_decl_wp; let _ := @lk_env_add_decl_wp; trivial

#assert_std3 lkAddDeclProofs_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
