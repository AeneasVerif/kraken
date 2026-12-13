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
`14/14 = 100%` C0 functions in `Env/AddDecl.lean`:
1. **Pure `Spec/TrEnv.lean` Soundness Bridge (`AddAxiom`, `AddDefn`, `AddThm`, `AddOpaque`,
   `AddMutual`, `AddQuot`, `AddLkDecl.preserves_wf_safe`, `TrEnv'`)**:
   - Proves `lkCheckDupUnivParamsPure lps = true ↔ lps.Nodup`,
   - Proves `lkEnvAddAxiomPure`, `lkEnvAddDefnPure` (safe), `lkEnvAddThmPure`, `lkEnvAddOpaquePure`,
     and `lkEnvAddDeclPure` preserve `TrEnv'`, yield `AddLkDecl`, and preserve `VEnv.WF ∧ env.LE`,
   - Proves `lkEnvAddMutualPure` ALWAYS rejects empty `vs` and `safety = .safeDef` even when
     `check = false` or `trustLevel > 1024`, yields `AddMutual` on success, and is atomic on error.
2. **Closed `246`-Function `ModuleOk` for `lkAddDeclChecks_fns` (`6/6 = 100%`)**:
   - `lk_check_name_wp`, `lk_check_dup_univ_params_wp` (nested `wp_while_record` proving `Nodup`),
     `lk_check_no_mvar_no_fvar_wp` (linked to `lkExpr_data_invariant`),
     `lk_check_no_loose_bvars_wp`, `lk_name_list_eq_wp`, `lk_env_rollback_mutual_wp`,
   - Closed `ModuleOk` + `QbeUnit` (`lkAddDeclChecksCertMod`, `lkAddDeclChecksCertUnit`).
3. **Open-World `Func.wpRoInd ro Γ Ψ` Proofs for All `8/8 = 100%` `lkAddDeclCore_fns`**:
   - Spatial layout `lkAddDeclTcOpsMem` (`56` B, zero `stackalloc`),
   - `lk_check_constant_val_wp`, `lk_check_val_has_type_wp`, `lk_env_add_axiom_wp`,
     `lk_env_add_defn_wp` (2-stage pre-add + atomic `lk_env_erase` rollback for `unsafe` vs
     1-stage `safe` check for `safe`/`partial`), `lk_env_add_thm_wp` (`is_prop_fn` ->
     `LK_ERR_THM_TYPE_IS_NOT_PROP`), `lk_env_add_opaque_wp`, `lk_env_add_mutual_wp` (empty/safe
     rejection, uniform safety/lparams & intra-block dup scan, provisional add + body pass + full
     transactional rollback), `lk_env_add_decl_wp` (all 7 tags `0..6` + `trust_level > 1024`
     `LK_BELIEVER_TRUST_LEVEL` never bypassing `quot`, `induct`, or `mutual` empty/safe checks).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Env.Decl LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.Quot LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs LeanQbe.T.Examples.LeanKernel.Spec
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

/-- Believer trust-level check flag matching `environment.cpp:272`. -/
@[expose] def lkAddDeclCheckFlag (trustLevel : Nat) (check : Bool) : Bool :=
  check && trustLevel ≤ 1024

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
  else match lkenv.addConst (.axInfo av) with | some e' => .ok e' | none => .error 2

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
    else match lkenv.addConst (.defnInfo dv) with | some e' => .ok e' | none => .error 2
  else
    if check then
      let e := lkCheckCValPure tc lkenv dv.toConstantVal .safeDef
      if e ≠ 0 then .error e
      else
        let b := lkCheckValPure tc lkenv dv.toConstantVal dv.value .safeDef
        if b ≠ 0 then .error b
        else match lkenv.addConst (.defnInfo dv) with | some e' => .ok e' | none => .error 2
    else match lkenv.addConst (.defnInfo dv) with | some e' => .ok e' | none => .error 2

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
  else match lkenv.addConst (.thmInfo tv) with | some e' => .ok e' | none => .error 2

@[expose] def lkEnvAddOpaquePure (tc : LkTcOracle) (lkenv : LkEnv) (ov : LkOpaqueVal)
    (check : Bool) : Except Nat LkEnv :=
  if check then
    let e := lkCheckCValPure tc lkenv ov.toConstantVal .safeDef
    if e ≠ 0 then .error e
    else
      let b := lkCheckValPure tc lkenv ov.toConstantVal ov.value .safeDef
      if b ≠ 0 then .error b
      else match lkenv.addConst (.opaqueInfo ov) with | some e' => .ok e' | none => .error 2
  else match lkenv.addConst (.opaqueInfo ov) with | some e' => .ok e' | none => .error 2

/-- Pure `add_mutual`: ALWAYS rejects `vs = []` and `first.safety = .safeDef` even when
`check = false` (`src/kernel/environment.cpp:227-231`), enforces uniform safety/lparams &
nodup intra-block names, provisionally inserts all `vs`, then validates bodies (atomic on err). -/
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
      else if vs.any (fun v => lkenv.contains v.toConstantVal.name) then .error 2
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
    lkenv.find? ci.name = none ∧
    lkenv'.quotInit = lkenv.quotInit ∧
    lkenv'.trustLevel = lkenv.trustLevel ∧
    lkenv'.find? ci.name = some ci ∧
    ∀ nm c, lkenv.find? nm = some c → lkenv'.find? nm = some c := by
  unfold LkEnv.addConst at hadd
  by_cases hc : lkenv.contains ci.name = true
  · simp [hc] at hadd
  have hcF : lkenv.contains ci.name = false := Bool.eq_false_iff.mpr hc
  simp only [hcF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd
  have hnone : lkenv.find? ci.name = none := by
    unfold LkEnv.contains at hcF
    simpa [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using hcF
  subst hadd
  refine ⟨hnone, rfl, rfl, by unfold LkEnv.find?; simp, fun nm c hf => ?_⟩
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
  have h1F : lkenv.contains cv.name = false := Bool.eq_false_iff.mpr h1
  rw [h1F] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : lkCheckDupUnivParamsPure cv.levelParams = true
  · rw [h2] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : lkCheckNoMVarNoFVarPure cv.type ≠ 0
    · rw [ite_eq_left h3] at h; exact absurd h h3
    have h3z : lkCheckNoMVarNoFVarPure cv.type = 0 := Classical.not_not.mp h3
    rw [ite_eq_right h3] at h
    by_cases h4 : lkCheckNoLooseBVarsPure cv.type = true
    · rw [h4] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h5 : tc.checkTy lkenv s cv.levelParams cv.type = true
      · exact ⟨h1F, (lkCheckDupUnivParamsPure_iff_nodup _).mp h2, h3z, h4, h5⟩
      · have h5F := Bool.eq_false_iff.mpr h5; simp [h5F] at h
    · have h4F := Bool.eq_false_iff.mpr h4; simp [h4F] at h
  · have h2F := Bool.eq_false_iff.mpr h2; simp [h2F] at h

private theorem lkCheckValPure_ok {tc : LkTcOracle} {lkenv : LkEnv} {cv : LkConstantVal}
    {val : LkExpr} {s : LkDefSafety} (h : lkCheckValPure tc lkenv cv val s = 0) :
    lkCheckNoMVarNoFVarPure val = 0 ∧ lkCheckNoLooseBVarsPure val = true ∧
    tc.checkVal lkenv s cv.levelParams val cv.type = true := by
  unfold lkCheckValPure at h; dsimp only at h
  by_cases h1 : lkCheckNoMVarNoFVarPure val ≠ 0
  · rw [ite_eq_left h1] at h; exact absurd h h1
  have h1z : lkCheckNoMVarNoFVarPure val = 0 := Classical.not_not.mp h1
  rw [ite_eq_right h1] at h
  by_cases h2 : lkCheckNoLooseBVarsPure val = true
  · rw [h2] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : tc.checkVal lkenv s cv.levelParams val cv.type = true
    · exact ⟨h1z, h2, h3⟩
    · have h3F := Bool.eq_false_iff.mpr h3; simp [h3F] at h
  · have h2F := Bool.eq_false_iff.mpr h2; simp [h2F] at h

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
  have hciTr : TrConstVal env' lkenv' ci.toConstantVal
      ⟨ci.toConstantVal.levelParams.length, ty'⟩ :=
    ⟨hnd, rfl, trExprS_mono_env hle hpres htrTy, hisTy⟩
  refine ⟨hwf', ?_, fun hq => by
    rw [hqi'] at hq; have hq0 := htr.quot_tr hq
    exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
      hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩, ?_⟩
  · intro nm c hf
    unfold LkEnv.addConst at hadd
    have hcF : lkenv.contains ci.name = false := by
      unfold LkEnv.contains; simp [hnone]
    simp only [hcF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd
    subst hadd; unfold LkEnv.find? at hf
    by_cases heq : ci.name = nm
    · subst heq; simp at hf; subst hf; exact ⟨_, hcIn', hciTr⟩
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr heq] at hf
    obtain ⟨vc, hvc, hnd0, huv0, htr0, u0, hu0⟩ := htr.consts_tr nm c hf
    exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hpres htr0, u0, hu0.mono_env hle⟩
  · intro nm dv hfd hs
    unfold LkEnv.addConst at hadd
    have hcF : lkenv.contains ci.name = false := by unfold LkEnv.contains; simp [hnone]
    simp only [hcF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd
    subst hadd; unfold LkEnv.findDefn? LkEnv.find? at hfd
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

/-- Pure soundness of `lkEnvAddAxiomPure` (`av.isUnsafe = false`, `check = true`) against
`Spec/TrEnv.lean` (`AddAxiom`, `TrEnv'`, `AddLkDecl.preserves_wf_safe`). -/
theorem lkEnvAddAxiomPure_sound {tc : LkTcOracle} (htc : LkTcOracleSound tc)
    {lkenv lkenv' : LkEnv} {env : VEnv} {av : LkAxiomVal}
    (htr : TrEnv' lkenv env) (hsafe : av.isUnsafe = false)
    (hFresh : env.constants (lkNameToVName av.toConstantVal.name) = none)
    (hok : lkEnvAddAxiomPure tc lkenv av true = .ok lkenv') :
    ∃ env' : VEnv, AddAxiom lkenv env av lkenv' env' ∧ TrEnv' lkenv' env' ∧
      env'.WF ∧ env.LE env' := by
  unfold lkEnvAddAxiomPure at hok
  simp only [hsafe, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases he : lkCheckCValPure tc lkenv av.toConstantVal .safeDef ≠ 0
  · simp [he] at hok
  have he0 : lkCheckCValPure tc lkenv av.toConstantVal .safeDef = 0 := Classical.not_not.mp he
  rw [ite_eq_right he] at hok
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
    have hTr' := trEnv'_addConst_common htr hWfLe.1 hWfLe.2 hadd hnd htrTy
      ⟨u, hhasTy.mono_env hWfLe.2⟩
      (by simp [VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
    exact ⟨_, hAx, hTr', hWfLe.1, hWfLe.2⟩

/-- Pure soundness of `lkEnvAddDefnPure` (`dv.safety = .safeDef`, `check = true`) against
`Spec/TrEnv.lean` (`AddDefn`, `TrEnv'`, `AddLkDecl.preserves_wf_safe`). -/
theorem lkEnvAddDefnPure_safe_sound {tc : LkTcOracle} (htc : LkTcOracleSound tc)
    {lkenv lkenv' : LkEnv} {env : VEnv} {dv : LkDefinitionVal}
    (htr : TrEnv' lkenv env) (hsafe : dv.safety = .safeDef)
    (hFresh : env.constants (lkNameToVName dv.toConstantVal.name) = none)
    (hok : lkEnvAddDefnPure tc lkenv dv true = .ok lkenv') :
    ∃ env' : VEnv, AddDefn lkenv env dv lkenv' env' ∧ TrEnv' lkenv' env' ∧
      env'.WF ∧ env.LE env' := by
  unfold lkEnvAddDefnPure at hok; simp only [hsafe, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hok
  by_cases he : lkCheckCValPure tc lkenv dv.toConstantVal .safeDef ≠ 0; · simp [he] at hok
  have he0 : lkCheckCValPure tc lkenv dv.toConstantVal .safeDef = 0 := Classical.not_not.mp he
  rw [ite_eq_right he] at hok
  by_cases hb : lkCheckValPure tc lkenv dv.toConstantVal dv.value .safeDef ≠ 0; · simp [hb] at hok
  have hb0 : lkCheckValPure tc lkenv dv.toConstantVal dv.value .safeDef = 0 :=
    Classical.not_not.mp hb
  rw [ite_eq_right hb] at hok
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
    have hTr' := trEnv'_addConst_common htr hWfLe.1 hWfLe.2 hadd hnd htrTy
      ⟨u, hhasTy.mono_env hWfLe.2⟩
      (by simp [env', VEnv.addDefEq, VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun dv0 hci _ => by
        cases hci
        refine ⟨val', trExprS_mono_env hWfLe.2 hpres htrV, ?_⟩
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
        rwa [hCId, VExpr.instL_id hwfV.1, VExpr.instL_id hwfTy.1] at hEx)
    exact ⟨env', hDef, hTr', hWfLe.1, hWfLe.2⟩

/-- Pure soundness of `lkEnvAddThmPure` (`check = true`) against `Spec/TrEnv.lean` (`AddThm`,
`TrEnv'`, `AddLkDecl.preserves_wf_safe`). -/
theorem lkEnvAddThmPure_sound {tc : LkTcOracle} (htc : LkTcOracleSound tc)
    {lkenv lkenv' : LkEnv} {env : VEnv} {tv : LkTheoremVal}
    (htr : TrEnv' lkenv env)
    (hFresh : env.constants (lkNameToVName tv.toConstantVal.name) = none)
    (hok : lkEnvAddThmPure tc lkenv tv true = .ok lkenv') :
    ∃ env' : VEnv, AddThm lkenv env tv lkenv' env' ∧ TrEnv' lkenv' env' ∧
      env'.WF ∧ env.LE env' := by
  unfold lkEnvAddThmPure at hok; simp only [↓reduceIte] at hok
  by_cases he : lkCheckCValPure tc lkenv tv.toConstantVal .safeDef ≠ 0; · simp [he] at hok
  have he0 : lkCheckCValPure tc lkenv tv.toConstantVal .safeDef = 0 := Classical.not_not.mp he
  rw [ite_eq_right he] at hok
  cases hp : tc.isProp lkenv tv.toConstantVal.type; · simp [hp] at hok
  simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hb : lkCheckValPure tc lkenv tv.toConstantVal tv.value .safeDef ≠ 0; · simp [hb] at hok
  have hb0 : lkCheckValPure tc lkenv tv.toConstantVal tv.value .safeDef = 0 :=
    Classical.not_not.mp hb
  rw [ite_eq_right hb] at hok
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
    have hTr' := trEnv'_addConst_common htr hWfLe.1 hWfLe.2 hadd hnd htrTy
      ⟨.zero, hPropTy.mono_env hWfLe.2⟩
      (by simp [VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
    exact ⟨_, hThm, hTr', hWfLe.1, hWfLe.2⟩

/-- Pure soundness of `lkEnvAddOpaquePure` (`ov.isUnsafe = false`, `check = true`) against
`Spec/TrEnv.lean` (`AddOpaque`, `TrEnv'`, `AddLkDecl.preserves_wf_safe`). -/
theorem lkEnvAddOpaquePure_sound {tc : LkTcOracle} (htc : LkTcOracleSound tc)
    {lkenv lkenv' : LkEnv} {env : VEnv} {ov : LkOpaqueVal}
    (htr : TrEnv' lkenv env) (hsafe : ov.isUnsafe = false)
    (hFresh : env.constants (lkNameToVName ov.toConstantVal.name) = none)
    (hok : lkEnvAddOpaquePure tc lkenv ov true = .ok lkenv') :
    ∃ env' : VEnv, AddOpaque lkenv env ov lkenv' env' ∧ TrEnv' lkenv' env' ∧
      env'.WF ∧ env.LE env' := by
  unfold lkEnvAddOpaquePure at hok; simp only [↓reduceIte] at hok
  by_cases he : lkCheckCValPure tc lkenv ov.toConstantVal .safeDef ≠ 0; · simp [he] at hok
  have he0 : lkCheckCValPure tc lkenv ov.toConstantVal .safeDef = 0 := Classical.not_not.mp he
  rw [ite_eq_right he] at hok
  by_cases hb : lkCheckValPure tc lkenv ov.toConstantVal ov.value .safeDef ≠ 0; · simp [hb] at hok
  have hb0 : lkCheckValPure tc lkenv ov.toConstantVal ov.value .safeDef = 0 :=
    Classical.not_not.mp hb
  rw [ite_eq_right hb] at hok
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
    have hTr' := trEnv'_addConst_common htr hWfLe.1 hWfLe.2 hadd hnd htrTy
      ⟨u, hhasTy.mono_env hWfLe.2⟩
      (by simp [VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
    exact ⟨_, hOp, hTr', hWfLe.1, hWfLe.2⟩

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
    else ∃ (hdr : LeanObjHdr) (d : BitVec 64) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr e hdr ⋆
       cell64 (e + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m ∧
      Q (if lkDataHasExprMVar d || lkDataHasLevelMVar d then 4#32
         else if lkDataHasFVar d then 5#32 else 0#32, ()) m

@[expose] def lkCheckNoLooseBVarsSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    if e = 0#64 ∨ isTaggedScalar e = true then Q (13#32, ()) m
    else ∃ (hdr : LeanObjHdr) (d : BitVec 64) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr e hdr ⋆
       cell64 (e + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m ∧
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

theorem lk_check_no_mvar_no_fvar_wp (Γ : Env)
    (hMv : Γ.Has "lk_expr_has_mvar" lkExprHasMVarSpec)
    (hFv : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec) :
    ∀ xs m Q X, lkCheckNoMVarNoFVarSpec xs m Q X →
      Func.wp Γ lk_check_no_mvar_no_fvar.body xs m Q X := by
  dsimp [lk_check_no_mvar_no_fvar]; rintro ⟨e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_check_no_mvar_no_fvar_body; dsimp only [lkCheckNoMVarNoFVarSpec] at h
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb] at h; rcases hb with rfl | hsc
    · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne e).mp hsc
      by_cases he0 : e = 0#64; · subst he0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have he0 : e ≠ 0#64 := fun hx => hb (Or.inl hx)
  have hand0 := (isTaggedScalar_false_iff_and1_eq e).mp
    (Bool.eq_false_iff.mpr fun hx => hb (Or.inr hx))
  rcases h with ⟨hdr, d, R, hm, hQ⟩
  sym => fsteps; ftactic =>
  apply wp_call_of_spec; apply hMv; dsimp only [vals, Arg.val, lkExprHasMVarSpec, lkExprDataSpec]
  refine ⟨hdr, d, R, hm, ?_⟩
  cases hmv : (lkDataHasExprMVar d || lkDataHasLevelMVar d)
  · simp only [hmv, Bool.false_eq_true, ↓reduceIte] at hQ ⊢; sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hFv; dsimp only [vals, Arg.val, lkExprHasFVarSpec, lkExprDataSpec]
    refine ⟨hdr, d, R, hm, ?_⟩
    cases hfv : lkDataHasFVar d
    · simp only [hfv, Bool.false_eq_true, ↓reduceIte] at hQ ⊢; sym => fsteps
    · simp only [hfv, ↓reduceIte] at hQ ⊢
      have h10 : (1#32 : BitVec 32) ≠ 0#32 := by decide
      sym => fsteps
  · simp only [hmv, ↓reduceIte] at hQ ⊢
    have h10 : (1#32 : BitVec 32) ≠ 0#32 := by decide
    sym => fsteps

theorem lk_check_no_loose_bvars_wp (Γ : Env)
    (hLb : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec) :
    ∀ xs m Q X, lkCheckNoLooseBVarsSpec xs m Q X →
      Func.wp Γ lk_check_no_loose_bvars.body xs m Q X := by
  dsimp [lk_check_no_loose_bvars]; rintro ⟨e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_check_no_loose_bvars_body; dsimp only [lkCheckNoLooseBVarsSpec] at h
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb] at h; rcases hb with rfl | hsc
    · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne e).mp hsc
      by_cases he0 : e = 0#64; · subst he0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have he0 : e ≠ 0#64 := fun hx => hb (Or.inl hx)
  have hand0 := (isTaggedScalar_false_iff_and1_eq e).mp
    (Bool.eq_false_iff.mpr fun hx => hb (Or.inr hx))
  rcases h with ⟨hdr, d, R, hm, hQ⟩
  sym => fsteps; ftactic =>
  apply wp_call_of_spec; apply hLb
  dsimp only [vals, Arg.val, lkExprHasLooseBVarsSpec, lkExprDataSpec]
  refine ⟨hdr, d, R, hm, ?_⟩
  by_cases hlb : lkDataLooseBVarRange d ≠ 0
  · rw [ite_eq_left hlb] at hQ ⊢; sym => fsteps
  · rw [ite_eq_right hlb] at hQ ⊢; sym => fsteps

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
  obtain ⟨hED, hChk⟩ := sat_split hOwn
  obtain ⟨hEnv, hDeps⟩ := sat_split hED
  obtain ⟨h0, _⟩ := sat_split hEnv
  obtain ⟨h1, hTbl⟩ := sat_split h0
  obtain ⟨h2, _⟩ := sat_split h1
  obtain ⟨h3, hDecl⟩ := sat_split h2
  obtain ⟨_, hRt⟩ := sat_split h3
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := has_mem hRt (by ad_mem lkEnvRuntimeSpecs)
  have hEDat : Γ.Has "lk_expr_data" lkExprDataSpec := has_mem hRt (by ad_mem lkEnvRuntimeSpecs)
  have hNeq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec :=
    has_mem hRt (by ad_mem lkEnvRuntimeSpecs)
  have hCvNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0) :=
    has_mem hDecl (by ad_mem lkEnvDeclFullSpecs)
  have hCont : Γ.Has "lk_env_contains" lkEnvContainsSpec :=
    has_mem hTbl (by ad_mem lkEnvTableFullSpecs)
  have hErase : Γ.Has "lk_env_erase" lkEnvEraseSpec :=
    has_mem hTbl (by ad_mem lkEnvTableFullSpecs)
  have hHead : Γ.Has "lk_list_head" lkListHeadSpec :=
    has_mem hDeps (by ad_mem lkAddDeclCoreDepsSpecs)
  have hTail : Γ.Has "lk_list_tail" lkListTailSpec :=
    has_mem hDeps (by ad_mem lkAddDeclCoreDepsSpecs)
  have hFv : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec :=
    has_mem hDeps (by ad_mem lkAddDeclCoreDepsSpecs)
  have hMv : Γ.Has "lk_expr_has_mvar" lkExprHasMVarSpec :=
    has_mem hDeps (by ad_mem lkAddDeclCoreDepsSpecs)
  have hLb : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec :=
    has_mem hDeps (by ad_mem lkAddDeclCoreDepsSpecs)
  have hDepsImpl : TableImpl Γ lkAddDeclCoreDeps_fns lkAddDeclCoreDepsSpecs := by
    simp only [TableImpl, lkAddDeclCoreDeps_fns, lkAddDeclCoreDepsSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_list_head_wp Γ hGet⟩, ⟨⟨rfl, rfl, rfl⟩, lk_list_tail_wp Γ hGet⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_fvar_wp Γ hEDat⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_mvar_wp Γ hEDat⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_loose_bvars_wp Γ hEDat⟩, trivial⟩
  have hChkImpl : TableImpl Γ lkAddDeclChecks_fns lkAddDeclChecksOwnSpecs := by
    simp only [TableImpl, lkAddDeclChecks_fns, lkAddDeclChecksOwnSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_check_name_wp Γ hCont⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_check_dup_univ_params_wp Γ hHead hTail hNeq⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_check_no_mvar_no_fvar_wp Γ hMv hFv⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_check_no_loose_bvars_wp Γ hLb⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_name_list_eq_wp Γ hHead hTail hNeq⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_env_rollback_mutual_wp Γ hHead hTail hGet hCvNm hErase⟩, trivial⟩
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

/-- Closed `246`-function whole-module `ModuleOk` proof for `lkAddDeclChecksCertMod`. -/
theorem lkAddDeclChecksCertMod_moduleOk :
    ModuleOk lkAddDeclChecksCertEnv lkAddDeclChecksCertMod :=
  ModuleOk.ofCanonicalTrie lkAddDeclChecksCertMod_checkAcyclicTrie lkAddDeclChecksCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkAddDeclChecksCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkAddDeclChecksCert Γ (Env.Sat.nil Γ) hOwn)

/-- Closed `QbeUnit` for the `246`-function certified declaration-validation module. -/
@[expose] def lkAddDeclChecksCertUnit : QbeUnit :=
  ⟨lkAddDeclChecksCertMod, lkAddDeclChecksCertEnv, lkAddDeclChecksCertMod_moduleOk⟩

/-! ## 3. Spatial `LkAddDeclTcOps` (`56` B) & `Func.wpRoInd` Proofs (`8/8` `lkAddDeclCore_fns`) -/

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

/-- CPS contract for `lk_check_constant_val` over open-world `Ψ : CodeSpecEnv`. -/
@[expose] def lkCheckConstantValSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, pool, env, cval, safety, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true ∨ ops = 0#64 then
      Q (13#32, ()) m
    else
      ∃ (chkFn esFn : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 ops chkFn ⋆ cell64 (ops + 8#64) esFn ⋆ R0) m ∧
        if chkFn = 0#64 ∨ esFn = 0#64 then Q (13#32, ()) m
        else lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) =>
        lkCps (lkFieldGetSpec 1) (cval, ()) (fun (lps, ()) =>
        lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
        lkCps lkCheckNameSpec (pool, env, nm, ()) (fun (e1, ()) m1 =>
        if e1 ≠ 0#32 then Q (e1, ()) m1
        else lkCps lkCheckDupUnivParamsSpec (pool, lps, ()) (fun (e2, ()) m2 =>
        if e2 ≠ 0#32 then Q (e2, ()) m2
        else lkCps lkCheckNoMVarNoFVarSpec (ty, ()) (fun (e3, ()) m3 =>
        if e3 ≠ 0#32 then Q (e3, ()) m3
        else lkCps lkCheckNoLooseBVarsSpec (ty, ()) (fun (e4, ()) m4 =>
        if e4 ≠ 0#32 then Q (e4, ()) m4
        else ∃ (tcCtx : BitVec 64) (oldErr : BitVec 32) (R1 : Mem 64 → Prop),
          (cell64 (ops + 40#64) tcCtx ⋆ cell (t := i32) (ops + 48#64) oldErr ⋆ R1) m4 ∧
          ∀ m4w, (cell64 (ops + 40#64) tcCtx ⋆ cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) m4w →
            Ψ chkFn [i64, i64, i32, i64, i64, i64] [i64]
              (tcCtx, env, safety, ty, lps, ops + 48#64, ()) m4w
              (fun (sortE, ()) m5 =>
                ∃ (err1 : BitVec 32) (R2 : Mem 64 → Prop),
                  (cell (t := i32) (ops + 48#64) err1 ⋆ R2) m5 ∧
                  if err1 ≠ 0#32 ∨ sortE = 0#64 then
                    let ret := if err1 ≠ 0#32 then err1 else 13#32
                    if sortE ≠ 0#64 then
                      lkCps lkDecCoreSpec (rt, sortE, ()) (fun _ m6 => Q (ret, ()) m6) m5
                    else Q (ret, ()) m5
                  else ∃ (tcCtx2 : BitVec 64) (R3 : Mem 64 → Prop),
                    (cell64 (ops + 40#64) tcCtx2 ⋆ cell (t := i32) (ops + 48#64) err1 ⋆ R3) m5 ∧
                    ∀ m5w,
                      (cell64 (ops + 40#64) tcCtx2 ⋆ cell (t := i32) (ops + 48#64) 0#32 ⋆ R3) m5w →
                      Ψ esFn [i64, i64, i32, i64, i64, i64] [i64]
                        (tcCtx2, env, safety, sortE, ty, ops + 48#64, ()) m5w
                        (fun (ens, ()) m6 =>
                          lkCps lkDecCoreSpec (rt, sortE, ()) (fun _ m7 =>
                            ∃ (err2 : BitVec 32) (R4 : Mem 64 → Prop),
                              (cell (t := i32) (ops + 48#64) err2 ⋆ R4) m7 ∧
                              if err2 ≠ 0#32 ∨ ens = 0#64 then
                                let ret2 := if err2 ≠ 0#32 then err2 else 7#32
                                if ens ≠ 0#64 then
                                  lkCps lkDecCoreSpec (rt, ens, ()) (fun _ m8 => Q (ret2, ()) m8) m7
                                else Q (ret2, ()) m7
                              else lkCps lkDecCoreSpec (rt, ens, ())
                                (fun _ m8 => Q (0#32, ()) m8) m7) m6) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)) m3) m2) m1)))) m

/-- CPS contract for `lk_check_val_has_type` over open-world `Ψ : CodeSpecEnv`. -/
@[expose] def lkCheckValHasTypeSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, env, cval, val, safety, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ ops = 0#64 then Q (13#32, ()) m
    else
      ∃ (chkFn deqFn : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 ops chkFn ⋆ cell64 (ops + 24#64) deqFn ⋆ R0) m ∧
        if chkFn = 0#64 ∨ deqFn = 0#64 then Q (13#32, ()) m
        else lkCps lkCheckNoMVarNoFVarSpec (val, ()) (fun (e1, ()) m1 =>
        if e1 ≠ 0#32 then Q (e1, ()) m1
        else lkCps lkCheckNoLooseBVarsSpec (val, ()) (fun (e2, ()) m2 =>
        if e2 ≠ 0#32 then Q (e2, ()) m2
        else lkCps (lkFieldGetSpec 1) (cval, ()) (fun (lps, ()) =>
        lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) m3 =>
          ∃ (tcCtx : BitVec 64) (oldErr : BitVec 32) (R1 : Mem 64 → Prop),
            (cell64 (ops + 40#64) tcCtx ⋆ cell (t := i32) (ops + 48#64) oldErr ⋆ R1) m3 ∧
            ∀ m3w, (cell64 (ops + 40#64) tcCtx ⋆ cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) m3w →
              Ψ chkFn [i64, i64, i32, i64, i64, i64] [i64]
                (tcCtx, env, safety, val, lps, ops + 48#64, ()) m3w
                (fun (valTy, ()) m4 =>
                  ∃ (err1 : BitVec 32) (R2 : Mem 64 → Prop),
                    (cell (t := i32) (ops + 48#64) err1 ⋆ R2) m4 ∧
                    if err1 ≠ 0#32 ∨ valTy = 0#64 then
                      let ret := if err1 ≠ 0#32 then err1 else 13#32
                      if valTy ≠ 0#64 then
                        lkCps lkDecCoreSpec (rt, valTy, ()) (fun _ m5 => Q (ret, ()) m5) m4
                      else Q (ret, ()) m4
                    else ∃ (tcCtx2 : BitVec 64) (R3 : Mem 64 → Prop),
                      (cell64 (ops + 40#64) tcCtx2 ⋆ cell (t := i32) (ops + 48#64) err1 ⋆ R3) m4 ∧
                      ∀ m4w,
                        (cell64 (ops + 40#64) tcCtx2 ⋆
                         cell (t := i32) (ops + 48#64) 0#32 ⋆ R3) m4w →
                        Ψ deqFn [i64, i64, i32, i64, i64, i64] [i32]
                          (tcCtx2, env, safety, valTy, ty, ops + 48#64, ()) m4w
                          (fun (deq, ()) m5 =>
                            lkCps lkDecCoreSpec (rt, valTy, ()) (fun _ m6 =>
                              ∃ (err2 : BitVec 32) (R4 : Mem 64 → Prop),
                                (cell (t := i32) (ops + 48#64) err2 ⋆ R4) m6 ∧
                                Q (if err2 ≠ 0#32 then err2
                                   else if deq = 0#32 then 3#32 else 0#32, ()) m6) m5)
                          (fun _ _ _ _ => False)) (fun _ _ _ _ => False))) m2) m1) m

/-- CPS contract for `lk_env_add_axiom`. -/
@[expose] def lkEnvAddAxiomSpec (Ψ : CodeSpecEnv) (S_add : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then Q (13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 0#32 then Q (13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let addStep := fun m' =>
        lkCps S_add (rt, pool, env, decl, ()) (fun (rc, ()) m'' =>
          Q (lkQuotErrOfEnvRc rc, ()) m'') m'
      if check ≠ 0#32 then
        lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
        lkCps (lkScalarU8GetSpec 8) (v, ()) (fun (iu, ()) =>
        lkCps (lkCheckConstantValSpec Ψ)
          (rt, pool, env, cval, if iu ≠ 0#32 then 0#32 else 1#32, ops, ()) (fun (err, ()) m3 =>
            if err ≠ 0#32 then Q (err, ()) m3 else addStep m3))) m2
      else addStep m2) m1) m

/-- CPS contract for `lk_env_add_defn` (2-stage pre-add + rollback for `unsafe`, 1-stage `safe`). -/
@[expose] def lkEnvAddDefnSpec (Ψ : CodeSpecEnv) (S_add : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then Q (13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 1#32 then Q (13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) =>
    lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
    lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
    lkCps (lkScalarU8GetSpec 32) (v, ()) (fun (safety, ()) m2 =>
      if safety = 0#32 then
        let postHdr := fun m3 =>
          lkCps S_add (rt, pool, env, decl, ()) (fun (rc, ()) m4 =>
            if rc ≠ 0#32 then Q (lkQuotErrOfEnvRc rc, ()) m4
            else if check ≠ 0#32 then
              lkCps (lkCheckValHasTypeSpec Ψ) (rt, env, cval, val, 0#32, ops, ())
                (fun (berr, ()) m5 =>
                  if berr ≠ 0#32 then
                    lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) =>
                    lkCps lkEnvEraseSpec (rt, pool, env, nm, ()) (fun _ m6 => Q (berr, ()) m6)) m5
                  else Q (0#32, ()) m5) m4
            else Q (0#32, ()) m4) m3
        if check ≠ 0#32 then
          lkCps (lkCheckConstantValSpec Ψ) (rt, pool, env, cval, 0#32, ops, ()) (fun (e, ()) m3 =>
            if e ≠ 0#32 then Q (e, ()) m3 else postHdr m3) m2
        else postHdr m2
      else
        let addStep := fun m3 =>
          lkCps S_add (rt, pool, env, decl, ()) (fun (rc, ()) m4 =>
            Q (lkQuotErrOfEnvRc rc, ()) m4) m3
        if check ≠ 0#32 then
          lkCps (lkCheckConstantValSpec Ψ) (rt, pool, env, cval, 1#32, ops, ()) (fun (e, ()) m3 =>
            if e ≠ 0#32 then Q (e, ()) m3
            else lkCps (lkCheckValHasTypeSpec Ψ) (rt, env, cval, val, 1#32, ops, ())
              (fun (b, ()) m4 => if b ≠ 0#32 then Q (b, ()) m4 else addStep m4) m3) m2
        else addStep m2)))) m1) m

/-- CPS contract for `lk_env_add_thm` (enforcing `is_prop_fn` -> `LK_ERR_THM_TYPE_IS_NOT_PROP`). -/
@[expose] def lkEnvAddThmSpec (Ψ : CodeSpecEnv) (S_add : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then Q (13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 2#32 then Q (13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let addStep := fun m' =>
        lkCps S_add (rt, pool, env, decl, ()) (fun (rc, ()) m'' =>
          Q (lkQuotErrOfEnvRc rc, ()) m'') m'
      if check ≠ 0#32 then
        if ops = 0#64 then Q (13#32, ()) m2
        else ∃ (propFn : BitVec 64) (Rp : Mem 64 → Prop),
          (cell64 (ops + 16#64) propFn ⋆ Rp) m2 ∧
          if propFn = 0#64 then Q (13#32, ()) m2
          else lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
          lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
          lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
          lkCps (lkCheckConstantValSpec Ψ) (rt, pool, env, cval, 1#32, ops, ()) (fun (e, ()) m3 =>
            if e ≠ 0#32 then Q (e, ()) m3
            else ∃ (tcCtx : BitVec 64) (oldErr : BitVec 32) (R1 : Mem 64 → Prop),
              (cell64 (ops + 40#64) tcCtx ⋆ cell (t := i32) (ops + 48#64) oldErr ⋆ R1) m3 ∧
              ∀ m3w, (cell64 (ops + 40#64) tcCtx ⋆ cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) m3w →
                Ψ propFn [i64, i64, i32, i64, i64] [i32]
                  (tcCtx, env, 1#32, ty, ops + 48#64, ()) m3w
                  (fun (isP, ()) m4 =>
                    ∃ (err1 : BitVec 32) (R2 : Mem 64 → Prop),
                      (cell (t := i32) (ops + 48#64) err1 ⋆ R2) m4 ∧
                      if err1 ≠ 0#32 then Q (err1, ()) m4
                      else if isP = 0#32 then Q (12#32, ()) m4
                      else lkCps (lkCheckValHasTypeSpec Ψ) (rt, env, cval, val, 1#32, ops, ())
                        (fun (b, ()) m5 => if b ≠ 0#32 then Q (b, ()) m5 else addStep m5) m4)
                  (fun _ _ _ _ => False))))) m2
      else addStep m2) m1) m

/-- CPS contract for `lk_env_add_opaque`. -/
@[expose] def lkEnvAddOpaqueSpec (Ψ : CodeSpecEnv) (S_add : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then Q (13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 3#32 then Q (13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let addStep := fun m' =>
        lkCps S_add (rt, pool, env, decl, ()) (fun (rc, ()) m'' =>
          Q (lkQuotErrOfEnvRc rc, ()) m'') m'
      if check ≠ 0#32 then
        lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
        lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
        lkCps (lkCheckConstantValSpec Ψ) (rt, pool, env, cval, 1#32, ops, ()) (fun (e, ()) m3 =>
          if e ≠ 0#32 then Q (e, ()) m3
          else lkCps (lkCheckValHasTypeSpec Ψ) (rt, env, cval, val, 1#32, ops, ())
            (fun (b, ()) m4 => if b ≠ 0#32 then Q (b, ()) m4 else addStep m4) m3))) m2
      else addStep m2) m1) m

/-- Inner intra-block duplicate-name scan loop spec for `lk_env_add_mutual`. -/
@[expose] def lkMutualDupSeg (pool cur vnm : BitVec 64) :
    Nat → BitVec 64 → Mem 64 → Post [i32] → (Mem 64 → Prop) → Prop
  | 0, prev, m, _, K => prev = cur ∧ K m
  | n + 1, prev, m, Q, K =>
    prev ≠ cur ∧
    lkCps lkListHeadSpec (prev, ()) (fun (pv, ()) =>
    lkCps lkCtorGetSpec (pv, 0#32, ()) (fun (pcv, ()) =>
    lkCps (lkFieldGetSpec 0) (pcv, ()) (fun (pnm, ()) m1 =>
      if pnm = vnm then Q (13#32, ()) m1
      else lkCps Env.ProofsUpstreamBase.lkNameEqSpec (pool, pnm, vnm, ()) (fun (eq, ()) m2 =>
        if eq ≠ 0#32 then Q (13#32, ()) m2
        else lkCps lkListTailSpec (prev, ()) (fun (nxt, ()) m3 =>
          lkMutualDupSeg pool cur vnm n nxt m3 Q K) m2) m1))) m

/-- Header validation loop spec for `lk_env_add_mutual`. -/
@[expose] def lkMutualHdrSeg (S_chkCv : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool env vs lparams ops : BitVec 64)
    (safety : BitVec 32) : Nat → BitVec 64 → Mem 64 → Post [i32] → (Mem 64 → Prop) → Prop
  | 0, cur, m, _, K => isTaggedScalar cur = true ∧ K m
  | n + 1, cur, m, Q, K =>
    isTaggedScalar cur = false ∧
    lkCps lkListHeadSpec (cur, ()) (fun (v, ()) =>
    lkCps (lkScalarU8GetSpec 32) (v, ()) (fun (vsaf, ()) m1 =>
      if vsaf ≠ safety then Q (13#32, ()) m1
      else lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
      lkCps (lkFieldGetSpec 1) (cval, ()) (fun (vlps, ()) =>
      lkCps lkNameListEqSpec (pool, vlps, lparams, ()) (fun (leq, ()) m2 =>
        if leq = 0#32 then Q (13#32, ()) m2
        else lkCps (lkFieldGetSpec 0) (cval, ()) (fun (vnm, ()) m3 =>
          ∃ d : Nat, lkMutualDupSeg pool cur vnm d vs m3 Q fun m4 =>
            lkCps S_chkCv (rt, pool, env, cval, safety, ops, ()) (fun (herr, ()) m5 =>
              if herr ≠ 0#32 then Q (herr, ()) m5
              else lkCps lkListTailSpec (cur, ()) (fun (nxt, ()) m6 =>
                lkMutualHdrSeg S_chkCv rt pool env vs lparams ops safety n nxt m6 Q K) m5) m4)
          m2))) m1)) m

/-- Provisional insertion loop spec (with exact `lk_env_rollback_mutual` on OOM/error). -/
@[expose] def lkMutualAddSeg (S_add : Spec [i64, i64, i64, i64] [i32])
    (rt pool env vs : BitVec 64) : Nat → BitVec 64 → Mem 64 → Post [i32] → (Mem 64 → Prop) → Prop
  | 0, cur, m, _, K => isTaggedScalar cur = true ∧ K m
  | n + 1, cur, m, Q, K =>
    isTaggedScalar cur = false ∧
    lkCps lkListHeadSpec (cur, ()) (fun (v, ()) =>
    lkCps lkIncSpec (v, ()) (fun () =>
    lkCps (lkWrap1Spec 1) (rt, v, ()) (fun (ci, ()) m1 =>
      if ci = 0#64 then
        lkCps lkEnvRollbackMutualSpec (rt, pool, env, vs, cur, ())
          (fun () m2 => Q (15#32, ()) m2) m1
      else lkCps S_add (rt, pool, env, ci, ()) (fun (rc, ()) =>
      lkCps lkDecCoreSpec (rt, ci, ()) (fun _ m2 =>
        if rc ≠ 0#32 then
          lkCps lkEnvRollbackMutualSpec (rt, pool, env, vs, cur, ())
            (fun () m3 => Q (lkQuotErrOfEnvRc rc, ()) m3) m2
        else lkCps lkListTailSpec (cur, ()) (fun (nxt, ()) m3 =>
          lkMutualAddSeg S_add rt pool env vs n nxt m3 Q K) m2)) m1))) m

/-- Body-check loop spec (with full `lk_env_rollback_mutual(..., LK_LIST_NIL)` on error). -/
@[expose] def lkMutualBodySeg (S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool env vs ops : BitVec 64)
    (safety : BitVec 32) : Nat → BitVec 64 → Mem 64 → Post [i32] → Prop
  | 0, cur, m, Q => isTaggedScalar cur = true ∧ Q (0#32, ()) m
  | n + 1, cur, m, Q =>
    isTaggedScalar cur = false ∧
    lkCps lkListHeadSpec (cur, ()) (fun (v, ()) =>
    lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
    lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
    lkCps S_chkVal (rt, env, cval, val, safety, ops, ()) (fun (berr, ()) m1 =>
      if berr ≠ 0#32 then
        lkCps lkEnvRollbackMutualSpec (rt, pool, env, vs, 1#64, ())
          (fun () m2 => Q (berr, ()) m2) m1
      else lkCps lkListTailSpec (cur, ()) (fun (nxt, ()) m2 =>
        lkMutualBodySeg S_chkVal rt pool env vs ops safety n nxt m2 Q) m1)))) m

/-- Modular CPS contract for `lk_env_add_mutual` (parametric over `S_chkCv`, `S_chkVal`). -/
@[expose] def lkEnvAddMutualSpec (S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (S_add : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then Q (13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 5#32 then Q (13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (vs, ()) m2 =>
    if vs = 0#64 ∨ isTaggedScalar vs = true then Q (13#32, ()) m2
    else lkCps lkListHeadSpec (vs, ()) (fun (first, ()) =>
    lkCps (lkScalarU8GetSpec 32) (first, ()) (fun (safety, ()) m3 =>
    if safety = 1#32 then Q (13#32, ()) m3
    else lkCps lkCtorGetSpec (first, 0#32, ()) (fun (fcv, ()) =>
    lkCps (lkFieldGetSpec 1) (fcv, ()) (fun (lparams, ()) m4 =>
      let addAndBody := fun m5 =>
        ∃ na : Nat, lkMutualAddSeg S_add rt pool env vs na vs m5 Q fun m6 =>
          if check ≠ 0#32 then
            ∃ nb : Nat, lkMutualBodySeg S_chkVal rt pool env vs ops safety nb vs m6 Q
          else Q (0#32, ()) m6
      if check ≠ 0#32 then
        ∃ nh : Nat, lkMutualHdrSeg S_chkCv rt pool env vs lparams ops safety nh vs m4 Q addAndBody
      else addAndBody m4)) m3)) m2) m1) m

/-- Post-`do_check` 7-tag dispatcher contract for `lk_env_add_decl`. -/
@[expose] def lkEnvAddDeclDispatchSpec (Ψ : CodeSpecEnv)
    (S_quot : Spec [i64, i64, i64] [i32])
    (S_ax S_def S_thm S_opq S_mut : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool env decl ops : BitVec 64) (doCheck : BitVec 32) (Q : Post [i32])
    (m1 : Mem 64) : Prop :=
  lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m2 =>
    if k = 4#32 then
      if decl ≠ 9#64 then Q (13#32, ()) m2
      else lkCps S_quot (rt, pool, env, ()) Q m2
    else if isTaggedScalar decl = true then Q (13#32, ()) m2
    else if k = 0#32 then lkCps S_ax (rt, pool, env, decl, doCheck, ops, ()) Q m2
    else if k = 1#32 then lkCps S_def (rt, pool, env, decl, doCheck, ops, ()) Q m2
    else if k = 2#32 then lkCps S_thm (rt, pool, env, decl, doCheck, ops, ()) Q m2
    else if k = 3#32 then lkCps S_opq (rt, pool, env, decl, doCheck, ops, ()) Q m2
    else if k = 5#32 then lkCps S_mut (rt, pool, env, decl, doCheck, ops, ()) Q m2
    else if k = 6#32 then
      if ops = 0#64 then Q (13#32, ()) m2
      else ∃ (indFn : BitVec 64) (Ri : Mem 64 → Prop),
        (cell64 (ops + 32#64) indFn ⋆ Ri) m2 ∧
        if indFn = 0#64 then Q (13#32, ()) m2
        else ∃ (tcCtx : BitVec 64) (oldErr : BitVec 32) (R1 : Mem 64 → Prop),
          (cell64 (ops + 40#64) tcCtx ⋆ cell (t := i32) (ops + 48#64) oldErr ⋆ R1) m2 ∧
          ∀ m2w, (cell64 (ops + 40#64) tcCtx ⋆ cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) m2w →
            Ψ indFn [i64, i64, i64, i64, i64, i64] [i32]
              (tcCtx, rt, pool, env, decl, ops + 48#64, ()) m2w
              (fun (rc, ()) m3 =>
                if rc ≠ 0#32 then Q (rc, ()) m3
                else ∃ (eb : BitVec 32) (R2 : Mem 64 → Prop),
                  (cell (t := i32) (ops + 48#64) eb ⋆ R2) m3 ∧ Q (eb, ()) m3)
              (fun _ _ _ _ => False)
    else Q (13#32, ()) m2) m1

/-- Top-level 7-tag dispatcher CPS contract for `lk_env_add_decl` (`environment.cpp:270-300`). -/
@[expose] def lkEnvAddDeclSpec (Ψ : CodeSpecEnv)
    (S_quot : Spec [i64, i64, i64] [i32])
    (S_ax S_def S_thm S_opq S_mut : Spec [i64, i64, i64, i64, i32, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 then Q (13#32, ()) m
    else if check ≠ 0#32 then
      lkCps lkEnvTrustLevelSpec (env, ()) (fun (tl, ()) m1 =>
        lkEnvAddDeclDispatchSpec Ψ S_quot S_ax S_def S_thm S_opq S_mut
          rt pool env decl ops (if tl.toNat ≤ 1024 then 1#32 else 0#32) Q m1) m
    else lkEnvAddDeclDispatchSpec Ψ S_quot S_ax S_def S_thm S_opq S_mut
      rt pool env decl ops 0#32 Q m

end

/-! ### `SpecMono` Helpers & `wpRoInd` Macros -/

private theorem lkCtorGetSpec_mono' : SpecMono lkCtorGetSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ himp => ⟨v, R, hm, himp _ _ hq⟩

private theorem lkListTailSpec_mono' : SpecMono lkListTailSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ himp => ⟨v, R, hm, himp _ _ hq⟩

private theorem lkScalarU8GetSpec_mono' (off : Nat) : SpecMono (lkScalarU8GetSpec off) :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ himp => ⟨v, R, hm, himp _ _ hq⟩

private theorem lkWrap1Spec_mono' (tag : Nat) : SpecMono (lkWrap1Spec tag) :=
  fun _ _ _ _ _ _ h himp => lkMkCtorSpecCore_mono h himp

private theorem lkNameEqSpec_mono' : SpecMono Env.ProofsUpstreamBase.lkNameEqSpec :=
  fun _ _ _ _ _ _ ⟨a, b, ha, hb, hq⟩ himp => ⟨a, b, ha, hb, himp _ _ hq⟩

private theorem lkNameListEqSpec_mono' : SpecMono lkNameListEqSpec :=
  fun _ _ _ _ _ _ ⟨a, b, ha, hb, hq⟩ himp => ⟨a, b, ha, hb, himp _ _ hq⟩

private theorem lkCheckNameSpec_mono' : SpecMono lkCheckNameSpec := by
  rintro ⟨p, e, n, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkCheckNameSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ n = 0#64; · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hb] at h ⊢; exact lkCps_mono lkEnvContainsSpec_mono h fun _ _ => himp _ _

private theorem lkCheckDupUnivParamsSpec_mono' : SpecMono lkCheckDupUnivParamsSpec := by
  rintro ⟨p, l, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkCheckDupUnivParamsSpec] at h ⊢
  by_cases h0 : l = 0#64; · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨xs, hxs, hq⟩; exact ⟨xs, hxs, himp _ _ hq⟩

private theorem lkCheckNoMVarNoFVarSpec_mono' : SpecMono lkCheckNoMVarNoFVarSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkCheckNoMVarNoFVarSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true; · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, d, R, hm, hq⟩; exact ⟨hdr, d, R, hm, himp _ _ hq⟩

private theorem lkCheckNoLooseBVarsSpec_mono' : SpecMono lkCheckNoLooseBVarsSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkCheckNoLooseBVarsSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true; · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, d, R, hm, hq⟩; exact ⟨hdr, d, R, hm, himp _ _ hq⟩

private theorem lkRollbackListSeg_mono {rt p e stop : BitVec 64} {n : Nat} {cur : BitVec 64}
    {m : Mem 64} {Q1 Q2 : Post []} (h : lkRollbackListSeg rt p e stop n cur m Q1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') : lkRollbackListSeg rt p e stop n cur m Q2 := by
  induction n generalizing cur m with
  | zero => exact ⟨h.1, himp _ _ h.2⟩
  | succ k ih =>
    rcases h with ⟨hne, hns, hbody⟩
    refine ⟨hne, hns, lkCps_mono lkListHeadSpec_mono hbody fun _ _ h1 =>
      lkCps_mono lkCtorGetSpec_mono' h1 fun _ _ h2 =>
      lkCps_mono (lkFieldGetSpec_mono 0) h2 fun _ _ h3 =>
      lkCps_mono lkEnvEraseSpec_mono h3 fun _ _ h4 =>
      lkCps_mono lkListTailSpec_mono' h4 fun _ _ h5 => ih h5⟩

private theorem lkEnvRollbackMutualSpec_mono' : SpecMono lkEnvRollbackMutualSpec :=
  fun _ _ _ _ _ _ ⟨n, hn⟩ himp => ⟨n, lkRollbackListSeg_mono hn himp⟩

private theorem lkEnvTrustLevelSpec_mono' : SpecMono lkEnvTrustLevelSpec := by
  rintro ⟨env, ⟨⟩⟩ m Q1 Q2 _ _ ⟨tl, up, R, hm, hbr⟩ himp; refine ⟨tl, up, R, hm, ?_⟩
  by_cases hu : up = 0#64; · rw [ite_eq_left hu] at hbr ⊢; exact himp _ _ hbr
  rw [ite_eq_right hu] at hbr ⊢; dsimp only [lkUpEnvTrustLevelSpec] at hbr ⊢
  by_cases hb : up = 0#64 ∨ isTaggedScalar up = true
  · rw [ite_eq_left hb] at hbr ⊢; exact himp _ _ hbr
  rw [ite_eq_right hb] at hbr ⊢; rcases hbr with ⟨hdr, R1, hm1, hbr2⟩; refine ⟨hdr, R1, hm1, ?_⟩
  by_cases hh : hdr = 0#64 ∨ isTaggedScalar hdr = true
  · rw [ite_eq_left hh] at hbr2 ⊢; exact himp _ _ hbr2
  rw [ite_eq_right hh] at hbr2 ⊢; rcases hbr2 with ⟨t, R2, hm2, hq⟩; exact ⟨t, R2, hm2, himp _ _ hq⟩

private theorem lkCheckConstantValSpec_mono' {Ψ : CodeSpecEnv}
    (hΨm : ∀ fn as bs xs m Q1 Q2, Ψ fn as bs xs m Q1 (fun _ _ _ _ => False) →
      (∀ r m', Q1 r m' → Q2 r m') → Ψ fn as bs xs m Q2 (fun _ _ _ _ => False)) :
    SpecMono (lkCheckConstantValSpec Ψ) := by
  rintro ⟨rt, pool, env, cval, safety, ops, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkCheckConstantValSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true ∨ ops = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨chkFn, esFn, R0, hm0, hbr⟩
  refine ⟨chkFn, esFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64; · rw [ite_eq_left hfn] at hbr ⊢; exact himp _ _ hbr
  rw [ite_eq_right hfn] at hbr ⊢
  refine lkCps_mono (lkFieldGetSpec_mono 0) hbr fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 2) h fun _ _ h =>
    lkCps_mono lkCheckNameSpec_mono' h ?_; rintro ⟨e1, ⟨⟩⟩ _ h
  by_cases he1 : e1 ≠ 0#32; · rw [ite_eq_left he1] at h ⊢; exact himp _ _ h
  rw [ite_eq_right he1] at h ⊢; refine lkCps_mono lkCheckDupUnivParamsSpec_mono' h ?_
  rintro ⟨e2, ⟨⟩⟩ _ h; by_cases he2 : e2 ≠ 0#32; · rw [ite_eq_left he2] at h ⊢; exact himp _ _ h
  rw [ite_eq_right he2] at h ⊢; refine lkCps_mono lkCheckNoMVarNoFVarSpec_mono' h ?_
  rintro ⟨e3, ⟨⟩⟩ _ h; by_cases he3 : e3 ≠ 0#32; · rw [ite_eq_left he3] at h ⊢; exact himp _ _ h
  rw [ite_eq_right he3] at h ⊢; refine lkCps_mono lkCheckNoLooseBVarsSpec_mono' h ?_
  rintro ⟨e4, ⟨⟩⟩ _ h; by_cases he4 : e4 ≠ 0#32; · rw [ite_eq_left he4] at h ⊢; exact himp _ _ h
  rw [ite_eq_right he4] at h ⊢; rcases h with ⟨tcCtx, oldE, R1, hm1, hk1⟩
  refine ⟨tcCtx, oldE, R1, hm1, fun m4w hm4w => hΨm _ _ _ _ _ _ _ (hk1 m4w hm4w) ?_⟩
  rintro ⟨sortE, ⟨⟩⟩ m5 ⟨err1, R2, hm2, hbr2⟩; refine ⟨err1, R2, hm2, ?_⟩
  by_cases hbad1 : err1 ≠ 0#32 ∨ sortE = 0#64
  · rw [ite_eq_left hbad1] at hbr2 ⊢; by_cases hs0 : sortE ≠ 0#64
    · rw [ite_eq_left hs0] at hbr2 ⊢; exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ _ => himp _ _
    · rw [ite_eq_right hs0] at hbr2 ⊢; exact himp _ _ hbr2
  rw [ite_eq_right hbad1] at hbr2 ⊢; rcases hbr2 with ⟨tcCtx2, R3, hm3, hk2⟩
  refine ⟨tcCtx2, R3, hm3, fun m5w hm5w => hΨm _ _ _ _ _ _ _ (hk2 m5w hm5w) ?_⟩
  rintro ⟨ens, ⟨⟩⟩ m6 h6; refine lkCps_mono lkDecCoreSpec_mono h6 ?_
  rintro _ m7 ⟨err2, R4, hm4, hbr3⟩
  refine ⟨err2, R4, hm4, ?_⟩; by_cases hbad2 : err2 ≠ 0#32 ∨ ens = 0#64
  · rw [ite_eq_left hbad2] at hbr3 ⊢; by_cases he0 : ens ≠ 0#64
    · rw [ite_eq_left he0] at hbr3 ⊢; exact lkCps_mono lkDecCoreSpec_mono hbr3 fun _ _ => himp _ _
    · rw [ite_eq_right he0] at hbr3 ⊢; exact himp _ _ hbr3
  rw [ite_eq_right hbad2] at hbr3 ⊢; exact lkCps_mono lkDecCoreSpec_mono hbr3 fun _ _ => himp _ _

private theorem lkCheckValHasTypeSpec_mono' {Ψ : CodeSpecEnv}
    (hΨm : ∀ fn as bs xs m Q1 Q2, Ψ fn as bs xs m Q1 (fun _ _ _ _ => False) →
      (∀ r m', Q1 r m' → Q2 r m') → Ψ fn as bs xs m Q2 (fun _ _ _ _ => False)) :
    SpecMono (lkCheckValHasTypeSpec Ψ) := by
  rintro ⟨rt, env, cval, val, safety, ops, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkCheckValHasTypeSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ ops = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨chkFn, deqFn, R0, hm0, hbr⟩
  refine ⟨chkFn, deqFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64; · rw [ite_eq_left hfn] at hbr ⊢; exact himp _ _ hbr
  rw [ite_eq_right hfn] at hbr ⊢; refine lkCps_mono lkCheckNoMVarNoFVarSpec_mono' hbr ?_
  rintro ⟨e1, ⟨⟩⟩ _ h; by_cases he1 : e1 ≠ 0#32; · rw [ite_eq_left he1] at h ⊢; exact himp _ _ h
  rw [ite_eq_right he1] at h ⊢; refine lkCps_mono lkCheckNoLooseBVarsSpec_mono' h ?_
  rintro ⟨e2, ⟨⟩⟩ _ h; by_cases he2 : e2 ≠ 0#32; · rw [ite_eq_left he2] at h ⊢; exact himp _ _ h
  rw [ite_eq_right he2] at h ⊢
  refine lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 2) h ?_; rintro ⟨ty, ⟨⟩⟩ m3 ⟨tcCtx, oldE, R1, hm1, hk1⟩
  refine ⟨tcCtx, oldE, R1, hm1, fun m3w hm3w => hΨm _ _ _ _ _ _ _ (hk1 m3w hm3w) ?_⟩
  rintro ⟨valTy, ⟨⟩⟩ m4 ⟨err1, R2, hm2, hbr2⟩; refine ⟨err1, R2, hm2, ?_⟩
  by_cases hbad1 : err1 ≠ 0#32 ∨ valTy = 0#64
  · rw [ite_eq_left hbad1] at hbr2 ⊢; by_cases hv0 : valTy ≠ 0#64
    · rw [ite_eq_left hv0] at hbr2 ⊢; exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ _ => himp _ _
    · rw [ite_eq_right hv0] at hbr2 ⊢; exact himp _ _ hbr2
  rw [ite_eq_right hbad1] at hbr2 ⊢; rcases hbr2 with ⟨tcCtx2, R3, hm3, hk2⟩
  refine ⟨tcCtx2, R3, hm3, fun m4w hm4w => hΨm _ _ _ _ _ _ _ (hk2 m4w hm4w) ?_⟩
  rintro ⟨deq, ⟨⟩⟩ m5 h5; refine lkCps_mono lkDecCoreSpec_mono h5 ?_
  rintro _ m6 ⟨err2, R4, hm4, hq⟩; exact ⟨err2, R4, hm4, himp _ _ hq⟩

local macro "rstep" h:ident hm:term:max hs:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $h $hm $hs ?_; clear $hs; rintro _ _ $hs))

local macro "rbind" h:ident hm:term:max hs:ident v:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $h $hm $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs;
             try dsimp only at $hs:ident))

local macro "ad_guard4" rt:ident env:ident decl:ident h:ident : tactic =>
  `(tactic|
    (revert $h; intro h
     by_cases hb : $rt = 0#64 ∨ $env = 0#64 ∨ $decl = 0#64 ∨ isTaggedScalar $decl = true
     · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl | rfl | hsc
       · sym => fsteps
       · by_cases h1 : $rt = 0#64; · subst h1; sym => fsteps
         sym => fsteps
       · by_cases h1 : $rt = 0#64; · subst h1; sym => fsteps
         by_cases h2 : $env = 0#64; · subst h2; sym => fsteps
         sym => fsteps
       · have hand := (isTaggedScalar_iff_and1_ne $decl).mp hsc
         by_cases h1 : $rt = 0#64; · subst h1; sym => fsteps
         by_cases h2 : $env = 0#64; · subst h2; sym => fsteps
         by_cases h3 : $decl = 0#64; · subst h3; sym => fsteps
         sym => fsteps
     rw [ite_eq_right hb] at h; revert h; intro $h:ident
     have hrt : $rt ≠ 0#64 := fun hx => hb (Or.inl hx)
     have henv : $env ≠ 0#64 := fun hx => hb (Or.inr (Or.inl hx))
     have hd0 : $decl ≠ 0#64 := fun hx => hb (Or.inr (Or.inr (Or.inl hx)))
     have hand0 := (isTaggedScalar_false_iff_and1_eq $decl).mp
       (Bool.eq_false_iff.mpr fun hx => hb (Or.inr (Or.inr (Or.inr hx))))))

public section

/-- FrameCalc `wpRoInd` proof for `lk_check_constant_val` (`environment.cpp:126-132`). -/
theorem lk_check_constant_val_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hChkNm : Γ.Has "lk_check_name" lkCheckNameSpec)
    (hDup : Γ.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec)
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec) :
    ∀ xs m Q X, lkCheckConstantValSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_check_constant_val.body xs m Q X := by
  dsimp [lk_check_constant_val]; rintro ⟨rt, pool, env, cval, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_check_constant_val_body; dsimp only [lkCheckConstantValSpec] at h
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true ∨ ops = 0#64
  · rw [ite_eq_left hb] at h
    rcases hb with rfl | rfl | rfl | hsc | rfl
    · sym => fsteps
    · by_cases h1 : rt = 0#64; · subst h1; sym => fsteps
      sym => fsteps
    · by_cases h1 : rt = 0#64; · subst h1; sym => fsteps
      by_cases h2 : env = 0#64; · subst h2; sym => fsteps
      sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne cval).mp hsc
      by_cases h1 : rt = 0#64; · subst h1; sym => fsteps
      by_cases h2 : env = 0#64; · subst h2; sym => fsteps
      by_cases h3 : cval = 0#64; · subst h3; sym => fsteps
      sym => fsteps
    · by_cases h1 : rt = 0#64; · subst h1; sym => fsteps
      by_cases h2 : env = 0#64; · subst h2; sym => fsteps
      by_cases h3 : cval = 0#64; · subst h3; sym => fsteps
      by_cases h4 : isTaggedScalar cval = true
      · have hand := (isTaggedScalar_iff_and1_ne cval).mp h4; sym => fsteps
      · have hand0 := (isTaggedScalar_false_iff_and1_eq cval).mp (Bool.eq_false_iff.mpr h4)
        sym => fsteps
  rw [ite_eq_right hb] at h
  have hrt : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  have henv : env ≠ 0#64 := fun hx => hb (Or.inr (Or.inl hx))
  have hc0 : cval ≠ 0#64 := fun hx => hb (Or.inr (Or.inr (Or.inl hx)))
  have hand0 := (isTaggedScalar_false_iff_and1_eq cval).mp
    (Bool.eq_false_iff.mpr fun hx => hb (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
  have hops : ops ≠ 0#64 := fun hx => hb (Or.inr (Or.inr (Or.inr (Or.inr hx))))
  rcases h with ⟨chkFn, esFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hef : esFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hb hfn R0 hm0
  rstep hNm (lkFieldGetSpec_mono 0) hbr; rstep hLps (lkFieldGetSpec_mono 1) hbr
  rstep hTy (lkFieldGetSpec_mono 2) hbr
  rbind hChkNm lkCheckNameSpec_mono' hbr e1
  by_cases he1 : e1 ≠ 0#32; · rw [ite_eq_left he1] at hbr; sym => fsteps
  rw [ite_eq_right he1] at hbr; have he10 : e1 = 0#32 := Classical.not_not.mp he1
  subst he10; sym => fsteps; ftactic =>
  rbind hDup lkCheckDupUnivParamsSpec_mono' hbr e2
  by_cases he2 : e2 ≠ 0#32; · rw [ite_eq_left he2] at hbr; sym => fsteps
  rw [ite_eq_right he2] at hbr; have he20 : e2 = 0#32 := Classical.not_not.mp he2
  subst he20; sym => fsteps; ftactic =>
  rbind hMv lkCheckNoMVarNoFVarSpec_mono' hbr e3
  by_cases he3 : e3 ≠ 0#32; · rw [ite_eq_left he3] at hbr; sym => fsteps
  rw [ite_eq_right he3] at hbr; have he30 : e3 = 0#32 := Classical.not_not.mp he3
  subst he30; sym => fsteps; ftactic =>
  rbind hLb lkCheckNoLooseBVarsSpec_mono' hbr e4
  by_cases he4 : e4 ≠ 0#32; · rw [ite_eq_left he4] at hbr; sym => fsteps
  rw [ite_eq_right he4] at hbr; have he40 : e4 = 0#32 := Classical.not_not.mp he4
  subst he40; rcases hbr with ⟨tcCtx, oldErr, R1, hm1, hk1⟩
  clear hNm hLps hTy hChkNm hDup hMv hLb he1 he2 he3 he4
  sym => fsteps; ftactic =>
  rename_i m4w hm4w
  refine wpRoInd_callInd (hk1 m4w (by framecalc using hm4w)) ?_
  clear hk1 hm1 hm4w R1 tcCtx oldErr; rintro ⟨sortE, ⟨⟩⟩ m5 ⟨err1, R2, hm2, hbr2⟩
  by_cases hbad1 : err1 ≠ 0#32 ∨ sortE = 0#64
  · rw [ite_eq_left hbad1] at hbr2
    rcases hbad1 with he1' | rfl
    · by_cases hs0 : sortE ≠ 0#64
      · rw [ite_eq_left hs0] at hbr2; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec lkDecCoreSpec_mono hbr2 fun _ _ hq => by
            rw [ite_eq_left he1'] at hq; sym => fsteps
      · rw [ite_eq_right hs0] at hbr2; have hsE : sortE = 0#64 := Classical.not_not.mp hs0
        subst hsE; rw [ite_eq_left he1'] at hbr2; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr2
      by_cases he1' : err1 ≠ 0#32
      · rw [ite_eq_left he1'] at hbr2; sym => fsteps
      · have he10 : err1 = 0#32 := Classical.not_not.mp he1'
        subst he10; rw [ite_eq_right he1'] at hbr2; sym => fsteps
  rw [ite_eq_right hbad1] at hbr2
  have he10 : err1 = 0#32 := Classical.not_not.mp fun hx => hbad1 (Or.inl hx)
  have hsne : sortE ≠ 0#64 := fun hx => hbad1 (Or.inr hx)
  subst he10; rcases hbr2 with ⟨tcCtx2, R3, hm3, hk2⟩; clear hbad1 hm2 R2
  sym => fsteps; ftactic =>
  rename_i m5w hm5w
  refine wpRoInd_callInd (hk2 m5w (by framecalc using hm5w)) ?_
  clear hk2 hm3 hm5w R3 tcCtx2; rintro ⟨ens, ⟨⟩⟩ m6 h6
  rstep hDec lkDecCoreSpec_mono h6; rcases h6 with ⟨err2, R4, hm4, hbr3⟩
  by_cases hbad2 : err2 ≠ 0#32 ∨ ens = 0#64
  · rw [ite_eq_left hbad2] at hbr3; rcases hbad2 with he2' | rfl
    · by_cases hen0 : ens ≠ 0#64
      · rw [ite_eq_left hen0] at hbr3; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec lkDecCoreSpec_mono hbr3 fun _ _ hq => by
            rw [ite_eq_left he2'] at hq; sym => fsteps
      · rw [ite_eq_right hen0] at hbr3; have henE : ens = 0#64 := Classical.not_not.mp hen0
        subst henE; rw [ite_eq_left he2'] at hbr3; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr3
      by_cases he2' : err2 ≠ 0#32
      · rw [ite_eq_left he2'] at hbr3; sym => fsteps
      · have he20 : err2 = 0#32 := Classical.not_not.mp he2'
        subst he20; rw [ite_eq_right he2'] at hbr3; sym => fsteps
  rw [ite_eq_right hbad2] at hbr3
  have he20 : err2 = 0#32 := Classical.not_not.mp fun hx => hbad2 (Or.inl hx)
  have henne : ens ≠ 0#64 := fun hx => hbad2 (Or.inr hx)
  subst he20; sym => fsteps; ftactic =>
  exact wpRoInd_call_m hDec lkDecCoreSpec_mono hbr3 fun _ _ hq => by sym => fsteps

/-- FrameCalc `wpRoInd` proof for `lk_check_val_has_type`. -/
theorem lk_check_val_has_type_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec) :
    ∀ xs m Q X, lkCheckValHasTypeSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_check_val_has_type.body xs m Q X := by
  dsimp [lk_check_val_has_type]; rintro ⟨rt, env, cval, val, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_check_val_has_type_body; dsimp only [lkCheckValHasTypeSpec] at h
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ ops = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl | rfl | rfl
    · sym => fsteps
    · by_cases h1 : rt = 0#64; · subst h1; sym => fsteps
      sym => fsteps
    · by_cases h1 : rt = 0#64; · subst h1; sym => fsteps
      by_cases h2 : env = 0#64; · subst h2; sym => fsteps
      sym => fsteps
    · by_cases h1 : rt = 0#64; · subst h1; sym => fsteps
      by_cases h2 : env = 0#64; · subst h2; sym => fsteps
      by_cases h3 : cval = 0#64; · subst h3; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have hrt : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  have henv : env ≠ 0#64 := fun hx => hb (Or.inr (Or.inl hx))
  have hc0 : cval ≠ 0#64 := fun hx => hb (Or.inr (Or.inr (Or.inl hx)))
  have hops : ops ≠ 0#64 := fun hx => hb (Or.inr (Or.inr (Or.inr hx)))
  rcases h with ⟨chkFn, deqFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hdf : deqFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hb hfn R0 hm0
  rbind hMv lkCheckNoMVarNoFVarSpec_mono' hbr e1
  by_cases he1 : e1 ≠ 0#32; · rw [ite_eq_left he1] at hbr; sym => fsteps
  rw [ite_eq_right he1] at hbr; have he10 : e1 = 0#32 := Classical.not_not.mp he1
  subst he10; sym => fsteps; ftactic =>
  rbind hLb lkCheckNoLooseBVarsSpec_mono' hbr e2
  by_cases he2 : e2 ≠ 0#32; · rw [ite_eq_left he2] at hbr; sym => fsteps
  rw [ite_eq_right he2] at hbr; have he20 : e2 = 0#32 := Classical.not_not.mp he2
  subst he20; sym => fsteps; ftactic =>
  rstep hLps (lkFieldGetSpec_mono 1) hbr; rstep hTy (lkFieldGetSpec_mono 2) hbr
  rcases hbr with ⟨tcCtx, oldErr, R1, hm1, hk1⟩; clear hLps hTy hMv hLb he1 he2
  sym => fsteps; ftactic =>
  rename_i m3w hm3w
  refine wpRoInd_callInd (hk1 m3w (by framecalc using hm3w)) ?_
  clear hk1 hm1 hm3w R1 tcCtx oldErr; rintro ⟨valTy, ⟨⟩⟩ m4 ⟨err1, R2, hm2, hbr2⟩
  by_cases hbad1 : err1 ≠ 0#32 ∨ valTy = 0#64
  · rw [ite_eq_left hbad1] at hbr2; rcases hbad1 with he1' | rfl
    · by_cases hv0 : valTy ≠ 0#64
      · rw [ite_eq_left hv0] at hbr2; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec lkDecCoreSpec_mono hbr2 fun _ _ hq => by
            rw [ite_eq_left he1'] at hq; sym => fsteps
      · rw [ite_eq_right hv0] at hbr2; have hvE : valTy = 0#64 := Classical.not_not.mp hv0
        subst hvE; rw [ite_eq_left he1'] at hbr2; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr2
      by_cases he1' : err1 ≠ 0#32
      · rw [ite_eq_left he1'] at hbr2; sym => fsteps
      · have he10 : err1 = 0#32 := Classical.not_not.mp he1'
        subst he10; rw [ite_eq_right he1'] at hbr2; sym => fsteps
  rw [ite_eq_right hbad1] at hbr2
  have he10 : err1 = 0#32 := Classical.not_not.mp fun hx => hbad1 (Or.inl hx)
  have hvne : valTy ≠ 0#64 := fun hx => hbad1 (Or.inr hx)
  subst he10; rcases hbr2 with ⟨tcCtx2, R3, hm3, hk2⟩; clear hbad1 hm2 R2
  sym => fsteps; ftactic =>
  rename_i m4w hm4w
  refine wpRoInd_callInd (hk2 m4w (by framecalc using hm4w)) ?_
  clear hk2 hm3 hm4w R3 tcCtx2; rintro ⟨deq, ⟨⟩⟩ m5 h5
  rstep hDec lkDecCoreSpec_mono h5; rcases h5 with ⟨err2, R4, hm4, hq⟩
  by_cases he2' : err2 ≠ 0#32; · rw [ite_eq_left he2'] at hq; sym => fsteps
  rw [ite_eq_right he2'] at hq; have he20 : err2 = 0#32 := Classical.not_not.mp he2'
  subst he20; by_cases hd0 : deq = 0#32
  · rw [ite_eq_left hd0] at hq; subst hd0; sym => fsteps
  · rw [ite_eq_right hd0] at hq; sym => fsteps

/-- FrameCalc `wpRoInd` proof for `lk_env_add_axiom` (`environment.cpp:151-157`). -/
theorem lk_env_add_axiom_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_add : Spec [i64, i64, i64, i64] [i32]) (hAddM : SpecMono S_add)
    (hΨm : ∀ fn as bs xs m Q1 Q2, Ψ fn as bs xs m Q1 (fun _ _ _ _ => False) →
      (∀ r m', Q1 r m' → Q2 r m') → Ψ fn as bs xs m Q2 (fun _ _ _ _ => False))
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hAxU : Γ.Has "lk_ax_val_is_unsafe" (lkScalarU8GetSpec 8))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hAddC : Γ.Has "lk_env_add_const" S_add)
    (hErrRc : Γ.Has "lk_quot_err_of_env_rc" lkQuotErrOfEnvRcSpec)
    (hChkCv : Γ.Has "lk_check_constant_val" (lkCheckConstantValSpec Ψ)) :
    ∀ xs m Q X, lkEnvAddAxiomSpec Ψ S_add xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_env_add_axiom.body xs m Q X := by
  dsimp [lk_env_add_axiom]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_env_add_axiom_body; dsimp only [lkEnvAddAxiomSpec] at h
  ad_guard4 rt env decl h
  sym => fsteps; ftactic =>
  rbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 0#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk0 : k = 0#32 := Classical.not_not.mp hk
  subst hk0; sym => fsteps; ftactic =>
  rstep hVal (lkFieldGetSpec_mono 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    rstep hGet lkCtorGetSpec_mono' h; sym => fsteps; ftactic =>
    rbind hAxU (lkScalarU8GetSpec_mono' 8) h iu
    by_cases hiu : iu ≠ 0#32
    · rw [ite_eq_left hiu] at h; sym => fsteps; ftactic =>
      rbind hChkCv (lkCheckConstantValSpec_mono' hΨm) h err
      by_cases herr : err ≠ 0#32; · rw [ite_eq_left herr] at h; sym => fsteps
      rw [ite_eq_right herr] at h; have herr0 : err = 0#32 := Classical.not_not.mp herr
      subst herr0; sym => fsteps; ftactic =>
      rstep hAddC hAddM h; apply wpRoInd_call_of_spec'; apply hErrRc; exact h
    · rw [ite_eq_right hiu] at h; have hiu0 : iu = 0#32 := Classical.not_not.mp hiu
      subst hiu0; sym => fsteps; ftactic =>
      rbind hChkCv (lkCheckConstantValSpec_mono' hΨm) h err
      by_cases herr : err ≠ 0#32; · rw [ite_eq_left herr] at h; sym => fsteps
      rw [ite_eq_right herr] at h; have herr0 : err = 0#32 := Classical.not_not.mp herr
      subst herr0; sym => fsteps; ftactic =>
      rstep hAddC hAddM h; apply wpRoInd_call_of_spec'; apply hErrRc; exact h
  · rw [ite_eq_right hchk] at h; have hchk0 : check = 0#32 := Classical.not_not.mp hchk
    subst hchk0; sym => fsteps; ftactic =>
    rstep hAddC hAddM h; apply wpRoInd_call_of_spec'; apply hErrRc; exact h

/-- FrameCalc `wpRoInd` proof for `lk_env_add_defn` (`environment.cpp:159-189`, proving 2-stage
pre-add + atomic `lk_env_erase` rollback for `unsafe` and 1-stage `safe` check otherwise). -/
theorem lk_env_add_defn_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_add : Spec [i64, i64, i64, i64] [i32]) (hAddM : SpecMono S_add)
    (hΨm : ∀ fn as bs xs m Q1 Q2, Ψ fn as bs xs m Q1 (fun _ _ _ _ => False) →
      (∀ r m', Q1 r m' → Q2 r m') → Ψ fn as bs xs m Q2 (fun _ _ _ _ => False))
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCvNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hDefV : Γ.Has "lk_defn_val_value" (lkFieldGetSpec 1))
    (hSaf : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hAddC : Γ.Has "lk_env_add_const" S_add) (hErase : Γ.Has "lk_env_erase" lkEnvEraseSpec)
    (hErrRc : Γ.Has "lk_quot_err_of_env_rc" lkQuotErrOfEnvRcSpec)
    (hChkCv : Γ.Has "lk_check_constant_val" (lkCheckConstantValSpec Ψ))
    (hChkVal : Γ.Has "lk_check_val_has_type" (lkCheckValHasTypeSpec Ψ)) :
    ∀ xs m Q X, lkEnvAddDefnSpec Ψ S_add xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_env_add_defn.body xs m Q X := by
  dsimp [lk_env_add_defn]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_env_add_defn_body; dsimp only [lkEnvAddDefnSpec] at h
  ad_guard4 rt env decl h
  sym => fsteps; ftactic =>
  rbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 1#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk1 : k = 1#32 := Classical.not_not.mp hk
  subst hk1; sym => fsteps; ftactic =>
  rstep hVal (lkFieldGetSpec_mono 0) h; rstep hGet lkCtorGetSpec_mono' h
  rstep hDefV (lkFieldGetSpec_mono 1) h; rbind hSaf (lkScalarU8GetSpec_mono' 32) h safety
  by_cases hs0 : safety = 0#32
  · rw [ite_eq_left hs0] at h; subst hs0
    by_cases hchk : check ≠ 0#32
    · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
      rbind hChkCv (lkCheckConstantValSpec_mono' hΨm) h err
      by_cases herr : err ≠ 0#32; · rw [ite_eq_left herr] at h; sym => fsteps
      rw [ite_eq_right herr] at h; have herr0 : err = 0#32 := Classical.not_not.mp herr
      subst herr0; sym => fsteps; ftactic =>
      rbind hAddC hAddM h rc
      by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc] at h; sym => fsteps; ftactic =>
          apply wpRoInd_call_of_spec'; apply hErrRc; exact h
      rw [ite_eq_right hrc] at h; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc
      subst hrc0; rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
      rbind hChkVal (lkCheckValHasTypeSpec_mono' hΨm) h berr
      by_cases hbe : berr ≠ 0#32
      · rw [ite_eq_left hbe] at h; sym => fsteps; ftactic =>
          rstep hCvNm (lkFieldGetSpec_mono 0) h
          exact wpRoInd_call_m hErase lkEnvEraseSpec_mono h fun _ _ hq => by sym => fsteps
      rw [ite_eq_right hbe] at h; have hbe0 : berr = 0#32 := Classical.not_not.mp hbe
      subst hbe0; sym => fsteps
    · rw [ite_eq_right hchk] at h; have hchk0 : check = 0#32 := Classical.not_not.mp hchk
      subst hchk0; sym => fsteps; ftactic =>
      rbind hAddC hAddM h rc
      by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc] at h; sym => fsteps; ftactic =>
          apply wpRoInd_call_of_spec'; apply hErrRc; exact h
      rw [ite_eq_right hrc] at h; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc
      subst hrc0; rw [ite_eq_right hchk] at h; sym => fsteps
  · rw [ite_eq_right hs0] at h
    by_cases hchk : check ≠ 0#32
    · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
      rbind hChkCv (lkCheckConstantValSpec_mono' hΨm) h err
      by_cases herr : err ≠ 0#32; · rw [ite_eq_left herr] at h; sym => fsteps
      rw [ite_eq_right herr] at h; have herr0 : err = 0#32 := Classical.not_not.mp herr
      subst herr0; sym => fsteps; ftactic =>
      rbind hChkVal (lkCheckValHasTypeSpec_mono' hΨm) h berr
      by_cases hbe : berr ≠ 0#32; · rw [ite_eq_left hbe] at h; sym => fsteps
      rw [ite_eq_right hbe] at h; have hbe0 : berr = 0#32 := Classical.not_not.mp hbe
      subst hbe0; sym => fsteps; ftactic =>
      rstep hAddC hAddM h; apply wpRoInd_call_of_spec'; apply hErrRc; exact h
    · rw [ite_eq_right hchk] at h; have hchk0 : check = 0#32 := Classical.not_not.mp hchk
      subst hchk0; sym => fsteps; ftactic =>
      rstep hAddC hAddM h; apply wpRoInd_call_of_spec'; apply hErrRc; exact h

/-- FrameCalc `wpRoInd` proof for `lk_env_add_thm` (`environment.cpp:191-208`). -/
theorem lk_env_add_thm_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_add : Spec [i64, i64, i64, i64] [i32]) (hAddM : SpecMono S_add)
    (hΨm : ∀ fn as bs xs m Q1 Q2, Ψ fn as bs xs m Q1 (fun _ _ _ _ => False) →
      (∀ r m', Q1 r m' → Q2 r m') → Ψ fn as bs xs m Q2 (fun _ _ _ _ => False))
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hThmV : Γ.Has "lk_thm_val_value" (lkFieldGetSpec 1))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hAddC : Γ.Has "lk_env_add_const" S_add)
    (hErrRc : Γ.Has "lk_quot_err_of_env_rc" lkQuotErrOfEnvRcSpec)
    (hChkCv : Γ.Has "lk_check_constant_val" (lkCheckConstantValSpec Ψ))
    (hChkVal : Γ.Has "lk_check_val_has_type" (lkCheckValHasTypeSpec Ψ)) :
    ∀ xs m Q X, lkEnvAddThmSpec Ψ S_add xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_env_add_thm.body xs m Q X := by
  dsimp [lk_env_add_thm]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_env_add_thm_body; dsimp only [lkEnvAddThmSpec] at h
  ad_guard4 rt env decl h
  sym => fsteps; ftactic =>
  rbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 2#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk2 : k = 2#32 := Classical.not_not.mp hk
  subst hk2; sym => fsteps; ftactic =>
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
    rbind hChkCv (lkCheckConstantValSpec_mono' hΨm) hbr err
    by_cases herr : err ≠ 0#32; · rw [ite_eq_left herr] at hbr; sym => fsteps
    rw [ite_eq_right herr] at hbr; have herr0 : err = 0#32 := Classical.not_not.mp herr
    subst herr0; rcases hbr with ⟨tcCtx, oldE, R1, hm1, hk1⟩
    sym => fsteps; ftactic =>
    rename_i m3w hm3w
    refine wpRoInd_callInd (hk1 m3w (by framecalc using hm3w)) ?_
    clear hk1 hm1 hm3w R1 tcCtx oldE; rintro ⟨isP, ⟨⟩⟩ m4 ⟨err1, R2, hm2, hbr2⟩
    by_cases he1 : err1 ≠ 0#32; · rw [ite_eq_left he1] at hbr2; sym => fsteps
    rw [ite_eq_right he1] at hbr2; have he10 : err1 = 0#32 := Classical.not_not.mp he1
    subst he10; by_cases hp0 : isP = 0#32
    · rw [ite_eq_left hp0] at hbr2; subst hp0; sym => fsteps
    rw [ite_eq_right hp0] at hbr2; sym => fsteps; ftactic =>
    rbind hChkVal (lkCheckValHasTypeSpec_mono' hΨm) hbr2 berr
    by_cases hbe : berr ≠ 0#32; · rw [ite_eq_left hbe] at hbr2; sym => fsteps
    rw [ite_eq_right hbe] at hbr2; have hbe0 : berr = 0#32 := Classical.not_not.mp hbe
    subst hbe0; sym => fsteps; ftactic =>
    rstep hAddC hAddM hbr2; apply wpRoInd_call_of_spec'; apply hErrRc; exact hbr2
  · rw [ite_eq_right hchk] at h; have hchk0 : check = 0#32 := Classical.not_not.mp hchk
    subst hchk0; sym => fsteps; ftactic =>
    rstep hAddC hAddM h; apply wpRoInd_call_of_spec'; apply hErrRc; exact h

/-- FrameCalc `wpRoInd` proof for `lk_env_add_opaque` (`environment.cpp:210-222`). -/
theorem lk_env_add_opaque_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_add : Spec [i64, i64, i64, i64] [i32]) (hAddM : SpecMono S_add)
    (hΨm : ∀ fn as bs xs m Q1 Q2, Ψ fn as bs xs m Q1 (fun _ _ _ _ => False) →
      (∀ r m', Q1 r m' → Q2 r m') → Ψ fn as bs xs m Q2 (fun _ _ _ _ => False))
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hOpV : Γ.Has "lk_opaque_val_value" (lkFieldGetSpec 1))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hAddC : Γ.Has "lk_env_add_const" S_add)
    (hErrRc : Γ.Has "lk_quot_err_of_env_rc" lkQuotErrOfEnvRcSpec)
    (hChkCv : Γ.Has "lk_check_constant_val" (lkCheckConstantValSpec Ψ))
    (hChkVal : Γ.Has "lk_check_val_has_type" (lkCheckValHasTypeSpec Ψ)) :
    ∀ xs m Q X, lkEnvAddOpaqueSpec Ψ S_add xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_env_add_opaque.body xs m Q X := by
  dsimp [lk_env_add_opaque]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_env_add_opaque_body; dsimp only [lkEnvAddOpaqueSpec] at h
  ad_guard4 rt env decl h
  sym => fsteps; ftactic =>
  rbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 3#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk3 : k = 3#32 := Classical.not_not.mp hk
  subst hk3; sym => fsteps; ftactic =>
  rstep hVal (lkFieldGetSpec_mono 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    rstep hGet lkCtorGetSpec_mono' h; rstep hOpV (lkFieldGetSpec_mono 1) h
    rbind hChkCv (lkCheckConstantValSpec_mono' hΨm) h err
    by_cases herr : err ≠ 0#32; · rw [ite_eq_left herr] at h; sym => fsteps
    rw [ite_eq_right herr] at h; have herr0 : err = 0#32 := Classical.not_not.mp herr
    subst herr0; sym => fsteps; ftactic =>
    rbind hChkVal (lkCheckValHasTypeSpec_mono' hΨm) h berr
    by_cases hbe : berr ≠ 0#32; · rw [ite_eq_left hbe] at h; sym => fsteps
    rw [ite_eq_right hbe] at h; have hbe0 : berr = 0#32 := Classical.not_not.mp hbe
    subst hbe0; sym => fsteps; ftactic =>
    rstep hAddC hAddM h; apply wpRoInd_call_of_spec'; apply hErrRc; exact h
  · rw [ite_eq_right hchk] at h; have hchk0 : check = 0#32 := Classical.not_not.mp hchk
    subst hchk0; sym => fsteps; ftactic =>
    rstep hAddC hAddM h; apply wpRoInd_call_of_spec'; apply hErrRc; exact h

end


local macro "ad_dispatch" decl:ident ops:ident hKind:ident hQuot:ident hQuotM:ident
    hAx:ident hAxM:ident hDef:ident hDefM:ident hThm:ident hThmM:ident hOpq:ident hOpqM:ident
    hMut:ident hMutM:ident hd:ident : tactic =>
  `(tactic|
    (revert $hd; intro hd
     rbind $hKind lkCinfoKindSpec_mono hd k
     by_cases hk4 : k = 4#32
     · rw [ite_eq_left hk4] at hd; subst hk4; by_cases hd9 : $decl ≠ 9#64
       · rw [ite_eq_left hd9] at hd; sym => fsteps
       · rw [ite_eq_right hd9] at hd; have hd9e : $decl = 9#64 := Classical.not_not.mp hd9
         subst hd9e; sym => fsteps; ftactic =>
           exact wpRoInd_call_m $hQuot $hQuotM hd fun ⟨_, ⟨⟩⟩ _ hq => hq
     rw [ite_eq_right hk4] at hd
     by_cases hsc : isTaggedScalar $decl = true
     · rw [ite_eq_left hsc] at hd
       have hand := (isTaggedScalar_iff_and1_ne $decl).mp hsc; sym => fsteps
     rw [ite_eq_right hsc] at hd
     have hand0 := (isTaggedScalar_false_iff_and1_eq $decl).mp (Bool.eq_false_iff.mpr hsc)
     by_cases hk0 : k = 0#32
     · rw [ite_eq_left hk0] at hd; subst hk0; sym => fsteps; ftactic =>
         exact wpRoInd_call_m $hAx $hAxM hd fun ⟨_, ⟨⟩⟩ _ hq => hq
     rw [ite_eq_right hk0] at hd; by_cases hk1 : k = 1#32
     · rw [ite_eq_left hk1] at hd; subst hk1; sym => fsteps; ftactic =>
         exact wpRoInd_call_m $hDef $hDefM hd fun ⟨_, ⟨⟩⟩ _ hq => hq
     rw [ite_eq_right hk1] at hd; by_cases hk2 : k = 2#32
     · rw [ite_eq_left hk2] at hd; subst hk2; sym => fsteps; ftactic =>
         exact wpRoInd_call_m $hThm $hThmM hd fun ⟨_, ⟨⟩⟩ _ hq => hq
     rw [ite_eq_right hk2] at hd; by_cases hk3 : k = 3#32
     · rw [ite_eq_left hk3] at hd; subst hk3; sym => fsteps; ftactic =>
         exact wpRoInd_call_m $hOpq $hOpqM hd fun ⟨_, ⟨⟩⟩ _ hq => hq
     rw [ite_eq_right hk3] at hd; by_cases hk5 : k = 5#32
     · rw [ite_eq_left hk5] at hd; subst hk5; sym => fsteps; ftactic =>
         exact wpRoInd_call_m $hMut $hMutM hd fun ⟨_, ⟨⟩⟩ _ hq => hq
     rw [ite_eq_right hk5] at hd; by_cases hk6 : k = 6#32
     · rw [ite_eq_left hk6] at hd; subst hk6
       by_cases hops : $ops = 0#64; · rw [ite_eq_left hops] at hd; subst hops; sym => fsteps
       rw [ite_eq_right hops] at hd; rcases hd with ⟨indFn, Ri, hmi, hbr⟩
       by_cases hi0 : indFn = 0#64; · rw [ite_eq_left hi0] at hbr; subst hi0; sym => fsteps
       rw [ite_eq_right hi0] at hbr; rcases hbr with ⟨tcCtx, oldE, R1, hm1, hk1'⟩
       sym => fsteps; ftactic =>
       clear Ri hmi
       rename_i m2w hm2w
       refine wpRoInd_callInd (hk1' m2w (by framecalc using hm2w)) ?_
       clear hk1' hm1 hm2w R1 tcCtx oldE; rintro ⟨rc, ⟨⟩⟩ m3 hbr3
       by_cases hrc : rc ≠ 0#32; · rw [ite_eq_left hrc] at hbr3; sym => fsteps
       rw [ite_eq_right hrc] at hbr3; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc
       subst hrc0; rcases hbr3 with ⟨eb, R2, hm2, hq⟩; sym => fsteps
     rw [ite_eq_right hk6] at hd; sym => fsteps))

public section

/-- FrameCalc `wpRoInd` proof for `lk_env_add_mutual` (`environment.cpp:224-268`). -/
theorem lk_env_add_mutual_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (S_add : Spec [i64, i64, i64, i64] [i32])
    (hCvM : SpecMono S_chkCv) (hValM : SpecMono S_chkVal) (hAddM : SpecMono S_add)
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
    (hAddC : Γ.Has "lk_env_add_const" S_add)
    (hErrRc : Γ.Has "lk_quot_err_of_env_rc" lkQuotErrOfEnvRcSpec)
    (hLpsEq : Γ.Has "lk_name_list_eq" lkNameListEqSpec)
    (hRb : Γ.Has "lk_env_rollback_mutual" lkEnvRollbackMutualSpec)
    (hChkCv : Γ.Has "lk_check_constant_val" S_chkCv)
    (hChkVal : Γ.Has "lk_check_val_has_type" S_chkVal) :
    ∀ xs m Q X, lkEnvAddMutualSpec S_chkCv S_chkVal S_add xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_env_add_mutual.body xs m Q X := by
  dsimp [lk_env_add_mutual]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_env_add_mutual_body; dsimp only [lkEnvAddMutualSpec] at h
  ad_guard4 rt env decl h
  sym => fsteps; ftactic =>
  rbind hKind lkCinfoKindSpec_mono h k
  by_cases hk : k ≠ 5#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk5 : k = 5#32 := Classical.not_not.mp hk
  subst hk5; sym => fsteps; ftactic =>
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
    (fun _ m5 => ∃ na : Nat, lkMutualAddSeg S_add rt pool env vs na vs m5 Q fun m6 =>
      if check ≠ 0#32 then
        ∃ nb : Nat, lkMutualBodySeg S_chkVal rt pool env vs ops safety nb vs m6 Q
      else Q (0#32, ()) m6) ?_ ?_
  · rintro _J ⟨⟩ m5 ⟨na0, hadd0⟩
    clear hKind hVal hLpsEq hSaf hCvLp hNeq hCvNm hChkCv hCvM
    sym => fsteps_nogrp; ftactic =>
    refine wpRoInd_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
      (fun s => (s.2, ())) (fun s => s.1)
      (fun s ma => lkMutualAddSeg S_add rt pool env vs s.1 s.2 ma Q fun m6 =>
        if check ≠ 0#32 then
          ∃ nb : Nat, lkMutualBodySeg S_chkVal rt pool env vs ops safety nb vs m6 Q
        else Q (0#32, ()) m6)
      (fun _L hL => hL (na0, vs) m5 hadd0)
      fun _L ⟨na, curA⟩ ma haSeg ihA => ?_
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
          (fun _LB hLB => hLB (nb0, vs) ma hbod0)
          fun _LB ⟨nb, curB⟩ mb hbSeg ihB => ?_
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
          rstep hDefV (lkFieldGetSpec_mono 1) hbod
          rbind hChkVal hValM hbod berr
          by_cases hbe : berr ≠ 0#32
          · rw [ite_eq_left hbe] at hbod; sym => fsteps; ftactic =>
              exact wpRoInd_call_m hRb lkEnvRollbackMutualSpec_mono' hbod
                fun () _ hq => by sym => fsteps
          rw [ite_eq_right hbe] at hbod; have hbe0 : berr = 0#32 := Classical.not_not.mp hbe
          subst hbe0; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hTail lkListTailSpec_mono' hbod ?_; clear hbod
          rintro ⟨nxtB, ⟨⟩⟩ mb2 hnxtB; exact ihB (kb, nxtB) mb2 (Nat.lt_succ_self kb) hnxtB
      · rw [ite_eq_right hchk2] at hK; have hchk0' : check = 0#32 := Classical.not_not.mp hchk2
        subst hchk0'; sym => fsteps
    | succ ka =>
      rcases haSeg with ⟨hnsA, hadd⟩
      have handA0 := (isTaggedScalar_false_iff_and1_eq curA).mp hnsA
      sym => fsteps; ftactic =>
      rstep hHead lkListHeadSpec_mono hadd; rstep hInc lkIncSpec_mono hadd
      rbind hMkDef (lkWrap1Spec_mono' 1) hadd ci
      by_cases hci0 : ci = 0#64
      · rw [ite_eq_left hci0] at hadd; subst hci0; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hRb lkEnvRollbackMutualSpec_mono' hadd
            fun () _ hq => by sym => fsteps
      rw [ite_eq_right hci0] at hadd; sym => fsteps; ftactic =>
      rbind hAddC hAddM hadd rc; rstep hDec lkDecCoreSpec_mono hadd
      by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc] at hadd; sym => fsteps; ftactic =>
          rstep hRb lkEnvRollbackMutualSpec_mono' hadd
          apply wpRoInd_call_of_spec'; apply hErrRc; exact hadd
      rw [ite_eq_right hrc] at hadd; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc
      subst hrc0; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hTail lkListTailSpec_mono' hadd ?_; clear hadd
      rintro ⟨nxtA, ⟨⟩⟩ ma2 hnxtA; exact ihA (ka, nxtA) ma2 (Nat.lt_succ_self ka) hnxtA
  · intro J hJ
    clear hKind hVal hInc hDec hDefV hMkDef hAddC hAddM hErrRc hRb hChkVal hValM
    by_cases hchk : check ≠ 0#32
    · rw [ite_eq_left hchk] at h; rcases h with ⟨nh0, hhdr0⟩
      sym => fsteps_nogrp; ftactic =>
      refine wpRoInd_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
        (fun s => (s.2, ())) (fun s => s.1)
        (fun s mh => lkMutualHdrSeg S_chkCv rt pool env vs lparams ops safety s.1 s.2 mh Q
          fun m5 => ∃ na : Nat, lkMutualAddSeg S_add rt pool env vs na vs m5 Q fun m6 =>
            if check ≠ 0#32 then
              ∃ nb : Nat, lkMutualBodySeg S_chkVal rt pool env vs ops safety nb vs m6 Q
            else Q (0#32, ()) m6)
        (fun _LH hLH => hLH (nh0, vs) _ hhdr0)
        fun _LH ⟨nh, curH⟩ mh hhSeg ihH => ?_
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
            @lkCps [i64, i64, i64, i64, i32, i64] [i32] S_chkCv
              (rt, pool, env, cval, safety, ops, ()) (fun (herr, ()) m5 =>
              if herr ≠ 0#32 then Q (herr, ()) m5
              else @lkCps [i64] [i64] lkListTailSpec (curH, ()) (fun (nxt, ()) m6 =>
                lkMutualHdrSeg S_chkCv rt pool env vs lparams ops safety kh nxt m6 Q fun m5' =>
                  ∃ na : Nat, lkMutualAddSeg S_add rt pool env vs na vs m5' Q fun m6' =>
                    if check ≠ 0#32 then
                      ∃ nb : Nat, lkMutualBodySeg S_chkVal rt pool env vs ops safety nb vs m6' Q
                    else Q (0#32, ()) m6') m5) m4)
          (fun _LD hLD => hLD (d0, vs) _ hdup0)
          fun _LD ⟨d, prev⟩ md hdSeg ihD => ?_
        dsimp only [Blocks.get] at hdSeg ⊢
        cases d with
        | zero =>
          rcases hdSeg with ⟨rfl, hCv⟩; clear ihD; sym => fsteps; ftactic =>
          rbind hChkCv hCvM hCv herr
          by_cases hherr : herr ≠ 0#32; · rw [ite_eq_left hherr] at hCv; sym => fsteps
          rw [ite_eq_right hherr] at hCv; have hherr0 : herr = 0#32 := Classical.not_not.mp hherr
          subst hherr0; sym => fsteps; ftactic =>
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
    · rw [ite_eq_right hchk] at h; have hchk0 : check = 0#32 := Classical.not_not.mp hchk
      subst hchk0; sym => fsteps; ftactic => exact h

/-- FrameCalc `wpRoInd` proof for top-level `lk_env_add_decl` (`environment.cpp:270-300`,
verifying `trust_level > 1024` believer flag and all 7 `Declaration` tags `0..6`). -/
theorem lk_env_add_decl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_quot : Spec [i64, i64, i64] [i32])
    (S_ax S_def S_thm S_opq S_mut : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (hQuotM : SpecMono S_quot) (hAxM : SpecMono S_ax) (hDefM : SpecMono S_def)
    (hThmM : SpecMono S_thm) (hOpqM : SpecMono S_opq) (hMutM : SpecMono S_mut)
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hTrust : Γ.Has "lk_env_trust_level" lkEnvTrustLevelSpec)
    (hQuot : Γ.Has "lk_env_add_quot" S_quot) (hAx : Γ.Has "lk_env_add_axiom" S_ax)
    (hDef : Γ.Has "lk_env_add_defn" S_def) (hThm : Γ.Has "lk_env_add_thm" S_thm)
    (hOpq : Γ.Has "lk_env_add_opaque" S_opq) (hMut : Γ.Has "lk_env_add_mutual" S_mut) :
    ∀ xs m Q X, lkEnvAddDeclSpec Ψ S_quot S_ax S_def S_thm S_opq S_mut xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_env_add_decl.body xs m Q X := by
  dsimp [lk_env_add_decl]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_env_add_decl_body; dsimp only [lkEnvAddDeclSpec] at h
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
  have henv : env ≠ 0#64 := fun hx => hb (Or.inr (Or.inl hx))
  have hd0 : decl ≠ 0#64 := fun hx => hb (Or.inr (Or.inr hx))
  dsimp only [lk_env_add_decl_body]
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    ftactic =>
    refine FC.Head.wpRoInd_join_group (ts := [i32])
      (fun (doCheck, ()) m1 =>
        lkEnvAddDeclDispatchSpec Ψ S_quot S_ax S_def S_thm S_opq S_mut
          rt pool env decl ops doCheck Q m1) ?_ ?_
    · rintro _J ⟨doCheck, ⟨⟩⟩ m1 hd; dsimp only [lkEnvAddDeclDispatchSpec] at hd
      ad_dispatch decl ops hKind hQuot hQuotM hAx hAxM hDef hDefM hThm hThmM hOpq hOpqM
        hMut hMutM hd
    · intro J hJ
      by_cases hchk : check ≠ 0#32
      · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
        rbind hTrust lkEnvTrustLevelSpec_mono' h tl
        by_cases hle : tl.toNat ≤ 1024
        · rw [ite_eq_left hle] at h
          have hule : tl.ule 1024#32 = true := by simp [BitVec.ule, hle]
          sym => fsteps; ftactic => exact h
        · rw [ite_eq_right hle] at h
          have hule : tl.ule 1024#32 = false := by simp [BitVec.ule, hle]
          sym => fsteps; ftactic => exact h
      · rw [ite_eq_right hchk] at h; have hchk0 : check = 0#32 := Classical.not_not.mp hchk
        subst hchk0; sym => fsteps; ftactic => exact h

end

private theorem lkAddDeclProofs_std3_bundle : True := by
  let _ := @lkAddDeclMod_checkAcyclic; let _ := @lkAddDeclChecksCertMod_moduleOk
  let _ := @lkAddDeclChecksCertUnit; let _ := @lkCheckDupUnivParamsPure_iff_nodup
  let _ := @lkCheckNoMVarNoFVar_data_sound; let _ := @lkCheckNoLooseBVars_data_sound
  let _ := @lkEnvAddAxiomPure_sound; let _ := @lkEnvAddDefnPure_safe_sound
  let _ := @lkEnvAddThmPure_sound; let _ := @lkEnvAddOpaquePure_sound
  let _ := @lkEnvAddMutualPure_rejects_empty_and_safe
  let _ := @lkEnvAddMutualPure_checked_inv; let _ := @lk_check_constant_val_wp
  let _ := @lk_check_val_has_type_wp; let _ := @lk_env_add_axiom_wp
  let _ := @lk_env_add_defn_wp; let _ := @lk_env_add_thm_wp
  let _ := @lk_env_add_opaque_wp; let _ := @lk_env_add_mutual_wp
  let _ := @lk_env_add_decl_wp
  trivial

#assert_std3 lkAddDeclProofs_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
