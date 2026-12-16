/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Core.Cert
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.Quot
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Quot
public import LeanQbe.T.Examples.LeanKernel.Spec.VDecl
public import LeanQbe.T.Examples.LeanKernel.Spec.Typing
public import LeanQbe.T.Examples.LeanKernel.Spec.TrExpr
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# `Env/Quot` FrameCalc WP Proofs, Closed `ModuleOk`, & `Spec/{Quot,TrEnv}` Bridge

Zero-`sorry`, `0`-`Accel/`-import, `0`-ISA-import, `XPost := False`, `<= std3` verification of all
`25/25 = 100%` functions in `Env/Quot.lean` (Lean `4.38.0` `Sort (max 1 u)` + `c0++1` refactor):
1. **Pure `Spec/Quot.lean` & `Spec/TrEnv.lean` Soundness Bridge** (`lkQuotPacked_all`, `TrExprS`,
   constructive `VEnv.IsType`, and `lkEnvAddQuotPure_sound_trEnv`).
2. **FrameCalc WP Proofs (`25/25 = 100%`)**: all `17` `lkQuotBuild_fns` + all `8` `lkQuotCore_fns`
   (`lean::quot_{check_fresh,add_const,mk_name_exp,mk_cinfo_exp}`, `lean::check_eq_type`,
   `lk_quot_check_eq_type`, `lean::env_add_quot`, `lk_env_add_quot`) with branchless `QuotRollback`
   unwinding and zero-leak RAII cleanup.
3. **Closed `185`-Function `ModuleOk` (`lkQuotBuildCertMod`, `lkQuotBuildCertUnit`)**: `164` Core +
   `4` `Env/Decl` + `17` `lkQuotBuild_fns`, `#assert_std3` audited.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.QuotProofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Env.Decl LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.Quot LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Spec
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
    throwError "Env.QuotProofs leaked forbidden imports: {bad.toList}"

/-! ## 1. Pure `Quot` Models, Packed UTF-8 Verification, & `TrExprS` Translation -/

public section

/-- Pure byte unpacking matching `lk_quot_mk_name` for `blen ≤ 4`. -/
@[expose] def lkQuotPackedBytes (blen : Nat) (raw : BitVec 64) : List UInt8 :=
  (List.range blen).map fun i => ((raw >>> (i * 8)) &&& 255#64).toNat.toUInt8

theorem lkQuotPacked_all :
    lkQuotPackedBytes 2 0x7145#64 = [0x45, 0x71] ∧
    lkQuotPackedBytes 4 0x746F7551#64 = [0x51, 0x75, 0x6F, 0x74] ∧
    lkQuotPackedBytes 2 0x6B6D#64 = [0x6D, 0x6B] ∧
    lkQuotPackedBytes 4 0x7466696C#64 = [0x6C, 0x69, 0x66, 0x74] ∧
    lkQuotPackedBytes 3 0x646E69#64 = [0x69, 0x6E, 0x64] ∧
    lkQuotPackedBytes 1 0x75#64 = [0x75] ∧ lkQuotPackedBytes 1 0x76#64 = [0x76] ∧
    lkQuotPackedBytes 2 0xB1CE#64 = [0xCE, 0xB1] ∧
    lkQuotPackedBytes 2 0xB2CE#64 = [0xCE, 0xB2] ∧
    lkQuotPackedBytes 1 0x72#64 = [0x72] ∧ lkQuotPackedBytes 1 0x61#64 = [0x61] ∧
    lkQuotPackedBytes 1 0x62#64 = [0x62] ∧ lkQuotPackedBytes 1 0x66#64 = [0x66] ∧
    lkQuotPackedBytes 1 0x71#64 = [0x71] := by decide

private theorem lkStrName1_ne_of_ne {s1 s2 : String} (h : s1 ≠ s2) :
    lkStrName1 s1 ≠ lkStrName1 s2 := fun heq =>
  VName.mkStr1_ne_of_ne h (congrArg lkNameToVName heq)

private theorem lkStrName2_ne_mkStr1 (a b c : String) :
    lkStrName2 a b ≠ lkStrName1 c := fun heq =>
  VName.mkStr2_ne_mkStr1 a b c (congrArg lkNameToVName heq)

private theorem lkStrName2_ne_of_snd_ne {a1 a2 b1 b2 : String} (h : b1 ≠ b2) :
    lkStrName2 a1 b1 ≠ lkStrName2 a2 b2 := fun heq =>
  VName.mkStr2_ne_of_snd_ne h (congrArg lkNameToVName heq)

/-- Pure `LkExpr` helper `bvar 0 → bvar 1 → Prop` matching `lk_quot_mk_rel_ty`. -/
@[expose] def lkQuotRelTy : LkExpr :=
  .forallE (lkStrName1 "a") (.bvar 0)
    (.forallE (lkStrName1 "a") (.bvar 1) (.sort .zero) .default) .default

/-- Pure `LkExpr` matching `lk_quot_mk_expected_eq_type`. -/
@[expose] def lkExpectedEqType (uName : LkName) : LkExpr :=
  .forallE (lkStrName1 "α") (.sort (.param uName)) lkQuotRelTy .implicit

/-- Pure `LkExpr` matching `lk_quot_mk_expected_eq_refl_type`. -/
@[expose] def lkExpectedEqReflType (uName : LkName) : LkExpr :=
  .forallE (lkStrName1 "α") (.sort (.param uName))
    (.forallE (lkStrName1 "a") (.bvar 0)
      (.app (.app (.app (.const (lkStrName1 "Eq") [.param uName]) (.bvar 1)) (.bvar 0)) (.bvar 0))
      .default)
    .implicit

/-- Pure `LkExpr` matching Lean `4.38.0` `lk_quot_mk_type` (`Sort (max 1 u)`). -/
@[expose] def lkQuotType : LkExpr :=
  let u := LkLevel.param (lkStrName1 "u")
  .forallE (lkStrName1 "α") (.sort u)
    (.forallE (lkStrName1 "r") lkQuotRelTy (.sort (.max (.succ .zero) u)) .default) .implicit

/-- Pure `LkExpr` matching `lk_quot_mk_mk_type`. -/
@[expose] def lkQuotMkType : LkExpr :=
  let u := LkLevel.param (lkStrName1 "u")
  .forallE (lkStrName1 "α") (.sort u)
    (.forallE (lkStrName1 "r") lkQuotRelTy
      (.forallE (lkStrName1 "a") (.bvar 1)
        (.app (.app (.const (lkStrName1 "Quot") [u]) (.bvar 2)) (.bvar 1)) .default)
      .default)
    .implicit

/-- Pure `LkExpr` matching `lk_quot_mk_lift_sanity`. -/
@[expose] def lkQuotLiftSanity : LkExpr :=
  let v := LkLevel.param (lkStrName1 "v")
  let fa := LkExpr.app (.bvar 3) (.bvar 2)
  let fb := LkExpr.app (.bvar 3) (.bvar 1)
  let eqApp := LkExpr.app (.app (.app (.const (lkStrName1 "Eq") [v]) (.bvar 4)) fa) fb
  let rab := LkExpr.app (.app (.bvar 4) (.bvar 1)) (.bvar 0)
  .forallE (lkStrName1 "a") (.bvar 3)
    (.forallE (lkStrName1 "b") (.bvar 4)
      (.forallE (lkStrName1 "a") rab eqApp .default) .default) .default

/-- Pure `LkExpr` matching `lk_quot_mk_lift_type`. -/
@[expose] def lkQuotLiftType : LkExpr :=
  let u := LkLevel.param (lkStrName1 "u")
  let v := LkLevel.param (lkStrName1 "v")
  let q5 := LkExpr.app (.app (.const (lkStrName1 "Quot") [u]) (.bvar 4)) (.bvar 3)
  let arrQ := LkExpr.forallE (lkStrName1 "a") q5 (.bvar 3) .default
  let arrS := LkExpr.forallE (lkStrName1 "a") lkQuotLiftSanity arrQ .default
  let fTy := LkExpr.forallE (lkStrName1 "a") (.bvar 2) (.bvar 1) .default
  .forallE (lkStrName1 "α") (.sort u)
    (.forallE (lkStrName1 "r") lkQuotRelTy
      (.forallE (lkStrName1 "β") (.sort v)
        (.forallE (lkStrName1 "f") fTy arrS .default) .implicit)
      .implicit)
    .implicit

/-- Pure `LkExpr` matching `lk_quot_mk_ind_type`. -/
@[expose] def lkQuotIndType : LkExpr :=
  let u := LkLevel.param (lkStrName1 "u")
  let betaQ := LkExpr.app (.bvar 2) (.bvar 0)
  let q4 := LkExpr.app (.app (.const (lkStrName1 "Quot") [u]) (.bvar 3)) (.bvar 2)
  let piQ := LkExpr.forallE (lkStrName1 "q") q4 betaQ .default
  let mkA := LkExpr.app (.app (.app (.const (lkStrName2 "Quot" "mk") [u])
    (.bvar 3)) (.bvar 2)) (.bvar 0)
  let allQ := LkExpr.forallE (lkStrName1 "a") (.bvar 2) (.app (.bvar 1) mkA) .default
  let piMk := LkExpr.forallE (lkStrName1 "mk") allQ piQ .default
  let q2 := LkExpr.app (.app (.const (lkStrName1 "Quot") [u]) (.bvar 1)) (.bvar 0)
  let betaTy := LkExpr.forallE (lkStrName1 "a") q2 (.sort .zero) .default
  .forallE (lkStrName1 "α") (.sort u)
    (.forallE (lkStrName1 "r") lkQuotRelTy
      (.forallE (lkStrName1 "β") betaTy piMk .implicit) .implicit)
    .implicit

/-- The 4 `LkQuotVal` / `LkConstInfo` constants installed by `lk_env_add_quot`. -/
@[expose] def lkQuotVal : LkQuotVal :=
  ⟨⟨lkStrName1 "Quot", [lkStrName1 "u"], lkQuotType⟩, .type⟩

@[expose] def lkQuotMkVal : LkQuotVal :=
  ⟨⟨lkStrName2 "Quot" "mk", [lkStrName1 "u"], lkQuotMkType⟩, .ctor⟩

@[expose] def lkQuotLiftVal : LkQuotVal :=
  ⟨⟨lkStrName2 "Quot" "lift", [lkStrName1 "u", lkStrName1 "v"], lkQuotLiftType⟩, .lift⟩

@[expose] def lkQuotIndVal : LkQuotVal :=
  ⟨⟨lkStrName2 "Quot" "ind", [lkStrName1 "u"], lkQuotIndType⟩, .ind⟩

/-- Pure model of `lk_quot_check_eq_type`. -/
@[expose] def lkQuotCheckEqTypePure (lkenv : LkEnv) : Bool :=
  match lkenv.find? (lkStrName1 "Eq") with
  | some (.inductInfo iv) =>
    match iv.toConstantVal.levelParams, iv.ctors with
    | [uEq], [reflNm] =>
      if (lkExpectedEqType uEq).eqv iv.toConstantVal.type then
        match lkenv.find? reflNm with
        | some rci =>
          match rci.levelParams with
          | [uRefl] => rci.type.eqv (lkExpectedEqReflType uRefl)
          | _ => false
        | none => false
      else false
    | _, _ => false
  | _ => false

/-- Pure model of `lk_env_add_quot` returning `Except Nat LkEnv`. -/
@[expose] def lkEnvAddQuotPure (lkenv : LkEnv) : Except Nat LkEnv :=
  if lkenv.quotInit then .ok lkenv
  else if !lkQuotCheckEqTypePure lkenv then .error 13
  else if lkenv.contains (lkStrName1 "Quot") || lkenv.contains (lkStrName2 "Quot" "mk") ||
      lkenv.contains (lkStrName2 "Quot" "lift") || lkenv.contains (lkStrName2 "Quot" "ind") then
    .error 2
  else
    let e1 : LkEnv :=
      { constants :=
          (lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
          (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
          (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
          (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants
        quotInit := true
        trustLevel := lkenv.trustLevel }
    .ok e1

/-- Monotonicity of `TrExprS` under environment extensions (`env.LE env'`, `lkenv` preserved). -/
theorem trExprS_mono_env {env env' : VEnv} {lkenv lkenv' : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (hle : env.LE env')
    (hlk : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci)
    (h : TrExprS env lkenv lps Δ e e') :
    TrExprS env' lkenv' lps Δ e e' := by
  induction h with
  | bvar hb => exact .bvar hb
  | fvar hf => exact .fvar hf
  | sort hs => exact .sort hs
  | const hc => exact .const hc
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ iht ihb => exact .forallE iht ihb
  | letE _ _ hty hval _ iht ihv ihb =>
    exact .letE iht ihv (hty.mono_env hle) (hval.mono_env hle) ihb
  | lit => exact .lit
  | mdata _ ih => exact .mdata ih
  | proj _ hty hpr ih =>
    obtain ⟨iv, cnm, cv, cci, ls, ps, is, uTy, rf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14⟩ := hpr
    exact .proj ih (hty.mono_env hle)
      ⟨iv, cnm, cv, cci, ls, ps, is, uTy, rf,
        hlk _ _ h1, h2, hlk _ _ h3, h4, h5, h6, hle.1 _ _ h7, h8, h9, h10, h11,
        h12.mono_env hle, h13.mono_env hle, h14.mono_env hle (fun hz => hz)⟩

private theorem lkLevel_zero_of_eq (u : LkLevel) (h : (u == .zero) = true) : u = .zero :=
  eq_of_beq h

private theorem trExprS_lkQuotRelTy (env : VEnv) (lkenv : LkEnv) (lps : List LkName)
    (T0 : VExpr) :
    TrExprS env lkenv lps (VLCtx.empty.pushLam none T0) lkQuotRelTy vQuotRelTy := by
  unfold lkQuotRelTy vQuotRelTy
  exact .forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl))

theorem trExprS_lkExpectedEqType (env : VEnv) (lkenv : LkEnv) (uName : LkName) :
    TrExprS env lkenv [uName] .empty (lkExpectedEqType uName) vEqType := by
  unfold lkExpectedEqType vEqType
  have hsu : lkLevelToVLevel [uName] (.param uName) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  exact .forallE (.sort hsu) (trExprS_lkQuotRelTy env lkenv [uName] (.sort (.param 0)))

theorem trExprS_lkExpectedEqReflType (env : VEnv) (lkenv : LkEnv) (uName : LkName) :
    TrExprS env lkenv [uName] .empty (lkExpectedEqReflType uName) vEqReflType := by
  unfold lkExpectedEqReflType vEqReflType
  have hsu : lkLevelToVLevel [uName] (.param uName) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  have hls : lkLevelsToVLevels [uName] [.param uName] = some [.param 0] := by
    simp [lkLevelsToVLevels, hsu]
  exact .forallE (.sort hsu)
    (.forallE (.bvar rfl)
      (.app (.app (.app (.const hls) (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))

theorem trExprS_lkQuotType (env : VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [lkStrName1 "u"] .empty lkQuotType vQuotType := by
  unfold lkQuotType vQuotType
  have hsu : lkLevelToVLevel [lkStrName1 "u"] (.param (lkStrName1 "u")) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  have hmax : lkLevelToVLevel [lkStrName1 "u"]
      (.max (.succ .zero) (.param (lkStrName1 "u"))) =
      some (.max (.succ .zero) (.param 0)) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  exact .forallE (.sort hsu)
    (.forallE (trExprS_lkQuotRelTy env lkenv [lkStrName1 "u"] (.sort (.param 0))) (.sort hmax))

theorem trExprS_lkQuotMkType (env : VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [lkStrName1 "u"] .empty lkQuotMkType vQuotMkType := by
  unfold lkQuotMkType vQuotMkType
  have hsu : lkLevelToVLevel [lkStrName1 "u"] (.param (lkStrName1 "u")) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  have hls : lkLevelsToVLevels [lkStrName1 "u"] [.param (lkStrName1 "u")] = some [.param 0] := by
    simp [lkLevelsToVLevels, hsu]
  exact .forallE (.sort hsu)
    (.forallE (trExprS_lkQuotRelTy env lkenv [lkStrName1 "u"] (.sort (.param 0)))
      (.forallE (.bvar rfl) (.app (.app (.const hls) (.bvar rfl)) (.bvar rfl))))

theorem trExprS_lkQuotLiftType (env : VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [lkStrName1 "u", lkStrName1 "v"] .empty lkQuotLiftType vQuotLiftType := by
  unfold lkQuotLiftType lkQuotLiftSanity vQuotLiftType vQuotLiftSanity
  have hne : (lkStrName1 "u" == lkStrName1 "v") = false :=
    beq_eq_false_iff_ne.mpr (lkStrName1_ne_of_ne (by decide))
  have hsu : lkLevelToVLevel [lkStrName1 "u", lkStrName1 "v"] (.param (lkStrName1 "u")) =
      some (.param 0) := by simp [lkLevelToVLevel, lkLookupParamIdx]
  have hsv : lkLevelToVLevel [lkStrName1 "u", lkStrName1 "v"] (.param (lkStrName1 "v")) =
      some (.param 1) := by simp [lkLevelToVLevel, lkLookupParamIdx, hne]
  have hlsu : lkLevelsToVLevels [lkStrName1 "u", lkStrName1 "v"] [.param (lkStrName1 "u")] =
      some [.param 0] := by simp [lkLevelsToVLevels, hsu]
  have hlsv : lkLevelsToVLevels [lkStrName1 "u", lkStrName1 "v"] [.param (lkStrName1 "v")] =
      some [.param 1] := by simp [lkLevelsToVLevels, hsv]
  exact .forallE (.sort hsu)
    (.forallE (trExprS_lkQuotRelTy env lkenv [lkStrName1 "u", lkStrName1 "v"] (.sort (.param 0)))
      (.forallE (.sort hsv)
        (.forallE (.forallE (.bvar rfl) (.bvar rfl))
          (.forallE
            (.forallE (.bvar rfl)
              (.forallE (.bvar rfl)
                (.forallE (.app (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl))
                  (.app (.app (.app (.const hlsv) (.bvar rfl))
                    (.app (.bvar rfl) (.bvar rfl)))
                    (.app (.bvar rfl) (.bvar rfl))))))
            (.forallE (.app (.app (.const hlsu) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))))))

theorem trExprS_lkQuotIndType (env : VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [lkStrName1 "u"] .empty lkQuotIndType vQuotIndType := by
  unfold lkQuotIndType vQuotIndType
  have hsu : lkLevelToVLevel [lkStrName1 "u"] (.param (lkStrName1 "u")) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  have hlsu : lkLevelsToVLevels [lkStrName1 "u"] [.param (lkStrName1 "u")] = some [.param 0] := by
    simp [lkLevelsToVLevels, hsu]
  exact .forallE (.sort hsu)
    (.forallE (trExprS_lkQuotRelTy env lkenv [lkStrName1 "u"] (.sort (.param 0)))
      (.forallE (.forallE (.app (.app (.const hlsu) (.bvar rfl)) (.bvar rfl)) (.sort rfl))
        (.forallE
          (.forallE (.bvar rfl)
            (.app (.bvar rfl)
              (.app (.app (.app (.const hlsu) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))))
          (.forallE (.app (.app (.const hlsu) (.bvar rfl)) (.bvar rfl))
            (.app (.bvar rfl) (.bvar rfl))))))

private theorem lkExpectedEqType_eqv_inv {uName : LkName} {e : LkExpr}
    (heqv : (lkExpectedEqType uName).eqv e = true) :
    ∃ n1 bi1 n2 bi2 n3 bi3, e = .forallE n1 (.sort (.param uName))
      (.forallE n2 (.bvar 0) (.forallE n3 (.bvar 1) (.sort .zero) bi3) bi2) bi1 := by
  unfold lkExpectedEqType lkQuotRelTy LkExpr.eqv at heqv
  cases e <;> try cases heqv
  rename_i n1 d1 b1 bi1
  simp only [LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true] at heqv
  obtain ⟨hd1, hb1⟩ := heqv; cases d1 <;> try cases hd1
  simp only [LkExpr.eqWith, beq_iff_eq] at hd1; subst hd1; cases b1 <;> try cases hb1
  rename_i n2 d2 b2 bi2
  simp only [LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hb1
  obtain ⟨hd2, hb2⟩ := hb1; cases d2 <;> try cases hd2
  simp only [LkExpr.eqWith, beq_iff_eq] at hd2; subst hd2; cases b2 <;> try cases hb2
  rename_i n3 d3 b3 bi3
  simp only [LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hb2
  obtain ⟨hd3, hb3⟩ := hb2; cases d3 <;> try cases hd3
  simp only [LkExpr.eqWith, beq_iff_eq] at hd3; subst hd3; cases b3 <;> try cases hb3
  simp only [LkExpr.eqWith, beq_iff_eq] at hb3; subst hb3; exact ⟨n1, bi1, n2, bi2, n3, bi3, rfl⟩

private theorem lkExpectedEqReflType_eqv_inv {uName : LkName} {e : LkExpr}
    (heqv : e.eqv (lkExpectedEqReflType uName) = true) :
    ∃ n1 bi1 n2 bi2, e = .forallE n1 (.sort (.param uName)) (.forallE n2 (.bvar 0)
      (.app (.app (.app (.const (lkStrName1 "Eq") [.param uName]) (.bvar 1)) (.bvar 0))
        (.bvar 0)) bi2) bi1 := by
  unfold lkExpectedEqReflType LkExpr.eqv at heqv; cases e <;> try cases heqv
  rename_i n1 d1 b1 bi1
  simp only [LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true] at heqv
  obtain ⟨hd1, hb1⟩ := heqv; cases d1 <;> try cases hd1
  simp only [LkExpr.eqWith, beq_iff_eq] at hd1; subst hd1
  cases b1 <;> try (simp [LkExpr.eqWith] at hb1; done)
  rename_i n2 d2 b2 bi2
  simp only [LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hb1
  obtain ⟨hd2, hb2⟩ := hb1; cases d2 <;> try (simp [LkExpr.eqWith] at hd2; done)
  simp only [LkExpr.eqWith, beq_iff_eq] at hd2; subst hd2
  cases b2 <;> try (simp [LkExpr.eqWith] at hb2; done)
  rename_i f1 a1; simp only [LkExpr.eqWith, Bool.and_eq_true] at hb2; obtain ⟨hf1, ha1⟩ := hb2
  cases a1 <;> try (simp [LkExpr.eqWith] at ha1; done)
  simp only [LkExpr.eqWith, beq_iff_eq] at ha1; subst ha1
  cases f1 <;> try (simp [LkExpr.eqWith] at hf1; done)
  rename_i f2 a2; simp only [LkExpr.eqWith, Bool.and_eq_true] at hf1; obtain ⟨hf2, ha2⟩ := hf1
  cases a2 <;> try (simp [LkExpr.eqWith] at ha2; done)
  simp only [LkExpr.eqWith, beq_iff_eq] at ha2; subst ha2
  cases f2 <;> try (simp [LkExpr.eqWith] at hf2; done)
  rename_i f3 a3; simp only [LkExpr.eqWith, Bool.and_eq_true] at hf2; obtain ⟨hf3, ha3⟩ := hf2
  cases a3 <;> try (simp [LkExpr.eqWith] at ha3; done)
  simp only [LkExpr.eqWith, beq_iff_eq] at ha3; subst ha3
  cases f3 <;> try (simp [LkExpr.eqWith] at hf3; done)
  simp only [LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at hf3
  obtain ⟨hcnm, hcus⟩ := hf3; subst hcnm hcus; exact ⟨n1, bi1, n2, bi2, rfl⟩

theorem trExprS_of_eqv_lkExpectedEqType {env : VEnv} {lkenv : LkEnv} {uName : LkName} {e : LkExpr}
    (heqv : (lkExpectedEqType uName).eqv e = true) :
    TrExprS env lkenv [uName] .empty e vEqType := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lkExpectedEqType_eqv_inv heqv
  have hsu : lkLevelToVLevel [uName] (.param uName) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  exact .forallE (.sort hsu) (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl)))

theorem trExprS_of_eqv_lkExpectedEqReflType {env : VEnv} {lkenv : LkEnv} {uName : LkName}
    {e : LkExpr} (heqv : e.eqv (lkExpectedEqReflType uName) = true) :
    TrExprS env lkenv [uName] .empty e vEqReflType := by
  obtain ⟨_, _, _, _, rfl⟩ := lkExpectedEqReflType_eqv_inv heqv
  have hsu : lkLevelToVLevel [uName] (.param uName) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  have hls : lkLevelsToVLevels [uName] [.param uName] = some [.param 0] := by
    simp [lkLevelsToVLevels, hsu]
  exact .forallE (.sort hsu)
    (.forallE (.bvar rfl) (.app (.app (.app (.const hls) (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))

theorem trExprS_eq_vEqType {env : VEnv} {lkenv : LkEnv} {uName : LkName} {e : LkExpr} {v : VExpr}
    (heqv : (lkExpectedEqType uName).eqv e = true)
    (htr : TrExprS env lkenv [uName] .empty e v) : v = vEqType := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lkExpectedEqType_eqv_inv heqv
  cases htr; rename_i h1 h2; cases h1; rename_i hs1
  simp [lkLevelToVLevel, lkLookupParamIdx] at hs1; subst hs1
  cases h2; rename_i h3 h4; cases h3; rename_i hb3
  simp [VLCtx.lookupBVar, VLCtx.pushLam, VLCtx.empty, vLCtxLookupBVar] at hb3; subst hb3
  cases h4; rename_i h5 h6; cases h5; rename_i hb5
  simp [VLCtx.lookupBVar, VLCtx.pushLam, VLCtx.empty, vLCtxLookupBVar] at hb5; subst hb5
  cases h6; rename_i hs6; simp [lkLevelToVLevel] at hs6; subst hs6; rfl

theorem trExprS_eq_vEqReflType {env : VEnv} {lkenv : LkEnv} {uName : LkName} {e : LkExpr}
    {v : VExpr} (heqv : e.eqv (lkExpectedEqReflType uName) = true)
    (htr : TrExprS env lkenv [uName] .empty e v) : v = vEqReflType := by
  obtain ⟨_, _, _, _, rfl⟩ := lkExpectedEqReflType_eqv_inv heqv
  cases htr; rename_i h1 h2; cases h1; rename_i hs1
  simp [lkLevelToVLevel, lkLookupParamIdx] at hs1; subst hs1
  cases h2; rename_i h3 h4; cases h3; rename_i hb3
  simp [VLCtx.lookupBVar, VLCtx.pushLam, VLCtx.empty, vLCtxLookupBVar] at hb3; subst hb3
  cases h4; rename_i hf1 ha1; cases ha1; rename_i hba1
  simp [VLCtx.lookupBVar, VLCtx.pushLam, VLCtx.empty, vLCtxLookupBVar] at hba1; subst hba1
  cases hf1; rename_i hf2 ha2; cases ha2; rename_i hba2
  simp [VLCtx.lookupBVar, VLCtx.pushLam, VLCtx.empty, vLCtxLookupBVar] at hba2; subst hba2
  cases hf2; rename_i hf3 ha3; cases ha3; rename_i hba3
  simp [VLCtx.lookupBVar, VLCtx.pushLam, VLCtx.empty, vLCtxLookupBVar] at hba3; subst hba3
  cases hf3; rename_i hcs
  simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx] at hcs; subst hcs; rfl

/-! ## 2. Constructive `VEnv.IsType` & `Spec/{Quot,TrEnv}` Bridge Theorems -/

private theorem vBvarTy {env : VEnv} {U i : Nat} {Γ : List VExpr} {A T : VExpr}
    (hg : Γ[i]? = some A) (he : T = A.liftN (i + 1) 0) : env.HasType U Γ (.bvar i) T :=
  VEnv.HasType.bvar ((VLookup.iff_getElem? Γ i T).mpr ⟨A, hg, he⟩)

private theorem vQuotRelTy_hasType (env : VEnv) (U : Nat) :
    env.HasType U [.sort (.param 0)] vQuotRelTy
      (.sort (.imax (.param 0) (.imax (.param 0) (.succ .zero)))) :=
  VEnv.HasType.forallE (vBvarTy rfl rfl)
    (VEnv.HasType.forallE (vBvarTy rfl rfl) (VEnv.HasType.sort trivial))

theorem vQuotType_isType (env : VEnv) : env.IsType 1 [] vQuotType :=
  let h01 : VLevel.WF 1 (.param 0) := Nat.zero_lt_one
  ⟨_, VEnv.HasType.forallE (VEnv.HasType.sort h01)
    (VEnv.HasType.forallE (vQuotRelTy_hasType env 1) (VEnv.HasType.sort ⟨trivial, h01⟩))⟩

private theorem vQuotApp_hasType {env : VEnv} {U : Nat} {Γ : List VExpr}
    (hU : 0 < U) (hQ : env.constants vNameQuot = some ⟨1, vQuotType⟩) {a r : VExpr}
    (ha : env.HasType U Γ a (.sort (.param 0)))
    (hr : env.HasType U Γ r (.forallE a (.forallE (a.liftN 1 0) (.sort .zero)))) :
    env.HasType U Γ (VExpr.apps (.const vNameQuot [.param 0]) [a, r])
      (.sort (.max (.succ .zero) (.param 0))) := by
  have hqc : env.HasType U Γ (.const vNameQuot [.param 0]) vQuotType :=
    VEnv.HasType.const hQ rfl (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact hU)
  have h1 := VEnv.HasType.app hqc ha
  rw [show (VExpr.forallE vQuotRelTy (.sort (.max (.succ .zero) (.param 0)))).inst a 0 =
        .forallE (.forallE a (.forallE (a.liftN 1 0) (.sort .zero)))
          (.sort (.max (.succ .zero) (.param 0))) by
        simp [vQuotRelTy, VExpr.inst, VExpr.liftN_zero]] at h1
  simpa [VExpr.apps, VExpr.inst] using VEnv.HasType.app h1 hr

theorem vQuotMkType_isType {env : VEnv} (hQ : env.constants vNameQuot = some ⟨1, vQuotType⟩) :
    env.IsType 1 [] vQuotMkType :=
  let Γ3 : List VExpr := [.bvar 1, vQuotRelTy, .sort (.param 0)]
  ⟨_, VEnv.HasType.forallE (VEnv.HasType.sort Nat.zero_lt_one)
    (VEnv.HasType.forallE (vQuotRelTy_hasType env 1) (VEnv.HasType.forallE (vBvarTy rfl rfl)
      (vQuotApp_hasType Nat.zero_lt_one hQ (vBvarTy (Γ := Γ3) (i := 2) rfl rfl)
        (vBvarTy (Γ := Γ3) (i := 1) rfl rfl))))⟩

theorem vQuotLiftType_isType {env : VEnv}
    (hEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hQ : env.constants vNameQuot = some ⟨1, vQuotType⟩) : env.IsType 2 [] vQuotLiftType := by
  have h02 : VLevel.WF 2 (.param 0) := by change 0 < 2; omega
  have h12 : VLevel.WF 2 (.param 1) := by change 1 < 2; omega
  let Γ2 : List VExpr := [vQuotRelTy, .sort (.param 0)]
  let Γ3 : List VExpr := (.sort (.param 1)) :: Γ2
  let fTy : VExpr := .forallE (.bvar 2) (.bvar 1); let Γ4 : List VExpr := fTy :: Γ3
  have hSan : env.HasType 2 Γ4 vQuotLiftSanity
      (.sort (.imax (.param 0) (.imax (.param 0) (.imax .zero .zero)))) := by
    let Γ5 := (.bvar 3) :: Γ4; let Γ6 := (.bvar 4) :: Γ5
    have hr6 : env.HasType 2 Γ6 (.bvar 4) (.forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero))) :=
      vBvarTy rfl rfl
    have hrab : env.HasType 2 Γ6 (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0]) (.sort .zero) :=
      VEnv.HasType.app (VEnv.HasType.app hr6 (vBvarTy rfl rfl)) (vBvarTy rfl rfl)
    let Γ7 := (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0]) :: Γ6
    have heqc : env.HasType 2 Γ7 (.const vNameEq [.param 1]) (vEqType.instL [.param 1]) :=
      VEnv.HasType.const hEq rfl (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact h12)
    have hf7 : env.HasType 2 Γ7 (.bvar 3) (.forallE (.bvar 6) (.bvar 5)) := vBvarTy rfl rfl
    have heq1 : env.HasType 2 Γ7 (.app (.const vNameEq [.param 1]) (.bvar 4))
        (vQuotRelTy.inst (.bvar 4)) :=
      VEnv.HasType.app (by simpa [vEqType, vQuotRelTy, VExpr.instL, VLevel.inst] using heqc)
        (by simpa [VExpr.liftN] using vBvarTy (Γ := Γ7) (i := 4) rfl rfl)
    have heq2 : env.HasType 2 Γ7
        (.app (.app (.const vNameEq [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
        (.forallE (.bvar 4) (.sort .zero)) :=
      VEnv.HasType.app (by simpa [vQuotRelTy, VExpr.inst, VExpr.liftN] using heq1)
        (VEnv.HasType.app hf7 (vBvarTy rfl rfl))
    exact VEnv.HasType.forallE (vBvarTy rfl rfl) (VEnv.HasType.forallE (vBvarTy rfl rfl)
      (VEnv.HasType.forallE hrab (VEnv.HasType.app heq2 (VEnv.HasType.app hf7 (vBvarTy rfl rfl)))))
  let Γ5' : List VExpr := vQuotLiftSanity :: Γ4
  have hQ5 := vQuotApp_hasType (U := 2) (by decide) hQ (vBvarTy (Γ := Γ5') (i := 4) rfl rfl)
    (vBvarTy (Γ := Γ5') (i := 3) rfl rfl)
  exact ⟨_, VEnv.HasType.forallE (VEnv.HasType.sort h02) (VEnv.HasType.forallE
    (vQuotRelTy_hasType env 2) (VEnv.HasType.forallE (VEnv.HasType.sort h12)
      (VEnv.HasType.forallE (VEnv.HasType.forallE (vBvarTy rfl rfl) (vBvarTy rfl rfl))
        (VEnv.HasType.forallE hSan (VEnv.HasType.forallE hQ5 (vBvarTy rfl rfl))))))⟩

theorem vQuotIndType_isType {env : VEnv}
    (hQ : env.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hMk : env.constants vNameQuotMk = some ⟨1, vQuotMkType⟩) : env.IsType 1 [] vQuotIndType := by
  have h01 : VLevel.WF 1 (.param 0) := Nat.zero_lt_one
  let Γ2 : List VExpr := [vQuotRelTy, .sort (.param 0)]
  let q2 := VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]
  have hQ2 := vQuotApp_hasType (U := 1) Nat.zero_lt_one hQ (vBvarTy (Γ := Γ2) (i := 1) rfl rfl)
    (vBvarTy (Γ := Γ2) (i := 0) rfl rfl)
  let Γ3 : List VExpr := (VExpr.forallE q2 (.sort .zero)) :: Γ2
  let mkApp4 := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0]
  let allQuot := VExpr.forallE (.bvar 2) (.app (.bvar 1) mkApp4)
  have hAllQ : env.HasType 1 Γ3 allQuot (.sort (.imax (.param 0) .zero)) := by
    let Γ4 := (.bvar 2) :: Γ3
    have hmkc : env.HasType 1 Γ4 (.const vNameQuotMk [.param 0]) (vQuotMkType.instL [.param 0]) :=
      VEnv.HasType.const hMk rfl (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact h01)
    have hm1 : env.HasType 1 Γ4 (.app (.const vNameQuotMk [.param 0]) (.bvar 3))
        ((VExpr.forallE vQuotRelTy (.forallE (.bvar 1)
          (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1]))).inst (.bvar 3)) :=
      VEnv.HasType.app
        (by simpa [vQuotMkType, vQuotRelTy, VExpr.apps, VExpr.instL, VLevel.inst] using hmkc)
        (by simpa [VExpr.liftN] using vBvarTy (Γ := Γ4) (i := 3) rfl rfl)
    have hm2 : env.HasType 1 Γ4 (.app (.app (.const vNameQuotMk [.param 0]) (.bvar 3)) (.bvar 2))
        (.forallE (.bvar 3) (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3])) :=
      VEnv.HasType.app (by simpa [vQuotRelTy, VExpr.inst, VExpr.liftN] using hm1)
        (by simpa [vQuotRelTy, VExpr.liftN] using vBvarTy (Γ := Γ4) (i := 2) rfl rfl)
    have hβ4 : env.HasType 1 Γ4 (.bvar 1)
        (.forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]) (.sort .zero)) :=
      vBvarTy rfl rfl
    exact VEnv.HasType.forallE (vBvarTy rfl rfl)
      (VEnv.HasType.app hβ4 (VEnv.HasType.app hm2 (vBvarTy rfl rfl)))
  let Γ4' : List VExpr := allQuot :: Γ3
  have hQ4 := vQuotApp_hasType (U := 1) Nat.zero_lt_one hQ (vBvarTy (Γ := Γ4') (i := 3) rfl rfl)
    (vBvarTy (Γ := Γ4') (i := 2) rfl rfl)
  let Γ5' := (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]) :: Γ4'
  have hβ5 : env.HasType 1 Γ5' (.bvar 2)
      (.forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]) (.sort .zero)) :=
    vBvarTy rfl rfl
  exact ⟨_, VEnv.HasType.forallE (VEnv.HasType.sort h01) (VEnv.HasType.forallE
    (vQuotRelTy_hasType env 1) (VEnv.HasType.forallE (VEnv.HasType.forallE hQ2
      (VEnv.HasType.sort trivial)) (VEnv.HasType.forallE hAllQ
        (VEnv.HasType.forallE hQ4 (VEnv.HasType.app hβ5 (vBvarTy rfl rfl))))))⟩

/-- Idempotence of `lkEnvAddQuotPure` when `lkenv.quotInit = true`. -/
theorem lkEnvAddQuotPure_idempotent {lkenv : LkEnv} {env : VEnv}
    (hqi : lkenv.quotInit = true) (htr : TrEnv' lkenv env) :
    lkEnvAddQuotPure lkenv = .ok lkenv ∧ AddQuot lkenv env lkenv env ∧ TrEnv' lkenv env := by
  refine ⟨by simp [lkEnvAddQuotPure, hqi], Or.inl ⟨hqi, rfl, rfl⟩, htr⟩

/-- Main pure soundness bridge from `lkEnvAddQuotPure` to `Spec/Quot.lean` (`VEnv.addQuot`,
`QuotPrecond`, `QuotInitialized`) and `Spec/TrEnv.lean` (`AddQuot`, `TrEnv'`,
`AddLkDecl.preserves_wf_safe`)! -/
theorem lkEnvAddQuotPure_sound_trEnv {lkenv lkenv' : LkEnv} {env : VEnv}
    (htr : TrEnv' lkenv env)
    (hqi : lkenv.quotInit = false)
    (hReflName : ∀ iv, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
      iv.ctors = [lkStrName2 "Eq" "refl"])
    (hFreshEnv : env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
      env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none)
    (hok : lkEnvAddQuotPure lkenv = .ok lkenv') :
    QuotPrecond env ∧
    VEnv.AddDecl env .quot env.addQuot ∧
    AddQuot lkenv env lkenv' env.addQuot ∧
    TrEnv' lkenv' env.addQuot ∧
    env.addQuot.WF ∧ env.LE env.addQuot := by
  unfold lkEnvAddQuotPure at hok; simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hok
  cases hchk : lkQuotCheckEqTypePure lkenv; · simp [hchk] at hok
  simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hdup : lkenv.contains (lkStrName1 "Quot") || lkenv.contains (lkStrName2 "Quot" "mk") ||
      lkenv.contains (lkStrName2 "Quot" "lift") || lkenv.contains (lkStrName2 "Quot" "ind")
  · simp [hdup] at hok
  simp only [hdup, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
  have hdupF := Bool.eq_false_iff.mpr hdup
  simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hdupF
  obtain ⟨⟨⟨hqFresh, hmkFresh⟩, hliftFresh⟩, hindFresh⟩ := hdupF
  unfold lkQuotCheckEqTypePure at hchk
  cases hEqF : lkenv.find? (lkStrName1 "Eq") with
  | none => simp [hEqF] at hchk
  | some eqCi =>
  cases eqCi with
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | ctorInfo _ | recInfo _ =>
    simp [hEqF] at hchk
  | inductInfo iv =>
  simp only [hEqF, hReflName iv hEqF] at hchk
  cases hlps : iv.toConstantVal.levelParams with
  | nil => simp [hlps] at hchk
  | cons uEq tlEq =>
  cases tlEq with | cons _ _ => simp [hlps] at hchk | nil =>
  simp only [hlps] at hchk
  cases heq1 : (lkExpectedEqType uEq).eqv iv.toConstantVal.type; · simp [heq1] at hchk
  simp only [heq1, ↓reduceIte] at hchk
  cases hReflF : lkenv.find? (lkStrName2 "Eq" "refl") with
  | none => simp [hReflF] at hchk
  | some rci =>
  simp only [hReflF] at hchk
  cases hrlps : rci.levelParams with
  | nil => simp [hrlps] at hchk
  | cons uRefl tlRefl =>
  cases tlRefl with | cons _ _ => simp [hrlps] at hchk | nil =>
  simp only [hrlps] at hchk
  obtain ⟨vcEq, hvcEq, _, hEqU, hEqTr, _⟩ := htr.consts_tr _ _ hEqF
  obtain ⟨vcR, hvcR, _, hRU, hRTr, _⟩ := htr.consts_tr _ _ hReflF
  dsimp only [LkConstInfo.toConstantVal] at hEqU hEqTr; rw [hlps] at hEqU hEqTr
  have hEqTyEq : vcEq.type = vEqType := trExprS_eq_vEqType heq1 hEqTr
  have hlpR : rci.toConstantVal.levelParams = [uRefl] := hrlps
  rw [hlpR] at hRU hRTr
  have hRTyEq : vcR.type = vEqReflType := trExprS_eq_vEqReflType hchk hRTr
  have hPre : QuotPrecond env :=
    ⟨by cases vcEq; simp only at hEqU hEqTyEq; subst hEqU hEqTyEq; exact hvcEq,
     by cases vcR; simp only at hRU hRTyEq; subst hRU hRTyEq; exact hvcR,
     hFreshEnv.1, hFreshEnv.2.1, hFreshEnv.2.2.1, hFreshEnv.2.2.2⟩
  have hAddV : VEnv.AddDecl env .quot env.addQuot := .quot hPre
  have hLE : env.LE env.addQuot := hAddV.le
  have hQI : QuotInitialized env.addQuot := VEnv.quotInitialized_addQuot env
  have hPresLk : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci := by
    intro nm ci hf; subst hok
    have hne : ∀ s, lkenv.find? s = none → (s == nm) = false := fun s hs =>
      beq_eq_false_iff_ne.mpr fun h => by subst h; rw [hs] at hf; cases hf
    unfold LkEnv.find? at hf ⊢
    simp only [List.find?_cons, hne _ hindFresh, hne _ hliftFresh, hne _ hmkFresh, hne _ hqFresh]
    exact hf
  have hNd1 : ([lkStrName1 "u"] : List LkName).Nodup := by simp [List.Nodup]
  have hNd2 : ([lkStrName1 "u", lkStrName1 "v"] : List LkName).Nodup := by
    simp [List.Nodup, lkStrName1_ne_of_ne (by decide : "u" ≠ "v")]
  have hQTr : TrConstVal env.addQuot lkenv' lkQuotVal.toConstantVal ⟨1, vQuotType⟩ :=
    ⟨hNd1, rfl, trExprS_lkQuotType _ _, vQuotType_isType _⟩
  have hMkTr : TrConstVal env.addQuot lkenv' lkQuotMkVal.toConstantVal ⟨1, vQuotMkType⟩ :=
    ⟨hNd1, rfl, trExprS_lkQuotMkType _ _, vQuotMkType_isType hQI.1⟩
  have hLiftTr : TrConstVal env.addQuot lkenv' lkQuotLiftVal.toConstantVal ⟨2, vQuotLiftType⟩ :=
    ⟨hNd2, rfl, trExprS_lkQuotLiftType _ _, vQuotLiftType_isType (hLE.1 _ _ hPre.1) hQI.1⟩
  have hIndTr : TrConstVal env.addQuot lkenv' lkQuotIndVal.toConstantVal ⟨1, vQuotIndType⟩ :=
    ⟨hNd1, rfl, trExprS_lkQuotIndType _ _, vQuotIndType_isType hQI.1 hQI.2.1⟩
  have hAddQ : AddQuot lkenv env lkenv' env.addQuot := by
    have hIQ := beq_eq_false_iff_ne.mpr (lkStrName2_ne_mkStr1 "Quot" "ind" "Quot")
    have hLQ := beq_eq_false_iff_ne.mpr (lkStrName2_ne_mkStr1 "Quot" "lift" "Quot")
    have hMQ := beq_eq_false_iff_ne.mpr (lkStrName2_ne_mkStr1 "Quot" "mk" "Quot")
    have hIM : (lkStrName2 "Quot" "ind" == lkStrName2 "Quot" "mk") = false :=
      beq_eq_false_iff_ne.mpr (lkStrName2_ne_of_snd_ne (by decide))
    have hLM : (lkStrName2 "Quot" "lift" == lkStrName2 "Quot" "mk") = false :=
      beq_eq_false_iff_ne.mpr (lkStrName2_ne_of_snd_ne (by decide))
    have hIL : (lkStrName2 "Quot" "ind" == lkStrName2 "Quot" "lift") = false :=
      beq_eq_false_iff_ne.mpr (lkStrName2_ne_of_snd_ne (by decide))
    right; refine ⟨hqi, hAddV, by rw [← hok], by rw [← hok], hPresLk,
      ⟨lkQuotVal, ?_, rfl, hQTr⟩, ⟨lkQuotMkVal, ?_, rfl, hMkTr⟩,
      ⟨lkQuotLiftVal, ?_, rfl, hLiftTr⟩, ⟨lkQuotIndVal, ?_, rfl, hIndTr⟩⟩ <;>
    (subst hok; unfold LkEnv.find?
     simp only [List.find?_cons, hIQ, hLQ, hMQ, hIM, hLM, hIL, beq_self_eq_true, Option.map_some])
  have hWfLe := AddLkDecl.preserves_wf_safe htr.env_wf (decl := .quotDecl) trivial hAddQ
  refine ⟨hPre, hAddV, hAddQ, ⟨hWfLe.1, ?_, fun _ => hQI, ?_⟩, hWfLe.1, hWfLe.2⟩
  · intro nm ci hf; subst hok; unfold LkEnv.find? at hf
    by_cases c1 : lkStrName2 "Quot" "ind" = nm
    · subst c1; simp at hf; subst hf; exact ⟨⟨1, vQuotIndType⟩, hQI.2.2.2.1, hIndTr⟩
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr c1] at hf
    by_cases c2 : lkStrName2 "Quot" "lift" = nm
    · subst c2; simp at hf; subst hf; exact ⟨⟨2, vQuotLiftType⟩, hQI.2.2.1, hLiftTr⟩
    simp only [beq_eq_false_iff_ne.mpr c2] at hf
    by_cases c3 : lkStrName2 "Quot" "mk" = nm
    · subst c3; simp at hf; subst hf; exact ⟨⟨1, vQuotMkType⟩, hQI.2.1, hMkTr⟩
    simp only [beq_eq_false_iff_ne.mpr c3] at hf
    by_cases c4 : lkStrName1 "Quot" = nm
    · subst c4; simp at hf; subst hf; exact ⟨⟨1, vQuotType⟩, hQI.1, hQTr⟩
    simp only [beq_eq_false_iff_ne.mpr c4] at hf
    obtain ⟨vc, hvc, hnd, huv, htrE, u, hu⟩ := htr.consts_tr nm ci hf
    exact ⟨vc, hLE.1 _ _ hvc, hnd, huv, trExprS_mono_env hLE hPresLk htrE, u, hu.mono_env hLE⟩
  · intro nm dv hfd hs; unfold LkEnv.findDefn? LkEnv.find? at hfd; subst hok
    by_cases c1 : lkStrName2 "Quot" "ind" = nm; · subst c1; simp at hfd
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr c1] at hfd
    by_cases c2 : lkStrName2 "Quot" "lift" = nm; · subst c2; simp at hfd
    simp only [beq_eq_false_iff_ne.mpr c2] at hfd
    by_cases c3 : lkStrName2 "Quot" "mk" = nm; · subst c3; simp at hfd
    simp only [beq_eq_false_iff_ne.mpr c3] at hfd
    by_cases c4 : lkStrName1 "Quot" = nm; · subst c4; simp at hfd
    simp only [beq_eq_false_iff_ne.mpr c4] at hfd
    obtain ⟨vc, val', hvc, htrV, hdeq⟩ := htr.defns_tr nm dv hfd hs
    exact ⟨vc, val', hLE.1 _ _ hvc, trExprS_mono_env hLE hPresLk htrV, hdeq.mono_env hLE⟩

/-! ## 3. FrameCalc WP Specs & Proofs for All `17` `lkQuotBuild_fns` + Closed `ModuleOk` -/

abbrev SpecMono {as bs : List Ty} (S : Spec as bs) : Prop :=
  ∀ xs m Q1 Q2 X1 X2, S xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') → S xs m Q2 X2

/-- Flat CPS sequencing helper (zero rightward drift, `XPost := False`). -/
@[expose] def lkCps {as bs : List Ty} (S : Spec as bs) (xs : Tup Val as)
    (k : Post bs) (m : Mem 64) : Prop :=
  S xs m k (fun _ _ _ _ => False)

theorem wp_call_m {Γ : Env} {as bs rs : List Ty} {hint : InlineHint} {f : Sym}
    {S : Spec as bs} (hS : Γ.Has f S) (hM : SpecMono S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : lkCps S (vals args) Q' m)
    (hcont : ∀ r m', Q' r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ (hM _ _ _ _ _ _ hpre hcont), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

/-- Pure mapping matching `lk_quot_err_of_env_rc`. -/
@[expose] def lkQuotErrOfEnvRc (rc : BitVec 32) : BitVec 32 :=
  if rc = 0#32 then 0#32
  else if rc = 2#32 then 2#32
  else if rc = 1#32 then 15#32
  else 13#32

@[expose] def lkQuotErrOfEnvRcSpec : Spec [i32] [i32] :=
  fun (rc, ()) m Q _ => Q (lkQuotErrOfEnvRc rc, ()) m

@[expose] def lkQuotMkLpsUVSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmU, nmV, ()) m Q _ =>
    lkCps lkIncSpec (nmV, ()) (fun () =>
    lkCps lkListConsSpec (rt, nmV, 1#64, ()) (fun (tl, ()) m1 =>
      if tl = 0#64 then Q (0#64, ()) m1
      else lkCps lkIncSpec (nmU, ()) (fun () =>
        lkCps lkListConsSpec (rt, nmU, tl, ()) Q) m1)) m

/-- Reverse-order RAII `lk_dec` unwinding chain for `c0++1` 8B `.regHandle` locals. -/
@[expose] def lkDecList (rt : BitVec 64) : List (BitVec 64) → Post [] → Mem 64 → Prop
  | [], Q, m => Q () m
  | o :: os, Q, m => lkCps lkDecCoreSpec (rt, o, ()) (fun _ m' => lkDecList rt os Q m') m

@[expose] def lkQuotMkNameSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, pre, spec, ()) m Q _ =>
    let blen := spec >>> 48
    let ulen := (spec >>> 32) &&& 0xFFFF#64
    let rawB := spec &&& 0xFFFFFFFF#64
    if 4 < blen.toNat then Q (0#64, ()) m
    else
      let sz := blen + 1#64
      let total := 32 + sz.toNat
      ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
        (∀ m1, MultiMayOom regs total →
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 → Q (0#64, ()) m1) ∧
        (∀ s m1,
          (∃ (regs1 : List RegionEntry) (cap1 : Nat),
            SameRegionsGeom regs regs1 ∧ s ≠ 0#64 ∧ s.toNat % 16 = 0 ∧
            isTaggedScalar s = false ∧ total ≤ cap1 ∧ cap1 = allocCap total ∧ live s = none ∧
            (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
             lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
             LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
             cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) sz ⋆ cell64 (s + 24#64) ulen ⋆
             bytes (s + 32#64) (lkQuotPackedBytes blen.toNat rawB ++ [0]) ⋆
             region (s + BitVec.ofNat 64 (32 + sz.toNat)) (cap1 - (32 + sz.toNat)) ⋆ R) m1) →
          lkCps lkIncSpec (pre, ()) (fun () =>
          lkCps lkNameMkStrSpec (rt, pre, s, ()) Q) m1)

@[expose] def lkQuotMkAppSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, f, a, ()) m Q _ =>
    if f = 0#64 ∨ a = 0#64 then
      lkCps lkDecCoreSpec (rt, f, ()) (fun _ =>
      lkCps lkDecCoreSpec (rt, a, ()) (fun _ m2 => Q (0#64, ()) m2)) m
    else lkCps lkExprMkAppSpec (rt, f, a, ()) Q m

@[expose] def lkQuotMkApp2Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, f, a, b, ()) m Q _ =>
    lkCps lkQuotMkAppSpec (rt, f, a, ()) (fun (fa, ()) =>
    lkCps lkQuotMkAppSpec (rt, fa, b, ()) Q) m

@[expose] def lkQuotMkApp3Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, f, a, b, c, ()) m Q _ =>
    lkCps lkQuotMkApp2Spec (rt, f, a, b, ()) (fun (fab, ()) =>
    lkCps lkQuotMkAppSpec (rt, fab, c, ()) Q) m

@[expose] def lkQuotMkForallSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nmSpec, dom, body, bi, ()) m Q _ =>
    if dom = 0#64 ∨ body = 0#64 then
      lkCps lkDecCoreSpec (rt, dom, ()) (fun _ =>
      lkCps lkDecCoreSpec (rt, body, ()) (fun _ m2 => Q (0#64, ()) m2)) m
    else
      lkCps lkQuotMkNameSpec (rt, 1#64, nmSpec, ()) (fun (nm, ()) m1 =>
        if nm = 0#64 then
          lkCps lkDecCoreSpec (rt, dom, ()) (fun _ =>
          lkCps lkDecCoreSpec (rt, body, ()) (fun _ m3 => Q (0#64, ()) m3)) m1
        else lkCps (lkExprMkBinderSpec 7 31#32) (rt, nm, dom, body, bi, ()) Q m1) m

@[expose] def lkQuotMkConst1Spec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nm, lvl, ()) m Q _ =>
    lkCps lkIncSpec (lvl, ()) (fun () =>
    lkCps lkListConsSpec (rt, lvl, 1#64, ()) (fun (us, ()) m2 =>
      if us = 0#64 then Q (0#64, ()) m2
      else lkCps lkIncSpec (nm, ()) (fun () =>
        lkCps lkExprMkConstSpec (rt, nm, us, ()) Q) m2)) m

@[expose] def lkQuotMkRelTySpec : Spec [i64] [i64] :=
  fun (rt, ()) m Q _ =>
    lkCps lkExprMkSortSpec (rt, 1#64, ()) (fun (prop, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 1#64, ()) (fun (b1, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, b1, prop, 0#32, ()) (fun (inner, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 0#64, ()) (fun (b0, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, b0, inner, 0#32, ()) Q)))) m

@[expose] def lkQuotMkExpectedEqTypeSpec : Spec [i64, i64] [i64] :=
  fun (rt, uName, ()) m Q _ =>
    lkCps lkIncSpec (uName, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, uName, ()) (fun (u, ()) m2 =>
      if u = 0#64 then Q (0#64, ()) m2
      else lkCps lkExprMkSortSpec (rt, u, ()) (fun (su, ()) =>
        lkCps lkQuotMkRelTySpec (rt, ()) (fun (rel, ()) =>
        lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, rel, 1#32, ()) Q)) m2)) m

@[expose] def lkQuotMkExpectedEqReflTypeSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmEq, uName, ()) m Q _ =>
    lkCps lkIncSpec (uName, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, uName, ()) (fun (u, ()) m2 =>
      if u = 0#64 then Q (0#64, ()) m2
      else lkCps lkQuotMkConst1Spec (rt, nmEq, u, ()) (fun (eqU, ()) =>
        lkCps lkExprMkBVarSpec (rt, lkBox 1#64, ()) (fun (b1, ()) =>
        lkCps lkExprMkBVarSpec (rt, lkBox 0#64, ()) (fun (b0a, ()) =>
        lkCps lkExprMkBVarSpec (rt, lkBox 0#64, ()) (fun (b0b, ()) =>
        lkCps lkQuotMkApp3Spec (rt, eqU, b1, b0a, b0b, ()) (fun (body, ()) =>
        lkCps lkExprMkBVarSpec (rt, lkBox 0#64, ()) (fun (aTy, ()) =>
        lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, aTy, body, 0#32, ()) (fun (piA, ()) =>
        lkCps lkExprMkSortSpec (rt, u, ()) (fun (su, ()) =>
        lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, piA, 1#32, ()) Q)))))))) m2)) m

@[expose] def lkQuotMkTypeSpec : Spec [i64, i64] [i64] :=
  fun (rt, lvlU, ()) m Q _ =>
    lkCps Core.ProofsCoreAlgLevel.lkLevelMkOneSpec (rt, ()) (fun (one, ()) m1 =>
      if one = 0#64 then Q (0#64, ()) m1
      else lkCps lkIncSpec (lvlU, ()) (fun () =>
        lkCps lkLevelMkMaxRawSpec (rt, one, lvlU, ()) (fun (max1u, ()) m2 =>
          if max1u = 0#64 then Q (0#64, ()) m2
          else lkCps lkExprMkSortSpec (rt, max1u, ()) (fun (body, ()) =>
            lkCps lkQuotMkRelTySpec (rt, ()) (fun (rel, ()) =>
            lkCps lkQuotMkForallSpec (rt, 0x0001000100000072#64, rel, body, 0#32, ())
              (fun (piR, ()) =>
            lkCps lkIncSpec (lvlU, ()) (fun () =>
            lkCps lkExprMkSortSpec (rt, lvlU, ()) (fun (su, ()) =>
            lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, piR, 1#32, ()) Q))))) m2))
      m1) m

@[expose] def lkQuotMkMkTypeSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmQ, lvlU, ()) m Q _ =>
    lkCps lkQuotMkConst1Spec (rt, nmQ, lvlU, ()) (fun (qU, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 2#64, ()) (fun (b2, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 1#64, ()) (fun (b1, ()) =>
    lkCps lkQuotMkApp2Spec (rt, qU, b2, b1, ()) (fun (body, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 1#64, ()) (fun (aTy, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, aTy, body, 0#32, ()) (fun (piA, ()) =>
    lkCps lkQuotMkRelTySpec (rt, ()) (fun (rel, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000072#64, rel, piA, 0#32, ()) (fun (piR, ()) =>
    lkCps lkIncSpec (lvlU, ()) (fun () =>
    lkCps lkExprMkSortSpec (rt, lvlU, ()) (fun (su, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, piR, 1#32, ()) Q)))))))))) m

@[expose] def lkQuotMkLiftSanitySpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmEq, lvlV, ()) m Q _ =>
    lkCps lkQuotMkConst1Spec (rt, nmEq, lvlV, ()) (fun (eqV, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 3#64, ()) fun (a0, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 2#64, ()) fun (a1, ()) =>
    lkCps lkQuotMkAppSpec (rt, a0, a1, ()) fun (fa, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 3#64, ()) fun (b0, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 1#64, ()) fun (b1, ()) =>
    lkCps lkQuotMkAppSpec (rt, b0, b1, ()) fun (fb, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 4#64, ()) fun (v4, ()) =>
    lkCps lkQuotMkApp3Spec (rt, eqV, v4, fa, fb, ()) fun (eqApp, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 4#64, ()) fun (r0, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 1#64, ()) fun (r1, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 0#64, ()) fun (r2, ()) =>
    lkCps lkQuotMkApp2Spec (rt, r0, r1, r2, ()) fun (rab, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, rab, eqApp, 0#32, ()) fun (arr, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 4#64, ()) fun (bt, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000062#64, bt, arr, 0#32, ()) fun (piB, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 3#64, ()) fun (at_, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, at_, piB, 0#32, ()) Q) m

@[expose] def lkQuotMkLiftTypeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, nmEq, nmQ, lvlU, lvlV, ()) m Q _ =>
    lkCps lkQuotMkConst1Spec (rt, nmQ, lvlU, ()) (fun (qU, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 4#64, ()) fun (v4, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 3#64, ()) fun (v3, ()) =>
    lkCps lkQuotMkApp2Spec (rt, qU, v4, v3, ()) fun (qr5, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 3#64, ()) fun (b3, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, qr5, b3, 0#32, ()) fun (arrQ, ()) =>
    lkCps lkQuotMkLiftSanitySpec (rt, nmEq, lvlV, ()) fun (san, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, san, arrQ, 0#32, ()) fun (arrS, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 2#64, ()) fun (f0, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 1#64, ()) fun (f1, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, f0, f1, 0#32, ()) fun (fTy, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000066#64, fTy, arrS, 0#32, ()) fun (piF, ()) =>
    lkCps lkIncSpec (lvlV, ()) fun () => lkCps lkExprMkSortSpec (rt, lvlV, ()) fun (sv, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x000200010000B2CE#64, sv, piF, 1#32, ()) fun (piB, ()) =>
    lkCps lkQuotMkRelTySpec (rt, ()) fun (rel, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000072#64, rel, piB, 1#32, ()) fun (piR, ()) =>
    lkCps lkIncSpec (lvlU, ()) fun () => lkCps lkExprMkSortSpec (rt, lvlU, ()) fun (su, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, piR, 1#32, ()) Q) m

@[expose] def lkQuotMkIndTypeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, nmQ, nmMk, lvlU, ()) m Q _ =>
    lkCps lkExprMkBVarSpec (rt, lkBox 2#64, ()) (fun (c0, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 0#64, ()) fun (c1, ()) =>
    lkCps lkQuotMkAppSpec (rt, c0, c1, ()) fun (betaQ, ()) =>
    lkCps lkQuotMkConst1Spec (rt, nmQ, lvlU, ()) fun (qU4, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 3#64, ()) fun (a3, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 2#64, ()) fun (a2, ()) =>
    lkCps lkQuotMkApp2Spec (rt, qU4, a3, a2, ()) fun (qr4, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000071#64, qr4, betaQ, 0#32, ()) fun (piQ, ()) =>
    lkCps lkQuotMkConst1Spec (rt, nmMk, lvlU, ()) fun (mkU, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 3#64, ()) fun (m3v, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 2#64, ()) fun (m2v, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 0#64, ()) fun (m0v, ()) =>
    lkCps lkQuotMkApp3Spec (rt, mkU, m3v, m2v, m0v, ()) fun (mkA, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 1#64, ()) fun (b1, ()) =>
    lkCps lkQuotMkAppSpec (rt, b1, mkA, ()) fun (betaMk, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 2#64, ()) fun (a2t, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, a2t, betaMk, 0#32, ()) fun (allQ, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0002000200006B6D#64, allQ, piQ, 0#32, ()) fun (piMk, ()) =>
    lkCps lkQuotMkConst1Spec (rt, nmQ, lvlU, ()) fun (qU2, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 1#64, ()) fun (u1, ()) =>
    lkCps lkExprMkBVarSpec (rt, lkBox 0#64, ()) fun (u0, ()) =>
    lkCps lkQuotMkApp2Spec (rt, qU2, u1, u0, ()) fun (qr2, ()) =>
    lkCps lkExprMkSortSpec (rt, 1#64, ()) fun (pr, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, qr2, pr, 0#32, ()) fun (bTy, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x000200010000B2CE#64, bTy, piMk, 1#32, ()) fun (piB, ()) =>
    lkCps lkQuotMkRelTySpec (rt, ()) fun (rel, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000072#64, rel, piB, 1#32, ()) fun (piR, ()) =>
    lkCps lkIncSpec (lvlU, ()) fun () => lkCps lkExprMkSortSpec (rt, lvlU, ()) fun (su, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, piR, 1#32, ()) Q) m

@[expose] def lkQuotMkCinfoSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nm, lps, ty, kind, ()) m Q _ =>
    if ty = 0#64 then Q (0#64, ()) m
    else
      lkCps lkIncSpec (nm, ()) (fun () =>
      lkCps lkIncSpec (lps, ()) (fun () =>
      lkCps lkCvalMkSpec (rt, nm, lps, ty, ()) (fun (cval, ()) m3 =>
        if cval = 0#64 then Q (0#64, ()) m3
        else lkCps lkQuotValMkSpec (rt, cval, kind, ()) (fun (qval, ()) m4 =>
          if qval = 0#64 then Q (0#64, ()) m4
          else lkCps (lkWrap1Spec 4) (rt, qval, ()) Q m4) m3))) m

theorem lkCps_mono {as bs : List Ty} {S : Spec as bs} (hM : SpecMono S)
    {xs : Tup Val as} {m : Mem 64} {Q1 Q2 : Post bs}
    (h : lkCps S xs Q1 m) (himp : ∀ r m', Q1 r m' → Q2 r m') : lkCps S xs Q2 m :=
  hM xs m Q1 Q2 _ _ h himp

theorem lkQuotErrOfEnvRcSpec_mono : SpecMono lkQuotErrOfEnvRcSpec :=
  fun _ _ _ _ _ _ h himp => himp _ _ h

theorem lkIncSpec_mono : SpecMono lkIncSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkIncSpec] at h ⊢
  by_cases hs : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hs] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hs] at h ⊢
    rcases h with ⟨hdr, R, hm, hk⟩; exact ⟨hdr, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

theorem lkDecCoreSpec_mono : SpecMono lkDecCoreSpec := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  rcases h with (h1 | h2) | h3
  · left; left; rcases h1 with ⟨Hh, Hp, F, hm, hbr⟩; refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hp, hq⟩ | ⟨hc, hk⟩ | ⟨eo, Hh', ms, hH, hlr, hwd, hcap, hk⟩
    · exact Or.inl ⟨po, hp, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hc, fun m' hc' hm' => himp _ _ (hk m' hc' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, Hh', ms, hH, hlr, hwd, hcap,
        fun m' hc' hm' => himp _ _ (hk m' hc' hm')⟩)
  · left; right; rcases h2 with ⟨Hh, Hp, F, hm, hbr⟩; refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hp, hq⟩ | ⟨hc, hk⟩ | ⟨eo, st, postH, hH, hlr, hwd, hk⟩
    · exact Or.inl ⟨po, hp, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hc, fun m' hm' => himp _ _ (hk m' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, st, postH, hH, hlr, hwd,
        fun Hh' m' hp' hm' => himp _ _ (hk Hh' m' hp' hm')⟩)
  · right; dsimp only [lkDecNonFreeSpec] at h3 ⊢
    by_cases hs : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left hs] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right hs] at h3 ⊢
      rcases h3 with ⟨hdr, R, hnl, hm, hk⟩
      exact ⟨hdr, R, hnl, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

theorem lkDecChainSpec_mono {rt : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64}
    {Q1 Q2 : Mem 64 → Prop} (h : lkDecChainSpec rt xs m Q1)
    (himp : ∀ m', Q1 m' → Q2 m') : lkDecChainSpec rt xs m Q2 := by
  induction xs generalizing m with
  | nil => exact himp _ h
  | cons x rest ih => exact lkDecCoreSpec_mono _ _ _ _ _ _ h fun _ m1 h1 => ih h1

theorem lkDecList_mono (rt : BitVec 64) (os : List (BitVec 64)) {m : Mem 64} {Q1 Q2 : Post []}
    (h : lkDecList rt os Q1 m) (himp : ∀ m', Q1 () m' → Q2 () m') : lkDecList rt os Q2 m := by
  induction os generalizing m with
  | nil => exact himp _ h
  | cons o rest ih => exact lkDecCoreSpec_mono _ _ _ _ _ _ h fun _ _ h1 => ih h1

theorem lkMkCtorSpecCore_mono {rt : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {scs : List (BitVec 8)} {drops : List (BitVec 64)} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h : lkMkCtorSpecCore rt tag objs scs drops m Q1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') : lkMkCtorSpecCore rt tag objs scs drops m Q2 := by
  rcases h with ⟨regs, live, rm, R, hm, hOom, hOk⟩
  refine ⟨regs, live, rm, R, hm, ?_, fun p m' hp => himp _ _ (hOk p m' hp)⟩
  intro m1 ho hm1; exact lkDecChainSpec_mono (hOom m1 ho hm1) fun m2 h2 => himp _ _ h2

end

private theorem lkListConsSpec_mono : SpecMono lkListConsSpec :=
  fun _ _ _ _ _ _ ⟨r, l, rm, R, hm, hO, hK⟩ hi => ⟨r, l, rm, R, hm,
    fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1) fun _ _ h2 =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ h3 => hi _ _ h3, fun p m' hp => hi _ _ (hK p m' hp)⟩

private theorem lkLevelMkOneSpec_mono : SpecMono Core.ProofsCoreAlgLevel.lkLevelMkOneSpec := by
  rintro ⟨rt, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ud, hAt, hbr⟩ hi; refine ⟨ud, hAt, ?_⟩
  by_cases hgt : lkLevelMaxDepth < lkLvlDataDepth ud + 1
  · rw [ite_eq_left hgt] at hbr ⊢; exact lkDecCoreSpec_mono _ _ _ _ _ _ hbr fun _ _ h1 => hi _ _ h1
  rw [ite_eq_right hgt] at hbr ⊢; rcases hbr with ⟨r, l, rm, R, hm, hO, hK⟩
  exact ⟨r, l, rm, R, hm, fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1)
    fun _ _ h1 => hi _ _ h1, fun p m' hp => hi _ _ (hK p m' hp)⟩

private theorem lkLevelMkMaxRawSpec_mono : SpecMono lkLevelMkMaxRawSpec := by
  rintro ⟨rt, u, v, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ud, vd, hu, hv, hbr⟩ hi; refine ⟨ud, vd, hu, hv, ?_⟩
  by_cases hgt : lkLevelMaxDepth < Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1
  · rw [ite_eq_left hgt] at hbr ⊢
    exact lkDecCoreSpec_mono _ _ _ _ _ _ hbr fun _ _ h1 =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ h2 => hi _ _ h2
  rw [ite_eq_right hgt] at hbr ⊢; rcases hbr with ⟨r, l, rm, R, hm, hO, hK⟩
  exact ⟨r, l, rm, R, hm, fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1)
    fun _ _ h1 => lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ h2 => hi _ _ h2,
    fun p m' hp => hi _ _ (hK p m' hp)⟩

private theorem lkLevelMkParamSpec_mono : SpecMono lkLevelMkParamSpec :=
  fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm, hO, hK⟩ hi => ⟨nh, r, l, rm, R, hA, hm,
    fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1) fun _ _ h2 => hi _ _ h2,
    fun p m' hp => hi _ _ (hK p m' hp)⟩

private theorem lkExprMkBVarSpec_mono : SpecMono lkExprMkBVarSpec := by
  rintro ⟨rt, idx, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkExprMkBVarSpec] at h ⊢
  by_cases hs : isTaggedScalar idx = false
  · rw [ite_eq_left hs] at h ⊢; exact lkDecCoreSpec_mono _ _ _ _ _ _ h fun _ _ h1 => hi _ _ h1
  rw [ite_eq_right hs] at h ⊢
  by_cases hmx : lkExprMaxBvr ≤ (lkUnbox idx).toNat
  · rw [ite_eq_left hmx] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hmx] at h ⊢; rcases h with ⟨r, l, rm, R, hm, hk⟩
  exact ⟨r, l, rm, R, hm, fun p m' hp => hi _ _ (hk p m' hp)⟩

private theorem lkExprMkSortSpec_mono : SpecMono lkExprMkSortSpec :=
  fun _ _ _ _ _ _ ⟨ud, r, l, rm, R, hA, hm, hO, hK⟩ hi => ⟨ud, r, l, rm, R, hA, hm,
    fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1) fun _ _ h2 => hi _ _ h2,
    fun p m' hp => hi _ _ (hK p m' hp)⟩

private theorem lkExprMkConstSpec_mono : SpecMono lkExprMkConstSpec :=
  fun _ _ _ _ _ _ ⟨nh, ds, r, l, rm, R, h1, h2, hm, hO, hK⟩ hi => ⟨nh, ds, r, l, rm, R, h1, h2, hm,
    fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1) fun _ _ h2' =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h2' fun _ _ h3 => hi _ _ h3, fun _ _ hp => hi _ _ (hK _ _ hp)⟩

private theorem lkExprMkAppSpec_mono : SpecMono lkExprMkAppSpec :=
  fun _ _ _ _ _ _ ⟨fh, ah, fd, ad, r, l, rm, R, h1, h2, hm, hO, hK⟩ hi =>
    ⟨fh, ah, fd, ad, r, l, rm, R, h1, h2, hm, fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _
      (hO m1 ho hm1) fun _ _ h2' => lkDecCoreSpec_mono _ _ _ _ _ _ h2' fun _ _ h3 => hi _ _ h3,
      fun p m' hp => hi _ _ (hK p m' hp)⟩

private theorem lkCvalMkSpec_mono : SpecMono lkCvalMkSpec :=
  fun _ _ _ _ _ _ h hi => lkMkCtorSpecCore_mono h hi

private theorem lkQuotValMkSpec_mono : SpecMono lkQuotValMkSpec :=
  fun _ _ _ _ _ _ h hi => lkMkCtorSpecCore_mono h hi

private theorem lkNameMkStrSpec_mono : SpecMono lkNameMkStrSpec :=
  fun _ _ _ _ _ _ ⟨ph, sh, r, l, rm, R, h1, h2, hm, hO, hK⟩ hi => ⟨ph, sh, r, l, rm, R, h1, h2, hm,
    fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1) fun _ _ h2' =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h2' fun _ _ h3 => hi _ _ h3, fun _ _ hp => hi _ _ (hK _ _ hp)⟩

private theorem lkQuotMkNameSpec_mono : SpecMono lkQuotMkNameSpec := by
  rintro ⟨rt, pre, spec, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkQuotMkNameSpec] at h ⊢
  by_cases hgt : 4 < (spec >>> 48).toNat
  · rw [ite_eq_left hgt] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hgt] at h ⊢; rcases h with ⟨regs, live, rm, R, hm, hOom, hCont⟩
    exact ⟨regs, live, rm, R, hm, fun m1 ho hm1 => himp _ _ (hOom m1 ho hm1), fun s m1 hs =>
      lkCps_mono lkIncSpec_mono (hCont s m1 hs) fun () _ h2 =>
        lkCps_mono lkNameMkStrSpec_mono h2 himp⟩

private theorem lkQuotMkAppSpec_mono : SpecMono lkQuotMkAppSpec := by
  rintro ⟨rt, f, a, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkQuotMkAppSpec] at h ⊢
  by_cases h0 : f = 0#64 ∨ a = 0#64
  · rw [ite_eq_left h0] at h ⊢
    exact lkCps_mono lkDecCoreSpec_mono h fun _ _ h1 =>
      lkCps_mono lkDecCoreSpec_mono h1 fun _ _ h2 => himp _ _ h2
  · rw [ite_eq_right h0] at h ⊢; exact lkCps_mono lkExprMkAppSpec_mono h himp

private theorem lkQuotMkApp2Spec_mono : SpecMono lkQuotMkApp2Spec :=
  fun _ _ _ _ _ _ h himp => lkCps_mono lkQuotMkAppSpec_mono h fun _ _ h1 =>
    lkCps_mono lkQuotMkAppSpec_mono h1 himp

private theorem lkQuotMkApp3Spec_mono : SpecMono lkQuotMkApp3Spec :=
  fun _ _ _ _ _ _ h himp => lkCps_mono lkQuotMkApp2Spec_mono h fun _ _ h1 =>
    lkCps_mono lkQuotMkAppSpec_mono h1 himp

private theorem lkQuotMkForallSpec_mono : SpecMono lkQuotMkForallSpec := by
  rintro ⟨rt, ns, dom, body, bi, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkQuotMkForallSpec] at h ⊢
  by_cases h0 : dom = 0#64 ∨ body = 0#64
  · rw [ite_eq_left h0] at h ⊢
    exact lkCps_mono lkDecCoreSpec_mono h fun _ _ h1 =>
      lkCps_mono lkDecCoreSpec_mono h1 fun _ _ h2 => himp _ _ h2
  · rw [ite_eq_right h0] at h ⊢
    refine lkCps_mono lkQuotMkNameSpec_mono h ?_; rintro ⟨nm, ⟨⟩⟩ _ h1
    by_cases hnm : nm = 0#64
    · rw [ite_eq_left hnm] at h1 ⊢
      exact lkCps_mono lkDecCoreSpec_mono h1 fun _ _ h2 =>
        lkCps_mono lkDecCoreSpec_mono h2 fun _ _ h3 => himp _ _ h3
    · rw [ite_eq_right hnm] at h1 ⊢
      rcases h1 with ⟨tH, bH, td, bd, regs, live, rm, R, ht, hb, hm1, hOom, hOk⟩
      refine ⟨tH, bH, td, bd, regs, live, rm, R, ht, hb, hm1, fun m2 ho hm2 =>
        lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m2 ho hm2) fun _ _ h3 =>
        lkDecCoreSpec_mono _ _ _ _ _ _ h3 fun _ _ h4 =>
        lkDecCoreSpec_mono _ _ _ _ _ _ h4 fun _ _ h5 => himp _ _ h5,
        fun p m' hp => himp _ _ (hOk p m' hp)⟩

private theorem lkQuotMkConst1Spec_mono : SpecMono lkQuotMkConst1Spec := by
  rintro ⟨rt, nm, lvl, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkQuotMkConst1Spec] at h ⊢
  refine lkCps_mono lkIncSpec_mono h fun () _ h1 => lkCps_mono lkListConsSpec_mono h1 ?_
  rintro ⟨us, ⟨⟩⟩ _ h2; by_cases hu : us = 0#64
  · rw [ite_eq_left hu] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right hu] at h2 ⊢
    exact lkCps_mono lkIncSpec_mono h2 fun () _ h3 => lkCps_mono lkExprMkConstSpec_mono h3 himp

local macro "qm" lm:ident h:ident : tactic =>
  `(tactic| refine lkCps_mono $lm $h fun _ _ $h => ?_)

local macro "qmono_step" h:ident : tactic =>
  `(tactic|
    first
    | qm lkQuotMkConst1Spec_mono $h | qm lkExprMkBVarSpec_mono $h
    | qm lkExprMkSortSpec_mono $h | qm lkQuotMkAppSpec_mono $h | qm lkQuotMkApp2Spec_mono $h
    | qm lkQuotMkApp3Spec_mono $h | qm lkQuotMkForallSpec_mono $h | qm lkIncSpec_mono $h)

private theorem lkQuotMkRelTySpec_mono : SpecMono lkQuotMkRelTySpec := by
  rintro _ _ _ _ _ _ h himp; dsimp only [lkQuotMkRelTySpec] at h ⊢
  repeat qmono_step h
  exact himp _ _ h
private theorem lkQuotMkLiftSanitySpec_mono : SpecMono lkQuotMkLiftSanitySpec := by
  rintro _ _ _ _ _ _ h himp; dsimp only [lkQuotMkLiftSanitySpec] at h ⊢
  repeat qmono_step h
  exact himp _ _ h

local macro "qmono_chain2" sp:ident : tactic =>
  `(tactic|
    (rintro _ _ _ _ _ _ h himp; dsimp only [$sp:ident] at h ⊢
     repeat
       (first
         | qmono_step h
         | refine lkCps_mono lkQuotMkRelTySpec_mono h fun _ _ h => ?_
         | refine lkCps_mono lkQuotMkLiftSanitySpec_mono h fun _ _ h => ?_)
     exact himp _ _ h))

private theorem region_split_byte' {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 1 ≤ n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ F) m) :
    ∃ old : BitVec 8, (cell (t := i8) p old ⋆ region (p + 1#64) (n - 1) ⋆ F) m := by
  rw [region_split_at' (a := 1) hpos hfit] at hm
  obtain ⟨old, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (by fperm hm : (region p 1 ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m))
  exact ⟨old, by fperm h1⟩

private theorem bytes_snoc {p : BitVec 64} {bs : List UInt8} {b : BitVec 8}
    (hfit : bs.length + 1 ≤ 2 ^ 64) :
    (bytes p bs ⋆ cell (t := i8) (p + BitVec.ofNat 64 bs.length) b) =
      bytes p (bs ++ [b.toNat.toUInt8]) := by
  have hb1 : cell (t := i8) (p + BitVec.ofNat 64 bs.length) b =
      bytes (p + BitVec.ofNat 64 bs.length) [b.toNat.toUInt8] := by
    unfold cell bytes
    have htb : Int.toBytes 1 b.toInt = [b.toNat.toUInt8] := by revert b; decide
    change Eq ((Int.toBytes 1 b.toInt).At _) = _; rw [htb]
  rw [hb1]; exact (eq_append_At p bs [b.toNat.toUInt8] (by simpa using hfit)).symm

public section

theorem lk_quot_err_of_env_rc_wp (Γ : Env) :
    ∀ xs m Q X, lkQuotErrOfEnvRcSpec xs m Q X → Func.wp Γ lk_quot_err_of_env_rc.body xs m Q X := by
  dsimp [lk_quot_err_of_env_rc]; rintro ⟨rc, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_quot_err_of_env_rc_body
  dsimp only [lkQuotErrOfEnvRcSpec, lkQuotErrOfEnvRc] at hspec
  by_cases h0 : rc = 0#32
  · rw [ite_eq_left h0] at hspec; subst h0; sym => fsteps
  · rw [ite_eq_right h0] at hspec
    by_cases h2 : rc = 2#32
    · rw [ite_eq_left h2] at hspec; subst h2; sym => fsteps
    · rw [ite_eq_right h2] at hspec
      by_cases h1 : rc = 1#32
      · rw [ite_eq_left h1] at hspec; subst h1; sym => fsteps
      · rw [ite_eq_right h1] at hspec; sym => fsteps

theorem lk_quot_mk_lps_uv_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hCons : Γ.Has "lk_list_cons" lkListConsSpec) :
    ∀ xs m Q X, lkQuotMkLpsUVSpec xs m Q X → Func.wp Γ lk_quot_mk_lps_uv.body xs m Q X := by
  dsimp [lk_quot_mk_lps_uv]; rintro ⟨rt, nmU, nmV, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_quot_mk_lps_uv_body; dsimp only [lkQuotMkLpsUVSpec] at hspec
  refine wp_call_m hInc lkIncSpec_mono hspec fun () _ h1 => ?_
  refine wp_call_m hCons lkListConsSpec_mono h1 ?_; rintro ⟨tl, ⟨⟩⟩ _ h2
  by_cases h0 : tl = 0#64
  · rw [ite_eq_left h0] at h2; subst h0; sym => fsteps
  · rw [ite_eq_right h0] at h2; sym => fsteps; ftactic =>
      refine wp_call_m hInc lkIncSpec_mono h2 fun () _ h3 => ?_
      apply wp_call_of_spec; apply hCons; exact h3

theorem lk_quot_mk_name_wp (Γ : Env) (hAlloc : Γ.Has "lk_alloc_string" lkAllocStringSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec) :
    ∀ xs m Q X, lkQuotMkNameSpec xs m Q X → Func.wp Γ lk_quot_mk_name.body xs m Q X := by
  dsimp [lk_quot_mk_name]; rintro ⟨rt, pre, spec, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_quot_mk_name_body; dsimp only [lkQuotMkNameSpec] at hspec
  let blen := spec >>> 48; let ulen := (spec >>> 32) &&& 0xFFFF#64
  let rawB := spec &&& 0xFFFFFFFF#64
  by_cases hgt : 4 < blen.toNat
  · rw [ite_eq_left hgt] at hspec
    have hult : (4#64 : BitVec 64).ult blen = true := by simp [BitVec.ult, hgt]
    sym => fsteps
  rw [ite_eq_right hgt] at hspec; have hle4 : blen.toNat ≤ 4 := Nat.le_of_not_lt hgt
  have hult : (4#64 : BitVec 64).ult blen = false := by simp [BitVec.ult, hgt]
  rcases hspec with ⟨regs, live, rm, R, hm, hOom, hCont⟩
  have hsz : (blen + 1#64).toNat = blen.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocStringSpec]
    have hszEq : (spec >>> 48 + 1 : BitVec 64) = blen + 1#64 := rfl
    have hcond : ¬ ((spec >>> 48 + 1 : BitVec 64).toNat = 0 ∨
        (spec >>> 48 + 1 : BitVec 64).toNat < (spec >>> 48 + 1 : BitVec 64).toNat ∨
        0x10000000 < (spec >>> 48 + 1 : BitVec 64).toNat) := by rw [hszEq, hsz]; omega
    rw [ite_eq_right hcond]; refine ⟨regs, live, rm, R, hm, fun s m1 hres => ?_⟩
    rcases hres with ⟨rfl, hoom, hm1⟩ |
        ⟨regs1, cap1, hgeom, hsNe, hsAl, hsNs, htot, hcapAc, _, _, _, hnone, hm1⟩
    · have hq := hOom m1 hoom hm1; clear hOom hCont; sym => fsteps
    clear hOom; rw [hszEq, hsz, show blen.toNat + 1 - 1 = blen.toNat by omega,
      show BitVec.ofNat 64 blen.toNat = blen by simp] at hm1
    let F0 := MultiHeapInv rt regs1 (AllocMap.insert live s cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) (blen + 1#64) ⋆ cell64 (s + 16#64) (blen + 1#64) ⋆
      cell64 (s + 24#64) ulen ⋆ cell (t := i8) (s + 32#64 + blen) 0#8 ⋆
      region (s + BitVec.ofNat 64 (32 + (blen.toNat + 1))) (cap1 - (32 + (blen.toNat + 1))) ⋆ R
    have hm1' : (bytes (s + 32#64) (lkQuotPackedBytes 0 rawB) ⋆
        region (s + 32#64 + BitVec.ofNat 64 0) (blen.toNat - 0) ⋆ F0) m1 := by
      rw [show bytes (s + 32#64) (lkQuotPackedBytes 0 rawB) = emp by
            simp [lkQuotPackedBytes, bytes_nil],
          emp_sep, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero]
      dsimp only [F0]; framecalc using hm1
    clear hm1; sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64]) (α := BitVec 64)
        (fun i => (i, ())) (fun i => blen.toNat - i.toNat) (fun i => i.toNat ≤ blen.toNat)
        (fun i m2 => (bytes (s + 32#64) (lkQuotPackedBytes i.toNat rawB) ⋆
          region (s + 32#64 + i) (blen.toNat - i.toNat) ⋆ F0) m2)
        emp (fun _L hL => hL 0#64 m1 (Nat.zero_le _) (by rw [sep_emp]; exact hm1'))
        fun _L i m2 hile hInv ih => ?_
      rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
      by_cases hilt : i.toNat < blen.toNat
      · have hultI : i.ult blen = true := by simp [BitVec.ult, hilt]
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        obtain ⟨oldB, hmSplit⟩ := region_split_byte' (p := s + 32#64 + i) (m := m2)
          (n := blen.toNat - i.toNat) (F := bytes (s + 32#64) (lkQuotPackedBytes i.toNat rawB) ⋆
            F0) (by omega) (by omega) (by framecalc using hInv)
        clear hInv; sym =>
          fsteps
          · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
          · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
          · ftactic =>
              rename_i hm3
              have h3 : (i <<< (3 : BitVec 64)).toNat = i.toNat * 8 := by
                rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
                  show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
                  show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
              have hsh : ((rawB >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8 =
                  ((rawB >>> (i.toNat * 8)) &&& 255#64).setWidth 8 := by
                rw [BitVec.ushiftRight_eq', h3]
              have hshM : ((rawB >>> ((i <<< (3 : BitVec 64)).toNat % 64)) &&&
                  255#64).setWidth 8 = ((rawB >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8 :=
                by rw [Nat.mod_eq_of_lt (by omega : (i <<< (3 : BitVec 64)).toNat < 64), h3, hsh]
              have hpackStep : lkQuotPackedBytes (i.toNat + 1) rawB =
                  lkQuotPackedBytes i.toNat rawB ++
                  [(((rawB >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8).toNat.toUInt8] := by
                unfold lkQuotPackedBytes; rw [List.range_succ, List.map_append, List.map_singleton,
                  hsh]; congr 2
                have hlt : ((rawB >>> (i.toNat * 8)) &&& 255#64).toNat < 256 := by
                  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
              have hlenP : (lkQuotPackedBytes i.toNat rawB).length = i.toNat := by
                simp [lkQuotPackedBytes]
              have hsn := bytes_snoc (p := s + 32#64) (bs := lkQuotPackedBytes i.toNat rawB)
                (b := ((rawB >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8) (by omega)
              rw [hlenP, show BitVec.ofNat 64 i.toNat = i by simp] at hsn
              change (cell (t := i8) (s + 32#64 + i)
                  (((rawB >>> ((i <<< (3 : BitVec 64)).toNat % 64)) &&& 255#64).setWidth 8) ⋆
                (region (s + 32#64 + i + 1#64) (blen.toNat - i.toNat - 1) ⋆
                  (bytes (s + 32#64) (lkQuotPackedBytes i.toNat rawB) ⋆ F0))) _ at hm3
              rw [hshM] at hm3; rw [sep_emp, show (i + 1 : BitVec 64) = i + 1#64 from rfl,
                hi1, hpackStep, ← hsn,
                show blen.toNat - (i.toNat + 1) = blen.toNat - i.toNat - 1 by omega,
                ← BitVec.add_assoc]; framecalc using hm3
      · have hultI : i.ult blen = false := by simp [BitVec.ult, hilt]
        have hiEq : i = blen := BitVec.eq_of_toNat_eq (by omega)
        subst hiEq; rw [Nat.sub_self, region_zero, sep_emp] at hInv; dsimp only [F0] at hInv
        clear ih; sym => fsteps; ftactic =>
          rename_i m3 hm3
          have hlenB : (lkQuotPackedBytes blen.toNat rawB).length = blen.toNat := by
            simp [lkQuotPackedBytes]
          have hsn0 := bytes_snoc (p := s + 32#64) (bs := lkQuotPackedBytes blen.toNat rawB)
            (b := 0#8) (by omega)
          rw [hlenB, show BitVec.ofNat 64 blen.toNat = blen by simp,
            show (0#8 : BitVec 8).toNat.toUInt8 = (0 : UInt8) from rfl] at hsn0
          have hmFull : (MultiHeapInv rt regs1 (AllocMap.insert live s cap1) ⋆
              lkRtMetaMem rt
                { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
              LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
              cell64 (s + 8#64) (blen + 1#64) ⋆ cell64 (s + 16#64) (blen + 1#64) ⋆
              cell64 (s + 24#64) ulen ⋆
              bytes (s + 32#64) (lkQuotPackedBytes blen.toNat rawB ++ [0]) ⋆
              region (s + BitVec.ofNat 64 (32 + (blen + 1#64).toNat))
                (cap1 - (32 + (blen + 1#64).toNat)) ⋆ R) m3 := by
            rw [← hsn0, hsz]; framecalc using hm3
          refine wp_call_m hInc lkIncSpec_mono (hCont s m3
            ⟨regs1, cap1, hgeom, hsNe, hsAl, hsNs, htot, hcapAc, hnone, hmFull⟩) fun () _ h4 => ?_
          apply wp_call_of_spec; apply hMkStr; exact h4

end

local macro "qbox" hb:ident : tactic =>
  `(tactic| (apply wp_call_of_spec; apply $hb; dsimp only [vals, Arg.val, lkBoxSpec]))

local macro "qstep" h:ident hm:term:max hs:ident : tactic =>
  `(tactic| (refine wp_call_m $h $hm $hs ?_; clear $hs; rintro _ _ $hs))

local macro "qbind" h:ident hm:term:max hs:ident v:ident : tactic =>
  `(tactic| (refine wp_call_m $h $hm $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs))

local macro "qbv" hb:ident hv:ident hs:ident : tactic =>
  `(tactic| (qbox $hb; qstep $hv lkExprMkBVarSpec_mono $hs))

local macro "qdec2" hDec:ident hs:ident : tactic =>
  `(tactic| (qstep $hDec lkDecCoreSpec_mono $hs
             exact wp_call_m $hDec lkDecCoreSpec_mono $hs fun _ _ h => h))

public section

theorem lk_quot_mk_app_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec) :
    ∀ xs m Q X, lkQuotMkAppSpec xs m Q X → Func.wp Γ lk_quot_mk_app.body xs m Q X := by
  dsimp [lk_quot_mk_app]; rintro ⟨rt, f, a, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_quot_mk_app_body; dsimp only [lkQuotMkAppSpec] at hspec
  by_cases h0 : f = 0#64 ∨ a = 0#64
  · rw [ite_eq_left h0] at hspec; rcases h0 with rfl | rfl
    · sym => fsteps; ftactic => qdec2 hDec hspec
    · by_cases hf0 : f = 0#64; · subst hf0; sym => fsteps; ftactic => qdec2 hDec hspec
      sym => fsteps; ftactic => qdec2 hDec hspec
  rw [ite_eq_right h0] at hspec
  have hf0 : f ≠ 0#64 := fun h => h0 (Or.inl h); have ha0 : a ≠ 0#64 := fun h => h0 (Or.inr h)
  sym => fsteps; ftactic => apply wp_call_of_spec; apply hApp; exact hspec

theorem lk_quot_mk_app2_wp (Γ : Env) (hApp : Γ.Has "lk_quot_mk_app" lkQuotMkAppSpec) :
    ∀ xs m Q X, lkQuotMkApp2Spec xs m Q X → Func.wp Γ lk_quot_mk_app2.body xs m Q X := by
  dsimp [lk_quot_mk_app2]; rintro ⟨rt, f, a, b, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_mk_app2_body; dsimp only [lkQuotMkApp2Spec] at h
  qstep hApp lkQuotMkAppSpec_mono h; apply wp_call_of_spec; apply hApp; exact h

theorem lk_quot_mk_app3_wp (Γ : Env) (hApp2 : Γ.Has "lk_quot_mk_app2" lkQuotMkApp2Spec)
    (hApp : Γ.Has "lk_quot_mk_app" lkQuotMkAppSpec) :
    ∀ xs m Q X, lkQuotMkApp3Spec xs m Q X → Func.wp Γ lk_quot_mk_app3.body xs m Q X := by
  dsimp [lk_quot_mk_app3]; rintro ⟨rt, f, a, b, c, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_mk_app3_body; dsimp only [lkQuotMkApp3Spec] at h
  qstep hApp2 lkQuotMkApp2Spec_mono h; apply wp_call_of_spec; apply hApp; exact h

theorem lk_quot_mk_forall_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hNm : Γ.Has "lk_quot_mk_name" lkQuotMkNameSpec)
    (hForall : Γ.Has "lk_expr_mk_forall" (lkExprMkBinderSpec 7 31#32)) :
    ∀ xs m Q X, lkQuotMkForallSpec xs m Q X → Func.wp Γ lk_quot_mk_forall.body xs m Q X := by
  dsimp [lk_quot_mk_forall]; rintro ⟨rt, ns, dom, body, bi, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_mk_forall_body; dsimp only [lkQuotMkForallSpec] at h
  by_cases h0 : dom = 0#64 ∨ body = 0#64
  · rw [ite_eq_left h0] at h; rcases h0 with rfl | rfl
    · sym => fsteps; ftactic => qdec2 hDec h
    · by_cases hd0 : dom = 0#64; · subst hd0; sym => fsteps; ftactic => qdec2 hDec h
      sym => fsteps; ftactic => qdec2 hDec h
  rw [ite_eq_right h0] at h
  have hd0 : dom ≠ 0#64 := fun hx => h0 (Or.inl hx)
  have hb0 : body ≠ 0#64 := fun hx => h0 (Or.inr hx)
  sym => fsteps; ftactic =>
  qbind hNm lkQuotMkNameSpec_mono h nm
  by_cases hnm : nm = 0#64
  · rw [ite_eq_left hnm] at h; subst hnm; sym => fsteps; ftactic => qdec2 hDec h
  rw [ite_eq_right hnm] at h; sym => fsteps; ftactic =>
  apply wp_call_of_spec; apply hForall; exact h

theorem lk_quot_mk_const1_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsSpec)
    (hConst : Γ.Has "lk_expr_mk_const" lkExprMkConstSpec) :
    ∀ xs m Q X, lkQuotMkConst1Spec xs m Q X → Func.wp Γ lk_quot_mk_const1.body xs m Q X := by
  dsimp [lk_quot_mk_const1]; rintro ⟨rt, nm, lvl, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_mk_const1_body; dsimp only [lkQuotMkConst1Spec] at h
  qstep hInc lkIncSpec_mono h; qbind hCons lkListConsSpec_mono h us
  by_cases hu : us = 0#64; · rw [ite_eq_left hu] at h; subst hu; sym => fsteps
  rw [ite_eq_right hu] at h; sym => fsteps; ftactic =>
  qstep hInc lkIncSpec_mono h; apply wp_call_of_spec; apply hConst; exact h

theorem lk_quot_mk_rel_ty_wp (Γ : Env) (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec)
    (hBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarSpec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallSpec) :
    ∀ xs m Q X, lkQuotMkRelTySpec xs m Q X → Func.wp Γ lk_quot_mk_rel_ty.body xs m Q X := by
  dsimp [lk_quot_mk_rel_ty]; rintro ⟨rt, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_mk_rel_ty_body; dsimp only [lkQuotMkRelTySpec] at h
  qstep hSort lkExprMkSortSpec_mono h; qbox hBox; qstep hBVar lkExprMkBVarSpec_mono h
  qstep hForall lkQuotMkForallSpec_mono h; qbox hBox; qstep hBVar lkExprMkBVarSpec_mono h
  apply wp_call_of_spec; apply hForall; exact h

theorem lk_quot_mk_expected_eq_type_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hParam : Γ.Has "lk_level_mk_param" lkLevelMkParamSpec)
    (hSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec)
    (hRel : Γ.Has "lk_quot_mk_rel_ty" lkQuotMkRelTySpec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallSpec) :
    ∀ xs m Q X, lkQuotMkExpectedEqTypeSpec xs m Q X →
      Func.wp Γ lk_quot_mk_expected_eq_type.body xs m Q X := by
  dsimp [lk_quot_mk_expected_eq_type]; rintro ⟨rt, uName, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_mk_expected_eq_type_body; dsimp only [lkQuotMkExpectedEqTypeSpec] at h
  qstep hInc lkIncSpec_mono h; refine wp_call_m hParam lkLevelMkParamSpec_mono h ?_
  rintro ⟨u, ⟨⟩⟩ _ h; by_cases hu : u = 0#64
  · rw [ite_eq_left hu] at h; subst hu; sym => fsteps
  · rw [ite_eq_right hu] at h; sym => fsteps; ftactic =>
      qstep hSort lkExprMkSortSpec_mono h; qstep hRel lkQuotMkRelTySpec_mono h
      apply wp_call_of_spec; apply hForall; exact h

theorem lk_quot_mk_expected_eq_refl_type_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hParam : Γ.Has "lk_level_mk_param" lkLevelMkParamSpec)
    (hConst1 : Γ.Has "lk_quot_mk_const1" lkQuotMkConst1Spec)
    (hBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarSpec)
    (hApp3 : Γ.Has "lk_quot_mk_app3" lkQuotMkApp3Spec)
    (hSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallSpec) :
    ∀ xs m Q X, lkQuotMkExpectedEqReflTypeSpec xs m Q X →
      Func.wp Γ lk_quot_mk_expected_eq_refl_type.body xs m Q X := by
  dsimp [lk_quot_mk_expected_eq_refl_type]; rintro ⟨rt, nmEq, uName, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_mk_expected_eq_refl_type_body
  dsimp only [lkQuotMkExpectedEqReflTypeSpec] at h
  qstep hInc lkIncSpec_mono h; refine wp_call_m hParam lkLevelMkParamSpec_mono h ?_
  rintro ⟨u, ⟨⟩⟩ _ h; by_cases hu : u = 0#64
  · rw [ite_eq_left hu] at h; subst hu; sym => fsteps
  · rw [ite_eq_right hu] at h; sym => fsteps; ftactic =>
      qstep hConst1 lkQuotMkConst1Spec_mono h
      qbox hBox; qstep hBVar lkExprMkBVarSpec_mono h; qbox hBox; qstep hBVar lkExprMkBVarSpec_mono h
      qbox hBox; qstep hBVar lkExprMkBVarSpec_mono h; qstep hApp3 lkQuotMkApp3Spec_mono h
      qbox hBox; qstep hBVar lkExprMkBVarSpec_mono h; qstep hForall lkQuotMkForallSpec_mono h
      qstep hSort lkExprMkSortSpec_mono h; apply wp_call_of_spec; apply hForall; exact h

theorem lk_quot_mk_type_wp (Γ : Env)
    (hOne : Γ.Has "lk_level_mk_one" Core.ProofsCoreAlgLevel.lkLevelMkOneSpec)
    (hMaxRaw : Γ.Has "lk_level_mk_max_raw" lkLevelMkMaxRawSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec)
    (hRel : Γ.Has "lk_quot_mk_rel_ty" lkQuotMkRelTySpec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallSpec) :
    ∀ xs m Q X, lkQuotMkTypeSpec xs m Q X → Func.wp Γ lk_quot_mk_type.body xs m Q X := by
  dsimp [lk_quot_mk_type]; rintro ⟨rt, lvlU, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_mk_type_body; dsimp only [lkQuotMkTypeSpec] at h
  qbind hOne lkLevelMkOneSpec_mono h one
  by_cases h1 : one = 0#64
  · rw [ite_eq_left h1] at h; subst h1; sym => fsteps
  rw [ite_eq_right h1] at h; sym => fsteps; ftactic =>
  qstep hInc lkIncSpec_mono h
  qbind hMaxRaw lkLevelMkMaxRawSpec_mono h max1u
  by_cases hm : max1u = 0#64
  · rw [ite_eq_left hm] at h; subst hm; sym => fsteps
  rw [ite_eq_right hm] at h; sym => fsteps; ftactic =>
  qstep hSort lkExprMkSortSpec_mono h
  qstep hRel lkQuotMkRelTySpec_mono h; qstep hForall lkQuotMkForallSpec_mono h
  qstep hInc lkIncSpec_mono h; qstep hSort lkExprMkSortSpec_mono h
  apply wp_call_of_spec; apply hForall; exact h

theorem lk_quot_mk_mk_type_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hConst1 : Γ.Has "lk_quot_mk_const1" lkQuotMkConst1Spec)
    (hBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarSpec)
    (hApp2 : Γ.Has "lk_quot_mk_app2" lkQuotMkApp2Spec)
    (hRel : Γ.Has "lk_quot_mk_rel_ty" lkQuotMkRelTySpec)
    (hSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallSpec) :
    ∀ xs m Q X, lkQuotMkMkTypeSpec xs m Q X → Func.wp Γ lk_quot_mk_mk_type.body xs m Q X := by
  dsimp [lk_quot_mk_mk_type]; rintro ⟨rt, nmQ, lvlU, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_mk_mk_type_body; dsimp only [lkQuotMkMkTypeSpec] at h
  qstep hConst1 lkQuotMkConst1Spec_mono h
  qbox hBox; qstep hBVar lkExprMkBVarSpec_mono h; qbox hBox; qstep hBVar lkExprMkBVarSpec_mono h
  qstep hApp2 lkQuotMkApp2Spec_mono h; qbox hBox; qstep hBVar lkExprMkBVarSpec_mono h
  qstep hForall lkQuotMkForallSpec_mono h; qstep hRel lkQuotMkRelTySpec_mono h
  qstep hForall lkQuotMkForallSpec_mono h; qstep hInc lkIncSpec_mono h
  qstep hSort lkExprMkSortSpec_mono h; apply wp_call_of_spec; apply hForall; exact h

theorem lk_quot_mk_lift_sanity_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hConst1 : Γ.Has "lk_quot_mk_const1" lkQuotMkConst1Spec)
    (hBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarSpec)
    (hApp : Γ.Has "lk_quot_mk_app" lkQuotMkAppSpec)
    (hApp2 : Γ.Has "lk_quot_mk_app2" lkQuotMkApp2Spec)
    (hApp3 : Γ.Has "lk_quot_mk_app3" lkQuotMkApp3Spec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallSpec) :
    ∀ xs m Q X, lkQuotMkLiftSanitySpec xs m Q X →
      Func.wp Γ lk_quot_mk_lift_sanity.body xs m Q X := by
  dsimp [lk_quot_mk_lift_sanity]; rintro ⟨rt, nmEq, lvlV, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_mk_lift_sanity_body; dsimp only [lkQuotMkLiftSanitySpec] at h
  qstep hConst1 lkQuotMkConst1Spec_mono h
  qbv hBox hBVar h; qbv hBox hBVar h; qstep hApp lkQuotMkAppSpec_mono h
  qbv hBox hBVar h; qbv hBox hBVar h; qstep hApp lkQuotMkAppSpec_mono h
  qbv hBox hBVar h; qstep hApp3 lkQuotMkApp3Spec_mono h
  qbv hBox hBVar h; qbv hBox hBVar h; qbv hBox hBVar h; qstep hApp2 lkQuotMkApp2Spec_mono h
  qstep hForall lkQuotMkForallSpec_mono h; qbv hBox hBVar h
  qstep hForall lkQuotMkForallSpec_mono h; qbv hBox hBVar h
  apply wp_call_of_spec; apply hForall; exact h

theorem lk_quot_mk_lift_type_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hConst1 : Γ.Has "lk_quot_mk_const1" lkQuotMkConst1Spec)
    (hBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarSpec)
    (hApp2 : Γ.Has "lk_quot_mk_app2" lkQuotMkApp2Spec)
    (hSan : Γ.Has "lk_quot_mk_lift_sanity" lkQuotMkLiftSanitySpec)
    (hRel : Γ.Has "lk_quot_mk_rel_ty" lkQuotMkRelTySpec)
    (hSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallSpec) :
    ∀ xs m Q X, lkQuotMkLiftTypeSpec xs m Q X → Func.wp Γ lk_quot_mk_lift_type.body xs m Q X := by
  dsimp [lk_quot_mk_lift_type]; rintro ⟨rt, nmEq, nmQ, lvlU, lvlV, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_mk_lift_type_body; dsimp only [lkQuotMkLiftTypeSpec] at h
  qstep hConst1 lkQuotMkConst1Spec_mono h; qbv hBox hBVar h; qbv hBox hBVar h
  qstep hApp2 lkQuotMkApp2Spec_mono h; qbv hBox hBVar h; qstep hForall lkQuotMkForallSpec_mono h
  qstep hSan lkQuotMkLiftSanitySpec_mono h; qstep hForall lkQuotMkForallSpec_mono h
  qbv hBox hBVar h; qbv hBox hBVar h
  qstep hForall lkQuotMkForallSpec_mono h; qstep hForall lkQuotMkForallSpec_mono h
  qstep hInc lkIncSpec_mono h; qstep hSort lkExprMkSortSpec_mono h
  qstep hForall lkQuotMkForallSpec_mono h; qstep hRel lkQuotMkRelTySpec_mono h
  qstep hForall lkQuotMkForallSpec_mono h; qstep hInc lkIncSpec_mono h
  qstep hSort lkExprMkSortSpec_mono h; apply wp_call_of_spec; apply hForall; exact h

theorem lk_quot_mk_ind_type_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hConst1 : Γ.Has "lk_quot_mk_const1" lkQuotMkConst1Spec)
    (hBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarSpec)
    (hApp : Γ.Has "lk_quot_mk_app" lkQuotMkAppSpec)
    (hApp2 : Γ.Has "lk_quot_mk_app2" lkQuotMkApp2Spec)
    (hApp3 : Γ.Has "lk_quot_mk_app3" lkQuotMkApp3Spec)
    (hRel : Γ.Has "lk_quot_mk_rel_ty" lkQuotMkRelTySpec)
    (hSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec)
    (hForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallSpec) :
    ∀ xs m Q X, lkQuotMkIndTypeSpec xs m Q X → Func.wp Γ lk_quot_mk_ind_type.body xs m Q X := by
  dsimp [lk_quot_mk_ind_type]; rintro ⟨rt, nmQ, nmMk, lvlU, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_mk_ind_type_body; dsimp only [lkQuotMkIndTypeSpec] at h
  qbv hBox hBVar h; qbv hBox hBVar h; qstep hApp lkQuotMkAppSpec_mono h
  qstep hConst1 lkQuotMkConst1Spec_mono h; qbv hBox hBVar h; qbv hBox hBVar h
  qstep hApp2 lkQuotMkApp2Spec_mono h; qstep hForall lkQuotMkForallSpec_mono h
  qstep hConst1 lkQuotMkConst1Spec_mono h; qbv hBox hBVar h; qbv hBox hBVar h; qbv hBox hBVar h
  qstep hApp3 lkQuotMkApp3Spec_mono h; qbv hBox hBVar h; qstep hApp lkQuotMkAppSpec_mono h
  qbv hBox hBVar h; qstep hForall lkQuotMkForallSpec_mono h; qstep hForall lkQuotMkForallSpec_mono h
  qstep hConst1 lkQuotMkConst1Spec_mono h; qbv hBox hBVar h; qbv hBox hBVar h
  qstep hApp2 lkQuotMkApp2Spec_mono h; qstep hSort lkExprMkSortSpec_mono h
  qstep hForall lkQuotMkForallSpec_mono h; qstep hForall lkQuotMkForallSpec_mono h
  qstep hRel lkQuotMkRelTySpec_mono h; qstep hForall lkQuotMkForallSpec_mono h
  qstep hInc lkIncSpec_mono h; qstep hSort lkExprMkSortSpec_mono h
  apply wp_call_of_spec; apply hForall; exact h

theorem lk_quot_mk_cinfo_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hCval : Γ.Has "lk_cval_mk" lkCvalMkSpec)
    (hQval : Γ.Has "lk_quot_val_mk" lkQuotValMkSpec)
    (hCi : Γ.Has "lk_cinfo_mk_quot" (lkWrap1Spec 4)) :
    ∀ xs m Q X, lkQuotMkCinfoSpec xs m Q X → Func.wp Γ lk_quot_mk_cinfo.body xs m Q X := by
  dsimp [lk_quot_mk_cinfo]; rintro ⟨rt, nm, lps, ty, kind, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_mk_cinfo_body; dsimp only [lkQuotMkCinfoSpec] at h
  by_cases ht : ty = 0#64; · rw [ite_eq_left ht] at h; subst ht; sym => fsteps
  rw [ite_eq_right ht] at h; sym => fsteps; ftactic =>
  qstep hInc lkIncSpec_mono h; qstep hInc lkIncSpec_mono h; qbind hCval lkCvalMkSpec_mono h cval
  by_cases hc : cval = 0#64; · rw [ite_eq_left hc] at h; subst hc; sym => fsteps
  rw [ite_eq_right hc] at h; sym => fsteps; ftactic =>
  qbind hQval lkQuotValMkSpec_mono h qval
  by_cases hq : qval = 0#64; · rw [ite_eq_left hq] at h; subst hq; sym => fsteps
  rw [ite_eq_right hq] at h; sym => fsteps; ftactic => apply wp_call_of_spec; apply hCi; exact h

/-! ## 4. Closed `185`-Function `ModuleOk` (`lkQuotBuildCertMod`) & `lkQuotCore` WP Proofs -/

@[expose] def lkQuotDeclDeps_fns : List Fn :=
  [ lk_cval_mk, lk_quot_val_mk, lk_cinfo_mk_tag, lk_cinfo_mk_quot ]

@[expose] def lkQuotDeclDepsSpecs : List SpecEntry :=
  [ ⟨"lk_cval_mk", [i64, i64, i64, i64], [i64], lkCvalMkSpec, false⟩
  , ⟨"lk_quot_val_mk", [i64, i64, i32], [i64], lkQuotValMkSpec, false⟩
  , ⟨"lk_cinfo_mk_tag", [i64, i32, i64], [i64], lkCinfoMkTagSpec, false⟩
  , ⟨"lk_cinfo_mk_quot", [i64, i64], [i64], lkWrap1Spec 4, false⟩ ]

@[expose] def lkQuotBuildOwnSpecs : List SpecEntry :=
  [ ⟨"lk_quot_err_of_env_rc", [i32], [i32], lkQuotErrOfEnvRcSpec, false⟩
  , ⟨"lk_quot_mk_lps_uv", [i64, i64, i64], [i64], lkQuotMkLpsUVSpec, false⟩
  , ⟨"lk_quot_mk_name", [i64, i64, i64], [i64], lkQuotMkNameSpec, false⟩
  , ⟨"lk_quot_mk_app", [i64, i64, i64], [i64], lkQuotMkAppSpec, false⟩
  , ⟨"lk_quot_mk_app2", [i64, i64, i64, i64], [i64], lkQuotMkApp2Spec, false⟩
  , ⟨"lk_quot_mk_app3", [i64, i64, i64, i64, i64], [i64], lkQuotMkApp3Spec, false⟩
  , ⟨"lk_quot_mk_forall", [i64, i64, i64, i64, i32], [i64], lkQuotMkForallSpec, false⟩
  , ⟨"lk_quot_mk_const1", [i64, i64, i64], [i64], lkQuotMkConst1Spec, false⟩
  , ⟨"lk_quot_mk_rel_ty", [i64], [i64], lkQuotMkRelTySpec, false⟩
  , ⟨"lk_quot_mk_expected_eq_type", [i64, i64], [i64], lkQuotMkExpectedEqTypeSpec, false⟩
  , ⟨"lk_quot_mk_expected_eq_refl_type", [i64, i64, i64], [i64],
      lkQuotMkExpectedEqReflTypeSpec, false⟩
  , ⟨"lk_quot_mk_type", [i64, i64], [i64], lkQuotMkTypeSpec, false⟩
  , ⟨"lk_quot_mk_mk_type", [i64, i64, i64], [i64], lkQuotMkMkTypeSpec, false⟩
  , ⟨"lk_quot_mk_lift_sanity", [i64, i64, i64], [i64], lkQuotMkLiftSanitySpec, false⟩
  , ⟨"lk_quot_mk_lift_type", [i64, i64, i64, i64, i64], [i64], lkQuotMkLiftTypeSpec, false⟩
  , ⟨"lk_quot_mk_ind_type", [i64, i64, i64, i64], [i64], lkQuotMkIndTypeSpec, false⟩
  , ⟨"lk_quot_mk_cinfo", [i64, i64, i64, i64, i32], [i64], lkQuotMkCinfoSpec, false⟩ ]

@[expose] def lkQuotBuildCertSpecs : List SpecEntry :=
  lkCoreCertSpecs ++ lkQuotDeclDepsSpecs ++ lkQuotBuildOwnSpecs

/-- Closed acyclic `185`-function module (`164` Core + `4` Decl + `17` `lkQuotBuild_fns`). -/
@[expose] def lkQuotBuildCertMod : LeanQbe.T.Module :=
  { fns := lkCoreCertMod.fns ++ lkQuotDeclDeps_fns ++ lkQuotBuild_fns
    externs := [], exits := [] }

abbrev lkQuotBuildCertEnv : Env := Env.ofTable lkQuotBuildCertSpecs

end

private theorem tableImpl_append' {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length) (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil => cases ss1 with | nil => exact h2 | cons _ _ => simp at hlen
  | cons _ _ ih =>
    cases ss1 with | nil => simp at hlen | cons _ _ => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_append' {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with | nil => exact h2 | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

private theorem sat_append_split' {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem' {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs} (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) :
    Γ.Has nm S := Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "qmem_spec" tbl:ident : tactic =>
  `(tactic| dsimp only [$tbl:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

theorem lkQuotBuildCertMod_checkAcyclicTrie : lkQuotBuildCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkQuotBuildCertSpecs_sigs :
    lkQuotBuildCertSpecs.map SpecEntry.sig = lkQuotBuildCertMod.fns.map Fn.sig := by
  simp only [lkQuotBuildCertSpecs, lkQuotBuildCertMod, List.map_append]
  rw [lkCoreCertSpecs_sigs]; rfl

theorem lkQuotBuildCert : SegCert [] lkQuotBuildCertMod.fns lkQuotBuildCertSpecs := by
  intro Γ _ hOwn
  obtain ⟨hCD, hQB⟩ := sat_append_split' hOwn; obtain ⟨hCore, hDecl⟩ := sat_append_split' hCD
  have hObj : ∀ {nm as bs} {S : Spec as bs}, ⟨nm, as, bs, S, false⟩ ∈ lkCoreLeanObjSpecs →
      Γ.Has nm S := fun hm => has_of_sat_mem' hCore (by
        dsimp only [lkCoreCertSpecs]
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ hm))))
  have hNL : ∀ {nm as bs} {S : Spec as bs}, ⟨nm, as, bs, S, false⟩ ∈ lkCoreNameLevelSpecs →
      Γ.Has nm S := fun hm => has_of_sat_mem' hCore (by
        dsimp only [lkCoreCertSpecs]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))
  have hER : ∀ {nm as bs} {S : Spec as bs}, ⟨nm, as, bs, S, false⟩ ∈ lkCoreExprReplaceSpecs →
      Γ.Has nm S := fun hm => has_of_sat_mem' hCore (by
        dsimp only [lkCoreCertSpecs]; exact List.mem_append_left _ (List.mem_append_right _ hm))
  have hSU : ∀ {nm as bs} {S : Spec as bs}, ⟨nm, as, bs, S, false⟩ ∈ lkCoreStrUpdatersSpecs →
      Γ.Has nm S := fun hm => has_of_sat_mem' hCore (by
        dsimp only [lkCoreCertSpecs]; exact List.mem_append_right _ hm)
  have hQ : ∀ {nm as bs} {S : Spec as bs}, ⟨nm, as, bs, S, false⟩ ∈ lkQuotBuildOwnSpecs →
      Γ.Has nm S := fun hm => has_of_sat_mem' hQB hm
  have hD : ∀ {nm as bs} {S : Spec as bs}, ⟨nm, as, bs, S, false⟩ ∈ lkQuotDeclDepsSpecs →
      Γ.Has nm S := fun hm => has_of_sat_mem' hDecl hm
  have hBox : Γ.Has "lk_box" lkBoxSpec := hObj (by qmem_spec lkCoreLeanObjSpecs)
  have hInc : Γ.Has "lk_inc" lkIncSpec := hObj (by qmem_spec lkCoreLeanObjSpecs)
  have hDec : Γ.Has "lk_dec" lkDecCoreSpec := hObj (by qmem_spec lkCoreLeanObjSpecs)
  have hBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarSpec := hER (by qmem_spec lkCoreExprReplaceSpecs)
  have hSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec := hER (by qmem_spec lkCoreExprReplaceSpecs)
  have hCons : Γ.Has "lk_list_cons" lkListConsSpec := hNL (by qmem_spec lkCoreNameLevelSpecs)
  have hOne : Γ.Has "lk_level_mk_one" Core.ProofsCoreAlgLevel.lkLevelMkOneSpec :=
    hSU (by qmem_spec lkCoreStrUpdatersSpecs)
  have hMaxRaw : Γ.Has "lk_level_mk_max_raw" lkLevelMkMaxRawSpec :=
    hNL (by qmem_spec lkCoreNameLevelSpecs)
  have hParam : Γ.Has "lk_level_mk_param" lkLevelMkParamSpec :=
    hNL (by qmem_spec lkCoreNameLevelSpecs)
  have hQApp : Γ.Has "lk_quot_mk_app" lkQuotMkAppSpec := hQ (by qmem_spec lkQuotBuildOwnSpecs)
  have hQApp2 : Γ.Has "lk_quot_mk_app2" lkQuotMkApp2Spec := hQ (by qmem_spec lkQuotBuildOwnSpecs)
  have hQApp3 : Γ.Has "lk_quot_mk_app3" lkQuotMkApp3Spec := hQ (by qmem_spec lkQuotBuildOwnSpecs)
  have hQForall : Γ.Has "lk_quot_mk_forall" lkQuotMkForallSpec :=
    hQ (by qmem_spec lkQuotBuildOwnSpecs)
  have hQConst1 : Γ.Has "lk_quot_mk_const1" lkQuotMkConst1Spec :=
    hQ (by qmem_spec lkQuotBuildOwnSpecs)
  have hQRel : Γ.Has "lk_quot_mk_rel_ty" lkQuotMkRelTySpec := hQ (by qmem_spec lkQuotBuildOwnSpecs)
  have hDeclImpl : TableImpl Γ lkQuotDeclDeps_fns lkQuotDeclDepsSpecs := by
    simp only [TableImpl, lkQuotDeclDeps_fns, lkQuotDeclDepsSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_cval_mk_wp Γ (hObj (by qmem_spec lkCoreLeanObjSpecs))
        (hObj (by qmem_spec lkCoreLeanObjSpecs)) (hObj (by qmem_spec lkCoreLeanObjSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_val_mk_wp Γ (hObj (by qmem_spec lkCoreLeanObjSpecs))
        (hObj (by qmem_spec lkCoreLeanObjSpecs)) (hObj (by qmem_spec lkCoreLeanObjSpecs))
        (hObj (by qmem_spec lkCoreLeanObjSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_tag_wp Γ (hObj (by qmem_spec lkCoreLeanObjSpecs))
        (hObj (by qmem_spec lkCoreLeanObjSpecs)) (hObj (by qmem_spec lkCoreLeanObjSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_quot_wp Γ (hD (by qmem_spec lkQuotDeclDepsSpecs))⟩, trivial⟩
  have hQBImpl : TableImpl Γ lkQuotBuild_fns lkQuotBuildOwnSpecs := by
    simp only [TableImpl, lkQuotBuild_fns, lkQuotBuildOwnSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_quot_err_of_env_rc_wp Γ⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_lps_uv_wp Γ hInc hCons⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_name_wp Γ (hObj (by qmem_spec lkCoreLeanObjSpecs)) hInc
        (hSU (by qmem_spec lkCoreStrUpdatersSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_app_wp Γ hDec (hER (by qmem_spec lkCoreExprReplaceSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_app2_wp Γ hQApp⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_app3_wp Γ hQApp2 hQApp⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_forall_wp Γ hDec (hQ (by qmem_spec lkQuotBuildOwnSpecs))
        (hER (by qmem_spec lkCoreExprReplaceSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_const1_wp Γ hInc hCons
        (hER (by qmem_spec lkCoreExprReplaceSpecs))⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_rel_ty_wp Γ hBox hSort hBVar hQForall⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_expected_eq_type_wp Γ hInc hParam hSort hQRel hQForall⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_expected_eq_refl_type_wp Γ hBox hInc hParam hQConst1 hBVar
        hQApp3 hSort hQForall⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_type_wp Γ hOne hMaxRaw hInc hSort hQRel hQForall⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_mk_type_wp Γ hBox hInc hQConst1 hBVar hQApp2 hQRel hSort
        hQForall⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_lift_sanity_wp Γ hBox hQConst1 hBVar hQApp hQApp2 hQApp3
        hQForall⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_lift_type_wp Γ hBox hInc hQConst1 hBVar hQApp2
        (hQ (by qmem_spec lkQuotBuildOwnSpecs)) hQRel hSort hQForall⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_ind_type_wp Γ hBox hInc hQConst1 hBVar hQApp hQApp2 hQApp3
        hQRel hSort hQForall⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_quot_mk_cinfo_wp Γ hInc (hD (by qmem_spec lkQuotDeclDepsSpecs))
        (hD (by qmem_spec lkQuotDeclDepsSpecs)) (hD (by qmem_spec lkQuotDeclDepsSpecs))⟩, trivial⟩
  have hlCore : lkCoreCertMod.fns.length = lkCoreCertSpecs.length := by
    have h := congrArg List.length lkCoreCertSpecs_sigs
    simp only [List.length_map] at h; exact h.symm
  exact tableImpl_append' (by simp [hlCore, lkQuotDeclDeps_fns, lkQuotDeclDepsSpecs])
    (tableImpl_append' hlCore (lkCoreCert Γ (Env.Sat.nil Γ) hCore) hDeclImpl) hQBImpl

theorem lkQuotBuildCertMod_allFns_wf : AllFns Fn.Wf lkQuotBuildCertMod.fns := by
  have aux : ∀ {fs : List Fn}, (∀ f ∈ fs, f.Wf) → AllFns Fn.Wf fs := by
    intro fs h; induction fs with
    | nil => trivial
    | cons g gs ih => exact ⟨h g List.mem_cons_self, ih fun f hf => h f (List.mem_cons_of_mem _ hf)⟩
  have hDeclWf : AllFns Fn.Wf lkQuotDeclDeps_fns := by
    simp only [AllFns, lkQuotDeclDeps_fns]
    exact ⟨lk_cval_mk_wf, lk_quot_val_mk_wf, lk_cinfo_mk_tag_wf, lk_cinfo_mk_quot_wf, trivial⟩
  exact allFns_append' (allFns_append' lkCoreCertMod_allFns_wf hDeclWf) (aux lkQuotBuild_fns_wf)

/-- Closed `185`-function whole-module `ModuleOk` proof for `lkQuotBuildCertMod` (`<= std3`). -/
theorem lkQuotBuildCertMod_moduleOk : ModuleOk lkQuotBuildCertEnv lkQuotBuildCertMod :=
  ModuleOk.ofCanonicalTrie lkQuotBuildCertMod_checkAcyclicTrie lkQuotBuildCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkQuotBuildCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkQuotBuildCert Γ (Env.Sat.nil Γ) hOwn)

/-- Closed `QbeUnit` for the `185`-function certified Quotient builder module. -/
@[expose] def lkQuotBuildCertUnit : QbeUnit :=
  ⟨lkQuotBuildCertMod, lkQuotBuildCertEnv, lkQuotBuildCertMod_moduleOk⟩

/-! ### Top-Level `lean::check_eq_type` / `lean::env_add_quot` & C Wrapper WP Proofs -/

@[expose] def lkQuotCheckFreshSpec : Spec [i64, i64, i64, i64] [.bool, i32] :=
  fun (_rt, pool, env, nm, ()) m Q _ =>
    lkCps lkEnvContainsSpec (pool, env, nm, ()) (fun (c, ()) m1 =>
      if c ≠ 0#32 then Q (false, 2#32, ()) m1 else Q (true, 0#32, ()) m1) m

@[expose] def lkQuotAddConstExpSpec (S_add : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64] [.bool, i32] :=
  fun (rt, pool, env, ci, ()) m Q _ =>
    lkCps S_add (rt, pool, env, ci, ()) (fun (rc, ()) m1 =>
      if rc ≠ 0#32 then Q (false, lkQuotErrOfEnvRc rc, ()) m1 else Q (true, 0#32, ()) m1) m

@[expose] def lkQuotMkNameExpSpec : Spec [i64, i64, i64] [.bool, i64, i32] :=
  fun (rt, pre, spec, ()) m Q _ =>
    lkCps lkQuotMkNameSpec (rt, pre, spec, ()) (fun (nm, ()) m1 =>
      if nm = 0#64 then Q (false, 0#64, 15#32, ()) m1 else Q (true, nm, 0#32, ()) m1) m

@[expose] def lkQuotMkCinfoExpSpec : Spec [i64, i64, i64, i64, i32] [.bool, i64, i32] :=
  fun (rt, nm, lps, ty, kind, ()) m Q _ =>
    lkCps lkQuotMkCinfoSpec (rt, nm, lps, ty, kind, ()) (fun (ci, ()) m1 =>
      if ci = 0#64 then Q (false, 0#64, 15#32, ()) m1 else Q (true, ci, 0#32, ()) m1) m

@[expose] def lkLeanCheckEqTypeSpec (S_eqv : Spec [i64, i64, i64, i64] [i32])
    (S_find : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, pool, env, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 then Q (false, 13#32, ()) m
    else lkCps lkQuotMkNameExpSpec (rt, 1#64, 0x0002000200007145#64, ())
      (fun (ok, nmEq, err, ()) m1 =>
    if !ok then Q (false, err, ()) m1
    else lkCps S_find (rt, pool, env, nmEq, ()) (fun (eqInfo, ()) m2 =>
    if eqInfo = 0#64 then lkDecList rt [nmEq] (fun () m3 => Q (false, 1#32, ()) m3) m2
    else lkCps (lkCinfoIsKindSpec 5#32) (eqInfo, ()) (fun (isInd, ()) m3 =>
    if isInd = 0#32 then lkDecList rt [nmEq] (fun () m4 => Q (false, 13#32, ()) m4) m3
    else lkCps (lkCinfoCValFieldSpec 1) (eqInfo, ()) (fun (eqLps, ()) =>
    lkCps lkListLengthSpec (eqLps, ()) (fun (nLps, ()) m4 =>
    if nLps ≠ 1#64 then lkDecList rt [nmEq] (fun () m5 => Q (false, 13#32, ()) m5) m4
    else lkCps lkCinfoValSpec (eqInfo, ()) (fun (eqVal, ()) =>
    lkCps (lkFieldGetSpec 4) (eqVal, ()) (fun (eqCtors, ()) =>
    lkCps lkListLengthSpec (eqCtors, ()) (fun (nCt, ()) m5 =>
    if nCt ≠ 1#64 then lkDecList rt [nmEq] (fun () m6 => Q (false, 13#32, ()) m6) m5
    else lkCps lkListHeadSpec (eqLps, ()) (fun (uEq, ()) =>
    lkCps lkQuotMkExpectedEqTypeSpec (rt, uEq, ()) (fun (expEq, ()) m6 =>
    if expEq = 0#64 then lkDecList rt [nmEq] (fun () m7 => Q (false, 15#32, ()) m7) m6
    else lkCps (lkCinfoCValFieldSpec 2) (eqInfo, ()) (fun (eqTy, ()) =>
    lkCps S_eqv (rt, pool, expEq, eqTy, ()) (fun (eq1, ()) m7 =>
    if eq1 = 2#32 then lkDecList rt [expEq, nmEq] (fun () m8 => Q (false, 15#32, ()) m8) m7
    else if eq1 ≠ 1#32 then lkDecList rt [expEq, nmEq] (fun () m8 => Q (false, 13#32, ()) m8) m7
    else lkDecList rt [expEq] (fun () =>
    lkCps lkListHeadSpec (eqCtors, ()) (fun (reflNm, ()) =>
    lkCps S_find (rt, pool, env, reflNm, ()) (fun (rInfo, ()) m8 =>
    if rInfo = 0#64 then lkDecList rt [nmEq] (fun () m9 => Q (false, 1#32, ()) m9) m8
    else lkCps (lkCinfoCValFieldSpec 1) (rInfo, ()) (fun (rLps, ()) =>
    lkCps lkListLengthSpec (rLps, ()) (fun (nRL, ()) m9 =>
    if nRL ≠ 1#64 then lkDecList rt [nmEq] (fun () m10 => Q (false, 13#32, ()) m10) m9
    else lkCps lkListHeadSpec (rLps, ()) (fun (uRefl, ()) =>
    lkCps lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uRefl, ()) (fun (expR, ()) m10 =>
    if expR = 0#64 then lkDecList rt [nmEq] (fun () m11 => Q (false, 15#32, ()) m11) m10
    else lkCps (lkCinfoCValFieldSpec 2) (rInfo, ()) (fun (rTy, ()) =>
    lkCps S_eqv (rt, pool, rTy, expR, ()) (fun (eq2, ()) m11 =>
    if eq2 = 2#32 then lkDecList rt [expR, nmEq] (fun () m12 => Q (false, 15#32, ()) m12) m11
    else if eq2 ≠ 1#32 then lkDecList rt [expR, nmEq] (fun () m12 => Q (false, 13#32, ()) m12) m11
    else lkDecList rt [expR, nmEq] (fun () m12 => Q (true, 0#32, ()) m12) m11))
      m10)) m9)) m8))) m7)) m6)) m5))) m4)) m3) m2) m1) m

@[expose] def lkQuotCheckEqTypeSpec (S_eqv : Spec [i64, i64, i64, i64] [i32])
    (S_find : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64] [i32] :=
  fun (rt, pool, env, ()) m Q _ =>
    lkCps (lkLeanCheckEqTypeSpec S_eqv S_find) (rt, pool, env, ())
      (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') m

/-- Reverse-order erase chain matching branchless `.sroa` `QuotRollback::~QuotRollback()`. -/
@[expose] def lkQuotRbUnwind (rt pool env n2 n1 n0 : BitVec 64)
    (os : List (BitVec 64)) (Q : Post []) (m : Mem 64) : Prop :=
  lkCps lkEnvEraseSpec (rt, pool, env, n2, ()) (fun _ =>
  lkCps lkEnvEraseSpec (rt, pool, env, n1, ()) (fun _ =>
  lkCps lkEnvEraseSpec (rt, pool, env, n0, ()) (fun _ m3 =>
    lkDecList rt os Q m3))) m

/-- Flat CPS combinators for `c0++1` `expected<T, KernelErr>` (`[.bool, i64, i32]`) &
`expected<void, KernelErr>` (`[.bool, i32]`) `TRY`/`TRY_VOID` chains. -/
@[expose] def lkExpValCps {as : List Ty} (S : Spec as [.bool, i64, i32]) (xs : Tup Val as)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  lkCps S xs (fun (ok, v, e, ()) m' => if ok = false then onErr e m' else onOk v m') m

@[expose] def lkExpVoidCps {as : List Ty} (S : Spec as [.bool, i32]) (xs : Tup Val as)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Mem 64 → Prop) (m : Mem 64) : Prop :=
  lkCps S xs (fun (ok, e, ()) m' => if ok = false then onErr e m' else onOk m') m

theorem lkExpValCps_mono {as : List Ty} {S : Spec as [.bool, i64, i32]} (hM : SpecMono S)
    {xs : Tup Val as} {m : Mem 64} {e1 e2 : BitVec 32 → Mem 64 → Prop}
    {k1 k2 : BitVec 64 → Mem 64 → Prop} (h : lkExpValCps S xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ v m', k1 v m' → k2 v m') :
    lkExpValCps S xs e2 k2 m :=
  lkCps_mono hM h fun ⟨ok, v, e, ⟨⟩⟩ m' h1 => by
    cases ok <;> simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    · exact he e m' h1
    · exact hk v m' h1

theorem lkExpVoidCps_mono {as : List Ty} {S : Spec as [.bool, i32]} (hM : SpecMono S)
    {xs : Tup Val as} {m : Mem 64} {e1 e2 : BitVec 32 → Mem 64 → Prop}
    {k1 k2 : Mem 64 → Prop} (h : lkExpVoidCps S xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m') :
    lkExpVoidCps S xs e2 k2 m :=
  lkCps_mono hM h fun ⟨ok, e, ⟨⟩⟩ m' h1 => by
    cases ok <;> simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    · exact he e m' h1
    · exact hk m' h1

@[expose] def lkLeanEnvAddQuotSpec (S_eqv S_add : Spec [i64, i64, i64, i64] [i32])
    (S_find : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, pool, env, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      lkDecList rt os (fun () m'' => Q (false, e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      lkQuotRbUnwind rt pool env n2 n1 n0 os (fun () m'' => Q (false, e, ()) m'') m'
    if rt = 0#64 ∨ env = 0#64 then Q (false, 13#32, ()) m
    else lkCps lkEnvIsQuotInitSpec (env, ()) (fun (qi, ()) m1 =>
    if qi ≠ 0#32 then Q (true, 0#32, ()) m1
    else lkExpVoidCps (lkLeanCheckEqTypeSpec S_eqv S_find) (rt, pool, env, ()) errQ
    (lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x00040004746F7551#64, ()) errQ fun nmQ =>
    lkExpValCps lkQuotMkNameExpSpec (rt, nmQ, 0x0002000200006B6D#64, ()) (decErr [nmQ]) fun nmMk =>
    lkExpValCps lkQuotMkNameExpSpec (rt, nmQ, 0x000400047466696C#64, ())
      (decErr [nmMk, nmQ]) fun nmL =>
    lkExpValCps lkQuotMkNameExpSpec (rt, nmQ, 0x0003000300646E69#64, ())
      (decErr [nmL, nmMk, nmQ]) fun nmI =>
    let nms4 := [nmI, nmL, nmMk, nmQ]
    lkExpVoidCps lkQuotCheckFreshSpec (rt, pool, env, nmQ, ()) (decErr nms4)
    (lkExpVoidCps lkQuotCheckFreshSpec (rt, pool, env, nmMk, ()) (decErr nms4)
    (lkExpVoidCps lkQuotCheckFreshSpec (rt, pool, env, nmL, ()) (decErr nms4)
    (lkExpVoidCps lkQuotCheckFreshSpec (rt, pool, env, nmI, ()) (decErr nms4)
    (lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0002000200007145#64, ())
      (decErr nms4) fun nmEq =>
    lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0001000100000075#64, ())
      (decErr (nmEq :: nms4)) fun nmU =>
    lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0001000100000076#64, ())
      (decErr (nmU :: nmEq :: nms4)) fun nmV =>
    let nms7 := nmV :: nmU :: nmEq :: nms4
    lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, nmU, ()) (fun (lvlU, ()) m14 =>
    if lvlU = 0#64 then decErr nms7 15#32 m14
    else lkCps lkIncSpec (nmV, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, nmV, ()) (fun (lvlV, ()) m15 =>
    if lvlV = 0#64 then decErr (lvlU :: nms7) 15#32 m15
    else lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkListConsSpec (rt, nmU, 1#64, ()) (fun (lpsU, ()) m16 =>
    if lpsU = 0#64 then decErr (lvlV :: lvlU :: nms7) 15#32 m16
    else lkCps lkQuotMkLpsUVSpec (rt, nmU, nmV, ()) (fun (lpsUV, ()) m17 =>
    let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
    if lpsUV = 0#64 then decErr (lpsU :: lvlV :: lvlU :: nms7) 15#32 m17
    else lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
    lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    let addS := lkQuotAddConstExpSpec S_add
    lkExpVoidCps addS (rt, pool, env, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps addS (rt, pool, env, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps addS (rt, pool, env, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps addS (rt, pool, env, ciI, ()) (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (env, ()) (fun () =>
      lkCps lkEnvIsEntryCleanSpec (pool, env, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := lkQuotRbUnwind rt pool env 0#64 0#64 0#64 all15
          (fun () m' => Q (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps lkEnvMarkQuotClean4Spec (pool, env, nmQ, nmMk, nmL, nmI, ()) (fun () => kEnd) mC
        else kEnd mC)))))))))) m17) m16)) m15)) m14))))))) m1) m

@[expose] def lkEnvAddQuotSpec (S_eqv S_add : Spec [i64, i64, i64, i64] [i32])
    (S_find : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64] [i32] :=
  fun (rt, pool, env, ()) m Q _ =>
    lkCps (lkLeanEnvAddQuotSpec S_eqv S_add S_find) (rt, pool, env, ())
      (fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m') m

theorem lkUpEnvFindSpec_mono : SpecMono lkUpEnvFindSpec := by
  rintro ⟨rt, up, nm, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkUpEnvFindSpec] at h ⊢
  by_cases hb : up = 0#64 ∨ isTaggedScalar up = true ∨ nm = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨u, n, h1, h2, h3, h4, hq⟩
  exact ⟨u, n, h1, h2, h3, h4, hi _ _ hq⟩

theorem lkEnvFindSpec_mono : SpecMono lkEnvFindSpec := fun _ _ _ _ _ _ h hi =>
  lkEnvFindRawSpec_mono (X1 := fun _ _ _ _ => False) (X2 := fun _ _ _ _ => False) h fun _ _ =>
    hi _ _

theorem lkEnvContainsSpec_mono : SpecMono lkEnvContainsSpec := fun _ _ _ _ _ _ h hi =>
  lkEnvFindRawSpec_mono (X1 := fun _ _ _ _ => False) (X2 := fun _ _ _ _ => False) h fun _ _ =>
    hi _ _

theorem lkCinfoKindSpec_mono : SpecMono lkCinfoKindSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCinfoKindSpec, lkObjTagSpec] at h ⊢
  by_cases hs : isTaggedScalar o = true; · rw [ite_eq_left hs] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hs] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hi _ _ hq⟩
theorem lkFieldGetSpec_mono (idx : Nat) : SpecMono (lkFieldGetSpec idx) :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
theorem lkCinfoCValFieldSpec_mono (idx : Nat) : SpecMono (lkCinfoCValFieldSpec idx) :=
  fun _ _ _ _ _ _ ⟨a, b, v, r1, r2, r3, h1, h2, h3, hq⟩ hi =>
    ⟨a, b, v, r1, r2, r3, h1, h2, h3, hi _ _ hq⟩
theorem lkListLengthSpec_mono : SpecMono lkListLengthSpec :=
  fun _ _ _ _ _ _ ⟨n, hc, hq⟩ hi => ⟨n, hc, hi _ _ hq⟩
theorem lkListHeadSpec_mono : SpecMono lkListHeadSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
theorem lkEnvIsQuotInitSpec_mono : SpecMono lkEnvIsQuotInitSpec := by
  rintro ⟨env, ⟨⟩⟩ m Q1 Q2 _ _ ⟨q, up, R, hm, hbr⟩ hi; refine ⟨q, up, R, hm, ?_⟩
  by_cases hq : (q &&& 1#32) ≠ 0#32; · rw [ite_eq_left hq] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hq] at hbr ⊢
  by_cases hup : up = 0#64; · rw [ite_eq_left hup] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hup] at hbr ⊢; dsimp only [lkUpEnvIsQuotInitSpec] at hbr ⊢
  by_cases hb : up = 0#64 ∨ isTaggedScalar up = true
  · rw [ite_eq_left hb] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hb] at hbr ⊢; rcases hbr with ⟨b, Rb, hmb, hqb⟩; exact ⟨b, Rb, hmb, hi _ _ hqb⟩
theorem lkEnvMarkQuotInitSpec_mono : SpecMono lkEnvMarkQuotInitSpec :=
  fun _ _ _ _ _ _ ⟨o, v, R, hm, hk⟩ hi => ⟨o, v, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
theorem lkEnvEraseSpec_mono : SpecMono lkEnvEraseSpec := by
  rintro ⟨rt, pool, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkEnvEraseSpec] at h ⊢
  by_cases hbad : env = 0#64 ∨ nm = 0#64; · rw [ite_eq_left hbad] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hbad] at h ⊢; rcases h with ⟨es, cap, len, tombs, qi, tl, ver, up, gen, R, hbr⟩
  refine ⟨es, cap, len, tombs, qi, tl, ver, up, gen, R, ?_⟩
  by_cases he : cap = 0#64 ∨ es = 0#64; · rw [ite_eq_left he] at hbr ⊢; exact ⟨hbr.1, hi _ _ hbr.2⟩
  rw [ite_eq_right he] at hbr ⊢; rcases hbr with ⟨slots, kns, qnm, h1, h2, h3, h4, h5, h6, hres⟩
  refine ⟨slots, kns, qnm, h1, h2, h3, h4, h5, h6, ?_⟩
  cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
      cap.toNat with
  | none => rw [hfs] at hres; exact hi _ _ hres
  | some j => rw [hfs] at hres; intro m1 hm1
              exact lkDecCoreSpec_mono _ _ _ _ _ _ (hres m1 hm1) fun _ _ h2 =>
                lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ h3 => hi _ _ h3
end
private theorem lkQuotMkLpsUVSpec_mono' : SpecMono lkQuotMkLpsUVSpec := by
  rintro ⟨rt, u, v, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkQuotMkLpsUVSpec] at h ⊢
  refine lkCps_mono lkIncSpec_mono h fun () _ h1 => lkCps_mono lkListConsSpec_mono h1 ?_
  rintro ⟨tl, ⟨⟩⟩ _ h2; by_cases h0 : tl = 0#64
  · rw [ite_eq_left h0] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right h0] at h2 ⊢
    exact lkCps_mono lkIncSpec_mono h2 fun () _ h3 => lkCps_mono lkListConsSpec_mono h3 himp
private theorem lkCinfoIsKindSpec_mono' (k : BitVec 32) : SpecMono (lkCinfoIsKindSpec k) := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec] at h ⊢
  exact lkCinfoKindSpec_mono _ _ _ _ _ _ h fun _ _ hq => himp _ _ hq
private theorem lkQuotMkExpectedEqTypeSpec_mono' : SpecMono lkQuotMkExpectedEqTypeSpec := by
  rintro ⟨rt, uN, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkQuotMkExpectedEqTypeSpec] at h ⊢
  refine lkCps_mono lkIncSpec_mono h fun () _ h1 => lkCps_mono lkLevelMkParamSpec_mono h1 ?_
  rintro ⟨u, ⟨⟩⟩ _ h2; by_cases hu : u = 0#64
  · rw [ite_eq_left hu] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right hu] at h2 ⊢
    exact lkCps_mono lkExprMkSortSpec_mono h2 fun _ _ h3 =>
      lkCps_mono lkQuotMkRelTySpec_mono h3 fun _ _ h4 => lkCps_mono lkQuotMkForallSpec_mono h4 himp
private theorem lkQuotMkExpectedEqReflTypeSpec_mono' : SpecMono lkQuotMkExpectedEqReflTypeSpec := by
  rintro ⟨rt, nE, uN, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkQuotMkExpectedEqReflTypeSpec] at h ⊢
  refine lkCps_mono lkIncSpec_mono h fun () _ h1 => lkCps_mono lkLevelMkParamSpec_mono h1 ?_
  rintro ⟨u, ⟨⟩⟩ _ h2; by_cases hu : u = 0#64
  · rw [ite_eq_left hu] at h2 ⊢; exact himp _ _ h2
  rw [ite_eq_right hu] at h2 ⊢; generalize h2 = h; repeat qmono_step h
  exact himp _ _ h
private theorem lkQuotMkTypeSpec_mono' : SpecMono lkQuotMkTypeSpec := by
  rintro ⟨rt, lvlU, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkQuotMkTypeSpec] at h ⊢
  refine lkCps_mono lkLevelMkOneSpec_mono h ?_; rintro ⟨one, ⟨⟩⟩ _ h1
  by_cases h10 : one = 0#64
  · rw [ite_eq_left h10] at h1 ⊢; exact himp _ _ h1
  rw [ite_eq_right h10] at h1 ⊢
  refine lkCps_mono lkIncSpec_mono h1 fun () _ h2 =>
    lkCps_mono lkLevelMkMaxRawSpec_mono h2 ?_; rintro ⟨max1u, ⟨⟩⟩ _ h3
  by_cases hm : max1u = 0#64
  · rw [ite_eq_left hm] at h3 ⊢; exact himp _ _ h3
  rw [ite_eq_right hm] at h3 ⊢; generalize h3 = h
  repeat (first | qmono_step h | refine lkCps_mono lkQuotMkRelTySpec_mono h fun _ _ h => ?_)
  exact himp _ _ h
private theorem lkQuotMkMkTypeSpec_mono' : SpecMono lkQuotMkMkTypeSpec := by
  qmono_chain2 lkQuotMkMkTypeSpec
private theorem lkQuotMkLiftTypeSpec_mono' : SpecMono lkQuotMkLiftTypeSpec := by
  qmono_chain2 lkQuotMkLiftTypeSpec
private theorem lkQuotMkIndTypeSpec_mono' : SpecMono lkQuotMkIndTypeSpec := by
  qmono_chain2 lkQuotMkIndTypeSpec
private theorem lkQuotMkCinfoSpec_mono' : SpecMono lkQuotMkCinfoSpec := by
  rintro ⟨rt, nm, lps, ty, kind, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkQuotMkCinfoSpec] at h ⊢
  by_cases ht : ty = 0#64; · rw [ite_eq_left ht] at h ⊢; exact himp _ _ h
  rw [ite_eq_right ht] at h ⊢
  refine lkCps_mono lkIncSpec_mono h fun () _ h => lkCps_mono lkIncSpec_mono h fun () _ h =>
    lkCps_mono lkCvalMkSpec_mono h ?_; rintro ⟨cv, ⟨⟩⟩ _ h
  by_cases hc : cv = 0#64; · rw [ite_eq_left hc] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hc] at h ⊢; refine lkCps_mono lkQuotValMkSpec_mono h ?_; rintro ⟨qv, ⟨⟩⟩ _ h
  by_cases hq : qv = 0#64; · rw [ite_eq_left hq] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hq] at h ⊢; exact lkMkCtorSpecCore_mono h himp
private theorem lkQuotCheckFreshSpec_mono' : SpecMono lkQuotCheckFreshSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkEnvContainsSpec_mono h fun ⟨c, ⟨⟩⟩ _ h => by
    dsimp only at h ⊢; by_cases hc : c ≠ 0#32
    · rw [ite_eq_left hc] at h ⊢; exact hi _ _ h
    rw [ite_eq_right hc] at h ⊢; exact hi _ _ h
private theorem lkQuotAddConstExpSpec_mono' {S_add : Spec [i64, i64, i64, i64] [i32]}
    (hAddM : SpecMono S_add) : SpecMono (lkQuotAddConstExpSpec S_add) :=
  fun _ _ _ _ _ _ h hi => lkCps_mono hAddM h fun ⟨rc, ⟨⟩⟩ _ h => by
    dsimp only at h ⊢; by_cases hc : rc ≠ 0#32
    · rw [ite_eq_left hc] at h ⊢; exact hi _ _ h
    rw [ite_eq_right hc] at h ⊢; exact hi _ _ h
private theorem lkQuotMkNameExpSpec_mono' : SpecMono lkQuotMkNameExpSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkQuotMkNameSpec_mono h fun ⟨nm, ⟨⟩⟩ _ h => by
    dsimp only at h ⊢; by_cases hc : nm = 0#64
    · rw [ite_eq_left hc] at h ⊢; exact hi _ _ h
    rw [ite_eq_right hc] at h ⊢; exact hi _ _ h
private theorem lkQuotMkCinfoExpSpec_mono' : SpecMono lkQuotMkCinfoExpSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkQuotMkCinfoSpec_mono' h fun ⟨ci, ⟨⟩⟩ _ h => by
    dsimp only at h ⊢; by_cases hc : ci = 0#64
    · rw [ite_eq_left hc] at h ⊢; exact hi _ _ h
    rw [ite_eq_right hc] at h ⊢; exact hi _ _ h

local macro "qm_dec_if" p:term:max h:ident himp:ident : tactic =>
  `(tactic| (by_cases hc_ : $p
             · rw [ite_eq_left hc_] at $h:ident ⊢
               exact lkDecList_mono _ _ $h fun _ => $himp _ _
             rw [ite_eq_right hc_] at $h:ident ⊢))

private theorem lkLeanCheckEqTypeSpec_mono' {S_eqv : Spec [i64, i64, i64, i64] [i32]}
    {S_find : Spec [i64, i64, i64, i64] [i64]} (hEqvM : SpecMono S_eqv) (hFindM : SpecMono S_find) :
    SpecMono (lkLeanCheckEqTypeSpec S_eqv S_find) := by
  rintro ⟨rt, pool, env, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkLeanCheckEqTypeSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64; · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hb] at h ⊢
  refine lkCps_mono lkQuotMkNameExpSpec_mono' h ?_; rintro ⟨ok, nmEq, err, ⟨⟩⟩ _ h
  cases ok; · simp only [Bool.not_false, ↓reduceIte] at h ⊢; exact himp _ _ h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  refine lkCps_mono hFindM h ?_; rintro ⟨eqInfo, ⟨⟩⟩ _ h
  qm_dec_if (eqInfo = 0#64) h himp
  refine lkCps_mono (lkCinfoIsKindSpec_mono' 5#32) h ?_; rintro ⟨isInd, ⟨⟩⟩ _ h
  qm_dec_if (isInd = 0#32) h himp
  refine lkCps_mono (lkCinfoCValFieldSpec_mono 1) h fun _ _ h =>
    lkCps_mono lkListLengthSpec_mono h ?_; rintro ⟨nLps, ⟨⟩⟩ _ h
  qm_dec_if (nLps ≠ 1#64) h himp
  refine lkCps_mono (lkFieldGetSpec_mono 0) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 4) h fun _ _ h =>
    lkCps_mono lkListLengthSpec_mono h ?_; rintro ⟨nCt, ⟨⟩⟩ _ h
  qm_dec_if (nCt ≠ 1#64) h himp
  refine lkCps_mono lkListHeadSpec_mono h fun _ _ h =>
    lkCps_mono lkQuotMkExpectedEqTypeSpec_mono' h ?_; rintro ⟨expEq, ⟨⟩⟩ _ h
  qm_dec_if (expEq = 0#64) h himp
  refine lkCps_mono (lkCinfoCValFieldSpec_mono 2) h fun _ _ h =>
    lkCps_mono hEqvM h ?_; rintro ⟨eq1, ⟨⟩⟩ _ h
  qm_dec_if (eq1 = 2#32) h himp; qm_dec_if (eq1 ≠ 1#32) h himp
  refine lkDecList_mono _ _ h fun _ h =>
    lkCps_mono lkListHeadSpec_mono h fun _ _ h =>
    lkCps_mono hFindM h ?_; rintro ⟨rInfo, ⟨⟩⟩ _ h
  qm_dec_if (rInfo = 0#64) h himp
  refine lkCps_mono (lkCinfoCValFieldSpec_mono 1) h fun _ _ h =>
    lkCps_mono lkListLengthSpec_mono h ?_; rintro ⟨nRL, ⟨⟩⟩ _ h
  qm_dec_if (nRL ≠ 1#64) h himp
  refine lkCps_mono lkListHeadSpec_mono h fun _ _ h =>
    lkCps_mono lkQuotMkExpectedEqReflTypeSpec_mono' h ?_; rintro ⟨expR, ⟨⟩⟩ _ h
  qm_dec_if (expR = 0#64) h himp
  refine lkCps_mono (lkCinfoCValFieldSpec_mono 2) h fun _ _ h =>
    lkCps_mono hEqvM h ?_; rintro ⟨eq2, ⟨⟩⟩ _ h
  qm_dec_if (eq2 = 2#32) h himp; qm_dec_if (eq2 ≠ 1#32) h himp
  exact lkDecList_mono _ _ h fun _ => himp _ _

private theorem lkLeanEnvAddQuotSpec_mono' {S_eqv S_add : Spec [i64, i64, i64, i64] [i32]}
    {S_find : Spec [i64, i64, i64, i64] [i64]}
    (hEqvM : SpecMono S_eqv) (hAddM : SpecMono S_add) (hFindM : SpecMono S_find) :
    SpecMono (lkLeanEnvAddQuotSpec S_eqv S_add S_find) := by
  rintro ⟨rt, pool, env, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkLeanEnvAddQuotSpec] at h ⊢
  have hde : ∀ os e m', lkDecList rt os (fun () m'' => Q1 (false, e, ()) m'') m' →
      lkDecList rt os (fun () m'' => Q2 (false, e, ()) m'') m' :=
    fun os _ _ hr => lkDecList_mono rt os hr fun _ => himp _ _
  have hrb : ∀ n2 n1 n0 os m' (q1 q2 : Post []),
      lkQuotRbUnwind rt pool env n2 n1 n0 os q1 m' → (∀ m'', q1 () m'' → q2 () m'') →
      lkQuotRbUnwind rt pool env n2 n1 n0 os q2 m' := fun _ _ _ _ _ _ _ hr hi =>
    lkCps_mono lkEnvEraseSpec_mono hr fun _ _ h1 => lkCps_mono lkEnvEraseSpec_mono h1 fun _ _ h2 =>
      lkCps_mono lkEnvEraseSpec_mono h2 fun _ _ h3 => lkDecList_mono _ _ h3 hi
  have hrbe : ∀ n2 n1 n0 os e m',
      lkQuotRbUnwind rt pool env n2 n1 n0 os (fun () m'' => Q1 (false, e, ()) m'') m' →
      lkQuotRbUnwind rt pool env n2 n1 n0 os (fun () m'' => Q2 (false, e, ()) m'') m' :=
    fun n2 n1 n0 os _ _ hr => hrb n2 n1 n0 os _ _ _ hr fun _ => himp _ _
  by_cases hb : rt = 0#64 ∨ env = 0#64; · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hb] at h ⊢; refine lkCps_mono lkEnvIsQuotInitSpec_mono h ?_; rintro ⟨qi, ⟨⟩⟩ _ h
  by_cases hqi : qi ≠ 0#32; · rw [ite_eq_left hqi] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hqi] at h ⊢
  refine lkExpVoidCps_mono (lkLeanCheckEqTypeSpec_mono' hEqvM hFindM) h
    (fun _ _ => himp _ _) fun _ h =>
    lkExpValCps_mono lkQuotMkNameExpSpec_mono' h (fun _ _ => himp _ _) fun _ _ h =>
    lkExpValCps_mono lkQuotMkNameExpSpec_mono' h (hde _) fun _ _ h =>
    lkExpValCps_mono lkQuotMkNameExpSpec_mono' h (hde _) fun _ _ h =>
    lkExpValCps_mono lkQuotMkNameExpSpec_mono' h (hde _) fun _ _ h =>
    lkExpVoidCps_mono lkQuotCheckFreshSpec_mono' h (hde _) fun _ h =>
    lkExpVoidCps_mono lkQuotCheckFreshSpec_mono' h (hde _) fun _ h =>
    lkExpVoidCps_mono lkQuotCheckFreshSpec_mono' h (hde _) fun _ h =>
    lkExpVoidCps_mono lkQuotCheckFreshSpec_mono' h (hde _) fun _ h =>
    lkExpValCps_mono lkQuotMkNameExpSpec_mono' h (hde _) fun _ _ h =>
    lkExpValCps_mono lkQuotMkNameExpSpec_mono' h (hde _) fun _ _ h =>
    lkExpValCps_mono lkQuotMkNameExpSpec_mono' h (hde _) ?_
  intro _ _ h
  refine lkCps_mono lkIncSpec_mono h fun () _ h => lkCps_mono lkLevelMkParamSpec_mono h ?_
  rintro ⟨lvlU, ⟨⟩⟩ _ h; qm_dec_if (lvlU = 0#64) h himp
  refine lkCps_mono lkIncSpec_mono h fun () _ h => lkCps_mono lkLevelMkParamSpec_mono h ?_
  rintro ⟨lvlV, ⟨⟩⟩ _ h; qm_dec_if (lvlV = 0#64) h himp
  refine lkCps_mono lkIncSpec_mono h fun () _ h => lkCps_mono lkListConsSpec_mono h ?_
  rintro ⟨lpsU, ⟨⟩⟩ _ h; qm_dec_if (lpsU = 0#64) h himp
  refine lkCps_mono lkQuotMkLpsUVSpec_mono' h ?_
  rintro ⟨lpsUV, ⟨⟩⟩ _ h; qm_dec_if (lpsUV = 0#64) h himp
  exact lkCps_mono lkQuotMkTypeSpec_mono' h fun _ _ h =>
    lkExpValCps_mono lkQuotMkCinfoExpSpec_mono' h (hde _) fun _ _ h =>
    lkCps_mono lkQuotMkMkTypeSpec_mono' h fun _ _ h =>
    lkExpValCps_mono lkQuotMkCinfoExpSpec_mono' h (hde _) fun _ _ h =>
    lkCps_mono lkQuotMkLiftTypeSpec_mono' h fun _ _ h =>
    lkExpValCps_mono lkQuotMkCinfoExpSpec_mono' h (hde _) fun _ _ h =>
    lkCps_mono lkQuotMkIndTypeSpec_mono' h fun _ _ h =>
    lkExpValCps_mono lkQuotMkCinfoExpSpec_mono' h (hde _) fun _ _ h =>
    lkExpVoidCps_mono (lkQuotAddConstExpSpec_mono' hAddM) h (hrbe _ _ _ _) fun _ h =>
    lkExpVoidCps_mono (lkQuotAddConstExpSpec_mono' hAddM) h (hrbe _ _ _ _) fun _ h =>
    lkExpVoidCps_mono (lkQuotAddConstExpSpec_mono' hAddM) h (hrbe _ _ _ _) fun _ h =>
    lkExpVoidCps_mono (lkQuotAddConstExpSpec_mono' hAddM) h (hrbe _ _ _ _) fun _ h =>
    lkCps_mono lkEnvMarkQuotInitSpec_mono h fun () _ h =>
      lkCps_mono lkEnvIsEntryCleanSpec_mono h fun ⟨ec, ⟨⟩⟩ _ h => by
        dsimp only at h ⊢
        by_cases hec : ec ≠ 0#32
        · rw [ite_eq_left hec] at h ⊢
          exact lkCps_mono lkEnvMarkQuotClean4Spec_mono h fun () _ h =>
            hrb _ _ _ _ _ _ _ h fun _ => himp _ _
        · rw [ite_eq_right hec] at h ⊢; exact hrb _ _ _ _ _ _ _ h fun _ => himp _ _

local macro "qunwind" hDec:ident h:ident : tactic =>
  `(tactic| (try dsimp only [lkDecList] at $h:ident
             repeat (qstep $hDec lkDecCoreSpec_mono $h)
             sym => fsteps))
local macro "qrb_unwind" hErase:ident hDec:ident h:ident : tactic =>
  `(tactic| (try dsimp only [lkQuotRbUnwind] at $h:ident
             qstep $hErase lkEnvEraseSpec_mono $h; qstep $hErase lkEnvEraseSpec_mono $h
             qstep $hErase lkEnvEraseSpec_mono $h; qunwind $hDec $h))
local macro "qtry_val" hFn:ident hM:term:max hDec:ident h:ident v:ident : tactic =>
  `(tactic| (refine wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $v, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident; sym => fsteps; ftactic => qunwind $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "qtry_void" hFn:ident hM:term:max hDec:ident h:ident : tactic =>
  `(tactic| (refine wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident; sym => fsteps; ftactic => qunwind $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "qtry_rb" hFn:ident hM:term:max hEr:ident hDec:ident h:ident : tactic =>
  `(tactic| (refine wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident
               sym => fsteps; ftactic => qrb_unwind $hEr $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "qchk_eq" v:ident c:term:max hDec:ident h:ident : tactic =>
  `(tactic| (by_cases hc_ : $v = $c
             · rw [ite_eq_left hc_] at $h:ident; subst hc_
               sym => fsteps; ftactic => qunwind $hDec $h
             rw [ite_eq_right hc_] at $h:ident))
local macro "qchk_ne" v:ident c:term:max hDec:ident h:ident : tactic =>
  `(tactic| (by_cases hc_ : $v ≠ $c
             · rw [ite_eq_left hc_] at $h:ident; sym => fsteps; ftactic => qunwind $hDec $h
             rw [ite_eq_right hc_] at $h:ident
             have hce_ : $v = $c := Classical.not_not.mp hc_; subst hce_))
public section
theorem lean__quot_check_fresh_wp (Γ : Env) (hCont : Γ.Has "lk_env_contains" lkEnvContainsSpec) :
    ∀ xs m Q X, lkQuotCheckFreshSpec xs m Q X → Func.wp Γ lean__quot_check_fresh.body xs m Q X := by
  dsimp [lean__quot_check_fresh]; rintro ⟨rt, pool, env, nm, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__quot_check_fresh_body; dsimp only [lkQuotCheckFreshSpec] at h
  sym => fsteps; ftactic =>
  qbind hCont lkEnvContainsSpec_mono h c
  by_cases hc : c ≠ 0#32
  · rw [ite_eq_left hc] at h; sym => fsteps
  · rw [ite_eq_right hc] at h; have hc0 : c = 0#32 := Classical.not_not.mp hc
    subst hc0; sym => fsteps
theorem lean__quot_add_const_wp (Γ : Env) (S_add : Spec [i64, i64, i64, i64] [i32])
    (hAddM : SpecMono S_add) (hAddC : Γ.Has "lk_env_add_const" S_add)
    (hErrRc : Γ.Has "lk_quot_err_of_env_rc" lkQuotErrOfEnvRcSpec) :
    ∀ xs m Q X, lkQuotAddConstExpSpec S_add xs m Q X →
      Func.wp Γ lean__quot_add_const.body xs m Q X := by
  dsimp [lean__quot_add_const]; rintro ⟨rt, pool, env, ci, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__quot_add_const_body; dsimp only [lkQuotAddConstExpSpec] at h
  sym => fsteps; ftactic =>
  qbind hAddC hAddM h rc
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at h; sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hErrRc; dsimp only [vals, Arg.val, lkQuotErrOfEnvRcSpec]
      sym => fsteps
  · rw [ite_eq_right hrc] at h; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc
    subst hrc0; sym => fsteps
theorem lean__quot_mk_name_exp_wp (Γ : Env) (hMkNm : Γ.Has "lk_quot_mk_name" lkQuotMkNameSpec) :
    ∀ xs m Q X, lkQuotMkNameExpSpec xs m Q X →
      Func.wp Γ lean__quot_mk_name_exp.body xs m Q X := by
  dsimp [lean__quot_mk_name_exp]; rintro ⟨rt, pre, spec, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__quot_mk_name_exp_body; dsimp only [lkQuotMkNameExpSpec] at h
  sym => fsteps; ftactic =>
  qbind hMkNm lkQuotMkNameSpec_mono h nm
  by_cases h0 : nm = 0#64
  · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  · rw [ite_eq_right h0] at h; sym => fsteps
theorem lean__quot_mk_cinfo_exp_wp (Γ : Env) (hMkCi : Γ.Has "lk_quot_mk_cinfo" lkQuotMkCinfoSpec) :
    ∀ xs m Q X, lkQuotMkCinfoExpSpec xs m Q X →
      Func.wp Γ lean__quot_mk_cinfo_exp.body xs m Q X := by
  dsimp [lean__quot_mk_cinfo_exp]; rintro ⟨rt, nm, lps, ty, kind, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__quot_mk_cinfo_exp_body; dsimp only [lkQuotMkCinfoExpSpec] at h
  sym => fsteps; ftactic =>
  qbind hMkCi lkQuotMkCinfoSpec_mono' h ci
  by_cases h0 : ci = 0#64
  · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  · rw [ite_eq_right h0] at h; sym => fsteps

/-- FrameCalc V2.9 WP proof for `lean::check_eq_type` (`src/kernel/quot.cpp:19-45`). -/
theorem lean__check_eq_type_wp (Γ : Env) (S_eqv : Spec [i64, i64, i64, i64] [i32])
    (S_find : Spec [i64, i64, i64, i64] [i64]) (hEqvM : SpecMono S_eqv) (hFindM : SpecMono S_find)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hHead : Γ.Has "lk_list_head" lkListHeadSpec)
    (hLen : Γ.Has "lk_list_length" lkListLengthSpec) (hEqv : Γ.Has "lk_expr_eqv" S_eqv)
    (hIsInd : Γ.Has "lk_cinfo_is_induct" (lkCinfoIsKindSpec 5#32))
    (hVal : Γ.Has "lk_cinfo_val" lkCinfoValSpec)
    (hLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1))
    (hTy : Γ.Has "lk_cinfo_type" (lkCinfoCValFieldSpec 2))
    (hCtors : Γ.Has "lk_induct_val_ctors" (lkFieldGetSpec 4))
    (hFind : Γ.Has "lk_env_find_rt" S_find)
    (hMkNmE : Γ.Has "lean__quot_mk_name_exp" lkQuotMkNameExpSpec)
    (hExpEq : Γ.Has "lk_quot_mk_expected_eq_type" lkQuotMkExpectedEqTypeSpec)
    (hExpR : Γ.Has "lk_quot_mk_expected_eq_refl_type" lkQuotMkExpectedEqReflTypeSpec) :
    ∀ xs m Q X, lkLeanCheckEqTypeSpec S_eqv S_find xs m Q X →
      Func.wp Γ lean__check_eq_type.body xs m Q X := by
  dsimp [lean__check_eq_type]; rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__check_eq_type_body; dsimp only [lkLeanCheckEqTypeSpec] at h
  by_cases hb : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases hr0 : rt = 0#64; · subst hr0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have hr0 : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  have he0 : env ≠ 0#64 := fun hx => hb (Or.inr hx)
  sym => fsteps; ftactic =>
  refine wp_call_m hMkNmE lkQuotMkNameExpSpec_mono' h ?_; clear h
  rintro ⟨ok, nmEq, err, ⟨⟩⟩ _ h
  cases ok; · simp only [Bool.not_false, ↓reduceIte] at h; sym => fsteps
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; sym => fsteps; ftactic =>
  qbind hFind hFindM h eqInfo; qchk_eq eqInfo 0#64 hDec h; sym => fsteps; ftactic =>
  qbind hIsInd (lkCinfoIsKindSpec_mono' 5#32) h isInd
  qchk_eq isInd 0#32 hDec h; sym => fsteps; ftactic =>
  qstep hLps (lkCinfoCValFieldSpec_mono 1) h; qbind hLen lkListLengthSpec_mono h nLps
  qchk_ne nLps 1#64 hDec h; sym => fsteps; ftactic =>
  qstep hVal (lkFieldGetSpec_mono 0) h; qstep hCtors (lkFieldGetSpec_mono 4) h
  qbind hLen lkListLengthSpec_mono h nCt; qchk_ne nCt 1#64 hDec h; sym => fsteps; ftactic =>
  qstep hHead lkListHeadSpec_mono h; qbind hExpEq lkQuotMkExpectedEqTypeSpec_mono' h expEq
  qchk_eq expEq 0#64 hDec h; sym => fsteps; ftactic =>
  qstep hTy (lkCinfoCValFieldSpec_mono 2) h; qbind hEqv hEqvM h eq1
  by_cases h2e : eq1 = 2#32
  · rw [ite_eq_left h2e] at h; subst h2e; sym => fsteps; ftactic => qunwind hDec h
  rw [ite_eq_right h2e] at h; qchk_ne eq1 1#32 hDec h; sym => fsteps; ftactic =>
  dsimp only [lkDecList] at h; qstep hDec lkDecCoreSpec_mono h
  qstep hHead lkListHeadSpec_mono h; qbind hFind hFindM h rInfo
  qchk_eq rInfo 0#64 hDec h; sym => fsteps; ftactic =>
  qstep hLps (lkCinfoCValFieldSpec_mono 1) h; qbind hLen lkListLengthSpec_mono h nRL
  qchk_ne nRL 1#64 hDec h; sym => fsteps; ftactic =>
  qstep hHead lkListHeadSpec_mono h; qbind hExpR lkQuotMkExpectedEqReflTypeSpec_mono' h expR
  qchk_eq expR 0#64 hDec h; sym => fsteps; ftactic =>
  qstep hTy (lkCinfoCValFieldSpec_mono 2) h; qbind hEqv hEqvM h eq2
  by_cases h2e2 : eq2 = 2#32
  · rw [ite_eq_left h2e2] at h; subst h2e2; sym => fsteps; ftactic => qunwind hDec h
  rw [ite_eq_right h2e2] at h; qchk_ne eq2 1#32 hDec h; sym => fsteps; ftactic => qunwind hDec h

/-- Thin `extern "C"` wrapper WP proof for `lk_quot_check_eq_type`. -/
theorem lk_quot_check_eq_type_wp (Γ : Env) (S_eqv : Spec [i64, i64, i64, i64] [i32])
    (S_find : Spec [i64, i64, i64, i64] [i64]) (hEqvM : SpecMono S_eqv) (hFindM : SpecMono S_find)
    (hLean : Γ.Has "lean__check_eq_type" (lkLeanCheckEqTypeSpec S_eqv S_find)) :
    ∀ xs m Q X, lkQuotCheckEqTypeSpec S_eqv S_find xs m Q X →
      Func.wp Γ lk_quot_check_eq_type.body xs m Q X := by
  dsimp [lk_quot_check_eq_type]; rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_quot_check_eq_type_body; dsimp only [lkQuotCheckEqTypeSpec] at h
  sym => fsteps; ftactic =>
  refine wp_call_m hLean (lkLeanCheckEqTypeSpec_mono' hEqvM hFindM) h ?_
  rintro ⟨ok, err, ⟨⟩⟩ _ h; cases ok <;> sym => fsteps

/-- FrameCalc V2.9 WP proof for `lean::env_add_quot` (`src/kernel/quot.cpp:47-105`, Lean `4.38.0`),
verifying idempotence, freshness checks, atomic 4-way insert with exact branchless `QuotRollback`
`lk_env_erase` unwinding, and zero-leak RAII cleanup! -/
theorem lean__env_add_quot_wp (Γ : Env) (S_eqv S_add : Spec [i64, i64, i64, i64] [i32])
    (S_find : Spec [i64, i64, i64, i64] [i64])
    (hEqvM : SpecMono S_eqv) (hAddM : SpecMono S_add) (hFindM : SpecMono S_find)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsSpec)
    (hParam : Γ.Has "lk_level_mk_param" lkLevelMkParamSpec)
    (hIsQ : Γ.Has "lk_env_is_quot_init" lkEnvIsQuotInitSpec)
    (hMarkQ : Γ.Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec)
    (hIsClean : Γ.Has "lk_env_is_entry_clean" lkEnvIsEntryCleanSpec)
    (hMkQ4 : Γ.Has "lk_env_mark_quot_clean4" lkEnvMarkQuotClean4Spec)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseSpec)
    (hLpsUV : Γ.Has "lk_quot_mk_lps_uv" lkQuotMkLpsUVSpec)
    (hMkTy : Γ.Has "lk_quot_mk_type" lkQuotMkTypeSpec)
    (hMkMk : Γ.Has "lk_quot_mk_mk_type" lkQuotMkMkTypeSpec)
    (hMkLift : Γ.Has "lk_quot_mk_lift_type" lkQuotMkLiftTypeSpec)
    (hMkInd : Γ.Has "lk_quot_mk_ind_type" lkQuotMkIndTypeSpec)
    (hFresh : Γ.Has "lean__quot_check_fresh" lkQuotCheckFreshSpec)
    (hAddE : Γ.Has "lean__quot_add_const" (lkQuotAddConstExpSpec S_add))
    (hMkNmE : Γ.Has "lean__quot_mk_name_exp" lkQuotMkNameExpSpec)
    (hMkCiE : Γ.Has "lean__quot_mk_cinfo_exp" lkQuotMkCinfoExpSpec)
    (hChk : Γ.Has "lean__check_eq_type" (lkLeanCheckEqTypeSpec S_eqv S_find)) :
    ∀ xs m Q X, lkLeanEnvAddQuotSpec S_eqv S_add S_find xs m Q X →
      Func.wp Γ lean__env_add_quot.body xs m Q X := by
  dsimp [lean__env_add_quot]; rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__env_add_quot_body; dsimp only [lkLeanEnvAddQuotSpec] at h
  by_cases hb : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases hr0 : rt = 0#64; · subst hr0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have hr0 : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  have he0 : env ≠ 0#64 := fun hx => hb (Or.inr hx)
  sym => fsteps; ftactic =>
  qbind hIsQ lkEnvIsQuotInitSpec_mono h qi
  by_cases hqi : qi ≠ 0#32; · rw [ite_eq_left hqi] at h; sym => fsteps
  rw [ite_eq_right hqi] at h; have hqi0 : qi = 0#32 := Classical.not_not.mp hqi
  subst hqi0; sym => fsteps; ftactic =>
  refine wp_call_m hChk (lkLeanCheckEqTypeSpec_mono' hEqvM hFindM) h ?_; clear h
  rintro ⟨ok, chk, ⟨⟩⟩ _ h
  cases ok; · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; clear hIsQ hChk; sym => fsteps; ftactic =>
  refine wp_call_m hMkNmE lkQuotMkNameExpSpec_mono' h ?_; clear h; rintro ⟨ok1, nmQ, e1, ⟨⟩⟩ _ h
  cases ok1; · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
  qtry_val hMkNmE lkQuotMkNameExpSpec_mono' hDec h nmMk; sym => fsteps; ftactic =>
  qtry_val hMkNmE lkQuotMkNameExpSpec_mono' hDec h nmL; sym => fsteps; ftactic =>
  qtry_val hMkNmE lkQuotMkNameExpSpec_mono' hDec h nmI; sym => fsteps; ftactic =>
  qtry_void hFresh lkQuotCheckFreshSpec_mono' hDec h; sym => fsteps; ftactic =>
  qtry_void hFresh lkQuotCheckFreshSpec_mono' hDec h; sym => fsteps; ftactic =>
  qtry_void hFresh lkQuotCheckFreshSpec_mono' hDec h; sym => fsteps; ftactic =>
  qtry_void hFresh lkQuotCheckFreshSpec_mono' hDec h; clear hFresh; sym => fsteps; ftactic =>
  qtry_val hMkNmE lkQuotMkNameExpSpec_mono' hDec h nmEq; sym => fsteps; ftactic =>
  qtry_val hMkNmE lkQuotMkNameExpSpec_mono' hDec h nmU; sym => fsteps; ftactic =>
  qtry_val hMkNmE lkQuotMkNameExpSpec_mono' hDec h nmV; clear hMkNmE; sym => fsteps; ftactic =>
  qstep hInc lkIncSpec_mono h; qbind hParam lkLevelMkParamSpec_mono h lvlU
  qchk_eq lvlU 0#64 hDec h; sym => fsteps; ftactic =>
  qstep hInc lkIncSpec_mono h; qbind hParam lkLevelMkParamSpec_mono h lvlV
  qchk_eq lvlV 0#64 hDec h; sym => fsteps; ftactic =>
  qstep hInc lkIncSpec_mono h; qbind hCons lkListConsSpec_mono h lpsU
  qchk_eq lpsU 0#64 hDec h; sym => fsteps; ftactic =>
  qbind hLpsUV lkQuotMkLpsUVSpec_mono' h lpsUV
  qchk_eq lpsUV 0#64 hDec h; clear hInc hParam hCons hLpsUV; sym => fsteps; ftactic =>
  qstep hMkTy lkQuotMkTypeSpec_mono' h
  qtry_val hMkCiE lkQuotMkCinfoExpSpec_mono' hDec h ciQ; sym => fsteps; ftactic =>
  qstep hMkMk lkQuotMkMkTypeSpec_mono' h
  qtry_val hMkCiE lkQuotMkCinfoExpSpec_mono' hDec h ciMk; sym => fsteps; ftactic =>
  qstep hMkLift lkQuotMkLiftTypeSpec_mono' h
  qtry_val hMkCiE lkQuotMkCinfoExpSpec_mono' hDec h ciL; sym => fsteps; ftactic =>
  qstep hMkInd lkQuotMkIndTypeSpec_mono' h
  qtry_val hMkCiE lkQuotMkCinfoExpSpec_mono' hDec h ciI
  clear hMkTy hMkMk hMkLift hMkInd hMkCiE; sym => fsteps; ftactic =>
  qtry_rb hAddE (lkQuotAddConstExpSpec_mono' hAddM) hErase hDec h; sym => fsteps; ftactic =>
  qtry_rb hAddE (lkQuotAddConstExpSpec_mono' hAddM) hErase hDec h; sym => fsteps; ftactic =>
  qtry_rb hAddE (lkQuotAddConstExpSpec_mono' hAddM) hErase hDec h; sym => fsteps; ftactic =>
  qtry_rb hAddE (lkQuotAddConstExpSpec_mono' hAddM) hErase hDec h; sym => fsteps; ftactic =>
  qstep hMarkQ lkEnvMarkQuotInitSpec_mono h
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jc, ⟨⟩⟩ ⟨hJc, _⟩; dsimp only [Blocks.get] at hJc
    qbind hIsClean lkEnvIsEntryCleanSpec_mono h ec
    by_cases hec : ec ≠ 0#32
    · rw [ite_eq_left hec] at h; sym => fsteps; ftactic =>
        qstep hMkQ4 lkEnvMarkQuotClean4Spec_mono h
        apply hJc; qrb_unwind hErase hDec h
    · rw [ite_eq_right hec] at h; have hec0 : ec = 0#32 := Classical.not_not.mp hec; subst hec0
      sym => fsteps; ftactic => qrb_unwind hErase hDec h

/-- Thin `extern "C"` wrapper WP proof for `lk_env_add_quot`. -/
theorem lk_env_add_quot_wp (Γ : Env) (S_eqv S_add : Spec [i64, i64, i64, i64] [i32])
    (S_find : Spec [i64, i64, i64, i64] [i64])
    (hEqvM : SpecMono S_eqv) (hAddM : SpecMono S_add) (hFindM : SpecMono S_find)
    (hLean : Γ.Has "lean__env_add_quot" (lkLeanEnvAddQuotSpec S_eqv S_add S_find)) :
    ∀ xs m Q X, lkEnvAddQuotSpec S_eqv S_add S_find xs m Q X →
      Func.wp Γ lk_env_add_quot.body xs m Q X := by
  dsimp [lk_env_add_quot]; rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_add_quot_body; dsimp only [lkEnvAddQuotSpec] at h
  sym => fsteps; ftactic =>
  refine wp_call_m hLean (lkLeanEnvAddQuotSpec_mono' hEqvM hAddM hFindM) h ?_
  rintro ⟨ok, err, ⟨⟩⟩ _ h; cases ok <;> sym => fsteps

end

private theorem lkQuotProofs_std3_bundle : True := by
  let _ := @lkQuotMod_checkAcyclic; let _ := @lkQuotBuildCertMod_checkAcyclicTrie
  let _ := @lkQuotBuildCertMod_moduleOk; let _ := @lkQuotBuildCertUnit
  let _ := @lean__quot_check_fresh_wp; let _ := @lean__quot_add_const_wp
  let _ := @lean__quot_mk_name_exp_wp; let _ := @lean__quot_mk_cinfo_exp_wp
  let _ := @lean__check_eq_type_wp; let _ := @lk_quot_check_eq_type_wp
  let _ := @lean__env_add_quot_wp; let _ := @lk_env_add_quot_wp
  let _ := @lkEnvAddQuotPure_idempotent; let _ := @lkEnvAddQuotPure_sound_trEnv
  trivial

#assert_std3 lkQuotProofs_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
