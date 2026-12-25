/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Declaration-Containment Stream Postcondition & Loop Induction
(`SingleFile/UnivV2QuotAndNonIndSoundDeclContains`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Declaration-Name Extraction & Containment Predicates:**
   - `lkDeclDeclaredNames`: enumerates every constant name declared by `d : LkDecl`
     (`axDecl`, `defnDecl`, `thmDecl`, `opaqueDecl`, `quotDecl` -> all `4` `Quot*` names,
     `mutualDefnDecl`, `inductDecl` -> each inductive type, its `.rec` recursor, and all ctors).
   - `LkEnvContainsDecl lkenv d` & `VEnvContainsDecl env d`: every `nm ∈ lkDeclDeclaredNames d`
     is bound in `lkenv` and reflected in `env.constants (lkNameToVName nm)`.
   - `SfStreamSoundDeclContainsCastB8 (ds : List LkDecl)` &
     `SfBytesSoundDeclContainsCastB8 (bs : List UInt8)` &
     `lkSfV2SingleFileStd3DeclContainsPost`: strengthens `SfStreamSoundCastB8` with explicit
     containment of every decoded declaration `d ∈ ds` in both `lkenv'` and `env'`.
2. **Per-Declaration Containment Lemmas & Non-Inductive `lk_env_add_decl` Closure:**
   - Proves `LkEnvContainsDecl` + `VEnvContainsDecl` for `axDecl`, `defnDecl`, `thmDecl`,
     `quotDecl`, and `inductDecl` (`VInductDecl.addInduct`), plus monotonicity under
     `env.LE env'` and `EnvFreshAligned`.
   - `sfV2Leaf_addDecl_nonInd_sound_declContains`: strengthens `sfV2Leaf_addDecl_nonInd_sound`
     across all `4` non-inductive supported decl kinds with `LkEnvContainsDecl lkenv' decl ∧
     VEnvContainsDecl env' decl`.
3. **Exact Loop Induction Lifting Per-Step `lkenv_i → lkenv_{i+1}` into
   `SfStreamSoundDeclContainsCastB8 ds`:**
   - `lkSfV2LoopStepSoundDeclContainsCastB`,
     `lkSfV2CheckDeclsHooksSpec_declContains_castB_sound_ext`, and
     `lkSfV2CheckFileFromEmptySpec_declContains_castB_sound_ext`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.DeclCicBridge Env.InductiveCicBridge
open Env.AddDecl Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkEnvAddQuotPure lkQuotCheckEqTypePure)
open TypeChecker.Spec TypeChecker.EngineProofs
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel KernelV2 SimpleInductV2 Wp
open FullWpCanon FullWpBadHdr FullWpL1Env FullWpL1Check FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeStructBase UnivLeafUpdQuotSafeUpd UnivLeafQuotSafeCore
open UnivAddDeclOwned UnivAddDeclCoreWp UnivAddDeclCoreWpQuotCheck UnivAddDeclIndWpBase
open UnivAddDeclIndWp
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivSingleFileDeclLoop
open UnivArenaSnapWpBase UnivArenaSnapWpExprBase UnivArenaSnapWpExpr UnivArenaSnapWpZone
open UnivArenaSnapWpZoneOps
open UnivArenaSnapWpZoneWalk UnivArenaSnapWpZoneQuotInstall
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpTop
open UnivV2DriverBodyCloseChain UnivV2DriverBodyCloseSound
open UnivV2Std3GateWpBase UnivV2Std3GateWpTop
open UnivV2CapstoneWireGates
open UnivV2IndObsBase
open UnivV2CapstoneSoundStepBase UnivV2CapstoneSoundStepGates UnivV2CapstoneSoundStepCore
open UnivV2SoundStepLeafCloseDet UnivV2SoundStepLeafCloseAddDeclBase
open UnivV2SoundStepLeafCloseAddDecl UnivV2SoundStepLeafCloseTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2QuotAndNonIndSoundDeclContains leaked arch imports: {arch.toList}"

attribute [local irreducible] sfL1WpEnv sfCanonΓL1 sfDecRealSpec lkSfV2AdPostPreDeclHooks

public section

/-! ## 1. Declaration-Name Extraction & Strengthened Stream Postcondition -/

/-- Exact list of constant names declared by `d : LkDecl`:
- `axDecl`, `defnDecl`, `thmDecl`, `opaqueDecl`: the single declared constant name;
- `quotDecl`: all `4` quotient kernel constants (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`);
- `mutualDefnDecl`: all definition names in the mutual block;
- `inductDecl`: every inductive type name `I`, its canonical recursor `I.rec`, and every
  constructor name `c`. -/
@[expose] def lkDeclDeclaredNames : LkDecl → List LkName
  | .axDecl v => [v.toConstantVal.name]
  | .defnDecl v => [v.toConstantVal.name]
  | .thmDecl v => [v.toConstantVal.name]
  | .opaqueDecl v => [v.toConstantVal.name]
  | .quotDecl =>
      [lkStrName1 "Quot", lkStrName2 "Quot" "mk",
       lkStrName2 "Quot" "lift", lkStrName2 "Quot" "ind"]
  | .mutualDefnDecl vs => vs.map fun v => v.toConstantVal.name
  | .inductDecl _ _ types _ =>
      types.flatMap fun it =>
        it.name :: (.str it.name "rec".toUTF8.toList) :: it.ctors.map fun c => c.name

/-- Every constant name declared by `d` is present in `lkenv`. -/
@[expose] def LkEnvContainsDecl (lkenv : LkEnv) (d : LkDecl) : Prop :=
  ∀ nm ∈ lkDeclDeclaredNames d, ∃ ci : LkConstInfo, lkenv.find? nm = some ci

/-- Every constant name declared by `d` is reflected in `env.constants`. -/
@[expose] def VEnvContainsDecl (env : Spec.VEnv) (d : LkDecl) : Prop :=
  ∀ nm ∈ lkDeclDeclaredNames d, ∃ vc : VConstant, env.constants (lkNameToVName nm) = some vc

/-- Strengthened 19-rule `CastB` stream soundness postcondition on decoded `ds : List LkDecl`:
in addition to `WFStd3CastB (· ≤ 8)`, `TrEnvCastB`, `EnvFreshAligned`, `VEnv.empty.LE env'`,
and `¬ ∃ t, HasTypeCastB ... False`, explicitly asserts that EVERY decoded declaration `d ∈ ds`
has all of its declared constant names recorded in `lkenv'` and reflected in `env'`! -/
@[expose] def SfStreamSoundDeclContainsCastB8 (ds : List LkDecl) : Prop :=
  ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv' : LkEnv) (env' : Spec.VEnv),
    WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
    TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
    EnvFreshAligned lkenv' env' ∧
    Spec.VEnv.empty.LE env' ∧
    (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
    (∀ d ∈ ds, LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d)

/-- Byte-level strengthened 19-rule `CastB` soundness postcondition carrying decoded `ds`
containment (`SfStreamSoundDeclContainsCastB8 ds`). -/
@[expose] def SfBytesSoundDeclContainsCastB8 (bs : List UInt8) : Prop :=
  ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ SfStreamSoundDeclContainsCastB8 ds

/-- Strengthened 1-input V2 `std3` native postcondition requiring explicit containment of
every decoded declaration `d ∈ ds` in the resulting well-formed consistent environment. -/
@[expose] def lkSfV2SingleFileStd3DeclContainsPost : NativePost :=
  fun ins obs => obs.outs.size = 1 ∧ obs.outs[0]!.length = 8 ∧
    match ins[0]? with
    | none => True
    | some bs =>
      obs.rc = 0#64 → SfBytesSoundDeclContainsCastB8 bs

/-- Projection from `SfStreamSoundDeclContainsCastB8 ds` to `SfStreamSoundCastB8`. -/
theorem sfStreamSoundDeclContainsCastB8_to_streamSound {ds : List LkDecl}
    (h : SfStreamSoundDeclContainsCastB8 ds) : SfStreamSoundCastB8 := by
  obtain ⟨bs', b', oc', lke', env', hwf, htr, hfr, hle, hcons, _⟩ := h
  exact ⟨bs', b', oc', lke', env', hwf, htr, hfr, hle, hcons⟩

/-- Projection from `SfBytesSoundDeclContainsCastB8 bs` to `SfBytesSoundCastB8 bs`. -/
theorem sfBytesSoundDeclContainsCastB8_to_bytesSound {bs : List UInt8}
    (h : SfBytesSoundDeclContainsCastB8 bs) : SfBytesSoundCastB8 bs := by
  obtain ⟨ds, hdec, hsnd⟩ := h
  exact ⟨ds, hdec, sfStreamSoundDeclContainsCastB8_to_streamSound hsnd⟩

/-- Projection from `lkSfV2SingleFileStd3DeclContainsPost` to `lkSfV2SingleFileStd3Post`. -/
theorem lkSfV2SingleFileStd3DeclContainsPost_to_std3Post {ins : NativeInputs}
    {obs : NativeObs} (h : lkSfV2SingleFileStd3DeclContainsPost ins obs) :
    lkSfV2SingleFileStd3Post ins obs := by
  refine ⟨h.1, h.2.1, ?_⟩
  have h3 := h.2.2
  cases h0 : ins[0]? with
  | none => trivial
  | some bs =>
    rw [h0] at h3
    intro hrc
    exact sfBytesSoundDeclContainsCastB8_to_bytesSound (h3 hrc)

/-! ## 2. `TrEnvCastB` / `EnvFreshAligned` / `VEnv.LE` Containment Transfers -/

/-- `TrEnvCastB` reflects `LkEnvContainsDecl` directly into `VEnvContainsDecl`. -/
theorem lkEnvContainsDecl_to_vEnv {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {d : LkDecl}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (h : LkEnvContainsDecl lkenv d) : VEnvContainsDecl env d := by
  intro nm hnm
  obtain ⟨ci, hfind⟩ := h nm hnm
  obtain ⟨vc, hvc, _⟩ := htr.consts_tr nm ci hfind
  exact ⟨vc, hvc⟩

/-- `EnvFreshAligned` reflects `VEnvContainsDecl` directly back into `LkEnvContainsDecl`. -/
theorem vEnvContainsDecl_to_lkEnv {lkenv : LkEnv} {env : Spec.VEnv} {d : LkDecl}
    (hal : EnvFreshAligned lkenv env) (h : VEnvContainsDecl env d) :
    LkEnvContainsDecl lkenv d := by
  intro nm hnm
  obtain ⟨vc, hvc⟩ := h nm hnm
  cases hf : lkenv.find? nm with
  | some ci => exact ⟨ci, rfl⟩
  | none =>
    have hnone := hal nm hf
    rw [hnone] at hvc; cases hvc

/-- Monotonicity of `VEnvContainsDecl` along `Spec.VEnv.LE`. -/
theorem vEnvContainsDecl_mono_le {env1 env2 : Spec.VEnv} {d : LkDecl}
    (hle : env1.LE env2) (h : VEnvContainsDecl env1 d) : VEnvContainsDecl env2 d := by
  intro nm hnm
  obtain ⟨vc, hvc⟩ := h nm hnm
  exact ⟨vc, hle.1 (lkNameToVName nm) vc hvc⟩

/-- Monotonicity of `LkEnvContainsDecl` across any `Spec.VEnv.LE` step via `TrEnvCastB` +
`EnvFreshAligned` (no separate `LkEnv` monotonicity proof needed!). -/
theorem lkEnvContainsDecl_mono_of_vEnv_le {InBound : Nat → Prop} {budSub bud : VBudget}
    {env1 env2 : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv1 lkenv2 : LkEnv} {d : LkDecl}
    (htr1 : TrEnvCastB InBound budSub bud env1 oc lkenv1)
    (hle : env1.LE env2) (hal2 : EnvFreshAligned lkenv2 env2)
    (h : LkEnvContainsDecl lkenv1 d) : LkEnvContainsDecl lkenv2 d :=
  vEnvContainsDecl_to_lkEnv hal2 (vEnvContainsDecl_mono_le hle (lkEnvContainsDecl_to_vEnv htr1 h))

/-- `LkEnv.addConst` records the added constant in `lkenv'`. -/
theorem lkEnv_find_addConst_self {lkenv lkenv' : LkEnv} {ci : LkConstInfo}
    (hadd : lkenv.addConst ci = some lkenv') : lkenv'.find? ci.name = some ci := by
  unfold LkEnv.addConst at hadd
  cases hc : lkenv.contains ci.name with
  | true => simp [hc] at hadd
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd
    subst hadd
    simp [LkEnv.find?]

/-- Containment for `axDecl` after `LkEnv.addConst (.axInfo av)`. -/
theorem lkEnvContainsDecl_ax_of_addConst {lkenv lkenv' : LkEnv} {av : LkAxiomVal}
    (hadd : lkenv.addConst (.axInfo av) = some lkenv') :
    LkEnvContainsDecl lkenv' (.axDecl av) := by
  intro nm hnm
  simp only [lkDeclDeclaredNames, List.mem_singleton] at hnm
  subst hnm
  exact ⟨.axInfo av, by
    simpa [LkConstInfo.name, LkConstInfo.toConstantVal] using lkEnv_find_addConst_self hadd⟩

/-- Containment for `defnDecl` after `LkEnv.addConst (.defnInfo dv)`. -/
theorem lkEnvContainsDecl_defn_of_addConst {lkenv lkenv' : LkEnv} {dv : LkDefinitionVal}
    (hadd : lkenv.addConst (.defnInfo dv) = some lkenv') :
    LkEnvContainsDecl lkenv' (.defnDecl dv) := by
  intro nm hnm
  simp only [lkDeclDeclaredNames, List.mem_singleton] at hnm
  subst hnm
  exact ⟨.defnInfo dv, by
    simpa [LkConstInfo.name, LkConstInfo.toConstantVal] using lkEnv_find_addConst_self hadd⟩

/-- Containment for `thmDecl` after `LkEnv.addConst (.thmInfo tv)`. -/
theorem lkEnvContainsDecl_thm_of_addConst {lkenv lkenv' : LkEnv} {tv : LkTheoremVal}
    (hadd : lkenv.addConst (.thmInfo tv) = some lkenv') :
    LkEnvContainsDecl lkenv' (.thmDecl tv) := by
  intro nm hnm
  simp only [lkDeclDeclaredNames, List.mem_singleton] at hnm
  subst hnm
  exact ⟨.thmInfo tv, by
    simpa [LkConstInfo.name, LkConstInfo.toConstantVal] using lkEnv_find_addConst_self hadd⟩

/-- Containment for `quotDecl` whenever `lkenv.quotInit = true` (via `TrEnvCastB.quot_tr` +
`EnvFreshAligned`), covering BOTH fresh `addQuot` and idempotent repeated `quotDecl`! -/
theorem vEnvContainsDecl_quot_of_quotInit {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv) (hqi : lkenv.quotInit = true) :
    VEnvContainsDecl env .quotDecl := by
  have hQ := htr.quot_tr hqi
  intro nm hnm
  simp only [lkDeclDeclaredNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl
  · exact ⟨_, by simpa [lkNameToVName_lkStrName1, vNameQuot] using hQ.1⟩
  · exact ⟨_, by simpa [lkNameToVName_lkStrName2, vNameQuotMk] using hQ.2.1⟩
  · exact ⟨_, by simpa [lkNameToVName_lkStrName2, vNameQuotLift] using hQ.2.2.1⟩
  · exact ⟨_, by simpa [lkNameToVName_lkStrName2, vNameQuotInd] using hQ.2.2.2.1⟩

/-- `lkEnvAddQuotPure lkenv = .ok lkenv'` always yields `lkenv'.quotInit = true`. -/
theorem lkEnvAddQuotPure_quotInit_true {lkenv lkenv' : LkEnv}
    (hqOk : lkEnvAddQuotPure lkenv = .ok lkenv') : lkenv'.quotInit = true := by
  unfold lkEnvAddQuotPure at hqOk
  cases hqi : lkenv.quotInit with
  | true =>
    simp only [hqi, ↓reduceIte, Except.ok.injEq] at hqOk
    subst hqOk; exact hqi
  | false =>
    simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hqOk
    cases hchk : lkQuotCheckEqTypePure lkenv with
    | false => simp [hchk] at hqOk
    | true =>
      simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqOk
      split at hqOk
      · cases hqOk
      · injection hqOk with hEq; subst hEq; rfl

end

private theorem foldl_addConstRaw_pres {α : Type} (f : α → VName × VConstant) :
    ∀ (xs : List α) (acc : Spec.VEnv) (nm : VName) (vc : VConstant),
      (∀ x ∈ xs, (f x).1 ≠ nm) →
      acc.constants nm = some vc →
      (xs.foldl (fun a x => a.addConstRaw (f x).1 (f x).2) acc).constants nm = some vc
  | [], _, _, _, _, h => h
  | x :: xs, acc, nm, vc, hne, h => by
    refine foldl_addConstRaw_pres f xs _ nm vc
      (fun y hy => hne y (List.mem_cons_of_mem _ hy)) ?_
    simp [Spec.VEnv.addConstRaw, Ne.symm (hne x List.mem_cons_self), h]

private theorem foldl_addConstRaw_mem {α : Type} (f : α → VName × VConstant) :
    ∀ (xs : List α) (acc : Spec.VEnv) (x : α),
      x ∈ xs →
      ∃ vc, (xs.foldl (fun a y => a.addConstRaw (f y).1 (f y).2) acc).constants (f x).1 = some vc
  | [], _, _, hx => nomatch hx
  | y :: ys, acc, x, hx => by
    by_cases hIn : ∃ z ∈ ys, (f z).1 = (f x).1
    · obtain ⟨z, hz, heq⟩ := hIn
      have ⟨vc, hvc⟩ := foldl_addConstRaw_mem f ys (acc.addConstRaw (f y).1 (f y).2) z hz
      exact ⟨vc, heq ▸ hvc⟩
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨(f x).2, foldl_addConstRaw_pres f ys (acc.addConstRaw (f x).1 (f x).2) (f x).1
          (f x).2 (fun z hz hEq => hIn ⟨z, hz, hEq⟩) (by simp [Spec.VEnv.addConstRaw])⟩
      · exact absurd ⟨x, htl, rfl⟩ hIn

private theorem addCtors_pres_some (decl : VInductDecl) :
    ∀ (ts : List VInductType) (acc : Spec.VEnv) (nm : VName),
      (∃ vc, acc.constants nm = some vc) →
      ∃ vc, (ts.foldl (fun a it =>
        it.ctors.foldl (fun a' c => a'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩)
          a) acc).constants nm = some vc
  | [], _, _, h => h
  | it :: ts, acc, nm, h => by
    refine addCtors_pres_some decl ts _ nm ?_
    have hInner : ∀ (cs : List VInductCtor) (a0 : Spec.VEnv),
        (∃ vc, a0.constants nm = some vc) →
        ∃ vc, (cs.foldl (fun a' c => a'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩)
          a0).constants nm = some vc := by
      intro cs; induction cs with
      | nil => intro _ h0; exact h0
      | cons c cs ih =>
        intro a0 ⟨vc0, h0⟩
        refine ih _ ?_
        by_cases he : c.name = nm
        · subst he
          exact ⟨⟨decl.uvars, decl.ctorTypeExpr it c⟩, by simp [Spec.VEnv.addConstRaw]⟩
        · exact ⟨vc0, by simp [Spec.VEnv.addConstRaw, Ne.symm he, h0]⟩
    exact hInner it.ctors acc h

private theorem addCtors_mem_ctor (decl : VInductDecl) :
    ∀ (ts : List VInductType) (acc : Spec.VEnv) (it : VInductType) (c : VInductCtor),
      it ∈ ts → c ∈ it.ctors →
      ∃ vc, (ts.foldl (fun a it' =>
        it'.ctors.foldl (fun a' c' => a'.addConstRaw c'.name ⟨decl.uvars, decl.ctorTypeExpr it' c'⟩)
          a) acc).constants c.name = some vc
  | [], _, _, _, hit, _ => nomatch hit
  | it0 :: ts, acc, it, c, hit, hc => by
    rcases List.mem_cons.mp hit with rfl | htl
    · refine addCtors_pres_some decl ts _ c.name ?_
      exact foldl_addConstRaw_mem
        (fun c' : VInductCtor => (c'.name, ⟨decl.uvars, decl.ctorTypeExpr it c'⟩))
        it.ctors acc c hc
    · exact addCtors_mem_ctor decl ts _ it c htl hc

private theorem addRecs_go_pres_some (decl : VInductDecl) :
    ∀ (d : Nat) (acc : Spec.VEnv) (ts : List VInductType) (nm : VName),
      (∃ vc, acc.constants nm = some vc) →
      ∃ vc, (VInductDecl.addRecs.go decl d acc ts).constants nm = some vc
  | _, _, [], _, h => h
  | d, acc, it :: ts, nm, ⟨vc0, h0⟩ => by
    dsimp only [VInductDecl.addRecs.go]
    refine addRecs_go_pres_some decl (d + 1) _ ts nm ?_
    by_cases he : it.name.mkRec = nm
    · subst he
      exact ⟨⟨decl.recUvars, decl.recTypeExpr d it⟩, by simp [Spec.VEnv.addConstRaw]⟩
    · exact ⟨vc0, by simp [Spec.VEnv.addConstRaw, Ne.symm he, h0]⟩

private theorem addRecs_go_mem_rec (decl : VInductDecl) :
    ∀ (d : Nat) (acc : Spec.VEnv) (ts : List VInductType) (it : VInductType),
      it ∈ ts →
      ∃ vc, (VInductDecl.addRecs.go decl d acc ts).constants it.name.mkRec = some vc
  | _, _, [], _, hit => nomatch hit
  | d, acc, it0 :: ts, it, hit => by
    dsimp only [VInductDecl.addRecs.go]
    rcases List.mem_cons.mp hit with rfl | htl
    · exact addRecs_go_pres_some decl (d + 1) _ ts it.name.mkRec
        ⟨⟨decl.recUvars, decl.recTypeExpr d it⟩, by simp [Spec.VEnv.addConstRaw]⟩
    · exact addRecs_go_mem_rec decl (d + 1) _ ts it htl

private theorem addDefEqList_constants (env : Spec.VEnv) :
    ∀ (ds : List VDefEq), (env.addDefEqList ds).constants = env.constants
  | [] => rfl
  | d :: ds => addDefEqList_constants (env.addDefEq d) ds

public section

/-- `VInductDecl.addInduct` unconditionally records every inductive type name, every `.rec`
recursor name, and every constructor name in `(vd.addInduct env).constants`! -/
theorem vInductDecl_addInduct_contains_all (vd : VInductDecl) (env : Spec.VEnv)
    {it : VInductType} (hit : it ∈ vd.types) :
    (∃ vc, (vd.addInduct env).constants it.name = some vc) ∧
    (∃ vc, (vd.addInduct env).constants it.name.mkRec = some vc) ∧
    (∀ c ∈ it.ctors, ∃ vc, (vd.addInduct env).constants c.name = some vc) := by
  unfold VInductDecl.addInduct
  rw [addDefEqList_constants]
  refine ⟨?_, ?_, ?_⟩
  · refine addRecs_go_pres_some vd 0 _ vd.types it.name ?_
    refine addCtors_pres_some vd vd.types _ it.name ?_
    exact foldl_addConstRaw_mem (fun it' => (it'.name, ⟨vd.uvars, vd.indTypeExpr it'⟩))
      vd.types env it hit
  · exact addRecs_go_mem_rec vd 0 _ vd.types it hit
  · intro c hc
    exact addRecs_go_pres_some vd 0 _ vd.types c.name
      (addCtors_mem_ctor vd vd.types _ it c hit hc)

/-- Lifts `vInductDecl_addInduct_contains_all` to `VEnvContainsDecl` on any `LkDecl.inductDecl`
whose names match `vd.types`. -/
theorem vEnvContainsDecl_induct_of_addInduct {vd : VInductDecl} {env : Spec.VEnv}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    (hMatch : ∀ it ∈ tys,
      ∃ vit ∈ vd.types,
        vit.name = lkNameToVName it.name ∧
        ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) :
    VEnvContainsDecl (vd.addInduct env) (.inductDecl lps np tys isU) := by
  intro nm hnm
  simp only [lkDeclDeclaredNames, List.mem_flatMap] at hnm
  obtain ⟨it, hit, hmem⟩ := hnm
  obtain ⟨vit, hvit, hnmEq, hctors⟩ := hMatch it hit
  have ⟨hT, hR, hC⟩ := vInductDecl_addInduct_contains_all vd env hvit
  simp only [List.mem_cons, List.mem_map] at hmem
  rcases hmem with rfl | rfl | ⟨c, hc, rfl⟩
  · rwa [← hnmEq]
  · have hRecEq : lkNameToVName (.str it.name "rec".toUTF8.toList) = vit.name.mkRec := by
      rw [hnmEq]; rfl
    rwa [hRecEq]
  · obtain ⟨vc, hvc, hcnm⟩ := hctors c hc
    rw [← hcnm]; exact hC vc hvc

/-! ## 3. Strengthened Non-Inductive `lk_env_add_decl` Soundness with Decl Containment -/

end

private theorem dc_same_mem_env_sync {rt envPtr : BitVec 64} {H4 H4C : LkHeapMap}
    {lke' lkeC : LkEnv} {FA FB : Mem 64 → Prop} {m4 : Mem 64}
    (hCoreA : (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lke' ⋆ FA) m4)
    (hCoreB : (SfLiveEnvCore (lkConcreteHeapDen rt) H4C envPtr lkeC ⋆ FB) m4) :
    lkeC.quotInit = lke'.quotInit ∧
    (∀ nm ci, lkeC.find? nm = some ci → ∃ ci', lke'.find? nm = some ci') := by
  have hmA : (LkLiveHeapInvCore rt H4 ⋆ lkEnvLiveMem H4 envPtr lke' ⋆ FA) m4 := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hCoreA; fperm hCoreA
  have hmB : (LkLiveHeapInvCore rt H4C ⋆ lkEnvLiveMem H4C envPtr lkeC ⋆ FB) m4 := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hCoreB; fperm hCoreB
  obtain ⟨mCA, mEA, huA, hdA, hCA, hEA⟩ := sep_iff.mp (by fperm hmA :
    (LkLiveHeapInvCore rt H4 ⋆ (lkEnvLiveMem H4 envPtr lke' ⋆ FA)) m4)
  obtain ⟨mCB, mEB, huB, hdB, hCB, hEB⟩ := sep_iff.mp (by fperm hmB :
    (LkLiveHeapInvCore rt H4C ⋆ (lkEnvLiveMem H4C envPtr lkeC ⋆ FB)) m4)
  obtain ⟨liveA, hAtA⟩ := lkLiveHeapInvCore_iff_at.mp hCA
  obtain ⟨liveB, hAtB⟩ := lkLiveHeapInvCore_iff_at.mp hCB
  obtain ⟨_, _, mObjA, hRoA, hmSpA, _⟩ := lkLiveHeapInvCoreAt_split_mObj
    (sep_iff.mpr ⟨mCA, mEA, huA, hdA, hAtA, hEA⟩)
  obtain ⟨_, _, mObjB, hRoB, hmSpB, _⟩ := lkLiveHeapInvCoreAt_split_mObj
    (sep_iff.mpr ⟨mCB, mEB, huB, hdB, hAtB, hEB⟩)
  obtain ⟨mLA, mPA, huLA, hdLA, ⟨_, esA, capA, lenA, tombA, verA, upGenA, qiA, tlA, slotsA,
    hqiA, _, hslA, _, hsndA, _, hmLA⟩, hPA⟩ := sep_iff.mp (by fperm hmA :
    (lkEnvLiveMem H4 envPtr lke' ⋆ _) m4)
  obtain ⟨mLB, mPB, huLB, hdLB, ⟨_, esB, capB, lenB, tombB, verB, upGenB, qiB, tlB, slotsB,
    hqiB, _, hslB, _, _, hcmpB, hmLB⟩, hPB⟩ := sep_iff.mp (by fperm hmB :
    (lkEnvLiveMem H4C envPtr lkeC ⋆ _) m4)
  have hZA := sep_iff.mpr ⟨mLA, mPA, huLA, hdLA, hmLA, hPA⟩
  have hZB := sep_iff.mpr ⟨mLB, mPB, huLB, hdLB, hmLB, hPB⟩
  have hqiEq : qiB = qiA := by
    unfold lkEnvStructMem at hZA hZB
    have e1 := loadVal_cell (t := i32) (by decide) (by fperm hZB :
      (cell (t := i32) (envPtr + 32#64) qiB ⋆ _) m4)
    have e2 := loadVal_cell (t := i32) (by decide) (by fperm hZA :
      (cell (t := i32) (envPtr + 32#64) qiA ⋆ _) m4)
    rw [e1] at e2; exact Option.some.inj e2
  refine ⟨by rw [← hqiB, ← hqiA, hqiEq], fun nm ci hfindB => ?_⟩
  obtain ⟨entB, hentB, hstB, hnmB, _, _⟩ := hcmpB nm ci hfindB
  have hesEq : esB = esA := by
    unfold lkEnvStructMem at hZA hZB
    have e1 := loadVal_cell64 (by fperm hZB : (cell64 envPtr esB ⋆ _) m4)
    have e2 := loadVal_cell64 (by fperm hZA : (cell64 envPtr esA ⋆ _) m4)
    rw [e1] at e2; exact Option.some.inj e2
  have hcapEq : capB = capA := by
    unfold lkEnvStructMem at hZA hZB
    have e1 := loadVal_cell64 (by fperm hZB : (cell64 (envPtr + 8#64) capB ⋆ _) m4)
    have e2 := loadVal_cell64 (by fperm hZA : (cell64 (envPtr + 8#64) capA ⋆ _) m4)
    rw [e1] at e2; exact Option.some.inj e2
  have hCapNe : capA ≠ 0#64 := fun h0 => by
    have hnil : slotsB = [] := List.eq_nil_of_length_eq_zero (by rw [hslB, hcapEq, h0]; rfl)
    rw [hnil] at hentB; cases hentB
  rw [ite_eq_right hCapNe] at hZA
  rw [hcapEq, ite_eq_right hCapNe, hesEq] at hZB
  have hEntEq : ∀ {base : BitVec 64} {xs ys : List LkEnvEntryVal} {R1 R2 : Mem 64 → Prop},
      xs.length = ys.length → (lkEnvEntriesMem base xs ⋆ R1) m4 →
      (lkEnvEntriesMem base ys ⋆ R2) m4 → xs = ys := by
    intro base xs; induction xs generalizing base with
    | nil => intro ys _ _ hl _ _; cases ys <;> simp at hl ⊢
    | cons x xs ih =>
      intro ys R1 R2 hl h1 h2
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        simp only [lkEnvEntriesMem] at h1 h2
        rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
        unfold LkEnvEntryVal.atPtr at h1 h2
        have e0 : x0 = y0 := Option.some.inj
          ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
        have e1 : x1 = y1 := Option.some.inj
          ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
        have e2 : x2 = y2 := Option.some.inj
          ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
        have e3 : x3 = y3 := Option.some.inj
          ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
        subst e0 e1 e2 e3
        exact congrArg _ (ih (Nat.succ.inj hl) (by fperm h1) (by fperm h2))
  have hSlEq : slotsB = slotsA :=
    hEntEq (by rw [hslB, hcapEq, hslA]) (by fperm hZB) (by fperm hZA)
  rw [hSlEq] at hentB
  obtain ⟨nmA, ciA, hnmA, _, _, _, hfindA⟩ := hsndA entB hentB hstB
  have hnmEq := sameMem_name_det hRoB hRoA (by fperm hmSpB) (by fperm hmSpA) hnmB hnmA
  subst hnmEq; exact ⟨ciA, hfindA⟩

private theorem dc_cont_quot (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt envPtr stRaw hooks declPtr ctxRaw opsRaw : BitVec 64}
    {lkenv : LkEnv} {H2 : LkHeapMap} {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop}
    {m3 : Mem 64} {addrs : LkTcCallbackAddrs}
    (hDecl2 : LiveDeclIn H2 declPtr .quotDecl)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
    (hDecl : lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ sfEnvAddQuot0Spec
      (sfLeanAddAxiomGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddDefnGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddThmGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (lkLeanAddOpaqueSpec Ψ sfExprCheckStructuralGenSpec sfEnvStoreConst0Spec)
      (sfLeanAddMutualLocalSpec Ψ))
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3 (fun _ _ => True) (fun _ _ _ _ => False)) :
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (lkenvC : LkEnv) (H4C : LkHeapMap) (F4C : Mem 64 → Prop),
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4C envPtr lkenvC ⋆ F4C) m4 ∧
            (∀ nm ∈ lkDeclDeclaredNames .quotDecl,
              (∃ ci, lkenvC.find? nm = some ci) ∨ lkenvC.quotInit = true))
      (fun _ _ _ _ => False) := by
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
    ctxRaw opsRaw RoFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw hooks ctxRaw opsRaw RoFrame
  have hqPtr : declPtr = 9#64 := hDecl2; subst hqPtr
  dsimp only [lkCWrapVoidSpec] at hDecl
  replace hDecl := ad_qCps_to_spec hDecl
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at hDecl
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ (9#64 : BitVec 64) = 0#64
  · refine v2PreDeclHooks_has_addDecl_real ro Ψ hxb hΨm hL1 (S_quot := fun _ _ _ _ => False)
      (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
      _ m3 _ (fun _ _ _ _ => False) ?_
    dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkCps]; rw [ite_eq_left h0]
    intro h; exact absurd h (by decide)
  rw [ite_eq_right h0] at hDecl
  replace hDecl := ad_qCps_to_spec hDecl
  dsimp only [lkObjTagSpec] at hDecl
  simp only [show isTaggedScalar 9#64 = true by decide, ↓reduceIte,
    show (lkUnbox 9#64).setWidth 32 = 4#32 by decide, ne_eq, not_true_eq_false] at hDecl
  replace hDecl := ad_qCps_to_spec hDecl
  have hQWp := sfEnvAddQuot0_castB_sound_zone hndRt hKmF hZone3 hDecl
  let S_q : Spec [i64, i64, i64] [i32] := fun xs mx Px _ =>
    xs = (rt, 0#64, envPtr, ()) ∧ mx = m3 ∧
    ∀ (rc : BitVec 32) m'',
      (lkCps lkExpectOkRcSpec (rt, rc, ()) (fun _ _ => True) m'' ∧
       (rc = 0#32 → ∃ lkenv',
         sfOpsDenEnvFramedWf rt addrs opsRaw H2 Roots ExtFrame
           (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)])
           false m'' envPtr lkenv' ∧ lkEnvAddQuotPure lkenv = .ok lkenv')) →
      Px (rc, ()) m''
  have hSqM : SpecMono S_q := fun _ _ _ _ _ _ ⟨h1, h2, hk⟩ hi =>
    ⟨h1, h2, fun rc m'' hr => hi _ _ (hk rc m'' hr)⟩
  have hSqL1 : sfL1WpEnv.Has "lk_env_add_quot" S_q := fun xs mx Px Xx ⟨h1, h2, hk⟩ => by
    subst h1; subst mx
    exact sfL1WpEnv_xFree "lk_env_add_quot" [i64, i64, i64] [i32]
      (rt, 0#64, envPtr, ()) m3 Px (fun _ _ _ _ => False) Xx
      (sfL1WpEnv_postMono "lk_env_add_quot" [i64, i64, i64] [i32]
        (rt, 0#64, envPtr, ()) m3 _ Px (fun _ _ _ _ => False)
        (fun ⟨rc, ⟨⟩⟩ m'' hr => hk rc m'' hr) hQWp)
  refine v2PreDeclHooks_has_addDecl_real ro Ψ hxb hΨm hL1 hSqM hSqL1
    _ m3 _ (fun _ _ _ _ => False) ?_
  dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps]
  rw [ite_eq_right h0]; dsimp only [lkObjTagSpec]
  simp only [show isTaggedScalar 9#64 = true by decide, ↓reduceIte,
    show (lkUnbox 9#64).setWidth 32 = 4#32 by decide, ne_eq, not_true_eq_false]
  refine ⟨rfl, rfl, fun rc m'' ⟨hq, hres⟩ => ?_⟩
  replace hq := ad_qCps_to_spec hq
  dsimp only [lkExpectOkRcSpec, lkCps] at hq ⊢
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at hq ⊢; intro h; exact absurd h hrc
  rw [ite_eq_right hrc] at hq ⊢; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
  obtain ⟨lkenv', hDen', hqOk⟩ := hres rfl
  obtain ⟨H4, _, F4, _, _, _, _, _, hCore4⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
  intro _
  exact ⟨lkenv', H4, region opsRaw 56 ⋆ ExtFrame ⋆ F4, by fperm hCore4,
    fun _ _ => Or.inr (lkEnvAddQuotPure_quotInit_true hqOk)⟩

private theorem dc_cont_ax (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt envPtr stRaw hooks declPtr ctxRaw opsRaw : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {envD : LkDecodeEnvData}
    {av : LkAxiomVal} {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop}
    {m3 : Mem 64} {addrs : LkTcCallbackAddrs} {okVal : List Nat → Prop}
    (hGate : LkDeclStd3GateOk H2 envD (.axDecl av))
    (hDecl2 : LiveDeclIn H2 declPtr (.axDecl av)) (hRootDecl : Roots declPtr)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.axDecl av))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw
          opsRaw RoFrame)
        [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams (.axDecl av)))
      addrs Ψ lkenv envPtr)
    (hup : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m3)
    (hDecl : lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ sfEnvAddQuot0Spec
      (sfLeanAddAxiomGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddDefnGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddThmGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (lkLeanAddOpaqueSpec Ψ sfExprCheckStructuralGenSpec sfEnvStoreConst0Spec)
      (sfLeanAddMutualLocalSpec Ψ))
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3 (fun _ _ => True) (fun _ _ _ _ => False)) :
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (lkenvC : LkEnv) (H4C : LkHeapMap) (F4C : Mem 64 → Prop),
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4C envPtr lkenvC ⋆ F4C) m4 ∧
            LkEnvContainsDecl lkenvC (.axDecl av))
      (fun _ _ _ _ => False) := by
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
    ctxRaw opsRaw RoFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw hooks ctxRaw opsRaw RoFrame
  obtain ⟨Hcur, hLeCur, hInvCur⟩ := ad_zone_liveHeapInv hZone3
  have hReachDecl : HeapReach H2 Roots declPtr := TwoZoneReach.root hRootDecl
  refine v2PreDeclHooks_has_addDecl_real ro Ψ hxb hΨm hL1 (S_quot := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
    _ m3 _ (fun _ _ _ _ => False) ?_
  dsimp only [lkCWrapVoidSpec] at hDecl ⊢
  replace hDecl := ad_qCps_to_spec hDecl; refine ad_spec_to_qCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; intro h; exact absurd h (by decide)
  rw [ite_eq_right h0] at hDecl ⊢
  replace hDecl := ad_qCps_to_spec hDecl; refine ad_spec_to_qCps ?_
  dsimp only [lkObjTagSpec] at hDecl ⊢
  obtain ⟨vp0, hc0, cv0, hc1, hcv0⟩ := hDecl2
  have hRvp : HeapReach H2 Roots vp0 := ad_reach_child hReachDecl hc0 List.mem_cons_self
  have hRcv : HeapReach H2 Roots cv0 := ad_reach_child hRvp hc1 List.mem_cons_self
  have hc0H := ad_liftCtor hLeCur hReachDecl hc0
  have hc1H := ad_liftCtor hLeCur hRvp hc1
  rw [hc0.2.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
  rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [ad_ctor_tag_det hInvCur hc0H hmH, ite_eq_right (by decide),
    ite_eq_left (by decide)] at hbr ⊢
  replace hbr := ad_qCps_to_spec hbr; refine ad_spec_to_qCps ?_
  dsimp only [sfLeanAddAxiomGenRealSpec] at hbr ⊢
  have h0' : ¬ (rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true) :=
    by rintro (rfl | rfl | rfl | hs); exact h0 (.inl rfl); exact h0 (.inr (.inl rfl))
       exact h0 (.inr (.inr rfl)); rw [hc0.2.1] at hs; cases hs
  rw [ite_eq_right h0'] at hbr ⊢
  replace hbr := ad_qCps_to_spec hbr; refine ad_spec_to_qCps ?_
  dsimp only [lkObjTagSpec] at hbr ⊢; rw [hc0.2.1] at hbr ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
  rcases hbr with ⟨hdr2, Rh2, hmH2, hbr2⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
  rw [ad_ctor_tag_det hInvCur hc0H hmH2, ite_eq_right (by decide)] at hbr2 ⊢
  replace hbr2 := ad_qCps_to_spec hbr2; refine ad_spec_to_qCps ?_
  dsimp only [lkFieldGetSpec] at hbr2 ⊢
  rcases hbr2 with ⟨v, Rv, hmv, hbr3⟩; refine ⟨v, Rv, hmv, ?_⟩
  have hv : v = vp0 := liveCtor_field_det hInvCur hc0H (idx := 0) (by simp) hmv; subst v
  rw [ite_eq_left (by decide)] at hbr3 ⊢
  replace hbr3 := ad_qCps_to_spec hbr3; refine ad_spec_to_qCps ?_
  dsimp only [lkCtorGetSpec] at hbr3 ⊢
  rcases hbr3 with ⟨cv, Rcv, hmcv, hbr4⟩; refine ⟨cv, Rcv, hmcv, ?_⟩
  have hcv : cv = cv0 :=
    liveCtor_field_det hInvCur hc1H (idx := 0) (by simp) (by simpa using hmcv)
  subst cv
  replace hbr4 := ad_qCps_to_spec hbr4; refine ad_spec_to_qCps ?_
  dsimp only [lkScalarU8GetSpec] at hbr4 ⊢
  rcases hbr4 with ⟨iu, Riu, hmiu, hCv⟩; refine ⟨iu, Riu, hmiu, ?_⟩
  have hiu : iu = (if av.isUnsafe then 1 else 0 : UInt8).toBitVec :=
    ad_scalar0_det hInvCur hc1H (by simpa using hmiu)
  rw [hiu, hGate.1.1] at hCv ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ((0 : UInt8).toBitVec.setWidth 32) = 0#32 by
    decide] at hCv ⊢
  replace hCv := ad_expVoid_to_spec hCv; refine ad_spec_to_expVoid ?_
  have hCv' := sfLeanCheckConstantValRealSpec_castB_sound_zone hndRt okVal hKmF hOpsAl hcv0
    hRcv htc hLvlB hZone3 hCv
  refine ad_checkCval_to_local hup
    (sfLeanCheckConstantValRealSpec_mono hΨm lkCheckNameSpec_mono_cic _ _ _ _ _ _ hCv' ?_)
  rintro ⟨ok1, e1, ⟨⟩⟩ m1 ⟨hq1, he1, hres1⟩
  cases ok1
  · simp only [↓reduceIte] at hq1 ⊢; intro h; exact absurd h (he1 rfl)
  simp only [Bool.true_eq_false, ↓reduceIte] at hq1 ⊢
  obtain ⟨hFresh, _, _, hEnv1, _⟩ := hres1 rfl
  replace hq1 := ad_qCps_to_spec hq1; refine ad_spec_to_qCps ?_
  refine sfEnvStoreConst0_walk_zone hKmF (ci := .axInfo av)
    ⟨vp0, hc0, cv0, hc1, hcv0⟩ hRootDecl hEnv1 hFresh (fun e m' he _ h => absurd h he)
    (fun lkenv' m2 hDen' hadd _ _ => ?_) hq1
  obtain ⟨H4, _, F4, _, _, _, _, _, hCore4⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
  exact ⟨lkenv', H4, region opsRaw 56 ⋆ ExtFrame ⋆ F4, by fperm hCore4,
    lkEnvContainsDecl_ax_of_addConst hadd⟩

private theorem dc_cont_defn (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt envPtr stRaw hooks declPtr ctxRaw opsRaw : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {envD : LkDecodeEnvData}
    {dv : LkDefinitionVal} {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop}
    {m3 : Mem 64} {addrs : LkTcCallbackAddrs} {okVal : List Nat → Prop}
    (hGate : LkDeclStd3GateOk H2 envD (.defnDecl dv))
    (hRef : LkEnvDataReflectsLkEnv H2 envD lkenv)
    (hDecl2 : LiveDeclIn H2 declPtr (.defnDecl dv)) (hRootDecl : Roots declPtr)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.defnDecl dv))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw
          opsRaw RoFrame)
        [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams (.defnDecl dv)))
      addrs Ψ lkenv envPtr)
    (hup : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m3)
    (hDecl : lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ sfEnvAddQuot0Spec
      (sfLeanAddAxiomGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddDefnGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddThmGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (lkLeanAddOpaqueSpec Ψ sfExprCheckStructuralGenSpec sfEnvStoreConst0Spec)
      (sfLeanAddMutualLocalSpec Ψ))
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3 (fun _ _ => True) (fun _ _ _ _ => False)) :
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (lkenvC : LkEnv) (H4C : LkHeapMap) (F4C : Mem 64 → Prop),
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4C envPtr lkenvC ⋆ F4C) m4 ∧
            LkEnvContainsDecl lkenvC (.defnDecl dv))
      (fun _ _ _ _ => False) := by
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
    ctxRaw opsRaw RoFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw hooks ctxRaw opsRaw RoFrame
  obtain ⟨Hcur, hLeCur, hInvCur⟩ := ad_zone_liveHeapInv hZone3
  have hReachDecl : HeapReach H2 Roots declPtr := TwoZoneReach.root hRootDecl
  have hpol : Std3DeclPolicy env lkenv (.defnDecl dv) :=
    lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
  refine v2PreDeclHooks_has_addDecl_real ro Ψ hxb hΨm hL1 (S_quot := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
    _ m3 _ (fun _ _ _ _ => False) ?_
  dsimp only [lkCWrapVoidSpec] at hDecl ⊢
  replace hDecl := ad_qCps_to_spec hDecl; refine ad_spec_to_qCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; intro h; exact absurd h (by decide)
  rw [ite_eq_right h0] at hDecl ⊢
  replace hDecl := ad_qCps_to_spec hDecl; refine ad_spec_to_qCps ?_
  dsimp only [lkObjTagSpec] at hDecl ⊢
  obtain ⟨vp0, hc0, cv0, val0, hp0, ap0, hc1, hcv0, hval0, hhints0, hall0⟩ := hDecl2
  have hRvp : HeapReach H2 Roots vp0 := ad_reach_child hReachDecl hc0 List.mem_cons_self
  have hRcv : HeapReach H2 Roots cv0 := ad_reach_child hRvp hc1 List.mem_cons_self
  have hRval : HeapReach H2 Roots val0 :=
    ad_reach_child hRvp hc1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc0H := ad_liftCtor hLeCur hReachDecl hc0
  have hc1H := ad_liftCtor hLeCur hRvp hc1
  rw [hc0.2.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
  rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [ad_ctor_tag_det hInvCur hc0H hmH, ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
  replace hbr := ad_qCps_to_spec hbr; refine ad_spec_to_qCps ?_
  dsimp only [sfLeanAddDefnGenRealSpec] at hbr ⊢
  have h0' : ¬ (rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true) :=
    by rintro (rfl | rfl | rfl | hs); exact h0 (.inl rfl); exact h0 (.inr (.inl rfl))
       exact h0 (.inr (.inr rfl)); rw [hc0.2.1] at hs; cases hs
  rw [ite_eq_right h0'] at hbr ⊢
  replace hbr := ad_qCps_to_spec hbr; refine ad_spec_to_qCps ?_
  dsimp only [lkObjTagSpec] at hbr ⊢; rw [hc0.2.1] at hbr ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
  rcases hbr with ⟨hdr2, Rh2, hmH2, hbr2⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
  rw [ad_ctor_tag_det hInvCur hc0H hmH2, ite_eq_right (by decide)] at hbr2 ⊢
  replace hbr2 := ad_qCps_to_spec hbr2; refine ad_spec_to_qCps ?_
  dsimp only [lkFieldGetSpec] at hbr2 ⊢
  rcases hbr2 with ⟨v, Rv, hmv, hbr3⟩; refine ⟨v, Rv, hmv, ?_⟩
  have hv : v = vp0 := liveCtor_field_det hInvCur hc0H (idx := 0) (by simp) hmv; subst v
  replace hbr3 := ad_qCps_to_spec hbr3; refine ad_spec_to_qCps ?_
  dsimp only [lkCtorGetSpec] at hbr3 ⊢
  rcases hbr3 with ⟨cv, Rcv, hmcv, hbr4⟩; refine ⟨cv, Rcv, hmcv, ?_⟩
  have hcv : cv = cv0 :=
    liveCtor_field_det hInvCur hc1H (idx := 0) (by simp) (by simpa using hmcv)
  subst cv
  replace hbr4 := ad_qCps_to_spec hbr4; refine ad_spec_to_qCps ?_
  dsimp only [lkFieldGetSpec] at hbr4 ⊢
  rcases hbr4 with ⟨val, Rval, hmval, hbr5⟩; refine ⟨val, Rval, hmval, ?_⟩
  have hval : val = val0 := liveCtor_field_det hInvCur hc1H (idx := 1) (by simp) hmval; subst val
  replace hbr5 := ad_qCps_to_spec hbr5; refine ad_spec_to_qCps ?_
  dsimp only [lkScalarU8GetSpec] at hbr5 ⊢
  rcases hbr5 with ⟨saf, Rsaf, hmsaf, hCv⟩; refine ⟨saf, Rsaf, hmsaf, ?_⟩
  have hsaf : saf = dv.safety.toU8.toNat.toUInt8.toBitVec :=
    ad_scalar0_det hInvCur hc1H
      (show (cell (t := i8) (vp0 + BitVec.ofNat 64 (8 + [cv0, val0, hp0, ap0].length * 8)) saf ⋆
        Rsaf) m3 by simpa using hmsaf)
  rw [hsaf, hpol.1] at hCv ⊢
  simp only [LkDefSafety.toU8,
    show ((1#8 : BitVec 8).toNat.toUInt8.toBitVec.setWidth 32) = 1#32 by decide,
    ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32),
    ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hCv ⊢
  replace hCv := ad_expVoid_to_spec hCv; refine ad_spec_to_expVoid ?_
  have hCv' := sfLeanCheckConstantValRealSpec_castB_sound_zone hndRt okVal hKmF hOpsAl hcv0
    hRcv htc (fun us hl hok => (hLvlB us hl hok).1) hZone3 hCv
  refine ad_checkCval_to_local hup
    (sfLeanCheckConstantValRealSpec_mono hΨm lkCheckNameSpec_mono_cic _ _ _ _ _ _ hCv' ?_)
  rintro ⟨ok1, e1, ⟨⟩⟩ m1 ⟨h1, he1, hres1⟩
  cases ok1
  · simp only [↓reduceIte] at h1 ⊢; intro h; exact absurd h (he1 rfl)
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, _, hEnv1, ty', u, htrTy, _, _, hHasTy⟩ := hres1 rfl
  replace h1 := ad_expVoid_to_spec h1; refine ad_spec_to_expVoid ?_
  have hVal' := sfLeanCheckValHasTypeRealSpec_castB_sound_zone (pool := 0#64) hndRt okVal hKmF
    hOpsAl hcv0 hRcv htc hnd htrTy hHasTy (fun us hl hok => (hLvlB us hl hok).2) hEnv1
    (ad_zone_denExpr hEnv1 hRval hval0) h1
  refine sfLeanCheckValHasTypeRealSpec_mono hΨm _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m2 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; intro h; exact absurd h (he2 rfl)
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv2, _⟩ := hres2 rfl
  replace hq2 := ad_qCps_to_spec hq2; refine ad_spec_to_qCps ?_
  refine sfEnvStoreConst0_walk_zone hKmF (ci := .defnInfo dv)
    ⟨vp0, hc0, cv0, val0, hp0, ap0, hc1, hcv0, hval0, hhints0, hall0⟩ hRootDecl hEnv2 hFresh
    (fun e m' he _ h => absurd h he) (fun lkenv' m4 hDen' hadd _ _ => ?_) hq2
  obtain ⟨H4, _, F4, _, _, _, _, _, hCore4⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
  exact ⟨lkenv', H4, region opsRaw 56 ⋆ ExtFrame ⋆ F4, by fperm hCore4,
    lkEnvContainsDecl_defn_of_addConst hadd⟩

private theorem dc_cont_thm (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt envPtr stRaw hooks declPtr ctxRaw opsRaw : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap}
    {tv : LkTheoremVal} {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop}
    {m3 : Mem 64} {addrs : LkTcCallbackAddrs} {okVal : List Nat → Prop}
    (hDecl2 : LiveDeclIn H2 declPtr (.thmDecl tv)) (hRootDecl : Roots declPtr)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.thmDecl tv))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw
          opsRaw RoFrame)
        [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams (.thmDecl tv)))
      addrs Ψ lkenv envPtr)
    (hup : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m3)
    (hDecl : lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ sfEnvAddQuot0Spec
      (sfLeanAddAxiomGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddDefnGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (sfLeanAddThmGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec)
      (lkLeanAddOpaqueSpec Ψ sfExprCheckStructuralGenSpec sfEnvStoreConst0Spec)
      (sfLeanAddMutualLocalSpec Ψ))
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3 (fun _ _ => True) (fun _ _ _ _ => False)) :
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (lkenvC : LkEnv) (H4C : LkHeapMap) (F4C : Mem 64 → Prop),
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4C envPtr lkenvC ⋆ F4C) m4 ∧
            LkEnvContainsDecl lkenvC (.thmDecl tv))
      (fun _ _ _ _ => False) := by
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
    ctxRaw opsRaw RoFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw hooks ctxRaw opsRaw RoFrame
  obtain ⟨Hcur, hLeCur, hInvCur⟩ := ad_zone_liveHeapInv hZone3
  have hReachDecl : HeapReach H2 Roots declPtr := TwoZoneReach.root hRootDecl
  refine v2PreDeclHooks_has_addDecl_real ro Ψ hxb hΨm hL1 (S_quot := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
    _ m3 _ (fun _ _ _ _ => False) ?_
  dsimp only [lkCWrapVoidSpec] at hDecl ⊢
  replace hDecl := ad_qCps_to_spec hDecl; refine ad_spec_to_qCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; intro h; exact absurd h (by decide)
  rw [ite_eq_right h0] at hDecl ⊢
  replace hDecl := ad_qCps_to_spec hDecl; refine ad_spec_to_qCps ?_
  dsimp only [lkObjTagSpec] at hDecl ⊢
  obtain ⟨vp0, hc0, cv0, val0, ap0, hc1, hcv0, hval0, hall0⟩ := hDecl2
  obtain ⟨nm0, lps0, ty0, hcCv, hnm0, hlps0, hty0⟩ := hcv0
  have hRvp : HeapReach H2 Roots vp0 := ad_reach_child hReachDecl hc0 List.mem_cons_self
  have hRcv : HeapReach H2 Roots cv0 := ad_reach_child hRvp hc1 List.mem_cons_self
  have hRval : HeapReach H2 Roots val0 :=
    ad_reach_child hRvp hc1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hRty : HeapReach H2 Roots ty0 :=
    ad_reach_child hRcv hcCv
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hc0H := ad_liftCtor hLeCur hReachDecl hc0
  have hc1H := ad_liftCtor hLeCur hRvp hc1
  have hcCvH := ad_liftCtor hLeCur hRcv hcCv
  rw [hc0.2.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
  rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [ad_ctor_tag_det hInvCur hc0H hmH, ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
  replace hbr := ad_qCps_to_spec hbr; refine ad_spec_to_qCps ?_
  dsimp only [sfLeanAddThmGenRealSpec] at hbr ⊢
  have h0' : ¬ (rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true) :=
    by rintro (rfl | rfl | rfl | hs); exact h0 (.inl rfl); exact h0 (.inr (.inl rfl))
       exact h0 (.inr (.inr rfl)); rw [hc0.2.1] at hs; cases hs
  rw [ite_eq_right h0'] at hbr ⊢
  replace hbr := ad_qCps_to_spec hbr; refine ad_spec_to_qCps ?_
  dsimp only [lkObjTagSpec] at hbr ⊢; rw [hc0.2.1] at hbr ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
  rcases hbr with ⟨hdr2, Rh2, hmH2, hbr2⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
  rw [ad_ctor_tag_det hInvCur hc0H hmH2, ite_eq_right (by decide)] at hbr2 ⊢
  replace hbr2 := ad_qCps_to_spec hbr2; refine ad_spec_to_qCps ?_
  dsimp only [lkFieldGetSpec] at hbr2 ⊢
  rcases hbr2 with ⟨v, Rv, hmv, hbr3⟩; refine ⟨v, Rv, hmv, ?_⟩
  have hv : v = vp0 := liveCtor_field_det hInvCur hc0H (idx := 0) (by simp) hmv; subst v
  rw [ite_eq_left (by decide)] at hbr3 ⊢
  by_cases hops : opsRaw = 0#64
  · rw [ite_eq_left hops] at hbr3 ⊢; intro h; exact absurd h (by decide)
  rw [ite_eq_right hops] at hbr3 ⊢
  rcases hbr3 with ⟨ipFn, Rip, hmip, hbr4⟩; refine ⟨ipFn, Rip, hmip, ?_⟩
  by_cases hip0 : ipFn = 0#64
  · rw [ite_eq_left hip0] at hbr4 ⊢; intro h; exact absurd h (by decide)
  rw [ite_eq_right hip0] at hbr4 ⊢
  replace hbr4 := ad_qCps_to_spec hbr4; refine ad_spec_to_qCps ?_
  dsimp only [lkCtorGetSpec] at hbr4 ⊢
  rcases hbr4 with ⟨cv, Rcv, hmcv, hbr5⟩; refine ⟨cv, Rcv, hmcv, ?_⟩
  have hcv : cv = cv0 :=
    liveCtor_field_det hInvCur hc1H (idx := 0) (by simp) (by simpa using hmcv)
  subst cv
  replace hbr5 := ad_qCps_to_spec hbr5; refine ad_spec_to_qCps ?_
  dsimp only [lkFieldGetSpec] at hbr5 ⊢
  rcases hbr5 with ⟨ty, Rty, hmty, hbr6⟩; refine ⟨ty, Rty, hmty, ?_⟩
  have hty : ty = ty0 := liveCtor_field_det hInvCur hcCvH (idx := 2) (by simp) hmty; subst ty
  replace hbr6 := ad_qCps_to_spec hbr6; refine ad_spec_to_qCps ?_
  dsimp only [lkFieldGetSpec] at hbr6 ⊢
  rcases hbr6 with ⟨val, Rval, hmval, hCv⟩; refine ⟨val, Rval, hmval, ?_⟩
  have hval : val = val0 := liveCtor_field_det hInvCur hc1H (idx := 1) (by simp) hmval; subst val
  replace hCv := ad_expVoid_to_spec hCv; refine ad_spec_to_expVoid ?_
  have hCv' := sfLeanCheckConstantValRealSpec_castB_sound_zone hndRt okVal hKmF hOpsAl
    ⟨nm0, lps0, ty0, hcCv, hnm0, hlps0, hty0⟩ hRcv htc (fun us hl hok => (hLvlB us hl hok).1)
    hZone3 hCv
  refine ad_checkCval_to_local hup
    (sfLeanCheckConstantValRealSpec_mono hΨm lkCheckNameSpec_mono_cic _ _ _ _ _ _ hCv' ?_)
  rintro ⟨ok1, e1, ⟨⟩⟩ m1 ⟨h1, he1, hres1⟩
  cases ok1
  · simp only [↓reduceIte] at h1 ⊢; intro h; exact absurd h (he1 rfl)
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, hLcTy, hEnv1, ty', u, htrTy, _, _, hHasTy⟩ := hres1 rfl
  dsimp only [lkExpBoolCps, lkCps, lkTcIsPropSpec] at h1 ⊢
  rcases h1 with ⟨pFn, tcP, oeP, RP, hmP, hkP⟩
  have hSlots1 := ad_zone_ops_slot hEnv1
  have rflPFn : pFn = addrs.isPropFn := hSlots1.1 pFn _ (by fperm hmP); subst rflPFn
  have rflTcP : tcP = addrs.tcCtx := hSlots1.2 tcP _ (by fperm hmP); subst rflTcP
  obtain ⟨mRP, mOP, hmPT, hmOP, hFrameP⟩ := sep_err_zero_frame
    (P := cell64 (opsRaw + 16#64) addrs.isPropFn ⋆ cell64 (opsRaw + 40#64) addrs.tcCtx)
    (fun a b ha hb => by
      obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
      obtain ⟨b1, b2, hub, _, hb1, hb2⟩ := sep_iff.mp hb
      rw [← hua, ← hub, ha1.symm.trans hb1, ha2.symm.trans hb2])
    (by simpa only [sep_assoc] using hmP)
  refine ⟨addrs.isPropFn, addrs.tcCtx, oeP, Eq mRP, by simpa only [sep_assoc] using hmPT,
    fun mwP hmwP => ?_⟩
  obtain ⟨hmwPR, hmwPO⟩ := hFrameP mwP (by simpa only [sep_assoc] using hmwP)
  have hEnvW := ad_zone_err_zero_stable hEnv1 hmOP hmwPO
  have hCallP := htc.is_prop_cast hEnvW (ad_zone_denExpr hEnvW hRty hty0) hLcTy htrTy hHasTy
    (hkP mwP (by simpa only [sep_assoc] using hmwPR))
  refine hΨm _ _ _ _ _ _ _ hCallP fun ⟨rP, ⟨⟩⟩ m2 ⟨⟨eP, ReP, hmeP, hbrP⟩, hSP'⟩ => ?_
  refine ⟨eP, ReP, hmeP, ?_⟩
  by_cases heP : eP ≠ 0#32; · rw [ite_eq_left heP] at hbrP ⊢; intro h; exact absurd h heP
  rw [ite_eq_right heP] at hbrP ⊢; have heP0 : eP = 0#32 := Classical.not_not.mp heP; subst heP0
  by_cases hrP : rP = 0#32
  · subst hrP
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
    intro h; exact absurd h (by decide)
  simp only [ne_eq, hrP, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte]
    at hbrP ⊢
  obtain ⟨hPropTy, hEnv2, _⟩ := hSP' ⟨ReP, hmeP⟩ hrP
  replace hbrP := ad_expVoid_to_spec hbrP; refine ad_spec_to_expVoid ?_
  have hVal' := sfLeanCheckValHasTypeRealSpec_castB_sound_zone (pool := 0#64) (u := .zero) hndRt
    okVal hKmF hOpsAl ⟨nm0, lps0, ty0, hcCv, hnm0, hlps0, hty0⟩ hRcv htc hnd htrTy
    (fun us hl hok => ⟨Nat.zero_le 8, hPropTy us hl hok⟩)
    (fun us hl hok => (hLvlB us hl hok).2) hEnv2 (ad_zone_denExpr hEnv2 hRval hval0) hbrP
  refine sfLeanCheckValHasTypeRealSpec_mono hΨm _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m4 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; intro h; exact absurd h (he2 rfl)
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv3, _⟩ := hres2 rfl
  refine sfEnvStoreConst0_walk_zone hKmF (ci := .thmInfo tv)
    ⟨vp0, hc0, cv0, val0, ap0, hc1, ⟨nm0, lps0, ty0, hcCv, hnm0, hlps0, hty0⟩, hval0, hall0⟩
    hRootDecl hEnv3 hFresh (fun e m' he _ h => absurd h he)
    (fun lkenv' m5 hDen' hadd _ _ => ?_) hq2
  obtain ⟨H4, _, F4, _, _, _, _, _, hCore4⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
  exact ⟨lkenv', H4, region opsRaw 56 ⋆ ExtFrame ⋆ F4, by fperm hCore4,
    lkEnvContainsDecl_thm_of_addConst hadd⟩

public section

/-- **Non-Inductive `lk_env_add_decl` Soundness + Explicit Declaration Containment
(`sfV2Leaf_addDecl_nonInd_sound_declContains`):**
discharges `lk_env_add_decl` across ALL `4` non-inductive supported decl kinds (`axDecl`,
`defnDecl`, `thmDecl`, `quotDecl`) directly from `sfV2Leaf_addDecl_nonInd_sound`'s exact
hypotheses, additionally certifying `LkEnvContainsDecl lkenv' decl ∧ VEnvContainsDecl env' decl`! -/
theorem sfV2Leaf_addDecl_nonInd_sound_declContains (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt envPtr stRaw hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {envD : LkDecodeEnvData}
    {declPtr ctxRaw opsRaw : BitVec 64} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 envD decl)
    (hRef : LkEnvDataReflectsLkEnv H2 envD lkenv)
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl) (hRootDecl : Roots declPtr)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (addrs : LkTcCallbackAddrs)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame)
      [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
    (hTc : ∃ okVal,
      (∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0)) ∧
      LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
      TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
        (sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
          (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw
            opsRaw RoFrame)
          [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl))
        addrs Ψ lkenv envPtr)
    (hPre0 : sfEnvAddDecl0Spec Ψ (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun _ _ => True) (fun _ _ _ _ => False))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkEnvContainsDecl lkenv' decl ∧
            VEnvContainsDecl env' decl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  intro ExtFrame
  have hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have h5 := sfV2Capstone_preDeclHooks_has_all5 ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
  have hMonoDH := h5.2.2.2.2.2.1
  have hConjDH : v2ObsEnvConj (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks) := h5.2.2.2.2.2.2
  have hBase := sfV2Leaf_addDecl_nonInd_sound ro Ψ hxb hΨm hL1 hShortNm hGd hΨM hΨA hM0 hA0
    hNotInd hGate hRef hSup hDecl2 hRootDecl hInv3 hOpsAl addrs hZone3 hTc hPre0 hPre3
  obtain ⟨hup, hDecl⟩ := hPre0
  obtain ⟨okVal, _, hLvlB, htc⟩ := hTc
  have hContCall : foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (lkenvC : LkEnv) (H4C : LkHeapMap) (F4C : Mem 64 → Prop),
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4C envPtr lkenvC ⋆ F4C) m4 ∧
            (∀ nm ∈ lkDeclDeclaredNames decl,
              (∃ ci, lkenvC.find? nm = some ci) ∨ (decl = .quotDecl ∧ lkenvC.quotInit = true)))
      (fun _ _ _ _ => False) := by
    cases decl with
    | opaqueDecl _ | mutualDefnDecl _ => exact False.elim hSup
    | inductDecl lps np tys isU => exact absurd rfl (hNotInd lps np tys isU)
    | quotDecl =>
      exact hMonoDH _ _ _ _ _ _ _ _
        (fun _ _ h hr => let ⟨lke, H4, F4, hC, hH⟩ := h hr
          ⟨lke, H4, F4, hC, fun nm hnm => (hH nm hnm).imp id fun hqi => ⟨rfl, hqi⟩⟩)
        (dc_cont_quot ro Ψ hxb hΨm hL1 hndRt hDecl2 hZone3 hDecl)
    | axDecl av =>
      exact hMonoDH _ _ _ _ _ _ _ _
        (fun _ _ h hr => let ⟨lke, H4, F4, hC, hH⟩ := h hr
          ⟨lke, H4, F4, hC, fun nm hnm => Or.inl (hH nm hnm)⟩)
        (dc_cont_ax ro Ψ hxb hΨm hL1 hndRt hGate hDecl2 hRootDecl hOpsAl hZone3 hLvlB htc hup
          hDecl)
    | defnDecl dv =>
      exact hMonoDH _ _ _ _ _ _ _ _
        (fun _ _ h hr => let ⟨lke, H4, F4, hC, hH⟩ := h hr
          ⟨lke, H4, F4, hC, fun nm hnm => Or.inl (hH nm hnm)⟩)
        (dc_cont_defn ro Ψ hxb hΨm hL1 hndRt hGate hRef hDecl2 hRootDecl hOpsAl hZone3 hLvlB htc
          hup hDecl)
    | thmDecl tv =>
      exact hMonoDH _ _ _ _ _ _ _ _
        (fun _ _ h hr => let ⟨lke, H4, F4, hC, hH⟩ := h hr
          ⟨lke, H4, F4, hC, fun nm hnm => Or.inl (hH nm hnm)⟩)
        (dc_cont_thm ro Ψ hxb hΨm hL1 hndRt hDecl2 hRootDecl hOpsAl hZone3 hLvlB htc hup hDecl)
  refine hMonoDH _ _ _ _ _ _ _ _ (fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨hq3, hok⟩, hC⟩ => ⟨hq3, fun hrc0 => ?_⟩)
    (hConjDH hBase hContCall)
  obtain ⟨bs', b', oc', lke', env', H4, F4, hwf', htr', hal', hle', hLe24, hOwn4, hCore4⟩ :=
    hok hrc0
  obtain ⟨lkeC, H4C, F4C, hCoreC, hHasC⟩ := hC hrc0
  have hSameEnv := dc_same_mem_env_sync (by fperm hCore4 :
    (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lke' ⋆ (region opsRaw 56 ⋆ ExtFrame ⋆ F4)) m4)
    hCoreC
  have hContLk : LkEnvContainsDecl lke' decl := fun nm hnm => by
    rcases hHasC nm hnm with ⟨ci, hfi⟩ | ⟨hq, hqi⟩
    · exact hSameEnv.2 nm ci hfi
    · subst hq
      have hV := vEnvContainsDecl_quot_of_quotInit htr' (hSameEnv.1 ▸ hqi)
      exact vEnvContainsDecl_to_lkEnv hal' hV nm hnm
  exact ⟨bs', b', oc', lke', env', H4, F4, hwf', htr', hal', hle', hContLk,
    lkEnvContainsDecl_to_vEnv htr' hContLk, hLe24, hOwn4, hCore4⟩

/-! ## 4. Exact Loop Induction into `SfStreamSoundDeclContainsCastB8 ds` -/

/-- Policy-free V2 loop-step soundness predicate strengthened with per-declaration containment
(`LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d`). -/
@[expose] def lkSfV2LoopStepSoundDeclContainsCastB
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (KeepFrame KeepMeta : Mem 64 → Prop)
    (S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool st envPtr declsPtr hooks : BitVec 64) : Prop :=
  ∀ (idx : Nat) (p : BitVec 64) (ps : List (BitVec 64)) (d : LkDecl) (ds : List LkDecl)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap)
    (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H m →
    SfDeclsLiveIn (p :: ps) (d :: ds) H →
    KeepMeta m →
    (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
     StInitMem st rt pool envPtr ⋆
     SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
     KeepFrame ⋆ F_used) m →
    lkCps S_declIn (rt, pool, st, p, 1#32, hooks, ()) Q m →
    lkCps S_declOut (rt, pool, st, p, 1#32, hooks, ()) (fun (rc, ()) m' =>
      Q (rc, ()) m' ∧
      (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_used' : Mem 64 → Prop),
          SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
          KeepMeta m' ∧
          env.LE env' ∧
          LkEnvContainsDecl lkenv' d ∧
          VEnvContainsDecl env' d ∧
          SfDeclsLiveIn ps ds H' ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆
           SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
           KeepFrame ⋆ F_used') m')) m

/-- Exact inductive loop theorem lifting per-declaration `lkenv_i → lkenv_{i+1}` (with `d`
recorded in `lkenv_{i+1}` and `env_{i+1}`) into containment of EVERY `d ∈ ds` at loop exit! -/
theorem lkSfV2DeclLoopSpec_declContains_castB_aux
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame KeepMeta : Mem 64 → Prop}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hStep : lkSfV2LoopStepSoundDeclContainsCastB StInitMem KeepFrame KeepMeta S_declIn S_declOut
      rt pool st envPtr declsPtr hooks) :
    ∀ (idx : Nat) (dsP ptrs : List (BitVec 64)) (ds : List LkDecl)
      (budSub0 bud0 : VBudget) (oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv0 : LkEnv) (env0 : Spec.VEnv) (H0 : LkHeapMap)
      (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
      dsP.length = ds.length →
      SfDeclLoopInvCastB rt envPtr budSub0 bud0 oc0 lkenv0 env0 H0 m →
      SfDeclsLiveIn ptrs ds H0 → KeepMeta m →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
       StInitMem st rt pool envPtr ⋆ SfDeclsArrayMem declsPtr idx ptrs ⋆ KeepFrame ⋆ F_used) m →
      lkSfDeclLoopSpec S_declIn rt pool st declsPtr hooks idx dsP m Q →
      lkSfDeclLoopSpec S_declOut rt pool st declsPtr hooks idx dsP m (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
            SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
            KeepMeta m' ∧ env0.LE env' ∧
            (∀ d ∈ ds, LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d) ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
             StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F') m')) := by
  intro idx dsP
  induction dsP generalizing idx with
  | nil =>
    intro ptrs ds budSub0 bud0 oc0 lkenv0 env0 H0 F_used m Q hLen hInv hLive hKm hMem hPre
    cases ds with
    | cons _ _ => simp at hLen
    | nil =>
      cases ptrs with
      | cons _ _ => exact absurd hLive.1 (by simp)
      | nil =>
        dsimp only [lkSfDeclLoopSpec] at hPre ⊢
        exact ⟨hPre, fun _ => ⟨budSub0, bud0, oc0, lkenv0, env0, H0,
          SfDeclsArrayMem declsPtr idx [] ⋆ F_used,
          hInv, hKm, Spec.VEnv.le_refl _, (fun _ h => by cases h), by fperm hMem⟩⟩
  | cons p' ps' ih =>
    intro ptrs ds budSub0 bud0 oc0 lkenv0 env0 H0 F_used m Q hLen hInv hLive hKm hMem hPre
    cases ds with
    | nil => simp at hLen
    | cons d ds' =>
      cases ptrs with
      | nil => exact absurd hLive.1 (by simp)
      | cons p ps =>
        dsimp only [lkSfDeclLoopSpec] at hPre ⊢
        rcases hPre with ⟨⟨Rd, hCell⟩, hCall⟩
        have hEqP : p' = p := by
          have hArr : (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
              (SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
               SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
               StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_used)) m := by
            have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
                (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
                 StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_used)) m := by fperm hMem
            have t2 := sep_mono (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
                SfDeclsArrayMem declsPtr (idx + 1) ps)
              (fun _ ha => sfDeclsArrayMem_cons_split ha) t1
            fperm t2
          have h1 := loadVal_cell64 hCell
          have h2 := loadVal_cell64 hArr
          rw [h1] at h2; exact Option.some.inj h2
        subst p'
        refine ⟨⟨Rd, hCell⟩, ?_⟩
        have hSt := hStep idx p ps d ds' budSub0 bud0 oc0 lkenv0 env0 H0 F_used m _
          hInv hLive hKm hMem hCall
        refine lkCps_mono hOutM hSt fun ⟨rc, ⟨⟩⟩ m1 ⟨h1, hrc⟩ => ?_
        dsimp only at h1 ⊢
        by_cases hrcNe : rc ≠ 0#32
        · rw [ite_eq_left hrcNe] at h1 ⊢; exact ⟨h1, fun h => absurd h hrcNe⟩
        · rw [ite_eq_right hrcNe] at h1 ⊢
          have hrc0 : rc = 0#32 := Classical.not_not.mp hrcNe
          obtain ⟨budSub1, bud1, oc1, lkenv1, env1, H1, F1, hInv1, hKm1, hLe01, _, hVd1,
            hLive1, hMem1⟩ := hrc hrc0
          have hTail := ih (idx + 1) ps ds' budSub1 bud1 oc1 lkenv1 env1 H1 F1 m1 Q
            (by simpa using hLen) hInv1 hLive1 hKm1 hMem1 h1
          refine lkSfDeclLoopSpec_mono hOutM hTail fun ⟨rc2, ⟨⟩⟩ m2 ⟨hq2, hok2⟩ =>
            ⟨hq2, fun h0 => ?_⟩
          obtain ⟨bs2, b2, oc2, lke2, env2, H2, F2, hInv2, hKm2, hLe12, hContTail, hMem2⟩ :=
            hok2 h0
          have hAll : ∀ x ∈ d :: ds', LkEnvContainsDecl lke2 x ∧ VEnvContainsDecl env2 x := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | htl
            · have hVx := vEnvContainsDecl_mono_le hLe12 hVd1
              exact ⟨vEnvContainsDecl_to_lkEnv hInv2.2.2.1 hVx, hVx⟩
            · exact hContTail x htl
          exact ⟨bs2, b2, oc2, lke2, env2, H2, F2, hInv2, hKm2,
            Spec.VEnv.le_trans hLe01 hLe12, hAll, hMem2⟩

/-- **Policy-Free `lkSfCheckDeclsHooksSpec` Soundness with Declaration Containment:**
for ANY decoded `ds : List LkDecl` (`ds.length < 2 ^ 64`), `rc = 0#32` implies
`SfStreamSoundDeclContainsCastB8 ds`! -/
theorem lkSfV2CheckDeclsHooksSpec_declContains_castB_sound_ext
    {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDsLt : ds.length < 2 ^ 64)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ stRaw : BitVec 64,
      lkSfV2LoopStepSoundDeclContainsCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declIn (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declOut (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundDeclContainsCastB8 ds))
      (fun _ _ _ _ => False) := by
  have hMh := sfMHeapFrameOk_real rt
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundDeclContainsCastB8 ds) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckDeclsHooksSpec, lkCps, TypeChecker.EngineWpState.lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢; rcases hPre with ⟨upEnv, R0, hm0, hbr⟩
  refine ⟨upEnv, R0, hm0, ?_⟩
  by_cases hu : upEnv ≠ 0#64; · rw [ite_eq_left hu] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hu] at hbr ⊢
  by_cases hnd : BitVec.ofNat 64 ds.length ≠ 0#64 ∧ declsPtr = 0#64
  · rw [ite_eq_left hnd] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hnd] at hbr ⊢
  refine hMh.mal_mono _ _ _ _ _ _
    (hMh.mal_pres (kept := []) (by decide) (by fperm hEmptyMem :
      (LkLiveHeapInvCore rt H0 ⋆ (lkEnvLiveMem H0 envPtr {} ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
        F0)) m0) (fun _ h => by cases h) hbr) fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hs : stRaw = 0#64; · rw [ite_eq_left hs] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hs] at h1 ⊢; obtain ⟨hm1a, hOwnSt1, _, _⟩ := hSt1 hs
  have hOwn1 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1 := fun bp hbp => by
    simp only [List.mem_singleton] at hbp; subst hbp; exact hOwnSt1
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆ region stRaw 216 ⋆
      (sfScratchPad 216#64 stRaw ⋆ lkEnvLiveMem H0 envPtr {} ⋆
       SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by fperm hm1a
  refine lkTcStateInitExtSpec_mono _ _ _ _ _ _ (lkTcStateInitExtSpec_pres hm1 hOwn1 h1)
    fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_; dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢; obtain ⟨hm2a, hOwn2⟩ := hOk2 hok
  have hm2 : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr {} ⋆
      sfTcStateInitMem stRaw rt pool envPtr ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
      sfScratchPad 216#64 stRaw ⋆ F0) m2 := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm hm2a
  rcases h2 with ⟨dsP, hlenP, hfitP, hlp2⟩
  have hdsLen : (BitVec.ofNat 64 ds.length).toNat = ds.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDsLt]
  refine ⟨dsP, hlenP, hfitP, ?_⟩
  have hInv2 : SfDeclLoopInvCastB rt envPtr VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m2 :=
    sfDeclLoopInvCastB_empty (by dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hm2; fperm hm2)
  have hLpOut := lkSfV2DeclLoopSpec_declContains_castB_aux hOutM (hStep stRaw) 0 dsP ptrs ds
    VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 F0 m2
    (fun (rc, ()) m3 => lkCps S_stDest (stRaw, ()) (fun () m4 =>
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m5 => Q (rc, ()) m5) m4) m3)
    (hlenP.trans hdsLen) hInv2 hLive0 hOwn2 hm2 hlp2
  refine lkSfDeclLoopSpec_mono hOutM hLpOut fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  refine hStDM _ _ _ _ _ _ h3 fun () _ h4 =>
    hMh.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, fun hrc0 => ?_⟩
  obtain ⟨budSub', bud', oc', lkenv', env', _, _, hInv3, _, hLe', hContAll, _⟩ := hRes3 hrc0
  exact ⟨budSub', bud', oc', lkenv', env', hInv3.1, hInv3.2.1, hInv3.2.2.1, hLe',
    fun hF => sfDeclLoopInvCastB_consistent_bounded hInv3 hF, hContAll⟩

/-- **Policy-Free `lkSfCheckFileFromEmptySpec` Soundness with Declaration Containment:**
for ANY decoded `ds : List LkDecl` (`ds.length < 2 ^ 64`), `rc = 0#32` implies
`SfStreamSoundDeclContainsCastB8 ds`! -/
theorem lkSfV2CheckFileFromEmptySpec_declContains_castB_sound_ext
    {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool declsPtr hooks : BitVec 64}
    {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDsLt : ds.length < 2 ^ 64)
    (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      lkSfV2LoopStepSoundDeclContainsCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envRaw declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
      lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        S_declIn)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
        S_declOut)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundDeclContainsCastB8 ds))
      (fun _ _ _ _ => False) := by
  have hFileHeap := sfCheckFileEmptyHeapOk_real rt
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundDeclContainsCastB8 ds) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckFileFromEmptySpec, lkCps, TypeChecker.EngineWpState.lkCps] at hPre ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right hrt] at hPre ⊢
  refine hFileHeap.mheap.mal_mono _ _ _ _ _ _
    (hFileHeap.mheap.mal_pres (kept := []) (by decide) (by fperm hArr0 :
      (LkLiveHeapInvCore rt H0 ⋆ (SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0)
      (fun _ h => by cases h) hPre) fun ⟨envRaw, ⟨⟩⟩ m1 ⟨h1, hE1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases henv : envRaw = 0#64
  · rw [ite_eq_left henv] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right henv] at h1 ⊢; obtain ⟨hm1a, _, _, _⟩ := hE1 henv
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆ region envRaw 64 ⋆
      (sfScratchPad 64#64 envRaw ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by fperm hm1a
  refine hFileHeap.envInit_mono _ _ _ _ _ _ (hFileHeap.envInit_empty henv hm1 h1)
    fun () m2 ⟨h2, hm2⟩ => ?_
  have hm2' : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envRaw {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ (sfScratchPad 64#64 envRaw ⋆ F0)) m2 := by fperm hm2
  have hDcl := lkSfV2CheckDeclsHooksSpec_declContains_castB_sound_ext hDsLt hStDM hOutM
    (hStep envRaw) hLive0 hm2' h2
  refine lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono hStDM hOutM _ _ _ _ _ _ hDcl fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  exact hFileHeap.envDest_mono _ _ _ _ _ _ h3 fun () _ h4 =>
    hFileHeap.mheap.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, hRes3⟩

end

#assert_std3 lkDeclDeclaredNames
#assert_std3 LkEnvContainsDecl
#assert_std3 VEnvContainsDecl
#assert_std3 SfStreamSoundDeclContainsCastB8
#assert_std3 SfBytesSoundDeclContainsCastB8
#assert_std3 lkSfV2SingleFileStd3DeclContainsPost
#assert_std3 sfStreamSoundDeclContainsCastB8_to_streamSound
#assert_std3 sfBytesSoundDeclContainsCastB8_to_bytesSound
#assert_std3 lkSfV2SingleFileStd3DeclContainsPost_to_std3Post
#assert_std3 lkEnvContainsDecl_to_vEnv
#assert_std3 vEnvContainsDecl_to_lkEnv
#assert_std3 vEnvContainsDecl_mono_le
#assert_std3 lkEnvContainsDecl_mono_of_vEnv_le
#assert_std3 lkEnv_find_addConst_self
#assert_std3 lkEnvContainsDecl_ax_of_addConst
#assert_std3 lkEnvContainsDecl_defn_of_addConst
#assert_std3 lkEnvContainsDecl_thm_of_addConst
#assert_std3 vEnvContainsDecl_quot_of_quotInit
#assert_std3 lkEnvAddQuotPure_quotInit_true
#assert_std3 vInductDecl_addInduct_contains_all
#assert_std3 vEnvContainsDecl_induct_of_addInduct
#assert_std3 sfV2Leaf_addDecl_nonInd_sound_declContains
#assert_std3 lkSfV2LoopStepSoundDeclContainsCastB
#assert_std3 lkSfV2DeclLoopSpec_declContains_castB_aux
#assert_std3 lkSfV2CheckDeclsHooksSpec_declContains_castB_sound_ext
#assert_std3 lkSfV2CheckFileFromEmptySpec_declContains_castB_sound_ext

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
