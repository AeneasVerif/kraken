/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseInv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZone
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC Triad Closure — Shard 2a: Full-CIC `okVal3` Bound-8 Domain & Check Walkers
(`SingleFile/UnivV2TcTriadCloseWalk`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Decidable All-4 Non-Inductive Full-CIC Bound-8 Domain
   (`lkSfV2SingleFileStd3NoMDataNoIndBound8Dom`):**
   Accepts 100% of malformed streams, empty `LKSF` `[]`, and all `.mdata`-free streams over ALL `4`
   non-inductive declaration kinds (`.quotDecl` BOTH `quotInit = false/true`, unrestricted `.axDecl`
   gated to canonical `std3` axioms `propext`/`Quot.sound`/`Classical.choice`, `.defnDecl` and
   `.thmDecl` with `.proj`-free/level-bounded expressions, plus rejected `.opaqueDecl` and
   `.mutualDefnDecl`).
2. **Real Full-CIC (`tcOkVal3`, NEVER `okVal := False`!) Soundness Postcondition
   (`SfStreamSoundFullCicCastB8`, `SfBytesSoundFullCicCastB8`, `lkSfV2SingleFileStd3FullCicPost`):**
   Simultaneously exposes `WFStd3CastB (fun k => k ≤ 8)`, `SfBudAll3Ok bud' env'` (every declared
   constant has REAL `bud'.okConst c us` at ALL valuations `∀ x ∈ us, x ≤ 3`!), `TrEnvCastB`,
   `EnvFreshAligned`, `VEnv.empty.LE env'`, explicit `EnvModel boundedHierarchy8` + `HasAllStdHooks`
   + `DefEqSemHasType` + `OneCtorProjSem`, logical consistency `¬ ∃ t, HasTypeCastB ... False`,
   AND full declaration containment (`LkEnvContainsDecl` + `VEnvContainsDecl`).
3. **Full-CIC `checkConstantVal`, `checkValHasType`, and `addConst` Step Walkers
   (`v2TcTriad_addConst_fullCic_step`, `v2TcTriad_checkConstantVal_sound`,
   `v2TcTriad_checkValHasType_sound`):**
   Closes `sfLeanCheckConstantValRealSpec`, `sfLeanCheckValHasTypeRealSpec`, and non-inductive
   constant insertion directly on real-driver LIVE Mode-V `v2AdAlignRunMem` (`hooks = blk + 400#64
   ≠ 0#64`), preserving `SfBudAll3ArityOk bud' env' ∧ SfQuotUvarsOk env'` using ONLY the minimal
   genuinely inhabitable `v2ModeVTc4EntrySound ro Ψ_tc`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseWalk

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.InductiveCicBridge
open Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps lkExpVoidCps lkExpValCps)
open TypeChecker.Spec
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api
open NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclCoreWpEnv
open UnivArenaSnapWpBase (sfCheckNameLocalSpec)
open UnivArenaSnapWpCleanCore (sfRealC0AddDeclCoreExtEnvGen sfRealC0AddDeclCoreExtEnvGen_compat)
open UnivArenaSnapWpZone (sfDecRealSpec)
open UnivArenaSnapWpZoneOps (sfLeanCheckConstantValRealSpec sfLeanCheckValHasTypeRealSpec)
open UnivArenaSnapWpExprBase (sfExprCheckStructuralGenSpec)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2LoopInvAlignState (lkSfV2SingleFileStd3NoMDataDom)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2IndObsBase (v2ObsCodeSpecAll)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivV2CapstoneSoundStepGates (lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook)
open UnivV2SoundStepLeafCloseAddDeclBase (ad_checkName_to_local ad_addDeclCastB_defn8)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  SfStreamSoundDeclContainsCastB8 SfBytesSoundDeclContainsCastB8
  lkEnvContainsDecl_ax_of_addConst lkEnvContainsDecl_defn_of_addConst
  lkEnvContainsDecl_thm_of_addConst lkEnvContainsDecl_to_vEnv)
open UnivV2QuotAndNonIndSoundPlainAddDecl
  (sfV2Plain_lkCheckNameSpec_of_align sfV2Plain_sfExprCheckStructuralGenSpec_of_align
   sfV2Plain_sfDecRealSpec_of_align)
open UnivV2NonIndTcBridgeHelpers (v2NonInd_liveCtor_fieldGet v2NonInd_checkNoMf
  v2NonInd_checkNoLb_lc v2NonInd_checkDupUnivParams_nodup)
open UnivV2GfNonIndCloseWalk
open UnivV2TcTriadCloseInv
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2AdTcEnv
  UnivArenaSnapWpBase.sfL1WpEnv sfDecRealSpec

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2TcTriadCloseWalk leaked arch imports: {arch.toList}"

/-! ## 1. Decidable All-4 Non-Inductive Bound-8 Domain & Full-CIC `okVal3` Postcondition -/

public section

/-- Monotone upper bound on `LkLevel` evaluation when every universe parameter evaluates to `≤ 3`.
-/
@[expose] def tcEvalLevel3 : LkLevel → Nat
  | .zero => 0
  | .succ u => tcEvalLevel3 u + 1
  | .max u v => Nat.max (tcEvalLevel3 u) (tcEvalLevel3 v)
  | .imax u v => Nat.max (tcEvalLevel3 u) (tcEvalLevel3 v)
  | .param _ => 3
  | .mvar _ => 99

/-- Non-empty `okVal` predicate permitting all universe-parameter valuations `≤ 3` (NEVER `False`!).
-/
@[expose] def tcOkVal3 (us : List Nat) : Prop :=
  ∀ x ∈ us, x ≤ 3

/-- Inductive budget invariant ensuring EVERY declared constant in `env` carries REAL non-vacuous
`bud.okConst c us` at ALL valuations `us` satisfying `tcOkVal3 us` (`∀ x ∈ us, x ≤ 3`)! -/
@[expose] def SfBudAll3Ok (bud : VBudget) (env : Spec.VEnv) : Prop :=
  ∀ c vc, env.constants c = some vc →
    ∀ us, us.length = vc.uvars → tcOkVal3 us → bud.okConst c us

/-- Length-agnostic `okConst` budget invariant for all non-`Quot` constants plus exact `Quot`
arity (matching `budQuot8`, `budAx8`, `budDefn8 ... tcOkVal3`, `budThm8 ... tcOkVal3` 1-to-1!). -/
@[expose] def SfBudAll3ArityOk (bud : VBudget) (env : Spec.VEnv) : Prop :=
  ∀ c, env.constants c ≠ none → ∀ us, tcOkVal3 us →
    ((c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd) → us.length = 1) →
    (c = vNameQuotLift → us.length = 2) →
    bud.okConst c us

/-- Exact universe-arity invariant for the 4 kernel `Quot` constants in `env`. -/
@[expose] def SfQuotUvarsOk (env : Spec.VEnv) : Prop :=
  (env.constants vNameQuot = none ∨ ∃ ty, env.constants vNameQuot = some ⟨1, ty⟩) ∧
  (env.constants vNameQuotMk = none ∨ ∃ ty, env.constants vNameQuotMk = some ⟨1, ty⟩) ∧
  (env.constants vNameQuotLift = none ∨ ∃ ty, env.constants vNameQuotLift = some ⟨2, ty⟩) ∧
  (env.constants vNameQuotInd = none ∨ ∃ ty, env.constants vNameQuotInd = some ⟨1, ty⟩)

/-- Exact `Quot`-arity guard for `.const nm ls` (only constrains the 4 kernel `Quot*` names). -/
@[expose] def tcQuotConstArityOk (nm : LkName) (ls : List LkLevel) : Bool :=
  if nm == lkStrName1 "Quot" || nm == lkStrName2 "Quot" "mk" || nm == lkStrName2 "Quot" "ind" then
    decide (ls.length = 1)
  else if nm == lkStrName2 "Quot" "lift" then
    decide (ls.length = 2)
  else true

/-- Exact decidable `.proj`-free, `.lit`-free, `Quot`-arity-guarded, `Sort 0..8`-bounded expression
predicate guaranteeing `TrExprCohSub` AND `LkExprLevelsBound (fun k => k ≤ 8) bud env lps v e`
for EVERY `v` with `∀ i, v i ≤ 3` under `SfBudAll3ArityOk bud env`! -/
@[expose] def tcBound8Expr : LkExpr → Bool
  | .bvar _ => true
  | .sort u => decide (tcEvalLevel3 u ≤ 6)
  | .const nm ls => tcQuotConstArityOk nm ls && ls.all fun l => decide (tcEvalLevel3 l ≤ 3)
  | .app f a => tcBound8Expr f && tcBound8Expr a
  | .lam _ d b _ => tcBound8Expr d && tcBound8Expr b
  | .forallE _ d b _ => tcBound8Expr d && tcBound8Expr b
  | .letE _ t val b _ => tcBound8Expr t && tcBound8Expr val && tcBound8Expr b
  | .mdata _ ch => tcBound8Expr ch
  | .fvar _ | .mvar _ | .lit _ | .proj _ _ _ => false

/-- Decidable all-4 non-inductive declaration predicate accepting:
- `.quotDecl` (BOTH `quotInit = false` & `true`),
- ALL `.axDecl` (`LkDeclStd3GateOk` filters to `propext` / `Quot.sound` / `Classical.choice`),
- `.defnDecl` / `.thmDecl` satisfying `tcBound8Expr` on both type and value,
- `.opaqueDecl` / `.mutualDefnDecl` (rejected by the std3 gate). -/
@[expose] def tcBound8NonIndDecl : LkDecl → Bool
  | .quotDecl => true
  | .axDecl _ => true
  | .defnDecl dv => tcBound8Expr dv.toConstantVal.type && tcBound8Expr dv.value
  | .thmDecl tv => tcBound8Expr tv.toConstantVal.type && tcBound8Expr tv.value
  | .opaqueDecl _ => true
  | .mutualDefnDecl _ => true
  | .inductDecl _ _ _ _ => false

/-- Decidable `NativeDom` covering 100% of malformed streams, empty `LKSF` `[]`, and all
`.mdata`-free streams of `tcBound8NonIndDecl` declarations across ALL `4` non-inductive kinds! -/
@[expose] def lkSfV2SingleFileStd3NoMDataNoIndBound8Dom (slabLen maxArena : Nat) : NativeDom :=
  fun ins => lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins &&
    match ins[0]? with
    | none => false
    | some bs =>
      match sfDecodeFilePure bs with
      | none => true
      | some ds => ds.all tcBound8NonIndDecl

theorem lkSfV2SingleFileStd3NoMDataNoIndBound8Dom_props {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataNoIndBound8Dom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins = true ∧
    ∀ bs ds, ins[0]? = some bs → sfDecodeFilePure bs = some ds →
      ∀ d ∈ ds, tcBound8NonIndDecl d = true := by
  unfold lkSfV2SingleFileStd3NoMDataNoIndBound8Dom at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, fun bs ds h0 hd d hm => ?_⟩
  have h2 := h.2; rw [h0] at h2; dsimp only at h2; rw [hd] at h2
  exact List.all_eq_true.mp h2 d hm

/-- **Strengthened Full-CIC (`tcOkVal3`, NEVER `okVal := False`!) Stream Soundness Postcondition
(`SfStreamSoundFullCicCastB8`):**
explicitly exposes `WFStd3CastB (fun k => k ≤ 8)`, `SfBudAll3Ok bud' env'` (every declared constant
has REAL non-vacuous `bud'.okConst` at ALL valuations `≤ 3`!), `TrEnvCastB`, `EnvFreshAligned`,
`VEnv.empty.LE env'`, `EnvModel boundedHierarchy8` + `HasAllStdHooks` + `DefEqSemHasType` +
`OneCtorProjSem`, logical consistency `¬ ∃ t, HasTypeCastB ... False`, AND declaration containment!
-/
@[expose] def SfStreamSoundFullCicCastB8 (ds : List LkDecl) : Prop :=
  ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv' : LkEnv) (env' : Spec.VEnv),
    WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
    SfBudAll3Ok bud' env' ∧
    TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
    EnvFreshAligned lkenv' env' ∧
    Spec.VEnv.empty.LE env' ∧
    (∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 bud' env' M ∧
      HasAllStdHooks boundedHierarchy8 env' M ∧
      DefEqSemHasType boundedHierarchy8 bud' env' M ∧
      OneCtorProjSem boundedHierarchy8 bud' env' M oc') ∧
    (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
    (∀ d ∈ ds, LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d)

/-- Byte-level Full-CIC (`tcOkVal3`) soundness postcondition. -/
@[expose] def SfBytesSoundFullCicCastB8 (bs : List UInt8) : Prop :=
  ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ SfStreamSoundFullCicCastB8 ds

/-- Strengthened 1-input V2 `std3` native postcondition carrying `SfBytesSoundFullCicCastB8`. -/
@[expose] def lkSfV2SingleFileStd3FullCicPost : NativePost :=
  fun ins obs => obs.outs.size = 1 ∧ obs.outs[0]!.length = 8 ∧
    match ins[0]? with
    | none => True
    | some bs =>
      obs.rc = 0#64 → SfBytesSoundFullCicCastB8 bs

theorem sfStreamSoundFullCicCastB8_to_declContains {ds : List LkDecl}
    (h : SfStreamSoundFullCicCastB8 ds) : SfStreamSoundDeclContainsCastB8 ds := by
  obtain ⟨bs', b', oc', lke', env', hwf, _, htr, hfr, hle, _, hcons, hcont⟩ := h
  exact ⟨bs', b', oc', lke', env', hwf, htr, hfr, hle, hcons, hcont⟩

theorem sfBytesSoundFullCicCastB8_to_declContains {bs : List UInt8}
    (h : SfBytesSoundFullCicCastB8 bs) : SfBytesSoundDeclContainsCastB8 bs := by
  obtain ⟨ds, hdec, hsnd⟩ := h
  exact ⟨ds, hdec, sfStreamSoundFullCicCastB8_to_declContains hsnd⟩

theorem sfBudAll3ArityOk_to_budAll3Ok {bud : VBudget} {env : Spec.VEnv}
    (hQ : SfQuotUvarsOk env) (h : SfBudAll3ArityOk bud env) : SfBudAll3Ok bud env := by
  intro c vc hvc us hlen hok3
  refine h c (by simp [hvc]) us hok3 (fun h1 => ?_) (fun h2 => ?_)
  · rcases h1 with rfl | rfl | rfl
    · rcases hQ.1 with hn | ⟨_, he⟩
      · rw [hn] at hvc; cases hvc
      · rw [he] at hvc; injection hvc with heq; subst heq; exact hlen
    · rcases hQ.2.1 with hn | ⟨_, he⟩
      · rw [hn] at hvc; cases hvc
      · rw [he] at hvc; injection hvc with heq; subst heq; exact hlen
    · rcases hQ.2.2.2 with hn | ⟨_, he⟩
      · rw [hn] at hvc; cases hvc
      · rw [he] at hvc; injection hvc with heq; subst heq; exact hlen
  · subst h2; rcases hQ.2.2.1 with hn | ⟨_, he⟩
    · rw [hn] at hvc; cases hvc
    · rw [he] at hvc; injection hvc with heq; subst heq; exact hlen

theorem sfBudAll3ArityOk_empty : SfBudAll3ArityOk VBudget.empty Spec.VEnv.empty :=
  fun _ h => False.elim (h rfl)

theorem sfQuotUvarsOk_empty : SfQuotUvarsOk Spec.VEnv.empty :=
  ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩

end

/-! ## 2. Level-Bound, `SfBudAll3ArityOk`, & `SfQuotUvarsOk` Preservation Helpers -/

private theorem tc_okVal3_nonempty :
    ∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ tcOkVal3 us :=
  fun lps0 => ⟨List.replicate lps0.length 0, by simp, fun x hx => by
    have := List.eq_of_mem_replicate hx; omega⟩

private theorem tc_okVal3_getD {us : List Nat} (h : tcOkVal3 us) (i : Nat) : us.getD i 0 ≤ 3 := by
  cases hg : us[i]? with
  | none => simp [List.getD, hg]
  | some x => simp only [List.getD, hg, Option.getD_some]; exact h x (List.mem_of_getElem? hg)

private theorem tc_evalLevel3_bound {lps : List LkName} {v : Nat → Nat} (hv : ∀ i, v i ≤ 3) :
    ∀ {u : LkLevel} {u' : VLevel}, lkLevelToVLevel lps u = some u' → u'.eval v ≤ tcEvalLevel3 u
  | .zero, _, h => by simp [lkLevelToVLevel] at h; subst h; simp [VLevel.eval, tcEvalLevel3]
  | .succ u, _, h => by
    simp only [lkLevelToVLevel, Option.map_eq_some_iff] at h
    obtain ⟨u', hu', rfl⟩ := h
    have ih := tc_evalLevel3_bound hv hu'
    simp only [VLevel.eval, tcEvalLevel3]; omega
  | .max u1 u2, _, h => by
    simp only [lkLevelToVLevel] at h
    cases h1 : lkLevelToVLevel lps u1 <;> rw [h1] at h <;> try cases h
    cases h2 : lkLevelToVLevel lps u2 <;> rw [h2] at h <;> try cases h
    have ih1 := tc_evalLevel3_bound hv h1; have ih2 := tc_evalLevel3_bound hv h2
    simp only [VLevel.eval, tcEvalLevel3]
    exact Nat.max_le.mpr ⟨Nat.le_trans ih1 (Nat.le_max_left _ _),
      Nat.le_trans ih2 (Nat.le_max_right _ _)⟩
  | .imax u1 u2, _, h => by
    simp only [lkLevelToVLevel] at h
    cases h1 : lkLevelToVLevel lps u1 <;> rw [h1] at h <;> try cases h
    cases h2 : lkLevelToVLevel lps u2 <;> rw [h2] at h <;> try cases h
    have ih1 := tc_evalLevel3_bound hv h1; have ih2 := tc_evalLevel3_bound hv h2
    simp only [VLevel.eval, tcEvalLevel3]
    split
    · exact Nat.zero_le _
    · exact Nat.max_le.mpr ⟨Nat.le_trans ih1 (Nat.le_max_left _ _),
        Nat.le_trans ih2 (Nat.le_max_right _ _)⟩
  | .param nm, _, h => by
    simp only [lkLevelToVLevel, Option.map_eq_some_iff] at h
    obtain ⟨idx, _, rfl⟩ := h
    simpa [VLevel.eval, tcEvalLevel3] using hv idx
  | .mvar _, _, h => by simp [lkLevelToVLevel] at h

private theorem tc_levels_map_okVal3 {lps : List LkName} {v : Nat → Nat} (hv : ∀ i, v i ≤ 3) :
    ∀ {ls : List LkLevel} {ls' : List VLevel},
      (ls.all fun l => decide (tcEvalLevel3 l ≤ 3)) = true →
      lkLevelsToVLevels lps ls = some ls' →
      tcOkVal3 (ls'.map (VLevel.eval v))
  | [], _, _, h => by simp [lkLevelsToVLevels] at h; subst h; intro _ hx; cases hx
  | l :: ls, _, hall, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [lkLevelsToVLevels] at h
    cases hl' : lkLevelToVLevel lps l <;> rw [hl'] at h <;> try cases h
    cases hls' : lkLevelsToVLevels lps ls <;> rw [hls'] at h <;> try cases h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact Nat.le_trans (tc_evalLevel3_bound hv hl') hall.1
    · exact tc_levels_map_okVal3 hv hall.2 hls' x htl

private theorem tc_lkLevelsToVLevels_len {lps : List LkName} :
    ∀ {ls : List LkLevel} {ls' : List VLevel},
      lkLevelsToVLevels lps ls = some ls' → ls'.length = ls.length
  | [], _, h => by simp [lkLevelsToVLevels] at h; subst h; rfl
  | l :: ls, _, h => by
    simp only [lkLevelsToVLevels] at h
    cases hl' : lkLevelToVLevel lps l <;> rw [hl'] at h <;> try cases h
    cases hls' : lkLevelsToVLevels lps ls <;> rw [hls'] at h <;> try cases h
    simp [tc_lkLevelsToVLevels_len hls']

public theorem tc_bound8Expr_noProj : ∀ {e : LkExpr}, tcBound8Expr e = true → lkExprNoProj e := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ => intro _; trivial
  | app f a ihf iha =>
    intro h; simp only [tcBound8Expr, Bool.and_eq_true] at h; exact ⟨ihf h.1, iha h.2⟩
  | lam _ d b _ ihd ihb | forallE _ d b _ ihd ihb =>
    intro h; simp only [tcBound8Expr, Bool.and_eq_true] at h; exact ⟨ihd h.1, ihb h.2⟩
  | letE _ t val b _ iht ihv ihb =>
    intro h; simp only [tcBound8Expr, Bool.and_eq_true] at h
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | mdata _ ch ih => intro h; exact ih h
  | fvar _ | mvar _ | lit _ | proj _ _ _ => intro h; simp [tcBound8Expr] at h

private theorem tc_lkNameToVName_inj : ∀ {a b : LkName}, lkNameToVName a = lkNameToVName b → a = b
  | .anonymous, .anonymous, _ => rfl
  | .str p1 s1, .str p2 s2, h => by
    simp only [lkNameToVName, VName.str.injEq] at h
    have hp := tc_lkNameToVName_inj h.1; subst hp
    exact congrArg (LkName.str p1) h.2
  | .num p1 n1, .num p2 n2, h => by
    simp only [lkNameToVName, VName.num.injEq] at h
    rw [tc_lkNameToVName_inj h.1, h.2]
  | .anonymous, .str _ _, h | .anonymous, .num _ _, h | .str _ _, .anonymous, h
  | .str _ _, .num _ _, h | .num _ _, .anonymous, h | .num _ _, .str _ _, h => by
    simp [lkNameToVName] at h

private theorem tc_str_utf8_ne {s1 s2 : String}
    (h : s1.toUTF8.data.toList ≠ s2.toUTF8.data.toList) : s1.toUTF8.toList ≠ s2.toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList]; exact h

private theorem tc_vname_str_ne {p1 p2 : VName} {s1 s2 : String}
    (h : s1.toUTF8.data.toList ≠ s2.toUTF8.data.toList) :
    VName.str p1 s1.toUTF8.toList ≠ VName.str p2 s2.toUTF8.toList := fun heq => by
  injection heq with _ hs; exact tc_str_utf8_ne h hs

private theorem tc_bound8Expr_levelsBound {bud : VBudget} {env : Spec.VEnv} {lps : List LkName}
    {v : Nat → Nat} (hBud : SfBudAll3ArityOk bud env) (hv : ∀ i, v i ≤ 3) :
    ∀ {e : LkExpr}, tcBound8Expr e = true →
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps v e := by
  intro e; induction e with
  | bvar _ | fvar _ | mvar _ | lit _ => intro _; trivial
  | sort u =>
    intro h u' hu'
    simp only [tcBound8Expr, decide_eq_true_eq] at h
    have hb := tc_evalLevel3_bound hv hu'; omega
  | const nm ls =>
    intro h us' hus' hne
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    have hok3 := tc_levels_map_okVal3 hv h.2 hus'
    have hlen := tc_lkLevelsToVLevels_len hus'
    refine hBud (lkNameToVName nm) hne (us'.map (VLevel.eval v)) hok3 (fun hq1 => ?_)
      (fun hq2 => ?_)
    · have hnmEq : nm = lkStrName1 "Quot" ∨ nm = lkStrName2 "Quot" "mk" ∨
          nm = lkStrName2 "Quot" "ind" := by
        rcases hq1 with h1 | h1 | h1
        · exact Or.inl (tc_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName1]))
        · exact Or.inr (Or.inl (tc_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])))
        · exact Or.inr (Or.inr (tc_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])))
      have ha := h.1; unfold tcQuotConstArityOk at ha
      have hcond : (nm == lkStrName1 "Quot" || nm == lkStrName2 "Quot" "mk" ||
          nm == lkStrName2 "Quot" "ind") = true := by
        rcases hnmEq with rfl | rfl | rfl <;> simp
      rw [hcond] at ha; simp only [↓reduceIte, decide_eq_true_eq] at ha
      rw [List.length_map, hlen, ha]
    · have hnmEq : nm = lkStrName2 "Quot" "lift" :=
        tc_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])
      have ha := h.1; subst hnmEq; unfold tcQuotConstArityOk at ha
      have hne1 : lkStrName2 "Quot" "lift" ≠ lkStrName1 "Quot" := fun h => by
        simp [lkStrName1, lkStrName2] at h
      have hne2 : lkStrName2 "Quot" "lift" ≠ lkStrName2 "Quot" "mk" := fun h => by
        simp only [lkStrName2, LkName.str.injEq] at h
        exact tc_str_utf8_ne (by decide) h.2
      have hne3 : lkStrName2 "Quot" "lift" ≠ lkStrName2 "Quot" "ind" := fun h => by
        simp only [lkStrName2, LkName.str.injEq] at h
        exact tc_str_utf8_ne (by decide) h.2
      have hcond : (lkStrName2 "Quot" "lift" == lkStrName1 "Quot" ||
          lkStrName2 "Quot" "lift" == lkStrName2 "Quot" "mk" ||
          lkStrName2 "Quot" "lift" == lkStrName2 "Quot" "ind") = false := by
        simp [hne1, hne2, hne3]
      rw [hcond] at ha
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, decide_eq_true_eq] at ha
      rw [List.length_map, hlen, ha]
  | app f a ihf iha =>
    intro h; simp only [tcBound8Expr, Bool.and_eq_true] at h
    exact ⟨ihf h.1, iha h.2⟩
  | lam _ d b _ ihd ihb | forallE _ d b _ ihd ihb =>
    intro h; simp only [tcBound8Expr, Bool.and_eq_true] at h
    exact ⟨ihd h.1, ihb h.2⟩
  | letE _ t val b _ iht ihv ihb =>
    intro h; simp only [tcBound8Expr, Bool.and_eq_true] at h
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | mdata _ ch ih => intro h; exact ih h
  | proj _ _ _ => intro h; simp [tcBound8Expr] at h

public theorem tc_bound8Expr_of_canonStd3Ax {H : LkHeapMap} {ed : LkDecodeEnvData}
    {av : LkAxiomVal} (hGate : LkDeclStd3GateOk H ed (.axDecl av)) :
    tcBound8Expr av.toConstantVal.type = true := by
  have hQ1 : ∀ s : String, s.toUTF8.data.toList ≠ "Quot".toUTF8.data.toList →
      ∀ ls, tcQuotConstArityOk (lkStrName1 s) ls = true := fun s hs ls => by
    have hne : lkStrName1 s ≠ lkStrName1 "Quot" := fun h => by
      simp only [lkStrName1, LkName.str.injEq] at h; exact tc_str_utf8_ne hs h.2
    have hne2 : ∀ a b, lkStrName1 s ≠ lkStrName2 a b := fun a b h => by
      simp [lkStrName1, lkStrName2] at h
    unfold tcQuotConstArityOk; simp [hne, hne2]
  have hQQ : ∀ l, tcQuotConstArityOk (lkStrName1 "Quot") [l] = true := fun l => by
    unfold tcQuotConstArityOk; simp
  have hQQm : ∀ l, tcQuotConstArityOk (lkStrName2 "Quot" "mk") [l] = true := fun l => by
    unfold tcQuotConstArityOk; simp
  rcases hGate.1.2 with ⟨_, _, hTy⟩ | ⟨u, _, _, _, hTy⟩ | ⟨u, _, _, _, hTy⟩
  · rcases hTy with ⟨_, _, _, _, _, _, hEq⟩; rw [hEq]
    simp [tcBound8Expr, tcEvalLevel3, hQ1 "Iff" (by decide), hQ1 "Eq" (by decide)]
  · rcases hTy with ⟨eqLvl, rfl | rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ <;>
      rw [hEq] <;>
      simp [tcBound8Expr, tcEvalLevel3, hQQ, hQQm, hQ1 "Eq" (by decide)]
  · rcases hTy with ⟨_, _, _, _, hEq⟩; rw [hEq]
    simp [tcBound8Expr, tcEvalLevel3, hQ1 "Nonempty" (by decide)]

private theorem tc_budQuot8_okConst_of_arity {bud : VBudget} {c : VName} {us : List Nat}
    (hOld : c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
      tcOkVal3 us → bud.okConst c us)
    (h1 : (c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd) → us.length = 1)
    (h2 : c = vNameQuotLift → us.length = 2) (h3 : tcOkVal3 us) :
    (Env.DeclCicBridge.budQuot8 bud).okConst c us := by
  dsimp only [Env.DeclCicBridge.budQuot8]
  by_cases hc1 : c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd
  · rw [ite_eq_left hc1]; have hl := h1 hc1
    cases us with
    | nil => simp at hl
    | cons u tl =>
      cases tl with
      | nil => exact ⟨u, rfl, Nat.le_trans (h3 u List.mem_cons_self) (by decide)⟩
      | cons _ _ => simp at hl
  · rw [ite_eq_right hc1]
    by_cases hc2 : c = vNameQuotLift
    · rw [ite_eq_left hc2]; have hl := h2 hc2
      cases us with
      | nil => simp at hl
      | cons u tl =>
        cases tl with
        | nil => simp at hl
        | cons w tl2 =>
          cases tl2 with
          | nil =>
            exact ⟨u, w, rfl, Nat.le_trans (h3 u List.mem_cons_self) (by decide),
              Nat.le_trans (h3 w (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide)⟩
          | cons _ _ => simp at hl
    · rw [ite_eq_right hc2]
      exact hOld (fun h => hc1 (Or.inl h)) (fun h => hc1 (Or.inr (Or.inl h))) hc2
        (fun h => hc1 (Or.inr (Or.inr h))) h3

public theorem tc_budAll3Arity_addQuot {bud : VBudget} {env : Spec.VEnv}
    (h : SfBudAll3ArityOk bud env) :
    SfBudAll3ArityOk (Env.DeclCicBridge.budQuot8 bud) env.addQuot := by
  intro c hne us h3 h1 h2
  refine tc_budQuot8_okConst_of_arity (fun hn1 hn2 hn3 hn4 h3' => ?_) h1 h2 h3
  have hne0 : env.constants c ≠ none := by
    intro h0; apply hne
    have hEq : env.addQuot.constants c = env.constants c := by
      simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw, hn1, hn2, hn3, hn4]
    exact hEq.trans h0
  exact h c hne0 us h3' (fun h' => by rcases h' with rfl | rfl | rfl <;> contradiction)
    (fun h' => absurd h' hn3)

public theorem tc_quotUvarsOk_addQuot (env : Spec.VEnv) : SfQuotUvarsOk env.addQuot := by
  have h1 : vNameQuot ≠ vNameQuotMk := fun h => by
    simp [vNameQuot, vNameQuotMk, VName.mkStr1, VName.mkStr2] at h
  have h2 : vNameQuot ≠ vNameQuotLift := fun h => by
    simp [vNameQuot, vNameQuotLift, VName.mkStr1, VName.mkStr2] at h
  have h3 : vNameQuot ≠ vNameQuotInd := fun h => by
    simp [vNameQuot, vNameQuotInd, VName.mkStr1, VName.mkStr2] at h
  have h4 : vNameQuotMk ≠ vNameQuotLift := tc_vname_str_ne (by decide)
  have h5 : vNameQuotMk ≠ vNameQuotInd := tc_vname_str_ne (by decide)
  have h6 : vNameQuotLift ≠ vNameQuotInd := tc_vname_str_ne (by decide)
  refine ⟨Or.inr ⟨vQuotType, ?_⟩, Or.inr ⟨vQuotMkType, ?_⟩, Or.inr ⟨vQuotLiftType, ?_⟩,
    Or.inr ⟨vQuotIndType, ?_⟩⟩
  · simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw, h1, h2, h3]
  · simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw, h4, h5]
  · simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw, h6]
  · simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw]

private theorem tc_budAll3Arity_addAx {bud : VBudget} {env : Spec.VEnv} {nm : VName}
    {vc : VConstant}
    (h : SfBudAll3ArityOk bud env) :
    SfBudAll3ArityOk (budAx8 bud nm) (env.addConstRaw nm vc) := by
  intro c hne us h3 h1 h2; dsimp only [budAx8]
  by_cases hc : c = nm
  · rw [ite_eq_left hc]; exact fun u hu => Nat.le_trans (h3 u hu) (by decide)
  · rw [ite_eq_right hc]
    exact h c (fun h0 => hne (by simp [Spec.VEnv.addConstRaw, hc, h0])) us h3 h1 h2

private theorem tc_budAll3Arity_addDefn {bud : VBudget} {env : Spec.VEnv} {nm : VName} {uv : Nat}
    {ty' val' : VExpr} (h : SfBudAll3ArityOk bud env) :
    SfBudAll3ArityOk (budDefn8 bud nm uv ty' val' tcOkVal3)
      ((env.addConstRaw nm ⟨uv, ty'⟩).addDefEq ⟨uv, .const nm (VLevel.params uv), val', ty'⟩) := by
  intro c hne us h3 h1 h2; dsimp only [budDefn8]
  by_cases hc : c = nm
  · rw [ite_eq_left hc]; exact h3
  · rw [ite_eq_right hc]
    exact h c (fun h0 => hne (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hc, h0])) us
      h3 h1 h2

private theorem tc_budAll3Arity_addThm {bud : VBudget} {env : Spec.VEnv} {nm : VName}
    {vc : VConstant}
    (h : SfBudAll3ArityOk bud env) :
    SfBudAll3ArityOk (budThm8 bud nm tcOkVal3) (env.addConstRaw nm vc) := by
  intro c hne us h3 h1 h2; dsimp only [budThm8]
  by_cases hc : c = nm
  · rw [ite_eq_left hc]; exact h3
  · rw [ite_eq_right hc]
    exact h c (fun h0 => hne (by simp [Spec.VEnv.addConstRaw, hc, h0])) us h3 h1 h2

private theorem tc_quotUvarsOk_addConstRaw {env : Spec.VEnv} {nm : VName} {vc : VConstant}
    (h : SfQuotUvarsOk env) (h1 : nm ≠ vNameQuot) (h2 : nm ≠ vNameQuotMk)
    (h3 : nm ≠ vNameQuotLift) (h4 : nm ≠ vNameQuotInd) :
    SfQuotUvarsOk (env.addConstRaw nm vc) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Spec.VEnv.addConstRaw, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, h.1, h.2.1,
      h.2.2.1, h.2.2.2]

private theorem tc_quotUvarsOk_addDefEq {env : Spec.VEnv} {df : VDefEq}
    (h : SfQuotUvarsOk env) : SfQuotUvarsOk (env.addDefEq df) := h

/-! ## 3. Private Walkers (`checkConstantVal`, `checkValHasType`, `addConst_fullCic`) -/

private theorem tc_spec_to_lkCps {as bs : List Ty} {S : Spec as bs} {xs : Tup Val as}
    {k : Post bs} {m : Mem 64} (h : S xs m k (fun _ _ _ _ => False)) : lkCps S xs k m := h

private theorem tc_expVoid_enter {as : List Ty} {S : Spec as [.bool, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, err, ()) m' => if ok = false then onErr err m' else k m')
      (fun _ _ _ _ => False)) : lkExpVoidCps S xs onErr k m := h

private theorem tc_expVal_enter {as : List Ty} {S : Spec as [.bool, i64, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, v, err, ()) m' => if ok = false then onErr err m' else k v m')
      (fun _ _ _ _ => False)) : lkExpValCps S xs onErr k m := h

private theorem tc_expBool_enter {as : List Ty} {S : Spec as [.bool, .bool, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Bool → Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, b, err, ()) m' => if ok = false then onErr err m' else k b m')
      (fun _ _ _ _ => False)) : lkExpBoolCps S xs onErr k m := h

private theorem tc_expectOk_enter {rt : BitVec 64} {e : BitVec 32}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (he : e ≠ 0#32 → onErr e m) (hok : e = 0#32 → k m) :
    lkExpVoidCps lkExpectOkRcSpec (rt, e, ()) onErr k m := by
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases h : e ≠ 0#32
  · rw [ite_eq_left h]; exact he h
  · rw [ite_eq_right h]; exact hok (Classical.not_not.mp h)

private theorem tc_le_trans_add1 {H0 H1 H2 : LkHeapMap} {ed : LkDecodeEnvData} {rest : Bag}
    {r : BitVec 64}
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H1)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (bagSingle r) rest)))) H1 H2) :
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H2 :=
  gfNi_le_trans h01 (h12.anti fun _ => heapReach_mono_roots fun q hq => by
    dsimp only [rcSupp, bagAdd] at hq ⊢; omega)

private theorem tc_persistEmp : LkPersistMem LkPersistMap.empty = emp := by
  funext mx; apply propext
  exact ⟨fun ⟨a, _, hdA, _, hE⟩ => by
      have ha : a = [] := by
        cases a with
        | nil => rfl
        | cons x _ => exact (by simpa [LkPersistMap.empty] using (hdA x).mpr List.mem_cons_self)
      subst ha; exact hE,
    fun h => ⟨[], List.nodup_nil, (fun _ => by simp [LkPersistMap.empty]),
      (fun _ _ h0 => by cases h0), h⟩⟩

private theorem tc_run_checkStruct
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI ePtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {eE : LkExpr} {m : Mem 64}
    {Q : Post [i32]} (he : LiveExprIn H ePtr eE)
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ rc m1, v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m1 → Q (rc, ()) m1) :
    sfExprCheckStructuralGenSpec (rt, ePtr, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨h1, h2, h3, h4, hE, hT, hI, mH, hHk, hSp, hm⟩
  exact sfV2Plain_sfExprCheckStructuralGenSpec_of_align h1 hI.1.2.2.2.2.2.1 he (by fperm hm)
    fun rc m1 hm1 => hQ rc m1 ⟨h1, h2, h3, h4, hE, hT, hI, mH, hHk, hSp, by fperm hm1⟩

private theorem tc_run_dec_step
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI x : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      (bagAdd (bagSingle x) rest) F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ rc H1 m1, LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1 →
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
        H1 ext ex hBag ed td le errSlot m1 → Q (rc, ()) m1) :
    lkCps sfDecRealSpec (rt, x, ()) Q m := by
  have _ := hnd
  rcases hRun with ⟨h1, h2, h3, h4, hE, hT, hI, mH, hHk, hSp, hm⟩
  let R0 : Bag := bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))
  let F0 : Mem 64 → Prop :=
    ed.mem (H, ext) envRaw ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
    lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  have hV2' : v2HeapInv H (UnivTcWhnfDeepWpBase.rcAdd1 R0 x) :=
    v2HeapInv_weaken (fun q => by
      dsimp only [R0, UnivTcWhnfDeepWpBase.rcAdd1, bagAdd, bagSingle]
      by_cases hq : q = x <;> simp [hq] <;> omega) hI
  have hFr : LkExtFramed ext F0 := by
    intro q c hqc mx hmx
    rcases hSp q c hqc with rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInH | rfl | rfl | hInF
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; fperm hmx :
        (td.mem (H, ext) q rt 0#64 envRaw ⋆ _) mx)
        fun _ hT0 => UnivV2LoopAlignDriverLoopStepBase.dl_tc_mem_base hT0
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; fperm hmx : (ed.mem (H, ext) q ⋆ _) mx)
        fun _ hE0 => UnivV2LoopAlignDriverLoopStepBase.dl_env_mem_base hE0
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; fperm hmx :
        (ed.mem (H, ext) envRaw ⋆ _) mx) fun mE hE0 => by
          unfold LkDecodeEnvData.mem at hE0; rw [ite_eq_right hes] at hE0
          cases htk : ed.tokEs with
          | none => rw [htk] at hE0; exact False.elim hE0
          | some aSz =>
            rw [htk] at hE0; rcases hE0 with ⟨hslen, hlv, hsp⟩
            have hS : ((lkEnvSlots ed.es ed.slots ⋆
                lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) aSz) ⋆
                lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64
                  ed.upGen) mE := by fperm hsp
            exact sep_mem_of_left hS fun _ hA =>
              lkDecodeRawLive_region_mem_base hlv (sep_mono (P := lkEnvSlots ed.es ed.slots)
                (fun _ hs => by
                  have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
                  have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
                  rwa [hslen] at hr) hA)
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; fperm hmx :
        (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) mx)
        fun _ hT0 => UnivV2LoopAlignDriverLoopStepBase.dl_tc_cacheBufs_mem hT.1 hBuf hT0
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; fperm hmx : (Eq mH ⋆ _) mx)
        fun _ heq => heq ▸ hInH
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; unfold lkSfCtxMem at hmx; fperm hmx :
        (cell64 q stRaw ⋆ _) mx) fun _ hc => cell64_mem_base hc
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; unfold lkAddDeclTcOpsMem at hmx; fperm hmx :
        (cell64 q pChk ⋆ _) mx) fun _ hc => cell64_mem_base hc
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; fperm hmx : (F_out ⋆ _) mx) hInF
  refine tc_spec_to_lkCps (S := sfDecRealSpec)
    (sfV2Plain_sfDecRealSpec_of_align hnd hV2' hFr (by dsimp only [F0]; fperm hm)
      fun rc H1 m1 hle hV2_1 hm1 => ?_)
  have hleEd : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H1 :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
  have hleTd : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H1 :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
  have hleHb : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H1 :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
  have hleER : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1 :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
  have hEdMemEq : ed.mem (H, ext) envRaw = ed.mem (H1, ext) envRaw := by
    funext mx; simp only [LkDecodeEnvData.mem]
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes, ite_eq_left hes]
    · rw [ite_eq_right hes, ite_eq_right hes]
      cases ed.tokEs <;> simp [lkDecodeModel, lkDecodeRawLive]
  have hTdMemEq : td.mem (H, ext) stRaw rt 0#64 envRaw = td.mem (H1, ext) stRaw rt 0#64 envRaw := by
    funext mx; simp only [LkDecodeTcStateData.mem, LkDecodeExprMapData.mem,
      LkDecodeExprPsetData.mem, lkDecodeModel, lkDecodeRawLive]
  refine hQ rc H1 m1 hleER ⟨h1, h2, h3, h4,
    UnivV2LoopInvAlignState.v2AlignEnvInv_mono hE hV2_1.1.1 hleEd,
    UnivV2LoopAlignDriverLoopStepBase.dl_alignTc_heap_mono hleTd hT,
    v2HeapInv_weaken (fun q => by dsimp only [R0, bagAdd]; omega) hV2_1,
    mH, hHkM hleHb hHk, hSp, ?_⟩
  dsimp only [F0] at hm1; rw [hEdMemEq, hTdMemEq] at hm1; fperm hm1

private theorem tc_checkName_local_sound
    {rt hooks envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr nmPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    {H2 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {Roots : BitVec 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr) (hRcv : HeapReach H2 Roots cvalPtr)
    (hnm : LiveNameIn H2 nmPtr cv.name) (hRnm : HeapReach H2 (fun q => 0 < rest q) nmPtr)
    (hRun : v2AdAlignRunMem rt hooks envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H2 ext ex hBag ed td 0#32 0#32 m)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 → lkenv.find? cv.name = none) → Q (rc, ()) m) :
    sfCheckNameLocalSpec (0#64, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  have hKmF : KeepMetaOnFrame rt emp (fun _ => True) := keepMetaOnFrame_true rt emp
  have hWf := gfNi_run_to_wf (Roots := Roots) hAddrs hRootsSub (LkHeapLeOn.refl _ H2) rfl
    hQi hTl hSnd0 hCmp0 hRun
  have hfh := sfOpsDen_cvalHeapFaithful (Γext := sfRealC0AddDeclCoreExtEnvGen)
    (Ψ := fun _ => fun _ _ _ _ _ _ _ => False) (ro := RoState.empty) (pool := 0#64)
    (envPtr := envPtr) (addrs := addrs) (env := env) (lkenv := lkenv)
    sfRealC0AddDeclCoreExtEnvGen_compat hKmF hOpsAl hcv hRcv
  rcases hRun with ⟨_, _, _, _, hEnv, _, hV2, mH, _, _, hm⟩
  have hDenNm : (sfOpsLkHeapDenFramedWf rt addrs opsRaw H2 Roots emp (fun _ => True) env lkenv
      cv.levelParams false).denName m nmPtr cv.name := by
    refine ⟨H2, ?_, hnm⟩
    obtain ⟨mZ, mRest, huZ, hdZ, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp
      (by fperm hm : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ _) m)
    rw [tc_persistEmp, sep_emp] at hZ0
    rcases hZ0 with ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, hndH, _, _, hdomH, _, _, _, _, _,
      _, _, _, hobjWf, _, hmZ⟩
    have hCore : (LkLiveHeapInvCore rt H2 ⋆ (cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
        (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆ Eq mH ⋆
         lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out))) m := by
      have t := sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, hmZ, hRest⟩
      unfold lkAddDeclTcOpsMem at t
      refine sep_mono (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H2 addrsH)
        (P' := LkLiveHeapInvCore rt H2)
        (fun _ hx => ⟨regs, live, rm, addrsH, hndH, hdomH, fun p o hp => by
          have hw := hobjWf p o (Or.inl hp)
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hV2.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩, hx⟩) (by fperm t)
    dsimp only [lkConcreteHeapDen]; exact ⟨0#32, _, by fperm hCore⟩
  have hRaw : lkCheckNameSpec (0#64, envPtr, nmPtr, ()) m (fun _ m' => m' = m)
      (fun _ _ _ _ => False) :=
    sfV2Plain_lkCheckNameSpec_of_align hEnv.1 hnm
      (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRnm)
      (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hV2)
      (by fperm hm) fun _ => rfl
  have hUp0 : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m := fun _ =>
    ed.upEnv_zero (st := (H2, ext))
      (R := LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
        td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ Eq mH ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out)
      (by fperm hm)
  have hFaith := hfh.check_name_faithful hWf hDenNm hRaw
  refine ad_checkName_to_local hUp0
    (lkCheckNameSpec_mono_cic _ _ _ _ _ _ hFaith fun ⟨rc, ⟨⟩⟩ m' ⟨hmEq, hOk⟩ => ?_)
  subst hmEq; exact hQ rc fun h0 => (hOk h0).1

public theorem v2TcTriad_addConst_fullCic_step
    {rt envPtr opsRaw : BitVec 64} {addrs : LkTcCallbackAddrs}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {ed : LkDecodeEnvData}
    {decl : LkDecl} {ci : LkConstInfo} {Roots : BitVec 64 → Prop} {m4 : Mem 64}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hBud : SfBudAll3ArityOk bud env) (hQUv : SfQuotUvarsOk env)
    (hal : EnvFreshAligned lkenv env) (hGate : LkDeclStd3GateOk H2 ed decl)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv) (hFresh : lkenv.find? ci.name = none)
    (hAdd : lkenv.addConst ci = some lkenv')
    (hDen' :
      sfOpsDenEnvFramedWf rt addrs opsRaw H2 Roots emp (fun _ => True) false m4 envPtr lkenv')
    (hKind :
      (∃ av ty', decl = .axDecl av ∧ ci = .axInfo av ∧
        av.toConstantVal.levelParams.Nodup ∧
        TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        Std3DeclPolicy env lkenv (.axDecl av)) ∨
      (∃ dv ty' val', decl = .defnDecl dv ∧ ci = .defnInfo dv ∧
        dv.toConstantVal.levelParams.Nodup ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        ty'.WF dv.toConstantVal.levelParams.length 0 ∧
        val'.WF dv.toConstantVal.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        (∀ us, us.length = dv.toConstantVal.levelParams.length → tcOkVal3 us →
          HasTypeCastB (fun k => k ≤ 8) bud env oc dv.toConstantVal.levelParams.length
            (fun i => us.getD i 0) [] val' ty')) ∨
      (∃ tv ty' val', decl = .thmDecl tv ∧ ci = .thmInfo tv ∧
        tv.toConstantVal.levelParams.Nodup ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty' ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val' ∧
        ty'.WF tv.toConstantVal.levelParams.length 0 ∧
        val'.WF tv.toConstantVal.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        (∀ us, us.length = tv.toConstantVal.levelParams.length → tcOkVal3 us →
          HasTypeCastB (fun k => k ≤ 8) bud env oc tv.toConstantVal.levelParams.length
            (fun i => us.getD i 0) [] val' ty'))) :
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv'' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      SfBudAll3ArityOk bud' env' ∧ SfQuotUvarsOk env' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv'' ∧
      EnvFreshAligned lkenv'' env' ∧ env.LE env' ∧
      LkEnvContainsDecl lkenv'' decl ∧ VEnvContainsDecl env' decl ∧
      (SfEnvLiveCore rt H4 envPtr lkenv'' ⋆ F4) m4 := by
  have hSubLE := htr.wf_cast.sub_le
  rcases hDen' with ⟨H4, _, _, F4, es4, cap4, len4, tomb4, ver4, up4, qi4, tl4, sl4, _, _, hC4, _⟩
  have hCoreS : (SfEnvLiveCore rt H4 envPtr lkenv' ⋆
      (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn addrs.isDefEqFn
        addrs.addIndFn addrs.tcCtx _ _ ⋆ emp ⋆ F4)) m4 :=
    sep_mono (P := SfEnvLiveCoreAt rt H4 envPtr lkenv' es4 cap4 len4 tomb4 ver4 up4 qi4 tl4 sl4)
      (fun _ hx => ⟨es4, cap4, len4, tomb4, ver4, up4, qi4, tl4, sl4, hx⟩) (by fperm hC4)
  rcases hKind with ⟨av, ty', rfl, rfl, hnd, htrTy, hTyUses, hPolAx⟩ |
    ⟨dv, ty', val', rfl, rfl, hnd, htrTy, htrVal, hTyWf, hValWf, hTyUses, hValUses, hHasVal⟩ |
    ⟨tv, ty', val', rfl, rfl, hnd, htrTy, htrVal, hTyWf, hValWf, hTyUses, hValUses, hHasVal⟩
  · have hFreshV : env.constants (lkNameToVName av.toConstantVal.name) = none := hal _ hFresh
    have hSafe3 := hPolAx.2 ty' htrTy
    have hNotQ : lkNameToVName av.toConstantVal.name ≠ vNameQuot ∧
        lkNameToVName av.toConstantVal.name ≠ vNameQuotMk ∧
        lkNameToVName av.toConstantVal.name ≠ vNameQuotLift ∧
        lkNameToVName av.toConstantVal.name ≠ vNameQuotInd := by
      simp only [VDecl.IsStd3Safe] at hSafe3
      rcases hSafe3 with ⟨hnm, _, _⟩ | ⟨hnm, _, _⟩ | ⟨hnm, _, _⟩ <;> rw [hnm]
      · exact ⟨tc_vname_str_ne (by decide),
          fun h => by simp [vNamePropext, vNameQuotMk, VName.mkStr1, VName.mkStr2] at h,
          fun h => by simp [vNamePropext, vNameQuotLift, VName.mkStr1, VName.mkStr2] at h,
          fun h => by simp [vNamePropext, vNameQuotInd, VName.mkStr1, VName.mkStr2] at h⟩
      · exact ⟨fun h => by simp [vNameQuotSound, vNameQuot, VName.mkStr1, VName.mkStr2] at h,
          tc_vname_str_ne (by decide), tc_vname_str_ne (by decide), tc_vname_str_ne (by decide)⟩
      · exact ⟨fun h => by simp [vNameClassicalChoice, vNameQuot, VName.mkStr1, VName.mkStr2] at h,
          tc_vname_str_ne (by decide), tc_vname_str_ne (by decide), tc_vname_str_ne (by decide)⟩
    have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
        (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
        (budAx8 budSub (lkNameToVName av.toConstantVal.name))
        (budAx8 bud (lkNameToVName av.toConstantVal.name))
        (env.addConstRaw (lkNameToVName av.toConstantVal.name)
          ⟨av.toConstantVal.levelParams.length, ty'⟩) := by
      simp only [VDecl.IsStd3Safe] at hSafe3
      rcases hSafe3 with ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axPropext hFreshV
          (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axQuotSound hFreshV
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
          (fun u hok => by
            dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axClassicalChoice hFreshV
          (fun h0 => by simp [vClassicalChoiceType, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
          (fun u hok => by
            dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
      (by simp [Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
    have hContLk := lkEnvContainsDecl_ax_of_addConst hAdd
    exact ⟨_, _, _, lkenv', _, H4, _, hwf', tc_budAll3Arity_addAx hBud,
      tc_quotUvarsOk_addConstRaw hQUv hNotQ.1 hNotQ.2.1 hNotQ.2.2.1 hNotQ.2.2.2,
      htr', envFreshAligned_addConstRaw hal hAdd, hle,
      hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hCoreS⟩
  · have hpol : Std3DeclPolicy env lkenv (.defnDecl dv) :=
      lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
    have hFreshV : env.constants (lkNameToVName dv.toConstantVal.name) = none := hal _ hFresh
    have hHk := hpol.2 ty' val'
    have hNotQ : lkNameToVName dv.toConstantVal.name ≠ vNameQuot ∧
        lkNameToVName dv.toConstantVal.name ≠ vNameQuotMk ∧
        lkNameToVName dv.toConstantVal.name ≠ vNameQuotLift ∧
        lkNameToVName dv.toConstantVal.name ≠ vNameQuotInd :=
      ⟨fun h => hGate.2.1.1 (tc_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName1])),
       fun h => hGate.2.1.2.1 (tc_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])),
       fun h => hGate.2.1.2.2.1 (tc_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])),
       fun h => hGate.2.1.2.2.2 (tc_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2]))⟩
    have hstepCast := ad_addDeclCastB_defn8 (budSub := budSub) (bud := bud) (env := env) (oc := oc)
      (nm := lkNameToVName dv.toConstantVal.name) (uv := dv.toConstantVal.levelParams.length)
      (ty' := ty') (val' := val') (okVal := tcOkVal3) hSubLE hFreshV hHk
      hTyWf hValWf hTyUses hValUses hHasVal
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
      (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
        LkConstInfo.toConstantVal])
      (fun dv0 hci _ => by injection hci with hEq; subst hEq; exact ⟨val', htrVal, Or.inr rfl⟩)
    have hContLk := lkEnvContainsDecl_defn_of_addConst hAdd
    exact ⟨_, _, _, lkenv', _, H4, _, hwf', tc_budAll3Arity_addDefn hBud,
      tc_quotUvarsOk_addDefEq (tc_quotUvarsOk_addConstRaw hQUv hNotQ.1 hNotQ.2.1 hNotQ.2.2.1
        hNotQ.2.2.2),
      htr', envFreshAligned_addDefn hal hAdd, hle,
      hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hCoreS⟩
  · have hpol : Std3DeclPolicy env lkenv (.thmDecl tv) :=
      lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
    have hFreshV : env.constants (lkNameToVName tv.toConstantVal.name) = none := hal _ hFresh
    let nm := lkNameToVName tv.toConstantVal.name
    let uv := tv.toConstantVal.levelParams.length
    have hHk := hpol ty' val'
    have hNotQ : nm ≠ vNameQuot ∧ nm ≠ vNameQuotMk ∧ nm ≠ vNameQuotLift ∧ nm ≠ vNameQuotInd :=
      ⟨fun h => hGate.1.1 (tc_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName1])),
       fun h => hGate.1.2.1 (tc_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])),
       fun h => hGate.1.2.2.1 (tc_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])),
       fun h => hGate.1.2.2.2 (tc_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2]))⟩
    have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.thm nm uv ty' val')
        (budThm8 budSub nm tcOkVal3) (budThm8 bud nm tcOkVal3) (env.addConstRaw nm ⟨uv, ty'⟩) :=
      .thm hFreshV hHk hTyWf hValWf hTyUses hValUses
        (by funext c us; simp only [budThm8, hSubLE.1]) hSubLE.2
        (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun us hlen hok => by
          dsimp only [budThm8] at hok; rw [ite_eq_left rfl] at hok; exact hHasVal us hlen hok)
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
      (by simp [nm, uv, Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
    have hContLk := lkEnvContainsDecl_thm_of_addConst hAdd
    exact ⟨_, _, _, lkenv', _, H4, _, hwf', tc_budAll3Arity_addThm hBud,
      tc_quotUvarsOk_addConstRaw hQUv hNotQ.1 hNotQ.2.1 hNotQ.2.2.1 hNotQ.2.2.2,
      htr', envFreshAligned_addConstRaw hal hAdd, hle,
      hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hCoreS⟩

public theorem v2TcTriad_checkConstantVal_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal}
    {H2 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Roots : BitVec 64 → Prop}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hopsNe : opsRaw ≠ 0#64) (hOpsAl : opsRaw.toNat % 8 = 0)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hBud : SfBudAll3ArityOk bud env) (hUses : EnvUsesOnlyDeclared env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci)
    (hTc4 : v2ModeVTc4EntrySound ro Ψ_tc)
    (hTyB8 : tcBound8Expr cv.type = true)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr)
    (hRcvR : HeapReach H2 Roots cvalPtr)
    (hRcv : HeapReach H2 (fun q => 0 < rest q) cvalPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H2 ext ex hBag ed td 0#32 0#32 m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64)
        (ty' : VExpr) (u : VLevel),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      lkenv.find? cv.name = none → cv.levelParams.Nodup → lkExprLC cv.type →
      TrExprS env lkenv cv.levelParams .empty cv.type ty' →
      ty'.WF cv.levelParams.length 0 →
      ty'.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
        u.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length
          (fun i => us.getD i 0) [] ty' (.sort u)) →
      Q (true, 0#32, ()) m') :
    sfLeanCheckConstantValRealSpec
      (fun p a b xs mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b xs mx Qx Xx)
      sfCheckNameLocalSpec (rt, 0#64, envRaw, cvalPtr, 1#32, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  have hB26 : minFloor + 26 * 129 * stepCost ≤ maxB := by
    have : 26 * 129 ≤ tcMemSafeDagConst 0 * 129 :=
      Nat.mul_le_mul_right 129 (by unfold tcMemSafeDagConst; decide)
    have := Nat.mul_le_mul_right stepCost this; omega
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩
  have hRnp : HeapReach H2 (fun q => 0 < rest q) np0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC, List.mem_cons_self⟩)
  have hRlp : HeapReach H2 (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H2 (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hinv0 := gfNi_run_liveHeapInv hRun
  dsimp only [sfLeanCheckConstantValRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pChk, pES, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 0 (by simp) ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 1 (by simp) ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
  refine tc_spec_to_lkCps (tc_checkName_local_sound (cv := ⟨nm, lps, ty⟩) (env := env) hOpsAl
    hAddrs hRootsSub hQi hTl hSnd0 hCmp0 ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩ hRcvR hnm hRnp
    hRun fun e1 hFreshFn => ?_)
  refine tc_expectOk_enter (fun he1 => hErr e1 m he1) fun h10 => ?_
  have hFresh := hFreshFn h10
  refine tc_spec_to_lkCps (v2NonInd_checkDupUnivParams_nodup hRun.2.2.2.2.2.2.1 hinv0
    (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRlp) hlps
    fun e2 hNdFn => ?_)
  refine tc_expectOk_enter (fun he2 => hErr e2 m he2) fun h20 => ?_
  have hNd := hNdFn h20
  refine tc_spec_to_lkCps (tc_run_checkStruct hty hRun fun e0s m1 hRun1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine tc_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine tc_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hty fun e0 => ?_)
  refine tc_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine tc_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hty fun e1b hLcFn => ?_)
  refine tc_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun h1b0 => ?_
  have hLcTy := hLcFn h1b0
  obtain ⟨Rops1, hmOps1, hSet1⟩ := gfNi_run_ops_cells hRun1
  refine tc_expVal_enter ?_
  refine ⟨pChk, ctxRaw, 0#32, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  have hRun1w := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  intro hDisj1
  refine v2ModeV_adCheck_cic_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe
    hPresL2 hMonoL2 hB26 hRoMatch (fun h => hΨAd (Or.inl ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeChk hty hRtp hlps hRlp hRun1w hCont) hwfC htrC hUses hmE
    tc_okVal3_nonempty hRef hQi hTl hSnd0 hCmp0 hTc4 hDisj1 hty hRtp hlps hRlp
    (fun us _ hok => ⟨trExprCohSub_of_noProj (tc_bound8Expr_noProj hTyB8),
      tc_bound8Expr_levelsBound hBud (tc_okVal3_getD hok) hTyB8⟩)
    hRun1w fun tyOfTy H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1 hle1 hRun2 hChkPost => ?_
  obtain ⟨Rops2, hmOps2, _⟩ := gfNi_run_ops_cells hRun2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hmOps2; fperm hmOps2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ tyOfTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases ht1 : tyOfTy ≠ 0#64
    · rw [ite_eq_left ht1]; rw [ite_eq_right ht1] at hRun2
      exact tc_run_dec_step hnd hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right ht1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have htNe : tyOfTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right htNe] at hRun2
  obtain ⟨rE, ty', sTy', hrE, hlcR, htrTy, htrR, hwfTy, huseTy, hChkAll⟩ := hChkPost htNe
  have hRtyOf : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tyOfTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hleR1 : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR1
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hleR1 (heapClosed_reach _ _) hRtp hty
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := gfNi_run_ops_cells hRun2
  refine tc_expVal_enter ?_
  refine ⟨pES, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  have hRun2w := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  have ⟨hRef1, hQi1, hTl1, hSnd1, hCmp1⟩ :=
    gfNi_ed_reflect_mono hRun2w.2.2.2.2.2.2.1.1.1 hEd1 hle1 hRef hQi hTl hSnd0 hCmp0
  intro hDisj2
  refine v2ModeV_adEnsureSort_cic_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe
    hPresL2 hMonoL2 hB26 hRoMatch (fun h => hΨAd (Or.inr ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeES hrE hRtyOf (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hRun2w hCont)
    hwfC htrC hmE tc_okVal3_nonempty hRef1 hQi1 hTl1 hSnd1 hCmp1 hTc4 hDisj2
    hrE hRtyOf (Or.inr hRtp1) hlcR htrR hChkAll hRun2w
    fun sortRes H3 ext3 ex3 hBag3 ed3 td3 err3 m3 hEd3 hle3 hRun3 hEsPost => ?_
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H3 :=
    tc_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases hb2 : err3 ≠ 0#32 ∨ sortRes = 0#64
  · rw [ite_eq_left hb2]
    have hecNe : (if err3 ≠ 0#32 then err3 else 7#32) ≠ 0#32 := by
      by_cases he : err3 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hs1 : sortRes ≠ 0#64
    · rw [ite_eq_left hs1]; rw [ite_eq_right hs1] at hRun3
      refine tc_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ hRun4 => ?_
      simp only [↓reduceIte]
      exact tc_run_dec_step hnd hHkM hRun4 fun _ _ m5 _ _ => hErr _ m5 hecNe
    · rw [ite_eq_right hs1]; simp only [↓reduceIte]
      have hs0 : sortRes = 0#64 := Classical.not_not.mp hs1
      rw [ite_eq_left hs0] at hRun3
      exact tc_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ _ => hErr _ m4 hecNe
  rw [ite_eq_right hb2]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hsNe : sortRes ≠ 0#64 := fun h => hb2 (Or.inr h)
  rw [ite_eq_right hsNe] at hRun3
  obtain ⟨u, _, hHasTy⟩ := hEsPost hsNe
  refine tc_run_dec_step hnd hHkM hRun3 fun _ H4 m4 hle34 hRun4 => ?_
  refine tc_run_dec_step hnd hHkM hRun4 fun _ H5 m5 hle45 hRun5 => ?_
  have hle05 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H5 :=
    gfNi_le_trans (tc_le_trans_add1 hle03 (hEd13.1 ▸ hle34)) (hEd13.1 ▸ hle45)
  exact hOk H5 ext3 ex3 hBag3 ed3 td3 err3 m5 ty' u hEd13 hle05 hRun5 hFresh hNd hLcTy
    htrTy hwfTy huseTy hHasTy

public theorem v2TcTriad_checkValHasType_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr valPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal} {valE : LkExpr}
    {ty' : VExpr} {u : VLevel}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {errSlot : BitVec 32}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlotA : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlotA mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlotA : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlotA mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hopsNe : opsRaw ≠ 0#64)
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hBud : SfBudAll3ArityOk bud env) (hUses : EnvUsesOnlyDeclared env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTyB8 : tcBound8Expr cv.type = true) (hValB8 : tcBound8Expr valE = true)
    (hlcTy : lkExprLC cv.type) (htrTy : TrExprS env lkenv cv.levelParams .empty cv.type ty')
    (hTySort : ∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
      u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length
        (fun i => us.getD i 0) [] ty' (.sort u))
    (hTc4 : v2ModeVTc4EntrySound ro Ψ_tc)
    (hcv : cv.Realizes H LkPersistMap.empty cvalPtr)
    (hRcv : HeapReach H (fun q => 0 < rest q) cvalPtr)
    (hval : LiveExprIn H valPtr valE) (hRval : HeapReach H (fun q => 0 < rest q) valPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td 0#32 errSlot m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64) (val' : VExpr),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      TrExprS env lkenv cv.levelParams .empty valE val' →
      val'.WF cv.levelParams.length 0 →
      val'.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
        HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length
          (fun i => us.getD i 0) [] val' ty') →
      Q (true, 0#32, ()) m') :
    sfLeanCheckValHasTypeRealSpec
      (fun p a b xs mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b xs mx Qx Xx)
      (rt, envRaw, cvalPtr, valPtr, 1#32, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  have hB26 : minFloor + 26 * 129 * stepCost ≤ maxB := by
    have : 26 * 129 ≤ tcMemSafeDagConst 0 * 129 :=
      Nat.mul_le_mul_right 129 (by unfold tcMemSafeDagConst; decide)
    have := Nat.mul_le_mul_right stepCost this; omega
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np0, lp, tp, hcvC, _, hlps, hty⟩
  have hRlp : HeapReach H (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hinv0 := gfNi_run_liveHeapInv hRun
  dsimp only [sfLeanCheckValHasTypeRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pChk, pDE, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine tc_spec_to_lkCps (tc_run_checkStruct hval hRun fun e0s m1 hRun1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine tc_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine tc_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hval fun e0 => ?_)
  refine tc_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine tc_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hval fun e1b hLcFn => ?_)
  refine tc_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun _ => ?_
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 1 (by simp) ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 2 (by simp) ?_)
  obtain ⟨Rops1, hmOps1, hSet1⟩ := gfNi_run_ops_cells hRun1
  refine tc_expVal_enter ?_
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  have hRun1w := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  intro hDisj1
  refine v2ModeV_adCheck_cic_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe
    hPresL2 hMonoL2 hB26 hRoMatch (fun h => hΨAd (Or.inl ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeChk hval hRval hlps hRlp hRun1w hCont) hwfC htrC hUses hmE
    tc_okVal3_nonempty hRef hQi hTl hSnd0 hCmp0 hTc4 hDisj1 hval hRval hlps hRlp
    (fun us _ hok => ⟨trExprCohSub_of_noProj (tc_bound8Expr_noProj hValB8),
      tc_bound8Expr_levelsBound hBud (tc_okVal3_getD hok) hValB8⟩)
    hRun1w fun valTy H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1 hle1 hRun2 hChkPost => ?_
  obtain ⟨Rops2, hmOps2, _⟩ := gfNi_run_ops_cells hRun2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hmOps2; fperm hmOps2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ valTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hv1 : valTy ≠ 0#64
    · rw [ite_eq_left hv1]; rw [ite_eq_right hv1] at hRun2
      exact tc_run_dec_step hnd hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right hv1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hvNe : valTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hvNe] at hRun2
  obtain ⟨vTyE, val', valTy', hvTyE, hlcVT, htrVal, htrVT, hwfVal, huseVal, hValAll⟩ :=
    hChkPost hvNe
  have hRvt : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) valTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hleR1 : LkHeapLeOn (HeapReach H (fun q => 0 < rest q)) H H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR1
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hleR1 (heapClosed_reach _ _) hRtp hty
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := gfNi_run_ops_cells hRun2
  refine tc_expBool_enter ?_
  refine ⟨pDE, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  have hRun2w := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  have ⟨hRef1, hQi1, hTl1, hSnd1, hCmp1⟩ :=
    gfNi_ed_reflect_mono hRun2w.2.2.2.2.2.2.1.1.1 hEd1 hle1 hRef hQi hTl hSnd0 hCmp0
  intro hDisj2
  refine v2ModeV_adIsDefEq_cic_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe
    hPresL2 hMonoL2 hB26 hRoMatch (fun h => hΨAd (Or.inr ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeDE hvTyE hRvt hty1 hRtp1 hRun2w hCont) hwfC htrC hmE hRef1 hQi1 hTl1 hSnd1
    hCmp1 hTc4 hDisj2 hvTyE hRvt hty1 hRtp1 hlcVT hlcTy htrVT htrTy
    (fun us hus hok =>
      let ⟨w, hcohVT, _, hBw, hVT_w⟩ := hValAll us hus hok
      ⟨w, u, hcohVT, trExprCohSub_of_noProj (tc_bound8Expr_noProj hTyB8), hBw, hVT_w,
        (hTySort us hus hok).2⟩)
    hRun2w fun deqRes H3 ext3 ex3 hBag3 ed3 td3 err3 m3 hEd3 hle3 hRun3 hDeqPost => ?_
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H3 :=
    tc_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases herr3 : err3 ≠ 0#32
  · rw [ite_eq_left herr3]; simp only [↓reduceIte]
    exact tc_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ _ => hErr err3 m4 herr3
  rw [ite_eq_right herr3]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine tc_run_dec_step hnd hHkM hRun3 fun _ H4 m4 hle34 hRun4 => ?_
  have hle04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H4 :=
    gfNi_le_trans hle03 (hEd13.1 ▸ hle34)
  by_cases hne0 : deqRes ≠ 0#32
  · rw [decide_eq_true hne0]; simp only [Bool.true_eq_false, ↓reduceIte]
    refine hOk H4 ext3 ex3 hBag3 ed3 td3 err3 m4 val' hEd13 hle04 hRun4 htrVal hwfVal huseVal
      fun us hus hok => ?_
    obtain ⟨u', hBu', hDeq⟩ := hDeqPost hne0 us hus hok
    exact .defeq hBu' hDeq (hValAll us hus hok).choose_spec.2.1
  · rw [decide_eq_false hne0]; simp only [↓reduceIte]; exact hErr 3#32 m4 (by decide)

/-! ## 4. Zero-`hTcTriad`, Zero-`hChkTr` All-4 Non-Inductive `lk_env_add_decl` Closure -/

#assert_std3 tcEvalLevel3
#assert_std3 tcOkVal3
#assert_std3 SfBudAll3Ok
#assert_std3 SfBudAll3ArityOk
#assert_std3 SfQuotUvarsOk
#assert_std3 tcQuotConstArityOk
#assert_std3 tcBound8Expr
#assert_std3 tcBound8NonIndDecl
#assert_std3 lkSfV2SingleFileStd3NoMDataNoIndBound8Dom
#assert_std3 lkSfV2SingleFileStd3NoMDataNoIndBound8Dom_props
#assert_std3 SfStreamSoundFullCicCastB8
#assert_std3 SfBytesSoundFullCicCastB8
#assert_std3 lkSfV2SingleFileStd3FullCicPost
#assert_std3 sfStreamSoundFullCicCastB8_to_declContains
#assert_std3 sfBytesSoundFullCicCastB8_to_declContains
#assert_std3 sfBudAll3ArityOk_to_budAll3Ok
#assert_std3 sfBudAll3ArityOk_empty
#assert_std3 sfQuotUvarsOk_empty
#assert_std3 tc_bound8Expr_noProj
#assert_std3 tc_bound8Expr_of_canonStd3Ax
#assert_std3 tc_budAll3Arity_addQuot
#assert_std3 tc_quotUvarsOk_addQuot
#assert_std3 v2TcTriad_addConst_fullCic_step
#assert_std3 v2TcTriad_checkConstantVal_sound
#assert_std3 v2TcTriad_checkValHasType_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseWalk
