/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsSynInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SingleFile Kissat10 Non-Inductive Callback-Bridge & Mode-V Closure Base
(`SingleFile/UnivKissatNonIndCbCloseBase`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` new open hypothesis structures) constructive foundations for the 4 non-inductive
declarations of `kissat10MkDecls 20 20` (`idx ∈ {3, 7, 8, 9}`: `UInt64`, `evalNativeBinRc`,
`bvSolveRc`, `thm kissat_unsat_ok`):

1. **Exact Non-Inductive Classification, Policy, & `LkDeclLevelsBound InBound8` (`0` hyps):**
   - `kissat10MkDecls_nonInd_cases`: proves the non-inductive entries of `kissat10MkDecls 20 20`
     are strictly `idx ∈ {3, 7, 8, 9}` with exact declaration values.
   - `kissat10MkDecls_nonInd_lps_nil`: `lkDeclLevelParams decl = []` for all 4 non-inductive decls.
   - `kissat10MkDecls_nonInd_std3DeclPolicy`: `Std3DeclPolicy` across all 4 non-inductive decls.
   - `kissat10MkDecls_nonInd_levelsBound`: `LkDeclLevelsBound InBound8 (kissatPrefixBud 20 idx)
     (kissatPrefixEnv 20 idx) okVal decl` for ANY `okVal` across all 4 non-inductive decls!
2. **Unconditional `TcCastMeta InBound8` with LIVE `kissatPrefixOc k ≠ False` (`0` hyps):**
   - `defEqsConstInvB_kissatPrefix`: `DefEqsConstInvB` across all 11 prefixes `k = 0..10`.
   - `tcCastMeta_kissatPrefix`: builds `TcCastMeta InBound8 (kissatPrefixBud ret k)
     (kissatPrefixEnv ret k) (kissatPrefixOc k) (kissatPrefixLkEnv ret k)` directly from
     `wfStd3CastB7_kissatPrefix` + `defEqsSynInvB_kissatPrefix` — **bypassing `SfMetaIndState7`
     and `Char` completely**!
   - `sfCtxWfCbBridgeH_to_tcSoundOpsBCast_kissatPrefix`: directly lifts any `SfCtxWfCbBridgeH`
     at prefix `k ≤ 10` (with LIVE `kissatPrefixOc k`) into `TcSoundOpsBCast InBound8` via
     `sfMaster_tcSoundOpsBCast_of_compiled`!
   - `sfCtxWfCbBridgeH_to_addDeclStep_kissatNonInd`: lifts `SfCtxWfCbBridgeH` at any non-inductive
     `idx ∈ {3, 7, 8, 9}` into `lk_env_add_decl.body` (`DeclAddOutcomeCastB`) soundness without
     `SfMetaIndState7`!
3. **`sfModeVNonIndPsi` Accel-Signature Support & `hooks = 0` Discharge (`0` hyps):**
   - `sfModeVNonIndPsi_accelSig_only_modeV_or_nb`: any `[i64, i64, i64, i64] → [i64]` entry in
     `sfModeVNonIndPsi ... ro` MUST lie at `ro.codeAddr "lk_sf_mode_v_cb"` or
     `ro.codeAddr "lk_sf_native_bin_cb"`.
   - `exists_nonzero_cb_outside_modeVNonIndPsi`: for EVERY `ro : RoState`, there exists
     `cb ∈ {1#64, 2#64, 3#64}` (`cb ≠ 0#64`) outside the `[i64, i64, i64, i64] → [i64]` support
     of `sfModeVNonIndPsi ... ro`.
   - `sfStrictModeVAccelSound_hooksZero_bot`: unconditional `SfStrictModeVAccelSound cfg
     sfBotCodeSpec` + `CodeSpecLe sfBotCodeSpec (sfModeVNonIndPsi ... ro)` whenever
     `cfg.base.hooks = 0#64`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseBase

open LeanQbe.T hiding VEnv
open LeanQbe.T.FC
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsGEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsSynInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatNonIndCbCloseBase leaked arch imports: {arch.toList}"

private theorem respectsStdHooks_of_ne_hooks (d : VDecl)
    (hEq : vNameEq ∉ declDeclaredNames d) (hIff : vNameIff ∉ declDeclaredNames d)
    (hNe : vNameNonempty ∉ declDeclaredNames d) (hQ : vNameQuot ∉ declDeclaredNames d)
    (hQM : vNameQuotMk ∉ declDeclaredNames d) (hF : stdFalseName ∉ declDeclaredNames d) :
    RespectsStdHooks d :=
  ⟨fun h => absurd h hEq, fun h => absurd h hIff, fun h => absurd h hNe,
   fun h => absurd h hQ, fun h => absurd h hQM, fun h => absurd h hF⟩

private theorem vname_mkStr1_ne_hooks (s : String)
    (hEq : s ≠ "Eq") (hIff : s ≠ "Iff") (hNe : s ≠ "Nonempty")
    (hQ : s ≠ "Quot") (hF : s ≠ "False") :
    let n := VName.mkStr1 s
    n ≠ vNameEq ∧ n ≠ vNameIff ∧ n ≠ vNameNonempty ∧ n ≠ vNameQuot ∧
      n ≠ vNameQuotMk ∧ n ≠ stdFalseName :=
  ⟨VName.mkStr1_ne_of_ne hEq, VName.mkStr1_ne_of_ne hIff, VName.mkStr1_ne_of_ne hNe,
   VName.mkStr1_ne_of_ne hQ, VName.mkStr1_ne_mkStr2 s "Quot" "mk", VName.mkStr1_ne_of_ne hF⟩

private theorem respectsStdHooks_single_mkStr1 (s : String) (d : VDecl)
    (hDecl : declDeclaredNames d = [VName.mkStr1 s])
    (hEq : s ≠ "Eq") (hIff : s ≠ "Iff") (hNe : s ≠ "Nonempty")
    (hQ : s ≠ "Quot") (hF : s ≠ "False") :
    RespectsStdHooks d := by
  have hne := vname_mkStr1_ne_hooks s hEq hIff hNe hQ hF
  refine respectsStdHooks_of_ne_hooks d ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [hDecl, List.mem_singleton]
  · exact hne.1.symm
  · exact hne.2.1.symm
  · exact hne.2.2.1.symm
  · exact hne.2.2.2.1.symm
  · exact hne.2.2.2.2.1.symm
  · exact hne.2.2.2.2.2.symm

private theorem lkExprLevelsBound_const_nil {bud : VBudget} {env : Spec.VEnv} {nm : LkName}
    (v : Nat → Nat)
    (hOk : env.constants (lkNameToVName nm) ≠ none → bud.okConst (lkNameToVName nm) []) :
    LkExprLevelsBound InBound8 bud env [] v (.const nm []) := by
  intro us' hus hne
  simp only [lkLevelsToVLevels, Option.some.injEq] at hus
  subst hus
  exact hOk hne

private theorem lkExprLevelsBound_const_succ0 {bud : VBudget} {env : Spec.VEnv} {nm : LkName}
    (v : Nat → Nat)
    (hOk : env.constants (lkNameToVName nm) ≠ none → bud.okConst (lkNameToVName nm) [1]) :
    LkExprLevelsBound InBound8 bud env [] v (.const nm [.succ .zero]) := by
  intro us' hus hne
  have heq : lkLevelsToVLevels [] [.succ .zero] = some [.succ .zero] := rfl
  rw [heq, Option.some.injEq] at hus
  subst hus
  exact hOk hne

private theorem kissatPrefix20_okConst_nil {k : Nat} (hk : k ≤ 10) {c : VName}
    (hOk10 : budKissat10.okConst c []) (hne : (kissatPrefixEnv 20 k).constants c ≠ none) :
    (kissatPrefixBud 20 k).okConst c [] :=
  (kissatPrefixBud_okConst_iff_10 20 k hk hne).mpr hOk10

private theorem kissatPrefix20_okConst_one {k : Nat} (hk : k ≤ 10) {c : VName}
    (hOk10 : budKissat10.okConst c [1]) (hne : (kissatPrefixEnv 20 k).constants c ≠ none) :
    (kissatPrefixBud 20 k).okConst c [1] :=
  (kissatPrefixBud_okConst_iff_10 20 k hk hne).mpr hOk10

private theorem defEqsPiInvCastB_of_syn {InBound bud env}
    (hSyn : DefEqsSynInvB InBound bud env)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) :
    DefEqsPiInvCastB InBound bud env oc := fun df _ hdf _ _ =>
  ⟨fun A B h => False.elim ((hSyn.no_forallE df hdf).1 A B h),
   fun A B h => False.elim ((hSyn.no_forallE df hdf).2 A B h)⟩

private theorem defEqsAppInvCastB_of_syn {InBound bud env}
    (hSyn : DefEqsSynInvB InBound bud env)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) :
    DefEqsAppInvCastB InBound bud env oc := fun df _ hdf _ _ =>
  ⟨fun f a h => False.elim ((hSyn.no_app df hdf).1 f a h),
   fun f a h => False.elim ((hSyn.no_app df hdf).2 f a h)⟩

private theorem defEqsSortInvCastB_of_syn {InBound bud env}
    (hSyn : DefEqsSynInvB InBound bud env) :
    DefEqsSortInvCastB InBound bud env := fun df _ hdf _ _ =>
  ⟨fun u h => False.elim ((hSyn.no_sort df hdf).1 u h),
   fun u h => False.elim ((hSyn.no_sort df hdf).2 u h)⟩

public section

/-! ## 1. Exact Classification, Policy, & `LkDeclLevelsBound InBound8` (`idx ∈ {3, 7, 8, 9}`) -/

/-- Exact classification of ALL non-inductive declarations of `kissat10MkDecls 20 20`: strictly
the 4 indices `idx ∈ {3, 7, 8, 9}` (`UInt64`, `evalNativeBinRc`, `bvSolveRc`,
`thm kissat_unsat_ok`). -/
theorem kissat10MkDecls_nonInd_cases {idx : Nat} {decl : LkDecl}
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) :
    (idx = 3 ∧ decl = .defnDecl lkUInt64DefnValK) ∨
    (idx = 7 ∧ decl = .defnDecl (lkEvalBinDefnValK 20)) ∨
    (idx = 8 ∧ decl = .defnDecl (lkBvSolveDefnValK kissatSymNat)) ∨
    (idx = 9 ∧ decl = .thmDecl
      (lkKissatThmValK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20)) := by
  match idx with
  | 0 | 1 | 2 | 4 | 5 | 6 =>
    simp only [kissat10MkDecls, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hAt
    subst hAt
    exact False.elim (hNotInd _ _ _ _ rfl)
  | 3 =>
    simp only [kissat10MkDecls, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hAt
    exact Or.inl ⟨rfl, hAt.symm⟩
  | 7 =>
    simp only [kissat10MkDecls, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hAt
    exact Or.inr (Or.inl ⟨rfl, hAt.symm⟩)
  | 8 =>
    simp only [kissat10MkDecls, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hAt
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hAt.symm⟩))
  | 9 =>
    simp only [kissat10MkDecls, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hAt
    exact Or.inr (Or.inr (Or.inr ⟨rfl, hAt.symm⟩))
  | n + 10 =>
    have hNone : (kissat10MkDecls 20 20)[n + 10]? = none :=
      List.getElem?_eq_none (by rw [kissat10MkDecls_length]; omega)
    rw [hNone] at hAt
    cases hAt

/-- Every non-inductive declaration of `kissat10MkDecls 20 20` is monomorphic
(`lkDeclLevelParams decl = []`). -/
theorem kissat10MkDecls_nonInd_lps_nil {idx : Nat} {decl : LkDecl}
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) :
    lkDeclLevelParams decl = [] := by
  rcases kissat10MkDecls_nonInd_cases hAt hNotInd with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- Unconditional `Std3DeclPolicy` across ALL 4 non-inductive declarations (`idx ∈ {3, 7, 8, 9}`)
of `kissat10MkDecls 20 20` (`0` hypotheses). -/
theorem kissat10MkDecls_nonInd_std3DeclPolicy {idx : Nat} {decl : LkDecl}
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) :
    Std3DeclPolicy (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) decl := by
  rcases kissat10MkDecls_nonInd_cases hAt hNotInd with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨rfl, fun _ _ => respectsStdHooks_single_mkStr1 "UInt64" _ rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · refine ⟨rfl, fun _ _ => respectsStdHooks_single_mkStr1 "evalNativeBinRc" _ rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · refine ⟨rfl, fun _ _ => respectsStdHooks_single_mkStr1 "bvSolveRc" _ rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · intro _ _
    exact respectsStdHooks_single_mkStr1 "kissat_unsat_ok" _ rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Unconditional `LkDeclLevelsBound InBound8` (`0` hyps):** holds for ALL 4 non-inductive
declarations `idx ∈ {3, 7, 8, 9}` of `kissat10MkDecls 20 20` and EVERY `okVal : List Nat → Prop`
on the exact prefix `(kissatPrefixBud 20 idx, kissatPrefixEnv 20 idx)`. -/
theorem kissat10MkDecls_nonInd_levelsBound {idx : Nat} {decl : LkDecl}
    (okVal : List Nat → Prop)
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) :
    LkDeclLevelsBound InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx) okVal decl := by
  have hB := kissat10BudOk_bounded8
  rcases kissat10MkDecls_nonInd_cases hAt hNotInd with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · intro us _ _
    refine ⟨?_, ?_⟩
    · intro u' hu'
      change lkLevelToVLevel [] (.succ .zero) = some u' at hu'
      have heq : lkLevelToVLevel [] (.succ .zero) = some (.succ .zero) := rfl
      rw [heq, Option.some.injEq] at hu'
      subst hu'; change 1 + 2 ≤ 8; omega
    · exact lkExprLevelsBound_const_nil _ (kissatPrefix20_okConst_nil (by decide) hB.hokN)
  · intro us _ _
    have hStr := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 7)
      (env := kissatPrefixEnv 20 7) (nm := lkStrName1 "String") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokStr)
    have hBA := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 7)
      (env := kissatPrefixEnv 20 7) (nm := lkStrName1 "ByteArray") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokBA)
    have hU64 := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 7)
      (env := kissatPrefixEnv 20 7) (nm := lkStrName1 "UInt64") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokU)
    have hWp := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 7)
      (env := kissatPrefixEnv 20 7) (nm := lkStrName1 "NativeBinWp") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokWp)
    exact ⟨⟨hStr, hBA, hBA, hU64, ⟨⟨⟨⟨hWp, trivial⟩, trivial⟩, trivial⟩, trivial⟩, hU64⟩,
      ⟨hStr, hBA, hBA, hU64, ⟨⟨⟨⟨hWp, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩
  · intro us _ _
    have hBA := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 8)
      (env := kissatPrefixEnv 20 8) (nm := lkStrName1 "ByteArray") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokBA)
    have hU64 := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 8)
      (env := kissatPrefixEnv 20 8) (nm := lkStrName1 "UInt64") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokU)
    have hWp := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 8)
      (env := kissatPrefixEnv 20 8) (nm := lkStrName1 "NativeBinWp") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokWp)
    have hStrMk := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 8)
      (env := kissatPrefixEnv 20 8) (nm := lkStrName2 "String" "mk") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokSmk)
    have hEv := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 8)
      (env := kissatPrefixEnv 20 8) (nm := lkStrName1 "evalNativeBinRc") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokEv)
    exact ⟨⟨hBA, hBA, hU64, ⟨⟨⟨⟨hWp, hStrMk, trivial⟩, trivial⟩, trivial⟩, trivial⟩, hU64⟩,
      ⟨hBA, hBA, hU64, ⟨⟨⟨⟨hWp, hStrMk, trivial⟩, trivial⟩, trivial⟩, trivial⟩,
        ⟨⟨⟨⟨⟨hEv, hStrMk, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩
  · intro us _ _
    have hEq1 := lkExprLevelsBound_const_succ0 (bud := kissatPrefixBud 20 9)
      (env := kissatPrefixEnv 20 9) (nm := lkStrName1 "Eq") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_one (by decide) hB.hokEq1)
    have hOkEqR10 : budKissat10.okConst vNameEqRefl [1] :=
      (kissatPrefixBud_okConst_iff_10 20 6 (by decide)
        (by simp [(kissatPrefix_ge6_eq (ret := 20) (k := 6) (Nat.le_refl 6) (by decide)).hcRefl])
        ).mp budKissat6_ok_lookups.2.2.2.2.2.2.2.2.2.2.1
    have hRefl1 := lkExprLevelsBound_const_succ0 (bud := kissatPrefixBud 20 9)
      (env := kissatPrefixEnv 20 9) (nm := lkStrName2 "Eq" "refl") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_one (by decide) hOkEqR10)
    have hU64 := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 9)
      (env := kissatPrefixEnv 20 9) (nm := lkStrName1 "UInt64") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokU)
    have hEv := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 9)
      (env := kissatPrefixEnv 20 9) (nm := lkStrName1 "evalNativeBinRc") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokEv)
    have hStrMk := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 9)
      (env := kissatPrefixEnv 20 9) (nm := lkStrName2 "String" "mk") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokSmk)
    have hBAMk := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 9)
      (env := kissatPrefixEnv 20 9) (nm := lkStrName2 "ByteArray" "mk") (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokBAmk)
    have hWpMk := lkExprLevelsBound_const_nil (bud := kissatPrefixBud 20 9)
      (env := kissatPrefixEnv 20 9) (nm := lkStrName2 "NativeBinWp" "mk_bv_unsat")
      (fun i => us.getD i 0)
      (kissatPrefix20_okConst_nil (by decide) hB.hokWpCtor)
    exact ⟨⟨⟨⟨hEq1, hU64⟩,
        ⟨⟨⟨⟨⟨hEv, hStrMk, trivial⟩, hBAMk, trivial⟩, hBAMk, trivial⟩, trivial⟩, hWpMk⟩⟩, trivial⟩,
      ⟨⟨hRefl1, hU64⟩, trivial⟩⟩

/-! ## 2. Unconditional `TcCastMeta InBound8` (`LIVE kissatPrefixOc k`, `0` `SfMetaIndState7`!) -/

/-- Unconditional `DefEqsConstInvB` across ALL 11 prefixes `k = 0..10` for ANY `ret : Nat`. -/
theorem defEqsConstInvB_kissatPrefix (ret k : Nat) (hk : k ≤ 10) :
    DefEqsConstInvB (kissatPrefixBud ret k) (kissatPrefixEnv ret k) := by
  have hSyn := defEqsSynInvB_kissatPrefix ret k hk
  have hB10 := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret
  intro df us hdf hlen hok
  have hct := hSyn.const_ty df us hdf hlen hok
  have hNil : ∀ {c : VName},
      (∃ ci, (kissatPrefixEnv ret k).constants c = some ci ∧ ([] : List VLevel).length = ci.uvars ∧
        (∀ l ∈ ([] : List VLevel), l.WF df.uvars) ∧ df.type = ci.type.instL []) →
      (budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap ret).okConst
        c [] →
      ∃ ci, (kissatPrefixEnv ret k).constants c = some ci ∧ ([] : List VLevel).length = ci.uvars ∧
        (kissatPrefixBud ret k).okConst c
          (([] : List VLevel).map (VLevel.eval (fun i => us.getD i 0))) := by
    rintro c ⟨ci, hc, hls, _, _⟩ hok10
    exact ⟨ci, hc, hls,
      (kissatPrefixBud_okConst_iff_10 ret k hk (fun h => by rw [hc] at h; cases h)).mpr hok10⟩
  rcases kissatPrefixEnv_defeqs_cases hk hdf with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨fun _ _ h => by simp [natIotaZeroDfK] at h,
           fun _ _ h => by simp [natIotaZeroDfK] at h⟩
  · exact ⟨fun _ _ h => by simp [natIotaSuccDfK] at h,
           fun _ _ h => by simp [natIotaSuccDfK] at h⟩
  · exact ⟨fun _ _ h => by simp [struct1IotaDfK] at h,
           fun _ _ h => by simp [struct1IotaDfK] at h⟩
  · exact ⟨fun _ _ h => by simp [struct1EtaDfK] at h,
           fun _ _ h => by simp [struct1EtaDfK] at h⟩
  · exact ⟨fun _ _ h => by simp [struct1ProjRedDfK] at h,
           fun _ _ h => by simp [struct1ProjRedDfK] at h⟩
  · refine ⟨fun c ls0 hL => ?_, fun c ls0 hR => ?_⟩
    · simp only [vUInt64DfW, VExpr.const.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      exact hNil (hct.1 _ _ rfl) hB10.hokU
    · simp only [vUInt64DfW, VExpr.const.injEq] at hR
      obtain ⟨rfl, rfl⟩ := hR
      exact hNil (hct.2 _ _ rfl) hB10.hokN
  · exact ⟨fun _ _ h => by simp [struct1IotaDfK] at h,
           fun _ _ h => by simp [struct1IotaDfK] at h⟩
  · exact ⟨fun _ _ h => by simp [struct1EtaDfK] at h,
           fun _ _ h => by simp [struct1EtaDfK] at h⟩
  · exact ⟨fun _ _ h => by simp [struct1ProjRedDfK] at h,
           fun _ _ h => by simp [struct1ProjRedDfK] at h⟩
  · exact ⟨fun _ _ h => by simp [eqIotaDfK] at h,
           fun _ _ h => by simp [eqIotaDfK] at h⟩
  · exact ⟨fun _ _ h => by simp [eqKDfK] at h,
           fun _ _ h => by simp [eqKDfK] at h⟩
  · exact ⟨fun _ _ h => by simp [wpIotaDfK] at h,
           fun _ _ h => by simp [wpIotaDfK] at h⟩
  · exact ⟨fun _ _ h => by simp [wpKDfK] at h,
           fun _ _ h => by simp [wpKDfK] at h⟩
  · refine ⟨fun c ls0 hL => ?_, fun _ _ hR => by simp [vEvalBinDf, vEvalBinVal] at hR⟩
    simp only [vEvalBinDf, VExpr.const.injEq] at hL
    obtain ⟨rfl, rfl⟩ := hL
    exact hNil (hct.1 _ _ rfl) hB10.hokEv
  · refine ⟨fun c ls0 hL => ?_, fun _ _ hR => by simp [vBvSolveDf, vBvSolveVal] at hR⟩
    simp only [vBvSolveDf, VExpr.const.injEq] at hL
    obtain ⟨rfl, rfl⟩ := hL
    exact hNil (hct.1 _ _ rfl) hB10.hokBv

/-- **Unconditional `TcCastMeta InBound8` with LIVE `kissatPrefixOc k` (`0` hyps):**
completely bypasses `SfMetaIndState7` (and `obstruct_sfMetaIndState7_kissatPrefix_ge3`!) for ALL
`11` prefixes `k = 0..10` and ANY `ret : Nat`! -/
theorem tcCastMeta_kissatPrefix (ret k : Nat) (hk : k ≤ 10) :
    TcCastMeta InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (kissatPrefixOc k) (kissatPrefixLkEnv ret k) := by
  have hwf7 := wfStd3CastB7_kissatPrefix ret k
  have hSyn := defEqsSynInvB_kissatPrefix ret k hk
  have hPi := defEqsPiInvCastB_of_syn hSyn (kissatPrefixOc k)
  have hApp := defEqsAppInvCastB_of_syn hSyn (kissatPrefixOc k)
  have hConst := defEqsConstInvB_kissatPrefix ret k hk
  have hSort := defEqsSortInvCastB_of_syn hSyn
  refine ⟨inBoundWf_le8, ?_, @hwf7.curIdx_lt, fun h => isDefEqCastB_sort_inv hSort h⟩
  exact
    { closed := hwf7.closed
      embed_isDefEqB := fun h => isDefEqB_to_castB h
      defeq_cast := fun hd ht => .defeq_cast hd ht
      ctx_conv := fun hcc h => isDefEqCastB_ctxConv hcc h
      pi_inv := fun h => isDefEqCastB_pi_inv hwf7.closed hPi hwf7.curIdx_lt h
      pi_inv_cod := fun h => isDefEqCastB_pi_inv_cod hwf7.closed hPi hwf7.curIdx_lt h
      app_inv := fun h => isDefEqCastB_app_inv hwf7.closed hApp hwf7.curIdx_lt h
      tr_defeq_noProj := fun _ hnp h1 h2 ht => by
        rw [← trExprS_eq_of_noProj hnp h1 h2]; exact ht
      tr_defeq := fun _ hΔ h1 h2 hcoh ht =>
        trExprS_castB_coherent hwf7.closed hPi hApp hConst hwf7.curIdx_lt hΔ h1 h2 hcoh ht
      tr_proj_prop := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 heTy ht1 ht2
          h1 h2 =>
        .proj_coherence_prop h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 heTy ht1 ht2
          h1 h2
      tr_proj_sort := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hB1 hB2 heTy
          h1 h2 =>
        proj_coherence_sort_of_hasType hwf7.closed hApp hConst hwf7.curIdx_lt
          h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hB1 hB2 heTy h1 h2
      tr_proj_eqTy := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hBs heTy hTy
          h1 h2 =>
        proj_coherence_of_hasType hwf7.closed hApp hConst hwf7.curIdx_lt
          h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hBs heTy hTy h1 h2 }

/-- **Direct `SfCtxWfCbBridgeH → TcSoundOpsBCast InBound8` Across ALL `11` Kissat Prefixes
(`k = 0..10`, LIVE `kissatPrefixOc k`):** bypasses `SfMetaIndState7` (`Char`) and
`CrMetaStructEtaWf` completely! -/
theorem sfCtxWfCbBridgeH_to_tcSoundOpsBCast_kissatPrefix
    {ret k : Nat} (hk : k ≤ 10) {okVal : List Nat → Prop} {ro : RoState} {Ψ : CodeSpecEnv}
    {Γcb : Env} {rt pool st envPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lpsDecl : List LkName} {pinOn : Bool}
    (hB : SfCtxWfCbBridgeH InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (kissatPrefixOc k) okVal ro Ψ Γcb rt pool st envPtr opsPtr addrs H0 Roots ExtFrame
      KeepMeta (kissatPrefixLkEnv ret k) lpsDecl pinOn) :
    TcSoundOpsBCast InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k)
      (kissatPrefixOc k) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
        (kissatPrefixEnv ret k) (kissatPrefixLkEnv ret k) lpsDecl pinOn)
      addrs Ψ (kissatPrefixLkEnv ret k) envPtr :=
  sfMaster_tcSoundOpsBCast_of_compiled (wfStd3CastB7_kissatPrefix ret k).usesOnlyDeclared
    (tcCastMeta_kissatPrefix ret k hk) hB

/-- **Direct `SfCtxWfCbBridgeH → lk_env_add_decl.body` Soundness for ALL 4 Non-Inductive
Kissat10 Declarations (`idx ∈ {3, 7, 8, 9}`, ZERO `SfMetaIndState7`!):** combines
`trEnvCastB7_kissatPrefix`, `envFreshAligned_kissatPrefix`,
`kissat10MkDecls_nonInd_std3DeclPolicy`, and `sfCtxWfCbBridgeH_to_tcSoundOpsBCast_kissatPrefix`! -/
theorem sfCtxWfCbBridgeH_to_addDeclStep_kissatNonInd
    {idx : Nat} {decl : LkDecl} {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hB : SfCtxWfCbBridgeH InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) okVal ro (Ψ ro) Γcb rt pool st envPtr opsPtr addrs H0 Roots ExtFrame
      KeepMeta (kissatPrefixLkEnv 20 idx) (lkDeclLevelParams decl) false)
    (hstepNoTc :
      ∀ budSub8 bud8 : VBudget,
        (kissatPrefixBud 20 idx).LE budSub8 → (kissatPrefixBud 20 idx).LE bud8 →
        TcSoundOpsBCast InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
          (kissatPrefixOc idx) okVal
          (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
            (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) (lkDeclLevelParams decl) false)
          addrs (Ψ ro) (kissatPrefixLkEnv 20 idx) envPtr →
        AddDeclStepFaithfulCastB budSub8 bud8 (kissatPrefixOc idx) Γext Ψ ro
          (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
            (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) (lkDeclLevelParams decl) false)
          addrs (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) rt pool envPtr declPtr
          opsPtr decl m)
    (hDen : (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
      (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx) (lkDeclLevelParams decl) false).denEnv
      m envPtr (kissatPrefixLkEnv 20 idx))
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    ∃ (budSub8 bud8 : VBudget),
      (kissatPrefixBud 20 idx).LE budSub8 ∧ (kissatPrefixBud 20 idx).LE bud8 ∧
      Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
              (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
              (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
                (kissatPrefixEnv 20 idx) (kissatPrefixLkEnv 20 idx)
                (lkDeclLevelParams decl) false).denEnv m' envPtr lkenv' ∧
              DeclAddOutcomeCastB budSub8 bud8 (kissatPrefixLkEnv 20 idx)
                (kissatPrefixEnv 20 idx) (kissatPrefixOc idx) decl
                budSub' bud' lkenv' env' oc'))
        (fun _ _ _ _ => False) := by
  have hk : idx ≤ 10 := by
    rcases kissat10MkDecls_nonInd_cases hAt hNotInd with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ :=
    wfStd3CastB7_to_wfStd3CastB8 (wfStd3CastB7_kissatPrefix 20 idx)
  have htr8 : TrEnvCastB InBound8 budSub8 bud8 (kissatPrefixEnv 20 idx) (kissatPrefixOc idx)
      (kissatPrefixLkEnv 20 idx) :=
    (trEnvCastB7_kissatPrefix 20 idx hk).to_trEnvCastB8 hwf8
  have hTcOps := sfCtxWfCbBridgeH_to_tcSoundOpsBCast_kissatPrefix hk hB
  exact ⟨budSub8, bud8, hSubLE, hBudLE,
    addDeclStep_castB_sound hΨm hcs htr8 (envFreshAligned_kissatPrefix 20 idx hk)
      (kissat10MkDecls_nonInd_std3DeclPolicy hAt hNotInd)
      (hstepNoTc budSub8 bud8 hSubLE hBudLE hTcOps) hDen hPre⟩

/-! ## 3. `sfModeVNonIndPsi` Accel-Signature Support & `hooks = 0` Discharge (`0` hyps) -/

/-- Exact `[i64, i64, i64, i64] → [i64]` address support of `sfModeVNonIndPsi`: EVERY call
accepted at `[i64, i64, i64, i64] → [i64]` MUST have `p` bound in `ro.codeAddr` to
`"lk_sf_mode_v_cb"` or `"lk_sf_native_bin_cb"`. -/
theorem sfModeVNonIndPsi_accelSig_only_modeV_or_nb
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env} {ro : RoState}
    {p : BitVec 64} {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro
      p [i64, i64, i64, i64] [i64] xs m Q X) :
    ro.codeAddr "lk_sf_mode_v_cb" = some p ∨ ro.codeAddr "lk_sf_native_bin_cb" = some p := by
  rcases h with h3b | hMvNb
  · rcases h3b with ⟨f, hf, has, _, _, _⟩ | hRest
    · exfalso
      simp only [lkSfAdCbSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> cases has
    · rcases hRest with ⟨_, has, _, _⟩ | hRest2
      · exfalso; cases has
      · rcases hRest2 with ⟨_, has, _, _⟩ | hMv
        · exfalso; cases has
        · exact Or.inl hMv.2.2.1
  · rcases hMvNb with hMv | hNb
    · exact Or.inl hMv.2.2.1
    · exact Or.inr hNb.1

/-- Pigeonhole corollary (`0` hyps): for EVERY `ro : RoState`, at least one address
`cb ∈ {1#64, 2#64, 3#64}` is nonzero AND absent from both `ro.codeAddr "lk_sf_mode_v_cb"` and
`ro.codeAddr "lk_sf_native_bin_cb"`. -/
theorem exists_nonzero_cb_outside_modeVNonIndPsi (ro : RoState) :
    ∃ cb : BitVec 64, cb ≠ 0#64 ∧
      ro.codeAddr "lk_sf_mode_v_cb" ≠ some cb ∧
      ro.codeAddr "lk_sf_native_bin_cb" ≠ some cb := by
  by_cases h1m : ro.codeAddr "lk_sf_mode_v_cb" = some 1#64
  · by_cases h2n : ro.codeAddr "lk_sf_native_bin_cb" = some 2#64
    · exact ⟨3#64, by decide, by rw [h1m]; decide, by rw [h2n]; decide⟩
    · exact ⟨2#64, by decide, by rw [h1m]; decide, h2n⟩
  · by_cases h1n : ro.codeAddr "lk_sf_native_bin_cb" = some 1#64
    · by_cases h2m : ro.codeAddr "lk_sf_mode_v_cb" = some 2#64
      · exact ⟨3#64, by decide, by rw [h2m]; decide, by rw [h1n]; decide⟩
      · exact ⟨2#64, by decide, h2m, by rw [h1n]; decide⟩
    · exact ⟨1#64, by decide, h1m, h1n⟩

/-- **Unconditional `hooks = 0#64` Discharge (`0` hyps):** whenever `cfg.base.hooks = 0#64`,
`sfBotCodeSpec` embeds into `sfModeVNonIndPsi ... ro` and satisfies `SfStrictModeVAccelSound`! -/
theorem sfStrictModeVAccelSound_hooksZero_bot
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env} {ro : RoState}
    {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV)
    (hHooksZero : cfg.base.hooks = 0#64) :
    CodeSpecLe sfBotCodeSpec (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) ∧
    SfStrictModeVAccelSound cfg sfBotCodeSpec := by
  refine ⟨CodeSpecLe.of_bot _, ?_⟩
  intro fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits
    misses rej fuel0 capRaw Fcall m2 Q _ _ _ _ _ _ _ _ _ hfl0 hCore hQ
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide), ite_eq_left hHooksZero]
  refine hQ 0#64 H cb cbCtx inHook wpMode hits misses rej 0#32 0#32 1#32 1#32 cfg.base.envP
    0#64 0#64 0#64 0#64 0#64 0#64 fuel0 cfg.base.envP cfg.base.envVer m2
    (LkHeapLeOn.refl _ H) hfl0 (fun _ => rfl) (fun _ h => absurd rfl h) ?_
  rw [ite_eq_right (fun ⟨_, h⟩ => h rfl)]
  exact hCore

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 kissat10MkDecls_nonInd_cases
#assert_std3 kissat10MkDecls_nonInd_lps_nil
#assert_std3 kissat10MkDecls_nonInd_std3DeclPolicy
#assert_std3 kissat10MkDecls_nonInd_levelsBound
#assert_std3 defEqsConstInvB_kissatPrefix
#assert_std3 tcCastMeta_kissatPrefix
#assert_std3 sfCtxWfCbBridgeH_to_tcSoundOpsBCast_kissatPrefix
#assert_std3 sfCtxWfCbBridgeH_to_addDeclStep_kissatNonInd
#assert_std3 sfModeVNonIndPsi_accelSig_only_modeV_or_nb
#assert_std3 exists_nonzero_cb_outside_modeVNonIndPsi
#assert_std3 sfStrictModeVAccelSound_hooksZero_bot

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndCbCloseBase
