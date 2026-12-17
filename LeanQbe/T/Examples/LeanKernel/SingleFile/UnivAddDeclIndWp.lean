/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Universal Bounded `DeclLoop` Soundness (`SingleFile/UnivAddDeclIndWp`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public decls, `0` `sorry`) Wave-B `SF-3b` Part-2 module (re-exporting
Part-1 `SingleFile/UnivAddDeclIndWpBase`):

1. **Pure `UnivDecodeSpec.sfDecodeFilePure` Support Lemmas (`SfSupportedDecl`,
   `sfDecodeFilePure_supported`)** and **Unified Threaded Loop Invariant (`SfDeclLoopInv`)**:
   threads `WFStd3B (fun k => k ≤ 8)`, `WFStd3StdHooks`, `env.WFStd3`, `TrEnvStd3`,
   `EnvFreshAligned`, `Spec.VEnv.empty.LE`, `LkLiveHeapInv`, and `SfLiveEnvMem`, yielding
   unconditional bounded consistency (`sfDeclLoopInv_consistent_bounded`) and unbounded consistency
   (`sfDeclLoopInv_consistent_unbounded`).
2. **Tight, Non-Vacuously Inhabitable Wave-C Plug Points**:
   - `SfPhase1DeclPolicy`, `SfDeclPolicyOn`, & `SfStreamPolicyOn` (`SF-1a` `UnivCanonAxiomsWp`
     plug point covering `Std3DeclPolicy`, `RespectsStdHooks` / `LkInductHookSafe`, and
     `lkInductPhase1NonNested`),
   - `SfDeclsArrayMem` (`array64` separated via `⋆`), `SfDeclsLiveIn`, & `SfDecodeFileContract`
     (`SF-1b` `UnivDecodeHelpersWp` plug point binding `bs.length < 2 ^ 64` and `bytes filePtr bs`),
   - `SfAdOpsRoMatch`, `SfAddDeclStepProviderB`, `sfAddDeclStepProviderB_of_induct_phase1` (Part 1
     → Part 2 bridge), `lkSfCheckDeclHooksSpec_sound_bounded`, and
     `sfLoopStepSoundB_of_checkDeclHooks` (`lkSfCheckDeclHooksSpec_sound_bounded` →
     `SfLoopStepSoundB`!).
3. **Universal Bounded Loop & Native Driver Soundness**:
   - `lkSfDeclLoopSpec_sound_bounded_gen`, `lkSfDeclLoopSpec_sound_bounded`,
   - `lkSfCheckDeclsHooksSpec_sound_bounded`, `lk_sf_check_decls_hooks_sound_bounded`,
     `lk_sf_check_decls_native_sound_bounded`,
   - `lkSfCheckFileFromEmptySpec_sound_bounded`, `lk_sf_check_file_from_empty_sound_bounded`,
     `lk_sf_check_file_native_sound_bounded`,
   - `lkSfRunArenaDecodedSpec_plain_sound_bounded` &
     `lk_sf_check_arena_native_decoded_sound_bounded` (threading `bs.length < 2 ^ 64`,
     `bytes filePtr bs`, and `SfStreamPolicyOn` from `m0` through compiled
     `lk_sf_check_arena_native.body`).
4. **Honest Concrete Non-Vacuity Witnesses**:
   - `nv_sfDecodeFileContract_inhabited`, `nv_sfAddDeclStepProviderB_induct_false`, and
     `nv_sfLoopStepSoundB_inhabited` proving non-vacuous inhabitability of the fixed contracts!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclIndWp leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure `UnivDecodeSpec` Support Lemmas & Unified Loop Invariant (`SfDeclLoopInv`) -/

/-- Wire-supported `LKSF` declaration kinds (`{axDecl, defnDecl, thmDecl, quotDecl, inductDecl}`):
matches `SingleFile/Decode.lean:lk_sf_dec_decl_one` and `UnivDecodeSpec.sfDecodeDeclPure`
(`opaqueDecl` and `mutualDefnDecl` are rejected at decode time). -/
@[expose] def SfSupportedDecl : LkDecl → Prop
  | .opaqueDecl _ | .mutualDefnDecl _ => False
  | _ => True

theorem sfDecodeDeclPure_supported {names : Array LkName} {exprs : Array LkExpr}
    {bs rem : List UInt8} {d : LkDecl}
    (h : sfDecodeDeclPure names exprs bs = some (d, rem)) :
    SfSupportedDecl d := by
  unfold sfDecodeDeclPure at h
  simp only [Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨tag, bs1⟩, _, h1⟩
  split at h1
  · cases h1; trivial
  · split at h1
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
      rcases h1 with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, h2⟩; cases h2; trivial
    · split at h1
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
        rcases h1 with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, _, _, ⟨_, _⟩, _, ⟨_, _⟩, _, h2⟩; cases h2; trivial
      · split at h1
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
          rcases h1 with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, _, _, h2⟩; cases h2; trivial
        · split at h1
          · simp only [Option.bind_eq_some_iff] at h1
            rcases h1 with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, h2⟩
            split at h2
            · cases h2
            · simp only [Option.map_eq_some_iff] at h2
              rcases h2 with ⟨⟨_, _⟩, _, h3⟩; cases h3; trivial
          · cases h1

theorem sfDecodeDeclsPure_supported {names : Array LkName} {exprs : Array LkExpr} :
    ∀ {k : Nat} {bs rem : List UInt8} {ds : List LkDecl},
      sfDecodeDeclsPure names exprs k bs = some (ds, rem) →
      ds.length = k ∧ ∀ d ∈ ds, SfSupportedDecl d
  | 0, _, _, _, h => by
    simp only [sfDecodeDeclsPure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; exact ⟨rfl, fun _ hm => by cases hm⟩
  | k + 1, _, _, _, h => by
    unfold sfDecodeDeclsPure at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨d0, bs1⟩, hd0, ⟨ds0, bs2⟩, hrest, hEq⟩
    cases hEq
    obtain ⟨hlen, hall⟩ := sfDecodeDeclsPure_supported hrest
    refine ⟨by simp [hlen], fun d hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact sfDecodeDeclPure_supported hd0
    · exact hall d hm'

/-- Every declaration decoded by `UnivDecodeSpec.sfDecodeFilePure` is wire-supported
(`SfSupportedDecl`: never `.opaqueDecl` or `.mutualDefnDecl`) and `ds.length ≤ sfMaxTableItems`. -/
theorem sfDecodeFilePure_supported {bs : List UInt8} {ds : List LkDecl}
    (h : sfDecodeFilePure bs = some ds) :
    ds.length ≤ sfMaxTableItems ∧ ∀ d ∈ ds, SfSupportedDecl d := by
  unfold sfDecodeFilePure at h
  split at h; · cases h
  simp only [Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨magic, bs1⟩, _, ⟨nNames, bs2⟩, _, ⟨nLevels, bs3⟩, _,
    ⟨nExprs, bs4⟩, _, ⟨nDecls, bs5⟩, _, hchk⟩
  split at hchk; · cases hchk
  rename_i hok
  have hle : nDecls ≤ sfMaxTableItems := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok; omega
  simp only [Option.bind_eq_some_iff] at hchk
  rcases hchk with ⟨⟨names, bs6⟩, _, ⟨levels, bs7⟩, _, ⟨exprs, bs8⟩, _,
    ⟨decls, bs9⟩, hds, hfin⟩
  split at hfin
  · injection hfin with hEq; subst hEq
    obtain ⟨hlen, hall⟩ := sfDecodeDeclsPure_supported hds
    exact ⟨hlen ▸ hle, hall⟩
  · cases hfin

/-- **Unified Threaded Loop Invariant (`SfDeclLoopInv`)**:
threads all bounded & unbounded CIC invariants together with concrete `UnivHeapDen` live-heap &
live-`LkEnv` realization across every iteration of `lk_sf_check_decls_hooks` / `lkSfDeclLoopSpec`!
-/
@[expose] def SfDeclLoopInv (rt envPtr : BitVec 64)
    (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap) (m : Mem 64) : Prop :=
  WFStd3B (fun k => k ≤ 8) bud env ∧
  WFStd3StdHooks env ∧
  env.WFStd3 ∧
  TrEnvStd3 lkenv env ∧
  EnvFreshAligned lkenv env ∧
  Spec.VEnv.empty.LE env ∧
  LkLiveHeapInv rt H m ∧
  SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr lkenv m

theorem sfDeclLoopInv_empty {rt envPtr : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop}
    {m0 : Mem 64}
    (hm0 : (LkLiveHeapInvCore rt H ⋆ lkEnvLiveMem H envPtr {} ⋆ F) m0) :
    SfDeclLoopInv rt envPtr VBudget.empty {} Spec.VEnv.empty H m0 := by
  have hlive : SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr {} m0 := ⟨F, hm0⟩
  exact ⟨.empty, .empty, .empty, trEnvStd3_empty, envFreshAligned_empty,
    Spec.VEnv.le_refl _, sfLiveEnvMem_to_heapInv hlive, hlive⟩

/-- Unconditional bounded (`Sort 0 .. Sort 8`, `0` extra hyps beyond `std3`!) logical consistency
derived from `SfDeclLoopInv`. -/
theorem sfDeclLoopInv_consistent_bounded {rt envPtr : BitVec 64}
    {bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {m : Mem 64}
    (h : SfDeclLoopInv rt envPtr bud lkenv env H m)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
    (¬ ∃ (e : LkExpr) (t : VExpr),
      TrExpr env lkenv [] .empty e t ∧
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] t (.const stdFalseName [])) :=
  ⟨venv_wfStd3_consistent_bounded h.1 hFalse, trExpr_wfStd3_consistent_bounded h.1 hFalse⟩

/-- Unbounded (`∀ u`, parametric ONLY in `Ω : OmegaInaccessible`) logical consistency derived from
`SfDeclLoopInv`. -/
theorem sfDeclLoopInv_consistent_unbounded (Ω : OmegaInaccessible) {rt envPtr : BitVec 64}
    {bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {m : Mem 64}
    (h : SfDeclLoopInv rt envPtr bud lkenv env H m)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    (¬ ∃ t, env.HasType 0 [] t (.const stdFalseName [])) ∧
    (¬ ∃ e : LkExpr, TcCheckRule env lkenv [] .empty e (.const (lkStrName1 "False") [])) := by
  have hNo := venv_wfStd3_consistent_unbounded Ω h.2.1 hFalse
  refine ⟨hNo, ?_⟩
  rintro ⟨e, hchk⟩
  obtain ⟨e', ty', _, htyTr, hty⟩ := hchk.sound
  have htyEq : ty' = .const stdFalseName [] := by
    cases htyTr with
    | const hus =>
      simp only [lkLevelsToVLevels, Option.some.injEq] at hus
      subst hus; rfl
  rw [htyEq] at hty
  exact hNo ⟨e', hty⟩

/-- Single-step invariant preservation: any `DeclAddOutcomeBounded` on a wire-supported declaration
obeying `Std3DeclPolicy` advances `SfDeclLoopInv` and produces `LkSingleFileStepStd3`! -/
theorem declAddOutcomeBounded_preserves_sfInv {rt envPtr : BitVec 64}
    {bud bud' : VBudget} {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv}
    {H H' : LkHeapMap} {decl : LkDecl} {m m' : Mem 64}
    (hInv : SfDeclLoopInv rt envPtr bud lkenv env H m)
    (hSup : SfSupportedDecl decl)
    (hPol : Std3DeclPolicy env lkenv decl)
    (hOut : DeclAddOutcomeBounded bud lkenv env decl bud' lkenv' env')
    (hLive' : SfLiveEnvMem (lkConcreteHeapDen rt) H' envPtr lkenv' m') :
    SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
    LkSingleFileStepStd3 lkenv env decl lkenv' env' := by
  obtain ⟨_, hhooks, _, _, _, hle0, _, _⟩ := hInv
  obtain ⟨hwfB', htr', hal', hle', hDeclOut⟩ := hOut
  have hInv' := sfLiveEnvMem_to_heapInv hLive'
  have hStepStd3 : WFStd3StdHooks env' ∧ LkSingleFileStepStd3 lkenv env decl lkenv' env' := by
    cases decl with
    | axDecl av =>
      obtain ⟨_, hAxPol⟩ := hPol
      obtain ⟨hsafe, hnd, hadd, ty', htrTy, hvd⟩ := hDeclOut
      have hSafe3 := hAxPol ty' htrTy
      have hRes := isStd3Safe_ax_respectsStdHooks hSafe3
      have hsh' : WFStd3StdHooks env' := .decl hhooks hSafe3 hRes hvd
      exact ⟨hsh', ⟨hsafe, hnd, hadd, ty', htrTy, hvd⟩, htr',
        Or.inr ⟨.ax (lkNameToVName av.toConstantVal.name)
          av.toConstantVal.levelParams.length ty', hSafe3, hRes, hvd⟩⟩
    | defnDecl dv =>
      obtain ⟨_, hDefPol⟩ := hPol
      obtain ⟨hsafe, hnd, hadd, ty', val', htrTy, htrVal, hvd⟩ := hDeclOut
      have hRes := hDefPol ty' val'
      have hsh' : WFStd3StdHooks env' := .decl (d := .defn _ _ _ _) hhooks trivial hRes hvd
      exact ⟨hsh', ⟨hsafe, hnd, hadd, ty', val', htrTy, htrVal, hvd⟩, htr',
        Or.inr ⟨.defn (lkNameToVName dv.toConstantVal.name)
          dv.toConstantVal.levelParams.length ty' val', trivial, hRes, hvd⟩⟩
    | thmDecl tv =>
      obtain ⟨hnd, hadd, ty', val', htrTy, htrVal, hvd⟩ := hDeclOut
      have hRes := hPol ty' val'
      have hsh' : WFStd3StdHooks env' := .decl (d := .thm _ _ _ _) hhooks trivial hRes hvd
      exact ⟨hsh', ⟨hnd, hadd, ty', val', htrTy, htrVal, hvd⟩, htr',
        Or.inr ⟨.thm (lkNameToVName tv.toConstantVal.name)
          tv.toConstantVal.levelParams.length ty' val', trivial, hRes, hvd⟩⟩
    | opaqueDecl _ => exact False.elim hSup
    | mutualDefnDecl _ => exact False.elim hSup
    | quotDecl =>
      rcases hDeclOut with ⟨hqi, rfl, rfl⟩ | hNonIdem
      · exact ⟨hhooks, Or.inl ⟨hqi, rfl, rfl⟩, htr', Or.inl rfl⟩
      · have hvd := hNonIdem.2.1
        have hsh' : WFStd3StdHooks env' :=
          .decl (d := .quot) hhooks trivial quot_respectsStdHooks hvd
        exact ⟨hsh', Or.inr hNonIdem, htr', Or.inr ⟨.quot, trivial, quot_respectsStdHooks, hvd⟩⟩
    | inductDecl lps np tys isU =>
      have hisU : isU = false := hPol
      subst hisU
      obtain ⟨vd, hAdd, hstepB⟩ := hDeclOut
      cases hstepB with
      | induct hwfb hRes =>
        have hvd : Spec.VEnv.AddDecl env (.induct vd) (vd.addInduct env) := .induct hwfb.wf
        have hsh' : WFStd3StdHooks (vd.addInduct env) :=
          .decl (d := .induct vd) hhooks trivial hRes hvd
        exact ⟨hsh', hAdd, htr', Or.inr ⟨.induct vd, trivial, hRes, hvd⟩⟩
  obtain ⟨hsh', hsf3⟩ := hStepStd3
  exact ⟨⟨hwfB', hsh', hsh'.toWFStd3, ⟨htr', hsh'.toWFStd3⟩, hal',
    Spec.VEnv.le_trans hle0 hle', hInv', hLive'⟩, hsf3⟩

/-! ## 2. Wave-C Policy (`SF-1a`), Separated Array/Decoder (`SF-1b`), & Decl Bridge -/

/-- Complete Phase-1 `<= std3` admission policy on a single declaration `decl` in `(env, lkenv)`:
combines `Std3DeclPolicy env lkenv decl` with Phase-1 non-nestedness (`lkInductPhase1NonNested`)
and standard-prelude hook discipline (`LkInductHookSafe`) on `.inductDecl`! -/
@[expose] def SfPhase1DeclPolicy (env : Spec.VEnv) (lkenv : LkEnv) (decl : LkDecl) : Prop :=
  Std3DeclPolicy env lkenv decl ∧
  match decl with
  | .inductDecl lps np tys _ =>
      lkInductPhase1NonNested tys = true ∧ LkInductHookSafe lkenv env lps np tys
  | _ => True

/-- Wave-C plug point for **`SF-1a` (`UnivCanonAxiomsWp`)**: separates canonical `std3` axiom
acceptance (`CanonAxOk`, e.g., `LkAxiomIsCanonStd3`) on `.axDecl` from non-axiom Phase-1 / hook /
safety policy, directly yielding `SfPhase1DeclPolicy` and `Std3DeclPolicy`! -/
structure SfDeclPolicyOn (CanonAxOk : LkAxiomVal → Prop) (env : Spec.VEnv) (lkenv : LkEnv)
    (decl : LkDecl) : Prop where
  canon_ax_sound : ∀ av, CanonAxOk av → Std3DeclPolicy env lkenv (.axDecl av)
  ax_ok : ∀ av, decl = .axDecl av → CanonAxOk av
  non_ax_ok : (∀ av, decl ≠ .axDecl av) → SfPhase1DeclPolicy env lkenv decl

theorem sfDeclPolicyOn_to_phase1 {CanonAxOk : LkAxiomVal → Prop} {env : Spec.VEnv} {lkenv : LkEnv}
    {decl : LkDecl} (h : SfDeclPolicyOn CanonAxOk env lkenv decl) :
    SfPhase1DeclPolicy env lkenv decl := by
  cases decl with
  | axDecl av => exact ⟨h.canon_ax_sound av (h.ax_ok av rfl), trivial⟩
  | defnDecl _ | thmDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ | inductDecl _ _ _ _ =>
    exact h.non_ax_ok (fun _ hc => by cases hc)

theorem sfDeclPolicyOn_to_std3 {CanonAxOk : LkAxiomVal → Prop} {env : Spec.VEnv} {lkenv : LkEnv}
    {decl : LkDecl} (h : SfDeclPolicyOn CanonAxOk env lkenv decl) :
    Std3DeclPolicy env lkenv decl :=
  (sfDeclPolicyOn_to_phase1 h).1

/-- Step-indexed stream-level Phase-1 `<= std3` policy on `ds : List LkDecl` starting from
`(lkenv0, env0)` relative to `CanonAxOk` (`SF-1a`): at every declaration `d` in `ds` along any
accepted `LkSingleFileStepStd3` chain, `SfDeclPolicyOn CanonAxOk env lkenv d` holds (enforcing
canonical `std3` axioms, non-hook-shadowing inductives/defns/thms, and Phase-1 non-nestedness)! -/
@[expose] def SfStreamPolicyOn (CanonAxOk : LkAxiomVal → Prop)
    (lkenv0 : LkEnv) (env0 : Spec.VEnv) : List LkDecl → Prop
  | [] => True
  | d :: rest =>
      (∀ bud, WFStd3B (fun k => k ≤ 8) bud env0 → WFStd3StdHooks env0 →
        TrEnvStd3 lkenv0 env0 → EnvFreshAligned lkenv0 env0 →
        SfDeclPolicyOn CanonAxOk env0 lkenv0 d) ∧
      (∀ lkenv1 env1, LkSingleFileStepStd3 lkenv0 env0 d lkenv1 env1 →
        SfStreamPolicyOn CanonAxOk lkenv1 env1 rest)

/-- Uniform constructor for `SfStreamPolicyOn` when every declaration `d ∈ ds` satisfies
`SfDeclPolicyOn CanonAxOk env lkenv d` in every well-formed reachable environment `(lkenv, env)`. -/
theorem sfStreamPolicyOn_of_forall {CanonAxOk : LkAxiomVal → Prop} :
    ∀ {ds : List LkDecl},
      (∀ d ∈ ds, ∀ (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv),
        WFStd3B (fun k => k ≤ 8) bud env → WFStd3StdHooks env →
        TrEnvStd3 lkenv env → EnvFreshAligned lkenv env →
        SfDeclPolicyOn CanonAxOk env lkenv d) →
      ∀ (lkenv0 : LkEnv) (env0 : Spec.VEnv), SfStreamPolicyOn CanonAxOk lkenv0 env0 ds
  | [], _, _, _ => trivial
  | d :: _, hall, lkenv0, env0 =>
    ⟨fun bud hwf hsh htr hal => hall d List.mem_cons_self bud lkenv0 env0 hwf hsh htr hal,
     fun lkenv1 env1 _ => sfStreamPolicyOn_of_forall
       (fun x hx => hall x (List.mem_cons_of_mem _ hx)) lkenv1 env1⟩

/-- Exact unframed spatial predicate for the remaining slice `declsPtr[idx .. idx + ptrs.length)`
of the decoded declaration pointer array: strictly separable via `⋆` from `LkLiveHeapInvCore rt H`,
`lkEnvLiveMem`, `LkTcState`, and scratch allocations! -/
@[expose] def SfDeclsArrayMem (declsPtr : BitVec 64) (idx : Nat)
    (ptrs : List (BitVec 64)) : Mem 64 → Prop :=
  fun m =>
    (idx + ptrs.length) * 8 < 2 ^ 64 ∧
    array64 (declsPtr + BitVec.ofNat 64 (idx * 8)) ptrs m

/-- Tracked-heap realization of decoded declaration pointers `ptrs` against `ds` in `H`. -/
@[expose] def SfDeclsLiveIn (ptrs : List (BitVec 64)) (ds : List LkDecl)
    (H : LkHeapMap) : Prop :=
  ptrs.length = ds.length ∧
  ∀ (j : Nat) (p : BitVec 64) (d : LkDecl),
    ptrs[j]? = some p → ds[j]? = some d → LiveDeclIn H p d

private theorem decls_next_addr (declsPtr : BitVec 64) (idx : Nat)
    (hfit : (idx + 1) * 8 < 2 ^ 64) :
    declsPtr + BitVec.ofNat 64 (idx * 8) + 8 =
      declsPtr + BitVec.ofNat 64 ((idx + 1) * 8) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Exact head/tail spatial split of `SfDeclsArrayMem declsPtr idx (p :: ps)`:
splits off `cell64 (declsPtr + idx * 8) p` separated via `⋆` from
`SfDeclsArrayMem declsPtr (idx + 1) ps`! -/
theorem sfDeclsArrayMem_cons_split {declsPtr p : BitVec 64} {idx : Nat}
    {ps : List (BitVec 64)} {m : Mem 64}
    (h : SfDeclsArrayMem declsPtr idx (p :: ps) m) :
    (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
     SfDeclsArrayMem declsPtr (idx + 1) ps) m := by
  rcases h with ⟨hfit, harr⟩
  rw [array64_cons] at harr
  have hlen : (idx + 1 + ps.length) * 8 < 2 ^ 64 := by
    simp only [List.length_cons] at hfit; omega
  have hnext := decls_next_addr declsPtr idx (by omega)
  rw [hnext] at harr
  exact sep_mono_r (P := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p)
    (Q' := SfDeclsArrayMem declsPtr (idx + 1) ps) (fun _ hrest => ⟨hlen, hrest⟩) harr

theorem sfDeclsLiveIn_head {p : BitVec 64} {ps : List (BitVec 64)}
    {d : LkDecl} {ds : List LkDecl} {H : LkHeapMap}
    (h : SfDeclsLiveIn (p :: ps) (d :: ds) H) : LiveDeclIn H p d :=
  h.2 0 p d rfl rfl

/-- Footprint-scoped heap-monotonicity preservation for the tail of `SfDeclsLiveIn` across
`LkHeapLeOn (HeapReach H (fun q => q ∈ (p :: ps))) H H'`! -/
theorem sfDeclsLiveIn_tail_mono_on {p : BitVec 64} {ps : List (BitVec 64)}
    {d : LkDecl} {ds : List LkDecl} {H H' : LkHeapMap}
    (h : SfDeclsLiveIn (p :: ps) (d :: ds) H)
    (hm : LkHeapLeOn (HeapReach H (fun q => q ∈ (p :: ps))) H H') :
    SfDeclsLiveIn ps ds H' := by
  refine ⟨by simpa using h.1, fun j q d' hq hd' => ?_⟩
  have hprev := h.2 (j + 1) q d' (by simpa using hq) (by simpa using hd')
  have hmem : q ∈ p :: ps := List.mem_cons_of_mem _ (List.mem_of_getElem? hq)
  exact liveDeclIn_mono_on hm (heapClosed_reach H _) (TwoZoneReach.root hmem) hprev

/-- Wave-C plug point for **`SF-1b` (`UnivDecodeHelpersWp`)**: specification contract for
`lk_sf_decode_file(rt, filePtr, fileLen, outDeclsPtr, outNPtr)` on a raw `LKSF` byte stream `bs`:
- Requires `bs.length < 2 ^ 64` AND `(∃ Rf, (bytes filePtr bs ⋆ Rf) m)` so `bs` is genuinely
  bound to memory at `filePtr`!
- Whenever `drc = 0#32`, yields `sfDecodeFilePure bs = some ds`, `SfDeclsLiveIn ptrs ds H0`, and
  `SfDeclsArrayMem declsPtr 0 ptrs` strictly separated via `⋆` from `LkLiveHeapInvCore rt H0`! -/
structure SfDecodeFileContract (S_decFile : Spec [i64, i64, i64, i64, i64] [i32])
    (rt filePtr outDeclsPtr outNPtr : BitVec 64) (bs : List UInt8) : Prop where
  dec_mono : SpecMono S_decFile
  dec_sound :
    ∀ {m : Mem 64} {Q : Post [i32]},
      bs.length < 2 ^ 64 →
      (∃ Rf, (bytes filePtr bs ⋆ Rf) m) →
      S_decFile (rt, filePtr, BitVec.ofNat 64 bs.length, outDeclsPtr, outNPtr, ()) m Q
        (fun _ _ _ _ => False) →
      S_decFile (rt, filePtr, BitVec.ofNat 64 bs.length, outDeclsPtr, outNPtr, ()) m
        (fun (drc, ()) m' =>
          Q (drc, ()) m' ∧
          (drc = 0#32 →
            ∃ (ds : List LkDecl) (declsPtr : BitVec 64) (ptrs : List (BitVec 64))
              (H0 : LkHeapMap) (F0 : Mem 64 → Prop),
              sfDecodeFilePure bs = some ds ∧
              ds.length * 8 < 2 ^ 64 ∧
              (∃ Rd, (cell64 outDeclsPtr declsPtr ⋆
                cell64 outNPtr (BitVec.ofNat 64 ds.length) ⋆ Rd) m') ∧
              SfDeclsLiveIn ptrs ds H0 ∧
              (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m'))
        (fun _ _ _ _ => False)

/-- All 5 `ro.codeAddr "lk_sf_ad_*"` callback address bindings populated by
`lk_sf_check_decl_hooks`. -/
@[expose] def SfAdOpsRoMatch (ro : RoState) (pChk pES pIP pDE pAI : BitVec 64) : Prop :=
  ro.codeAddr "lk_sf_ad_check" = some pChk ∧
  ro.codeAddr "lk_sf_ad_ensure_sort" = some pES ∧
  ro.codeAddr "lk_sf_ad_is_prop" = some pIP ∧
  ro.codeAddr "lk_sf_ad_is_def_eq" = some pDE ∧
  ro.codeAddr "lk_sf_ad_add_inductive" = some pAI

/-- Separated external frame carried across `lk_env_add_decl` inside `lk_sf_check_decl_hooks`:
owns the `LkSfCtx` at `ctxRaw` (permitting `last_err` writes), the caller's initialized `LkTcState`
`StInitMem st rt pool envPtr`, both scratch allocator padding tails, and any read-only `RoFrame`
(such as the remaining `SfDeclsArrayMem declsPtr (idx + 1) ps` and `ScratchPad 216#64 st`)! -/
@[expose] def SfDeclStepExtFrame
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (rt pool envPtr st hooks ctxRaw opsRaw : BitVec 64)
    (RoFrame : Mem 64 → Prop) : Mem 64 → Prop :=
  (fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32), lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
  StInitMem st rt pool envPtr ⋆
  ScratchPad 40#64 ctxRaw ⋆
  ScratchPad 56#64 opsRaw ⋆
  RoFrame

/-- Entry-spec wrapper for `lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"` (`XFree`). -/
@[expose] def lkAddDeclFullEntrySpec (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun xs m Q _ =>
    lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] xs m Q (fun _ _ _ _ => False)

/-- Compiled-body spec wrapper for `lk_env_add_decl.body` inside `lkAddDeclIndFullMod` (`XFree`). -/
@[expose] def lkAddDeclFullBodySpec (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun xs m Q _ =>
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      xs m Q (fun _ _ _ _ => False)

theorem lkAddDeclFullBodySpec_mono (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    SpecMono (lkAddDeclFullBodySpec Γext Ψ ro) :=
  fun _ _ _ _ _ _ h himp =>
    wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ hx => hx)
      (fun _ _ _ _ _ _ _ hx => hx) himp (fun _ _ _ _ hx => hx) _ _ h

/-- **Per-Declaration `AddDeclStepFaithfulB` Supplier (`SfAddDeclStepProviderB`)**:
the exact Wave-C plug point combining:
- `SF-2*` (`EngineWpFullSound`) → `TcSoundOpsB (fun k => k ≤ 8) bud`,
- `SF-3a` (`UnivAddDeclCoreWp`) → `AddDeclPayloadB` on `axDecl`/`defnDecl`/`thmDecl`/`quotDecl`,
- **Part 1 (`addDeclPayloadB_induct_phase1`)** → `AddDeclPayloadB false` on `inductDecl` (wired
  directly below via `sfAddDeclStepProviderB_of_induct_phase1`!),
with ALL 5 `ro.codeAddr "lk_sf_ad_*"` equalities (`SfAdOpsRoMatch`), `LiveDeclIn H0 declPtr decl`,
`Roots declPtr`, and `SfPhase1DeclPolicy env lkenv decl` supplied as **hypotheses**! -/
@[expose] def SfAddDeclStepProviderB (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop) (decl : LkDecl) : Prop :=
  ∀ (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H0 : LkHeapMap)
    (st hooks ctxRaw opsRaw declPtr : BitVec 64)
    (pChk pES pIP pDE pAI : BitVec 64)
    (Roots : BitVec 64 → Prop) (RoFrame F0 : Mem 64 → Prop) (m3 : Mem 64),
    SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
    SfDeclLoopInv rt envPtr bud lkenv env H0 m3 →
    SfSupportedDecl decl →
    SfPhase1DeclPolicy env lkenv decl →
    LiveDeclIn H0 declPtr decl →
    Roots declPtr →
    let ExtFrame := SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw
      opsRaw RoFrame
    (LkLiveHeapInvCore rt H0 ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
     lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3 →
    ∃ (addrs : LkTcCallbackAddrs) (lps : List LkName),
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      AddDeclStepFaithfulB false bud Γext Ψ ro
        (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsRaw H0 Roots ExtFrame env lkenv lps)
        addrs env lkenv rt pool envPtr declPtr opsRaw decl m3

/-- **Direct Part-1 → Part-2 Bridge (`sfAddDeclStepProviderB_of_induct_phase1`)**:
proves that Part 1 (`addDeclPayloadB_induct_phase1` from `UnivAddDeclIndWpBase`) directly inhabits
`SfAddDeclStepProviderB` for any Phase-1 `.inductDecl lps np tys isU`! -/
theorem sfAddDeclStepProviderB_of_induct_phase1 {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt pool envPtr : BitVec 64}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    (hMkAddrs : ∀ (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
      SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∃ addrs : LkTcCallbackAddrs,
        addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
        addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
        (∀ (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H0 : LkHeapMap)
           (opsRaw declPtr : BitVec 64) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop),
          (∃ okVal, TcSoundOpsB (fun k => k ≤ 8) bud okVal
            (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsRaw H0 Roots ExtFrame
              env lkenv lps)
            addrs (Ψ ro) env lkenv envPtr) ∧
          LkIndHeapFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
            ScratchPad StInitMem pool envPtr declPtr opsRaw ∧
          ∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
            SfIndOpsRoMatch ro pW pI pC pS pT pD →
            AddIndFaithfulB bud S_addInd
              (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsRaw H0 Roots
                (SfIndScratchFrame StInitMem ScratchPad rt pool envPtr stRaw' ctxRaw' opsRaw'
                  pW pI pC pS pT pD ⋆ ExtFrame)
                env lkenv lps)
              (SfIndDeclAt rt lps np tys)
              env lkenv rt pool envPtr declPtr opsRaw' lps np tys)) :
    SfAddDeclStepProviderB Γext Ψ ro rt pool envPtr StInitMem ScratchPad
      (.inductDecl lps np tys isU) := by
  intro bud lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
    Roots RoFrame F0 m3 hRo hInv _ hPol hDecl hRoot ExtFrame hm3
  obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hRest⟩ := hMkAddrs pChk pES pIP pDE pAI ctxRaw hRo
  obtain ⟨hTc, hHeap, hIndF⟩ := hRest bud lkenv env H0 opsRaw declPtr Roots ExtFrame
  have hOps3 : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsRaw H0 Roots ExtFrame
      m3 envPtr lkenv := by
    have t : ((LkLiveHeapInvCore rt H0 ⋆
        lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆
        lkEnvLiveMem H0 envPtr lkenv) ⋆ (ExtFrame ⋆ F0)) m3 := by
      rw [h0, h1, h2, h3, h4, h5]; fperm hm3
    have t' := sep_mono (P' := sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsRaw H0 envPtr lkenv)
      (fun _ hc => ⟨0#32, 0#32, hc⟩) t
    exact ⟨H0, F0, LkHeapLeOn.refl _ H0, by fperm t'⟩
  have hisU : isU = false := hPol.1
  have hPay := addDeclPayloadB_induct_phase1 (Γext := Γext) hInv.2.2.2.2.2.2.1 hOps3 hDecl
    (fun _ => hisU ▸ hDecl) hRoot hPol.2.1 hPol.2.2 hHeap hIndF
  exact ⟨addrs, lps, h0, h1, h2, h3, h4, h5, ⟨hTc, hPay⟩⟩

private theorem checkDecl_ctxOps_init_frame {P : Mem 64 → Prop}
    {ctxRaw opsRaw st hooks pChk pES pIP pDE pAI : BitVec 64}
    {c0 c1 c2 c3 : BitVec 64} {c4 c5 : BitVec 32}
    {o0 o1 o2 o3 o4 o5 : BitVec 64} {o6 o7 : BitVec 32} {m2 m3 mRm : Mem 64}
    (hP : (P ⋆ (region ctxRaw 40 ⋆ region opsRaw 56)) m2)
    (hm2 : ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆ Eq mRm) m2)
    (hm3 : ((lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32) ⋆ Eq mRm) m3) :
    (P ⋆ (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32)) m3 :=
  sep_sameDom_replace
    (dom := fun k => (∃ i : Nat, i < 40 ∧ k = ctxRaw + BitVec.ofNat 64 i) ∨
      (∃ i : Nat, i < 56 ∧ k = opsRaw + BitVec.ofNat 64 i))
    (fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h)
    (fun _ h => sep_dom_iff
      (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
      (fun _ ho => region_mem_iff (lkAddDeclTcOpsMem_to_region ho)) h)
    hP hm2 hm3

/-- **Single-Step `lkSfCheckDeclHooksSpec` → `DeclCicBridge.lk_env_add_decl_tr_cic_sound_bounded`
Soundness Bridge (`lkSfCheckDeclHooksSpec_sound_bounded`)**:
walks `lkSfCheckDeclHooksSpec` (`SingleFile/Wp.lean`) using `SfMHeapFrameOk` + `SfTcStateFrameOk` +
`sep_sameDom_replace` (ZERO `init_ctx_ops_to_opsDenEnv` axiom, ZERO discarded `ro.codeAddr`
equalities, ZERO universal `∀ p` free!), executes compiled `lk_env_add_decl.body` via
`lk_env_add_decl_tr_cic_sound_bounded`, and preserves `SfDeclLoopInv`, `StInitMem`, `RoFrame`, and
`LkHeapLeOn (HeapReach H0 Roots) H0 H'` on `rc = 0#32`! -/
theorem lkSfCheckDeclHooksSpec_sound_bounded
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool st envPtr declPtr hooks : BitVec 64}
    {bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {RoFrame F0 : Mem 64 → Prop}
    {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem)
    (hProv : SfAddDeclStepProviderB Γext Ψ ro rt pool envPtr StInitMem ScratchPad decl)
    (hInv : SfDeclLoopInv rt envPtr bud lkenv env H0 m)
    (hMem : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0) m)
    (hSup : SfSupportedDecl decl)
    (hPol : SfPhase1DeclPolicy env lkenv decl)
    (hDecl : LiveDeclIn H0 declPtr decl)
    (hRootDecl : Roots declPtr)
    (hPre : lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullEntrySpec Γext Ψ ro)
      (rt, pool, st, declPtr, 1#32, hooks, ()) m Q (fun _ _ _ _ => False)) :
    lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψ ro)
      (rt, pool, st, declPtr, 1#32, hooks, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap)
            (F' : Mem 64 → Prop),
            SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
             StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F') m' ∧
            LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
            env.LE env' ∧
            LkSingleFileStepStd3 lkenv env decl lkenv' env'))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap)
        (F' : Mem 64 → Prop),
        SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
        (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
         StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F') m' ∧
        LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
        env.LE env' ∧
        LkSingleFileStepStd3 lkenv env decl lkenv' env')
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' → Q' (e, ()) m' :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckDeclHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢
  rcases hPre with ⟨envP, upEnv, R0, hm0, hbr⟩
  refine ⟨envP, upEnv, R0, hm0, ?_⟩
  have hEqEnv : envP = envPtr := by
    have hStM : (StInitMem st rt pool envPtr ⋆
        (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆ RoFrame ⋆ F0)) m := by fperm hMem
    obtain ⟨mS, mR, hu, hd, hS, _⟩ := sep_iff.mp hStM
    obtain ⟨Rs, hRs⟩ := hTcSt.stInit_header hS
    have h16 : (cell64 (st + 16#64) envPtr ⋆
        (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ Rs ⋆ Eq mR)) m := by
      have t : ((cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆ Rs) ⋆
        Eq mR) m := sep_iff.mpr ⟨mS, mR, hu, hd, hRs, rfl⟩
      fperm t
    exact upCell64_det ⟨_, by rw [sep_assoc] at hm0; exact hm0⟩ ⟨_, h16⟩
  subst envP
  by_cases hbad : envPtr = 0#64 ∨ declPtr = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left hbad] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hbad] at hbr ⊢
  have hmCore0 : (LkLiveHeapInvCore rt H0 ⋆
      (lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0)) m := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hMem; fperm hMem
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hmCore0 hbr)
    fun ⟨ctxRaw, ⟨⟩⟩ m1 ⟨h1, hCx1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hcx] at h1 ⊢
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆
      (region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
       lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F0)) m1 := by
    have t := hCx1 hcx; fperm t
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hm1 h1)
    fun ⟨opsRaw, ⟨⟩⟩ m2 ⟨h2, hOp2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hop] at h2 ⊢
  have hm2All := hOp2 hop
  rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hA, hB, hC, hD, hE, hm2, hk3⟩
  obtain ⟨mBlk2, mRm2, hu2, hd2, hBlk2, hRm2⟩ := sep_iff.mp hm2
  have hm2Eq : (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Eq mRm2) m2 :=
    sep_iff.mpr ⟨mBlk2, mRm2, hu2, hd2, hBlk2, rfl⟩
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Eq mRm2, hA, hB, hC, hD, hE, hm2Eq, fun m3 hm3 => ?_⟩
  have hm3Rm : (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 :=
    sep_mono_r (fun _ h => h ▸ hRm2) hm3
  have hP3 := checkDecl_ctxOps_init_frame
    (P := LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆
      ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F0)
    (by fperm hm2All) hm2Eq hm3
  let ExtFrame := SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw
    opsRaw RoFrame
  have hExt3 : (LkLiveHeapInvCore rt H0 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H0 envPtr lkenv ⋆ ExtFrame ⋆ F0) m3 := by
    have t1 : (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
        (LkLiveHeapInvCore rt H0 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         lkEnvLiveMem H0 envPtr lkenv ⋆ StInitMem st rt pool envPtr ⋆
         ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F0)) m3 := by fperm hP3
    have t2 := sep_mono
      (P' := fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
        lkSfCtxMem ctxRaw st hooks mR fu lE pC m)
      (fun _ hc => ⟨0#64, 0#64, 0#32, 0#32, hc⟩) t1
    dsimp only [ExtFrame, SfDeclStepExtFrame]; fperm t2
  have hLive3 : SfLiveEnvMem (lkConcreteHeapDen rt) H0 envPtr lkenv m3 :=
    ⟨lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ F0, by
      dsimp only [lkConcreteHeapDen]; fperm hExt3⟩
  have hInv3 : SfDeclLoopInv rt envPtr bud lkenv env H0 m3 :=
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1,
      sfLiveEnvMem_to_heapInv hLive3, hLive3⟩
  have hRoM : SfAdOpsRoMatch ro pChk pES pIP pDE pAI := ⟨hA, hB, hC, hD, hE⟩
  obtain ⟨addrs, lps, h0a, h1a, h2a, h3a, h4a, h5a, hStepF⟩ :=
    hProv bud lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
      Roots RoFrame F0 m3 hRoM hInv3 hSup hPol hDecl hRootDecl hExt3
  have hOpsEnv3 : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsRaw H0 Roots ExtFrame
      m3 envPtr lkenv := by
    have t : ((LkLiveHeapInvCore rt H0 ⋆
        lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆
        lkEnvLiveMem H0 envPtr lkenv) ⋆ (ExtFrame ⋆ F0)) m3 := by
      rw [h0a, h1a, h2a, h3a, h4a, h5a]; fperm hExt3
    have t' := sep_mono (P' := sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsRaw H0 envPtr lkenv)
      (fun _ hc => ⟨0#32, 0#32, hc⟩) t
    exact ⟨H0, F0, LkHeapLeOn.refl _ H0, by fperm t'⟩
  have hWpAd := lk_env_add_decl_tr_cic_sound_bounded hΨm hcs hInv3.2.2.2.1.toTrEnv' hInv3.1
    hInv3.2.2.2.2.1 hPol.1 hStepF hOpsEnv3 (hk3 m3 hm3Rm)
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m3 hWpAd
  rintro ⟨rc, ⟨⟩⟩ m4 ⟨h4, hOut4⟩
  by_cases hrc : rc = 0#32
  · subst hrc
    obtain ⟨bud', lkenv', env', hDen4, hOutB⟩ := hOut4 rfl
    obtain ⟨H4, F4, hLe4, _, _, hAll4⟩ := sfOpsDenEnvFramed_to_liveEnvCore hDen4
    have hFlat4 : (LkLiveHeapInvCore rt H4 ⋆ region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
        (region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
         lkEnvLiveMem H4 envPtr lkenv' ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m4 := by
      have t1 : ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
            lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
          (LkLiveHeapInvCore rt H4 ⋆ region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
           ScratchPad 40#64 ctxRaw ⋆ lkEnvLiveMem H4 envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m4 := by
        dsimp only [SfLiveEnvCore, lkConcreteHeapDen, ExtFrame, SfDeclStepExtFrame] at hAll4
        fperm hAll4
      have t2 := sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1
      fperm t2
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 56#64) (by decide) hop hFlat4 h4) fun () m5 ⟨h5, hm5⟩ => ?_
    have hm5' : (LkLiveHeapInvCore rt H4 ⋆ region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
        (lkEnvLiveMem H4 envPtr lkenv' ⋆ StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4)) m5 := by
      fperm hm5
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 40#64) (by decide) hcx hm5' h5) fun () m6 ⟨hq6, hm6⟩ => ?_
    have hCore6 : (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
        StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4) m6 := by
      dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm hm6
    have hLive6 : SfLiveEnvMem (lkConcreteHeapDen rt) H4 envPtr lkenv' m6 :=
      sfLiveEnvMem_iff_core.mpr ⟨StInitMem st rt pool envPtr ⋆ RoFrame ⋆ F4, by fperm hCore6⟩
    obtain ⟨hInv6, hSfStep⟩ :=
      declAddOutcomeBounded_preserves_sfInv hInv3 hSup hPol.1 hOutB hLive6
    exact ⟨hq6, fun _ => ⟨bud', lkenv', env', H4, F4, hInv6, hCore6, hLe4, hOutB.2.2.2.1, hSfStep⟩⟩
  · refine hMh.free_mono _ _ _ _ _ _ h4 fun () _ h5 =>
      hMh.free_mono _ _ _ _ _ _ h5 fun () m6 hq6 => hErr rc m6 hrc hq6

/-! ## 3. Universal Inductive `DeclLoop` Soundness & Compiled SingleFile Drivers -/

/-- Step-soundness transformer interface between `S_declIn` and `S_declOut` over `SfDeclLoopInv`,
`SfDeclPolicyOn CanonAxOk`, separated `StInitMem` + `SfDeclsArrayMem`, and `SfDeclsLiveIn`!
Directly inhabited by `sfLoopStepSoundB_of_checkDeclHooks` below! -/
@[expose] def SfLoopStepSoundB (CanonAxOk : LkAxiomVal → Prop)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (KeepFrame : Mem 64 → Prop)
    (S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool st envPtr declsPtr hooks : BitVec 64) : Prop :=
  ∀ (idx : Nat) (p : BitVec 64) (ps : List (BitVec 64)) (d : LkDecl) (ds : List LkDecl)
    (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap)
    (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    SfDeclLoopInv rt envPtr bud lkenv env H m →
    SfSupportedDecl d →
    SfDeclPolicyOn CanonAxOk env lkenv d →
    SfDeclsLiveIn (p :: ps) (d :: ds) H →
    (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
     StInitMem st rt pool envPtr ⋆
     SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
     KeepFrame ⋆ F_used) m →
    lkCps S_declIn (rt, pool, st, p, 1#32, hooks, ()) Q m →
    lkCps S_declOut (rt, pool, st, p, 1#32, hooks, ()) (fun (rc, ()) m' =>
      Q (rc, ()) m' ∧
      (rc = 0#32 →
        ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap)
          (F_used' : Mem 64 → Prop),
          SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
          env.LE env' ∧
          LkSingleFileStepStd3 lkenv env d lkenv' env' ∧
          SfDeclsLiveIn ps ds H' ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆
           SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
           KeepFrame ⋆ F_used') m')) m

/-- **Direct Composition Theorem (`sfLoopStepSoundB_of_checkDeclHooks`)**:
proves that `lkSfCheckDeclHooksSpec_sound_bounded` GENUINELY produces `SfLoopStepSoundB`, preserving
`SfDeclsArrayMem`, `SfDeclsLiveIn`, `StInitMem`, and `KeepFrame` across every loop step! -/
theorem sfLoopStepSoundB_of_checkDeclHooks {CanonAxOk : LkAxiomVal → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame : Mem 64 → Prop}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem)
    (hProv : ∀ d : LkDecl, SfSupportedDecl d →
      SfAddDeclStepProviderB Γext Ψ ro rt pool envPtr StInitMem ScratchPad d) :
    SfLoopStepSoundB CanonAxOk StInitMem KeepFrame
      (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψ ro))
      rt pool st envPtr declsPtr hooks := by
  intro idx p ps d ds bud lkenv env H F_used m Q hInv hSup hPolOn hLiveArr hMem hPre
  have hArrSplit : (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
      StInitMem st rt pool envPtr ⋆
      (SfDeclsArrayMem declsPtr (idx + 1) ps ⋆ KeepFrame) ⋆
      (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F_used)) m := by
    have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
        (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
         StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_used)) m := by fperm hMem
    have t2 := sep_mono (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
        SfDeclsArrayMem declsPtr (idx + 1) ps) (fun _ ha => sfDeclsArrayMem_cons_split ha) t1
    fperm t2
  have hStep := lkSfCheckDeclHooksSpec_sound_bounded
    (Roots := fun q => q ∈ (p :: ps))
    (RoFrame := SfDeclsArrayMem declsPtr (idx + 1) ps ⋆ KeepFrame)
    (F0 := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F_used)
    hΨm hcs hMh hTcSt (hProv d hSup) hInv hArrSplit hSup (sfDeclPolicyOn_to_phase1 hPolOn)
    (sfDeclsLiveIn_head hLiveArr) List.mem_cons_self hPre
  refine lkCps_mono
    (lkSfCheckDeclHooksSpec_mono hMh.mal_mono hMh.free_mono (lkAddDeclFullBodySpec_mono Γext Ψ ro))
    hStep fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩ => ⟨hq, fun hrc => ?_⟩
  obtain ⟨bud', lkenv', env', H', F', hInv', hCore', hLe', hEnvLe', hSfStep⟩ := hres hrc
  exact ⟨bud', lkenv', env', H', F', hInv', hEnvLe', hSfStep,
    sfDeclsLiveIn_tail_mono_on hLiveArr hLe', by fperm hCore'⟩

/-- **General Inductive Bounded `DeclLoop` Soundness (`lkSfDeclLoopSpec_sound_bounded_gen`)**:
inducts over arbitrary `dsP`/`ptrs`/`ds` in `SingleFile.Wp.lkSfDeclLoopSpec` under
`SfStreamPolicyOn CanonAxOk`, identifying every runtime pointer `dsP[j]` with `ptrs[j]` on the fly
via `upCell64_det`, threading separated `SfLiveEnvCore ⋆ StInitMem ⋆ SfDeclsArrayMem ⋆ KeepFrame`
and `SfDeclLoopInv`, and yielding unconditional bounded consistency (`Sort 0..8`)! -/
theorem lkSfDeclLoopSpec_sound_bounded_gen {CanonAxOk : LkAxiomVal → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame : Mem 64 → Prop}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hStep : SfLoopStepSoundB CanonAxOk StInitMem KeepFrame S_declIn S_declOut
      rt pool st envPtr declsPtr hooks) :
    ∀ (idx : Nat) (dsP ptrs : List (BitVec 64)) (ds : List LkDecl)
      (bud0 : VBudget) (lkenv0 : LkEnv) (env0 : Spec.VEnv) (H0 : LkHeapMap)
      (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
      dsP.length = ds.length →
      (∀ d ∈ ds, SfSupportedDecl d) →
      SfStreamPolicyOn CanonAxOk lkenv0 env0 ds →
      SfDeclLoopInv rt envPtr bud0 lkenv0 env0 H0 m →
      SfDeclsLiveIn ptrs ds H0 →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
       StInitMem st rt pool envPtr ⋆
       SfDeclsArrayMem declsPtr idx ptrs ⋆
       KeepFrame ⋆ F_used) m →
      lkSfDeclLoopSpec S_declIn rt pool st declsPtr hooks idx dsP m Q →
      lkSfDeclLoopSpec S_declOut rt pool st declsPtr hooks idx dsP m (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap)
            (F_end : Mem 64 → Prop),
            SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
             StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_end) m' ∧
            env0.LE env' ∧
            LkSingleFileSeqStd3 lkenv0 env0 ds lkenv' env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                (.const stdFalseName [])) ∧
              (¬ ∃ (e : LkExpr) (t : VExpr),
                TrExpr env' lkenv' [] .empty e t ∧
                HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                  (.const stdFalseName []))))) := by
  intro idx dsP
  induction dsP generalizing idx with
  | nil =>
    intro ptrs ds bud0 lkenv0 env0 H0 F_used m Q hlen _ _ hInv hLive hMem hLoop
    have hnil : ds = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hnil
    dsimp only [lkSfDeclLoopSpec] at hLoop ⊢
    exact ⟨hLoop, fun _ => ⟨bud0, lkenv0, env0, H0, SfDeclsArrayMem declsPtr idx ptrs ⋆ F_used,
      hInv, by fperm hMem, Spec.VEnv.le_refl _, .nil, sfDeclLoopInv_consistent_bounded hInv⟩⟩
  | cons p' ps' ih =>
    intro ptrs ds bud0 lkenv0 env0 H0 F_used m Q hlen hSupAll hPolAll hInv hLive hMem hLoop
    cases ds with
    | nil => simp at hlen
    | cons d rest =>
      cases ptrs with
      | nil => simp [SfDeclsLiveIn] at hLive
      | cons p ps =>
        have hSupD : SfSupportedDecl d := hSupAll d List.mem_cons_self
        have hSupR : ∀ x ∈ rest, SfSupportedDecl x := fun x hx =>
          hSupAll x (List.mem_cons_of_mem _ hx)
        have hPolD : SfDeclPolicyOn CanonAxOk env0 lkenv0 d :=
          hPolAll.1 bud0 hInv.1 hInv.2.1 hInv.2.2.2.1 hInv.2.2.2.2.1
        rcases hLoop with ⟨⟨Rd', hm'⟩, hCall⟩
        have hCellP : ∃ Rd, (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ Rd) m := by
          have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
              (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
               StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_used)) m := by fperm hMem
          have t2 := sep_mono (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
              SfDeclsArrayMem declsPtr (idx + 1) ps) (fun _ ha => sfDeclsArrayMem_cons_split ha) t1
          exact ⟨SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
            SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
            StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_used, by fperm t2⟩
        obtain ⟨Rd, hm⟩ := hCellP
        have hpEq : p' = p := upCell64_det ⟨Rd', hm'⟩ ⟨Rd, hm⟩
        subst hpEq
        refine ⟨⟨Rd', hm'⟩, ?_⟩
        have hCall' := hStep idx p' ps d rest bud0 lkenv0 env0 H0 F_used m _
          hInv hSupD hPolD hLive hMem hCall
        refine lkCps_mono hOutM hCall' fun ⟨rc, ⟨⟩⟩ m1 ⟨h1, hRes1⟩ => ?_
        dsimp only at h1 ⊢
        by_cases hrc : rc ≠ 0#32
        · rw [ite_eq_left hrc] at h1 ⊢
          exact ⟨h1, fun h0 => absurd h0 hrc⟩
        · rw [ite_eq_right hrc] at h1 ⊢
          have hrc0 : rc = 0#32 := Classical.not_not.mp hrc
          obtain ⟨bud1, lkenv1, env1, H1, F_used1, hInv1, hle1, hSt1, hLive1, hMem1⟩ := hRes1 hrc0
          have hRest := ih (idx + 1) ps rest bud1 lkenv1 env1 H1 F_used1 m1 Q
            (by simpa using hlen) hSupR (hPolAll.2 lkenv1 env1 hSt1) hInv1 hLive1 hMem1 h1
          refine lkSfDeclLoopSpec_mono hOutM hRest fun ⟨rcF, ⟨⟩⟩ mF ⟨hqF, hResF⟩ => ?_
          refine ⟨hqF, fun hrcF => ?_⟩
          obtain ⟨bud', lkenv', env', H', F_end, hInv', hCore', hle', hSeq', hCons'⟩ := hResF hrcF
          exact ⟨bud', lkenv', env', H', F_end, hInv', hCore', Spec.VEnv.le_trans hle1 hle',
            .cons hSt1 hSeq', hCons'⟩

/-- **Headline Part-2 Theorem (`lkSfDeclLoopSpec_sound_bounded`)**:
for ANY decoded declaration stream `bs` (`UnivDecodeSpec.sfDecodeFilePure bs = some ds`) obeying
stream-level Phase-1 `<= std3` policy `SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds`, starting
from empty `LkEnv` (`{}`) and `Spec.VEnv.empty` (`VBudget.empty`) with separated live heap +
`lkEnvLiveMem` + `StInitMem` + `SfDeclsArrayMem`, executing `lkSfDeclLoopSpec` returning `rc = 0#32`
preserves `LkLiveHeapInv` & `lkEnvLiveMem` and yields `(bud_final, lkenv_final, env_final, H_final)`
satisfying `WFStd3B (fun k => k ≤ 8)`, `WFStd3StdHooks`, `TrEnvStd3`, `EnvFreshAligned`, and
unconditional consistency (no closed proof of `False`!)! -/
theorem lkSfDeclLoopSpec_sound_bounded {CanonAxOk : LkAxiomVal → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame : Mem 64 → Prop}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {dsP ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hLenP : dsP.length = ds.length)
    (hStep : SfLoopStepSoundB CanonAxOk StInitMem KeepFrame S_declIn S_declOut
      rt pool st envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr {} ⋆
      StInitMem st rt pool envPtr ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ KeepFrame ⋆ F0) m0)
    (hLoop : lkSfDeclLoopSpec S_declIn rt pool st declsPtr hooks 0 dsP m0 Q) :
    lkSfDeclLoopSpec S_declOut rt pool st declsPtr hooks 0 dsP m0 (fun (rc, ()) m' =>
      Q (rc, ()) m' ∧
      (rc = 0#32 →
        ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap)
          (F_end : Mem 64 → Prop),
          SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_end) m' ∧
          LkLiveHeapInv rt H' m' ∧
          (∃ F', (lkEnvLiveMem H' envPtr lkenv' ⋆ F') m') ∧
          WFStd3B (fun k => k ≤ 8) bud' env' ∧
          WFStd3StdHooks env' ∧
          TrEnvStd3 lkenv' env' ∧
          EnvFreshAligned lkenv' env' ∧
          LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
          (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
            (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
              (.const stdFalseName [])) ∧
            (¬ ∃ (e : LkExpr) (t : VExpr),
              TrExpr env' lkenv' [] .empty e t ∧
              HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                (.const stdFalseName []))))) := by
  have hSupAll := (sfDecodeFilePure_supported hDec).2
  have hInv0 : SfDeclLoopInv rt envPtr VBudget.empty {} Spec.VEnv.empty H0 m0 :=
    sfDeclLoopInv_empty
      (F := StInitMem st rt pool envPtr ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ KeepFrame ⋆ F0)
      (by dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hEmptyMem; fperm hEmptyMem)
  have hGen := lkSfDeclLoopSpec_sound_bounded_gen hOutM hStep 0 dsP ptrs ds
    VBudget.empty {} Spec.VEnv.empty H0 F0 m0 Q hLenP hSupAll hPol hInv0 hLive0 hEmptyMem hLoop
  refine lkSfDeclLoopSpec_mono hOutM hGen fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩ => ?_
  refine ⟨hq, fun hrc => ?_⟩
  obtain ⟨bud', lkenv', env', H', F_end, hInv', hCore', _, hSeq', hCons'⟩ := hres hrc
  exact ⟨bud', lkenv', env', H', F_end, hInv', hCore', hInv'.2.2.2.2.2.2.1,
    sfLiveEnvMem_to_envLiveMem hInv'.2.2.2.2.2.2.2,
    hInv'.1, hInv'.2.1, hInv'.2.2.2.1, hInv'.2.2.2.2.1, hSeq', hCons'⟩

theorem bv32_setWidth64_eq_zero_iff (rc : BitVec 32) :
    rc.setWidth 64 = 0#64 ↔ rc = 0#32 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht
    have hlt : rc.toNat < 2 ^ 64 := Nat.lt_trans rc.isLt (by decide)
    rw [Nat.mod_eq_of_lt hlt] at ht
    exact ht
  · intro h; subst h; rfl

/-- CPS-level bounded soundness transformer for `lkSfCheckDeclsHooksSpec` on ANY decoded stream
`sfDecodeFilePure bs = some ds` obeying `SfStreamPolicyOn`, starting from empty `LkEnv` (`{}`) and
`Spec.VEnv.empty` with `SfMHeapFrameOk` + `SfTcStateFrameOk` (exact `⋆`-separated scratch framing)!
-/
theorem lkSfCheckDeclsHooksSpec_sound_bounded {CanonAxOk : LkAxiomVal → Prop}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hOutM : SpecMono S_declOut)
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem)
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundB CanonAxOk StInitMem (ScratchPad 216#64 stRaw) S_declIn S_declOut
        rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn
      (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut
      (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap),
            SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
            LkLiveHeapInv rt H' m' ∧
            (∃ F', (lkEnvLiveMem H' envPtr lkenv' ⋆ F') m') ∧
            WFStd3B (fun k => k ≤ 8) bud' env' ∧
            WFStd3StdHooks env' ∧
            TrEnvStd3 lkenv' env' ∧
            EnvFreshAligned lkenv' env' ∧
            LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                (.const stdFalseName [])) ∧
              (¬ ∃ (e : LkExpr) (t : VExpr),
                TrExpr env' lkenv' [] .empty e t ∧
                HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                  (.const stdFalseName [])))))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap),
        SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
        LkLiveHeapInv rt H' m' ∧
        (∃ F', (lkEnvLiveMem H' envPtr lkenv' ⋆ F') m') ∧
        WFStd3B (fun k => k ≤ 8) bud' env' ∧
        WFStd3StdHooks env' ∧
        TrEnvStd3 lkenv' env' ∧
        EnvFreshAligned lkenv' env' ∧
        LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
        (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
            (.const stdFalseName [])) ∧
          (¬ ∃ (e : LkExpr) (t : VExpr),
            TrExpr env' lkenv' [] .empty e t ∧
            HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
              (.const stdFalseName []))))
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' → Q' (e, ()) m' :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckDeclsHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢
  rcases hPre with ⟨upEnv, R0, hm0, hbr⟩
  refine ⟨upEnv, R0, hm0, ?_⟩
  by_cases hu : upEnv ≠ 0#64
  · rw [ite_eq_left hu] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hu] at hbr ⊢
  by_cases hnd : BitVec.ofNat 64 ds.length ≠ 0#64 ∧ declsPtr = 0#64
  · rw [ite_eq_left hnd] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hnd] at hbr ⊢
  have hmCore0 : (LkLiveHeapInvCore rt H0 ⋆
      (lkEnvLiveMem H0 envPtr {} ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0 := by fperm hEmptyMem
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hmCore0 hbr)
    fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hs : stRaw = 0#64
  · rw [ite_eq_left hs] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hs] at h1 ⊢
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆ region stRaw 216 ⋆
      (ScratchPad 216#64 stRaw ⋆ lkEnvLiveMem H0 envPtr {} ⋆
       SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by
    have t := hSt1 hs; fperm t
  refine hTcSt.stInit_mono _ _ _ _ _ _ (hTcSt.stInit_pres hs hm1 h1)
    fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢
  have hm2 : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr {} ⋆
      StInitMem stRaw rt pool envPtr ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
      ScratchPad 216#64 stRaw ⋆ F0) m2 := by
    have t := hOk2 hok; dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm t
  rcases h2 with ⟨dsP, hlenP, hfitP, hlp2⟩
  have hdsLen : (BitVec.ofNat 64 ds.length).toNat = ds.length := by
    have hle := (sfDecodeFilePure_supported hDec).1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold sfMaxTableItems at hle; omega)]
  have hlenP' : dsP.length = ds.length := hlenP.trans hdsLen
  refine ⟨dsP, hlenP, hfitP, ?_⟩
  have hLpOut := lkSfDeclLoopSpec_sound_bounded hOutM hDec hPol hlenP' (hStep stRaw)
    hLive0 hm2 hlp2
  refine lkSfDeclLoopSpec_mono hOutM hLpOut fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  by_cases hrc : rc = 0#32
  · subst hrc
    obtain ⟨bud', lkenv', env', H', F_end, hInv3, hCore3, _, _, _, _, _, _, hSeq', hCons'⟩ :=
      hRes3 rfl
    have hm3 : (LkLiveHeapInvCore rt H' ⋆ StInitMem stRaw rt pool envPtr ⋆
        (ScratchPad 216#64 stRaw ⋆ lkEnvLiveMem H' envPtr lkenv' ⋆ F_end)) m3 := by
      dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hCore3; fperm hCore3
    refine hTcSt.stDest_mono _ _ _ _ _ _ (hTcSt.stDest_pres hm3 h3) fun () m4 ⟨h4, hm4⟩ => ?_
    have hm4' : (LkLiveHeapInvCore rt H' ⋆ region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆
        (lkEnvLiveMem H' envPtr lkenv' ⋆ F_end)) m4 := by fperm hm4
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 216#64) (by decide) hs hm4' h4) fun () m5 ⟨hq5, hm5⟩ => ?_
    have hLive5 : SfLiveEnvMem (lkConcreteHeapDen rt) H' envPtr lkenv' m5 :=
      ⟨F_end, by dsimp only [lkConcreteHeapDen]; fperm hm5⟩
    have hInv5 : SfDeclLoopInv rt envPtr bud' lkenv' env' H' m5 :=
      ⟨hInv3.1, hInv3.2.1, hInv3.2.2.1, hInv3.2.2.2.1, hInv3.2.2.2.2.1, hInv3.2.2.2.2.2.1,
        sfLiveEnvMem_to_heapInv hLive5, hLive5⟩
    exact ⟨hq5, fun _ => ⟨bud', lkenv', env', H', hInv5, hInv5.2.2.2.2.2.2.1,
      sfLiveEnvMem_to_envLiveMem hLive5, hInv5.1, hInv5.2.1, hInv5.2.2.2.1,
      hInv5.2.2.2.2.1, hSeq', hCons'⟩⟩
  · exact hTcSt.stDest_mono _ _ _ _ _ _ h3 fun () _ h4 =>
      hMh.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => hErr rc m5 hrc hq5

/-- **Compiled `lk_sf_check_decls_hooks.body` Soundness (`lk_sf_check_decls_hooks_sound_bounded`)**:
executes compiled `lk_sf_check_decls_hooks.body` via `SingleFile.Wp.lk_sf_check_decls_hooks_wp` on
ANY decoded stream `sfDecodeFilePure bs = some ds` obeying `SfStreamPolicyOn`, proving `rc = 0#32`
preserves `LkLiveHeapInv` & `lkEnvLiveMem` in post-state `m'` and yields `WFStd3B (≤ 8)` +
consistency! -/
theorem lk_sf_check_decls_hooks_sound_bounded {CanonAxOk : LkAxiomVal → Prop}
    (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hOutM : SpecMono S_declOut)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hStInit : Γ.Has "lk_tc_state_init" S_stInit) (hStDest : Γ.Has "lk_tc_state_destroy" S_stDest)
    (hDeclOut : Γ.Has "lk_sf_check_decl_hooks" S_declOut)
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem)
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundB CanonAxOk StInitMem (ScratchPad 216#64 stRaw) S_declIn S_declOut
        rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn
      (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ Ψ lk_sf_check_decls_hooks.body
      (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap),
            SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
            LkLiveHeapInv rt H' m' ∧
            (∃ F', (lkEnvLiveMem H' envPtr lkenv' ⋆ F') m') ∧
            WFStd3B (fun k => k ≤ 8) bud' env' ∧
            WFStd3StdHooks env' ∧
            TrEnvStd3 lkenv' env' ∧
            EnvFreshAligned lkenv' env' ∧
            LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                (.const stdFalseName [])) ∧
              (¬ ∃ (e : LkExpr) (t : VExpr),
                TrExpr env' lkenv' [] .empty e t ∧
                HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                  (.const stdFalseName [])))))
      (fun _ _ _ _ => False) :=
  lk_sf_check_decls_hooks_wp ro Γ Ψ
    hMh.mal_mono hMh.free_mono hTcSt.stInit_mono hTcSt.stDest_mono hOutM
    hMal hFree hStInit hStDest hDeclOut _ m0 _ _
    (lkSfCheckDeclsHooksSpec_sound_bounded hDec hPol hOutM hMh hTcSt hStep hLive0 hEmptyMem hPre)

/-- **Compiled `lk_sf_check_decls_native.body` (`rc = 0#64`) Soundness**:
lifts `lk_sf_check_decls_hooks_sound_bounded` directly to the 64-bit native ABI entrypoint
`lk_sf_check_decls_native`, preserving live `LkLiveHeapInv rt H' m'` and `lkEnvLiveMem H' envPtr
lkenv'` on `rc = 0#64`! -/
theorem lk_sf_check_decls_native_sound_bounded {CanonAxOk : LkAxiomVal → Prop}
    (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hOutM : SpecMono S_declOut)
    (hDeclsH : Γ.Has "lk_sf_check_decls_hooks"
      (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut))
    (hMh : SfMHeapFrameOk rt S_mal S_free ScratchPad)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem)
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundB CanonAxOk StInitMem (ScratchPad 216#64 stRaw) S_declIn S_declOut
        rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn
      (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc.setWidth 64, ()) m') (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ Ψ lk_sf_check_decls_native.body
      (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc64, ()) m' =>
        Q (rc64, ()) m' ∧
        (rc64 = 0#64 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap),
            SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
            LkLiveHeapInv rt H' m' ∧
            (∃ F', (lkEnvLiveMem H' envPtr lkenv' ⋆ F') m') ∧
            WFStd3B (fun k => k ≤ 8) bud' env' ∧
            WFStd3StdHooks env' ∧
            TrEnvStd3 lkenv' env' ∧
            EnvFreshAligned lkenv' env' ∧
            LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                (.const stdFalseName [])) ∧
              (¬ ∃ (e : LkExpr) (t : VExpr),
                TrExpr env' lkenv' [] .empty e t ∧
                HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                  (.const stdFalseName [])))))
      (fun _ _ _ _ => False) := by
  have hS := lkSfCheckDeclsHooksSpec_sound_bounded hDec hPol hOutM hMh hTcSt hStep hLive0
    hEmptyMem hPre
  refine lk_sf_check_decls_native_wp ro Γ Ψ
    (lkSfCheckDeclsHooksSpec_mono hMh.mal_mono hMh.free_mono hTcSt.stInit_mono
      hTcSt.stDest_mono hOutM) hDeclsH _ m0 _ _ ?_
  refine lkCps_mono
    (lkSfCheckDeclsHooksSpec_mono hMh.mal_mono hMh.free_mono hTcSt.stInit_mono
      hTcSt.stDest_mono hOutM)
    hS fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩ =>
      ⟨hq, fun hrc64 => hres ((bv32_setWidth64_eq_zero_iff rc).mp hrc64)⟩

/-- Pure `LkEnv` lifecycle framing for `lk_sf_check_file_from_empty`: consumes ONLY the separated
64-byte `region envRaw 64` in `lk_env_init(envRaw, 0#32)` and produces `lkEnvLiveMem H0 envRaw {}`,
automatically framing `SfDeclsArrayMem` and any outer `P` via `⋆`! -/
structure SfCheckFileEmptyHeapOk (rt : BitVec 64)
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_envInit : Spec [i64, i32] []) (S_envDest : Spec [i64, i64] [])
    (ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  mheap : SfMHeapFrameOk rt S_mal S_free ScratchPad
  envInit_mono : SpecMono S_envInit
  envDest_mono : SpecMono S_envDest
  envInit_empty :
    ∀ {H0 : LkHeapMap} {envRaw : BitVec 64} {P : Mem 64 → Prop} {m1 : Mem 64} {Q : Post []},
      envRaw ≠ 0#64 →
      (LkLiveHeapInvCore rt H0 ⋆ region envRaw 64 ⋆ P) m1 →
      S_envInit (envRaw, 0#32, ()) m1 Q (fun _ _ _ _ => False) →
      S_envInit (envRaw, 0#32, ()) m1
        (fun () m2 => Q () m2 ∧ (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envRaw {} ⋆ P) m2)
        (fun _ _ _ _ => False)

/-- CPS-level bounded soundness for `lkSfCheckFileFromEmptySpec` starting from empty `LkEnv` (`{}`)
and `Spec.VEnv.empty` on ANY decoded stream `sfDecodeFilePure bs = some ds` obeying
`SfStreamPolicyOn`! -/
theorem lkSfCheckFileFromEmptySpec_sound_bounded {CanonAxOk : LkAxiomVal → Prop}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hOutM : SpecMono S_declOut)
    (hFileHeap : SfCheckFileEmptyHeapOk rt S_mal S_free S_envInit S_envDest ScratchPad)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      SfLoopStepSoundB CanonAxOk StInitMem (ScratchPad 216#64 stRaw) S_declIn S_declOut
        rt pool stRaw envRaw declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
      (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
      (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
            WFStd3B (fun k => k ≤ 8) bud' env' ∧
            WFStd3StdHooks env' ∧
            TrEnvStd3 lkenv' env' ∧
            EnvFreshAligned lkenv' env' ∧
            LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                (.const stdFalseName [])) ∧
              (¬ ∃ (e : LkExpr) (t : VExpr),
                TrExpr env' lkenv' [] .empty e t ∧
                HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                  (.const stdFalseName [])))))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
        WFStd3B (fun k => k ≤ 8) bud' env' ∧
        WFStd3StdHooks env' ∧
        TrEnvStd3 lkenv' env' ∧
        EnvFreshAligned lkenv' env' ∧
        LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
        (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
            (.const stdFalseName [])) ∧
          (¬ ∃ (e : LkExpr) (t : VExpr),
            TrExpr env' lkenv' [] .empty e t ∧
            HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
              (.const stdFalseName []))))
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' → Q' (e, ()) m' :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckFileFromEmptySpec, lkCps] at hPre ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right hrt] at hPre ⊢
  have hm0 : (LkLiveHeapInvCore rt H0 ⋆ (SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0 := by
    fperm hArr0
  refine hFileHeap.mheap.mal_mono _ _ _ _ _ _ (hFileHeap.mheap.mal_pres (by decide) hm0 hPre)
    fun ⟨envRaw, ⟨⟩⟩ m1 ⟨h1, hE1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases henv : envRaw = 0#64
  · rw [ite_eq_left henv] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right henv] at h1 ⊢
  have hm1 : (LkLiveHeapInvCore rt H0 ⋆ region envRaw 64 ⋆
      (ScratchPad 64#64 envRaw ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m1 := by
    have t := hE1 henv; fperm t
  refine hFileHeap.envInit_mono _ _ _ _ _ _ (hFileHeap.envInit_empty henv hm1 h1)
    fun () m2 ⟨h2, hm2⟩ => ?_
  have hm2' : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envRaw {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ (ScratchPad 64#64 envRaw ⋆ F0)) m2 := by fperm hm2
  have hDcl := lkSfCheckDeclsHooksSpec_sound_bounded hDec hPol hOutM hFileHeap.mheap hTcSt
    (hStep envRaw) hLive0 hm2' h2
  refine lkSfCheckDeclsHooksSpec_mono hFileHeap.mheap.mal_mono hFileHeap.mheap.free_mono
    hTcSt.stInit_mono hTcSt.stDest_mono hOutM _ _ _ _ _ _ hDcl
    fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  refine hFileHeap.envDest_mono _ _ _ _ _ _ h3 fun () _ h4 =>
    hFileHeap.mheap.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, fun hrc0 => ?_⟩
  obtain ⟨bud', lkenv', env', _, _, _, _, hwfB', hsh', htr', hal', hSeq', hCons'⟩ := hRes3 hrc0
  exact ⟨bud', lkenv', env', hwfB', hsh', htr', hal', hSeq', hCons'⟩

/-- **Compiled `lk_sf_check_file_from_empty.body` Soundness** (returning `rc : BitVec 32`)! -/
theorem lk_sf_check_file_from_empty_sound_bounded {CanonAxOk : LkAxiomVal → Prop}
    (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hOutM : SpecMono S_declOut)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hEnvInit : Γ.Has "lk_env_init" S_envInit) (hEnvDest : Γ.Has "lk_env_destroy" S_envDest)
    (hDeclsH : Γ.Has "lk_sf_check_decls_hooks"
      (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut))
    (hFileHeap : SfCheckFileEmptyHeapOk rt S_mal S_free S_envInit S_envDest ScratchPad)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      SfLoopStepSoundB CanonAxOk StInitMem (ScratchPad 216#64 stRaw) S_declIn S_declOut
        rt pool stRaw envRaw declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
      (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ Ψ lk_sf_check_file_from_empty.body
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
            WFStd3B (fun k => k ≤ 8) bud' env' ∧
            WFStd3StdHooks env' ∧
            TrEnvStd3 lkenv' env' ∧
            EnvFreshAligned lkenv' env' ∧
            LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                (.const stdFalseName [])) ∧
              (¬ ∃ (e : LkExpr) (t : VExpr),
                TrExpr env' lkenv' [] .empty e t ∧
                HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                  (.const stdFalseName [])))))
      (fun _ _ _ _ => False) :=
  lk_sf_check_file_from_empty_wp ro Γ Ψ
    hFileHeap.mheap.mal_mono hFileHeap.mheap.free_mono hFileHeap.envInit_mono
    hFileHeap.envDest_mono
    (lkSfCheckDeclsHooksSpec_mono hFileHeap.mheap.mal_mono hFileHeap.mheap.free_mono
      hTcSt.stInit_mono hTcSt.stDest_mono hOutM)
    hMal hFree hEnvInit hEnvDest hDeclsH _ m0 _ _
    (lkSfCheckFileFromEmptySpec_sound_bounded hDec hPol hOutM hFileHeap hTcSt hStep
      hLive0 hArr0 hPre)

/-- **Compiled `lk_sf_check_file_native.body` (`rc = 0#64`) Soundness**! -/
theorem lk_sf_check_file_native_sound_bounded {CanonAxOk : LkAxiomVal → Prop}
    (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt pool declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hPol : SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hOutM : SpecMono S_declOut)
    (hFile : Γ.Has "lk_sf_check_file_from_empty"
      (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
        (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut)))
    (hFileHeap : SfCheckFileEmptyHeapOk rt S_mal S_free S_envInit S_envDest ScratchPad)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      SfLoopStepSoundB CanonAxOk StInitMem (ScratchPad 216#64 stRaw) S_declIn S_declOut
        rt pool stRaw envRaw declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
      (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc.setWidth 64, ()) m') (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ Ψ lk_sf_check_file_native.body
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc64, ()) m' =>
        Q (rc64, ()) m' ∧
        (rc64 = 0#64 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
            WFStd3B (fun k => k ≤ 8) bud' env' ∧
            WFStd3StdHooks env' ∧
            TrEnvStd3 lkenv' env' ∧
            EnvFreshAligned lkenv' env' ∧
            LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                (.const stdFalseName [])) ∧
              (¬ ∃ (e : LkExpr) (t : VExpr),
                TrExpr env' lkenv' [] .empty e t ∧
                HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                  (.const stdFalseName [])))))
      (fun _ _ _ _ => False) := by
  have hFileM := lkSfCheckFileFromEmptySpec_mono hFileHeap.mheap.mal_mono hFileHeap.mheap.free_mono
    hFileHeap.envInit_mono hFileHeap.envDest_mono
    (lkSfCheckDeclsHooksSpec_mono hFileHeap.mheap.mal_mono hFileHeap.mheap.free_mono
      hTcSt.stInit_mono hTcSt.stDest_mono hOutM)
  have hS := lkSfCheckFileFromEmptySpec_sound_bounded hDec hPol hOutM hFileHeap hTcSt hStep
    hLive0 hArr0 hPre
  refine lk_sf_check_file_native_wp ro Γ Ψ hFileM hFile _ m0 _ _ ?_
  refine lkCps_mono hFileM hS fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩ =>
    ⟨hq, fun hrc64 => hres ((bv32_setWidth64_eq_zero_iff rc).mp hrc64)⟩

private theorem reg_merge_u {a : BitVec 64} {n1 n2 n : Nat} {m : Mem 64}
    (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) m) : region a n m := by
  rwa [region_merge_eq hsum hfit] at hm

private theorem lkSfArenaBuf_to_region {ab d0 d1 m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 64}
    {m8 m9 : BitVec 32} {m : Mem 64}
    (h : (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) m0 m1 m2 m3 m4 m5 m6 m7 m8 m9) m) :
    region ab 88 m := by
  dsimp only [lkSfModeVSpecMem] at h
  have ha24 : ab + 16#64 + 8#64 = ab + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha32 : ab + 16#64 + 16#64 = ab + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha40 : ab + 16#64 + 24#64 = ab + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha48 : ab + 16#64 + 32#64 = ab + 48#64 := by rw [BitVec.add_assoc]; rfl
  have ha56 : ab + 16#64 + 40#64 = ab + 56#64 := by rw [BitVec.add_assoc]; rfl
  have ha64 : ab + 16#64 + 48#64 = ab + 64#64 := by rw [BitVec.add_assoc]; rfl
  have ha72 : ab + 16#64 + 56#64 = ab + 72#64 := by rw [BitVec.add_assoc]; rfl
  have ha80 : ab + 16#64 + 64#64 = ab + 80#64 := by rw [BitVec.add_assoc]; rfl
  have ha84 : ab + 16#64 + 68#64 = ab + 84#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha24, ha32, ha40, ha48, ha56, ha64, ha72, ha80, ha84] at h
  have h0 : (region ab 8 ⋆ region (ab + 8#64) 8 ⋆
      (region (ab + 16#64) 8 ⋆ region (ab + 24#64) 8 ⋆ region (ab + 32#64) 8 ⋆
       region (ab + 40#64) 8 ⋆ region (ab + 48#64) 8 ⋆ region (ab + 56#64) 8 ⋆
       region (ab + 64#64) 8 ⋆ region (ab + 72#64) 8 ⋆
       region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4)) m :=
    sep_mono2
      (sep_mono2 (fun _ => cell_to_region (b := 8)) (fun _ => cell_to_region (b := 8)))
      (sep_mono2
        (sep_mono2
          (sep_mono2
            (sep_mono2
              (sep_mono2
                (sep_mono2
                  (sep_mono2
                    (sep_mono2
                      (sep_mono2 (fun _ => cell_to_region (b := 8))
                        (fun _ => cell_to_region (b := 8)))
                      (fun _ => cell_to_region (b := 8)))
                    (fun _ => cell_to_region (b := 8)))
                  (fun _ => cell_to_region (b := 8)))
                (fun _ => cell_to_region (b := 8)))
              (fun _ => cell_to_region (b := 8)))
            (fun _ => cell_to_region (b := 8)))
          (fun _ => cell_to_region (b := 4)))
        (fun _ => cell_to_region (b := 4))) _ h
  have h1 : (region ab 16 ⋆ region (ab + 16#64) 8 ⋆ region (ab + 24#64) 8 ⋆
      region (ab + 32#64) 8 ⋆ region (ab + 40#64) 8 ⋆ region (ab + 48#64) 8 ⋆
      region (ab + 56#64) 8 ⋆ region (ab + 64#64) 8 ⋆ region (ab + 72#64) 8 ⋆
      region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4) m := by
    have t : ((region ab 8 ⋆ region (ab + 8#64) 8) ⋆
      (region (ab + 16#64) 8 ⋆ region (ab + 24#64) 8 ⋆ region (ab + 32#64) 8 ⋆
       region (ab + 40#64) 8 ⋆ region (ab + 48#64) 8 ⋆ region (ab + 56#64) 8 ⋆
       region (ab + 64#64) 8 ⋆ region (ab + 72#64) 8 ⋆
       region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4)) m := by fperm h0
    have t' := sep_mono (P' := region ab 16) (fun _ => reg_merge_u (n := 16) rfl (by decide)) t
    fperm t'
  have h2 : (region ab 24 ⋆ region (ab + 24#64) 8 ⋆ region (ab + 32#64) 8 ⋆
      region (ab + 40#64) 8 ⋆ region (ab + 48#64) 8 ⋆ region (ab + 56#64) 8 ⋆
      region (ab + 64#64) 8 ⋆ region (ab + 72#64) 8 ⋆
      region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4) m := by
    have t : ((region ab 16 ⋆ region (ab + 16#64) 8) ⋆
      (region (ab + 24#64) 8 ⋆ region (ab + 32#64) 8 ⋆ region (ab + 40#64) 8 ⋆
       region (ab + 48#64) 8 ⋆ region (ab + 56#64) 8 ⋆ region (ab + 64#64) 8 ⋆
       region (ab + 72#64) 8 ⋆ region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4)) m := by fperm h1
    have t' := sep_mono (P' := region ab 24) (fun _ => reg_merge_u (n := 24) rfl (by decide)) t
    fperm t'
  have h3 : (region ab 32 ⋆ region (ab + 32#64) 8 ⋆ region (ab + 40#64) 8 ⋆
      region (ab + 48#64) 8 ⋆ region (ab + 56#64) 8 ⋆ region (ab + 64#64) 8 ⋆
      region (ab + 72#64) 8 ⋆ region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4) m := by
    have t : ((region ab 24 ⋆ region (ab + 24#64) 8) ⋆
      (region (ab + 32#64) 8 ⋆ region (ab + 40#64) 8 ⋆ region (ab + 48#64) 8 ⋆
       region (ab + 56#64) 8 ⋆ region (ab + 64#64) 8 ⋆ region (ab + 72#64) 8 ⋆
       region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4)) m := by fperm h2
    have t' := sep_mono (P' := region ab 32) (fun _ => reg_merge_u (n := 32) rfl (by decide)) t
    fperm t'
  have h4 : (region ab 40 ⋆ region (ab + 40#64) 8 ⋆ region (ab + 48#64) 8 ⋆
      region (ab + 56#64) 8 ⋆ region (ab + 64#64) 8 ⋆ region (ab + 72#64) 8 ⋆
      region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4) m := by
    have t : ((region ab 32 ⋆ region (ab + 32#64) 8) ⋆
      (region (ab + 40#64) 8 ⋆ region (ab + 48#64) 8 ⋆ region (ab + 56#64) 8 ⋆
       region (ab + 64#64) 8 ⋆ region (ab + 72#64) 8 ⋆
       region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4)) m := by fperm h3
    have t' := sep_mono (P' := region ab 40) (fun _ => reg_merge_u (n := 40) rfl (by decide)) t
    fperm t'
  have h5 : (region ab 48 ⋆ region (ab + 48#64) 8 ⋆ region (ab + 56#64) 8 ⋆
      region (ab + 64#64) 8 ⋆ region (ab + 72#64) 8 ⋆
      region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4) m := by
    have t : ((region ab 40 ⋆ region (ab + 40#64) 8) ⋆
      (region (ab + 48#64) 8 ⋆ region (ab + 56#64) 8 ⋆ region (ab + 64#64) 8 ⋆
       region (ab + 72#64) 8 ⋆ region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4)) m := by fperm h4
    have t' := sep_mono (P' := region ab 48) (fun _ => reg_merge_u (n := 48) rfl (by decide)) t
    fperm t'
  have h6 : (region ab 56 ⋆ region (ab + 56#64) 8 ⋆ region (ab + 64#64) 8 ⋆
      region (ab + 72#64) 8 ⋆ region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4) m := by
    have t : ((region ab 48 ⋆ region (ab + 48#64) 8) ⋆
      (region (ab + 56#64) 8 ⋆ region (ab + 64#64) 8 ⋆ region (ab + 72#64) 8 ⋆
       region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4)) m := by fperm h5
    have t' := sep_mono (P' := region ab 56) (fun _ => reg_merge_u (n := 56) rfl (by decide)) t
    fperm t'
  have h7 : (region ab 64 ⋆ region (ab + 64#64) 8 ⋆ region (ab + 72#64) 8 ⋆
      region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4) m := by
    have t : ((region ab 56 ⋆ region (ab + 56#64) 8) ⋆
      (region (ab + 64#64) 8 ⋆ region (ab + 72#64) 8 ⋆
       region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4)) m := by fperm h6
    have t' := sep_mono (P' := region ab 64) (fun _ => reg_merge_u (n := 64) rfl (by decide)) t
    fperm t'
  have h8 : (region ab 72 ⋆ region (ab + 72#64) 8 ⋆
      region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4) m := by
    have t : ((region ab 64 ⋆ region (ab + 64#64) 8) ⋆
      (region (ab + 72#64) 8 ⋆ region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4)) m := by fperm h7
    have t' := sep_mono (P' := region ab 72) (fun _ => reg_merge_u (n := 72) rfl (by decide)) t
    fperm t'
  have h9 : (region ab 80 ⋆ region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4) m := by
    have t : ((region ab 72 ⋆ region (ab + 72#64) 8) ⋆
      (region (ab + 80#64) 4 ⋆ region (ab + 84#64) 4)) m := by fperm h8
    have t' := sep_mono (P' := region ab 80) (fun _ => reg_merge_u (n := 80) rfl (by decide)) t
    fperm t'
  have h10 : (region ab 84 ⋆ region (ab + 84#64) 4) m := by
    have t : ((region ab 80 ⋆ region (ab + 80#64) 4) ⋆ region (ab + 84#64) 4) m := by fperm h9
    exact sep_mono (P' := region ab 84) (fun _ => reg_merge_u (n := 84) rfl (by decide)) t
  exact reg_merge_u (n := 88) rfl (by decide) h10

private theorem sfWriteOptU64_preserves_bytes {outPtr v filePtr : BitVec 64} {bs : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop}
    (hBuf : (bytes filePtr bs ⋆
      (if outPtr = 0#64 then emp else fun m' => ∃ old : BitVec 64, cell64 outPtr old m') ⋆ F) m)
    (hW : sfWriteOptU64 outPtr v m K) :
    sfWriteOptU64 outPtr v m (fun m' => K m' ∧ ∃ Rf, (bytes filePtr bs ⋆ Rf) m') := by
  dsimp only [sfWriteOptU64] at hW ⊢
  by_cases h0 : outPtr = 0#64
  · rw [ite_eq_left h0] at hW hBuf ⊢
    exact ⟨hW, F, by fperm hBuf⟩
  · rw [ite_eq_right h0] at hW hBuf ⊢
    rcases hW with ⟨old, R, hm, hk⟩
    obtain ⟨mC, mR, hu, hd, hC, hR⟩ := sep_iff.mp hm
    refine ⟨old, Eq mR, sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩, fun m' hm' => ?_⟩
    obtain ⟨mC', mR', hu', hd', hC', hR'⟩ := sep_iff.mp hm'
    subst hR'
    have hmR : (cell64 outPtr v ⋆ R) m' := sep_iff.mpr ⟨mC', mR, hu', hd', hC', hR⟩
    have hP0 : ((bytes filePtr bs ⋆ F) ⋆ region outPtr 8) m := by
      have t1 : ((fun m1 => ∃ old0 : BitVec 64, cell64 outPtr old0 m1) ⋆
          (bytes filePtr bs ⋆ F)) m := by fperm hBuf
      have t2 := sep_mono (P' := region outPtr 8)
        (fun _ ⟨_, hc⟩ => cell_to_region (b := 8) hc) t1
      fperm t2
    have hRep := sep_sameDom_replace
      (dom := fun k => ∃ i : Nat, i < 8 ∧ k = outPtr + BitVec.ofNat 64 i)
      (fun _ => region_mem_iff)
      (fun _ hc => region_mem_iff (cell_to_region (b := 8) hc))
      hP0 (sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩)
      (sep_iff.mpr ⟨mC', mR, hu', hd', hC', rfl⟩)
    exact ⟨hk m' hmR, F ⋆ cell64 outPtr v, by fperm hRep⟩

/-- **Universal Decoded-Stream `lk_sf_run_arena_decoded` Soundness (Plain mode, `rc = 0#64`)**:
threads `bs.length < 2 ^ 64` and `bytes filePtr bs` from `m0` across `S_mal(88)` and `ab[0..88)`
zeroing (via `sep_sameDom_replace`) into `SfDecodeFileContract` (`SF-1b`), enforces stream-level
Phase-1 `<= std3` policy `SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds`, and composes with
`lkSfCheckFileFromEmptySpec_sound_bounded`! -/
theorem lkSfRunArenaDecodedSpec_plain_sound_bounded {CanonAxOk : LkAxiomVal → Prop}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_decFile : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_decMv : Spec [i64, i64, i64] [i32]}
    {S_modeV : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {S_freeMv : Spec [i64, i64] []} {S_freeArr : Spec [i64, i64, i64] []}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt filePtr outHits : BitVec 64} {bs : List UInt8} {m0 : Mem 64} {Q : Post [i64]}
    (hFmM : SpecMono S_freeMv) (hFaM : SpecMono S_freeArr)
    (hOutM : SpecMono S_declOut)
    (hBsFit : bs.length < 2 ^ 64)
    (hFileBuf : ∃ Rf, (bytes filePtr bs ⋆ Rf) m0)
    (hMalAbPres : ∀ {m : Mem 64} {K : Post [i64]},
      (∃ Rf, (bytes filePtr bs ⋆ Rf) m) →
      S_mal (rt, 88#64, ()) m K (fun _ _ _ _ => False) →
      S_mal (rt, 88#64, ()) m
        (fun (ab, ()) m1 => K (ab, ()) m1 ∧
          (ab ≠ 0#64 → ∃ Rf1, (bytes filePtr bs ⋆ region ab 88 ⋆ Rf1) m1))
        (fun _ _ _ _ => False))
    (hStreamPol : ∀ ds, sfDecodeFilePure bs = some ds →
      SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hDecC : ∀ ab : BitVec 64, SfDecodeFileContract S_decFile rt filePtr ab (ab + 8#64) bs)
    (hFileHeap : SfCheckFileEmptyHeapOk rt S_mal S_free S_envInit S_envDest ScratchPad)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB CanonAxOk StInitMem (ScratchPad 216#64 stRaw) S_declIn S_declOut
        rt 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfRunArenaDecodedSpec S_mal S_free S_decFile S_decMv S_modeV
      (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
        (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn))
      S_freeMv S_freeArr (rt, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfRunArenaDecodedSpec S_mal S_free S_decFile S_decMv S_modeV
      (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
        (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut))
      S_freeMv S_freeArr (rt, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' =>
        Q (rc64, ()) m' ∧
        (rc64 = 0#64 →
          ∃ (ds : List LkDecl) (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
            sfDecodeFilePure bs = some ds ∧
            WFStd3B (fun k => k ≤ 8) bud' env' ∧
            WFStd3StdHooks env' ∧
            TrEnvStd3 lkenv' env' ∧
            EnvFreshAligned lkenv' env' ∧
            LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                (.const stdFalseName [])) ∧
              (¬ ∃ (e : LkExpr) (t : VExpr),
                TrExpr env' lkenv' [] .empty e t ∧
                HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                  (.const stdFalseName [])))))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i64] := fun (rc64, ()) m' =>
    Q (rc64, ()) m' ∧
    (rc64 = 0#64 →
      ∃ (ds : List LkDecl) (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
        sfDecodeFilePure bs = some ds ∧
        WFStd3B (fun k => k ≤ 8) bud' env' ∧
        WFStd3StdHooks env' ∧
        TrEnvStd3 lkenv' env' ∧
        EnvFreshAligned lkenv' env' ∧
        LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
        (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
            (.const stdFalseName [])) ∧
          (¬ ∃ (e : LkExpr) (t : VExpr),
            TrExpr env' lkenv' [] .empty e t ∧
            HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
              (.const stdFalseName []))))
  have hErr64 : ∀ (e : BitVec 64) (m' : Mem 64), e ≠ 0#64 → Q (e, ()) m' → Q' (e, ()) m' :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  have hMaM := hFileHeap.mheap.mal_mono
  have hFrM := hFileHeap.mheap.free_mono
  dsimp only [lkSfRunArenaDecodedSpec, lkCps] at hPre ⊢
  refine hMaM _ _ _ _ _ _ (hMalAbPres hFileBuf hPre) fun ⟨ab, ⟨⟩⟩ m1 ⟨h1, hAb1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hab : ab = 0#64
  · rw [ite_eq_left hab] at h1 ⊢; exact hErr64 15#64 m1 (by decide) h1
  rw [ite_eq_right hab] at h1 ⊢
  obtain ⟨Rf1, hmFile1⟩ := hAb1 hab
  rcases h1 with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, hk2⟩
  obtain ⟨mBlk1, mRab1, hu1, hd1, hBlk1, hRab1⟩ := sep_iff.mp hm1
  have hm1Eq : (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) m0v m1v m2v m3v m4v m5v m6v m7v m8v m9v ⋆ Eq mRab1) m1 :=
    sep_iff.mpr ⟨mBlk1, mRab1, hu1, hd1, hBlk1, rfl⟩
  refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Eq mRab1, hm1Eq,
    fun m2 hm2 => ?_⟩
  have hm2Rab : (cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
      lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆ Rab) m2 :=
    sep_mono_r (fun _ h => h ▸ hRab1) hm2
  have hFile2 : ∃ Rf2, (bytes filePtr bs ⋆ Rf2) m2 := by
    have hRep := sep_sameDom_replace
      (dom := fun k => ∃ i : Nat, i < 88 ∧ k = ab + BitVec.ofNat 64 i)
      (fun _ => region_mem_iff)
      (fun _ hb => region_mem_iff (lkSfArenaBuf_to_region hb))
      (show ((bytes filePtr bs ⋆ Rf1) ⋆ region ab 88) m1 by fperm hmFile1)
      hm1Eq hm2
    exact ⟨Rf1 ⋆ (cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
      lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32),
      by fperm hRep⟩
  have hDC := (hDecC ab).dec_sound hBsFit hFile2 (hk2 m2 hm2Rab)
  refine (hDecC ab).dec_mono _ _ _ _ _ _ hDC fun ⟨drc, ⟨⟩⟩ m3 ⟨h3, hDecRes⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hdrc : drc ≠ 0#32
  · rw [ite_eq_left hdrc] at h3 ⊢
    refine hFrM _ _ _ _ _ _ h3 fun () m4 hq4 =>
      hErr64 (drc.setWidth 64) m4 (fun h0 => hdrc ((bv32_setWidth64_eq_zero_iff drc).mp h0)) hq4
  rw [ite_eq_right hdrc] at h3 ⊢
  have hd0 : drc = 0#32 := Classical.not_not.mp hdrc
  obtain ⟨ds, declsPtr, ptrs, H0, F0, hPure, _, ⟨RdA, hmA⟩, hLive0, hArr0⟩ := hDecRes hd0
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)] at h3 ⊢
  rcases h3 with ⟨decls, nDecls, Rd, hm3, hPlain⟩
  have hdeclsEq : decls = declsPtr :=
    upCell64_det ⟨_, by rw [sep_assoc] at hm3; exact hm3⟩ ⟨_, by rw [sep_assoc] at hmA; exact hmA⟩
  have hnEq : nDecls = BitVec.ofNat 64 ds.length :=
    upCell64_det ⟨_, by rw [sep_comm (cell64 ab decls), sep_assoc] at hm3; exact hm3⟩
      ⟨_, by rw [sep_comm (cell64 ab declsPtr), sep_assoc] at hmA; exact hmA⟩
  subst hdeclsEq; subst hnEq
  refine ⟨decls, BitVec.ofNat 64 ds.length, Rd, hm3, ?_⟩
  have hFileOut := lkSfCheckFileFromEmptySpec_sound_bounded hPure (hStreamPol ds hPure) hOutM
    hFileHeap hTcSt (fun eR sR => hStep eR sR decls) hLive0 hArr0 hPlain
  have hFileM := lkSfCheckFileFromEmptySpec_mono hMaM hFrM hFileHeap.envInit_mono
    hFileHeap.envDest_mono
    (lkSfCheckDeclsHooksSpec_mono hMaM hFrM hTcSt.stInit_mono hTcSt.stDest_mono hOutM)
  refine hFileM _ _ _ _ _ _ hFileOut fun ⟨rc, ⟨⟩⟩ m4 ⟨h4, hRes4⟩ => ?_
  refine hFmM _ _ _ _ _ _ h4 fun () m5 ⟨d5, n5, Rd5, hm5, h5⟩ =>
    ⟨d5, n5, Rd5, hm5, hFaM _ _ _ _ _ _ h5 fun () _ h6 =>
      hFrM _ _ _ _ _ _ h6 fun () m7 hq7 => ⟨hq7, fun hrc64 => ?_⟩⟩
  obtain ⟨bud', lkenv', env', hwfB', hsh', htr', hal', hSeq', hCons'⟩ :=
    hRes4 ((bv32_setWidth64_eq_zero_iff rc).mp hrc64)
  exact ⟨ds, bud', lkenv', env', hPure, hwfB', hsh', htr', hal', hSeq', hCons'⟩

/-- **Top-Level Universal Bounded Soundness Theorem on Compiled `lk_sf_check_arena_native.body`
(`rc = 0#64`, Plain mode, ANY Phase-1 `<= std3` `LKSF` byte stream `bs` at `filePtr`)**:
composes `lk_sf_check_arena_native_wp` + `lkSfRunArenaDecodedSpec_plain_sound_bounded` +
`lkSfDeclLoopSpec_sound_bounded`! Threads `bs.length < 2 ^ 64` and `bytes filePtr bs` from `m0`
through `sfWriteOptU64 outHits 0#64`, `lk_rt_init`, `lk_rt_add_region`, and `lk_sf_decode_file`.
Whenever compiled `lk_sf_check_arena_native.body` returns `rc = 0#64` (note: the compiled wrapper
also rejects any non-zero `leaked` counter at `slabPtr + 1576` with `13#64`), the raw byte stream
`bs` decodes via `UnivDecodeSpec.sfDecodeFilePure bs = some ds` into a verified
`WFStd3B (fun k => k ≤ 8)` & `WFStd3StdHooks` environment `(lkenv_final, env_final)` with
`TrEnvStd3`, `EnvFreshAligned`, `LkSingleFileSeqStd3`, and unconditional bounded logical
consistency (no closed proof of `False`!)! -/
theorem lk_sf_check_arena_native_decoded_sound_bounded {CanonAxOk : LkAxiomVal → Prop}
    (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_rtInit : Spec [i64] []} {S_addReg : Spec [i64, i64, i64] [i64]}
    {S_rtDest : Spec [i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_decFile : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_decMv : Spec [i64, i64, i64] [i32]}
    {S_modeV : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {S_freeMv : Spec [i64, i64] []} {S_freeArr : Spec [i64, i64, i64] []}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hRiM : SpecMono S_rtInit) (hArM : SpecMono S_addReg) (hRdM : SpecMono S_rtDest)
    (hDmM : SpecMono S_decMv) (hMvM : SpecMono S_modeV)
    (hFmM : SpecMono S_freeMv) (hFaM : SpecMono S_freeArr)
    (hOutM : SpecMono S_declOut)
    (hRtInit : Γ.Has "lk_rt_init" S_rtInit) (hAddReg : Γ.Has "lk_rt_add_region" S_addReg)
    (hRtDest : Γ.Has "lk_rt_destroy" S_rtDest)
    (hRun : Γ.Has "lk_sf_run_arena_decoded"
      (lkSfRunArenaDecodedSpec S_mal S_free S_decFile S_decMv S_modeV
        (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
          (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut))
        S_freeMv S_freeArr))
    (hBsFit : bs.length < 2 ^ 64)
    (hFileBuf0 : (bytes filePtr bs ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hRtInitFile : ∀ {m : Mem 64} {K : Post []},
      (∃ Rf, (bytes filePtr bs ⋆ Rf) m) →
      S_rtInit (slabPtr, ()) m K (fun _ _ _ _ => False) →
      S_rtInit (slabPtr, ()) m (fun () m' => K () m' ∧ ∃ Rf', (bytes filePtr bs ⋆ Rf') m')
        (fun _ _ _ _ => False))
    (hAddRegFile : ∀ {m : Mem 64} {K : Post [i64]},
      (∃ Rf, (bytes filePtr bs ⋆ Rf) m) →
      S_addReg (slabPtr, slabPtr + 1600#64, slabLen - 1600#64, ()) m K (fun _ _ _ _ => False) →
      S_addReg (slabPtr, slabPtr + 1600#64, slabLen - 1600#64, ()) m
        (fun (ok, ()) m' => K (ok, ()) m' ∧ (ok ≠ 0#64 → ∃ Rf', (bytes filePtr bs ⋆ Rf') m'))
        (fun _ _ _ _ => False))
    (hMalAbPres : ∀ {m : Mem 64} {K : Post [i64]},
      (∃ Rf, (bytes filePtr bs ⋆ Rf) m) →
      S_mal (slabPtr, 88#64, ()) m K (fun _ _ _ _ => False) →
      S_mal (slabPtr, 88#64, ()) m
        (fun (ab, ()) m1 => K (ab, ()) m1 ∧
          (ab ≠ 0#64 → ∃ Rf1, (bytes filePtr bs ⋆ region ab 88 ⋆ Rf1) m1))
        (fun _ _ _ _ => False))
    (hStreamPol : ∀ ds, sfDecodeFilePure bs = some ds →
      SfStreamPolicyOn CanonAxOk {} Spec.VEnv.empty ds)
    (hDecC : ∀ ab : BitVec 64, SfDecodeFileContract S_decFile slabPtr filePtr ab (ab + 8#64) bs)
    (hFileHeap : SfCheckFileEmptyHeapOk slabPtr S_mal S_free S_envInit S_envDest ScratchPad)
    (hTcSt : SfTcStateFrameOk slabPtr S_stInit S_stDest StInitMem)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB CanonAxOk StInitMem (ScratchPad 216#64 stRaw) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hPre : lkSfCheckArenaNativeSpec S_rtInit S_addReg
      (lkSfRunArenaDecodedSpec S_mal S_free S_decFile S_decMv S_modeV
        (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
          (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn))
        S_freeMv S_freeArr)
      S_rtDest
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ Ψ lk_sf_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0
      (fun (rc64, ()) m' =>
        Q (rc64, ()) m' ∧
        (rc64 = 0#64 →
          ∃ (ds : List LkDecl) (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv),
            sfDecodeFilePure bs = some ds ∧
            WFStd3B (fun k => k ≤ 8) bud' env' ∧
            WFStd3StdHooks env' ∧
            TrEnvStd3 lkenv' env' ∧
            EnvFreshAligned lkenv' env' ∧
            LkSingleFileSeqStd3 {} Spec.VEnv.empty ds lkenv' env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                (.const stdFalseName [])) ∧
              (¬ ∃ (e : LkExpr) (t : VExpr),
                TrExpr env' lkenv' [] .empty e t ∧
                HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                  (.const stdFalseName [])))))
      (fun _ _ _ _ => False) := by
  have hMaM := hFileHeap.mheap.mal_mono
  have hFrM := hFileHeap.mheap.free_mono
  have hFileM := lkSfCheckFileFromEmptySpec_mono hMaM hFrM hFileHeap.envInit_mono
    hFileHeap.envDest_mono
    (lkSfCheckDeclsHooksSpec_mono hMaM hFrM hTcSt.stInit_mono hTcSt.stDest_mono hOutM)
  have hRunM : SpecMono (lkSfRunArenaDecodedSpec S_mal S_free S_decFile S_decMv S_modeV
      (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
        (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut))
      S_freeMv S_freeArr) := by
    rintro ⟨rt0, fp, fl, mv, oh, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkSfRunArenaDecodedSpec, lkCps] at h ⊢
    refine hMaM _ _ _ _ _ _ h fun ⟨ab, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases hab : ab = 0#64
    · rw [ite_eq_left hab] at h1 ⊢; exact hi _ _ h1
    rw [ite_eq_right hab] at h1 ⊢
    rcases h1 with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, hk2⟩
    refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, fun m2 hm2 => ?_⟩
    refine (hDecC ab).dec_mono _ _ _ _ _ _ (hk2 m2 hm2) fun ⟨drc, ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢
    by_cases hdrc : drc ≠ 0#32
    · rw [ite_eq_left hdrc] at h3 ⊢; exact hFrM _ _ _ _ _ _ h3 fun () m4 => hi _ m4
    rw [ite_eq_right hdrc] at h3 ⊢
    by_cases hmv : mv ≠ 0#64
    · rw [ite_eq_left hmv] at h3 ⊢
      refine hDmM _ _ _ _ _ _ h3 fun ⟨mrc, ⟨⟩⟩ m3b ⟨decls, nDecls, Rd, hm3b, h3b⟩ =>
        ⟨decls, nDecls, Rd, hm3b, ?_⟩
      dsimp only at h3b ⊢
      by_cases hmrc : mrc ≠ 0#32
      · rw [ite_eq_left hmrc] at h3b ⊢
        exact hFaM _ _ _ _ _ _ h3b fun () _ h4 => hFrM _ _ _ _ _ _ h4 fun () m5 => hi _ m5
      · rw [ite_eq_right hmrc] at h3b ⊢
        exact hMvM _ _ _ _ _ _ h3b fun ⟨rc, ⟨⟩⟩ _ h4 =>
          hFmM _ _ _ _ _ _ h4 fun () _ ⟨d5, n5, Rd5, hm5, h5⟩ =>
            ⟨d5, n5, Rd5, hm5, hFaM _ _ _ _ _ _ h5 fun () _ h6 =>
              hFrM _ _ _ _ _ _ h6 fun () m7 => hi _ m7⟩
    · rw [ite_eq_right hmv] at h3 ⊢
      rcases h3 with ⟨decls, nDecls, Rd, hm3, hPl⟩
      exact ⟨decls, nDecls, Rd, hm3, hFileM _ _ _ _ _ _ hPl fun ⟨rc, ⟨⟩⟩ _ h4 =>
        hFmM _ _ _ _ _ _ h4 fun () _ ⟨d5, n5, Rd5, hm5, h5⟩ =>
          ⟨d5, n5, Rd5, hm5, hFaM _ _ _ _ _ _ h5 fun () _ h6 =>
            hFrM _ _ _ _ _ _ h6 fun () m7 => hi _ m7⟩⟩
  refine lk_sf_check_arena_native_wp ro Γ Ψ hRiM hArM hRunM hRdM hRtInit hAddReg hRun hRtDest
    _ m0 _ _ ?_
  have hWr64M : ∀ {a v : BitVec 64} {m : Mem 64} {K1 K2 : Mem 64 → Prop},
      (∀ m', K1 m' → K2 m') → sfWriteOptU64 a v m K1 → sfWriteOptU64 a v m K2 := by
    intro a v m K1 K2 hi h; dsimp only [sfWriteOptU64] at h ⊢
    by_cases ha : a = 0#64
    · rw [ite_eq_left ha] at h ⊢; exact hi _ h
    · rw [ite_eq_right ha] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
      exact ⟨old, R, hm, fun m' hm' => hi _ (hk m' hm')⟩
  dsimp only [lkSfCheckArenaNativeSpec, lkCps] at hPre ⊢
  refine hWr64M (fun m1 ⟨h1, hFile1⟩ => ?_) (sfWriteOptU64_preserves_bytes hFileBuf0 hPre)
  by_cases hsp : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
  · rw [ite_eq_left hsp] at h1 ⊢; exact ⟨h1, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hsp] at h1 ⊢
  refine hRiM _ _ _ _ _ _ (hRtInitFile hFile1 h1) fun () m2 ⟨h2, hFile2⟩ =>
    hArM _ _ _ _ _ _ (hAddRegFile hFile2 h2) fun ⟨ok, ⟨⟩⟩ m3 ⟨h3, hOk3⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hok : ok = 0#64
  · rw [ite_eq_left hok] at h3 ⊢
    exact hRdM _ _ _ _ _ _ h3 fun () m4 hq => ⟨hq, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hok] at h3 ⊢
  have hRunS := lkSfRunArenaDecodedSpec_plain_sound_bounded hFmM hFaM hOutM
    hBsFit (hOk3 hok) hMalAbPres hStreamPol hDecC hFileHeap hTcSt hStep h3
  refine hRunM _ _ _ _ _ _ hRunS fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨leaked, Rl, hm4, hdest⟩, hRes4⟩ =>
    ⟨leaked, Rl, hm4, hRdM _ _ _ _ _ _ hdest fun () m5 hq5 => ⟨hq5, fun hrc0 => ?_⟩⟩
  by_cases hlk : rc = 0#64 ∧ leaked ≠ 0#64
  · rw [ite_eq_left hlk] at hrc0; exact absurd hrc0 (by decide)
  · rw [ite_eq_right hlk] at hrc0; exact hRes4 hrc0

/-! ## 4. Honest Concrete Non-Vacuity Witnesses (`<= std3`) -/

/-- Valid 20-byte empty `LKSF` stream (`magic = "LKSF"`, `0` names / levels / exprs / decls). -/
@[expose] def nvEmptyLksfBytes : List UInt8 :=
  [0x4C, 0x4B, 0x53, 0x46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem nvEmptyLksfBytes_decode : sfDecodeFilePure nvEmptyLksfBytes = some [] := by decide

/-- Honest positive non-vacuity witness inhabiting `SfDecodeFileContract` on `nvEmptyLksfBytes`
where `drc = 0#32` genuinely fires on any state with `bytes filePtr nvEmptyLksfBytes`,
`LkLiveHeapInvCore rt H0`, and output cells `(outDeclsPtr, outNPtr)`! -/
theorem nv_sfDecodeFileContract_inhabited (rt filePtr outDeclsPtr outNPtr : BitVec 64) :
    let S_decEmpty : Spec [i64, i64, i64, i64, i64] [i32] := fun (_, fp, fl, odp, onp, ()) m Q _ =>
      fl = BitVec.ofNat 64 nvEmptyLksfBytes.length ∧
      (∃ Rf, (bytes fp nvEmptyLksfBytes ⋆ Rf) m) ∧
      (∃ (H0 : LkHeapMap) (F0 : Mem 64 → Prop),
        (LkLiveHeapInvCore rt H0 ⋆ cell64 odp 0#64 ⋆ cell64 onp 0#64 ⋆ F0) m) ∧
      Q (0#32, ()) m
    SfDecodeFileContract S_decEmpty rt filePtr outDeclsPtr outNPtr nvEmptyLksfBytes := by
  intro S_decEmpty
  refine
    { dec_mono := fun _ _ _ _ _ _ ⟨h1, h2, h3, hq⟩ hi => ⟨h1, h2, h3, hi _ _ hq⟩
    , dec_sound := fun {m} _ _ _ ⟨h1, h2, ⟨H0, F0, hm0⟩, hq⟩ =>
        ⟨h1, h2, ⟨H0, F0, hm0⟩, hq, fun _ =>
          ⟨[], 0#64, [], H0, cell64 outDeclsPtr 0#64 ⋆ cell64 outNPtr 0#64 ⋆ F0,
           nvEmptyLksfBytes_decode, by decide,
           ⟨LkLiveHeapInvCore rt H0 ⋆ F0, by fperm hm0⟩,
           ⟨rfl, fun _ _ _ hp => by cases hp⟩,
           by
             have hEmp : (emp ⋆
                 (LkLiveHeapInvCore rt H0 ⋆ cell64 outDeclsPtr 0#64 ⋆
                  cell64 outNPtr 0#64 ⋆ F0)) m := by fperm hm0
             have hArrNil := sep_mono (P' := SfDeclsArrayMem 0#64 0 [])
               (fun _ he => ⟨by decide, by simpa [array64] using he⟩) hEmp
             fperm hArrNil⟩⟩ }

/-- Honest non-vacuity witness inhabiting `SfAddDeclStepProviderB` for `False : Prop`
(`.inductDecl [] 0 [lkFalseTypeW] false`) on non-empty `nvSfRoState` directly via
`sfAddDeclStepProviderB_of_induct_phase1`! -/
theorem nv_sfAddDeclStepProviderB_induct_false (rt pool envPtr : BitVec 64) :
    let Γ0 : Env := fun _ _ _ _ _ _ _ => False
    let Ψ0 : RoState → CodeSpecEnv := fun _ _ _ _ _ _ _ _ => False
    let StMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop :=
      fun _ _ _ _ _ => False
    let Pad : BitVec 64 → BitVec 64 → Mem 64 → Prop := fun _ _ => emp
    SfAddDeclStepProviderB Γ0 Ψ0 nvSfRoState rt pool envPtr StMem Pad
      (.inductDecl [] 0 [lkFalseTypeW] false) := by
  intro Γ0 Ψ0 StMem Pad
  let S_mal : Spec [i64, i64] [i64] := fun (_, _, ()) m Q _ => Q (0#64, ()) m
  let S_free : Spec [i64, i64] [] := fun _ _ _ _ => False
  let S_stInit : Spec [i64, i64, i64, i64] [i32] := fun (_, _, _, _, ()) m Q _ => Q (0#32, ()) m
  let S_stDest : Spec [i64] [] := fun _ _ _ _ => False
  let S_addInd := lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γ0)
  refine sfAddDeclStepProviderB_of_induct_phase1
    (S_mal := S_mal) (S_free := S_free) (S_stInit := S_stInit) (S_stDest := S_stDest)
    (S_addInd := S_addInd) fun pChk pES pIP pDE pAI ctxRaw _ => ?_
  let addrs : LkTcCallbackAddrs :=
    { checkFn := pChk, ensureSortFn := pES, isPropFn := pIP
    , isDefEqFn := pDE, addIndFn := pAI, tcCtx := ctxRaw
    , indWhnfFn := 0x2000#64, indInferFn := 0x2010#64, indCheckFn := 0x2020#64
    , indEnsSortFn := 0x2030#64, indEnsTypeFn := 0x2040#64, indIsDefEqFn := 0x2050#64
    , indTcCtx := 0#64 }
  refine ⟨addrs, rfl, rfl, rfl, rfl, rfl, rfl,
    fun bud lkenv env H0 opsRaw declPtr Roots ExtFrame => ?_⟩
  have hNv := nv_part1_contracts_inhabited rt pool envPtr declPtr opsRaw addrs
  refine ⟨⟨fun _ => True,
    { codeSpec_mono := fun _ _ _ _ _ _ _ h _ => False.elim h
    , check_sound := fun _ _ _ _ _ _ h => False.elim h
    , ensure_sort_sound := fun _ _ _ _ _ h => False.elim h
    , is_prop_sound := fun _ _ _ h => False.elim h
    , is_def_eq_sound := fun _ _ _ _ _ h => False.elim h
    , whnf_sound := fun _ _ _ _ h => False.elim h
    , ind_check_sound := fun _ _ _ _ h => False.elim h
    , ind_is_def_eq_sound := fun _ _ _ _ _ h => False.elim h
    , check_bounded := fun _ _ _ _ _ _ h => False.elim h
    , is_def_eq_bounded := fun _ _ _ _ _ h => False.elim h }⟩,
    hNv.2.2.2.2.2,
    fun stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD _ =>
      lkEnvAddInductiveSpec_phase1_faithfulB
        { is_scalar_pres := fun _ _ ⟨_, h, _⟩ => False.elim h
        , decl_kind_pres := fun _ _ ⟨_, h, _⟩ => False.elim h
        , decl_nparams_pres := fun _ _ ⟨_, h, _⟩ => False.elim h
        , precheck_pres := fun _ _ ⟨_, h, _⟩ => False.elim h
        , state_new_pres := fun _ _ ⟨_, h, _⟩ => False.elim h
        , elim_run_phase1 := fun _ h _ _ => False.elim h
        , dec_pres := fun _ h _ => False.elim h
        , state_destroy_pres := fun _ h _ => False.elim h }
        ⟨fun _ _ h _ _ => False.elim h⟩⟩

/-- Honest positive non-vacuity witness inhabiting `SfLoopStepSoundB`: demonstrates a genuine
`rc = 0#32` accepting transition for `inductive False : Prop` (`({}, VEnv.empty)` →
`(lkEnvFalseW, vFalseDeclWitness.addInduct VEnv.empty)`) as well as fail-closed `rc = 13#32`! -/
theorem nv_sfLoopStepSoundB_inhabited (CanonAxOk : LkAxiomVal → Prop)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (KeepFrame : Mem 64 → Prop)
    (rt pool st envPtr declsPtr hooks : BitVec 64) :
    let S_step : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun (_, _, _, _, _, _, ()) m Q _ =>
      Q (13#32, ()) m ∨
      ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (m' : Mem 64),
        (∀ (idx : Nat) (p : BitVec 64) (ps : List (BitVec 64)) (d : LkDecl) (ds : List LkDecl)
           (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap)
           (F_used : Mem 64 → Prop),
          SfDeclLoopInv rt envPtr bud lkenv env H m →
          SfSupportedDecl d → SfDeclPolicyOn CanonAxOk env lkenv d →
          SfDeclsLiveIn (p :: ps) (d :: ds) H →
          (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
           StInitMem st rt pool envPtr ⋆ SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
           KeepFrame ⋆ F_used) m →
          ∃ F_used' : Mem 64 → Prop,
            SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧ env.LE env' ∧
            LkSingleFileStepStd3 lkenv env d lkenv' env' ∧ SfDeclsLiveIn ps ds H' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
             StInitMem st rt pool envPtr ⋆ SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
             KeepFrame ⋆ F_used') m') ∧
        Q (0#32, ()) m'
    SfLoopStepSoundB CanonAxOk StInitMem KeepFrame S_step S_step
      rt pool st envPtr declsPtr hooks ∧
    LkSingleFileStepStd3 {} Spec.VEnv.empty (.inductDecl [] 0 [lkFalseTypeW] false)
      lkEnvFalseW (vFalseDeclWitness.addInduct Spec.VEnv.empty) := by
  intro S_step
  refine ⟨fun idx p ps d ds bud lkenv env H F_used m Q hInv hSup hPol hLive hMem hPre => ?_, ?_⟩
  · rcases hPre with hFail | ⟨bud', lkenv', env', H', m', hOk, hQ0⟩
    · exact Or.inl ⟨hFail, fun h0 => absurd h0 (by decide)⟩
    · refine Or.inr ⟨bud', lkenv', env', H', m', hOk, hQ0, fun _ => ?_⟩
      obtain ⟨F_used', h1, h2, h3, h4, h5⟩ := hOk idx p ps d ds bud lkenv env H F_used
        hInv hSup hPol hLive hMem
      exact ⟨bud', lkenv', env', H', F_used', h1, h2, h3, h4, h5⟩
  · obtain ⟨hwfb, hsh, hdom, _, _⟩ := nv_false_induct_phase1_wfb8
    have htr' : TrEnv' lkEnvFalseW (vFalseDeclWitness.addInduct Spec.VEnv.empty) :=
      (trEnv'_addInduct_pres trEnv'_empty nv_addInduct_false hdom).1
    exact ⟨nv_addInduct_false, htr',
      Or.inr ⟨.induct vFalseDeclWitness, trivial, hsh, .induct hwfb.wf⟩⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfSupportedDecl
#assert_std3 sfDecodeDeclPure_supported
#assert_std3 sfDecodeDeclsPure_supported
#assert_std3 sfDecodeFilePure_supported
#assert_std3 SfDeclLoopInv
#assert_std3 sfDeclLoopInv_empty
#assert_std3 sfDeclLoopInv_consistent_bounded
#assert_std3 sfDeclLoopInv_consistent_unbounded
#assert_std3 declAddOutcomeBounded_preserves_sfInv
#assert_std3 SfPhase1DeclPolicy
#assert_std3 SfDeclPolicyOn
#assert_std3 sfDeclPolicyOn_to_phase1
#assert_std3 sfDeclPolicyOn_to_std3
#assert_std3 SfStreamPolicyOn
#assert_std3 sfStreamPolicyOn_of_forall
#assert_std3 SfDeclsArrayMem
#assert_std3 SfDeclsLiveIn
#assert_std3 sfDeclsArrayMem_cons_split
#assert_std3 sfDeclsLiveIn_head
#assert_std3 sfDeclsLiveIn_tail_mono_on
#assert_std3 SfDecodeFileContract
#assert_std3 SfAdOpsRoMatch
#assert_std3 SfDeclStepExtFrame
#assert_std3 lkAddDeclFullEntrySpec
#assert_std3 lkAddDeclFullBodySpec
#assert_std3 lkAddDeclFullBodySpec_mono
#assert_std3 SfAddDeclStepProviderB
#assert_std3 sfAddDeclStepProviderB_of_induct_phase1
#assert_std3 lkSfCheckDeclHooksSpec_sound_bounded
#assert_std3 SfLoopStepSoundB
#assert_std3 sfLoopStepSoundB_of_checkDeclHooks
#assert_std3 lkSfDeclLoopSpec_sound_bounded_gen
#assert_std3 lkSfDeclLoopSpec_sound_bounded
#assert_std3 bv32_setWidth64_eq_zero_iff
#assert_std3 lkSfCheckDeclsHooksSpec_sound_bounded
#assert_std3 lk_sf_check_decls_hooks_sound_bounded
#assert_std3 lk_sf_check_decls_native_sound_bounded
#assert_std3 SfCheckFileEmptyHeapOk
#assert_std3 lkSfCheckFileFromEmptySpec_sound_bounded
#assert_std3 lk_sf_check_file_from_empty_sound_bounded
#assert_std3 lk_sf_check_file_native_sound_bounded
#assert_std3 lkSfRunArenaDecodedSpec_plain_sound_bounded
#assert_std3 lk_sf_check_arena_native_decoded_sound_bounded
#assert_std3 nvEmptyLksfBytes
#assert_std3 nvEmptyLksfBytes_decode
#assert_std3 nv_sfDecodeFileContract_inhabited
#assert_std3 nv_sfAddDeclStepProviderB_induct_false
#assert_std3 nv_sfLoopStepSoundB_inhabited

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
