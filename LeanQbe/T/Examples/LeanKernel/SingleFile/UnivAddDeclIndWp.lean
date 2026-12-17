/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
import LeanQbe.T.Logic.MemLemmas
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
   `sfDecodeFilePure_supported`)**: every declaration decoded by `sfDecodeFilePure` belongs to
   `{axDecl, defnDecl, thmDecl, quotDecl, inductDecl}`.
2. **Unified Threaded Loop Invariant (`SfDeclLoopInv`)**: threads `(bud, lkenv, env, H)` with
   `WFStd3B (fun k => k ≤ 8) bud env`, `WFStd3StdHooks env`, `env.WFStd3`, `TrEnvStd3 lkenv env`,
   `EnvFreshAligned lkenv env`, `Spec.VEnv.empty.LE env`, `LkLiveHeapInv rt H m`, and
   `SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr lkenv m` (containing `lkEnvLiveMem`), plus
   unconditional bounded consistency (`sfDeclLoopInv_consistent_bounded`, `0` extra hyps beyond
   `std3`!) and unbounded consistency (`sfDeclLoopInv_consistent_unbounded`).
3. **Wave-C Pluggable Interfaces**:
   - `SfDeclPolicyOn` (`SF-1a` `UnivCanonAxiomsWp` plug point on `.axDecl`),
   - `SfDeclsArrayLive` & `SfDecodeFileContract` (`SF-1b` `UnivDecodeHelpersWp` plug point),
   - `SfAddDeclStepProviderB` & `lkSfCheckDeclHooksSpec_sound_bounded` (`SF-2*` `EngineWpFullSound`
     + `SF-3a` `UnivAddDeclCoreWp` + Part-1 `addDeclPayloadB_induct_phase1` plug point).
4. **Universal Bounded Loop & Native Driver Soundness**:
   - **`lkSfDeclLoopSpec_sound_bounded_gen`** & **`lkSfDeclLoopSpec_sound_bounded`**: arbitrary
     `n : Nat` / `ds : List LkDecl` (`sfDecodeFilePure bs = some ds`), preserving `LkLiveHeapInv`
     and `lkEnvLiveMem` from empty initial environment to `env_final`,
   - **`lk_sf_check_decls_hooks_sound_bounded`** & **`lk_sf_check_decls_native_sound_bounded`**
     (compiled `Func.wpRoInd` returning `rc = 0#32` / `0#64` with live `LkLiveHeapInv` and
     `lkEnvLiveMem`),
   - **`lk_sf_check_file_from_empty_sound_bounded`**, **`lk_sf_check_file_native_sound_bounded`**,
     **`lkSfRunArenaDecodedSpec_plain_sound_bounded`**, and
     **`lk_sf_check_arena_native_decoded_sound_bounded`** (`rc = 0#64` on ANY decoded `LKSF` byte
     stream `bs` → `WFStd3B (fun k => k ≤ 8)` + unconditional unprovability of `False`!).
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

/-! ## 2. Wave-C Pluggable Policy (`SF-1a`), Decoder (`SF-1b`), & Decl Bridge (`SF-2*`/`SF-3a`) -/

/-- Wave-C plug point for **`SF-1a` (`UnivCanonAxiomsWp`)**: separates canonical `std3` axiom
acceptance (`CanonAxOk`) on `.axDecl` from non-axiom hook/safety policy, directly yielding
`Std3DeclPolicy env lkenv decl`. -/
structure SfDeclPolicyOn (CanonAxOk : LkAxiomVal → Prop) (env : Spec.VEnv) (lkenv : LkEnv)
    (decl : LkDecl) : Prop where
  canon_ax_sound : ∀ av, CanonAxOk av → Std3DeclPolicy env lkenv (.axDecl av)
  ax_ok : ∀ av, decl = .axDecl av → CanonAxOk av
  non_ax_ok : (∀ av, decl ≠ .axDecl av) → Std3DeclPolicy env lkenv decl

theorem sfDeclPolicyOn_to_std3 {CanonAxOk : LkAxiomVal → Prop} {env : Spec.VEnv} {lkenv : LkEnv}
    {decl : LkDecl} (h : SfDeclPolicyOn CanonAxOk env lkenv decl) :
    Std3DeclPolicy env lkenv decl := by
  cases decl with
  | axDecl av => exact h.canon_ax_sound av (h.ax_ok av rfl)
  | defnDecl _ | thmDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ | inductDecl _ _ _ _ =>
    exact h.non_ax_ok (fun _ hc => by cases hc)

/-- Live decoded declaration array invariant at `(declsPtr, idx)`: every remaining
`(ptrs[j], ds[j])` resides in `cell64 (declsPtr + (idx + j) * 8) ptrs[j]` AND realizes `ds[j]`
inside tracked `H`. -/
@[expose] def SfDeclsArrayLive (declsPtr : BitVec 64) (idx : Nat)
    (ptrs : List (BitVec 64)) (ds : List LkDecl) (H : LkHeapMap) (m : Mem 64) : Prop :=
  ptrs.length = ds.length ∧
  ∀ (j : Nat) (p : BitVec 64) (d : LkDecl),
    ptrs[j]? = some p → ds[j]? = some d →
    (∃ Rd, (cell64 (declsPtr + BitVec.ofNat 64 ((idx + j) * 8)) p ⋆ Rd) m) ∧
    LiveDeclIn H p d

theorem sfDeclsArrayLive_head {declsPtr p : BitVec 64} {idx : Nat}
    {ps : List (BitVec 64)} {d : LkDecl} {ds : List LkDecl} {H : LkHeapMap} {m : Mem 64}
    (h : SfDeclsArrayLive declsPtr idx (p :: ps) (d :: ds) H m) :
    (∃ Rd, (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ Rd) m) ∧
    LiveDeclIn H p d := by
  simpa using h.2 0 p d rfl rfl

/-- Footprint-scoped heap-monotonicity preservation for the tail of `SfDeclsArrayLive` across a
declaration step `LkHeapLeOn S H H'` (e.g., `H ⊆_heap H'` or dead-temp freeing outside `S`)! -/
theorem sfDeclsArrayLive_tail_mono_on {declsPtr p : BitVec 64} {idx : Nat}
    {ps : List (BitVec 64)} {d : LkDecl} {ds : List LkDecl}
    {S : BitVec 64 → Prop} {H H' : LkHeapMap} {m m' : Mem 64}
    (h : SfDeclsArrayLive declsPtr idx (p :: ps) (d :: ds) H m)
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hcov : ∀ q ∈ ps, S q)
    (hcells : ∀ (j : Nat) (q : BitVec 64), ps[j]? = some q →
      ∃ Rd, (cell64 (declsPtr + BitVec.ofNat 64 ((idx + 1 + j) * 8)) q ⋆ Rd) m') :
    SfDeclsArrayLive declsPtr (idx + 1) ps ds H' m' := by
  refine ⟨by simpa using h.1, fun j q d' hq hd' => ?_⟩
  have hprev := h.2 (j + 1) q d' (by simpa using hq) (by simpa using hd')
  exact ⟨hcells j q hq,
    liveDeclIn_mono_on hm hcl (hcov q (List.mem_of_getElem? hq)) hprev.2⟩

/-- Wave-C plug point for **`SF-1b` (`UnivDecodeHelpersWp`)**: specification contract for
`lk_sf_decode_file(rt, filePtr, fileLen, outDeclsPtr, outNPtr)` on a raw `LKSF` byte stream `bs`,
producing `sfDecodeFilePure bs = some ds` and `SfDeclsArrayLive` whenever `drc = 0#32`! -/
structure SfDecodeFileContract (S_decFile : Spec [i64, i64, i64, i64, i64] [i32])
    (rt filePtr outDeclsPtr outNPtr : BitVec 64) (bs : List UInt8) : Prop where
  dec_mono : SpecMono S_decFile
  dec_sound :
    ∀ {m : Mem 64} {Q : Post [i32]},
      S_decFile (rt, filePtr, BitVec.ofNat 64 bs.length, outDeclsPtr, outNPtr, ()) m Q
        (fun _ _ _ _ => False) →
      S_decFile (rt, filePtr, BitVec.ofNat 64 bs.length, outDeclsPtr, outNPtr, ()) m
        (fun (drc, ()) m' =>
          Q (drc, ()) m' ∧
          (drc = 0#32 →
            ∃ (ds : List LkDecl) (declsPtr : BitVec 64) (ptrs : List (BitVec 64))
              (H0 : LkHeapMap),
              sfDecodeFilePure bs = some ds ∧
              ds.length * 8 < 2 ^ 64 ∧
              (∃ Rd, (cell64 outDeclsPtr declsPtr ⋆
                cell64 outNPtr (BitVec.ofNat 64 ds.length) ⋆ Rd) m') ∧
              LkLiveHeapInv rt H0 m' ∧
              SfDeclsArrayLive declsPtr 0 ptrs ds H0 m'))
        (fun _ _ _ _ => False)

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

/-- Pure scratch-heap framing for `lk_sf_check_decl_hooks` (`40` B `ctxRaw` + `56` B `opsRaw`)
around `lk_env_add_decl` — ZERO typing, defeq, or `WFStd3` assumptions! -/
structure SfCheckDeclHooksHeapOk (ro : RoState)
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (rt st envPtr : BitVec 64) : Prop where
  mal_mono : SpecMono S_mal
  free_mono : SpecMono S_free
  st_env_cell :
    ∀ {H : LkHeapMap} {lkenv : LkEnv} {m : Mem 64} {e : BitVec 64} {R : Mem 64 → Prop},
      SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr lkenv m →
      (cell64 (st + 16#64) e ⋆ R) m → e = envPtr
  mal_ctx_ops_pres :
    ∀ {H : LkHeapMap} {lkenv : LkEnv} {sz : BitVec 64} {m : Mem 64} {Q : Post [i64]},
      SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr lkenv m →
      S_mal (rt, sz, ()) m Q (fun _ _ _ _ => False) →
      S_mal (rt, sz, ()) m
        (fun (p, ()) m' => Q (p, ()) m' ∧ SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr lkenv m')
        (fun _ _ _ _ => False)
  init_ctx_ops_to_opsDenEnv :
    ∀ {H : LkHeapMap} {lkenv : LkEnv}
      {ctxRaw opsRaw hooks pChk pES pIP pDE pAI : BitVec 64}
      {c0 c1 c2 c3 : BitVec 64} {c4 c5 : BitVec 32}
      {o0 o1 o2 o3 o4 o5 : BitVec 64} {o6 o7 : BitVec 32}
      {Rm : Mem 64 → Prop} {m2 m3 : Mem 64},
      SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr lkenv m2 →
      (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
       lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Rm) m2 →
      (lkSfCtxMem ctxRaw st hooks 0#64 0#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 →
      ∃ addrs : LkTcCallbackAddrs,
        addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
        addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
        sfOpsDenEnv (lkConcreteHeapDen rt) addrs opsRaw m3 envPtr lkenv
  free_ctx_ops_pres :
    ∀ {H' : LkHeapMap} {lkenv' : LkEnv} {p : BitVec 64} {m : Mem 64} {Q : Post []},
      SfLiveEnvMem (lkConcreteHeapDen rt) H' envPtr lkenv' m →
      S_free (rt, p, ()) m Q (fun _ _ _ _ => False) →
      S_free (rt, p, ()) m
        (fun () m' => Q () m' ∧ SfLiveEnvMem (lkConcreteHeapDen rt) H' envPtr lkenv' m')
        (fun _ _ _ _ => False)

/-- **Per-Step `AddDeclStepFaithfulB` Supplier (`SfAddDeclStepProviderB`)**:
the exact clean Wave-C plug point combining:
- `SF-2*` (`EngineWpFullSound`) → `TcSoundOpsB (fun k => k ≤ 8) bud`,
- `SF-3a` (`UnivAddDeclCoreWp`) → `AddDeclPayloadB` on `axDecl`/`defnDecl`/`thmDecl`/`quotDecl`,
- **Part 1 (`addDeclPayloadB_induct_phase1`)** → `AddDeclPayloadB false` on `inductDecl`,
- `SF-1a` (`UnivCanonAxiomsWp`) → `Std3DeclPolicy` on `.axDecl`! -/
@[expose] def SfAddDeclStepProviderB (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (rt pool envPtr : BitVec 64) : Prop :=
  ∀ (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap)
    (declPtr opsPtr : BitVec 64) (addrs : LkTcCallbackAddrs) (decl : LkDecl) (m3 : Mem 64),
    SfDeclLoopInv rt envPtr bud lkenv env H m3 →
    SfSupportedDecl decl →
    sfOpsDenEnv (lkConcreteHeapDen rt) addrs opsPtr m3 envPtr lkenv →
    ∃ lps : List LkName,
      Std3DeclPolicy env lkenv decl ∧
      AddDeclStepFaithfulB false bud Γext Ψ ro
        (sfOpsLkHeapDen (lkConcreteHeapDen rt) addrs opsPtr env lkenv lps)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m3

/-- **Single-Step `lkSfCheckDeclHooksSpec` → `DeclCicBridge.lk_env_add_decl_tr_cic_sound_bounded`
Soundness Bridge (`lkSfCheckDeclHooksSpec_sound_bounded`)**:
walks `lkSfCheckDeclHooksSpec` (`SingleFile/Wp.lean`), runs compiled `lk_env_add_decl.body` via
`lk_env_add_decl_tr_cic_sound_bounded` under `AddDeclStepFaithfulB false bud` + `Std3DeclPolicy`,
and proves that `rc = 0#32` preserves `SfDeclLoopInv` (`WFStd3B (≤ 8)`, `WFStd3StdHooks`,
`TrEnvStd3`, `EnvFreshAligned`, `LkLiveHeapInv`, `lkEnvLiveMem`) and produces
`LkSingleFileStepStd3`! -/
theorem lkSfCheckDeclHooksSpec_sound_bounded
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {rt pool st envPtr declPtr hooks : BitVec 64}
    {bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap}
    {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hHeap : SfCheckDeclHooksHeapOk ro S_mal S_free rt st envPtr)
    (hProv : SfAddDeclStepProviderB Γext Ψ ro rt pool envPtr)
    (hInv : SfDeclLoopInv rt envPtr bud lkenv env H m)
    (hSup : SfSupportedDecl decl)
    (hPre : lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullEntrySpec Γext Ψ ro)
      (rt, pool, st, declPtr, 1#32, hooks, ()) m Q (fun _ _ _ _ => False)) :
    lkSfCheckDeclHooksSpec ro S_mal S_free (lkAddDeclFullBodySpec Γext Ψ ro)
      (rt, pool, st, declPtr, 1#32, hooks, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap),
            SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
            env.LE env' ∧
            LkSingleFileStepStd3 lkenv env decl lkenv' env'))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap),
        SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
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
  have hEqEnv : envP = envPtr :=
    hHeap.st_env_cell hInv.2.2.2.2.2.2.2 (by rw [sep_assoc] at hm0; exact hm0)
  subst envP
  by_cases hbad : envPtr = 0#64 ∨ declPtr = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left hbad] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hbad] at hbr ⊢
  refine hHeap.mal_mono _ _ _ _ _ _ (hHeap.mal_ctx_ops_pres hInv.2.2.2.2.2.2.2 hbr)
    fun ⟨ctxRaw, ⟨⟩⟩ m1 ⟨h1, hLive1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hcx] at h1 ⊢
  refine hHeap.mal_mono _ _ _ _ _ _ (hHeap.mal_ctx_ops_pres hLive1 h1)
    fun ⟨opsRaw, ⟨⟩⟩ m2 ⟨h2, hLive2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h2 ⊢
    exact hHeap.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hop] at h2 ⊢
  rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hA, hB, hC, hD, hE, hm2, hk3⟩
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hA, hB, hC, hD, hE, hm2, fun m3 hm3 => ?_⟩
  obtain ⟨addrs, _, _, _, _, _, _, hOpsEnv3⟩ :=
    hHeap.init_ctx_ops_to_opsDenEnv hLive2 hm2 hm3
  obtain ⟨H3, hInv3H, hLive3⟩ := sfOpsDenEnv_to_liveEnvMem hOpsEnv3
  have hInv3 : SfDeclLoopInv rt envPtr bud lkenv env H3 m3 :=
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1, hInv3H, hLive3⟩
  obtain ⟨lps, hPol, hStepF⟩ := hProv bud lkenv env H3 declPtr opsRaw addrs decl m3
    hInv3 hSup hOpsEnv3
  have hWpAd := lk_env_add_decl_tr_cic_sound_bounded hΨm hcs hInv3.2.2.2.1.toTrEnv' hInv3.1
    hInv3.2.2.2.2.1 hPol hStepF hOpsEnv3 (hk3 m3 hm3)
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m3 hWpAd
  rintro ⟨rc, ⟨⟩⟩ m4 ⟨h4, hOut4⟩
  by_cases hrc : rc = 0#32
  · subst hrc
    obtain ⟨bud', lkenv', env', hDen4, hOutB⟩ := hOut4 rfl
    obtain ⟨H4, _, hLive4⟩ := sfOpsDenEnv_to_liveEnvMem hDen4
    refine hHeap.free_mono _ _ _ _ _ _ (hHeap.free_ctx_ops_pres hLive4 h4)
      fun () m5 ⟨h5, hLive5⟩ => ?_
    refine hHeap.free_mono _ _ _ _ _ _ (hHeap.free_ctx_ops_pres hLive5 h5)
      fun () m6 ⟨hq6, hLive6⟩ => ?_
    obtain ⟨hInv6, hSfStep⟩ :=
      declAddOutcomeBounded_preserves_sfInv hInv3 hSup hPol hOutB hLive6
    exact ⟨hq6, fun _ => ⟨bud', lkenv', env', H4, hInv6, hOutB.2.2.2.1, hSfStep⟩⟩
  · refine hHeap.free_mono _ _ _ _ _ _ h4 fun () _ h5 =>
      hHeap.free_mono _ _ _ _ _ _ h5 fun () m6 hq6 => hErr rc m6 hrc hq6

/-! ## 3. Universal Inductive `DeclLoop` Soundness & Compiled SingleFile Drivers -/

/-- Step-soundness transformer interface between `S_declIn` and `S_declOut` over `SfDeclLoopInv`
and `SfDeclsArrayLive` (allows distinct input/output specs, e.g., `lkAddDeclFullEntrySpec` →
`lkAddDeclFullBodySpec`, OR `S_declIn = S_declOut`!). -/
@[expose] def SfLoopStepSoundB
    (S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool st envPtr declsPtr hooks : BitVec 64) : Prop :=
  ∀ (idx : Nat) (p : BitVec 64) (ps : List (BitVec 64)) (d : LkDecl) (ds : List LkDecl)
    (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap) (m : Mem 64)
    (Q : Post [i32]),
    SfDeclLoopInv rt envPtr bud lkenv env H m →
    SfSupportedDecl d →
    SfDeclsArrayLive declsPtr idx (p :: ps) (d :: ds) H m →
    lkCps S_declIn (rt, pool, st, p, 1#32, hooks, ()) Q m →
    lkCps S_declOut (rt, pool, st, p, 1#32, hooks, ()) (fun (rc, ()) m' =>
      Q (rc, ()) m' ∧
      (rc = 0#32 →
        ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap),
          SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
          env.LE env' ∧
          LkSingleFileStepStd3 lkenv env d lkenv' env' ∧
          SfDeclsArrayLive declsPtr (idx + 1) ps ds H' m')) m

/-- **General Inductive Bounded `DeclLoop` Soundness (`lkSfDeclLoopSpec_sound_bounded_gen`)**:
inducts over arbitrary `dsP`/`ptrs`/`ds` in `SingleFile.Wp.lkSfDeclLoopSpec`, identifying every
runtime pointer `dsP[j]` with `ptrs[j]` on the fly via `upCell64_det`, threading `SfDeclLoopInv`
and `SfDeclsArrayLive` from `(bud0, lkenv0, env0, H0)` to `(bud_final, lkenv_final, env_final,
H_final)`, and yielding unconditional bounded consistency (`Sort 0..8`, `0` hyps beyond `std3`!)! -/
theorem lkSfDeclLoopSpec_sound_bounded_gen
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hStep : SfLoopStepSoundB S_declIn S_declOut rt pool st envPtr declsPtr hooks) :
    ∀ (idx : Nat) (dsP ptrs : List (BitVec 64)) (ds : List LkDecl)
      (bud0 : VBudget) (lkenv0 : LkEnv) (env0 : Spec.VEnv) (H0 : LkHeapMap)
      (m : Mem 64) (Q : Post [i32]),
      dsP.length = ds.length →
      (∀ d ∈ ds, SfSupportedDecl d) →
      SfDeclLoopInv rt envPtr bud0 lkenv0 env0 H0 m →
      SfDeclsArrayLive declsPtr idx ptrs ds H0 m →
      lkSfDeclLoopSpec S_declIn rt pool st declsPtr hooks idx dsP m Q →
      lkSfDeclLoopSpec S_declOut rt pool st declsPtr hooks idx dsP m (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap),
            SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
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
    intro ptrs ds bud0 lkenv0 env0 H0 m Q hlen _ hInv _ hLoop
    have hnil : ds = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hnil
    dsimp only [lkSfDeclLoopSpec] at hLoop ⊢
    exact ⟨hLoop, fun _ => ⟨bud0, lkenv0, env0, H0, hInv, Spec.VEnv.le_refl _, .nil,
      sfDeclLoopInv_consistent_bounded hInv⟩⟩
  | cons p' ps' ih =>
    intro ptrs ds bud0 lkenv0 env0 H0 m Q hlen hSupAll hInv hArr hLoop
    cases ds with
    | nil => simp at hlen
    | cons d rest =>
      cases ptrs with
      | nil => simp [SfDeclsArrayLive] at hArr
      | cons p ps =>
        have hSupD : SfSupportedDecl d := hSupAll d List.mem_cons_self
        have hSupR : ∀ x ∈ rest, SfSupportedDecl x := fun x hx =>
          hSupAll x (List.mem_cons_of_mem _ hx)
        rcases hLoop with ⟨⟨Rd', hm'⟩, hCall⟩
        obtain ⟨⟨Rd, hm⟩, _⟩ := sfDeclsArrayLive_head hArr
        have hpEq : p' = p := upCell64_det ⟨Rd', hm'⟩ ⟨Rd, hm⟩
        subst hpEq
        refine ⟨⟨Rd', hm'⟩, ?_⟩
        have hCall' := hStep idx p' ps d rest bud0 lkenv0 env0 H0 m _ hInv hSupD hArr hCall
        refine lkCps_mono hOutM hCall' fun ⟨rc, ⟨⟩⟩ m1 ⟨h1, hRes1⟩ => ?_
        dsimp only at h1 ⊢
        by_cases hrc : rc ≠ 0#32
        · rw [ite_eq_left hrc] at h1 ⊢
          exact ⟨h1, fun h0 => absurd h0 hrc⟩
        · rw [ite_eq_right hrc] at h1 ⊢
          have hrc0 : rc = 0#32 := Classical.not_not.mp hrc
          obtain ⟨bud1, lkenv1, env1, H1, hInv1, hle1, hSt1, hArr1⟩ := hRes1 hrc0
          have hRest := ih (idx + 1) ps rest bud1 lkenv1 env1 H1 m1 Q
            (by simpa using hlen) hSupR hInv1 hArr1 h1
          refine lkSfDeclLoopSpec_mono hOutM hRest fun ⟨rcF, ⟨⟩⟩ mF ⟨hqF, hResF⟩ => ?_
          refine ⟨hqF, fun hrcF => ?_⟩
          obtain ⟨bud', lkenv', env', H', hInv', hle', hSeq', hCons'⟩ := hResF hrcF
          exact ⟨bud', lkenv', env', H', hInv', Spec.VEnv.le_trans hle1 hle',
            .cons hSt1 hSeq', hCons'⟩

/-- **Headline Part-2 Theorem (`lkSfDeclLoopSpec_sound_bounded`)**:
for ANY decoded declaration stream `bs` (`UnivDecodeSpec.sfDecodeFilePure bs = some ds`), starting
from empty `LkEnv` (`{}`) and `Spec.VEnv.empty` (`VBudget.empty`) with live heap `LkLiveHeapInvCore
rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆ F`, if every step satisfies `SfLoopStepSoundB` (backed by
`AddDeclStepFaithfulB false bud` + `Std3DeclPolicy` via `lkSfCheckDeclHooksSpec_sound_bounded`),
then executing `lkSfDeclLoopSpec` returning `rc = 0#32` preserves `LkLiveHeapInv` & `lkEnvLiveMem`
and yields `(bud_final, lkenv_final, env_final, H_final)` satisfying `WFStd3B (fun k => k ≤ 8)`,
`WFStd3StdHooks`, `TrEnvStd3`, `EnvFreshAligned`, and unconditional consistency (`False` has no
closed `HasTypeB (≤ 8)` proof)! -/
theorem lkSfDeclLoopSpec_sound_bounded
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {dsP ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hLenP : dsP.length = ds.length)
    (hStep : SfLoopStepSoundB S_declIn S_declOut rt pool st envPtr declsPtr hooks)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆ F0) m0)
    (hArr0 : SfDeclsArrayLive declsPtr 0 ptrs ds H0 m0)
    (hLoop : lkSfDeclLoopSpec S_declIn rt pool st declsPtr hooks 0 dsP m0 Q) :
    lkSfDeclLoopSpec S_declOut rt pool st declsPtr hooks 0 dsP m0 (fun (rc, ()) m' =>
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
                (.const stdFalseName []))))) := by
  have hSupAll := (sfDecodeFilePure_supported hDec).2
  have hInv0 := sfDeclLoopInv_empty hEmptyMem
  have hGen := lkSfDeclLoopSpec_sound_bounded_gen hOutM hStep 0 dsP ptrs ds
    VBudget.empty {} Spec.VEnv.empty H0 m0 Q hLenP hSupAll hInv0 hArr0 hLoop
  refine lkSfDeclLoopSpec_mono hOutM hGen fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩ => ?_
  refine ⟨hq, fun hrc => ?_⟩
  obtain ⟨bud', lkenv', env', H', hInv', _, hSeq', hCons'⟩ := hres hrc
  exact ⟨bud', lkenv', env', H', hInv', hInv'.2.2.2.2.2.2.1,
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

/-- Pure scratch-framing contract for `lk_sf_check_decls_hooks` (`LkTcState` 216 B
alloc/init/destroy/free around `lkSfDeclLoopSpec`) — ZERO typing/CIC assumptions! -/
structure SfCheckDeclsHooksHeapOk
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_stInit : Spec [i64, i64, i64, i64] [i32]) (S_stDest : Spec [i64] [])
    (rt pool envPtr declsPtr : BitVec 64)
    (ptrs : List (BitVec 64)) (ds : List LkDecl) : Prop where
  mal_mono : SpecMono S_mal
  free_mono : SpecMono S_free
  stInit_mono : SpecMono S_stInit
  stDest_mono : SpecMono S_stDest
  mal_st_pres :
    ∀ {H0 : LkHeapMap} {lkenv0 : LkEnv} {m : Mem 64} {Q : Post [i64]},
      SfLiveEnvMem (lkConcreteHeapDen rt) H0 envPtr lkenv0 m →
      SfDeclsArrayLive declsPtr 0 ptrs ds H0 m →
      S_mal (rt, 216#64, ()) m Q (fun _ _ _ _ => False) →
      S_mal (rt, 216#64, ()) m
        (fun (stRaw, ()) m1 => Q (stRaw, ()) m1 ∧
          (stRaw ≠ 0#64 → SfLiveEnvMem (lkConcreteHeapDen rt) H0 envPtr lkenv0 m1 ∧
            SfDeclsArrayLive declsPtr 0 ptrs ds H0 m1))
        (fun _ _ _ _ => False)
  stInit_pres :
    ∀ {H0 : LkHeapMap} {lkenv0 : LkEnv} {stRaw : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      SfLiveEnvMem (lkConcreteHeapDen rt) H0 envPtr lkenv0 m →
      SfDeclsArrayLive declsPtr 0 ptrs ds H0 m →
      S_stInit (stRaw, rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False) →
      S_stInit (stRaw, rt, pool, envPtr, ()) m
        (fun (ok, ()) m2 => Q (ok, ()) m2 ∧
          (ok ≠ 0#32 → SfLiveEnvMem (lkConcreteHeapDen rt) H0 envPtr lkenv0 m2 ∧
            SfDeclsArrayLive declsPtr 0 ptrs ds H0 m2))
        (fun _ _ _ _ => False)
  stDest_pres :
    ∀ {H' : LkHeapMap} {lkenv' : LkEnv} {stRaw : BitVec 64} {m : Mem 64} {Q : Post []},
      SfLiveEnvMem (lkConcreteHeapDen rt) H' envPtr lkenv' m →
      S_stDest (stRaw, ()) m Q (fun _ _ _ _ => False) →
      S_stDest (stRaw, ()) m
        (fun () m4 => Q () m4 ∧ SfLiveEnvMem (lkConcreteHeapDen rt) H' envPtr lkenv' m4)
        (fun _ _ _ _ => False)
  free_st_pres :
    ∀ {H' : LkHeapMap} {lkenv' : LkEnv} {stRaw : BitVec 64} {m : Mem 64} {Q : Post []},
      SfLiveEnvMem (lkConcreteHeapDen rt) H' envPtr lkenv' m →
      S_free (rt, stRaw, ()) m Q (fun _ _ _ _ => False) →
      S_free (rt, stRaw, ()) m
        (fun () m5 => Q () m5 ∧ SfLiveEnvMem (lkConcreteHeapDen rt) H' envPtr lkenv' m5)
        (fun _ _ _ _ => False)

/-- CPS-level bounded soundness transformer for `lkSfCheckDeclsHooksSpec` on ANY decoded stream
`sfDecodeFilePure bs = some ds` starting from empty `LkEnv` (`{}`) and `Spec.VEnv.empty`. -/
theorem lkSfCheckDeclsHooksSpec_sound_bounded
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hOutM : SpecMono S_declOut)
    (hHeap : SfCheckDeclsHooksHeapOk S_mal S_free S_stInit S_stDest rt pool envPtr declsPtr ptrs ds)
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundB S_declIn S_declOut rt pool stRaw envPtr declsPtr hooks)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆ F0) m0)
    (hArr0 : SfDeclsArrayLive declsPtr 0 ptrs ds H0 m0)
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
  have hLive0 : SfLiveEnvMem (lkConcreteHeapDen rt) H0 envPtr {} m0 := ⟨F0, hEmptyMem⟩
  refine hHeap.mal_mono _ _ _ _ _ _ (hHeap.mal_st_pres hLive0 hArr0 hbr)
    fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hs : stRaw = 0#64
  · rw [ite_eq_left hs] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hs] at h1 ⊢
  obtain ⟨hLive1, hArr1⟩ := hSt1 hs
  refine hHeap.stInit_mono _ _ _ _ _ _ (hHeap.stInit_pres hLive1 hArr1 h1)
    fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hHeap.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢
  obtain ⟨⟨F2, hCore2⟩, hArr2⟩ := hOk2 hok
  rcases h2 with ⟨dsP, hlenP, hfitP, hlp2⟩
  have hdsLen : (BitVec.ofNat 64 ds.length).toNat = ds.length := by
    have hle := (sfDecodeFilePure_supported hDec).1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold sfMaxTableItems at hle; omega)]
  have hlenP' : dsP.length = ds.length := hlenP.trans hdsLen
  refine ⟨dsP, hlenP, hfitP, ?_⟩
  have hLpOut := lkSfDeclLoopSpec_sound_bounded hOutM hDec hlenP' (hStep stRaw) hCore2 hArr2 hlp2
  refine lkSfDeclLoopSpec_mono hOutM hLpOut fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  by_cases hrc : rc = 0#32
  · subst hrc
    obtain ⟨bud', lkenv', env', H', hInv3, _, _, _, _, _, _, hSeq', hCons'⟩ := hRes3 rfl
    refine hHeap.stDest_mono _ _ _ _ _ _ (hHeap.stDest_pres hInv3.2.2.2.2.2.2.2 h3)
      fun () m4 ⟨h4, hLive4⟩ => ?_
    refine hHeap.free_mono _ _ _ _ _ _ (hHeap.free_st_pres hLive4 h4)
      fun () m5 ⟨hq5, hLive5⟩ => ?_
    have hInv5 : SfDeclLoopInv rt envPtr bud' lkenv' env' H' m5 :=
      ⟨hInv3.1, hInv3.2.1, hInv3.2.2.1, hInv3.2.2.2.1, hInv3.2.2.2.2.1, hInv3.2.2.2.2.2.1,
        sfLiveEnvMem_to_heapInv hLive5, hLive5⟩
    exact ⟨hq5, fun _ => ⟨bud', lkenv', env', H', hInv5, hInv5.2.2.2.2.2.2.1,
      sfLiveEnvMem_to_envLiveMem hLive5, hInv5.1, hInv5.2.1, hInv5.2.2.2.1,
      hInv5.2.2.2.2.1, hSeq', hCons'⟩⟩
  · exact hHeap.stDest_mono _ _ _ _ _ _ h3 fun () _ h4 =>
      hHeap.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => hErr rc m5 hrc hq5

/-- **Compiled `lk_sf_check_decls_hooks.body` Soundness (`lk_sf_check_decls_hooks_sound_bounded`)**:
executes compiled `lk_sf_check_decls_hooks.body` via `SingleFile.Wp.lk_sf_check_decls_hooks_wp` on
ANY decoded stream `sfDecodeFilePure bs = some ds` starting from empty `LkEnv` (`{}`) and
`Spec.VEnv.empty`, proving `rc = 0#32` preserves `LkLiveHeapInv` & `lkEnvLiveMem` in post-state `m'`
and yields `WFStd3B (fun k => k ≤ 8)` + consistency! -/
theorem lk_sf_check_decls_hooks_sound_bounded (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hOutM : SpecMono S_declOut)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hStInit : Γ.Has "lk_tc_state_init" S_stInit) (hStDest : Γ.Has "lk_tc_state_destroy" S_stDest)
    (hDeclOut : Γ.Has "lk_sf_check_decl_hooks" S_declOut)
    (hHeap : SfCheckDeclsHooksHeapOk S_mal S_free S_stInit S_stDest rt pool envPtr declsPtr ptrs ds)
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundB S_declIn S_declOut rt pool stRaw envPtr declsPtr hooks)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆ F0) m0)
    (hArr0 : SfDeclsArrayLive declsPtr 0 ptrs ds H0 m0)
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
    hHeap.mal_mono hHeap.free_mono hHeap.stInit_mono hHeap.stDest_mono hOutM
    hMal hFree hStInit hStDest hDeclOut _ m0 _ _
    (lkSfCheckDeclsHooksSpec_sound_bounded hDec hOutM hHeap hStep hEmptyMem hArr0 hPre)

/-- **Compiled `lk_sf_check_decls_native.body` (`rc = 0#64`) Soundness**:
lifts `lk_sf_check_decls_hooks_sound_bounded` directly to the 64-bit native ABI entrypoint
`lk_sf_check_decls_native`, preserving live `LkLiveHeapInv rt H' m'` and `lkEnvLiveMem H' envPtr
lkenv'` on `rc = 0#64`! -/
theorem lk_sf_check_decls_native_sound_bounded (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool envPtr declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hOutM : SpecMono S_declOut)
    (hDeclsH : Γ.Has "lk_sf_check_decls_hooks"
      (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut))
    (hHeap : SfCheckDeclsHooksHeapOk S_mal S_free S_stInit S_stDest rt pool envPtr declsPtr ptrs ds)
    (hStep : ∀ stRaw : BitVec 64,
      SfLoopStepSoundB S_declIn S_declOut rt pool stRaw envPtr declsPtr hooks)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆ F0) m0)
    (hArr0 : SfDeclsArrayLive declsPtr 0 ptrs ds H0 m0)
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
  have hS := lkSfCheckDeclsHooksSpec_sound_bounded hDec hOutM hHeap hStep hEmptyMem hArr0 hPre
  refine lk_sf_check_decls_native_wp ro Γ Ψ
    (lkSfCheckDeclsHooksSpec_mono hHeap.mal_mono hHeap.free_mono hHeap.stInit_mono
      hHeap.stDest_mono hOutM) hDeclsH _ m0 _ _ ?_
  refine lkCps_mono
    (lkSfCheckDeclsHooksSpec_mono hHeap.mal_mono hHeap.free_mono hHeap.stInit_mono
      hHeap.stDest_mono hOutM)
    hS fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩ =>
      ⟨hq, fun hrc64 => hres ((bv32_setWidth64_eq_zero_iff rc).mp hrc64)⟩

/-- Pure `LkEnv` lifecycle framing for `lk_sf_check_file_from_empty` (`malloc(64)` + `lk_env_init`
establishing empty `lkEnvLiveMem H0 envRaw {}`, plus `lk_env_destroy` + `free`). -/
structure SfCheckFileEmptyHeapOk
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_envInit : Spec [i64, i32] []) (S_envDest : Spec [i64, i64] [])
    (rt declsPtr : BitVec 64) (ptrs : List (BitVec 64)) (ds : List LkDecl) : Prop where
  mal_mono : SpecMono S_mal
  free_mono : SpecMono S_free
  envInit_mono : SpecMono S_envInit
  envDest_mono : SpecMono S_envDest
  mal_env_pres :
    ∀ {H0 : LkHeapMap} {m : Mem 64} {Q : Post [i64]},
      LkLiveHeapInv rt H0 m →
      SfDeclsArrayLive declsPtr 0 ptrs ds H0 m →
      S_mal (rt, 64#64, ()) m Q (fun _ _ _ _ => False) →
      S_mal (rt, 64#64, ()) m
        (fun (envRaw, ()) m1 => Q (envRaw, ()) m1 ∧
          (envRaw ≠ 0#64 → LkLiveHeapInv rt H0 m1 ∧ SfDeclsArrayLive declsPtr 0 ptrs ds H0 m1))
        (fun _ _ _ _ => False)
  envInit_empty :
    ∀ {H0 : LkHeapMap} {envRaw : BitVec 64} {m1 : Mem 64} {Q : Post []},
      envRaw ≠ 0#64 →
      LkLiveHeapInv rt H0 m1 →
      SfDeclsArrayLive declsPtr 0 ptrs ds H0 m1 →
      S_envInit (envRaw, 0#32, ()) m1 Q (fun _ _ _ _ => False) →
      S_envInit (envRaw, 0#32, ()) m1
        (fun () m2 => Q () m2 ∧
          (∃ F2, (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envRaw {} ⋆ F2) m2) ∧
          SfDeclsArrayLive declsPtr 0 ptrs ds H0 m2)
        (fun _ _ _ _ => False)

/-- CPS-level bounded soundness for `lkSfCheckFileFromEmptySpec` starting from empty `LkEnv` (`{}`)
and `Spec.VEnv.empty` on ANY decoded stream `sfDecodeFilePure bs = some ds`! -/
theorem lkSfCheckFileFromEmptySpec_sound_bounded
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hOutM : SpecMono S_declOut)
    (hFileHeap : SfCheckFileEmptyHeapOk S_mal S_free S_envInit S_envDest rt declsPtr ptrs ds)
    (hDeclsHeap : ∀ envRaw : BitVec 64,
      SfCheckDeclsHooksHeapOk S_mal S_free S_stInit S_stDest rt pool envRaw declsPtr ptrs ds)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      SfLoopStepSoundB S_declIn S_declOut rt pool stRaw envRaw declsPtr hooks)
    (hInv0 : LkLiveHeapInv rt H0 m0)
    (hArr0 : SfDeclsArrayLive declsPtr 0 ptrs ds H0 m0)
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
  refine hFileHeap.mal_mono _ _ _ _ _ _ (hFileHeap.mal_env_pres hInv0 hArr0 hPre)
    fun ⟨envRaw, ⟨⟩⟩ m1 ⟨h1, hE1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases henv : envRaw = 0#64
  · rw [ite_eq_left henv] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right henv] at h1 ⊢
  obtain ⟨hInv1, hArr1⟩ := hE1 henv
  refine hFileHeap.envInit_mono _ _ _ _ _ _ (hFileHeap.envInit_empty henv hInv1 hArr1 h1)
    fun () m2 ⟨h2, ⟨F2, hCore2⟩, hArr2⟩ => ?_
  have hDcl := lkSfCheckDeclsHooksSpec_sound_bounded hDec hOutM (hDeclsHeap envRaw)
    (hStep envRaw) hCore2 hArr2 h2
  refine lkSfCheckDeclsHooksSpec_mono hFileHeap.mal_mono hFileHeap.free_mono
    (hDeclsHeap envRaw).stInit_mono (hDeclsHeap envRaw).stDest_mono hOutM _ _ _ _ _ _ hDcl
    fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => ?_
  refine hFileHeap.envDest_mono _ _ _ _ _ _ h3 fun () _ h4 =>
    hFileHeap.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, fun hrc0 => ?_⟩
  obtain ⟨bud', lkenv', env', _, _, _, _, hwfB', hsh', htr', hal', hSeq', hCons'⟩ := hRes3 hrc0
  exact ⟨bud', lkenv', env', hwfB', hsh', htr', hal', hSeq', hCons'⟩

/-- **Compiled `lk_sf_check_file_from_empty.body` Soundness** (returning `rc : BitVec 32`)! -/
theorem lk_sf_check_file_from_empty_sound_bounded (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {m0 : Mem 64} {Q : Post [i32]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hOutM : SpecMono S_declOut)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hEnvInit : Γ.Has "lk_env_init" S_envInit) (hEnvDest : Γ.Has "lk_env_destroy" S_envDest)
    (hDeclsH : Γ.Has "lk_sf_check_decls_hooks"
      (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut))
    (hFileHeap : SfCheckFileEmptyHeapOk S_mal S_free S_envInit S_envDest rt declsPtr ptrs ds)
    (hDeclsHeap : ∀ envRaw : BitVec 64,
      SfCheckDeclsHooksHeapOk S_mal S_free S_stInit S_stDest rt pool envRaw declsPtr ptrs ds)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      SfLoopStepSoundB S_declIn S_declOut rt pool stRaw envRaw declsPtr hooks)
    (hInv0 : LkLiveHeapInv rt H0 m0)
    (hArr0 : SfDeclsArrayLive declsPtr 0 ptrs ds H0 m0)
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
    hFileHeap.mal_mono hFileHeap.free_mono hFileHeap.envInit_mono hFileHeap.envDest_mono
    (lkSfCheckDeclsHooksSpec_mono hFileHeap.mal_mono hFileHeap.free_mono
      (hDeclsHeap 0#64).stInit_mono (hDeclsHeap 0#64).stDest_mono hOutM)
    hMal hFree hEnvInit hEnvDest hDeclsH _ m0 _ _
    (lkSfCheckFileFromEmptySpec_sound_bounded hDec hOutM hFileHeap hDeclsHeap hStep
      hInv0 hArr0 hPre)

/-- **Compiled `lk_sf_check_file_native.body` (`rc = 0#64`) Soundness**! -/
theorem lk_sf_check_file_native_sound_bounded (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool declsPtr hooks : BitVec 64}
    {bs : List UInt8} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {m0 : Mem 64} {Q : Post [i64]}
    (hDec : sfDecodeFilePure bs = some ds)
    (hOutM : SpecMono S_declOut)
    (hFile : Γ.Has "lk_sf_check_file_from_empty"
      (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
        (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut)))
    (hFileHeap : SfCheckFileEmptyHeapOk S_mal S_free S_envInit S_envDest rt declsPtr ptrs ds)
    (hDeclsHeap : ∀ envRaw : BitVec 64,
      SfCheckDeclsHooksHeapOk S_mal S_free S_stInit S_stDest rt pool envRaw declsPtr ptrs ds)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      SfLoopStepSoundB S_declIn S_declOut rt pool stRaw envRaw declsPtr hooks)
    (hInv0 : LkLiveHeapInv rt H0 m0)
    (hArr0 : SfDeclsArrayLive declsPtr 0 ptrs ds H0 m0)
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
  have hFileM := lkSfCheckFileFromEmptySpec_mono hFileHeap.mal_mono hFileHeap.free_mono
    hFileHeap.envInit_mono hFileHeap.envDest_mono
    (lkSfCheckDeclsHooksSpec_mono hFileHeap.mal_mono hFileHeap.free_mono
      (hDeclsHeap 0#64).stInit_mono (hDeclsHeap 0#64).stDest_mono hOutM)
  have hS := lkSfCheckFileFromEmptySpec_sound_bounded hDec hOutM hFileHeap hDeclsHeap hStep
    hInv0 hArr0 hPre
  refine lk_sf_check_file_native_wp ro Γ Ψ hFileM hFile _ m0 _ _ ?_
  refine lkCps_mono hFileM hS fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩ =>
    ⟨hq, fun hrc64 => hres ((bv32_setWidth64_eq_zero_iff rc).mp hrc64)⟩

/-- **Universal Decoded-Stream `lk_sf_run_arena_decoded` Soundness (Plain mode, `rc = 0#64`)**:
connects `SfDecodeFileContract` (`SF-1b`: `sfDecodeFilePure bs = some ds`) +
`lkSfCheckFileFromEmptySpec_sound_bounded` across compiled `lk_sf_run_arena_decoded.body`! -/
theorem lkSfRunArenaDecodedSpec_plain_sound_bounded
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_decFile : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_decMv : Spec [i64, i64, i64] [i32]}
    {S_modeV : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {S_freeMv : Spec [i64, i64] []} {S_freeArr : Spec [i64, i64, i64] []}
    {rt filePtr outHits : BitVec 64} {bs : List UInt8} {m0 : Mem 64} {Q : Post [i64]}
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free)
    (hFmM : SpecMono S_freeMv) (hFaM : SpecMono S_freeArr)
    (hEiM : SpecMono S_envInit) (hEdM : SpecMono S_envDest)
    (hSiM : SpecMono S_stInit) (hSdM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hDecC : ∀ ab : BitVec 64, SfDecodeFileContract S_decFile rt filePtr ab (ab + 8#64) bs)
    (hFileHeap : ∀ (declsPtr : BitVec 64) (ptrs : List (BitVec 64)) (ds : List LkDecl),
      SfCheckFileEmptyHeapOk S_mal S_free S_envInit S_envDest rt declsPtr ptrs ds)
    (hDeclsHeap : ∀ (envRaw declsPtr : BitVec 64) (ptrs : List (BitVec 64)) (ds : List LkDecl),
      SfCheckDeclsHooksHeapOk S_mal S_free S_stInit S_stDest rt 0#64 envRaw declsPtr ptrs ds)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB S_declIn S_declOut rt 0#64 stRaw envRaw declsPtr 0#64)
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
  dsimp only [lkSfRunArenaDecodedSpec, lkCps] at hPre ⊢
  refine hMaM _ _ _ _ _ _ hPre fun ⟨ab, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hab : ab = 0#64
  · rw [ite_eq_left hab] at h1 ⊢; exact hErr64 15#64 m1 (by decide) h1
  rw [ite_eq_right hab] at h1 ⊢
  rcases h1 with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, hk2⟩
  refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, fun m2 hm2 => ?_⟩
  have hDC := (hDecC ab).dec_sound (hk2 m2 hm2)
  refine (hDecC ab).dec_mono _ _ _ _ _ _ hDC fun ⟨drc, ⟨⟩⟩ m3 ⟨h3, hDecRes⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hdrc : drc ≠ 0#32
  · rw [ite_eq_left hdrc] at h3 ⊢
    refine hFrM _ _ _ _ _ _ h3 fun () m4 hq4 =>
      hErr64 (drc.setWidth 64) m4 (fun h0 => hdrc ((bv32_setWidth64_eq_zero_iff drc).mp h0)) hq4
  rw [ite_eq_right hdrc] at h3 ⊢
  have hd0 : drc = 0#32 := Classical.not_not.mp hdrc
  obtain ⟨ds, declsPtr, ptrs, H0, hPure, _, ⟨RdA, hmA⟩, hInv0, hArr0⟩ := hDecRes hd0
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)] at h3 ⊢
  rcases h3 with ⟨decls, nDecls, Rd, hm3, hPlain⟩
  have hdeclsEq : decls = declsPtr :=
    upCell64_det ⟨_, by rw [sep_assoc] at hm3; exact hm3⟩ ⟨_, by rw [sep_assoc] at hmA; exact hmA⟩
  have hnEq : nDecls = BitVec.ofNat 64 ds.length :=
    upCell64_det ⟨_, by rw [sep_comm (cell64 ab decls), sep_assoc] at hm3; exact hm3⟩
      ⟨_, by rw [sep_comm (cell64 ab declsPtr), sep_assoc] at hmA; exact hmA⟩
  subst hdeclsEq; subst hnEq
  refine ⟨decls, BitVec.ofNat 64 ds.length, Rd, hm3, ?_⟩
  have hFileOut := lkSfCheckFileFromEmptySpec_sound_bounded hPure hOutM
    (hFileHeap decls ptrs ds) (fun eR => hDeclsHeap eR decls ptrs ds)
    (fun eR sR => hStep eR sR decls) hInv0 hArr0 hPlain
  have hFileM := lkSfCheckFileFromEmptySpec_mono hMaM hFrM hEiM hEdM
    (lkSfCheckDeclsHooksSpec_mono hMaM hFrM hSiM hSdM hOutM)
  refine hFileM _ _ _ _ _ _ hFileOut fun ⟨rc, ⟨⟩⟩ m4 ⟨h4, hRes4⟩ => ?_
  refine hFmM _ _ _ _ _ _ h4 fun () m5 ⟨d5, n5, Rd5, hm5, h5⟩ =>
    ⟨d5, n5, Rd5, hm5, hFaM _ _ _ _ _ _ h5 fun () _ h6 =>
      hFrM _ _ _ _ _ _ h6 fun () m7 hq7 => ⟨hq7, fun hrc64 => ?_⟩⟩
  obtain ⟨bud', lkenv', env', hwfB', hsh', htr', hal', hSeq', hCons'⟩ :=
    hRes4 ((bv32_setWidth64_eq_zero_iff rc).mp hrc64)
  exact ⟨ds, bud', lkenv', env', hPure, hwfB', hsh', htr', hal', hSeq', hCons'⟩

/-- **Top-Level Universal Bounded Soundness Theorem on Compiled `lk_sf_check_arena_native.body`
(`rc = 0#64`, Plain mode, ANY `LKSF` byte stream `bs`)**:
composes `lk_sf_check_arena_native_wp` + `lkSfRunArenaDecodedSpec_plain_sound_bounded` +
`lkSfDeclLoopSpec_sound_bounded`! Whenever compiled `lk_sf_check_arena_native` returns `rc = 0#64`,
the raw stream `bs` decodes via `UnivDecodeSpec.sfDecodeFilePure bs = some ds` into a verified
`WFStd3B (fun k => k ≤ 8)` & `WFStd3StdHooks` environment `(lkenv_final, env_final)` with
`TrEnvStd3`, `EnvFreshAligned`, `LkSingleFileSeqStd3`, `leaked = 0`, and unconditional logical
consistency (no closed proof of `False`!)! -/
theorem lk_sf_check_arena_native_decoded_sound_bounded (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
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
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {m0 : Mem 64} {Q : Post [i64]}
    (hRiM : SpecMono S_rtInit) (hArM : SpecMono S_addReg) (hRdM : SpecMono S_rtDest)
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free)
    (hDmM : SpecMono S_decMv) (hMvM : SpecMono S_modeV)
    (hFmM : SpecMono S_freeMv) (hFaM : SpecMono S_freeArr)
    (hEiM : SpecMono S_envInit) (hEdM : SpecMono S_envDest)
    (hSiM : SpecMono S_stInit) (hSdM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hRtInit : Γ.Has "lk_rt_init" S_rtInit) (hAddReg : Γ.Has "lk_rt_add_region" S_addReg)
    (hRtDest : Γ.Has "lk_rt_destroy" S_rtDest)
    (hRun : Γ.Has "lk_sf_run_arena_decoded"
      (lkSfRunArenaDecodedSpec S_mal S_free S_decFile S_decMv S_modeV
        (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
          (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut))
        S_freeMv S_freeArr))
    (hDecC : ∀ ab : BitVec 64, SfDecodeFileContract S_decFile slabPtr filePtr ab (ab + 8#64) bs)
    (hFileHeap : ∀ (declsPtr : BitVec 64) (ptrs : List (BitVec 64)) (ds : List LkDecl),
      SfCheckFileEmptyHeapOk S_mal S_free S_envInit S_envDest slabPtr declsPtr ptrs ds)
    (hDeclsHeap : ∀ (envRaw declsPtr : BitVec 64) (ptrs : List (BitVec 64)) (ds : List LkDecl),
      SfCheckDeclsHooksHeapOk S_mal S_free S_stInit S_stDest slabPtr 0#64 envRaw declsPtr ptrs ds)
    (hStep : ∀ (envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundB S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr 0#64)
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
  have hFileM := lkSfCheckFileFromEmptySpec_mono hMaM hFrM hEiM hEdM
    (lkSfCheckDeclsHooksSpec_mono hMaM hFrM hSiM hSdM hOutM)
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
  refine hWr64M (fun m1 h1 => ?_) hPre
  by_cases hsp : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
  · rw [ite_eq_left hsp] at h1 ⊢; exact ⟨h1, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hsp] at h1 ⊢
  refine hRiM _ _ _ _ _ _ h1 fun () m2 h2 =>
    hArM _ _ _ _ _ _ h2 fun ⟨ok, ⟨⟩⟩ m3 h3 => ?_
  dsimp only at h3 ⊢
  by_cases hok : ok = 0#64
  · rw [ite_eq_left hok] at h3 ⊢
    exact hRdM _ _ _ _ _ _ h3 fun () m4 hq => ⟨hq, fun h0 => absurd h0 (by decide)⟩
  rw [ite_eq_right hok] at h3 ⊢
  have hRunS := lkSfRunArenaDecodedSpec_plain_sound_bounded
    hMaM hFrM hFmM hFaM hEiM hEdM hSiM hSdM hOutM hDecC hFileHeap hDeclsHeap hStep h3
  refine hRunM _ _ _ _ _ _ hRunS fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨leaked, Rl, hm4, hdest⟩, hRes4⟩ =>
    ⟨leaked, Rl, hm4, hRdM _ _ _ _ _ _ hdest fun () m5 hq5 => ⟨hq5, fun hrc0 => ?_⟩⟩
  by_cases hlk : rc = 0#64 ∧ leaked ≠ 0#64
  · rw [ite_eq_left hlk] at hrc0; exact absurd hrc0 (by decide)
  · rw [ite_eq_right hlk] at hrc0; exact hRes4 hrc0

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfSupportedDecl
#assert_std3 sfDecodeDeclPure_supported
#assert_std3 sfDecodeDeclsPure_supported
#assert_std3 sfDecodeFilePure_supported
#assert_std3 SfDeclLoopInv
#assert_std3 sfDeclLoopInv_empty
#assert_std3 sfDeclLoopInv_consistent_bounded
#assert_std3 sfDeclLoopInv_consistent_unbounded
#assert_std3 declAddOutcomeBounded_preserves_sfInv
#assert_std3 SfDeclPolicyOn
#assert_std3 sfDeclPolicyOn_to_std3
#assert_std3 SfDeclsArrayLive
#assert_std3 sfDeclsArrayLive_head
#assert_std3 sfDeclsArrayLive_tail_mono_on
#assert_std3 SfDecodeFileContract
#assert_std3 lkAddDeclFullEntrySpec
#assert_std3 lkAddDeclFullBodySpec
#assert_std3 lkAddDeclFullBodySpec_mono
#assert_std3 SfCheckDeclHooksHeapOk
#assert_std3 SfAddDeclStepProviderB
#assert_std3 lkSfCheckDeclHooksSpec_sound_bounded
#assert_std3 SfLoopStepSoundB
#assert_std3 lkSfDeclLoopSpec_sound_bounded_gen
#assert_std3 lkSfDeclLoopSpec_sound_bounded
#assert_std3 bv32_setWidth64_eq_zero_iff
#assert_std3 SfCheckDeclsHooksHeapOk
#assert_std3 lkSfCheckDeclsHooksSpec_sound_bounded
#assert_std3 lk_sf_check_decls_hooks_sound_bounded
#assert_std3 lk_sf_check_decls_native_sound_bounded
#assert_std3 SfCheckFileEmptyHeapOk
#assert_std3 lkSfCheckFileFromEmptySpec_sound_bounded
#assert_std3 lk_sf_check_file_from_empty_sound_bounded
#assert_std3 lk_sf_check_file_native_sound_bounded
#assert_std3 lkSfRunArenaDecodedSpec_plain_sound_bounded
#assert_std3 lk_sf_check_arena_native_decoded_sound_bounded

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
