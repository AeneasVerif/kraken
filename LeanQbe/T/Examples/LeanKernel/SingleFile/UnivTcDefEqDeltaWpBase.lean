/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `LkLiveHeapInv` Bridges & CIC Lemmas for `DefEq` Delta/Post-Delta WPs (`Base`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) foundation for
`SingleFile/UnivTcDefEqDeltaWp.lean`:

1. **Pure CIC Soundness Lemmas**:
   - `VExpr.ConstsOk`, `VEnv.DefEqConstsOk`, `VEnv.IsDefEq.constsOk`, and
     `const_inv_of_defEqConstsOk` (constant-existence & arity inversion directly from `VEnv`),
   - `TcDeltaCicMeta` (textbook `defeq_cast_expr`, `const_inv`, and `TrProj` congruence),
   - `trExprS_foldl_app_const`, `fvar_after_delta_isDefEq`, and `const_after_delta_isDefEq`.
2. **Concrete `SingleFile/UnivHeapDen.lean` (`LkLiveHeapInv`) -> Compiled-Spec Bridges**:
   - `LiveLevelsIn` (`liveLevelsIn_mono_on`, `liveLevelsIn_mono`, `liveLevelsIn_func`),
     `LkHeapMpzWf`, and `array64_getElem_upCell64`,
   - Direct bridges from `LkLiveHeapInv rt H m` + `Live*In H` to `UpNatAt`, `lkStringMemAt`,
     `UpNameAt`, `lkNameEqSpec`, `lkNatBeqRoSpec`, `lkObjTagSpec`, `lkCtorGetSpec`
     (`.const`, `.fvar`, `.proj`), `lkAppSpineMem` / `lkExprGetAppFnSpec`,
     `lkListChainAt`, `lkCinfoCValFieldSpec 0`, `lkCinfoHintsSpec`, `lkCinfoHasValueSpec`,
     `lkCinfoNumLParamsSpec`, `lkRhCompareSpec`, `lkRhIsTagSpec 2#32`,
     `lkTcLevelListEquivSpec`, and `lkTcIsDeltaSpec`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqDeltaWpBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure CIC Soundness Lemmas (`ConstsOk`, `TcDeltaCicMeta`, `const`/`fvar`/`app`) -/

/-- Every `.const c ls` occurring inside a pure `VExpr` is declared in `env` with matching
universe-parameter arity `ls.length = ci.uvars`. -/
@[expose] def vExprConstsOk (env : SpecVEnv) : VExpr → Prop
  | .bvar _ | .sort _ => True
  | .const c ls => ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars
  | .app f a => vExprConstsOk env f ∧ vExprConstsOk env a
  | .lam A b => vExprConstsOk env A ∧ vExprConstsOk env b
  | .forallE A B => vExprConstsOk env A ∧ vExprConstsOk env B

/-- Every extra definitional equality rule in `env` has constant-well-formed LHS and RHS. -/
@[expose] def vEnvDefEqConstsOk (env : SpecVEnv) : Prop :=
  ∀ df, env.defeqs df → vExprConstsOk env df.lhs ∧ vExprConstsOk env df.rhs

theorem vExprConstsOk_liftN {env : SpecVEnv} {e : VExpr} (h : vExprConstsOk env e) (n k : Nat) :
    vExprConstsOk env (e.liftN n k) := by
  induction e generalizing k with
  | bvar i => dsimp only [VExpr.liftN]; split <;> trivial
  | sort _ => trivial
  | const _ _ => exact h
  | app _ _ ihf iha => exact ⟨ihf h.1 k, iha h.2 k⟩
  | lam _ _ ihA ihb => exact ⟨ihA h.1 k, ihb h.2 (k + 1)⟩
  | forallE _ _ ihA ihB => exact ⟨ihA h.1 k, ihB h.2 (k + 1)⟩

theorem vExprConstsOk_inst {env : SpecVEnv} {e a : VExpr}
    (he : vExprConstsOk env e) (ha : vExprConstsOk env a) (k : Nat) :
    vExprConstsOk env (e.inst a k) := by
  induction e generalizing k with
  | bvar i =>
    dsimp only [VExpr.inst]
    split
    · trivial
    · split
      · exact vExprConstsOk_liftN ha k 0
      · trivial
  | sort _ => trivial
  | const _ _ => exact he
  | app _ _ ihf iha => exact ⟨ihf he.1 k, iha he.2 k⟩
  | lam _ _ ihA ihb => exact ⟨ihA he.1 k, ihb he.2 (k + 1)⟩
  | forallE _ _ ihA ihB => exact ⟨ihA he.1 k, ihB he.2 (k + 1)⟩

theorem vExprConstsOk_instL {env : SpecVEnv} {e : VExpr} (h : vExprConstsOk env e)
    (ls : List VLevel) : vExprConstsOk env (e.instL ls) := by
  induction e with
  | bvar _ | sort _ => trivial
  | const c us =>
    obtain ⟨ci, hc, hl⟩ := h
    exact ⟨ci, hc, by simp [hl]⟩
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ ihA ihb => exact ⟨ihA h.1, ihb h.2⟩
  | forallE _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩

/-- Every term appearing in a `VEnv.IsDefEq` derivation under `vEnvDefEqConstsOk env` has
well-formed constants (`vExprConstsOk env`). -/
theorem isDefEq_constsOk {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (hdef : vEnvDefEqConstsOk env) (h : env.IsDefEq U Γ e1 e2 A) :
    vExprConstsOk env e1 ∧ vExprConstsOk env e2 := by
  induction h with
  | bvar _ | sortDF _ _ _ => exact ⟨trivial, trivial⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | constDF hc hl1 hl2 _ _ _ => exact ⟨⟨_, hc, hl1⟩, ⟨_, hc, hl2⟩⟩
  | appDF _ _ ihf iha => exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2, iha.2⟩⟩
  | lamDF _ _ ihA ihb => exact ⟨⟨ihA.1, ihb.1⟩, ⟨ihA.2, ihb.2⟩⟩
  | forallEDF _ _ ihA ihB => exact ⟨⟨ihA.1, ihB.1⟩, ⟨ihA.2, ihB.2⟩⟩
  | defeq _ _ _ ihe => exact ihe
  | beta _ _ _ ihA ihb iha =>
    exact ⟨⟨⟨ihA.1, ihb.1⟩, iha.1⟩, vExprConstsOk_inst ihb.1 iha.1 0⟩
  | eta _ _ ihf ihA => exact ⟨⟨ihA.1, ⟨vExprConstsOk_liftN ihf.1 1 0, trivial⟩⟩, ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | extra hdf _ _ =>
    obtain ⟨hl, hr⟩ := hdef _ hdf
    exact ⟨vExprConstsOk_instL hl _, vExprConstsOk_instL hr _⟩

theorem const_inv_of_defEqConstsOk {env : SpecVEnv} (hdef : vEnvDefEqConstsOk env)
    {U : Nat} {Γ : List VExpr} {c : VName} {ls : List VLevel} {A : VExpr}
    (h : env.HasType U Γ (.const c ls) A) :
    ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars :=
  (isDefEq_constsOk hdef h).1

/-- Textbook declarative CIC metatheory boundary needed by the `DefEq` delta & post-delta proofs
(`const_after_delta_ok`, `lazy_delta_step_realizes`, `lazy_delta_proj_realizes`):
1. `defeq_cast_expr`: `CtxWF`-guarded type conversion of definitional equality (implied by typing
   uniqueness, identical to `TcEnvMeta.of_type_uniq`),
2. `const_inv`: constant-declaration & universe-arity inversion for well-typed `.const c ls`
   (discharged directly from `VEnv.DefEqConstsOk env` via `const_inv_of_defEqConstsOk`!),
3. `proj_congr`: definitional-equality congruence for `TrProj` on equivalent projected structs. -/
structure TcDeltaCicMeta (env : SpecVEnv) (lkenv : LkEnv) : Prop where
  defeq_cast_expr : ∀ {U Γ e1 e2 T1 T2},
    env.CtxWF U Γ →
    env.IsDefEq U Γ e1 e2 T1 →
    env.HasType U Γ e1 T2 →
    env.IsDefEq U Γ e1 e2 T2
  const_inv : ∀ {U Γ c ls A},
    env.CtxWF U Γ →
    env.HasType U Γ (.const c ls) A →
    ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars
  proj_congr : ∀ {U Γ snN idxN te' se' teTy seTy tN' sN' tProjTy sProjTy A},
    env.CtxWF U Γ →
    TrProj env lkenv U Γ snN idxN te' teTy tN' tProjTy →
    TrProj env lkenv U Γ snN idxN se' seTy sN' sProjTy →
    env.IsDefEq U Γ te' se' teTy →
    env.HasType U Γ tN' A →
    env.IsDefEq U Γ tN' sN' A

/-- Construct `TcDeltaCicMeta` from standard `CtxWF`-guarded typing uniqueness,
`VEnv.DefEqConstsOk`, and `TrProj` congruence. -/
theorem TcDeltaCicMeta.of_type_uniq_and_defEqConstsOk {env : SpecVEnv} {lkenv : LkEnv}
    (hdef : vEnvDefEqConstsOk env)
    (huniq : ∀ {U Γ e T1 T2}, env.CtxWF U Γ →
      env.HasType U Γ e T1 → env.HasType U Γ e T2 → ∃ u, env.IsDefEq U Γ T1 T2 (.sort u))
    (hproj : ∀ {U Γ snN idxN te' se' teTy seTy tN' sN' tProjTy sProjTy A},
      env.CtxWF U Γ →
      TrProj env lkenv U Γ snN idxN te' teTy tN' tProjTy →
      TrProj env lkenv U Γ snN idxN se' seTy sN' sProjTy →
      env.IsDefEq U Γ te' se' teTy →
      env.HasType U Γ tN' A →
      env.IsDefEq U Γ tN' sN' A) :
    TcDeltaCicMeta env lkenv where
  defeq_cast_expr := fun hwf hd ht => let ⟨_, hT⟩ := huniq hwf hd.refl_l ht; .defeq hT hd
  const_inv := fun _ ht => const_inv_of_defEqConstsOk hdef ht
  proj_congr := fun hwf hpt hps heq ht => hproj hwf hpt hps heq ht

theorem trExprS_foldl_app_head {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} :
    ∀ {args : List LkExpr} {hd : LkExpr} {v : VExpr},
      TrExprS env lkenv lps Δ (args.foldl .app hd) v →
      ∃ hd', TrExprS env lkenv lps Δ hd hd'
  | [], _, v, h => ⟨v, h⟩
  | a :: rest, hd, _, h => by
    obtain ⟨fa', hfa'⟩ := trExprS_foldl_app_head (args := rest) (hd := .app hd a) h
    cases hfa' with
    | app hhd _ => exact ⟨_, hhd⟩

theorem trExprS_foldl_app_const {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {nm : LkName} {ls : List LkLevel} {args : List LkExpr} {v : VExpr}
    (h : TrExprS env lkenv lps Δ (args.foldl .app (.const nm ls)) v) :
    ∃ us, lkLevelsToVLevels lps ls = some us := by
  obtain ⟨hd', hhd'⟩ := trExprS_foldl_app_head h
  cases hhd' with
  | const hus => exact ⟨_, hus⟩

theorem fvar_after_delta_isDefEq {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {id : LkName} {tN' sN' A : VExpr}
    (htrT : TrExprS env lkenv lps Δ (.fvar id) tN')
    (htrS : TrExprS env lkenv lps Δ (.fvar id) sN')
    (htT : env.HasType lps.length Δ.toVCtx tN' A) :
    env.IsDefEq lps.length Δ.toVCtx tN' sN' A := by
  cases htrT with
  | fvar h1 =>
    cases htrS with
    | fvar h2 =>
      rw [h1] at h2
      cases Option.some.inj h2
      exact htT

theorem const_after_delta_isDefEq {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {nm : LkName} {l1 l2 : List LkLevel} {tN' sN' A : VExpr}
    (hdm : TcDeltaCicMeta env lkenv) (hwf : env.CtxWF lps.length Δ.toVCtx)
    (htrT : TrExprS env lkenv lps Δ (.const nm l1) tN')
    (htrS : TrExprS env lkenv lps Δ (.const nm l2) sN')
    (htT : env.HasType lps.length Δ.toVCtx tN' A)
    (hLeq : ∀ us1 us2, lkLevelsToVLevels lps l1 = some us1 →
      lkLevelsToVLevels lps l2 = some us2 → VLevel.ListEquiv us1 us2) :
    env.IsDefEq lps.length Δ.toVCtx tN' sN' A := by
  cases htrT with
  | const hu1 =>
    cases htrS with
    | const hu2 =>
      have heq := hLeq _ _ hu1 hu2
      obtain ⟨ci, hc, hl1⟩ := hdm.const_inv hwf htT
      have hl2 : _ = ci.uvars := (VLevel.listEquiv_length heq).symm.trans hl1
      have hDF := VEnv.IsDefEq.constDF (Γ := Δ.toVCtx) hc hl1 hl2
        (lkLevelsToVLevels_wf hu1).2 (lkLevelsToVLevels_wf hu2).2 heq
      exact hdm.defeq_cast_expr hwf hDF htT

/-! ## 2. Tracked `LkHeapMap` Level Lists & Low-Level `LkLiveHeapInv` Cell Extractors -/

/-- Tracked live-heap denotation of `List LkLevel` inside `H : LkHeapMap`. -/
@[expose] def LiveLevelsIn (H : LkHeapMap) (p : BitVec 64) (ls : List LkLevel) : Prop :=
  LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) ls p

/-- Non-negative `int32_t mp_size` bound (`limbs.length < 2^31`) for live `mpz` objects in `H`. -/
@[expose] def LkHeapMpzWf (H : LkHeapMap) : Prop :=
  ∀ p o mpAlloc mpSize mpD limbs limbCap,
    H p = some o → o.pay = .mpz mpAlloc mpSize mpD limbs limbCap → limbs.length < 2 ^ 31

/-- Universe-level AST size bound (`lkLevelSize u < 2^60`) for live levels in `H`, matching
`Core/ProofsLevelCanonicalMain.lkLevelIsEquivalentSpec438`. -/
@[expose] def LkHeapLevelSizeWf (H : LkHeapMap) : Prop :=
  ∀ p u, LiveLevelIn H p u → lkLevelSize u < 2 ^ 60

/-- Concrete single-threaded RC safety margin `n`: either `n < rc.toNat ∧ rc.toNat < 2^31` or
saturated `rc = lkRcStuckSt` (`0x80010000#32`, where `lkIncRcN`/`lkDecRc1` are no-ops), ensuring
at least `n` in-place `lk_dec` decrements without hitting last-ref (`1#32` or `lkRcLastMt`). -/
@[expose] def lkRcGt (n : Nat) (rc : BitVec 32) : Prop :=
  (n < rc.toNat ∧ rc.toNat < 2 ^ 31) ∨ rc = lkRcStuckSt

/-- Concrete RC-non-decreasing heap extension (`H ⊆_heap H'` and every live object's `lkRcGt`
margin is preserved), satisfied by reflexivity, fresh C0 allocations (`H.insert r eo` with
`H r = none`), and `lk_inc`! -/
@[expose] def LkHeapExt (H H' : LkHeapMap) : Prop :=
  H ⊆_heap H' ∧
  ∀ p o o' n, H p = some o → H' p = some o' → lkRcGt n o.hdr.rc → lkRcGt n o'.hdr.rc

theorem LkHeapExt.refl (H : LkHeapMap) : LkHeapExt H H :=
  ⟨LkHeapLe.refl H, fun _ _ _ _ h1 h2 hrc => by rw [h1] at h2; cases h2; exact hrc⟩

theorem LkHeapExt.trans {H1 H2 H3 : LkHeapMap} (h12 : LkHeapExt H1 H2) (h23 : LkHeapExt H2 H3) :
    LkHeapExt H1 H3 := by
  refine ⟨LkHeapLe.trans h12.1 h23.1, fun p o1 o3 n h1 h3 hrc => ?_⟩
  obtain ⟨o2, h2, _⟩ := h12.1 p o1 trivial h1
  exact h23.2 p o2 o3 n h2 h3 (h12.2 p o1 o2 n h1 h2 hrc)

theorem lkHeapExt_of_alloc {H : LkHeapMap} {q : BitVec 64} {obj : LkHeapObj}
    (hfresh : H q = none) : LkHeapExt H (H.insert q obj) := by
  refine ⟨lkHeapLe_of_alloc hfresh, fun p o o' n hp hp' hrc => ?_⟩
  have hne : p ≠ q := fun heq => by rw [heq, hfresh] at hp; cases hp
  simp only [LkHeapMap.insert, hne, ↓reduceIte, hp] at hp'
  cases hp'; exact hrc

/-- Tracked live-heap denotation of `LkReducibilityHints` inside `H : LkHeapMap`. -/
@[expose] def LiveRhIn (H : LkHeapMap) (p : BitVec 64) (rh : LkReducibilityHints) : Prop :=
  rh.Realizes H LkPersistMap.empty p

theorem liveRhIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapLeOn S H H') {p : BitVec 64} (hS : isTaggedScalar p = false → S p)
    {rh : LkReducibilityHints} (h : LiveRhIn H p rh) : LiveRhIn H' p rh := by
  cases rh with
  | opaqueHint | abbrevHint => exact h
  | regularHint _ => exact lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn (hS h.2.1) h

theorem liveRhIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64}
    {rh : LkReducibilityHints} (h : LiveRhIn H p rh) : LiveRhIn H' p rh :=
  liveRhIn_mono_on hm (fun _ => trivial) h

theorem liveLevelsIn_size_lt {H : LkHeapMap} (hsz : LkHeapLevelSizeWf H) :
    ∀ {p : BitVec 64} {ls : List LkLevel}, LiveLevelsIn H p ls →
      ∀ u ∈ ls, lkLevelSize u < 2 ^ 60
  | _, [], _, _, hu => nomatch hu
  | _, u0 :: rest, hp, u, hu => by
    rcases hp with ⟨hP, tP, _, hu0, ht⟩
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact hsz hP u hu0
    · exact liveLevelsIn_size_lt hsz ht u hmem

theorem liveLevelsIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p)
    {ls : List LkLevel} (h : LiveLevelsIn H p ls) : LiveLevelsIn H' p ls :=
  lkListRealizes_monoOn hm.to_lkHeapMonoOn hcl
    (fun _ _ hSq => liveLevelIn_mono_on hm hcl hSq) hS h

theorem liveLevelsIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64}
    {ls : List LkLevel} (h : LiveLevelsIn H p ls) : LiveLevelsIn H' p ls :=
  liveLevelsIn_mono_on hm (heapClosed_true H) trivial h

theorem liveLevelsIn_func {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64}
    {a b : List LkLevel} (ha : LiveLevelsIn H p a) (hb : LiveLevelsIn H p b) : a = b :=
  lkListRealizes_det (R := LkLevel.Realizes H LkPersistMap.empty) (lkHeapWf_twoZoneWf hwf)
    (fun _ _ _ h1 h2 => lkLevel_realizes_det (lkHeapWf_twoZoneWf hwf) h1 h2) ha hb

theorem array64_getElem_upCell64 :
    ∀ {xs : List (BitVec 64)} {base : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64},
      (array64 base xs ⋆ F) m →
      ∀ (i : Nat) (hi : i < xs.length),
        UpCell64 m (base + BitVec.ofNat 64 (i * 8)) xs[i]
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, base, F, m, hm, 0, _ => by
    rw [array64_cons, sep_assoc] at hm
    have h0 : UpCell64 m base x := ⟨array64 (base + 8#64) xs ⋆ F, hm⟩
    simpa only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero] using h0
  | x :: xs, base, F, m, hm, i + 1, hi => by
    rw [array64_cons, sep_assoc, sep_comm (cell64 base x), sep_assoc] at hm
    have ih := array64_getElem_upCell64 (xs := xs) (base := base + 8#64)
      (F := F ⋆ cell64 base x) hm i (Nat.lt_of_succ_lt_succ hi)
    have haddr : base + 8#64 + BitVec.ofNat 64 (i * 8) =
        base + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    simpa [haddr] using ih

private theorem liveHeap_obj_wf {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (ho : H p = some o) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ o.pay.Wf o.hdr o.cap ∧
    ∃ F, (o.atPtr p ⋆ F) m := by
  obtain ⟨F, hsep⟩ := lkLiveHeapInv_obj_sep hinv ho
  rcases hinv with ⟨_, hs⟩
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hs
  have w := hwf p o ho
  exact ⟨w.1, w.2.1, w.2.2.2.2.2.1, F, hsep⟩

private theorem liveCtor_extract {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (o : LkHeapObj) (F : Mem 64 → Prop),
      H p = some o ∧ o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧
      o.pay = .ctor objs sc ∧ o.pay.Wf o.hdr o.cap ∧
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
       bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ F) m := by
  rcases hc with ⟨hp0, hns, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hpers, _⟩⟩
  · obtain ⟨_, _, hwf, F, hobj⟩ := liveHeap_obj_wf hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj
    rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    refine ⟨hp0, hns, o, region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
        (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ F, ho, htag, hoth, hpay, hwf, ?_⟩
    fperm hobj
  · cases hpers

theorem liveCtor_upHdrAt {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ hdr : LeanObjHdr, hdr.tag.toNat = tag ∧ UpHdrAt m p hdr := by
  obtain ⟨hp0, hns, o, F, _, htag, _, _, _, hm⟩ := liveCtor_extract hinv hc
  rw [sep_assoc, sep_assoc] at hm
  exact ⟨hp0, hns, o.hdr, htag, _, hm⟩

theorem liveCtor_upField {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    {i : Nat} (hi : i < objs.length) :
    UpCell64 m (p + BitVec.ofNat 64 (8 + i * 8)) objs[i] := by
  obtain ⟨_, _, o, F, _, _, _, _, _, hm⟩ := liveCtor_extract hinv hc
  have hm' : (array64 (p + 8#64) objs ⋆
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
       bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ F)) m := by
    fperm hm
  have hc' := array64_getElem_upCell64 hm' i hi
  have haddr : p + 8#64 + BitVec.ofNat 64 (i * 8) = p + BitVec.ofNat 64 (8 + i * 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simpa only [haddr] using hc'

theorem liveCtor_ctorGetSpec {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    {i : Nat} (hi : i < objs.length) (hi32 : i < 2 ^ 32)
    {Q : Post [i64]} {X : XPost} (hQ : Q (objs[i], ()) m) :
    lkCtorGetSpec (p, BitVec.ofNat 32 i, ()) m Q X := by
  obtain ⟨R, hR⟩ := liveCtor_upField hinv hc hi
  have hmul : i * 8 < 2 ^ 64 := by omega
  have hoff : p + 8#64 + ((BitVec.ofNat 32 i).setWidth 64 <<< 3) =
      p + BitVec.ofNat 64 (8 + i * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64), Nat.mod_eq_of_lt hmul]
  exact ⟨objs[i], R, by rwa [hoff], hQ⟩

theorem liveCtor_upScalar64 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {w : BitVec 64} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs (scalarToBytes i64 w)) :
    UpCell64 m (p + BitVec.ofNat 64 (8 + objs.length * 8)) w := by
  obtain ⟨_, _, o, F, _, _, _, _, _, hm⟩ := liveCtor_extract hinv hc
  change (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
    cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) w ⋆ F) m at hm
  exact ⟨LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆ F, by fperm hm⟩

theorem liveCtor_upScalar32 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {v : BitVec 32} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [] (scalarToBytes i32 v)) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop),
      hdr.tag.toNat = tag ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell (t := i32) (p + 8#64) v ⋆ F) m
    := by
  obtain ⟨_, _, o, F, _, htag, _, _, _, hm⟩ := liveCtor_extract hinv hc
  simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, array64_nil] at hm
  change (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ emp ⋆ cell (t := i32) (p + 8#64) v ⋆ F) m at hm
  have hm' : (emp ⋆ (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      cell (t := i32) (p + 8#64) v ⋆ F)) m := by fperm hm
  rw [emp_sep] at hm'
  exact ⟨o.hdr, F, htag, hm'⟩

/-! ## 3. Concrete `LkLiveHeapInv` -> `UpNatAt`, `lkStringMemAt`, `UpNameAt`, & Specs -/

/-- Exact bridge from `LiveNatIn H p n` + `LkLiveHeapInv rt H m` to read-only `UpNatAt m p n`. -/
theorem liveNatIn_upNatAt {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {n : Nat} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzWf H) (h : LiveNatIn H p n) :
    UpNatAt m p n := by
  rcases h with hden | ⟨_, _, _, _, hpers, _⟩
  · unfold UpNatAt
    rcases hden with ⟨hle, hp⟩ | ⟨hgt, o, a, s, mpD, limbs, lcap, ho, _, hpay, hd0, hsz,
        hpos, htop, hval⟩
    · rw [ite_eq_left hle]; exact hp
    · rw [ite_eq_right (by omega : ¬ n ≤ lkMaxSmallNat)]
      obtain ⟨hp0, hns, _, F, hobj⟩ := liveHeap_obj_wf hinv ho
      have hlt31 : limbs.length < 2 ^ 31 := hmpz p o a s mpD limbs lcap ho hpay
      have hsEq : s = BitVec.ofNat 32 limbs.length :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hsz)
      dsimp only [LkHeapObj.atPtr] at hobj
      rw [hpay] at hobj
      dsimp only [LkObjPayload.atPtr] at hobj
      rw [ite_eq_right hd0] at hobj
      have hszCell : UpCell32 m (p + 12#64) (BitVec.ofNat 32 limbs.length) := by
        rw [hsEq] at hobj
        exact ⟨LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) a ⋆
          cell64 (p + 16#64) mpD ⋆ region (p + 24#64) (o.cap - 24) ⋆
          array64 mpD limbs ⋆
          region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (lcap - limbs.length * 8) ⋆ F,
          by fperm hobj⟩
      have hmpDCell : UpCell64 m (p + 16#64) mpD :=
        ⟨LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) a ⋆
          cell (t := i32) (p + 12#64) s ⋆ region (p + 24#64) (o.cap - 24) ⋆
          array64 mpD limbs ⋆
          region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (lcap - limbs.length * 8) ⋆ F,
          by fperm hobj⟩
      have hRa : (array64 mpD limbs ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) a ⋆
           cell (t := i32) (p + 12#64) s ⋆ cell64 (p + 16#64) mpD ⋆
           region (p + 24#64) (o.cap - 24) ⋆
           region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (lcap - limbs.length * 8) ⋆ F)) m := by
        fperm hobj
      exact ⟨hp0, hns, limbs, mpD, hpos, hlt31, htop, hval, hszCell, hmpDCell,
        array64_getElem_upCell64 hRa⟩
  · cases hpers

/-- Exact bridge from `LiveStrIn H p bs` + `LkLiveHeapInv rt H m` to `lkStringMemAt p bs m`. -/
theorem liveStrIn_lkStringMemAt {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {bs : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (h : LiveStrIn H p bs) :
    lkStringMemAt p bs m := by
  rcases h with ⟨_, _, hlt, ⟨o, sz, ac, ul, ho, _, hpay, hsz⟩ | ⟨_, _, _, _, hpers, _⟩⟩
  · subst hsz
    obtain ⟨_, _, _, F, hobj⟩ := liveHeap_obj_wf hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj
    rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    have hfit : bs.length + [0].length ≤ 2 ^ 64 := by simp; omega
    have hsp : bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) :=
      eq_append_At (p + 32#64) bs [0] hfit
    rw [hsp] at hobj
    refine ⟨hlt, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 ul) ⋆
      bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0] ⋆
      region (p + BitVec.ofNat 64 (32 + (bs ++ [0]).length))
        (o.cap - (32 + (bs ++ [0]).length)) ⋆ F), ?_⟩
    fperm hobj
  · cases hpers

/-- Exact bridge from `LiveNameIn H p nm` + `LkLiveHeapInv rt H m` to read-only `UpNameAt m p nm`.
-/
theorem liveNameIn_upNameAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzWf H) :
    ∀ {p : BitVec 64} {nm : LkName}, LiveNameIn H p nm → UpNameAt m p nm
  | p, .anonymous, h => h
  | p, .str pre bs, h => by
    rcases h with ⟨pp, sp, hc, hpre, hstr⟩
    obtain ⟨hp0, hns, hdr, htag, hhdr⟩ := liveCtor_upHdrAt hinv hc
    have htag8 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
    have hpp := liveCtor_upField hinv hc (i := 0) (by simp)
    have hsp := liveCtor_upField hinv hc (i := 1) (by simp)
    have hh := liveCtor_upScalar64 hinv hc
    refine ⟨hp0, hns, ⟨hdr, htag8, hhdr⟩, pp, sp, hpp, hsp, hh,
      liveNameIn_upNameAt hinv hmpz hpre, liveStrIn_lkStringMemAt hinv hstr⟩
  | p, .num pre n, h => by
    rcases h with ⟨pp, np, hc, hpre, hnat⟩
    obtain ⟨hp0, hns, hdr, htag, hhdr⟩ := liveCtor_upHdrAt hinv hc
    have htag8 : hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
    have hpp := liveCtor_upField hinv hc (i := 0) (by simp)
    have hnp := liveCtor_upField hinv hc (i := 1) (by simp)
    have hh := liveCtor_upScalar64 hinv hc
    refine ⟨hp0, hns, ⟨hdr, htag8, hhdr⟩, pp, np, hpp, hnp, hh,
      liveNameIn_upNameAt hinv hmpz hpre, liveNatIn_upNatAt hinv hmpz hnat⟩

theorem liveNameIn_lkNameEqSpec {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {pool p1 p2 : BitVec 64} {n1 n2 : LkName} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzWf H)
    (h1 : LiveNameIn H p1 n1) (h2 : LiveNameIn H p2 n2)
    (hQ : Q (if n1 = n2 then 1#32 else 0#32, ()) m) :
    Env.ProofsUpstreamBase.lkNameEqSpec (pool, p1, p2, ()) m Q X :=
  ⟨n1, n2, liveNameIn_upNameAt hinv hmpz h1, liveNameIn_upNameAt hinv hmpz h2, hQ⟩

theorem liveNatIn_lkNatBeqRoSpec {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {pool p1 p2 : BitVec 64} {n1 n2 : Nat} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzWf H)
    (h1 : LiveNatIn H p1 n1) (h2 : LiveNatIn H p2 n2)
    (hQ : Q (if n1 = n2 then 1#64 else 0#64, ()) m) :
    Env.ProofsUpstreamBase.lkNatBeqRoSpec (pool, p1, p2, ()) m Q X := by
  dsimp only [Env.ProofsUpstreamBase.lkNatBeqRoSpec]
  by_cases hp : p1 = p2
  · rw [ite_eq_left hp]
    have heq : n1 = n2 := liveNatIn_func (lkLiveHeapInv_wf hinv) (hp ▸ h1) h2
    rw [ite_eq_left heq] at hQ; exact hQ
  · rw [ite_eq_right hp]
    exact ⟨n1, n2, liveNatIn_upNatAt hinv hmpz h1, liveNatIn_upNatAt hinv hmpz h2, hQ⟩

/-! ## 4. Concrete `LkLiveHeapInv` -> `Expr`, `CInfo`, `Hints`, `List`, & `State` Spec Bridges -/

/-- Exact constructor tag (`0..11`) of a kernel `LkExpr`. -/
@[expose] def lkExprTag : LkExpr → Nat
  | .bvar _ => 0
  | .fvar _ => 1
  | .mvar _ => 2
  | .sort _ => 3
  | .const _ _ => 4
  | .app _ _ => 5
  | .lam _ _ _ _ => 6
  | .forallE _ _ _ _ => 7
  | .letE _ _ _ _ _ => 8
  | .lit _ => 9
  | .mdata _ _ => 10
  | .proj _ _ _ => 11

theorem liveExprIn_upHdrAt {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p e) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ hdr : LeanObjHdr, hdr.tag.toNat = lkExprTag e ∧ UpHdrAt m p hdr := by
  cases e with
  | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | fvar _ => rcases he with ⟨_, hc, _⟩; exact liveCtor_upHdrAt hinv hc
  | mvar _ => rcases he with ⟨_, hc, _⟩; exact liveCtor_upHdrAt hinv hc
  | sort _ => rcases he with ⟨_, hc, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | const _ _ => rcases he with ⟨_, _, hc, _, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | app _ _ => rcases he with ⟨_, _, hc, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | lam _ _ _ _ => rcases he with ⟨_, _, _, hc, _, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | forallE _ _ _ _ => rcases he with ⟨_, _, _, hc, _, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | lit _ => rcases he with ⟨_, hc, _⟩; exact liveCtor_upHdrAt hinv hc
  | mdata _ _ => rcases he with ⟨_, _, hc, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | proj _ _ _ => rcases he with ⟨_, _, _, hc, _, _, _⟩; exact liveCtor_upHdrAt hinv hc

theorem liveExprIn_lkObjTagSpec {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p e)
    (hQ : Q (BitVec.ofNat 32 (lkExprTag e), ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveExprIn_upHdrAt hinv he
  dsimp only [lkObjTagSpec]
  rw [ite_eq_right (by simp [hns])]
  have hsw : hdr.tag.setWidth 32 = BitVec.ofNat 32 (lkExprTag e) := by
    apply BitVec.eq_of_toNat_eq
    have hlt := hdr.tag.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, htag,
      Nat.mod_eq_of_lt (by omega : lkExprTag e < 2 ^ 32)]
  exact ⟨hdr, R, hR, hsw ▸ hQ⟩

theorem liveExprIn_const_ctorGet0 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {nm : LkName} {ls : List LkLevel} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.const nm ls))
    (hQ : ∀ np, LiveNameIn H np nm → Q (np, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases he with ⟨np, lp, hc, hnm, _, _⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) (hQ np hnm)

theorem liveExprIn_const_ctorGet1 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {nm : LkName} {ls : List LkLevel} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.const nm ls))
    (hQ : ∀ lp, LiveLevelsIn H lp ls → Q (lp, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  rcases he with ⟨np, lp, hc, _, hls, _⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 1) (by simp) (by decide) (hQ lp hls)

theorem liveExprIn_fvar_ctorGet0 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {id : LkName} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.fvar id))
    (hQ : ∀ np, LiveNameIn H np id → Q (np, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases he with ⟨np, hc, hnm⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) (hQ np hnm)

theorem liveExprIn_proj_ctorGet0 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {sn : LkName} {idx : Nat} {e : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.proj sn idx e))
    (hQ : ∀ sp, LiveNameIn H sp sn → Q (sp, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases he with ⟨sp, ip, ep, hc, hsn, _, _⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) (hQ sp hsn)

theorem liveExprIn_proj_ctorGet1 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {sn : LkName} {idx : Nat} {e : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.proj sn idx e))
    (hQ : ∀ ip, LiveNatIn H ip idx → Q (ip, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  rcases he with ⟨sp, ip, ep, hc, _, hidx, _⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 1) (by simp) (by decide) (hQ ip hidx)

theorem liveExprIn_proj_ctorGet2 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {sn : LkName} {idx : Nat} {e : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.proj sn idx e))
    (hQ : ∀ ep, LiveExprIn H ep e → Q (ep, ()) m) :
    lkCtorGetSpec (p, 2#32, ()) m Q X := by
  rcases he with ⟨sp, ip, ep, hc, _, _, he'⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 2) (by simp) (by decide) (hQ ep he')

/-- Pure application-spine decomposition `e ↦ (hd, args)` such that `e = args.foldl .app hd`
and `hd` is not an `.app`. -/
@[expose] def lkExprAppDecomp : LkExpr → LkExpr × List LkExpr
  | .app f a =>
    let (hd, args) := lkExprAppDecomp f
    (hd, args ++ [a])
  | e => (e, [])

theorem lkExprAppDecomp_eq : ∀ e : LkExpr,
    (lkExprAppDecomp e).2.foldl .app (lkExprAppDecomp e).1 = e
  | .app f a => by
    have ih := lkExprAppDecomp_eq f
    dsimp only [lkExprAppDecomp]
    rw [List.foldl_append, ih]; rfl
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lam _ _ _ _
  | .forallE _ _ _ _ | .letE _ _ _ _ _ | .lit _ | .mdata _ _ | .proj _ _ _ => rfl

theorem lkExprAppDecomp_head_ne_app : ∀ e : LkExpr, lkExprTag (lkExprAppDecomp e).1 ≠ 5
  | .app f _ => lkExprAppDecomp_head_ne_app f
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lam _ _ _ _
  | .forallE _ _ _ _ | .letE _ _ _ _ _ | .lit _ | .mdata _ _ | .proj _ _ _ => by
    simp only [lkExprAppDecomp, lkExprTag]; decide

theorem lkExprAppDecomp_foldl_app :
    ∀ (args : List LkExpr) (hd : LkExpr),
      lkExprAppDecomp (args.foldl .app hd) =
        ((lkExprAppDecomp hd).1, (lkExprAppDecomp hd).2 ++ args)
  | [], hd => by simp only [List.foldl_nil, List.append_nil]
  | a :: rest, hd => by
    have ih := lkExprAppDecomp_foldl_app rest (.app hd a)
    dsimp only [List.foldl_cons, lkExprAppDecomp] at ih ⊢
    rw [ih, List.append_assoc]; rfl

theorem lkExprAppDecomp_foldl_const (nm : LkName) (ls : List LkLevel) (args : List LkExpr) :
    lkExprAppDecomp (args.foldl .app (.const nm ls)) = (.const nm ls, args) := by
  have h := lkExprAppDecomp_foldl_app args (.const nm ls)
  simpa only [lkExprAppDecomp, List.nil_append] using h

theorem liveExprIn_appSpine {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e →
      ∃ hdP : BitVec 64,
        lkAppSpineMem m p hdP (lkExprAppDecomp e).2.length ∧
        LiveExprIn H hdP (lkExprAppDecomp e).1
  | p, .app f a, he => by
    rcases he with ⟨fp, ap, hc, hf, _⟩
    obtain ⟨_, hns, o, F, _, htag, _, _, _, hm⟩ := liveCtor_extract hinv hc
    obtain ⟨hdP, hsp, hhd⟩ := liveExprIn_appSpine hinv hf
    dsimp only [lkExprAppDecomp]
    rw [List.length_append, List.length_singleton]
    refine ⟨hdP, ⟨hns, o.hdr, fp,
      array64 (p + 8#64 + 8#64) [ap] ⋆
        bytes (p + BitVec.ofNat 64 (8 + [fp, ap].length * 8))
          (scalarToBytes i64 (LkExpr.app f a).data) ⋆ F,
      BitVec.eq_of_toNat_eq htag, ?_, hsp⟩, hhd⟩
    rw [array64_cons] at hm
    fperm hm
  | p, .bvar _, he | p, .fvar _, he | p, .mvar _, he | p, .sort _, he
  | p, .const _ _, he | p, .lam _ _ _ _, he | p, .forallE _ _ _ _, he
  | p, .letE _ _ _ _ _, he | p, .lit _, he | p, .mdata _ _, he
  | p, .proj _ _ _, he => by
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveExprIn_upHdrAt hinv he
    refine ⟨p, ⟨rfl, hns, hdr, R, ?_, hR⟩, he⟩
    intro h5
    have : hdr.tag.toNat = 5 := by rw [h5]; rfl
    rw [htag] at this
    cases this

theorem liveExprIn_lkExprGetAppFnSpec {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {e : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p e)
    (hQ : ∀ hdP, LiveExprIn H hdP (lkExprAppDecomp e).1 → Q (hdP, ()) m) :
    lkExprGetAppFnSpec (p, ()) m Q X := by
  obtain ⟨hdP, hsp, hhd⟩ := liveExprIn_appSpine hinv he
  exact ⟨hdP, (lkExprAppDecomp e).2.length, hsp, hQ hdP hhd⟩

theorem liveList_lkListChainAt {α : Type} {R : α → BitVec 64 → Prop} {rt : BitVec 64}
    {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty R xs p → lkListChainAt xs.length p m
  | [], p, h => by rw [h]; rfl
  | _ :: rest, p, h => by
    rcases h with ⟨hp, tp, hc, _, htl⟩
    obtain ⟨_, hns, _, _, _⟩ := liveCtor_upHdrAt hinv hc
    obtain ⟨Rf, hRf⟩ := liveCtor_upField hinv hc (i := 1) (by simp)
    exact ⟨hns, tp, Rf, hRf, liveList_lkListChainAt hinv htl⟩

private theorem liveCInfo_val_cval {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci) :
    ∃ (vp cvp : BitVec 64),
      UpCell64 m (ciP + 8#64) vp ∧ UpCell64 m (vp + 8#64) cvp ∧
      ci.toConstantVal.Realizes H LkPersistMap.empty cvp := by
  cases ci with
  | axInfo v =>
    rcases v with ⟨cv, _⟩; rcases hci with ⟨vp, hc, cvp, hvc, hcv⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | defnInfo v =>
    rcases v with ⟨cv, _, _, _, _⟩; rcases hci with ⟨vp, hc, cvp, _, _, _, hvc, hcv, _, _, _⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | thmInfo v =>
    rcases v with ⟨cv, _, _⟩; rcases hci with ⟨vp, hc, cvp, _, _, hvc, hcv, _, _⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | opaqueInfo v =>
    rcases v with ⟨cv, _, _, _⟩; rcases hci with ⟨vp, hc, cvp, _, _, hvc, hcv, _, _⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | quotInfo v =>
    rcases v with ⟨cv, _⟩; rcases hci with ⟨vp, hc, cvp, hvc, hcv⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | inductInfo v =>
    rcases v with ⟨cv, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases hci with ⟨vp, hc, _, cvp, _, _, _, _, _, hvc, hcv, _, _, _, _, _⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | ctorInfo v =>
    rcases v with ⟨cv, _, _, _, _, _⟩
    rcases hci with ⟨vp, hc, cvp, _, _, _, _, hvc, hcv, _, _, _, _⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | recInfo v =>
    rcases v with ⟨cv, _, _, _, _, _, _, _, _⟩
    rcases hci with ⟨vp, hc, cvp, _, _, _, _, _, _, hvc, hcv, _, _, _, _, _, _⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩

theorem liveCInfoIn_lkCinfoNameSpec {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci)
    (hQ : ∀ np, LiveNameIn H np ci.name → Q (np, ()) m) :
    lkCinfoCValFieldSpec 0 (ciP, ()) m Q X := by
  obtain ⟨vp, cvp, ⟨R1, h1⟩, ⟨R2, h2⟩, hcv⟩ := liveCInfo_val_cval hinv hci
  rcases hci_cv : ci.toConstantVal with ⟨nm, lps, ty⟩
  rw [hci_cv] at hcv
  rcases hcv with ⟨np, _, _, hcvc, hnm, _, _⟩
  obtain ⟨R3, h3⟩ := liveCtor_upField hinv hcvc (i := 0) (by simp)
  have hnmEq : nm = ci.name := by unfold LkConstInfo.name; rw [hci_cv]
  exact ⟨vp, cvp, np, R1, R2, R3, h1, h2, h3, hQ np (hnmEq ▸ hnm)⟩

theorem liveCInfoIn_lkCinfoNumLParamsSpec {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci)
    (hQ : Q (BitVec.ofNat 64 ci.toConstantVal.levelParams.length, ()) m) :
    lkCinfoNumLParamsSpec (ciP, ()) m Q X := by
  obtain ⟨vp, cvp, ⟨R1, h1⟩, ⟨R2, h2⟩, hcv⟩ := liveCInfo_val_cval hinv hci
  rcases hci_cv : ci.toConstantVal with ⟨nm, lps, ty⟩
  rw [hci_cv] at hcv hQ
  rcases hcv with ⟨_, lp, _, hcvc, _, hlps, _⟩
  obtain ⟨R3, h3⟩ := liveCtor_upField hinv hcvc (i := 1) (by simp)
  exact ⟨vp, cvp, lp, lps.length, R1, R2, R3, h1, h2, h3, liveList_lkListChainAt hinv hlps, hQ⟩

theorem liveRh_lkRhValAt {rt : BitVec 64} {H : LkHeapMap} {hp : BitVec 64}
    {rh : LkReducibilityHints} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (h : rh.Realizes H LkPersistMap.empty hp) :
    lkRhValAt hp rh m := by
  cases rh with
  | opaqueHint => exact h
  | abbrevHint => exact h
  | regularHint ht =>
    obtain ⟨_, hns, _, _, _⟩ := liveCtor_upHdrAt hinv h
    obtain ⟨hdr, F, htag, hmem⟩ := liveCtor_upScalar32 hinv h
    exact ⟨hns, hdr, F, BitVec.eq_of_toNat_eq htag, hmem⟩

private theorem liveCInfoIn_upHdrAt {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci) :
    isTaggedScalar ciP = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr ciP hdr ⋆ R) m ∧
      (hdr.tag = 1#8 ↔ ∃ dv, ci = .defnInfo dv) := by
  cases ci with
  | axInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩
  | defnInfo dv =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR, ⟨fun _ => ⟨dv, rfl⟩, fun _ => BitVec.eq_of_toNat_eq htag⟩⟩
  | thmInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩
  | opaqueInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩
  | quotInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩
  | inductInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩
  | ctorInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩
  | recInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩

theorem liveCInfoIn_lkCinfoHintsSpec {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci)
    (hQ : ∀ hp rh, LiveRhIn H hp rh → lkRhValAt hp rh m → Q (hp, ()) m) :
    lkCinfoHintsSpec (ciP, ()) m Q X := by
  obtain ⟨hns, hdr, R, hR, hiff⟩ := liveCInfoIn_upHdrAt hinv hci
  refine ⟨hns, hdr, R, hR, ?_⟩
  by_cases h1 : hdr.tag = 1#8
  · rw [ite_eq_left h1]
    obtain ⟨dv, rfl⟩ := hiff.mp h1
    rcases dv with ⟨_, _, rh, _, _⟩
    rcases hci with ⟨vp, hc, _, _, hp, _, hvc, _, _, hrh, _⟩
    obtain ⟨R1, hR1⟩ := liveCtor_upField hinv hc (i := 0) (by simp)
    obtain ⟨R2, hR2⟩ := liveCtor_upField hinv hvc (i := 2) (by simp)
    exact ⟨vp, hp, R1, R2, hR1, hR2, hQ hp rh hrh (liveRh_lkRhValAt hinv hrh)⟩
  · rw [ite_eq_right h1]
    exact hQ 1#64 .opaqueHint rfl rfl

theorem liveCInfoIn_lkCinfoHasValueSpec {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {ao : BitVec 32} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci)
    (hQ : ∀ r, Q (r, ()) m) :
    lkCinfoHasValueSpec (ciP, ao, ()) m Q X := by
  obtain ⟨hns, hdr, R, hR, _⟩ := liveCInfoIn_upHdrAt hinv hci
  dsimp only [lkCinfoHasValueSpec, lkObjTagSpec]
  rw [ite_eq_right (by simp [hns])]
  exact ⟨hdr, R, hR, hQ _⟩

theorem lkRhValAt_lkRhCompareSpec {h1 h2 : BitVec 64} {rh1 rh2 : LkReducibilityHints}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hr1 : lkRhValAt h1 rh1 m) (hr2 : lkRhValAt h2 rh2 m)
    (hQ : Q (rh1.ordCode rh2, ()) m) :
    lkRhCompareSpec (h1, h2, ()) m Q X :=
  ⟨rh1, rh2, hr1, hr2, hQ⟩

theorem lkRhValAt_lkRhIsRegularSpec {h1 : BitVec 64} {rh1 : LkReducibilityHints}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hr1 : lkRhValAt h1 rh1 m) (hQ : ∀ r, Q (r, ()) m) :
    lkRhIsTagSpec 2#32 (h1, ()) m Q X := by
  dsimp only [lkRhIsTagSpec, lkObjTagSpec]
  cases rh1 with
  | opaqueHint => rw [hr1, ite_eq_left (by decide)]; exact hQ _
  | abbrevHint => rw [hr1, ite_eq_left (by decide)]; exact hQ _
  | regularHint _ =>
    rcases hr1 with ⟨hns, hdr, F, _, hm⟩
    rw [ite_eq_right (by simp [hns])]
    rw [sep_assoc] at hm
    exact ⟨hdr, _, hm, hQ _⟩

/-! ## 5. Heap-Indexed Compiled-Spec Bridges for `lk_tc_level_list_equiv` & `lk_tc_is_delta` -/

/-- Heap-indexed induction over compiled `lkTcLevelListEquivLoop` (`EngineWpState2.lean:768`)
backed by `LkLiveHeapInv` and `LiveLevelsIn` at exact iteration count
`Nat.min ls1.length ls2.length`, threading `H ⊆_heap H'`, pinned `(tc, st, rt, pool)` header cells,
and `lkLevelSize < 2^60` matching `Core/ProofsLevelCanonicalMain.lkLevelIsEquivalentSpec438`! -/
theorem liveLevelsIn_lkTcLevelListEquivLoop {rt tc st pool : BitVec 64}
    {lps : List LkName} {invM : LkHeapMap → Mem 64 → Prop}
    {SLevEqv : Spec [i64, i64, i64, i64] [i32]} {Q : Post [i32]}
    (hLive : ∀ H m, invM H m → LkLiveHeapInv rt H m)
    (hPtrs : ∀ H m, invM H m →
      ∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m)
    (hlev : ∀ p1 p2 u1 u2 H m (Q' : Post [i32]),
      invM H m → LkLiveHeapInv rt H m →
      (∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m) →
      LiveLevelIn H p1 u1 → LiveLevelIn H p2 u2 →
      lkLevelSize u1 < 2 ^ 60 → lkLevelSize u2 < 2 ^ 60 →
      (∀ r H' m', LkHeapExt H H' → invM H' m' →
        (r ≠ 2#32 → r ≠ 0#32 → ∀ v1 v2,
          lkLevelToVLevel lps u1 = some v1 → lkLevelToVLevel lps u2 = some v2 → v1.Equiv v2) →
        Q' (r, ()) m') →
      lkCps SLevEqv (rt, pool, p1, p2, ()) Q' m)
    (hsetErr : ∀ H m (Q' : Post []), invM H m →
      (∀ H' m', LkHeapExt H H' → invM H' m' → Q' () m') →
      lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) Q' m) :
    ∀ {ls1 ls2 : List LkLevel} {p1 p2 : BitVec 64} {H : LkHeapMap} {m : Mem 64},
      invM H m → LiveLevelsIn H p1 ls1 → LiveLevelsIn H p2 ls2 →
      (∀ u ∈ ls1, lkLevelSize u < 2 ^ 60) → (∀ u ∈ ls2, lkLevelSize u < 2 ^ 60) →
      (∀ r H' m', LkHeapExt H H' → invM H' m' →
        (r = 1#32 → ∀ us1 us2, lkLevelsToVLevels lps ls1 = some us1 →
          lkLevelsToVLevels lps ls2 = some us2 → VLevel.ListEquiv us1 us2) →
        Q (r, ()) m') →
      lkTcLevelListEquivLoop SLevEqv tc rt pool (Nat.min ls1.length ls2.length) p1 p2 Q m
  | [], [], p1, p2, H, m, hm, hp1, hp2, _, _, hQ => by
    refine ⟨?_, ?_⟩
    · rw [hp1]; exact Or.inl (by decide)
    · rw [hp1, hp2]
      exact hQ 1#32 H m (LkHeapExt.refl H) hm
        fun _ us1 us2 h1 h2 => by cases h1; cases h2; exact .nil
  | [], _ :: _, p1, p2, H, m, hm, hp1, hp2, _, _, hQ => by
    have hlive := hLive H m hm
    rcases hp2 with ⟨_, _, hc2, _, _⟩
    obtain ⟨_, hns2, _, _, _⟩ := liveCtor_upHdrAt hlive hc2
    have hbit2 : (p2 &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns2; simpa using hns2
    refine ⟨?_, ?_⟩
    · rw [hp1]; exact Or.inl (by decide)
    · rw [ite_eq_right (fun hc => hc.2 hbit2)]
      exact hQ 0#32 H m (LkHeapExt.refl H) hm fun hc => absurd hc (by decide)
  | _ :: _, [], p1, p2, H, m, hm, hp1, hp2, _, _, hQ => by
    have hlive := hLive H m hm
    rcases hp1 with ⟨_, _, hc1, _, _⟩
    obtain ⟨_, hns1, _, _, _⟩ := liveCtor_upHdrAt hlive hc1
    have hbit1 : (p1 &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns1; simpa using hns1
    refine ⟨?_, ?_⟩
    · rw [hp2]; exact Or.inr (by decide)
    · rw [ite_eq_right (fun hc => hc.1 hbit1)]
      exact hQ 0#32 H m (LkHeapExt.refl H) hm fun hc => absurd hc (by decide)
  | u1 :: t1, u2 :: t2, p1, p2, H, m, hm, hp1, hp2, hsz1, hsz2, hQ => by
    have hlive := hLive H m hm
    rcases hp1 with ⟨h1p, t1p, hc1, hu1, ht1⟩
    rcases hp2 with ⟨h2p, t2p, hc2, hu2, ht2⟩
    obtain ⟨_, hns1, _, _, _⟩ := liveCtor_upHdrAt hlive hc1
    obtain ⟨_, hns2, _, _, _⟩ := liveCtor_upHdrAt hlive hc2
    have hbit1 : (p1 &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns1; simpa using hns1
    have hbit2 : (p2 &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns2; simpa using hns2
    obtain ⟨R1h, h1h⟩ := liveCtor_upField hlive hc1 (i := 0) (by simp)
    obtain ⟨R2h, h2h⟩ := liveCtor_upField hlive hc2 (i := 0) (by simp)
    rw [show Nat.min (u1 :: t1).length (u2 :: t2).length = Nat.min t1.length t2.length + 1 by
      simp [Nat.succ_min_succ]]
    refine ⟨hbit1, hbit2, ⟨h1p, R1h, h1h, ⟨h2p, R2h, h2h, ?_⟩⟩⟩
    refine hlev h1p h2p u1 u2 H m _ hm hlive (hPtrs H m hm) hu1 hu2
      (hsz1 u1 List.mem_cons_self) (hsz2 u2 List.mem_cons_self) fun eq H3 m3 hext3 hm3 heqv => ?_
    dsimp only
    by_cases he2 : eq = 2#32
    · rw [ite_eq_left he2]
      exact hsetErr H3 m3 _ hm3 fun H4 m4 hext4 hm4 =>
        hQ 2#32 H4 m4 (LkHeapExt.trans hext3 hext4) hm4 fun hc => absurd hc (by decide)
    · rw [ite_eq_right he2]
      by_cases he0 : eq = 0#32
      · rw [ite_eq_left he0]
        exact hQ 0#32 H3 m3 hext3 hm3 fun hc => absurd hc (by decide)
      · rw [ite_eq_right he0]
        have hlive3 := hLive H3 m3 hm3
        have hc1' := lkTwoZoneCtor_monoOn hext3.1.to_lkHeapMonoOn trivial hc1
        have hc2' := lkTwoZoneCtor_monoOn hext3.1.to_lkHeapMonoOn trivial hc2
        obtain ⟨R1t, h1t⟩ := liveCtor_upField hlive3 hc1' (i := 1) (by simp)
        obtain ⟨R2t, h2t⟩ := liveCtor_upField hlive3 hc2' (i := 1) (by simp)
        refine ⟨t1p, R1t, h1t, ⟨t2p, R2t, h2t, ?_⟩⟩
        exact liveLevelsIn_lkTcLevelListEquivLoop hLive hPtrs hlev hsetErr hm3
          (liveLevelsIn_mono hext3.1 ht1) (liveLevelsIn_mono hext3.1 ht2)
          (fun u hu => hsz1 u (List.mem_cons_of_mem _ hu))
          (fun u hu => hsz2 u (List.mem_cons_of_mem _ hu))
          fun r H' m' hext' hm' htlEq =>
            hQ r H' m' (LkHeapExt.trans hext3 hext') hm' fun hr1 us1 us2 hl1 hl2 => by
              simp only [lkLevelsToVLevels] at hl1 hl2
              cases hlu1 : lkLevelToVLevel lps u1 with
              | none => rw [hlu1] at hl1; cases hl1
              | some v1 =>
                cases hlt1 : lkLevelsToVLevels lps t1 with
                | none => rw [hlu1, hlt1] at hl1; cases hl1
                | some vs1 =>
                  rw [hlu1, hlt1] at hl1; cases hl1
                  cases hlu2 : lkLevelToVLevel lps u2 with
                  | none => rw [hlu2] at hl2; cases hl2
                  | some v2 =>
                    cases hlt2 : lkLevelsToVLevels lps t2 with
                    | none => rw [hlu2, hlt2] at hl2; cases hl2
                    | some vs2 =>
                      rw [hlu2, hlt2] at hl2; cases hl2
                      exact .cons (heqv he2 he0 v1 v2 hlu1 hlu2) (htlEq hr1 vs1 vs2 hlt1 hlt2)

/-- Direct heap-indexed discharge of compiled `lkTcLevelListEquivSpec` (`EngineWpState2.lean:786`)
from `LkLiveHeapInv` + `LiveLevelsIn` + `lkLevelSize < 2^60`! -/
theorem liveLevelsIn_lkTcLevelListEquivSpec {rt tc st pool : BitVec 64}
    {lps : List LkName} {invM : LkHeapMap → Mem 64 → Prop}
    {SLevEqv : Spec [i64, i64, i64, i64] [i32]}
    {ls1 ls2 : List LkLevel} {p1 p2 : BitVec 64} {H : LkHeapMap} {m : Mem 64} {Q : Post [i32]}
    {X : XPost}
    (hm : invM H m)
    (hLive : ∀ H0 m0, invM H0 m0 → LkLiveHeapInv rt H0 m0)
    (hPtrs : ∀ H0 m0, invM H0 m0 →
      ∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m0)
    (hp1 : LiveLevelsIn H p1 ls1) (hp2 : LiveLevelsIn H p2 ls2)
    (hsz1 : ∀ u ∈ ls1, lkLevelSize u < 2 ^ 60) (hsz2 : ∀ u ∈ ls2, lkLevelSize u < 2 ^ 60)
    (hlev : ∀ q1 q2 u1 u2 H0 m0 (Q' : Post [i32]),
      invM H0 m0 → LkLiveHeapInv rt H0 m0 →
      (∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m0) →
      LiveLevelIn H0 q1 u1 → LiveLevelIn H0 q2 u2 →
      lkLevelSize u1 < 2 ^ 60 → lkLevelSize u2 < 2 ^ 60 →
      (∀ r H' m', LkHeapExt H0 H' → invM H' m' →
        (r ≠ 2#32 → r ≠ 0#32 → ∀ v1 v2,
          lkLevelToVLevel lps u1 = some v1 → lkLevelToVLevel lps u2 = some v2 → v1.Equiv v2) →
        Q' (r, ()) m') →
      lkCps SLevEqv (rt, pool, q1, q2, ()) Q' m0)
    (hsetErr : ∀ H0 m0 (Q' : Post []), invM H0 m0 →
      (∀ H' m', LkHeapExt H0 H' → invM H' m' → Q' () m') →
      lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) Q' m0)
    (hQ : ∀ r H' m', LkHeapExt H H' → invM H' m' →
      (r = 1#32 → ∀ us1 us2, lkLevelsToVLevels lps ls1 = some us1 →
        lkLevelsToVLevels lps ls2 = some us2 → VLevel.ListEquiv us1 us2) →
      Q (r, ()) m') :
    lkTcLevelListEquivSpec SLevEqv (tc, p1, p2, ()) m Q X :=
  let ⟨R, hptrs⟩ := hPtrs H m hm
  ⟨st, rt, pool, Nat.min ls1.length ls2.length, R, hptrs,
    liveLevelsIn_lkTcLevelListEquivLoop hLive hPtrs hlev hsetErr hm hp1 hp2 hsz1 hsz2 hQ⟩

/-- Direct heap-indexed discharge of compiled `lkTcIsDeltaSpec` (`EngineWpState2.lean:1140`) from
`LkLiveHeapInv` + `LiveExprIn` + pinned `(tc, st, rt, pool, envP)` + `envP ≠ 0#64`! -/
theorem liveExprIn_lkTcIsDeltaSpec {rt tc st pool envP : BitVec 64}
    {invM : LkHeapMap → Mem 64 → Prop} {SFind : Spec [i64, i64, i64, i64] [i64]}
    {eP : BitVec 64} {eE : LkExpr} {H : LkHeapMap} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {R : Mem 64 → Prop}
    (hm : invM H m) (hLive : ∀ H0 m0, invM H0 m0 → LkLiveHeapInv rt H0 m0)
    (hptrs : (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envP ⋆ R) m)
    (he : LiveExprIn H eP eE)
    (hfind : ∀ nmP nm H0 m0 (Q' : Post [i64]),
      invM H0 m0 → LkLiveHeapInv rt H0 m0 →
      (∃ R0, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 16#64) envP ⋆ R0) m0) →
      envP ≠ 0#64 → LiveNameIn H0 nmP nm →
      (∀ ci H' m', LkHeapExt H0 H' → invM H' m' →
        (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nm) →
        Q' (ci, ()) m') →
      lkCps SFind (rt, pool, envP, nmP, ()) Q' m0)
    (hQ : ∀ ci H' m', LkHeapExt H H' → invM H' m' →
      (ci ≠ 0#64 → ∃ (ciV : LkConstInfo) (nm : LkName) (ls : List LkLevel) (args : List LkExpr),
        LiveCInfoIn H' ci ciV ∧ eE = args.foldl .app (.const nm ls) ∧ ciV.name = nm) →
      Q (ci, ()) m') :
    lkTcIsDeltaSpec SFind (tc, eP, ()) m Q X := by
  have hlive := hLive H m hm
  dsimp only [lkTcIsDeltaSpec]
  refine liveExprIn_lkExprGetAppFnSpec hlive he fun hdP hhd => ?_
  refine liveExprIn_lkObjTagSpec hlive hhd ?_
  dsimp only
  cases hdec : (lkExprAppDecomp eE).1 with
  | const nm ls =>
    rw [hdec] at hhd
    have h4 : (BitVec.ofNat 32 (lkExprTag (LkExpr.const nm ls))) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
    refine ⟨st, envP, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R, by fperm hptrs, ?_⟩
    by_cases henv : envP = 0#64
    · rw [ite_eq_left henv]
      exact hQ 0#64 H m (LkHeapExt.refl H) hm fun h0 => (h0 rfl).elim
    · rw [ite_eq_right henv]
      refine ⟨rt, pool, R, hptrs, ?_⟩
      refine liveExprIn_const_ctorGet0 hlive hhd fun nmP hnm => ?_
      refine hfind nmP nm H m _ hm hlive ⟨R, hptrs⟩ henv hnm fun ci H4 m4 hext4 hm4 hci => ?_
      dsimp only
      by_cases hci0 : ci = 0#64
      · rw [ite_eq_left hci0]
        exact hQ 0#64 H4 m4 hext4 hm4 fun h0 => (h0 rfl).elim
      · rw [ite_eq_right hci0]
        have hlive4 := hLive H4 m4 hm4
        obtain ⟨ciV, hciLive, hciNm⟩ := hci hci0
        refine liveCInfoIn_lkCinfoHasValueSpec hlive4 hciLive fun hv => ?_
        dsimp only
        by_cases hhv0 : hv = 0#32
        · rw [ite_eq_left hhv0]
          exact hQ 0#64 H4 m4 hext4 hm4 fun h0 => (h0 rfl).elim
        · rw [ite_eq_right hhv0]
          have hhd4 : LiveExprIn H4 hdP (.const nm ls) := liveExprIn_mono hext4.1 hhd
          refine liveExprIn_const_ctorGet1 hlive4 hhd4 fun usP hus => ?_
          refine ⟨ls.length, liveList_lkListChainAt hlive4 hus, ?_⟩
          refine liveCInfoIn_lkCinfoNumLParamsSpec hlive4 hciLive ?_
          by_cases hlen : BitVec.ofNat 64 ls.length ≠
              BitVec.ofNat 64 ciV.toConstantVal.levelParams.length
          · rw [ite_eq_left hlen]
            exact hQ 0#64 H4 m4 hext4 hm4 fun h0 => (h0 rfl).elim
          · rw [ite_eq_right hlen]
            have heEq : eE = (lkExprAppDecomp eE).2.foldl .app (.const nm ls) := by
              rw [← hdec, lkExprAppDecomp_eq]
            exact hQ ci H4 m4 hext4 hm4 fun _ =>
              ⟨ciV, nm, ls, (lkExprAppDecomp eE).2, hciLive, heEq, hciNm⟩
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#64 H m (LkHeapExt.refl H) hm fun h0 => (h0 rfl).elim
    · next hc => exact (hc (by dsimp only [lkExprTag]; decide)).elim

/-! ## 6. Heap-Indexed Denotations, `LiveFootprint`, & Concrete RC-Drop Safety -/

/-- Heap-indexed kernel-to-`VExpr` denotation in tracked live heap `H : LkHeapMap`. -/
@[expose] def denVOfH (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (H : LkHeapMap) (Δ : VLCtx) (p : BitVec 64) (e' : VExpr) : Prop :=
  ∃ eE, LiveExprIn H p eE ∧ TrExprS env lkenv lps Δ eE e'

theorem denVOfH_mono_on {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {S : BitVec 64 → Prop} {H H' : LkHeapMap} {Δ : VLCtx} {p : BitVec 64} {e' : VExpr}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hS : S p)
    (h : denVOfH env lkenv lps H Δ p e') : denVOfH env lkenv lps H' Δ p e' :=
  let ⟨eE, hd, htr⟩ := h; ⟨eE, liveExprIn_mono_on hm hcl hS hd, htr⟩

theorem denVOfH_mono {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {H H' : LkHeapMap} {Δ : VLCtx} {p : BitVec 64} {e' : VExpr}
    (hm : H ⊆_heap H') (h : denVOfH env lkenv lps H Δ p e') :
    denVOfH env lkenv lps H' Δ p e' :=
  denVOfH_mono_on hm (heapClosed_true H) trivial h

/-- Heap-indexed `SameAppHead`: both `t` and `s` denote applications in live heap `H` headed by
the same constant `nm` with equivalent universe-level lists. -/
@[expose] def SameAppHeadH (lps : List LkName) (H : LkHeapMap) (t s : BitVec 64) : Prop :=
  ∃ (nm : LkName) (ls1 ls2 : List LkLevel) (args1 args2 : List LkExpr),
    LiveExprIn H t (args1.foldl .app (.const nm ls1)) ∧
    LiveExprIn H s (args2.foldl .app (.const nm ls2)) ∧
    ∃ us1 us2, lkLevelsToVLevels lps ls1 = some us1 ∧
      lkLevelsToVLevels lps ls2 = some us2 ∧ VLevel.ListEquiv us1 us2

theorem sameAppHeadH_mono_on {lps : List LkName} {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {t s : BitVec 64} (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hSt : S t) (hSs : S s)
    (h : SameAppHeadH lps H t s) : SameAppHeadH lps H' t s :=
  let ⟨nm, ls1, ls2, a1, a2, ht, hs, hus⟩ := h
  ⟨nm, ls1, ls2, a1, a2, liveExprIn_mono_on hm hcl hSt ht, liveExprIn_mono_on hm hcl hSs hs, hus⟩

theorem sameAppHeadH_mono {lps : List LkName} {H H' : LkHeapMap} {t s : BitVec 64}
    (hm : H ⊆_heap H') (h : SameAppHeadH lps H t s) : SameAppHeadH lps H' t s :=
  sameAppHeadH_mono_on hm (heapClosed_true H) trivial trivial h

/-- Live-or-scalar pointer validity in tracked heap `H` (matching `SF-2a1.LkLiveObjAt`). -/
@[expose] def LkLiveObjAtH (H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ o, H p = some o

/-- No live object in `H` holds a dangling pointer to an unmapped non-scalar address
(matching `SF-2a1.LkHeapNoDangling`). -/
@[expose] def LkHeapNoDanglingH (H : LkHeapMap) : Prop :=
  ∀ q o, H q = some o → ∀ c ∈ o.pay.children, LkLiveObjAtH H c

theorem lkLiveObjAtH_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapLeOn S H H') {p : BitVec 64} (hS : S p) (h : LkLiveObjAtH H p) :
    LkLiveObjAtH H' p := by
  rcases h with rfl | hsc | ⟨o, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · obtain ⟨o', ho', _⟩ := hm p o hS ho; exact Or.inr (Or.inr ⟨o', ho'⟩)

theorem liveExprIn_heap_some {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : ∃ o, H p = some o := by
  have hctor : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
      ∃ o, H p = some o := fun hc => by
    rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
    · exact ⟨o, ho⟩
    · cases hp
  cases e with
  | bvar _ => rcases h with ⟨_, hc, _⟩; exact hctor hc
  | fvar _ => rcases h with ⟨_, hc, _⟩; exact hctor hc
  | mvar _ => rcases h with ⟨_, hc, _⟩; exact hctor hc
  | sort _ => rcases h with ⟨_, hc, _⟩; exact hctor hc
  | const _ _ => rcases h with ⟨_, _, hc, _⟩; exact hctor hc
  | app _ _ => rcases h with ⟨_, _, hc, _⟩; exact hctor hc
  | lam _ _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact hctor hc
  | forallE _ _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact hctor hc
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hc, _⟩; exact hctor hc
  | lit _ => rcases h with ⟨_, hc, _⟩; exact hctor hc
  | mdata _ _ => rcases h with ⟨_, _, hc, _⟩; exact hctor hc
  | proj _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact hctor hc

theorem liveExprIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : LkLiveObjAtH H p :=
  Or.inr (Or.inr (liveExprIn_heap_some h))

/-- Live-closed footprint in `H`: child-edge closed (`HeapClosed H S`) AND every pointer in `S`
is live/scalar/null in `H` (never an unallocated address). Preserved automatically by any
`LkHeapLeOn S H H'`! -/
@[expose] def LiveFootprint (H : LkHeapMap) (S : BitVec 64 → Prop) : Prop :=
  HeapClosed H S ∧ ∀ p, S p → LkLiveObjAtH H p

theorem liveFootprint_empty (H : LkHeapMap) : LiveFootprint H (fun _ => False) :=
  ⟨fun _ _ h => h.elim, fun _ h => h.elim⟩

theorem heapReach_noDangling {H : LkHeapMap} (hnd : LkHeapNoDanglingH H)
    {R : BitVec 64 → Prop} (hR : ∀ p, R p → LkLiveObjAtH H p) :
    ∀ {q}, HeapReach H R q → LkLiveObjAtH H q := by
  intro q hq
  induction hq with
  | root hr => exact hR _ hr
  | @step p q _ hedge _ =>
    rcases hedge with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
    · rcases hc with ⟨_, _, ⟨op, hp, _, _, hpay⟩ | ⟨_, hpers, _⟩⟩
      · exact hnd p op hp q (by rw [hpay]; exact hmem)
      · cases hpers
    · rcases ha with ⟨_, _, ⟨op, _, hp, _, hpay⟩ | ⟨_, _, _, hpers, _⟩⟩
      · exact hnd p op hp q (by rw [hpay]; exact hmem)
      · cases hpers

theorem liveFootprint_reach {H : LkHeapMap} (hnd : LkHeapNoDanglingH H)
    {R : BitVec 64 → Prop} (hR : ∀ p, R p → LkLiveObjAtH H p) :
    LiveFootprint H (HeapReach H R) :=
  ⟨heapClosed_reach H R, fun _ hq => heapReach_noDangling hnd hR hq⟩

theorem liveFootprint_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hfp : LiveFootprint H S) (hle : LkHeapLeOn S H H') : LiveFootprint H' S := by
  refine ⟨fun p q hSp hedge => ?_, fun p hSp => lkLiveObjAtH_mono_on hle hSp (hfp.2 p hSp)⟩
  rcases hedge with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
  · rcases hc with ⟨hp0, hns, ⟨op', hp', htag, hoth, hpay⟩ | ⟨_, hpers, _⟩⟩
    · rcases hfp.2 p hSp with rfl | hsc | ⟨op, hp⟩
      · exact (hp0 rfl).elim
      · rw [hns] at hsc; cases hsc
      · obtain ⟨op'', hp'', hpayEq, htagEq, hothEq, _⟩ := hle p op hSp hp
        rw [hp''] at hp'; cases hp'
        exact hfp.1 p q hSp (Or.inl ⟨tag, objs, sc,
          ⟨hp0, hns, Or.inl ⟨op, hp, htagEq ▸ htag, hothEq ▸ hoth, hpayEq ▸ hpay⟩⟩, hmem⟩)
    · cases hpers
  · rcases ha with ⟨hp0, hns, ⟨op', arrCap, hp', htag, hpay⟩ | ⟨_, _, _, hpers, _⟩⟩
    · rcases hfp.2 p hSp with rfl | hsc | ⟨op, hp⟩
      · exact (hp0 rfl).elim
      · rw [hns] at hsc; cases hsc
      · obtain ⟨op'', hp'', hpayEq, htagEq, _, _⟩ := hle p op hSp hp
        rw [hp''] at hp'; cases hp'
        exact hfp.1 p q hSp (Or.inr ⟨elems,
          ⟨hp0, hns, Or.inl ⟨op, arrCap, hp, htagEq ▸ htag, hpayEq ▸ hpay⟩⟩, hmem⟩)
    · cases hpers

theorem heapReach_fwd_of_leOn {H H' : LkHeapMap} {R R' : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H R) H H') (hsub : ∀ p, R p → R' p) :
    ∀ {q}, HeapReach H R q → HeapReach H' R' q := by
  intro q hq
  induction hq with
  | root hr => exact TwoZoneReach.root (hsub _ hr)
  | @step p1 p2 hp1 hedge ih =>
    rcases hedge with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
    · exact TwoZoneReach.step ih
        (Or.inl ⟨tag, objs, sc, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hp1 hc, hmem⟩)
    · rcases ha with ⟨hp0, hns, ⟨op, arrCap, hp, htag, hpay⟩ | ⟨_, _, _, hpers, _⟩⟩
      · obtain ⟨op', hp', hpay', htag', _, _⟩ := hle p1 op hp1 hp
        exact TwoZoneReach.step ih
          (Or.inr ⟨elems, ⟨hp0, hns, Or.inl ⟨op', arrCap, hp', by rw [htag', htag],
            by rw [hpay', hpay]⟩⟩, hmem⟩)
      · cases hpers

theorem heapReach_back_of_leOn {H H' : LkHeapMap} {R : BitVec 64 → Prop}
    (hnd : LkHeapNoDanglingH H) (hR : ∀ p, R p → LkLiveObjAtH H p)
    (hle : LkHeapLeOn (HeapReach H R) H H') :
    ∀ {q}, HeapReach H' R q → HeapReach H R q := by
  intro q hq
  induction hq with
  | root hr => exact TwoZoneReach.root hr
  | @step p q _ hedge ih =>
    rcases hedge with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
    · rcases hc with ⟨hp0, hns, ⟨op', hp', htag, hoth, hpay⟩ | ⟨_, hpers, _⟩⟩
      · rcases heapReach_noDangling hnd hR ih with rfl | hsc | ⟨op, hp⟩
        · exact (hp0 rfl).elim
        · rw [hns] at hsc; cases hsc
        · obtain ⟨op'', hp'', hpayEq, htagEq, hothEq, _⟩ := hle p op ih hp
          rw [hp''] at hp'; cases hp'
          exact TwoZoneReach.step ih (Or.inl ⟨tag, objs, sc,
            ⟨hp0, hns, Or.inl ⟨op, hp, htagEq ▸ htag, hothEq ▸ hoth, hpayEq ▸ hpay⟩⟩, hmem⟩)
      · cases hpers
    · rcases ha with ⟨hp0, hns, ⟨op', arrCap, hp', htag, hpay⟩ | ⟨_, _, _, hpers, _⟩⟩
      · rcases heapReach_noDangling hnd hR ih with rfl | hsc | ⟨op, hp⟩
        · exact (hp0 rfl).elim
        · rw [hns] at hsc; cases hsc
        · obtain ⟨op'', hp'', hpayEq, htagEq, _, _⟩ := hle p op ih hp
          rw [hp''] at hp'; cases hp'
          exact TwoZoneReach.step ih (Or.inr ⟨elems,
            ⟨hp0, hns, Or.inl ⟨op, arrCap, hp, htagEq ▸ htag, hpayEq ▸ hpay⟩⟩, hmem⟩)
      · cases hpers

theorem lkRcGt_not_lastRef {n : Nat} {rc : BitVec 32} (hn : 1 ≤ n) (h : lkRcGt n rc) :
    lkRcIsLastRef rc = false := by
  unfold lkRcIsLastRef lkRcLastMt
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  rcases h with ⟨hgt, hlt⟩ | rfl
  · constructor
    · intro heq; rw [heq] at hgt
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
      omega
    · intro heq; rw [heq] at hlt; exact absurd hlt (by decide)
  · exact ⟨by decide, by decide⟩

private theorem lkRcGt_zero_cases {rc : BitVec 32} (h : lkRcGt 0 rc) :
    rc = 1#32 ∨ lkRcGt 1 rc := by
  rcases h with ⟨hgt, hlt⟩ | rfl
  · by_cases h1 : rc.toNat = 1
    · exact Or.inl (BitVec.eq_of_toNat_eq h1)
    · exact Or.inr (Or.inl ⟨by omega, hlt⟩)
  · exact Or.inr (Or.inr rfl)

/-- Concrete post-drop heap transition predicate matching real C0 `lk_dec(rt, o)`:
1. Preserves live-closed surviving footprint `S` (`LkHeapLeOn S H H'`);
2. Any object `p` not reachable from `o` in `H` is completely untouched (`H' p = H p`);
3. If `o` is non-last-ref (`rc ≥ 2`), `lk_dec` performs an exact single-decrement / sticky
   update `objA'.hdr = lkDecRc1 objA.hdr` on `o` only (leaving every `p ≠ o` untouched);
4. Any sticky-saturated (`lkRcStuckSt`) object in `H` is completely untouched (`H' p = H p`). -/
@[expose] def LkDecStep (S : BitVec 64 → Prop) (o : BitVec 64) (H H' : LkHeapMap) : Prop :=
  LkHeapLeOn S H H' ∧
  (∀ p o0 o', H p = some o0 → H' p = some o' → o'.pay = o0.pay) ∧
  (∀ p obj, H p = some obj → ¬ HeapReach H (fun q => q = o) p → H' p = some obj) ∧
  (∀ objA, H o = some objA → lkRcGt 1 objA.hdr.rc →
    (∀ p obj, p ≠ o → H p = some obj → H' p = some obj) ∧
    ∃ objA', H' o = some objA' ∧ objA'.hdr = lkDecRc1 objA.hdr) ∧
  (∀ p obj, H p = some obj → obj.hdr.rc = lkRcStuckSt → H' p = some obj)

/-- Exact single-step RC margin preservation for `lkDecRc1` across ALL `n : Nat`. -/
theorem lkRcGt_of_decRc1 {n : Nat} {h : LeanObjHdr} (hgt : lkRcGt (n + 1) h.rc) :
    lkRcGt n (lkDecRc1 h).rc := by
  rcases hgt with ⟨hlt, hub⟩ | hst
  · left
    have hcond : 1 < h.rc.toNat ∧ h.rc.toNat < 2 ^ 31 := ⟨by omega, hub⟩
    have hrcEq : (lkDecRc1 h).rc = h.rc - 1#32 := by unfold lkDecRc1; rw [ite_eq_left hcond]
    rw [hrcEq]
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    have hsub : (h.rc - 1#32).toNat = h.rc.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1]
    omega
  · right
    unfold lkDecRc1
    rw [hst, ite_eq_right (by decide), ite_eq_right (by decide)]; exact hst

private theorem lkDecStep_anti {S S' : BitVec 64 → Prop} {o : BitVec 64} {H H' : LkHeapMap}
    (hsub : ∀ p, S' p → S p) (h : LkDecStep S o H H') : LkDecStep S' o H H' :=
  ⟨LkHeapLeOn.anti hsub h.1, h.2⟩

theorem lkDecStep_of_free {S : BitVec 64 → Prop} {H : LkHeapMap} {r : BitVec 64} {eo : LkHeapObj}
    (hr : H r = some eo) (hrc1 : eo.hdr.rc = 1#32) (hnot : ¬ S r) :
    LkDecStep S r H (H.erase r) := by
  refine ⟨lkHeapLeOn_of_free hnot, fun p o0 o' hp hp' => ?_,
    fun p obj hp hnr => ?_, fun objA ho hgt => ?_, fun p obj hp hst => ?_⟩
  · by_cases hpr : p = r
    · subst hpr; simp [LkHeapMap.erase] at hp'
    · simp only [LkHeapMap.erase, hpr, ↓reduceIte] at hp'; rw [hp] at hp'; cases hp'; rfl
  · have hne : p ≠ r := fun heq => hnr (heq ▸ TwoZoneReach.root rfl)
    simp [LkHeapMap.erase, hne, hp]
  · rw [hr] at ho; cases ho; rw [hrc1] at hgt
    rcases hgt with ⟨hgt1, _⟩ | hst
    · exact absurd hgt1 (by decide)
    · exact absurd hst (by decide)
  · have hne : p ≠ r := fun heq => by
      subst heq; rw [hr] at hp; cases hp; rw [hrc1] at hst; exact absurd hst (by decide)
    simp [LkHeapMap.erase, hne, hp]

theorem lkDecStep_of_shared {S : BitVec 64 → Prop} {H : LkHeapMap} {o : BitVec 64}
    {obj : LkHeapObj} (ho : H o = some obj) (_hgt : lkRcGt 1 obj.hdr.rc) :
    LkDecStep S o H (H.insert o { obj with hdr := lkDecRc1 obj.hdr }) := by
  have hrcUpd : { obj with hdr := lkDecRc1 obj.hdr } =
      { obj with hdr := { obj.hdr with rc := (lkDecRc1 obj.hdr).rc } } := by
    unfold lkDecRc1; split
    · rfl
    · split <;> rfl
  refine ⟨hrcUpd ▸ (lkHeapLe_of_rcUpdate ho).to_on, fun p o0 o' hp hp' => ?_,
    fun p obj0 hp hnr => ?_, fun objA hA _ => ?_, fun p obj0 hp hst => ?_⟩
  · by_cases hpo : p = o
    · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte] at hp'; cases hp'; rw [ho] at hp
      cases hp; rfl
    · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'; rw [hp] at hp'; cases hp'; rfl
  · have hne : p ≠ o := fun heq => hnr (heq ▸ TwoZoneReach.root rfl)
    simp [LkHeapMap.insert, hne, hp]
  · rw [ho] at hA; cases hA
    exact ⟨fun p obj0 hne hp => by simp [LkHeapMap.insert, hne, hp],
      { obj with hdr := lkDecRc1 obj.hdr }, by simp [LkHeapMap.insert], rfl⟩
  · by_cases hpo : p = o
    · subst hpo; rw [ho] at hp; cases hp
      have hnoop : lkDecRc1 obj.hdr = obj.hdr := by
        unfold lkDecRc1; rw [hst, ite_eq_right (by decide), ite_eq_right (by decide)]
      simp [LkHeapMap.insert, hnoop]
    · simp [LkHeapMap.insert, hpo, hp]

private theorem lkDecChildrenOomPost_scalars {H_persist : LkPersistMap} :
    ∀ (cs : List (BitVec 64)) {H_heap : LkHeapMap} {Q : List (BitVec 64)} {H_queued : LkHeapMap}
      {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ c ∈ cs, c = 0#64 ∨ isTaggedScalar c = true) →
      P H_heap Q H_queued →
      LkDecChildrenOomPost H_persist H_heap Q H_queued cs P
  | [], _, _, _, _, _, hP => hP
  | c :: cs, _, _, _, _, hsc, hP => by
      dsimp only [LkDecChildrenOomPost, LkDecChildOomPost]
      rw [ite_eq_left (hsc c List.mem_cons_self)]
      exact lkDecChildrenOomPost_scalars cs (fun x hx => hsc x (List.mem_cons_of_mem c hx)) hP

private def HeapFrameRel (D : BitVec 64 → Prop) (H_bg H_c H_all : LkHeapMap) : Prop :=
  (∀ p, H_c p ≠ none → D p) ∧ (∀ p, D p → H_all p = H_c p) ∧ (∀ p, ¬ D p → H_all p = H_bg p)

private theorem heapFrameRel_erase {D : BitVec 64 → Prop} {H_bg H_c H_all : LkHeapMap}
    {c : BitVec 64} (hrel : HeapFrameRel D H_bg H_c H_all) (hDc : D c) :
    HeapFrameRel D H_bg (H_c.erase c) (H_all.erase c) := by
  refine ⟨fun p hp => ?_, fun p hDp => ?_, fun p hnotD => ?_⟩
  · by_cases hpc : p = c
    · exact hpc ▸ hDc
    · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp; exact hrel.1 p hp
  · by_cases hpc : p = c
    · subst hpc; simp [LkHeapMap.erase]
    · simp only [LkHeapMap.erase, hpc, ↓reduceIte]; exact hrel.2.1 p hDp
  · simp only [LkHeapMap.erase, show p ≠ c from fun h => hnotD (h ▸ hDc), ↓reduceIte]
    exact hrel.2.2 p hnotD

private theorem heapFrameRel_insert {D : BitVec 64 → Prop} {H_bg H_c H_all : LkHeapMap}
    {c : BitVec 64} (hrel : HeapFrameRel D H_bg H_c H_all) (hDc : D c) (eo : LkHeapObj) :
    HeapFrameRel D H_bg (H_c.insert c eo) (H_all.insert c eo) := by
  refine ⟨fun p hp => ?_, fun p hDp => ?_, fun p hnotD => ?_⟩
  · by_cases hpc : p = c
    · exact hpc ▸ hDc
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hrel.1 p hp
  · by_cases hpc : p = c
    · subst hpc; simp [LkHeapMap.insert]
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte]; exact hrel.2.1 p hDp
  · simp only [LkHeapMap.insert, show p ≠ c from fun h => hnotD (h ▸ hDc), ↓reduceIte]
    exact hrel.2.2 p hnotD

private theorem lkDecChildOomPost_frame {D : BitVec 64 → Prop} {H_bg H_c H_all Hq : LkHeapMap}
    {Q : List (BitVec 64)} {c : BitVec 64}
    {Pc Pall : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hrel : HeapFrameRel D H_bg H_c H_all)
    (hP : ∀ Hc' Hall' Q' Hq', HeapFrameRel D H_bg Hc' Hall' →
      Pc Hc' Q' Hq' → Pall Hall' Q' Hq')
    (h : LkDecChildOomPost H_c Hq LkPersistMap.empty Q c Pc) :
    LkDecChildOomPost H_all Hq LkPersistMap.empty Q c Pall := by
  unfold LkDecChildOomPost at h ⊢
  by_cases hc : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hc] at h ⊢; exact hP _ _ _ _ hrel h
  · rw [ite_eq_right hc] at h ⊢
    dsimp only [LkPersistMap.empty] at h ⊢
    cases hcMap : H_c c with
    | none => rw [hcMap] at h; exact False.elim h
    | some eo =>
      have hDc : D c := hrel.1 c (by rw [hcMap]; exact Option.some_ne_none _)
      have hAllC : H_all c = some eo := (hrel.2.1 c hDc).trans hcMap
      rw [hcMap] at h; rw [hAllC]; dsimp only at h ⊢
      by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hlast] at h ⊢
        exact ⟨hP _ _ _ _ (heapFrameRel_erase hrel hDc) h.1,
          hP _ _ _ _ (heapFrameRel_insert hrel hDc _) h.2⟩
      · rw [ite_eq_right hlast] at h ⊢
        have hdecC : H_c.decSharedAt c = H_c.insert c { eo with hdr := lkDecRc1 eo.hdr } := by
          unfold LkHeapMap.decSharedAt; rw [hcMap]
        have hdecA : H_all.decSharedAt c = H_all.insert c { eo with hdr := lkDecRc1 eo.hdr } := by
          unfold LkHeapMap.decSharedAt; rw [hAllC]
        rw [hdecC] at h; rw [hdecA]
        exact hP _ _ _ _ (heapFrameRel_insert hrel hDc _) h

private theorem lkDecChildrenOomPost_frame {D : BitVec 64 → Prop} {H_bg : LkHeapMap} :
    ∀ (cs : List (BitVec 64)) {H_c H_all Hq : LkHeapMap} {Q : List (BitVec 64)}
      {Pc Pall : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      HeapFrameRel D H_bg H_c H_all →
      (∀ Hc' Hall' Q' Hq', HeapFrameRel D H_bg Hc' Hall' →
        Pc Hc' Q' Hq' → Pall Hall' Q' Hq') →
      LkDecChildrenOomPost LkPersistMap.empty H_c Q Hq cs Pc →
      LkDecChildrenOomPost LkPersistMap.empty H_all Q Hq cs Pall
  | [], _, _, _, _, _, _, hrel, hP, h => hP _ _ _ _ hrel h
  | _ :: cs, _, _, _, _, _, _, hrel, hP, h =>
      lkDecChildOomPost_frame hrel
        (fun _ _ _ _ hrel' h1 => lkDecChildrenOomPost_frame cs hrel' hP h1) h

private theorem lkWorklistDropOomSafe_frame {D : BitVec 64 → Prop} {H_bg : LkHeapMap}
    {PostC PostAll : LkHeapMap → Prop}
    (hPost : ∀ Hc' Hall', HeapFrameRel D H_bg Hc' Hall' → PostC Hc' → PostAll Hall') :
    ∀ (steps : Nat) {cur : BitVec 64} {o_cur : LkHeapObj}
      {H_c H_all Hq : LkHeapMap} {Q : List (BitVec 64)},
      HeapFrameRel D H_bg H_c H_all →
      LkWorklistDropOomSafe LkPersistMap.empty PostC steps cur o_cur H_c Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty PostAll steps cur o_cur H_all Q Hq
  | 0, _, _, _, _, _, _, hrel, h =>
      lkDecChildrenOomPost_frame _ hrel
        (fun _ _ _ _ hrel' ⟨hQ, hHq, hp⟩ => ⟨hQ, hHq, hPost _ _ hrel' hp⟩) h
  | k + 1, _, _, _, _, _, _, hrel, h =>
      lkDecChildrenOomPost_frame _ hrel (fun _ _ _ _ hrel' h1 => h1.elim
        (fun ⟨hQ, hHq, hp⟩ => Or.inl ⟨hQ, hHq, hPost _ _ hrel' hp⟩)
        (fun ⟨Q1', nxt, o_nxt, hQ, hHq, hrec⟩ =>
          Or.inr ⟨Q1', nxt, o_nxt, hQ, hHq,
            lkWorklistDropOomSafe_frame hPost k hrel' hrec⟩)) h

/-- Exact single-handle RC drop-safety on live-closed surviving footprint `S`, faithful to real
C0 `lk_dec(rt, o)` (`lkDecUncondSpec` / `LkWorklistDropOomSafe`, immune to diamond double-dec
and cycles): `o` is null, a tagged scalar (`1#64`), a live non-last-ref object (`lkRcGt 1`,
including `lkRcStuckSt`), or a live last-ref object whose unconditional OOM-safe worklist drop
drains `del_stack` and establishes `LkDecStep S o H`. -/
@[expose] def LkDecDropSafe (H : LkHeapMap) (S : BitVec 64 → Prop) (o : BitVec 64) : Prop :=
  o = 0#64 ∨ isTaggedScalar o = true ∨
  (∃ obj, H o = some obj ∧ lkRcGt 1 obj.hdr.rc) ∨
  (∃ eo steps, H o = some eo ∧ lkRcIsLastRef eo.hdr.rc = true ∧
    LkWorklistDropOomSafe LkPersistMap.empty (LkDecStep S o H) steps o eo
      (H.erase o) [] LkHeapMap.empty)

theorem lkDecDropSafe_one (H : LkHeapMap) (S : BitVec 64 → Prop) : LkDecDropSafe H S 1#64 :=
  Or.inr (Or.inl (by decide))

theorem lkDecDropSafe_of_free_leaf {H : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    {eo : LkHeapObj} (hr : H r = some eo) (hrc1 : eo.hdr.rc = 1#32)
    (hsc : ∀ c ∈ eo.pay.children, c = 0#64 ∨ isTaggedScalar c = true) (hnot : ¬ S r) :
    LkDecDropSafe H S r :=
  Or.inr (Or.inr (Or.inr ⟨eo, 0, hr, by simp [lkRcIsLastRef, hrc1],
    lkDecChildrenOomPost_scalars eo.pay.children hsc
      ⟨rfl, rfl, lkDecStep_of_free hr hrc1 hnot⟩⟩))

theorem lkDecDropSafe_anti {H : LkHeapMap} {S S' : BitVec 64 → Prop} {o : BitVec 64}
    (hsub : ∀ p, S' p → S p) (h : LkDecDropSafe H S o) : LkDecDropSafe H S' o := by
  rcases h with rfl | hsc | hnr | ⟨eo, steps, ho, hlast, hdrop⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr (Or.inl hnr))
  · exact Or.inr (Or.inr (Or.inr ⟨eo, steps, ho, hlast,
      lkWorklistDropOomSafe_frame (D := fun _ => True) (H_bg := H)
        (fun Hc' Hall' hrel hst =>
          (funext fun p => hrel.2.1 p trivial : Hall' = Hc') ▸ lkDecStep_anti hsub hst)
        steps ⟨fun _ _ => trivial, fun _ _ => rfl, fun _ h => (h trivial).elim⟩ hdrop⟩))

theorem lkDecDropSafe_liveObjAt {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    (h : LkDecDropSafe H S o) : LkLiveObjAtH H o := by
  rcases h with rfl | hsc | ⟨obj, ho, _⟩ | ⟨eo, _, ho, _, _⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨obj, ho⟩)
  · exact Or.inr (Or.inr ⟨eo, ho⟩)

/-- Kripke-monotone recursive RC-drop safety of an ordered list of owned handles `hs` relative to
live-closed surviving footprint `S`. -/
@[expose] def LkHandlesSafe (H : LkHeapMap) (S : BitVec 64 → Prop) : List (BitVec 64) → Prop
  | [] => True
  | o :: rest =>
    ∀ H0, LkHeapWf H0 → LkHeapNoDanglingH H0 → LkHeapExt H H0 →
      LkDecDropSafe H0 (HeapReach H0 (fun p => S p ∨ ∃ x ∈ rest, p = x)) o ∧
      ∀ H', LkHeapWf H' → LkHeapNoDanglingH H' →
        LkDecStep (HeapReach H0 (fun p => S p ∨ ∃ x ∈ rest, p = x)) o H0 H' →
        LkHandlesSafe H' S rest

theorem lkHandlesSafe_mono_ext {H H1 : LkHeapMap} {S : BitVec 64 → Prop} {hs : List (BitVec 64)}
    (hext : LkHeapExt H H1) (h : LkHandlesSafe H S hs) : LkHandlesSafe H1 S hs := by
  cases hs with
  | nil => trivial
  | cons o rest =>
    intro H0 hwf0 hnd0 hext0
    exact h H0 hwf0 hnd0 (LkHeapExt.trans hext hext0)

theorem lkHandlesSafe_of_inc2 {H : LkHeapMap} {S : BitVec 64 → Prop} {a b : BitVec 64}
    (ha : ∃ objA, H a = some objA ∧ lkRcGt 1 objA.hdr.rc)
    (hb : ∃ objB, H b = some objB ∧ lkRcGt 1 objB.hdr.rc)
    (hab : a = b → ∃ objA, H a = some objA ∧ lkRcGt 2 objA.hdr.rc) :
    LkHandlesSafe H S [a, b] := by
  intro H0 _ _ hext0
  obtain ⟨objA, hA, hgt1A⟩ := ha
  obtain ⟨objA0, hA0, _⟩ := hext0.1 a objA trivial hA
  have hgt1A0 : lkRcGt 1 objA0.hdr.rc := hext0.2 a objA objA0 1 hA hA0 hgt1A
  refine ⟨Or.inr (Or.inr (Or.inl ⟨objA0, hA0, hgt1A0⟩)), fun H' _ _ hst H1 _ _ hext1 => ?_⟩
  have hB' : ∃ objB', H' b = some objB' ∧ lkRcGt 1 objB'.hdr.rc := by
    by_cases heq : a = b
    · subst heq
      obtain ⟨objA2, hA2, hgt2A⟩ := hab rfl
      rw [hA] at hA2; cases hA2
      have hgt2A0 : lkRcGt 2 objA0.hdr.rc := hext0.2 a objA objA0 2 hA hA0 hgt2A
      obtain ⟨_, objA', hA', hhdr'⟩ := hst.2.2.2.1 objA0 hA0 hgt1A0
      exact ⟨objA', hA', hhdr' ▸ lkRcGt_of_decRc1 (n := 1) hgt2A0⟩
    · obtain ⟨objB, hB, hgt1B⟩ := hb
      obtain ⟨objB0, hB0, _⟩ := hext0.1 b objB trivial hB
      have hgt1B0 : lkRcGt 1 objB0.hdr.rc := hext0.2 b objB objB0 1 hB hB0 hgt1B
      obtain ⟨hother, _⟩ := hst.2.2.2.1 objA0 hA0 hgt1A0
      exact ⟨objB0, hother b objB0 (Ne.symm heq) hB0, hgt1B0⟩
  obtain ⟨objB', hB', hgt1B'⟩ := hB'
  obtain ⟨objB1, hB1, _⟩ := hext1.1 b objB' trivial hB'
  exact ⟨Or.inr (Or.inr (Or.inl ⟨objB1, hB1, hext1.2 b objB' objB1 1 hB' hB1 hgt1B'⟩)),
    fun _ _ _ _ => trivial⟩

/-- Concrete borrowing heap step on live-closed footprint `S`:
preserves `LkHeapLeOn S H H'` AND preserves drop-safety of any caller-owned handle list `hs`
living inside `S`. -/
@[expose] def BorrowStepH (S : BitVec 64 → Prop) (H H' : LkHeapMap) : Prop :=
  LkHeapLeOn S H H' ∧
  ∀ (S0 : BitVec 64 → Prop) (hs : List (BitVec 64)),
    LiveFootprint H S0 → (∀ p, S0 p → S p) → (∀ x ∈ hs, S x) →
    LkHandlesSafe H S0 hs → LkHandlesSafe H' S0 hs

theorem borrowStepH_refl (S : BitVec 64 → Prop) (H : LkHeapMap) : BorrowStepH S H H :=
  ⟨LkHeapLeOn.refl S H, fun _ _ _ _ _ h => h⟩

theorem borrowStepH_of_heapExt {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hext : LkHeapExt H H') : BorrowStepH S H H' :=
  ⟨hext.1.to_on, fun _ _ _ _ _ h => lkHandlesSafe_mono_ext hext h⟩

/-- Concrete fresh-owned return contract: transitioning `H → H'` returning freshly owned handle
`r` satisfies `BorrowStepH S H H'`, makes `r` drop-safe relative to `S`, AND inserts `r` at ANY
position `hs1 ++ r :: hs2` in any caller-owned handle list living inside `S`. -/
@[expose] def FreshOwnedH (H H' : LkHeapMap) (S : BitVec 64 → Prop) (r : BitVec 64) : Prop :=
  BorrowStepH S H H' ∧
  LkDecDropSafe H' S r ∧
  (∀ (S0 : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
    LiveFootprint H S0 → (∀ p, S0 p → S p) →
    (∀ x ∈ hs1 ++ hs2, S x) →
    LkHandlesSafe H S0 (hs1 ++ hs2) →
    LkHandlesSafe H' S0 (hs1 ++ r :: hs2))

/-! ## 7. Concrete Heap-Indexed `LkLiveHeapInv` → Compiled-Spec Delta Layer -/

/-- Minimal concrete heap-indexed `LkLiveHeapInv` contract linking `invH H Δ lps k m` directly to
`UnivHeapDen.LkLiveHeapInv rt H m`, `LkHeapMpzWf H`, `LkHeapLevelSizeWf H`, `LkHeapNoDanglingH H`,
and the separated `tc -> st -> (rt, pool, envP)` header cells (ZERO static pre-heap `H0`!). -/
structure TcLiveHeapBackedH (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop) : Prop where
  inv_live : ∀ {H Δ lps k m}, invH H Δ lps k m →
    LkLiveHeapInv rt H m ∧ LkHeapMpzWf H ∧ LkHeapLevelSizeWf H ∧ LkHeapNoDanglingH H ∧
    ∃ (envP : BitVec 64) (R : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 16#64) envP ⋆ R) m

/-- Direct `SingleFile/UnivHeapDen.lean` (`LkConcreteHeapDen` / `LkLiveHeapInvCore`) constructor
for `TcLiveHeapBackedH`! -/
theorem tcLiveHeapBackedH_of_concreteHeapCore {rt pool st tc : BitVec 64}
    {invH : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hinv : ∀ {H Δ lps k m}, invH H Δ lps k m →
      LkHeapMpzWf H ∧ LkHeapLevelSizeWf H ∧ LkHeapNoDanglingH H ∧
      ∃ (envP : BitVec 64) (R : Mem 64 → Prop),
        ((lkConcreteHeapDen rt).heapCore H ⋆ cell64 tc st ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R) m) :
    TcLiveHeapBackedH rt pool st tc invH where
  inv_live := fun hm => by
    obtain ⟨hmpz, hlsz, hnd, envP, R, hsep⟩ := hinv hm
    have hlive : LkLiveHeapInv rt _ _ :=
      (lkConcreteHeapDen rt).heapInv_of_core
        (F := cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
          cell64 (st + 16#64) envP ⋆ R)
        (by fperm hsep)
    exact ⟨hlive, hmpz, hlsz, hnd, envP, (lkConcreteHeapDen rt).heapCore _ ⋆ R, by fperm hsep⟩

/-- Real compiled lower-layer specs satisfied by `Γext` over heap-indexed `invH`, with ALL
audit preconditions enforced (`envFind_ok` pinned `envP ≠ 0`, `psetContains_fail_ok` live `a, b`
and pinned `rt, pool, st`, `levEqv_ok` pinned `pool` and `lkLevelSize < 2^60`). -/
structure TcLiveDeltaExternsH (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (SLevEqv : Spec [i64, i64, i64, i64] [i32])
    (SFind : Spec [i64, i64, i64, i64] [i64]) (Γext : Env) : Prop where
  ctorGet_spec : Γext.Has "lk_ctor_get" lkCtorGetSpec
  tag_spec : Γext.Has "lk_obj_tag" lkObjTagSpec
  nameEq_spec : Γext.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec
  natBeq_spec : Γext.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec
  getAppFn_spec : Γext.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec
  cinfoName_spec : Γext.Has "lk_cinfo_name" (lkCinfoCValFieldSpec 0)
  cinfoHints_spec : Γext.Has "lk_cinfo_hints" lkCinfoHintsSpec
  rhCompare_spec : Γext.Has "lk_rh_compare" lkRhCompareSpec
  rhIsRegular_spec : Γext.Has "lk_rh_is_regular" (lkRhIsTagSpec 2#32)
  levelListEquiv_spec : Γext.Has "lk_tc_level_list_equiv" (lkTcLevelListEquivSpec SLevEqv)
  isDelta_spec : Γext.Has "lk_tc_is_delta" (lkTcIsDeltaSpec SFind)
  levEqv_ok : ∀ H Δ lps k q1 q2 u1 u2 m (Q' : Post [i32]),
    invH H Δ lps k m →
    (∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m) →
    LiveLevelIn H q1 u1 → LiveLevelIn H q2 u2 →
    lkLevelSize u1 < 2 ^ 60 → lkLevelSize u2 < 2 ^ 60 →
    (∀ r H' m', LkHeapExt H H' → invH H' Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ v1 v2,
        lkLevelToVLevel lps u1 = some v1 → lkLevelToVLevel lps u2 = some v2 → v1.Equiv v2) →
      Q' (r, ()) m') →
    lkCps SLevEqv (rt, pool, q1, q2, ()) Q' m
  setErr_cps_spec : ∀ H Δ lps k m (Q' : Post []), invH H Δ lps k m →
    (∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' → Q' () m') →
    lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) Q' m
  envFind_ok : ∀ H Δ lps k envP nmP nm m (Q' : Post [i64]),
    invH H Δ lps k m →
    (∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envP ⋆ R) m) →
    envP ≠ 0#64 → LiveNameIn H nmP nm →
    (∀ ci H' m', LkHeapExt H H' → invH H' Δ lps k m' →
      (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nm) →
      Q' (ci, ()) m') →
    lkCps SFind (rt, pool, envP, nmP, ()) Q' m
  psetContains_fail_ok : ∀ H Δ lps k a b aE bE m (Q : Post [i32]),
    invH H Δ lps k m →
    (∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m) →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', LkHeapExt H H' → invH H' Δ lps k m' → Q (r, ()) m') →
    Γext "lk_expr_pset_contains" t5 [i32] (rt, pool, st + 184#64, a, b, ()) m Q
      (fun _ _ _ _ => False)

/-- Heap-indexed concrete delta lower-layer extern bundle (all 15 delta-specific externs,
advancing `LkHeapExt H H'` and directly discharged from `TcLiveHeapBackedH` +
`TcLiveDeltaExternsH`!). -/
structure TcDeltaLowerOpsH (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop) (Γext : Env) : Prop where
  inv_wf : ∀ {H Δ lps k m}, invH H Δ lps k m → LkHeapWf H
  inv_noDangling : ∀ {H Δ lps k m}, invH H Δ lps k m → LkHeapNoDanglingH H
  inv_ptrs : ∀ {H Δ lps k m}, invH H Δ lps k m →
    ∃ envP R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envP ⋆ R) m
  ctorGet_const0 : ∀ H Δ lps k o nm ls m (Q : Post t1), invH H Δ lps k m →
    LiveExprIn H o (.const nm ls) →
    (∀ v, LiveNameIn H v nm → Q (v, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 0#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_const1 : ∀ H Δ lps k o nm ls m (Q : Post t1), invH H Δ lps k m →
    LiveExprIn H o (.const nm ls) →
    (∀ v, LiveLevelsIn H v ls → Q (v, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 1#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_fvar0 : ∀ H Δ lps k o id m (Q : Post t1), invH H Δ lps k m →
    LiveExprIn H o (.fvar id) →
    (∀ v, LiveNameIn H v id → Q (v, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 0#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_proj0 : ∀ H Δ lps k o sn i e m (Q : Post t1), invH H Δ lps k m →
    LiveExprIn H o (.proj sn i e) →
    (∀ v, LiveNameIn H v sn → Q (v, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 0#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_proj1 : ∀ H Δ lps k o sn i e m (Q : Post t1), invH H Δ lps k m →
    LiveExprIn H o (.proj sn i e) →
    (∀ v, LiveNatIn H v i → Q (v, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 1#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_proj2 : ∀ H Δ lps k o sn i e m (Q : Post t1), invH H Δ lps k m →
    LiveExprIn H o (.proj sn i e) →
    (∀ v, LiveExprIn H v e → Q (v, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 2#32, ()) m Q (fun _ _ _ _ => False)
  tag_expr_ok : ∀ H Δ lps k e eE m (Q : Post [i32]), invH H Δ lps k m →
    LiveExprIn H e eE → Q (BitVec.ofNat 32 (lkExprTag eE), ()) m →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  nameEq_ok : ∀ H Δ lps k pool' a b n1 n2 m (Q : Post [i32]), invH H Δ lps k m →
    LiveNameIn H a n1 → LiveNameIn H b n2 →
    (∀ r, (r ≠ 0#32 → n1 = n2) → Q (r, ()) m) →
    Γext "lk_name_eq" t3 [i32] (pool', a, b, ()) m Q (fun _ _ _ _ => False)
  natBeq_ok : ∀ H Δ lps k pool' a b i1 i2 m (Q : Post t1), invH H Δ lps k m →
    LiveNatIn H a i1 → LiveNatIn H b i2 →
    (∀ r, (r ≠ 0#64 → i1 = i2) → Q (r, ()) m) →
    Γext "lk_nat_beq" t3 t1 (pool', a, b, ()) m Q (fun _ _ _ _ => False)
  levelListEquiv_ok : ∀ H Δ lps k tl sl l1 l2 m (Q : Post [i32]), invH H Δ lps k m →
    LiveLevelsIn H tl l1 → LiveLevelsIn H sl l2 →
    (∀ r H' m', LkHeapExt H H' → invH H' Δ lps k m' →
      (r = 1#32 → ∀ us1 us2, lkLevelsToVLevels lps l1 = some us1 →
        lkLevelsToVLevels lps l2 = some us2 → VLevel.ListEquiv us1 us2) →
      Q (r, ()) m') →
    Γext "lk_tc_level_list_equiv" t3 [i32] (tc, tl, sl, ()) m Q (fun _ _ _ _ => False)
  getAppFn_ok : ∀ H Δ lps k e eE m (Q : Post t1), invH H Δ lps k m →
    LiveExprIn H e eE →
    (∀ f, LiveExprIn H f (lkExprAppDecomp eE).1 → Q (f, ()) m) →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  isDelta_ok : ∀ H Δ lps k e eE m (Q : Post t1), invH H Δ lps k m → LiveExprIn H e eE →
    (∀ ci H' m', LkHeapExt H H' → invH H' Δ lps k m' →
      (ci ≠ 0#64 → ∃ (ciV : LkConstInfo) (nm : LkName) (ls : List LkLevel) (args : List LkExpr),
        LiveCInfoIn H' ci ciV ∧ eE = args.foldl .app (.const nm ls) ∧ ciV.name = nm) →
      Q (ci, ()) m') →
    Γext "lk_tc_is_delta" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  cinfoName_ok : ∀ H Δ lps k ci ciV m (Q : Post t1), invH H Δ lps k m → LiveCInfoIn H ci ciV →
    (∀ nm, LiveNameIn H nm ciV.name → Q (nm, ()) m) →
    Γext "lk_cinfo_name" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoHints_ok : ∀ H Δ lps k ci ciV m (Q : Post t1), invH H Δ lps k m → LiveCInfoIn H ci ciV →
    (∀ hp, (∃ rh, LiveRhIn H hp rh) → Q (hp, ()) m) →
    Γext "lk_cinfo_hints" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  rhCompare_ok : ∀ H Δ lps k h1 h2 rh1 rh2 m (Q : Post [i32]), invH H Δ lps k m →
    LiveRhIn H h1 rh1 → LiveRhIn H h2 rh2 →
    (∀ r, Q (r, ()) m) →
    Γext "lk_rh_compare" t2 [i32] (h1, h2, ()) m Q (fun _ _ _ _ => False)
  rhIsRegular_ok : ∀ H Δ lps k h rh m (Q : Post [i32]), invH H Δ lps k m → LiveRhIn H h rh →
    (∀ r, Q (r, ()) m) →
    Γext "lk_rh_is_regular" t1 [i32] (h, ()) m Q (fun _ _ _ _ => False)
  psetContains_fail_ok : ∀ H Δ lps k a b aE bE m (Q : Post [i32]), invH H Δ lps k m →
    (∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m) →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', LkHeapExt H H' → invH H' Δ lps k m' → Q (r, ()) m') →
    Γext "lk_expr_pset_contains" t5 [i32] (rt, pool, st + 184#64, a, b, ()) m Q
      (fun _ _ _ _ => False)

/-- **Heap-Indexed Concrete `LkLiveHeapInv` Discharge of `TcDeltaLowerOpsH`**:
walks ALL 15 real compiled specs backed directly by heap-indexed `invH H Δ lps k m`! -/
theorem tcDeltaLowerOpsH_of_liveHeap {rt pool st tc : BitVec 64}
    {invH : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {SLevEqv SFind} {Γext : Env}
    (hb : TcLiveHeapBackedH rt pool st tc invH)
    (he : TcLiveDeltaExternsH rt pool st tc invH SLevEqv SFind Γext) :
    TcDeltaLowerOpsH rt pool st tc invH Γext where
  inv_wf := fun hm => lkLiveHeapInv_wf (hb.inv_live hm).1
  inv_noDangling := fun hm => (hb.inv_live hm).2.2.2.1
  inv_ptrs := fun hm => (hb.inv_live hm).2.2.2.2
  ctorGet_const0 := fun _ _ _ _ _ _ _ _ _ hm hd hQ =>
    he.ctorGet_spec _ _ _ _ (liveExprIn_const_ctorGet0 (hb.inv_live hm).1 hd hQ)
  ctorGet_const1 := fun _ _ _ _ _ _ _ _ _ hm hd hQ =>
    he.ctorGet_spec _ _ _ _ (liveExprIn_const_ctorGet1 (hb.inv_live hm).1 hd hQ)
  ctorGet_fvar0 := fun _ _ _ _ _ _ _ _ hm hd hQ =>
    he.ctorGet_spec _ _ _ _ (liveExprIn_fvar_ctorGet0 (hb.inv_live hm).1 hd hQ)
  ctorGet_proj0 := fun _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
    he.ctorGet_spec _ _ _ _ (liveExprIn_proj_ctorGet0 (hb.inv_live hm).1 hd hQ)
  ctorGet_proj1 := fun _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
    he.ctorGet_spec _ _ _ _ (liveExprIn_proj_ctorGet1 (hb.inv_live hm).1 hd hQ)
  ctorGet_proj2 := fun _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
    he.ctorGet_spec _ _ _ _ (liveExprIn_proj_ctorGet2 (hb.inv_live hm).1 hd hQ)
  tag_expr_ok := fun _ _ _ _ _ _ _ _ hm hd hQ =>
    he.tag_spec _ _ _ _ (liveExprIn_lkObjTagSpec (hb.inv_live hm).1 hd hQ)
  nameEq_ok := fun _ _ _ _ _ _ _ n1 n2 _ _ hm h1 h2 hQ => by
    obtain ⟨hlive, hmpz, _⟩ := hb.inv_live hm
    apply he.nameEq_spec
    exact liveNameIn_lkNameEqSpec hlive hmpz h1 h2 (hQ _ fun hr => by
      by_cases heq : n1 = n2
      · exact heq
      · rw [ite_eq_right heq] at hr; exact (hr rfl).elim)
  natBeq_ok := fun _ _ _ _ _ _ _ i1 i2 _ _ hm h1 h2 hQ => by
    obtain ⟨hlive, hmpz, _⟩ := hb.inv_live hm
    apply he.natBeq_spec
    exact liveNatIn_lkNatBeqRoSpec hlive hmpz h1 h2 (hQ _ fun hr => by
      by_cases heq : i1 = i2
      · exact heq
      · rw [ite_eq_right heq] at hr; exact (hr rfl).elim)
  levelListEquiv_ok := fun H Δ lps k tl sl l1 l2 m Q hm h1 h2 hQ => by
    obtain ⟨_, _, hlsz, _⟩ := hb.inv_live hm
    apply he.levelListEquiv_spec
    exact liveLevelsIn_lkTcLevelListEquivSpec (rt := rt) (tc := tc) (st := st) (pool := pool)
      (invM := fun H0 m0 => invH H0 Δ lps k m0) (lps := lps) hm
      (fun _ _ hm0 => (hb.inv_live hm0).1)
      (fun _ _ hm0 =>
        let ⟨_, _, _, _, envP0, R0, hp0⟩ := hb.inv_live hm0
        ⟨cell64 (st + 16#64) envP0 ⋆ R0, by fperm hp0⟩)
      h1 h2 (liveLevelsIn_size_lt hlsz h1) (liveLevelsIn_size_lt hlsz h2)
      (fun q1 q2 u1 u2 H0 m0 Q' hm0 _ hp0 hq1 hq2 hsu1 hsu2 hQ' =>
        he.levEqv_ok H0 Δ lps k q1 q2 u1 u2 m0 Q' hm0 hp0 hq1 hq2 hsu1 hsu2 hQ')
      (fun H0 m0 Q' hm0 hQ' => he.setErr_cps_spec H0 Δ lps k m0 Q' hm0 hQ') hQ
  getAppFn_ok := fun _ _ _ _ _ _ _ _ hm hd hQ =>
    he.getAppFn_spec _ _ _ _ (liveExprIn_lkExprGetAppFnSpec (hb.inv_live hm).1 hd hQ)
  isDelta_ok := fun H Δ lps k e eE m Q hm hd hQ => by
    obtain ⟨_, _, _, _, envP, R, hptrs⟩ := hb.inv_live hm
    apply he.isDelta_spec
    exact liveExprIn_lkTcIsDeltaSpec (rt := rt) (tc := tc) (st := st) (pool := pool) (envP := envP)
      (invM := fun H0 m0 => invH H0 Δ lps k m0) (R := R) hm
      (fun _ _ hm0 => (hb.inv_live hm0).1) hptrs hd
      (fun nmP nm H0 m0 Q' hm0 _ hp0 henv hnm hQ' =>
        he.envFind_ok H0 Δ lps k envP nmP nm m0 Q' hm0 hp0 henv hnm hQ') hQ
  cinfoName_ok := fun _ _ _ _ _ _ _ _ hm hci hQ =>
    he.cinfoName_spec _ _ _ _ (liveCInfoIn_lkCinfoNameSpec (hb.inv_live hm).1 hci hQ)
  cinfoHints_ok := fun _ _ _ _ _ _ _ _ hm hci hQ =>
    he.cinfoHints_spec _ _ _ _
      (liveCInfoIn_lkCinfoHintsSpec (hb.inv_live hm).1 hci fun hp rh hrh _ => hQ hp ⟨rh, hrh⟩)
  rhCompare_ok := fun _ _ _ _ _ _ _ _ _ _ hm hr1 hr2 hQ =>
    he.rhCompare_spec _ _ _ _
      (lkRhValAt_lkRhCompareSpec (liveRh_lkRhValAt (hb.inv_live hm).1 hr1)
        (liveRh_lkRhValAt (hb.inv_live hm).1 hr2) (hQ _))
  rhIsRegular_ok := fun _ _ _ _ _ _ _ _ hm hr hQ =>
    he.rhIsRegular_spec _ _ _ _
      (lkRhValAt_lkRhIsRegularSpec (liveRh_lkRhValAt (hb.inv_live hm).1 hr) hQ)
  psetContains_fail_ok := fun H Δ lps k a b aE bE m Q hm hp ha hb' hQ =>
    he.psetContains_fail_ok H Δ lps k a b aE bE m Q hm hp ha hb' hQ

/-! ## 8. Non-Vacuity Fresh-Allocation Composition Sanity Checks (`H.insert r eo`) -/

private theorem heapReach_bvar_only {H : LkHeapMap} {r : BitVec 64} {eo : LkHeapObj}
    (hR : H r = some eo) (hpay : eo.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data)) :
    ∀ {q}, HeapReach H (fun p => p = r) q → q = r ∨ q = 1#64 := by
  intro q hq
  induction hq with
  | root hr => exact Or.inl hr
  | @step p1 p2 _ hedge ih =>
    rcases ih with rfl | rfl
    · rcases hedge with ⟨_, objs, _, hc, hmem⟩ | ⟨_, ha, _⟩
      · rcases hc with ⟨_, _, ⟨op, hp, _, _, hpay'⟩ | ⟨_, hp, _⟩⟩
        · rw [hR] at hp; cases hp; rw [hpay] at hpay'; cases hpay'
          simp only [List.mem_singleton] at hmem; exact Or.inr hmem
        · cases hp
      · rcases ha with ⟨_, _, ⟨op, _, hp, _, hpay'⟩ | ⟨_, _, _, hp, _⟩⟩
        · rw [hR] at hp; cases hp; rw [hpay] at hpay'; cases hpay'
        · cases hp
    · rcases hedge with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩
      · exact absurd hns (by decide)
      · exact absurd hns (by decide)

private theorem fresh_bvar_insert_handles {r : BitVec 64} {eo : LkHeapObj}
    (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false)
    (hpay : eo.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data))
    {S0 : BitVec 64 → Prop} :
    ∀ (hs1 hs2 : List (BitVec 64)) {H0 Hcur : LkHeapMap},
      LkHeapWf H0 → LkHeapNoDanglingH H0 → H0 r = none →
      LkHeapExt H0 Hcur →
      (∃ eo', Hcur r = some eo' ∧ eo'.pay = eo.pay ∧ lkRcGt 0 eo'.hdr.rc) →
      LiveFootprint H0 S0 →
      (∀ x ∈ hs1 ++ hs2, LkLiveObjAtH H0 x) →
      LkHandlesSafe H0 S0 (hs1 ++ hs2) →
      LkHandlesSafe Hcur S0 (hs1 ++ r :: hs2)
  | [], hs2, H0, Hcur, hwf0, hnd0, hfresh, hextCur,
      ⟨eo', hCurR, hpay', hrc0'⟩, hfp0, hhsLive, hhs => by
    intro H' hwf' hnd' hext'
    have hext0' : LkHeapExt H0 H' := LkHeapExt.trans hextCur hext'
    obtain ⟨eo'', hR', hpay'', _⟩ := hext'.1 r eo' trivial hCurR
    have hpayR : eo''.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data) :=
      hpay''.trans (hpay'.trans hpay)
    have hR0 : ∀ p, (S0 p ∨ ∃ x ∈ hs2, p = x) → LkLiveObjAtH H0 p := fun p hp =>
      hp.elim (hfp0.2 p) fun ⟨x, hx, hpx⟩ => hpx ▸ hhsLive x hx
    have hNotInR : ¬ HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs2, p = x) r := fun hSr => by
      have hr0' : HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ hs2, p = x) r :=
        heapReach_back_of_leOn hnd0 hR0 hext0'.1.to_on hSr
      rcases heapReach_noDangling hnd0 hR0 hr0' with h0 | hsc | ⟨o0, ho0⟩
      · exact hr0 h0
      · rw [hrns] at hsc; cases hsc
      · rw [hfresh] at ho0; cases ho0
    have hDropR : LkDecDropSafe H' (HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs2, p = x)) r := by
      rcases lkRcGt_zero_cases (hext'.2 r eo' eo'' 0 hCurR hR' hrc0') with hrc1'' | hgt1''
      · have hsc : ∀ c ∈ eo''.pay.children, c = 0#64 ∨ isTaggedScalar c = true := fun c hc => by
          rw [hpayR] at hc; simp only [LkObjPayload.children, List.mem_singleton] at hc
          subst hc; exact Or.inr (by decide)
        exact lkDecDropSafe_of_free_leaf hR' hrc1'' hsc hNotInR
      · exact Or.inr (Or.inr (Or.inl ⟨eo'', hR', hgt1''⟩))
    refine ⟨hDropR, fun H'' _ _ hst => ?_⟩
    · have hext0'' : LkHeapExt H0 H'' := by
        refine ⟨fun p o _ ho => ?_, fun p o o'' n ho ho'' hrc => ?_⟩
        · obtain ⟨o', ho', hp1, ht1, hoth1, hcs1⟩ := hext0'.1 p o trivial ho
          have hnr : ¬ HeapReach H' (fun q => q = r) p := fun hrp => by
            rcases heapReach_bvar_only hR' hpayR hrp with hpr | hp1'
            · subst hpr; rw [hfresh] at ho; cases ho
            · subst hp1'; exact absurd (hwf0 1#64 o ho).2 (by decide)
          exact ⟨o', hst.2.2.1 p o' ho' hnr, hp1, ht1, hoth1, hcs1⟩
        · obtain ⟨o', ho', _⟩ := hext0'.1 p o trivial ho
          have hnr : ¬ HeapReach H' (fun q => q = r) p := fun hrp => by
            rcases heapReach_bvar_only hR' hpayR hrp with hpr | hp1'
            · subst hpr; rw [hfresh] at ho; cases ho
            · subst hp1'; exact absurd (hwf0 1#64 o ho).2 (by decide)
          have heq := hst.2.2.1 p o' ho' hnr
          rw [heq] at ho''; cases ho''
          exact hext0'.2 p o o'' n ho ho' hrc
      exact lkHandlesSafe_mono_ext hext0'' hhs
  | a :: hs1, hs2, H0, Hcur, hwf0, hnd0, hfresh, hextCur,
      ⟨eo', hCurR, hpay', hrc0'⟩, hfp0, hhsLive, hhs => by
    intro H' hwf' hnd' hext'
    have hext0' : LkHeapExt H0 H' := LkHeapExt.trans hextCur hext'
    obtain ⟨eo'', hR', hpay'', _⟩ := hext'.1 r eo' trivial hCurR
    have hrc0'' : lkRcGt 0 eo''.hdr.rc := hext'.2 r eo' eo'' 0 hCurR hR' hrc0'
    have hpayR : eo''.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data) :=
      hpay''.trans (hpay'.trans hpay)
    let Hclean : LkHeapMap := fun p => match H0 p with | none => none | some _ => H' p
    have hwfC : LkHeapWf Hclean := fun p o hp => by
      dsimp only [Hclean] at hp
      cases h0 : H0 p with
      | none => rw [h0] at hp; cases hp
      | some _ => rw [h0] at hp; exact hwf' p o hp
    have hndC : LkHeapNoDanglingH Hclean := fun q o hq c hc => by
      dsimp only [Hclean] at hq
      cases h0 : H0 q with
      | none => rw [h0] at hq; cases hq
      | some o0 =>
        rw [h0] at hq
        obtain ⟨o', hq', hp', _⟩ := hext0'.1 q o0 trivial h0
        rw [hq'] at hq; cases hq; rw [hp'] at hc
        rcases hnd0 q o0 h0 c hc with rfl | hsc | ⟨oc, hoc⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · obtain ⟨oc', hoc', _⟩ := hext0'.1 c oc trivial hoc
          exact Or.inr (Or.inr ⟨oc', by dsimp only [Hclean]; rw [hoc]; exact hoc'⟩)
    have hext0C : LkHeapExt H0 Hclean := by
      refine ⟨fun p o _ ho => ?_, fun p o o' n ho ho' hrc => ?_⟩
      · obtain ⟨o', hp', rest⟩ := hext0'.1 p o trivial ho
        exact ⟨o', by dsimp only [Hclean]; rw [ho]; exact hp', rest⟩
      · dsimp only [Hclean] at ho'; rw [ho] at ho'; exact hext0'.2 p o o' n ho ho' hrc
    have hextC' : LkHeapExt Hclean H' := by
      refine ⟨fun p o _ ho => ?_, fun p o o' n ho ho' hrc => ?_⟩
      · dsimp only [Hclean] at ho
        cases h0 : H0 p with
        | none => rw [h0] at ho; cases ho
        | some _ => rw [h0] at ho; dsimp only at ho; exact ⟨o, ho, rfl, rfl, rfl, rfl⟩
      · dsimp only [Hclean] at ho
        cases h0 : H0 p with
        | none => rw [h0] at ho; cases ho
        | some _ => rw [h0] at ho; dsimp only at ho; rw [ho] at ho'; cases ho'; exact hrc
    have h0step := hhs Hclean hwfC hndC hext0C
    have haLive0 : LkLiveObjAtH H0 a := hhsLive a List.mem_cons_self
    have hRestLive0 : ∀ x ∈ hs1 ++ hs2, LkLiveObjAtH H0 x := fun x hx =>
      hhsLive x (List.mem_cons_of_mem a hx)
    have hRRest0 : ∀ p, (S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x) → LkLiveObjAtH H0 p := fun p hp =>
      hp.elim (hfp0.2 p) fun ⟨x, hx, hpx⟩ => hpx ▸ hRestLive0 x hx
    have hRa0 : ∀ p, p = a → LkLiveObjAtH H0 p := fun _ hpa => hpa ▸ haLive0
    have hDropA :
        LkDecDropSafe H' (HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs1 ++ r :: hs2, p = x)) a := by
      rcases h0step.1 with rfl | hsc | ⟨oA, hA, hgtA⟩ | ⟨eoA, steps, hA, hlast, hdrop⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨oA', hA', _⟩ := hextC'.1 a oA trivial hA
        exact Or.inr (Or.inr (Or.inl ⟨oA', hA', hextC'.2 a oA oA' 1 hA hA' hgtA⟩))
      · have hDa : H0 a ≠ none := fun h0 => by dsimp only [Hclean] at hA; rw [h0] at hA; cases hA
        have hrel0 : HeapFrameRel (fun p => H0 p ≠ none) H' Hclean H' := by
          refine ⟨fun p hp h0 => hp (by dsimp only [Hclean]; rw [h0]), fun p hDp => ?_,
            fun _ _ => rfl⟩
          cases h0 : H0 p with
          | none => exact (hDp h0).elim
          | some _ => dsimp only [Hclean]; rw [h0]
        have hA' : H' a = some eoA := (hrel0.2.1 a hDa).trans hA
        have haux : ∀ {z}, HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs1 ++ r :: hs2, p = x) z →
            HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x) z ∨
            HeapReach H' (fun p => p = r) z := fun hz => by
          induction hz with
          | root hrt =>
            rcases hrt with h | ⟨x, hx, hpx⟩
            · exact Or.inl (TwoZoneReach.root (Or.inl h))
            · subst hpx
              rcases List.mem_append.mp hx with hx1 | hx2
              · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_left _ hx1, rfl⟩))
              · rcases List.mem_cons.mp hx2 with hxr | hx2'
                · subst hxr; exact Or.inr (TwoZoneReach.root rfl)
                · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_right _ hx2', rfl⟩))
          | step _ hedge ih =>
            rcases ih with h1 | h2
            · exact Or.inl (TwoZoneReach.step h1 hedge)
            · exact Or.inr (TwoZoneReach.step h2 hedge)
        have hPost : ∀ Hc' Hall', HeapFrameRel (fun p => H0 p ≠ none) H' Hc' Hall' →
            LkDecStep (HeapReach Hclean (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x))
              a Hclean Hc' →
            LkDecStep (HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs1 ++ r :: hs2, p = x))
              a H' Hall' := fun Hc' Hall' hrel hstC => by
          refine ⟨fun p o hSp hp => ?_, fun p o0 o' hp0 hp' => ?_,
            fun p obj hp hnr => ?_, fun objA hObjA hgt1 => ?_, fun p obj hp hst => ?_⟩
          · by_cases hDp : H0 p ≠ none
            · have hpC : Hclean p = some o := (hrel0.2.1 p hDp).symm.trans hp
              have hpNeR : p ≠ r := fun heq => hDp (heq ▸ hfresh)
              have hpNe1 : p ≠ 1#64 := fun heq =>
                absurd (hwf' 1#64 o (heq ▸ hp)).2 (by decide)
              have hSpNoR : HeapReach H' (fun q => S0 q ∨ ∃ x ∈ hs1 ++ hs2, q = x) p := by
                rcases haux hSp with h1 | h2
                · exact h1
                · rcases heapReach_bvar_only hR' hpayR h2 with hpr | hp1
                  · exact (hpNeR hpr).elim
                  · exact (hpNe1 hp1).elim
              have hSp0 : HeapReach H0 (fun q => S0 q ∨ ∃ x ∈ hs1 ++ hs2, q = x) p :=
                heapReach_back_of_leOn hnd0 hRRest0 hext0'.1.to_on hSpNoR
              have hSpC : HeapReach Hclean (fun q => S0 q ∨ ∃ x ∈ hs1 ++ hs2, q = x) p :=
                heapReach_fwd_of_leOn hext0C.1.to_on (fun _ h => h) hSp0
              obtain ⟨o', ho', rest⟩ := hstC.1 p o hSpC hpC
              exact ⟨o', (hrel.2.1 p hDp).trans ho', rest⟩
            · exact ⟨o, (hrel.2.2 p hDp).trans hp, rfl, rfl, rfl, rfl⟩
          · by_cases hDp : H0 p ≠ none
            · exact hstC.2.1 p o0 o' ((hrel0.2.1 p hDp).symm.trans hp0)
                ((hrel.2.1 p hDp).symm.trans hp')
            · rw [hrel.2.2 p hDp, hp0] at hp'; cases hp'; rfl
          · by_cases hDp : H0 p ≠ none
            · have hnrC : ¬ HeapReach Hclean (fun q => q = a) p := fun hrC =>
                hnr (heapReach_fwd_of_leOn hextC'.1.to_on (fun _ h => h) hrC)
              exact (hrel.2.1 p hDp).trans (hstC.2.2.1 p obj ((hrel0.2.1 p hDp).symm.trans hp) hnrC)
            · exact (hrel.2.2 p hDp).trans hp
          · rw [hA'] at hObjA; cases hObjA
            have hnl := lkRcGt_not_lastRef (Nat.le_refl 1) hgt1
            rw [hlast] at hnl; cases hnl
          · by_cases hDp : H0 p ≠ none
            · exact (hrel.2.1 p hDp).trans
                (hstC.2.2.2.2 p obj ((hrel0.2.1 p hDp).symm.trans hp) hst)
            · exact (hrel.2.2 p hDp).trans hp
        exact Or.inr (Or.inr (Or.inr ⟨eoA, steps, hA', hlast,
          lkWorklistDropOomSafe_frame hPost steps (heapFrameRel_erase hrel0 hDa) hdrop⟩))
    refine ⟨hDropA, fun H'' hwf'' hnd'' hst => ?_⟩
    let H''clean : LkHeapMap := fun p => match H0 p with | none => none | some _ => H'' p
    have hwf''C : LkHeapWf H''clean := fun p o hp => by
      dsimp only [H''clean] at hp
      cases h0 : H0 p with
      | none => rw [h0] at hp; cases hp
      | some _ => rw [h0] at hp; exact hwf'' p o hp
    have hnd''C : LkHeapNoDanglingH H''clean := fun q o hq c hc => by
      dsimp only [H''clean] at hq
      cases h0 : H0 q with
      | none => rw [h0] at hq; cases hq
      | some o0 =>
        rw [h0] at hq
        have hqC : H'' q = some o := hq
        have hpayEq : o.pay = o0.pay := by
          obtain ⟨o', hq', hp', _⟩ := hext0'.1 q o0 trivial h0
          exact (hst.2.1 q o' o hq' hqC).trans hp'
        rw [hpayEq] at hc
        rcases hnd0 q o0 h0 c hc with rfl | hsc | ⟨oc, hoc⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · rcases hnd'' q o hq c (hpayEq.symm ▸ hc) with rfl | hsc | ⟨oc', hoc'⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · exact Or.inr (Or.inr ⟨oc', by dsimp only [H''clean]; rw [hoc]; exact hoc'⟩)
    have hstC : LkDecStep (HeapReach Hclean (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x))
        a Hclean H''clean := by
      refine ⟨fun p o hSp hp => ?_, fun p o o' hp hp' => ?_,
        fun p o hp hnr => ?_, fun oA hA hgt1 => ?_, fun p o hp hst0 => ?_⟩
      · dsimp only [Hclean] at hp
        cases h0 : H0 p with
        | none => rw [h0] at hp; cases hp
        | some _ =>
          rw [h0] at hp
          have hSp' : HeapReach H' (fun q => S0 q ∨ ∃ x ∈ hs1 ++ r :: hs2, q = x) p :=
            heapReach_fwd_of_leOn hextC'.1.to_on
              (fun q hq => hq.elim Or.inl fun ⟨x, hx, hqx⟩ =>
                Or.inr ⟨x, by
                  rcases List.mem_append.mp hx with hx1 | hx2
                  · exact List.mem_append_left _ hx1
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx2), hqx⟩) hSp
          obtain ⟨o', hp', rest⟩ := hst.1 p o hSp' hp
          exact ⟨o', by dsimp only [H''clean]; rw [h0]; exact hp', rest⟩
      · dsimp only [Hclean] at hp; dsimp only [H''clean] at hp'
        cases h0 : H0 p with
        | none => rw [h0] at hp; cases hp
        | some _ => rw [h0] at hp hp'; exact hst.2.1 p o o' hp hp'
      · dsimp only [Hclean] at hp
        cases h0 : H0 p with
        | none => rw [h0] at hp; cases hp
        | some _ =>
          rw [h0] at hp
          have hnr' : ¬ HeapReach H' (fun q => q = a) p := fun hr' =>
            hnr (heapReach_fwd_of_leOn hext0C.1.to_on (fun _ h => h)
              (heapReach_back_of_leOn hnd0 hRa0 hext0'.1.to_on hr'))
          dsimp only [H''clean]; rw [h0]; exact hst.2.2.1 p o hp hnr'
      · dsimp only [Hclean] at hA
        cases h0 : H0 a with
        | none => rw [h0] at hA; cases hA
        | some _ =>
          rw [h0] at hA
          obtain ⟨hother, oA', hA', hhdr'⟩ := hst.2.2.2.1 oA hA hgt1
          refine ⟨fun p o hne hp => ?_, oA', by dsimp only [H''clean]; rw [h0]; exact hA', hhdr'⟩
          dsimp only [Hclean] at hp
          cases h0p : H0 p with
          | none => rw [h0p] at hp; cases hp
          | some _ => rw [h0p] at hp; dsimp only [H''clean]; rw [h0p]; exact hother p o hne hp
      · dsimp only [Hclean] at hp
        cases h0 : H0 p with
        | none => rw [h0] at hp; cases hp
        | some _ => rw [h0] at hp; dsimp only [H''clean]; rw [h0]; exact hst.2.2.2.2 p o hp hst0
    have hhs'' : LkHandlesSafe H''clean S0 (hs1 ++ hs2) := h0step.2 H''clean hwf''C hnd''C hstC
    have hext'' : LkHeapExt H''clean H'' := by
      refine ⟨fun p o _ ho => ?_, fun p o o' n ho ho' hrc => ?_⟩
      · dsimp only [H''clean] at ho
        cases h0 : H0 p with
        | none => rw [h0] at ho; cases ho
        | some _ => rw [h0] at ho; dsimp only at ho; exact ⟨o, ho, rfl, rfl, rfl, rfl⟩
      · dsimp only [H''clean] at ho
        cases h0 : H0 p with
        | none => rw [h0] at ho; cases ho
        | some _ => rw [h0] at ho; dsimp only at ho; rw [ho] at ho'; cases ho'; exact hrc
    have hfresh'' : H''clean r = none := by dsimp only [H''clean]; rw [hfresh]
    have hnrR : ¬ HeapReach H' (fun q => q = a) r := fun hr => by
      have hr0' := heapReach_back_of_leOn hnd0 hRa0 hext0'.1.to_on hr
      rcases heapReach_noDangling hnd0 hRa0 hr0' with h0 | hsc | ⟨o0, ho0⟩
      · exact hr0 h0
      · rw [hrns] at hsc; cases hsc
      · rw [hfresh] at ho0; cases ho0
    have hR'' : H'' r = some eo'' := hst.2.2.1 r eo'' hR' hnrR
    have hle0''C :
        LkHeapLeOn (HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x)) H0 H''clean :=
      LkHeapLeOn.trans hext0C.1.to_on
        (LkHeapLeOn.anti
          (fun _ hp => heapReach_fwd_of_leOn hext0C.1.to_on (fun _ h => h) hp) hstC.1)
    have hfp0'' : LiveFootprint H''clean S0 :=
      liveFootprint_mono_on hfp0
        (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle0''C)
    have hLive'' : ∀ x ∈ hs1 ++ hs2, LkLiveObjAtH H''clean x := fun x hx =>
      lkLiveObjAtH_mono_on hle0''C (TwoZoneReach.root (Or.inr ⟨x, hx, rfl⟩)) (hRestLive0 x hx)
    exact fresh_bvar_insert_handles hr0 hrns hpay hs1 hs2 hwf''C hnd''C hfresh'' hext''
      ⟨eo'', hR'', hpay''.trans hpay', hrc0''⟩ hfp0'' hLive'' hhs''

/-- **Concrete Fresh-Allocation Realization of `FreshOwnedH`**:
proves that inserting a brand-new `rc = 1#32` `.bvar 0` object `eo` at ANY unmapped aligned
non-zero non-scalar address `r` (`H0 r = none`) produces `H1 := H0.insert r eo` satisfying
`FreshOwnedH H0 H1 S r` (ZERO axioms, ZERO sorries)! -/
theorem freshOwnedH_of_fresh_bvar {H0 : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    {eo : LkHeapObj}
    (hwf0 : LkHeapWf H0) (hnd0 : LkHeapNoDanglingH H0) (hfpS : LiveFootprint H0 S)
    (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false) (hfresh : H0 r = none)
    (hrc1 : eo.hdr.rc = 1#32)
    (hpay : eo.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data)) :
    FreshOwnedH H0 (H0.insert r eo) S r := by
  have hext : LkHeapExt H0 (H0.insert r eo) := lkHeapExt_of_alloc hfresh
  have hR1 : (H0.insert r eo) r = some eo := by simp [LkHeapMap.insert]
  have hNotS : ¬ S r := fun hSr => by
    rcases hfpS.2 r hSr with h0 | hsc | ⟨o0, ho0⟩
    · exact hr0 h0
    · rw [hrns] at hsc; cases hsc
    · rw [hfresh] at ho0; cases ho0
  have hsc : ∀ c ∈ eo.pay.children, c = 0#64 ∨ isTaggedScalar c = true := fun c hc => by
    rw [hpay] at hc; simp only [LkObjPayload.children, List.mem_singleton] at hc
    subst hc; exact Or.inr (by decide)
  have hrc0 : lkRcGt 0 eo.hdr.rc := Or.inl (by rw [hrc1]; exact ⟨by decide, by decide⟩)
  refine ⟨borrowStepH_of_heapExt hext,
    lkDecDropSafe_of_free_leaf hR1 hrc1 hsc hNotS,
    fun S0 hs1 hs2 hfp0 hS0 hhsS hhs => ?_⟩
  exact fresh_bvar_insert_handles hr0 hrns hpay hs1 hs2 hwf0 hnd0 hfresh hext
    ⟨eo, hR1, rfl, hrc0⟩ hfp0 (fun x hx => hfpS.2 x (hhsS x hx)) hhs

/-- **Non-Vacuity Fresh-Allocation Composition Sanity Check (`fresh_alloc_composition_sanity`)**:
proves end-to-end that heap-indexed denotations compose seamlessly with a real fresh `rc = 1#32`
allocation `H1 := H0.insert r eo` (where `H0 r = none` — impossible under any static pre-heap
`H0`!) AND subsequent freeing `H2 := H1.erase r`, while preserving existing `LiveExprIn _ p0 e0`!
-/
theorem fresh_alloc_composition_sanity {H0 : LkHeapMap} {p0 r : BitVec 64} {e0 : LkExpr}
    {eo : LkHeapObj}
    (hwf0 : LkHeapWf H0) (hnd0 : LkHeapNoDanglingH H0) (hp0 : LiveExprIn H0 p0 e0)
    (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false) (hfresh : H0 r = none)
    (htag : eo.hdr.tag.toNat = 0) (hoth : eo.hdr.other.toNat = 1) (hrc1 : eo.hdr.rc = 1#32)
    (hpay : eo.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data)) :
    let S := HeapReach H0 (fun p => p = p0)
    let H1 := H0.insert r eo
    let H2 := H1.erase r
    LkHeapExt H0 H1 ∧ LiveExprIn H1 p0 e0 ∧ LiveExprIn H1 r (.bvar 0) ∧
    FreshOwnedH H0 H1 S r ∧ LkDecStep S r H1 H2 ∧ LiveExprIn H2 p0 e0 := by
  intro S H1 H2
  have hfpS : LiveFootprint H0 S :=
    liveFootprint_reach hnd0 fun p hp => hp ▸ liveExprIn_liveObjAtH hp0
  have hext : LkHeapExt H0 H1 := lkHeapExt_of_alloc hfresh
  have hp01 : LiveExprIn H1 p0 e0 := liveExprIn_mono hext.1 hp0
  have hr1 : LiveExprIn H1 r (.bvar 0) :=
    ⟨1#64, ⟨hr0, hrns, Or.inl ⟨eo, by simp [H1, LkHeapMap.insert], htag, hoth, hpay⟩⟩,
      Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩), by decide⟩
  have hfr : FreshOwnedH H0 H1 S r :=
    freshOwnedH_of_fresh_bvar hwf0 hnd0 hfpS hr0 hrns hfresh hrc1 hpay
  have hnotS : ¬ S r := fun hSr => by
    rcases hfpS.2 r hSr with h0 | hsc | ⟨o0, ho0⟩
    · exact hr0 h0
    · rw [hrns] at hsc; cases hsc
    · rw [hfresh] at ho0; cases ho0
  have hst : LkDecStep S r H1 H2 :=
    lkDecStep_of_free (by simp [H1, LkHeapMap.insert]) hrc1 hnotS
  have hp02 : LiveExprIn H2 p0 e0 :=
    liveExprIn_mono_on hst.1 (liveFootprint_mono_on hfpS hext.1.to_on).1
      (TwoZoneReach.root rfl) hp01
  exact ⟨hext, hp01, hr1, hfr, hst, hp02⟩

/-- **Two-Handle Fresh-Allocation & Sequential Freeing Sanity Check**:
allocates TWO disjoint fresh `rc = 1#32` expressions `r1 ≠ r2` on top of `H0`, proving BOTH
`LkHandlesSafe H2 S [r1, r2]` and `LkHandlesSafe H2 S [r2, r1]`, then sequentially freeing `r1`
and `r2` while preserving `LiveExprIn _ p0 e0`! -/
theorem fresh_alloc_pair_drop_sanity {H0 : LkHeapMap} {p0 r1 r2 : BitVec 64} {e0 : LkExpr}
    {eo1 eo2 : LkHeapObj}
    (hwf0 : LkHeapWf H0) (hnd0 : LkHeapNoDanglingH H0) (hp0 : LiveExprIn H0 p0 e0)
    (hr10 : r1 ≠ 0#64) (hr1ns : isTaggedScalar r1 = false) (hf1 : H0 r1 = none)
    (hr20 : r2 ≠ 0#64) (hr2ns : isTaggedScalar r2 = false) (hf2 : H0 r2 = none)
    (hne : r1 ≠ r2)
    (hrc1 : eo1.hdr.rc = 1#32) (hrc2 : eo2.hdr.rc = 1#32)
    (hpay1 : eo1.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data))
    (hpay2 : eo2.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data)) :
    let S := HeapReach H0 (fun p => p = p0)
    let H1 := H0.insert r1 eo1
    let H2 := H1.insert r2 eo2
    let H3 := (H2.erase r1).erase r2
    LkHandlesSafe H2 S [r1, r2] ∧ LkHandlesSafe H2 S [r2, r1] ∧
    LkDecStep S r1 H2 (H2.erase r1) ∧ LkDecStep S r2 (H2.erase r1) H3 ∧
    LiveExprIn H3 p0 e0 := by
  intro S H1 H2 H3
  have hfpS : LiveFootprint H0 S :=
    liveFootprint_reach hnd0 fun p hp => hp ▸ liveExprIn_liveObjAtH hp0
  have hfr1 : FreshOwnedH H0 H1 S r1 :=
    freshOwnedH_of_fresh_bvar hwf0 hnd0 hfpS hr10 hr1ns hf1 hrc1 hpay1
  have hhs1 : LkHandlesSafe H1 S [r1] :=
    hfr1.2.2 S [] [] hfpS (fun _ h => h) (fun _ h => nomatch h) trivial
  have hwf1 : LkHeapWf H1 := fun p o hp => by
    by_cases hpr : p = r1
    · subst hpr; exact ⟨hr10, hr1ns⟩
    · simp only [H1, LkHeapMap.insert, hpr, ↓reduceIte] at hp; exact hwf0 p o hp
  have hnd1 : LkHeapNoDanglingH H1 := fun q o hq c hc => by
    by_cases hqr : q = r1
    · subst hqr; simp only [H1, LkHeapMap.insert, ↓reduceIte] at hq; cases hq
      rw [hpay1] at hc; simp only [LkObjPayload.children, List.mem_singleton] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
    · simp only [H1, LkHeapMap.insert, hqr, ↓reduceIte] at hq
      exact lkLiveObjAtH_mono_on (S := fun _ => True) (lkHeapLe_of_alloc hf1).to_on trivial
        (hnd0 q o hq c hc)
  have hf2' : H1 r2 = none := by simp [H1, LkHeapMap.insert, hne.symm, hf2]
  have hfpS1 : LiveFootprint H1 S := liveFootprint_mono_on hfpS hfr1.1.1
  have hSr1 : LiveFootprint H1 (HeapReach H1 (fun p => S p ∨ p = r1)) :=
    liveFootprint_reach hnd1 fun p hp => hp.elim (hfpS1.2 p)
      (fun h => h ▸ Or.inr (Or.inr ⟨eo1, by simp [H1, LkHeapMap.insert]⟩))
  have hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2 :=
    freshOwnedH_of_fresh_bvar hwf1 hnd1 hSr1 hr20 hr2ns hf2' hrc2 hpay2
  have hhs21 : LkHandlesSafe H2 S [r2, r1] :=
    hfr2.2.2 S [] [r1] hfpS1 (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (fun x hx => by simp only [List.nil_append, List.mem_singleton] at hx; subst hx
                      exact TwoZoneReach.root (Or.inr rfl)) hhs1
  have hhs12 : LkHandlesSafe H2 S [r1, r2] :=
    hfr2.2.2 S [r1] [] hfpS1 (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (fun x hx => by simp only [List.append_nil, List.mem_singleton] at hx; subst hx
                      exact TwoZoneReach.root (Or.inr rfl)) hhs1
  have hnotS1 : ¬ S r1 := fun hSr => by
    rcases hfpS.2 r1 hSr with h0 | hsc | ⟨o0, ho0⟩
    · exact hr10 h0
    · rw [hr1ns] at hsc; cases hsc
    · rw [hf1] at ho0; cases ho0
  have hnotS2 : ¬ S r2 := fun hSr => by
    rcases hfpS.2 r2 hSr with h0 | hsc | ⟨o0, ho0⟩
    · exact hr20 h0
    · rw [hr2ns] at hsc; cases hsc
    · rw [hf2] at ho0; cases ho0
  have hst1 : LkDecStep S r1 H2 (H2.erase r1) :=
    lkDecStep_of_free (by simp [H2, H1, LkHeapMap.insert, hne]) hrc1 hnotS1
  have hst2 : LkDecStep S r2 (H2.erase r1) H3 :=
    lkDecStep_of_free (by simp [H2, LkHeapMap.erase, LkHeapMap.insert, hne.symm]) hrc2 hnotS2
  have hle : LkHeapLeOn S H0 H3 :=
    LkHeapLeOn.trans (lkHeapLe_of_alloc hf1).to_on
      (LkHeapLeOn.trans (lkHeapLe_of_alloc hf2').to_on
        (LkHeapLeOn.trans hst1.1 hst2.1))
  exact ⟨hhs12, hhs21, hst1, hst2, liveExprIn_mono_on hle hfpS.1 (TwoZoneReach.root rfl) hp0⟩

end

/-! ## 9. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 vExprConstsOk
#assert_std3 vEnvDefEqConstsOk
#assert_std3 vExprConstsOk_liftN
#assert_std3 vExprConstsOk_inst
#assert_std3 vExprConstsOk_instL
#assert_std3 isDefEq_constsOk
#assert_std3 const_inv_of_defEqConstsOk
#assert_std3 TcDeltaCicMeta
#assert_std3 TcDeltaCicMeta.of_type_uniq_and_defEqConstsOk
#assert_std3 trExprS_foldl_app_head
#assert_std3 trExprS_foldl_app_const
#assert_std3 fvar_after_delta_isDefEq
#assert_std3 const_after_delta_isDefEq
#assert_std3 LiveLevelsIn
#assert_std3 LkHeapMpzWf
#assert_std3 LkHeapLevelSizeWf
#assert_std3 lkRcGt
#assert_std3 LkHeapExt
#assert_std3 LkHeapExt.refl
#assert_std3 LkHeapExt.trans
#assert_std3 lkHeapExt_of_alloc
#assert_std3 LiveRhIn
#assert_std3 liveRhIn_mono_on
#assert_std3 liveRhIn_mono
#assert_std3 liveLevelsIn_size_lt
#assert_std3 lkExprAppDecomp_foldl_app
#assert_std3 lkExprAppDecomp_foldl_const
#assert_std3 liveLevelsIn_mono_on
#assert_std3 liveLevelsIn_mono
#assert_std3 liveLevelsIn_func
#assert_std3 array64_getElem_upCell64
#assert_std3 liveCtor_upHdrAt
#assert_std3 liveCtor_upField
#assert_std3 liveCtor_ctorGetSpec
#assert_std3 liveCtor_upScalar64
#assert_std3 liveCtor_upScalar32
#assert_std3 liveNatIn_upNatAt
#assert_std3 liveStrIn_lkStringMemAt
#assert_std3 liveNameIn_upNameAt
#assert_std3 liveNameIn_lkNameEqSpec
#assert_std3 liveNatIn_lkNatBeqRoSpec
#assert_std3 lkExprTag
#assert_std3 liveExprIn_upHdrAt
#assert_std3 liveExprIn_lkObjTagSpec
#assert_std3 liveExprIn_const_ctorGet0
#assert_std3 liveExprIn_const_ctorGet1
#assert_std3 liveExprIn_fvar_ctorGet0
#assert_std3 liveExprIn_proj_ctorGet0
#assert_std3 liveExprIn_proj_ctorGet1
#assert_std3 liveExprIn_proj_ctorGet2
#assert_std3 lkExprAppDecomp
#assert_std3 lkExprAppDecomp_eq
#assert_std3 lkExprAppDecomp_head_ne_app
#assert_std3 liveExprIn_appSpine
#assert_std3 liveExprIn_lkExprGetAppFnSpec
#assert_std3 liveList_lkListChainAt
#assert_std3 liveCInfoIn_lkCinfoNameSpec
#assert_std3 liveCInfoIn_lkCinfoNumLParamsSpec
#assert_std3 liveRh_lkRhValAt
#assert_std3 liveCInfoIn_lkCinfoHintsSpec
#assert_std3 liveCInfoIn_lkCinfoHasValueSpec
#assert_std3 lkRhValAt_lkRhCompareSpec
#assert_std3 lkRhValAt_lkRhIsRegularSpec
#assert_std3 liveLevelsIn_lkTcLevelListEquivLoop
#assert_std3 liveLevelsIn_lkTcLevelListEquivSpec
#assert_std3 liveExprIn_lkTcIsDeltaSpec
#assert_std3 denVOfH
#assert_std3 denVOfH_mono_on
#assert_std3 denVOfH_mono
#assert_std3 SameAppHeadH
#assert_std3 sameAppHeadH_mono_on
#assert_std3 sameAppHeadH_mono
#assert_std3 LkLiveObjAtH
#assert_std3 LkHeapNoDanglingH
#assert_std3 lkLiveObjAtH_mono_on
#assert_std3 liveExprIn_heap_some
#assert_std3 liveExprIn_liveObjAtH
#assert_std3 LiveFootprint
#assert_std3 liveFootprint_empty
#assert_std3 heapReach_noDangling
#assert_std3 liveFootprint_reach
#assert_std3 liveFootprint_mono_on
#assert_std3 heapReach_fwd_of_leOn
#assert_std3 heapReach_back_of_leOn
#assert_std3 lkRcGt_not_lastRef
#assert_std3 LkDecStep
#assert_std3 lkRcGt_of_decRc1
#assert_std3 lkDecStep_of_free
#assert_std3 lkDecStep_of_shared
#assert_std3 LkDecDropSafe
#assert_std3 lkDecDropSafe_one
#assert_std3 lkDecDropSafe_of_free_leaf
#assert_std3 lkDecDropSafe_anti
#assert_std3 lkDecDropSafe_liveObjAt
#assert_std3 LkHandlesSafe
#assert_std3 lkHandlesSafe_mono_ext
#assert_std3 lkHandlesSafe_of_inc2
#assert_std3 BorrowStepH
#assert_std3 borrowStepH_refl
#assert_std3 borrowStepH_of_heapExt
#assert_std3 FreshOwnedH
#assert_std3 TcLiveHeapBackedH
#assert_std3 tcLiveHeapBackedH_of_concreteHeapCore
#assert_std3 TcLiveDeltaExternsH
#assert_std3 TcDeltaLowerOpsH
#assert_std3 tcDeltaLowerOpsH_of_liveHeap
#assert_std3 freshOwnedH_of_fresh_bvar
#assert_std3 fresh_alloc_composition_sanity
#assert_std3 fresh_alloc_pair_drop_sanity

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
