/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unified `LkTwoZoneExtInv`-Backed TypeChecker Invariant & Structural Fields (`UnivTcCicEnvWpInv`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
direct `#assert_std3` on 100% of public declarations) unified invariant layer closing:

- **`[P0-5]` Unification with `SF-2a1` (`LkUnivTcCfg` + `stTail` + `stTailCov`)**: replaces
  `SfHeapCore` with `LkTwoZoneExtInv cfg.rt H LkPersistMap.empty ext` (preserving `delStack`,
  `LkHeapTcWf cfg.M H`, `LkHeapNoDangling H`, `LkObjCsSzWf`, `LkNoNonMissingSyntaxMData`) and
  exports `sfToUnivTcCfg` + `sfTcCicInvAt_to_univTcZoneInv` when `cs.bufLive = AllocMap.empty`.
- **`[P0-3]` & `[P1-2]` Scoped Cache Invariants**: pins `SfInferEntryOk` / `SfWhnfEntryOk` /
  `SfDefEqEntryOk` to `(lps, fvSt)` (`SfCtxCompat` + `LkExprFVarsIn`) using alpha-equiv-invariant
  `SfTcInferPost`, with positive non-vacuity witnesses for polymorphic `Sort (param u)`, `fvar x`,
  and `let`-`fvar z`.
- **`[P0-2]` & `[P0-4]` Fixed `SfModeVAccelSound`**: enforces
  `AllocMap.insert cs.bufLive raw capRaw` (guaranteeing `live raw = some capRaw`),
  `cb ≠ 0#64 ∧ wpMode ≠ 0#32 ∧ inHook = 0#32`, and owned-return `LkDecOomSafeOnExt` safety
  (eliminating global `∀ res` `hDisc`).
- **`[P1-1]` Footprint-Scoped `sf_inv_lparams` & `sf_inv_lctx_save`**, **`[P1-3]` `hEnvPow` inside
  `lkEnvLiveMemVer`**, and **`[P2-1]` env-scoped `Nat`/`String` obligations in `SfTcCicEnvMeta`**.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpInv leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure CIC Metatheory & Env-Scoped `SfTcCicEnvMeta` (`[P2-1]`) -/

/-- Declarative CIC metatheory and environment invariants needed to discharge all
`Env` / `State` / `HashMap` / `PSet` / `LocalCtx` / `AccelHook` / `LitType` extern contracts.
All `Nat`/`String` typing obligations are scoped to when those constants exist in `env` (`[P2-1]`),
so empty and prelude-free environments satisfy `SfTcCicEnvMeta` non-vacuously. -/
structure SfTcCicEnvMeta (env : SpecVEnv) (lkenv : LkEnv) : Prop where
  trEnv : TrEnv' lkenv env
  safe_defns : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef
  type_uniq : ∀ {U Γ e T1 T2}, env.CtxWF U Γ →
    env.HasType U Γ e T1 → env.HasType U Γ e T2 → ∃ u, env.IsDefEq U Γ T1 T2 (.sort u)
  pi_inv : ∀ {U Γ A B u}, env.CtxWF U Γ →
    env.HasType U Γ (.forallE A B) (.sort u) → ∃ uA, env.HasType U Γ A (.sort uA)
  tr_defeq : ∀ {lps Δ e e1 e2 T}, env.CtxWF lps.length Δ.toVCtx →
    TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
    env.HasType lps.length Δ.toVCtx e1 T → env.IsDefEq lps.length Δ.toVCtx e1 e2 T
  app_inv : ∀ {U Γ f a T}, env.CtxWF U Γ → env.HasType U Γ (.app f a) T →
    ∃ A B, env.HasType U Γ f (.forallE A B) ∧ env.HasType U Γ a A
  pi_dom_eq : ∀ {U Γ A1 A2 B1 B2 u}, env.CtxWF U Γ →
    env.IsDefEq U Γ (.forallE A1 B1) (.forallE A2 B2) (.sort u) →
    ∃ uA, env.IsDefEq U Γ A1 A2 (.sort uA)
  nat_const_of_lit : ∀ {U Γ n A}, env.HasType U Γ (trNatLit n) A → env.constants vNameNat ≠ none
  nat_const_of_succ : ∀ {U Γ a A},
    env.HasType U Γ (.app vNatSucc a) A → env.constants vNameNat ≠ none
  nat_lit_ty : env.constants vNameNat ≠ none →
    ∀ n, env.HasType 0 [] (trNatLit n) (.const vNameNat [])
  str_lit_ty : env.constants vNameString ≠ none →
    ∀ bs, env.HasType 0 [] (trStrLit bs) (.const vNameString [])
  nat_type : env.constants vNameNat ≠ none → ∃ u, env.HasType 0 [] (.const vNameNat []) (.sort u)
  str_type : env.constants vNameString ≠ none →
    ∃ u, env.HasType 0 [] (.const vNameString []) (.sort u)
  nat_succ_ty : env.constants vNameNat ≠ none →
    env.HasType 0 [] vNatSucc (.forallE (.const vNameNat []) (.const vNameNat []))
  bool_true_no_us : ∀ {U Γ us' A}, env.HasType U Γ (.const vNameBoolTrue us') A → us' = []
  instL_tr_defeq : ∀ {ps us lps us' e val' A},
    ps.Nodup → us.length = ps.length → lkLevelsToVLevels lps us = some us' →
    TrExprS env lkenv ps .empty e val' →
    env.HasType lps.length [] (val'.instL us') A →
    ∃ r', TrExprS env lkenv lps .empty (e.instantiateLParamsPure ps us) r' ∧
      env.IsDefEq lps.length [] (val'.instL us') r' A

theorem SfTcCicEnvMeta.toTcEnvMeta {env lkenv} (hm : SfTcCicEnvMeta env lkenv)
    (denE : BitVec 64 → LkExpr → Prop) : TcEnvMeta env lkenv denE :=
  TcEnvMeta.of_type_uniq hm.trEnv.env_wf.closed hm.type_uniq hm.pi_inv hm.tr_defeq

theorem SfTcCicEnvMeta.defeq_cast {env lkenv} (hm : SfTcCicEnvMeta env lkenv)
    {U Γ e1 e2 T1 T2} (hwf : env.CtxWF U Γ)
    (hd : env.IsDefEq U Γ e1 e2 T1) (ht : env.HasType U Γ e1 T2) :
    env.IsDefEq U Γ e1 e2 T2 :=
  let ⟨_, hT⟩ := hm.type_uniq hwf hd.refl_l ht; .defeq hT hd

theorem hasType_lift_closed0 {env : SpecVEnv} (hcl : env.Closed) {U : Nat} {Γ : List VExpr}
    {e T : VExpr} (hT : env.HasType 0 [] e T) (hClT : T.ClosedN 0) :
    env.HasType U Γ e T := by
  have hm := hT.mono_u (Nat.zero_le U)
  have hclE : e.ClosedN 0 := (specVEnv_isDefEq_closedN hcl hm).1
  have hw := VEnv.IsDefEq.weakenN (Δ := Γ) hcl hm
  simp only [List.append_nil, VExpr.liftN_closed hclE, VExpr.liftN_closed hClT] at hw; exact hw

theorem lkUnfoldConst_isDefEq {env : SpecVEnv} {lkenv : LkEnv} (hm : SfTcCicEnvMeta env lkenv)
    {lps : List LkName} {Δ : VLCtx} {nm : LkName} {us : List LkLevel} {dv : LkDefinitionVal}
    {e' A : VExpr} (hwfC : env.CtxWF lps.length Δ.toVCtx)
    (hfind : lkenv.find? nm = some (.defnInfo dv))
    (hlen : us.length = dv.toConstantVal.levelParams.length)
    (htr : TrExprS env lkenv lps Δ (.const nm us) e')
    (heT : env.HasType lps.length Δ.toVCtx e' A) :
    ∃ r', TrExprS env lkenv lps Δ
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) r' ∧
      env.IsDefEq lps.length Δ.toVCtx e' r' A := by
  cases htr with
  | const hus =>
    rename_i us'
    have ⟨hlen', hwfUs⟩ := lkLevelsToVLevels_wf hus
    have hfd : lkenv.findDefn? nm = some dv := by unfold LkEnv.findDefn?; rw [hfind]
    have hsafe := hm.safe_defns nm dv hfd
    obtain ⟨_, _, hcv⟩ := hm.trEnv.consts_tr nm (.defnInfo dv) hfind
    obtain ⟨vc, val', hvc, hvalTr, hdelta⟩ :=
      tc_whnf_delta_defn_sound (U := lps.length) (Γ := []) hm.trEnv hfd hsafe
        (hlen'.trans hlen) hwfUs
    obtain ⟨r', hrTr0, hinstEq⟩ := hm.instL_tr_defeq hcv.1 hlen hus hvalTr hdelta.refl_r
    have hcomb0 := VEnv.IsDefEq.trans hdelta hinstEq
    have hcl := hm.trEnv.env_wf.closed
    have hclR : r'.ClosedN 0 := (specVEnv_isDefEq_closedN hcl hcomb0).2
    have hclT : (vc.type.instL us').ClosedN 0 := VExpr.closedN_instL (hcl.1 _ _ hvc).2
    have hcomb := VEnv.IsDefEq.weakenN (Δ := Δ.toVCtx) hcl hcomb0
    simp only [List.append_nil, VExpr.liftN, VExpr.liftN_closed hclR,
      VExpr.liftN_closed hclT] at hcomb
    exact ⟨r', trExprS_weaken_empty hcl hrTr0 Δ, hm.defeq_cast hwfC hcomb heT⟩

theorem lkUnfoldAppSpine_isDefEq {env : SpecVEnv} {lkenv : LkEnv} (hm : SfTcCicEnvMeta env lkenv)
    {lps : List LkName} {Δ : VLCtx} {fn0 fn1 : LkExpr} (hwfC : env.CtxWF lps.length Δ.toVCtx)
    (hHead : ∀ fn0' B, TrExprS env lkenv lps Δ fn0 fn0' → env.HasType lps.length Δ.toVCtx fn0' B →
      ∃ fn1', TrExprS env lkenv lps Δ fn1 fn1' ∧ env.IsDefEq lps.length Δ.toVCtx fn0' fn1' B) :
    ∀ (revArgs : List LkExpr) {e' A : VExpr},
      TrExprS env lkenv lps Δ (lkMkAppSpine fn0 revArgs.reverse) e' →
      env.HasType lps.length Δ.toVCtx e' A →
      ∃ r', TrExprS env lkenv lps Δ (lkMkAppSpine fn1 revArgs.reverse) r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A := by
  intro revArgs
  induction revArgs with
  | nil => intro e' A htr heT; exact hHead e' A htr heT
  | cons a rest ih =>
    intro e' A htr heT
    have hsp : ∀ g, lkMkAppSpine g (a :: rest).reverse = .app (lkMkAppSpine g rest.reverse) a :=
      fun g => by simp [lkMkAppSpine, List.reverse_cons, List.foldl_append]
    rw [hsp fn0] at htr; rw [hsp fn1]
    cases htr with
    | app hf ha =>
      rename_i f' a'
      obtain ⟨Dom, Cod, hfT, haT⟩ := hm.app_inv hwfC heT
      obtain ⟨f1', hf1Tr, hfeq⟩ := ih hf hfT
      exact ⟨.app f1' a', .app hf1Tr ha, hm.defeq_cast hwfC (.appDF hfeq haT) heT⟩

/-! ## 2. Unified `SfTcConfig`, Cache States, & `(lps, fvSt)`-Scoped Entries (`[P0-3]`, `[P1-2]`) -/

/-- Immutable configuration pointers and bounds of a `SingleFile` `LkTypeChecker`
(directly aligned with `SF-2a1`'s `LkUnivTcCfg` via `M` and `tc8Ne`). -/
structure SfTcConfig where
  tc : BitVec 64
  st : BitVec 64
  rt : BitVec 64
  pool : BitVec 64
  envP : BitVec 64
  envVer : BitVec 64
  hooks : BitVec 64
  defSafety : BitVec 32
  natMax : BitVec 64
  M : Nat
  tc8Ne : tc + 8#64 ≠ 0#64
  rtNe : rt ≠ 0#64

/-- Live state of one `LkExprMap` hash table (`24`-byte header + optional slab buffer). -/
structure SfMapState where
  entries : BitVec 64
  cap : BitVec 64
  len : BitVec 64
  es : List LkExprMapEntryVal
  allocCap : Nat

/-- Buffer well-formedness of one `LkExprMap` (disjointness from `H` is enforced automatically by
`LkTwoZoneExtInv ... cs.bufLive` + `LkExtFramed cs.bufLive (cs.mem st)`!). -/
@[expose] def SfMapState.Wf (ms : SfMapState) : Prop :=
  ms.len.toNat ≤ ms.cap.toNat ∧ (ms.entries = 0#64 ↔ ms.cap = 0#64) ∧
  (ms.entries = 0#64 → ms.es = []) ∧
  (ms.entries ≠ 0#64 →
    ms.es.length = ms.cap.toNat ∧ ms.cap.toNat < 2 ^ 59 ∧
    lkExprMapCountUsed ms.es ≤ ms.len.toNat ∧ ms.cap.toNat * 24 ≤ ms.allocCap ∧
    ms.allocCap ≤ 2 ^ 64 ∧ 0 < ms.allocCap)

@[expose] def SfMapState.mem (p : BitVec 64) (ms : SfMapState) : Mem 64 → Prop :=
  lkExprMapHdrMem p ms.entries ms.cap ms.len ⋆
  lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap

/-- Live state of one `LkExprPairSet` hash table (`24`-byte header + optional slab buffer). -/
structure SfPsetState where
  entries : BitVec 64
  cap : BitVec 64
  len : BitVec 64
  es : List LkExprPairEntryVal
  allocCap : Nat

@[expose] def SfPsetState.Wf (ps : SfPsetState) : Prop :=
  ps.len.toNat ≤ ps.cap.toNat ∧ (ps.entries = 0#64 ↔ ps.cap = 0#64) ∧
  (ps.entries = 0#64 → ps.es = []) ∧
  (ps.entries ≠ 0#64 →
    ps.es.length = ps.cap.toNat ∧ ps.cap.toNat < 2 ^ 58 ∧
    lkExprPsetCountUsed ps.es ≤ ps.len.toNat ∧ ps.cap.toNat * 32 ≤ ps.allocCap ∧
    ps.allocCap ≤ 2 ^ 64 ∧ 0 < ps.allocCap)

@[expose] def SfPsetState.mem (p : BitVec 64) (ps : SfPsetState) : Mem 64 → Prop :=
  lkExprPsetHdrMem p ps.entries ps.cap ps.len ⋆
  lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap

/-- Scoped semantic entry invariant (`[P0-3]`, `[P1-2]`) for `infer_cache` (`io = false`) and
`infer_only_cache` (`io = true`), pinned to declaration `lps` and monotonic `fvar` store `fvSt`! -/
@[expose] def SfInferEntryOk (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (fvSt : SfFVarStore) (H : LkHeapMap) (io : Bool) (k v : BitVec 64) : Prop :=
  ∃ kE vE, LiveExprIn H k kE ∧ LiveExprIn H v vE ∧
    ∀ Δ, SfCtxCompat env lkenv lps fvSt Δ → LkExprFVarsIn Δ kE →
      TcInferPre env lkenv lps Δ io kE → SfTcInferPost env lkenv lps (LiveExprIn H) Δ kE v

/-- Scoped semantic entry invariant (`[P0-3]`) for `whnf_cache`, `whnf_core_cache`, and
`unfold_cache`, pinned to declaration `lps` and monotonic `fvar` store `fvSt`! -/
@[expose] def SfWhnfEntryOk (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (fvSt : SfFVarStore) (H : LkHeapMap) (k v : BitVec 64) : Prop :=
  ∃ kE vE, LiveExprIn H k kE ∧ LiveExprIn H v vE ∧
    ∀ Δ e' A, SfCtxCompat env lkenv lps fvSt Δ → TrExprS env lkenv lps Δ kE e' →
      env.HasType lps.length Δ.toVCtx e' A →
      ∃ r', TrExprS env lkenv lps Δ vE r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A

/-- Scoped symmetric semantic entry invariant (`[P0-3]`) for `def_eq_cache`, pinned to declaration
`lps` and monotonic `fvar` store `fvSt`! -/
@[expose] def SfDefEqEntryOk (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (fvSt : SfFVarStore) (H : LkHeapMap) (a b : BitVec 64) : Prop :=
  ∃ aE bE, LiveExprIn H a aE ∧ LiveExprIn H b bE ∧
    ∀ Δ a' b' A, SfCtxCompat env lkenv lps fvSt Δ →
      ((TrExprS env lkenv lps Δ aE a' ∧ TrExprS env lkenv lps Δ bE b') ∨
       (TrExprS env lkenv lps Δ aE b' ∧ TrExprS env lkenv lps Δ bE a')) →
      env.HasType lps.length Δ.toVCtx a' A → env.IsDefEq lps.length Δ.toVCtx a' b' A

/-- Memory-safety entry invariant for `failure_cache` (`st+184`). -/
@[expose] def SfFailEntryOk (H : LkHeapMap) (a b : BitVec 64) : Prop :=
  (∃ aE, LiveExprIn H a aE) ∧ (∃ bE, LiveExprIn H b bE)

@[expose] def SfMapSemOk (P : BitVec 64 → BitVec 64 → Prop)
    (es : List LkExprMapEntryVal) : Prop :=
  ∀ e ∈ es, e.state ≠ 0#32 → P e.key e.val

@[expose] def SfPsetSemOk (P : BitVec 64 → BitVec 64 → Prop)
    (es : List LkExprPairEntryVal) : Prop :=
  ∀ e ∈ es, e.state ≠ 0#64 → P e.a e.b

/-- Enumerated `LkExprMap` slots in `LkTcState` (`st + 40/64/88/112/136`). -/
inductive SfCacheSlot where
  | infer | inferOnly | whnf | whnfCore | unfold

@[expose] def SfCacheSlot.addr (st : BitVec 64) : SfCacheSlot → BitVec 64
  | .infer => st + 40#64 | .inferOnly => st + 64#64 | .whnf => st + 88#64
  | .whnfCore => st + 112#64 | .unfold => st + 136#64

@[expose] def SfCacheSlot.entryOk (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (fvSt : SfFVarStore) (H : LkHeapMap) : SfCacheSlot → BitVec 64 → BitVec 64 → Prop
  | .infer => SfInferEntryOk env lkenv lps fvSt H false
  | .inferOnly => SfInferEntryOk env lkenv lps fvSt H true
  | .whnf | .whnfCore | .unfold => SfWhnfEntryOk env lkenv lps fvSt H

/-- Enumerated `LkExprPairSet` slots in `LkTcState` (`st + 160/184`). -/
inductive SfPsetSlot where
  | defEq | fail

@[expose] def SfPsetSlot.addr (st : BitVec 64) : SfPsetSlot → BitVec 64
  | .defEq => st + 160#64 | .fail => st + 184#64

@[expose] def SfPsetSlot.entryOk (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (fvSt : SfFVarStore) (H : LkHeapMap) : SfPsetSlot → BitVec 64 → BitVec 64 → Prop
  | .defEq => SfDefEqEntryOk env lkenv lps fvSt H
  | .fail => SfFailEntryOk H

/-- All `7` cache hash tables stored inside `LkTcState` (`st + 40..184`). -/
structure SfTcCaches where
  mInfer : SfMapState
  mInferOnly : SfMapState
  mWhnf : SfMapState
  mWhnfCore : SfMapState
  mUnfold : SfMapState
  pDefEq : SfPsetState
  pFail : SfPsetState

@[expose] def SfTcCaches.Wf (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (fvSt : SfFVarStore) (H : LkHeapMap) (cs : SfTcCaches) : Prop :=
  cs.mInfer.Wf ∧ SfMapSemOk (SfInferEntryOk env lkenv lps fvSt H false) cs.mInfer.es ∧
  cs.mInferOnly.Wf ∧ SfMapSemOk (SfInferEntryOk env lkenv lps fvSt H true) cs.mInferOnly.es ∧
  cs.mWhnf.Wf ∧ SfMapSemOk (SfWhnfEntryOk env lkenv lps fvSt H) cs.mWhnf.es ∧
  cs.mWhnfCore.Wf ∧ SfMapSemOk (SfWhnfEntryOk env lkenv lps fvSt H) cs.mWhnfCore.es ∧
  cs.mUnfold.Wf ∧ SfMapSemOk (SfWhnfEntryOk env lkenv lps fvSt H) cs.mUnfold.es ∧
  cs.pDefEq.Wf ∧ SfPsetSemOk (SfDefEqEntryOk env lkenv lps fvSt H) cs.pDefEq.es ∧
  cs.pFail.Wf ∧ SfPsetSemOk (SfFailEntryOk H) cs.pFail.es

/-- All `6` semantic caches are empty (valid across a declaration-level `lparams` switch). -/
@[expose] def SfTcCaches.semEmpty (cs : SfTcCaches) : Prop :=
  (∀ e ∈ cs.mInfer.es, e.state = 0#32) ∧
  (∀ e ∈ cs.mInferOnly.es, e.state = 0#32) ∧
  (∀ e ∈ cs.mWhnf.es, e.state = 0#32) ∧
  (∀ e ∈ cs.mWhnfCore.es, e.state = 0#32) ∧
  (∀ e ∈ cs.mUnfold.es, e.state = 0#32) ∧
  (∀ e ∈ cs.pDefEq.es, e.state = 0#64)

/-- All `7` caches have unallocated (`0#64`) backing arrays (so `cs.bufLive = AllocMap.empty`). -/
@[expose] def SfTcCaches.noBufs (cs : SfTcCaches) : Prop :=
  cs.mInfer.entries = 0#64 ∧ cs.mInferOnly.entries = 0#64 ∧ cs.mWhnf.entries = 0#64 ∧
  cs.mWhnfCore.entries = 0#64 ∧ cs.mUnfold.entries = 0#64 ∧ cs.pDefEq.entries = 0#64 ∧
  cs.pFail.entries = 0#64

@[expose] def SfTcCaches.mem (st : BitVec 64) (cs : SfTcCaches) : Mem 64 → Prop :=
  cs.mInfer.mem (st + 40#64) ⋆ cs.mInferOnly.mem (st + 64#64) ⋆
  cs.mWhnf.mem (st + 88#64) ⋆ cs.mWhnfCore.mem (st + 112#64) ⋆
  cs.mUnfold.mem (st + 136#64) ⋆ cs.pDefEq.mem (st + 160#64) ⋆ cs.pFail.mem (st + 184#64)

@[expose] def SfTcCaches.roots (cs : SfTcCaches) (p : BitVec 64) : Prop :=
  (∃ e ∈ cs.mInfer.es, e.state ≠ 0#32 ∧ (p = e.key ∨ p = e.val)) ∨
  (∃ e ∈ cs.mInferOnly.es, e.state ≠ 0#32 ∧ (p = e.key ∨ p = e.val)) ∨
  (∃ e ∈ cs.mWhnf.es, e.state ≠ 0#32 ∧ (p = e.key ∨ p = e.val)) ∨
  (∃ e ∈ cs.mWhnfCore.es, e.state ≠ 0#32 ∧ (p = e.key ∨ p = e.val)) ∨
  (∃ e ∈ cs.mUnfold.es, e.state ≠ 0#32 ∧ (p = e.key ∨ p = e.val)) ∨
  (∃ e ∈ cs.pDefEq.es, e.state ≠ 0#64 ∧ (p = e.a ∨ p = e.b)) ∨
  (∃ e ∈ cs.pFail.es, e.state ≠ 0#64 ∧ (p = e.a ∨ p = e.b))

@[expose] def SfTcCaches.bufLive (cs : SfTcCaches) : AllocMap :=
  let ins (m : AllocMap) (b : BitVec 64) (c : Nat) : AllocMap :=
    if b = 0#64 then m else AllocMap.insert m b c
  ins (ins (ins (ins (ins (ins (ins AllocMap.empty
    cs.mInfer.entries cs.mInfer.allocCap)
    cs.mInferOnly.entries cs.mInferOnly.allocCap)
    cs.mWhnf.entries cs.mWhnf.allocCap)
    cs.mWhnfCore.entries cs.mWhnfCore.allocCap)
    cs.mUnfold.entries cs.mUnfold.allocCap)
    cs.pDefEq.entries cs.pDefEq.allocCap)
    cs.pFail.entries cs.pFail.allocCap

theorem sfTcCaches_bufLive_of_noBufs {cs : SfTcCaches} (h : cs.noBufs) :
    cs.bufLive = AllocMap.empty := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  unfold SfTcCaches.bufLive
  simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

private theorem lkExprMapBufFoot_mem_base {ms : SfMapState} (hwf : ms.Wf) (hne : ms.entries ≠ 0#64)
    {m : Mem 64} (hm : lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap m) :
    ms.entries ∈ m := by
  unfold lkExprMapBufFoot at hm; rw [ite_eq_right hne] at hm
  have hcap0 : ms.cap ≠ 0#64 := fun h => hne (hwf.2.1.mpr h)
  have hpos : 0 < ms.es.length := by
    rw [(hwf.2.2.2 hne).1]; exact Nat.pos_of_ne_zero fun h => hcap0 (BitVec.eq_of_toNat_eq h)
  cases hes : ms.es with
  | nil => rw [hes] at hpos; simp at hpos
  | cons hd tl =>
    rw [hes] at hm; unfold lkExprMapEntriesMem at hm
    exact sep_mem_of_left hm fun _ h1 =>
      sep_mem_of_left h1 fun _ h2 => by
        unfold LkExprMapEntryVal.atPtr at h2
        exact sep_mem_of_left h2 fun _ h3 => sep_mem_of_left h3 fun _ h4 =>
          sep_mem_of_left h4 fun _ => cell64_mem_base

private theorem lkExprPsetBufFoot_mem_base {ps : SfPsetState} (hwf : ps.Wf)
    (hne : ps.entries ≠ 0#64)
    {m : Mem 64} (hm : lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap m) :
    ps.entries ∈ m := by
  unfold lkExprPsetBufFoot at hm; rw [ite_eq_right hne] at hm
  have hcap0 : ps.cap ≠ 0#64 := fun h => hne (hwf.2.1.mpr h)
  have hpos : 0 < ps.es.length := by
    rw [(hwf.2.2.2 hne).1]; exact Nat.pos_of_ne_zero fun h => hcap0 (BitVec.eq_of_toNat_eq h)
  cases hes : ps.es with
  | nil => rw [hes] at hpos; simp at hpos
  | cons hd tl =>
    rw [hes] at hm; unfold lkExprPsetEntriesMem at hm
    exact sep_mem_of_left hm fun _ h1 =>
      sep_mem_of_left h1 fun _ h2 => by
        unfold LkExprPairEntryVal.atPtr at h2
        exact sep_mem_of_left h2 fun _ h3 => sep_mem_of_left h3 fun _ h4 =>
          sep_mem_of_left h4 fun _ h5 => sep_mem_of_left h5 fun _ => cell64_mem_base

private theorem lkExtFramed_cond_insert {ext : AllocMap} {b : BitVec 64} {c : Nat}
    {P F : Mem 64 → Prop} (hP : b ≠ 0#64 → ∀ mP, P mP → b ∈ mP) (hF : LkExtFramed ext F) :
    LkExtFramed (if b = 0#64 then ext else AllocMap.insert ext b c) (P ⋆ F) := by
  by_cases hb : b = 0#64
  · rw [ite_eq_left hb]; exact lkExtFramed_sep_right hF
  · rw [ite_eq_right hb]; exact lkExtFramed_insert (hP hb) hF

/-- Every live cache buffer recorded in `cs.bufLive` lies inside `cs.mem st`, giving automatic
`LkExtFramed cs.bufLive (cs.mem st ⋆ F)` for ALL `LkTwoZoneExtInv` / `lk_dec_ext_core_wp` calls! -/
theorem sfTcCaches_extFramed {env lkenv lps fvSt H st} {cs : SfTcCaches}
    (hwf : cs.Wf env lkenv lps fvSt H) : LkExtFramed cs.bufLive (cs.mem st) := by
  rcases hwf with ⟨w1, _, w2, _, w3, _, w4, _, w5, _, w6, _, w7, _⟩
  have hM : ∀ (ms : SfMapState) (a : BitVec 64), ms.Wf → ms.entries ≠ 0#64 →
      ∀ m, ms.mem a m → ms.entries ∈ m := fun ms a hw hne _ hm =>
    sep_mem_of_left (by unfold SfMapState.mem at hm; fperm hm :
      (lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆
       lkExprMapHdrMem a ms.entries ms.cap ms.len) _)
      (fun _ => lkExprMapBufFoot_mem_base hw hne)
  have hP : ∀ (ps : SfPsetState) (a : BitVec 64), ps.Wf → ps.entries ≠ 0#64 →
      ∀ m, ps.mem a m → ps.entries ∈ m := fun ps a hw hne _ hm =>
    sep_mem_of_left (by unfold SfPsetState.mem at hm; fperm hm :
      (lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆
       lkExprPsetHdrMem a ps.entries ps.cap ps.len) _)
      (fun _ => lkExprPsetBufFoot_mem_base hw hne)
  have h0 : LkExtFramed AllocMap.empty emp := lkExtFramed_empty emp
  have h1 := lkExtFramed_cond_insert (c := cs.mInfer.allocCap) (hM _ (st + 40#64) w1) h0
  have h2 := lkExtFramed_cond_insert (c := cs.mInferOnly.allocCap) (hM _ (st + 64#64) w2) h1
  have h3 := lkExtFramed_cond_insert (c := cs.mWhnf.allocCap) (hM _ (st + 88#64) w3) h2
  have h4 := lkExtFramed_cond_insert (c := cs.mWhnfCore.allocCap) (hM _ (st + 112#64) w4) h3
  have h5 := lkExtFramed_cond_insert (c := cs.mUnfold.allocCap) (hM _ (st + 136#64) w5) h4
  have h6 := lkExtFramed_cond_insert (c := cs.pDefEq.allocCap) (hP _ (st + 160#64) w6) h5
  have h7 := lkExtFramed_cond_insert (c := cs.pFail.allocCap) (hP _ (st + 184#64) w7) h6
  intro q c hqc m hm
  have hm' : (cs.pFail.mem (st + 184#64) ⋆ (cs.pDefEq.mem (st + 160#64) ⋆
      (cs.mUnfold.mem (st + 136#64) ⋆ (cs.mWhnfCore.mem (st + 112#64) ⋆
       (cs.mWhnf.mem (st + 88#64) ⋆ (cs.mInferOnly.mem (st + 64#64) ⋆
        (cs.mInfer.mem (st + 40#64) ⋆ emp))))))) m := by
    unfold SfTcCaches.mem at hm; rw [sep_emp]; fperm hm
  exact h7 q c hqc m hm'

/-! ## 3. Positive Non-Vacuity Witnesses for `[P0-3]` Scoped Cache Invariants -/

/-- Positive witness 1 (`[P0-3]`): polymorphic `Sort (param u)` with `lps = [u]` satisfies
`SfInferEntryOk` non-vacuously (impossible under Round-1's over-quantified `∀ lps`). -/
theorem sfInferEntryOk_polySort_witness {env : SpecVEnv} {lkenv : LkEnv} {u : LkName}
    {fvSt : SfFVarStore} {H : LkHeapMap} {io : Bool} {k v : BitVec 64}
    (hk : LiveExprIn H k (.sort (.param u)))
    (hv : LiveExprIn H v (.sort (.succ (.param u)))) :
    SfInferEntryOk env lkenv [u] fvSt H io k v := by
  refine ⟨.sort (.param u), .sort (.succ (.param u)), hk, hv, fun Δ hcompat _ _ => ?_⟩
  have hlu : lkLevelToVLevel [u] (.param u) = some (.param 0) := by
    unfold lkLevelToVLevel lkLookupParamIdx; simp
  have hluS : lkLevelToVLevel [u] (.succ (.param u)) = some (.succ (.param 0)) := by
    unfold lkLevelToVLevel; rw [show lkLevelToVLevel [u] (.param u) = some (.param 0) from hlu]; rfl
  have hwfU : (VLevel.param 0).WF [u].length := by simp [VLevel.WF]
  have hwfUS : (VLevel.succ (.param 0)).WF [u].length := by simp [VLevel.WF]
  exact ⟨.sort (.succ (.param u)), .sort (.param 0), .sort (.succ (.param 0)),
    .succ (.succ (.param 0)), hv, .sort hlu, .sort hluS,
    .sort hwfU, .sort hwfUS⟩

/-- Positive witness 2 (`[P0-3]`): free variable `fvar x` with `fvSt x = some (.cdecl tyE)`
satisfies `SfInferEntryOk` non-vacuously across all compatible contexts `Δ`! -/
theorem sfInferEntryOk_fvar_witness {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {fvSt : SfFVarStore} {H : LkHeapMap} {io : Bool} {id : LkName} {tyE : LkExpr}
    {k v : BitVec 64} (hdecl : fvSt id = some (.cdecl tyE))
    (hk : LiveExprIn H k (.fvar id)) (hv : LiveExprIn H v tyE) :
    SfInferEntryOk env lkenv lps fvSt H io k v := by
  refine ⟨.fvar id, tyE, hk, hv, fun Δ hcompat hfv _ => ?_⟩
  unfold LkExprFVarsIn at hfv
  cases hlu : Δ.lookupFVar id with
  | none => rw [hlu] at hfv; cases hfv
  | some e' =>
    obtain ⟨ty', u, htrTy, hT, hS⟩ := hcompat.2 id (.cdecl tyE) e' hdecl hlu
    exact ⟨tyE, e', ty', u, hv, .fvar hlu, htrTy, hT, hS⟩

/-- Positive witness 3 (`[P0-3]`): `let`-bound `fvar z` with `fvSt z = some (.ldecl tyE valE)`
satisfies `SfWhnfEntryOk` non-vacuously! -/
theorem sfWhnfEntryOk_letFvar_witness {env : SpecVEnv} {lkenv : LkEnv}
    (hm : SfTcCicEnvMeta env lkenv) {lps : List LkName} {fvSt : SfFVarStore}
    {H : LkHeapMap} {id : LkName} {tyE valE : LkExpr} {k v : BitVec 64}
    (hdecl : fvSt id = some (.ldecl tyE valE))
    (hk : LiveExprIn H k (.fvar id)) (hv : LiveExprIn H v valE) :
    SfWhnfEntryOk env lkenv lps fvSt H k v := by
  refine ⟨.fvar id, valE, hk, hv, fun Δ e' A hcompat htr heT => ?_⟩
  cases htr with
  | fvar hlu =>
    obtain ⟨ty', val', _, _, htrVal, _, _, hdefeq⟩ := hcompat.2 id (.ldecl tyE valE) e' hdecl hlu
    exact ⟨val', htrVal, hm.defeq_cast hcompat.1 hdefeq heT⟩

/-- Positive witness 4 (`[P0-3]`): `let`-bound pair `(fvar z, valE)` with
`fvSt z = some (.ldecl tyE valE)` satisfies `SfDefEqEntryOk` non-vacuously! -/
theorem sfDefEqEntryOk_letFvar_witness {env : SpecVEnv} {lkenv : LkEnv}
    (hm : SfTcCicEnvMeta env lkenv) {lps : List LkName} {fvSt : SfFVarStore}
    {H : LkHeapMap} {id : LkName} {tyE valE : LkExpr} {a b : BitVec 64}
    (hdecl : fvSt id = some (.ldecl tyE valE))
    (ha : LiveExprIn H a (.fvar id)) (hb : LiveExprIn H b valE) :
    SfDefEqEntryOk env lkenv lps fvSt H a b := by
  refine ⟨.fvar id, valE, ha, hb, fun Δ a' b' A hcompat htr haT => ?_⟩
  rcases htr with ⟨htrA, htrB⟩ | ⟨htrB, htrA⟩
  · cases htrA with
    | fvar hlu =>
      obtain ⟨ty', val', _, _, htrVal, _, _, hdefeq⟩ := hcompat.2 id (.ldecl tyE valE) a' hdecl hlu
      have hdeq1 := hm.defeq_cast hcompat.1 hdefeq haT
      exact .trans hdeq1 (hm.tr_defeq hcompat.1 htrVal htrB hdeq1.refl_r)
  · cases htrB with
    | fvar hlu =>
      obtain ⟨ty', val', _, _, htrVal, _, _, hdefeq⟩ := hcompat.2 id (.ldecl tyE valE) b' hdecl hlu
      have hsym : env.IsDefEq lps.length Δ.toVCtx val' b' ty' := .symm hdefeq
      have hvalEq : env.IsDefEq lps.length Δ.toVCtx a' val' A :=
        hm.tr_defeq hcompat.1 htrA htrVal haT
      exact .trans hvalEq (hm.defeq_cast hcompat.1 hsym hvalEq.refl_r)

/-! ## 4. Unified `LkTwoZoneExtInv`-Backed `SfTcCoreInv`, `SfModeVAccelSound`, & `SfTcCicInvAt` -/

/-- Mutable scalar/pointer fields inside `LkTypeChecker` (`120` B). -/
structure SfTcDyn where
  head : BitVec 64
  numIdx : BitVec 64
  er : BitVec 32
  lpP : BitVec 64
  recD : BitVec 64
  maxRecD : BitVec 64
  fl : BitVec 64
  err : BitVec 32
  pad : BitVec 32
  d1 : BitVec 64
  d2 : BitVec 64
  dn : BitVec 64

/-- `UnivHeapDen.lkEnvLiveMem` paired with its pinned version word `envVer` at `envP + 40#64`
AND its power-of-two capacity invariant (`[P1-3]`). -/
@[expose] def lkEnvLiveMemVer (H : LkHeapMap) (envP envVer : BitVec 64) (lkenv : LkEnv)
    (m : Mem 64) : Prop :=
  lkEnvLiveMem H envP lkenv m ∧ UpCell64 m (envP + 40#64) envVer ∧
  ∀ cap Rc, (cell64 (envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
    (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59

/-- Unified `LkTwoZoneExtInv`-backed core invariant (`[P0-5]`) inside Mode-V hooks (`[P0-2]`),
extending `cs.bufLive` with the freshly allocated `LkWhnfCtx` buffer `(raw, capRaw)`
(`cs.bufLive raw = none`, guaranteeing `live raw = some capRaw` in `MultiHeapInv`). -/
@[expose] def SfTcCoreInv (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (fvSt : SfFVarStore) (H : LkHeapMap) (Δ : VLCtx) (lps : List LkName) (k : Nat)
    (raw : BitVec 64) (capRaw : Nat) (F : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches),
    cs.bufLive raw = none ∧
    LkHeapTcWf cfg.M H ∧ (∀ p o, H p = some o → LkObjCsSzWf o) ∧
    cs.Wf env lkenv lps fvSt H ∧ dyn.fl.toNat ≤ k ∧
    SfCtxCompat env lkenv lps fvSt Δ ∧
    VLCtx.WF env lps.length Δ.entries ∧ VLCtx.FVarsNodup Δ.entries ∧
    LiveVLCtxChainWf env lkenv lps H dyn.head Δ.entries ∧ LiveLpsIn H dyn.lpP lps ∧
    (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (AllocMap.insert cs.bufLive raw capRaw) ⋆
     lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
       dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
     cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
     region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
     cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
     lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ F) m

/-- Valid C0 object pointer in `H` (or null / tagged scalar, where `lk_inc` is a no-op). -/
@[expose] def LiveObjPtrOrNull (H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ o, H p = some o

/-- Closed root set of a `SfTcCicInvAt` state (optionally augmented with extra live roots `E`). -/
@[expose] def SfTcRootSet (lkenv : LkEnv) (H : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
    (E : BitVec 64 → Prop := fun _ => False) : BitVec 64 → Prop :=
  HeapReach H (fun p =>
    p = dyn.head ∨ p = dyn.lpP ∨ cs.roots p ∨ E p ∨
    (∃ nm, LiveNameIn H p nm ∧ lkenv.find? nm ≠ none) ∨
    (∃ ci nm, LiveCInfoIn H p ci ∧ lkenv.find? nm = some ci))

/-- Live Mode-V (`hooks ≠ 0`) CIC soundness contract (`[P0-2]`, `[P0-4]`, `[R2-P0-1]`):
- Explicitly carries `AllocMap.insert cs.bufLive raw capRaw` inside `LkTwoZoneExtInv`, guaranteeing
  `live raw = some capRaw` in the precondition (`[P0-2]`)!
- Explicitly guards `cb ≠ 0#64 ∧ wpMode ≠ 0#32 ∧ inHook = 0#32` (matching `LiveAccelWp`)!
- Guarantees owned-return `LkDecOomSafeOnExt` safety for its returned pointer `r ≠ 0#64` scoped
  strictly to pre-call heap roots `E ⊆ dom(H)` (`SfTcRootSet lkenv H' dyn' cs' E`), so freshly
  allocated `rc = 1#32` objects `r ∉ dom(H)` satisfy it cleanly (`[R2-P0-1]`)! -/
@[expose] def SfModeVAccelSound (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) : Prop :=
  ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (Δ : VLCtx) (lps : List LkName) (k : Nat)
    (raw e : BitVec 64) (eE : LkExpr) (e' A : VExpr) (cb cbCtx : BitVec 64)
    (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
    (R : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
    LiveExprIn H e eE → TrExprS env lkenv lps Δ eE e' → env.HasType lps.length Δ.toVCtx e' A →
    cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
    raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
    SfTcCoreInv cfg env lkenv fvSt H Δ lps k raw capRaw
      (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
         0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ region (raw + 96#64) (capRaw - 96) ⋆ R) m2 →
    (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
      (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
      (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
      H ⊆_heap H' → fuelN.toNat ≤ k →
      (werr ≠ 0#32 → r = 0#64) →
      (werr = 0#32 → r ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      (∃ (dyn' : SfTcDyn) (cs' : SfTcCaches),
        cs'.bufLive raw = none ∧
        LkHeapTcWf cfg.M H' ∧ (∀ p o, H' p = some o → LkObjCsSzWf o) ∧
        cs'.Wf env lkenv lps fvSt H' ∧
        VLCtx.WF env lps.length Δ.entries ∧ VLCtx.FVarsNodup Δ.entries ∧
        LiveVLCtxChainWf env lkenv lps H' dyn'.head Δ.entries ∧ LiveLpsIn H' dyn'.lpP lps ∧
        (werr = 0#32 → r ≠ 0#64 →
          ∀ E : BitVec 64 → Prop, (∀ p, E p → ∃ o, H p = some o) →
            LkDecOomSafeOnExt cfg.M H' (SfTcRootSet lkenv H' dyn' cs' E) r) ∧
        (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (AllocMap.insert cs'.bufLive raw capRaw) ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn'.head dyn'.numIdx cfg.pool cfg.defSafety dyn'.er
           dyn'.lpP dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn
           cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
         cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs'.mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         lkEnvLiveMemVer H' cfg.envP cfg.envVer lkenv ⋆
         lkAccelHooksMem cfg.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
           cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ R) m3) → Q (r, ()) m3) →
    lkCpp0TryReduceAccelGatedSpec Ψ (cfg.rt, raw, cfg.hooks, e, 1#32, ()) m2 Q
      (fun _ _ _ _ => False)

/-- Unified hooks footprint supporting BOTH Plain (`hooks = 0#64`) AND Live Mode-V (`hooks ≠ 0`). -/
@[expose] def SfHooksMem (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) (m : Mem 64) : Prop :=
  (cfg.hooks = 0#64 ∧ emp m) ∨
  (cfg.hooks ≠ 0#64 ∧ ∃ cb cbCtx inHook wpMode hits misses rej,
    lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m ∧
    SfModeVAccelSound cfg env lkenv Ψ)

/-- Concrete unified `LkTwoZoneExtInv`-backed `SingleFile` TypeChecker CIC invariant at explicit
heap `H` and monotonic `fvar` store `fvSt` (`[P0-3]`, `[P0-5]`). -/
@[expose] def SfTcCicInvAt (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) (fvSt : SfFVarStore) (H : LkHeapMap) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  ∃ (R : Mem 64 → Prop) (dyn : SfTcDyn) (cs : SfTcCaches),
    LkHeapTcWf cfg.M H ∧ (∀ p o, H p = some o → LkObjCsSzWf o) ∧
    cs.Wf env lkenv lps fvSt H ∧ dyn.fl.toNat ≤ k ∧
    SfCtxCompat env lkenv lps fvSt Δ ∧
    VLCtx.WF env lps.length Δ.entries ∧ VLCtx.FVarsNodup Δ.entries ∧
    LiveVLCtxChainWf env lkenv lps H dyn.head Δ.entries ∧ LiveLpsIn H dyn.lpP lps ∧
    (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
     lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
       dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
     cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
     region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
     cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
     lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R) m

/-- Existentialized `SingleFile` TypeChecker CIC invariant (`inv : VLCtx → List LkName → Nat →
Mem 64 → Prop`). -/
@[expose] def SfTcCicInv (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  ∃ fvSt H, SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m

theorem SfTcCicInvAt.to_liveHeapInv {cfg env lkenv Ψ fvSt H Δ lps k m}
    (h : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m) : LkLiveHeapInv cfg.rt H m := by
  rcases h with ⟨_, _, _, _, hcs, _, _, _, _, _, _, _, hm⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hcs

theorem SfTcCicInvAt.to_heapWf {cfg env lkenv Ψ fvSt H Δ lps k m}
    (h : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m) : LkHeapWf H := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hm⟩
  exact lkTwoZoneExt_heapWf (by fperm hm)

/-! ## 5. Monotonicity, `11` Structural Invariants (`[P1-1]`), & `SF-2a1` Bridge (`[P0-5]`) -/

theorem liveVLCtxChainWf_mono_on {S : BitVec 64 → Prop} {env : SpecVEnv} {lkenv : LkEnv}
    {lps : List LkName} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) :
    ∀ {p : BitVec 64} {es : List (Option LkName × VLocalDecl)},
      S p → LiveVLCtxChainWf env lkenv lps H p es → LiveVLCtxChainWf env lkenv lps H' p es
  | _, [], _, h => h
  | p, (_, .vlam _) :: _, hSp, ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi,
      hc, hdc, hi, hf, hu, ht, hfv, hb, htr, hr⟩ => by
    have hdp : S dp := hcl p dp hSp (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hnp : S np := hcl p np hSp (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have ch : ∀ q ∈ [idxp, fidp, unp, typ], S q := fun q hq =>
      hcl dp q hdp (Or.inl ⟨0, [idxp, fidp, unp, typ], _, hdc, hq⟩)
    exact ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi,
      lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hSp hc,
      lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hdp hdc,
      liveNatIn_mono_on hm (ch _ (by simp)) hi, liveNameIn_mono_on hm hcl (ch _ (by simp)) hf,
      liveNameIn_mono_on hm hcl (ch _ (by simp)) hu, liveExprIn_mono_on hm hcl (ch _ (by simp)) ht,
      hfv, hb, htr, liveVLCtxChainWf_mono_on hm hcl hnp hr⟩
  | p, (_, .vlet _ _) :: _, hSp, ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE,
      hc, hdc, hi, hf, hu, ht, hv, hfv, hb1, hb2, htrt, htrv, hr⟩ => by
    have hdp : S dp := hcl p dp hSp (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hnp : S np := hcl p np hSp (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have ch : ∀ q ∈ [idxp, fidp, unp, typ, valp], S q := fun q hq =>
      hcl dp q hdp (Or.inl ⟨1, [idxp, fidp, unp, typ, valp], _, hdc, hq⟩)
    exact ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE,
      lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hSp hc,
      lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hdp hdc,
      liveNatIn_mono_on hm (ch _ (by simp)) hi, liveNameIn_mono_on hm hcl (ch _ (by simp)) hf,
      liveNameIn_mono_on hm hcl (ch _ (by simp)) hu, liveExprIn_mono_on hm hcl (ch _ (by simp)) ht,
      liveExprIn_mono_on hm hcl (ch _ (by simp)) hv, hfv, hb1, hb2, htrt, htrv,
      liveVLCtxChainWf_mono_on hm hcl hnp hr⟩

theorem sfInferEntryOk_mono_on {S : BitVec 64 → Prop} {env lkenv lps fvSt H H' io k v}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hSk : S k) (hSv : S v)
    (h : SfInferEntryOk env lkenv lps fvSt H io k v) :
    SfInferEntryOk env lkenv lps fvSt H' io k v := by
  rcases h with ⟨kE, vE, hk, hv, hpost⟩
  refine ⟨kE, vE, liveExprIn_mono_on hm hcl hSk hk, liveExprIn_mono_on hm hcl hSv hv,
    fun Δ hcompat hfv hpre => ?_⟩
  obtain ⟨rE, e', r', u, hr, htrE, htrR, hT, hS⟩ := hpost Δ hcompat hfv hpre
  exact ⟨rE, e', r', u, liveExprIn_mono_on hm hcl hSv hr, htrE, htrR, hT, hS⟩

theorem sfWhnfEntryOk_mono_on {S : BitVec 64 → Prop} {env lkenv lps fvSt H H' k v}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hSk : S k) (hSv : S v)
    (h : SfWhnfEntryOk env lkenv lps fvSt H k v) :
    SfWhnfEntryOk env lkenv lps fvSt H' k v := by
  rcases h with ⟨kE, vE, hk, hv, hpost⟩
  exact ⟨kE, vE, liveExprIn_mono_on hm hcl hSk hk, liveExprIn_mono_on hm hcl hSv hv, hpost⟩

theorem sfDefEqEntryOk_mono_on {S : BitVec 64 → Prop} {env lkenv lps fvSt H H' a b}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hSa : S a) (hSb : S b)
    (h : SfDefEqEntryOk env lkenv lps fvSt H a b) :
    SfDefEqEntryOk env lkenv lps fvSt H' a b := by
  rcases h with ⟨aE, bE, ha, hb, hpost⟩
  exact ⟨aE, bE, liveExprIn_mono_on hm hcl hSa ha, liveExprIn_mono_on hm hcl hSb hb, hpost⟩

theorem sfFailEntryOk_mono_on {S : BitVec 64 → Prop} {H H' a b}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hSa : S a) (hSb : S b)
    (h : SfFailEntryOk H a b) : SfFailEntryOk H' a b :=
  ⟨let ⟨aE, ha⟩ := h.1; ⟨aE, liveExprIn_mono_on hm hcl hSa ha⟩,
   let ⟨bE, hb⟩ := h.2; ⟨bE, liveExprIn_mono_on hm hcl hSb hb⟩⟩

theorem sfTcCaches_wf_mono_on {S : BitVec 64 → Prop} {env lkenv lps fvSt H H'}
    {cs : SfTcCaches} (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hS : ∀ p, cs.roots p → S p) (hcs : cs.Wf env lkenv lps fvSt H) :
    cs.Wf env lkenv lps fvSt H' := by
  rcases hcs with ⟨w1, s1, w2, s2, w3, s3, w4, s4, w5, s5, w6, s6, w7, s7⟩
  exact ⟨w1,
    fun e he hs => sfInferEntryOk_mono_on hm hcl (hS _ (Or.inl ⟨e, he, hs, Or.inl rfl⟩))
      (hS _ (Or.inl ⟨e, he, hs, Or.inr rfl⟩)) (s1 e he hs),
    w2,
    fun e he hs => sfInferEntryOk_mono_on hm hcl (hS _ (Or.inr (Or.inl ⟨e, he, hs, Or.inl rfl⟩)))
      (hS _ (Or.inr (Or.inl ⟨e, he, hs, Or.inr rfl⟩))) (s2 e he hs),
    w3,
    fun e he hs => sfWhnfEntryOk_mono_on hm hcl
      (hS _ (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inl rfl⟩))))
      (hS _ (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inr rfl⟩)))) (s3 e he hs),
    w4,
    fun e he hs => sfWhnfEntryOk_mono_on hm hcl
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inl rfl⟩)))))
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inr rfl⟩))))) (s4 e he hs),
    w5,
    fun e he hs => sfWhnfEntryOk_mono_on hm hcl
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inl rfl⟩))))))
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inr rfl⟩)))))) (s5 e he hs),
    w6,
    fun e he hs => sfDefEqEntryOk_mono_on hm hcl
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inl rfl⟩)))))))
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inr rfl⟩)))))))
      (s6 e he hs),
    w7,
    fun e he hs => sfFailEntryOk_mono_on hm hcl
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, hs, Or.inl rfl⟩)))))))
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, hs, Or.inr rfl⟩)))))))
      (s7 e he hs)⟩

theorem sfTcCaches_wf_storeLe {env lkenv lps fvSt1 fvSt2 H} {cs : SfTcCaches}
    (hle : SfFVarStore.Le fvSt1 fvSt2) (hcs : cs.Wf env lkenv lps fvSt1 H) :
    cs.Wf env lkenv lps fvSt2 H := by
  rcases hcs with ⟨w1, s1, w2, s2, w3, s3, w4, s4, w5, s5, w6, s6, w7, s7⟩
  exact ⟨w1,
    fun e he hs => let ⟨kE, vE, hk, hv, hp⟩ := s1 e he hs
      ⟨kE, vE, hk, hv, fun Δ hc => hp Δ (sfCtxCompat_of_storeLe hle hc)⟩,
    w2,
    fun e he hs => let ⟨kE, vE, hk, hv, hp⟩ := s2 e he hs
      ⟨kE, vE, hk, hv, fun Δ hc => hp Δ (sfCtxCompat_of_storeLe hle hc)⟩,
    w3,
    fun e he hs => let ⟨kE, vE, hk, hv, hp⟩ := s3 e he hs
      ⟨kE, vE, hk, hv, fun Δ e' A hc => hp Δ e' A (sfCtxCompat_of_storeLe hle hc)⟩,
    w4,
    fun e he hs => let ⟨kE, vE, hk, hv, hp⟩ := s4 e he hs
      ⟨kE, vE, hk, hv, fun Δ e' A hc => hp Δ e' A (sfCtxCompat_of_storeLe hle hc)⟩,
    w5,
    fun e he hs => let ⟨kE, vE, hk, hv, hp⟩ := s5 e he hs
      ⟨kE, vE, hk, hv, fun Δ e' A hc => hp Δ e' A (sfCtxCompat_of_storeLe hle hc)⟩,
    w6,
    fun e he hs => let ⟨aE, bE, ha, hb, hp⟩ := s6 e he hs
      ⟨aE, bE, ha, hb, fun Δ a' b' A hc => hp Δ a' b' A (sfCtxCompat_of_storeLe hle hc)⟩,
    w7, s7⟩

theorem sfTcCaches_wf_rekey_lps {env lkenv lps1 lps2 fvSt1 fvSt2 H} {cs : SfTcCaches}
    (hEmp : cs.semEmpty) (hcs : cs.Wf env lkenv lps1 fvSt1 H) :
    cs.Wf env lkenv lps2 fvSt2 H := by
  rcases hcs with ⟨w1, _, w2, _, w3, _, w4, _, w5, _, w6, _, w7, s7⟩
  rcases hEmp with ⟨e1, e2, e3, e4, e5, e6⟩
  exact ⟨w1, fun e he hs => absurd (e1 e he) hs, w2, fun e he hs => absurd (e2 e he) hs,
    w3, fun e he hs => absurd (e3 e he) hs, w4, fun e he hs => absurd (e4 e he) hs,
    w5, fun e he hs => absurd (e5 e he) hs, w6, fun e he hs => absurd (e6 e he) hs, w7, s7⟩

theorem lkEnvLiveMemVer_mono_on {S : BitVec 64 → Prop} {H H' envP envVer lkenv m}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hNm : ∀ p nm, LiveNameIn H p nm → lkenv.find? nm ≠ none → S p)
    (hCi : ∀ p ci, LiveCInfoIn H p ci → (∃ nm, lkenv.find? nm = some ci) → S p)
    (h : lkEnvLiveMemVer H envP envVer lkenv m) :
    lkEnvLiveMemVer H' envP envVer lkenv m :=
  ⟨lkEnvLiveMem_mono_on hm hcl hNm hCi h.1, h.2.1, h.2.2⟩

theorem sfTcCaches_wf_mono {env lkenv lps fvSt H H'} {cs : SfTcCaches}
    (hle : H ⊆_heap H') (hcs : cs.Wf env lkenv lps fvSt H) : cs.Wf env lkenv lps fvSt H' :=
  sfTcCaches_wf_mono_on hle (heapClosed_true H) (fun _ _ => trivial) hcs

/-! ### 5A. All `11` Structural Invariants (`TcLowerCicInv` Fields 1–11, `[P1-1]`) -/

theorem sf_inv_mono {cfg env lkenv Ψ fvSt H Δ lps k1 k2 m} (hle : k1 ≤ k2)
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k1 m) :
    SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k2 m := by
  rcases hm with ⟨R, dyn, cs, h1, h2, h4, hfl, h5, h6, h7, h8, h9, hmem⟩
  exact ⟨R, dyn, cs, h1, h2, h4, Nat.le_trans hfl hle, h5, h6, h7, h8, h9, hmem⟩

theorem sf_inv_ctx_wf {cfg env lkenv Ψ fvSt H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m) : env.CtxWF lps.length Δ.toVCtx := by
  rcases hm with ⟨_, _, _, _, _, _, _, hcompat, _, _, _, _, _⟩
  exact hcompat.1

theorem sf_inv_ptrs {cfg env lkenv Ψ fvSt H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m) :
    ∃ st R1, (cell64 cfg.tc st ⋆ R1) m ∧
    ∃ rt R2, (cell64 st rt ⋆ R2) m ∧
    ∃ pool R3, (cell64 (st + 8#64) pool ⋆ R3) m ∧
    ∃ envP R4, (cell64 (st + 16#64) envP ⋆ R4) m ∧ True := by
  rcases hm with ⟨R, dyn, cs, _, _, _, _, _, _, _, _, _, hmem⟩
  unfold lkTypeCheckerMem at hmem
  exact ⟨cfg.st, _, by fperm hmem, cfg.rt, _, by fperm hmem, cfg.pool, _, by fperm hmem,
    cfg.envP, _, by fperm hmem, trivial⟩

theorem sf_inv_err {cfg env lkenv Ψ fvSt H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m) :
    ∃ err R, (cell (t := i32) (cfg.tc + 72#64) err ⋆ R) m := by
  rcases hm with ⟨R, dyn, cs, _, _, _, _, _, _, _, _, _, hmem⟩
  unfold lkTypeCheckerMem lkKernelDiagMem at hmem
  exact ⟨dyn.err, _, by fperm hmem⟩

theorem sf_inv_hooks {cfg env lkenv Ψ fvSt H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m) :
    ∃ hooks R, (cell64 (cfg.tc + 104#64) hooks ⋆ R) m := by
  rcases hm with ⟨R, dyn, cs, _, _, _, _, _, _, _, _, _, hmem⟩
  unfold lkTypeCheckerMem at hmem
  exact ⟨cfg.hooks, _, by fperm hmem⟩

theorem sf_inv_eager {cfg env lkenv Ψ fvSt H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m) :
    ∃ er R, (cell (t := i32) (cfg.tc + 36#64) er ⋆ R) m ∧
      ∀ v m', (cell (t := i32) (cfg.tc + 36#64) v ⋆ R) m' →
        SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' := by
  rcases hm with ⟨R, dyn, cs, h1, h2, h4, hfl, h5, h6, h7, h8, h9, hmem⟩
  unfold lkTypeCheckerMem at hmem
  refine ⟨dyn.er, _, by fperm hmem, fun v m' hm' =>
    ⟨R, { dyn with er := v }, cs, h1, h2, h4, hfl, h5, h6, h7, h8, h9, ?_⟩⟩
  unfold lkTypeCheckerMem; fperm hm'

/-- Footprint-scoped `inv_lparams` (`[P1-1]`): uses `LkHeapLeOn S H H2 + HeapClosed H S + S prevLp`
(NO global `H ⊆_heap H2`!), matching `SF-2a1` and supporting both same-`lps` and fresh-cache
declaration switches. -/
theorem sf_inv_lparams {cfg env lkenv Ψ fvSt H Δ lpsOld lpsNew lp k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lpsOld k m) (hlp : LiveLpsIn H lp lpsNew)
    (hCompat : SfCtxCompat env lkenv lpsNew fvSt Δ ∧ VLCtx.WF env lpsNew.length Δ.entries ∧
      (∀ head, LiveVLCtxChainWf env lkenv lpsOld H head Δ.entries →
        LiveVLCtxChainWf env lkenv lpsNew H head Δ.entries) ∧
      (lpsOld = lpsNew ∨ ∀ cs : SfTcCaches, cs.Wf env lkenv lpsOld fvSt H →
        cs.Wf env lkenv lpsNew fvSt H))
    (hBack : ∀ {S H2 head}, LkHeapLeOn S H H2 → HeapClosed H S →
      LiveVLCtxChainWf env lkenv lpsNew H2 head Δ.entries →
      LiveVLCtxChainWf env lkenv lpsOld H2 head Δ.entries)
    (hBackCache : ∀ {H2 fvSt2} {cs2 : SfTcCaches},
      cs2.Wf env lkenv lpsNew fvSt2 H2 → cs2.Wf env lkenv lpsOld fvSt2 H2)
    (hBackCtx : ∀ {fvSt2}, SfCtxCompat env lkenv lpsNew fvSt2 Δ →
      SfCtxCompat env lkenv lpsOld fvSt2 Δ) :
    ∃ prevLp R, (cell64 (cfg.tc + 40#64) prevLp ⋆ R) m ∧
      (∀ m1, (cell64 (cfg.tc + 40#64) lp ⋆ R) m1 →
        SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lpsNew k m1) ∧
      (∀ (S : BitVec 64 → Prop) H2 fvSt2 k' m2,
        LkHeapLeOn S H H2 → HeapClosed H S → S prevLp →
        SfTcCicInvAt cfg env lkenv Ψ fvSt2 H2 Δ lpsNew k' m2 →
        ∃ curLp R2, (cell64 (cfg.tc + 40#64) curLp ⋆ R2) m2 ∧
          ∀ m3, (cell64 (cfg.tc + 40#64) prevLp ⋆ R2) m3 →
            SfTcCicInvAt cfg env lkenv Ψ fvSt2 H2 Δ lpsOld k' m3) := by
  rcases hm with ⟨R, dyn, cs, htc, hcs0, hcs, hfl, _, hwfOld, hnd, hchOld, hlpOld, hmem⟩
  unfold lkTypeCheckerMem at hmem
  have hcsNew : cs.Wf env lkenv lpsNew fvSt H :=
    hCompat.2.2.2.elim (fun h => h ▸ hcs) (fun f => f cs hcs)
  refine ⟨dyn.lpP, _, by fperm hmem, fun m1 hm1 =>
    ⟨R, { dyn with lpP := lp }, cs, htc, hcs0, hcsNew, hfl, hCompat.1, hCompat.2.1, hnd,
      hCompat.2.2.1 dyn.head hchOld, hlp, by unfold lkTypeCheckerMem; fperm hm1⟩,
    fun S H2 fvSt2 k' m2 hle hcl hSp hm2 => ?_⟩
  rcases hm2 with ⟨R2, dyn2, cs2, htc2, hcs02, hcs2, hfl2, hctx2, _, hnd2, hch2, _, hmem2⟩
  unfold lkTypeCheckerMem at hmem2
  exact ⟨dyn2.lpP, _, by fperm hmem2, fun m3 hm3 =>
    ⟨R2, { dyn2 with lpP := dyn.lpP }, cs2, htc2, hcs02, hBackCache hcs2, hfl2,
      hBackCtx hctx2, hwfOld, hnd2, hBack hle hcl hch2, liveLpsIn_mono_on hle hcl hSp hlpOld,
      by unfold lkTypeCheckerMem; fperm hm3⟩⟩

theorem sf_inv_fuel {cfg env lkenv Ψ fvSt H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m) :
    ∃ fl R, (cell64 (cfg.tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (cfg.tc + 64#64) (fl - 1#64) ⋆ R) m' →
        SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps (fl.toNat - 1) m') := by
  rcases hm with ⟨R, dyn, cs, h1, h2, h4, hfl, h5, h6, h7, h8, h9, hmem⟩
  unfold lkTypeCheckerMem at hmem
  refine ⟨dyn.fl, _, by fperm hmem, hfl, fun hne m' hm' => ?_⟩
  have hpos : 0 < dyn.fl.toNat := Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hsub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact ⟨R, { dyn with fl := dyn.fl - 1#64 }, cs, h1, h2, h4, by dsimp only; omega,
    h5, h6, h7, h8, h9, by unfold lkTypeCheckerMem; fperm hm'⟩

theorem sf_inv_rec {cfg env lkenv Ψ fvSt H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m) :
    ∃ rd maxRd fl R,
      (cell64 (cfg.tc + 48#64) rd ⋆ cell64 (cfg.tc + 56#64) maxRd ⋆
       cell64 (cfg.tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (rd.ult maxRd = true → fl ≠ 0#64 →
        ∀ m1, (cell64 (cfg.tc + 48#64) (rd + 1#64) ⋆ cell64 (cfg.tc + 56#64) maxRd ⋆
               cell64 (cfg.tc + 64#64) (fl - 1#64) ⋆ R) m1 →
          SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps (fl.toNat - 1) m1) := by
  rcases hm with ⟨R, dyn, cs, h1, h2, h4, hfl, h5, h6, h7, h8, h9, hmem⟩
  unfold lkTypeCheckerMem at hmem
  refine ⟨dyn.recD, dyn.maxRecD, dyn.fl, _, by fperm hmem, hfl, fun _ hne m1 hm1 => ?_⟩
  have hpos : 0 < dyn.fl.toNat := Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hsub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact ⟨R, { dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 }, cs, h1, h2, h4,
    by dsimp only; omega, h5, h6, h7, h8, h9, by unfold lkTypeCheckerMem; fperm hm1⟩

theorem sf_inv_rec_exit {cfg env lkenv Ψ fvSt H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m) :
    ∃ rd R, (cell64 (cfg.tc + 48#64) rd ⋆ R) m ∧
      ∀ m', (cell64 (cfg.tc + 48#64) (rd - 1#64) ⋆ R) m' →
        SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' := by
  rcases hm with ⟨R, dyn, cs, h1, h2, h4, hfl, h5, h6, h7, h8, h9, hmem⟩
  unfold lkTypeCheckerMem at hmem
  exact ⟨dyn.recD, _, by fperm hmem, fun m' hm' =>
    ⟨R, { dyn with recD := dyn.recD - 1#64 }, cs, h1, h2, h4, hfl, h5, h6, h7, h8, h9,
      by unfold lkTypeCheckerMem; fperm hm'⟩⟩

/-- Footprint-scoped `inv_lctx_save` (`[P1-1]`): uses `LkHeapLeOn S H H' + HeapClosed H S + S sh`
(matching `SF-2a1`'s `UnivTcCicRuntimeWp.lean:1708-1718`) AND preserves monotonic `fvSt` growth
(`SfCtxCompat` stays valid on outer `Δ` even as `fvSt` grows inside binders!). -/
theorem sf_inv_lctx_save {cfg env lkenv Ψ fvSt H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m) :
    ∃ sh sn R, (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R) m ∧
      ∀ (S : BitVec 64 → Prop) H' fvSt' Δ' k' m',
        LkHeapLeOn S H H' → HeapClosed H S → S sh →
        SfCtxCompat env lkenv lps fvSt' Δ →
        SfTcCicInvAt cfg env lkenv Ψ fvSt' H' Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (cfg.tc + 8#64) cur ⋆ cell64 (cfg.tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R') m'' →
            SfTcCicInvAt cfg env lkenv Ψ fvSt' H' Δ lps k' m'' := by
  rcases hm with ⟨R, dyn, cs, _, _, _, _, _, hwf, hnd, hch, _, hmem⟩
  unfold lkTypeCheckerMem lkLocalCtxMem at hmem
  rw [show cfg.tc + 8#64 + 8#64 = cfg.tc + 16#64 by rw [BitVec.add_assoc]; rfl] at hmem
  refine ⟨dyn.head, dyn.numIdx, _, by fperm hmem, fun S H' fvSt' Δ' k' m' hle hcl hSsh hctx' hm' =>
    ?_⟩
  rcases hm' with ⟨R', dyn', cs', htc', hcs0', hcs', hfl', _, _, _, _, hlp', hmem'⟩
  unfold lkTypeCheckerMem lkLocalCtxMem at hmem'
  rw [show cfg.tc + 8#64 + 8#64 = cfg.tc + 16#64 by rw [BitVec.add_assoc]; rfl] at hmem'
  refine ⟨dyn'.head, dyn'.numIdx, _, by fperm hmem', fun m'' hm'' =>
    ⟨R', { dyn' with head := dyn.head, numIdx := dyn.numIdx }, cs', htc', hcs0', hcs',
      hfl', hctx', hwf, hnd, liveVLCtxChainWf_mono_on hle hcl hSsh hch, hlp', ?_⟩⟩
  unfold lkTypeCheckerMem lkLocalCtxMem
  rw [show cfg.tc + 8#64 + 8#64 = cfg.tc + 16#64 by rw [BitVec.add_assoc]; rfl]; fperm hm''

/-! ### 5B. Direct `SF-2a1` Unification (`[P0-5]`: `LkUnivTcCfg` + `lkUnivTcZoneInv`) -/

theorem lkTypeCheckerMem_eq_lkTcFieldsMem (tc st sh sn pool : BitVec 64)
    (defSafety er : BitVec 32) (lp rd maxRd fl : BitVec 64)
    (err pad : BitVec 32) (d1 d2 dn hooks natMax : BitVec 64) :
    lkTypeCheckerMem tc st sh sn pool defSafety er lp rd maxRd fl err pad d1 d2 dn hooks natMax =
    lkTcFieldsMem tc st sh sn pool defSafety er lp rd maxRd fl err pad d1 d2 dn hooks natMax := by
  unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem lkTcFieldsMem
  have h1 : tc + 8#64 + 8#64 = tc + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : tc + 8#64 + 16#64 = tc + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : tc + 72#64 + 4#64 = tc + 76#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : tc + 72#64 + 8#64 = tc + 80#64 := by rw [BitVec.add_assoc]; rfl
  have h5 : tc + 72#64 + 16#64 = tc + 88#64 := by rw [BitVec.add_assoc]; rfl
  have h6 : tc + 72#64 + 24#64 = tc + 96#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, h3, h4, h5, h6]; ac_rfl

/-- Direct instantiation of `SF-2a1`'s `LkUnivTcCfg` (`UnivTcCicRuntimeWpCore`) for `SingleFile`
`SfTcConfig` with `stTail` carrying the `region (st + 24) 16`, `cs.mem st`, `envVer` tag, and
`SfHooksMem` (all cache buffers unallocated, `cs.bufLive = AllocMap.empty`, `[P0-5]`)! -/
@[expose] def sfToUnivTcCfg (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) (fvSt : SfFVarStore) (lps : List LkName) (F : Mem 64 → Prop) :
    LkUnivTcCfg where
  env := env
  lkenv := lkenv
  tc := cfg.tc
  st := cfg.st
  rt := cfg.rt
  pool := cfg.pool
  envP := cfg.envP
  M := cfg.M
  stTail := fun H m =>
    ∃ cs : SfTcCaches, cs.noBufs ∧ cs.Wf env lkenv lps fvSt H ∧
      (region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       SfHooksMem cfg env lkenv Ψ) m
  stTailCov := fun _ _ _ => True
  stTailCov_univ := fun _ _ => trivial
  stTailCov_fresh := fun _ _ _ _ _ _ => trivial
  F := F
  stTail_mono_on := fun {S H H' mTail mRest m} _ _ hle hcl _ ⟨cs, hnb, hwf, hmT⟩ => by
    have hNoRoots : ∀ p, cs.roots p → S p := fun p hp => by
      rcases hnb with ⟨b1, b2, b3, b4, b5, b6, b7⟩
      rcases hwf with ⟨w1, _, w2, _, w3, _, w4, _, w5, _, w6, _, w7, _⟩
      unfold SfTcCaches.roots at hp
      rw [w1.2.2.1 b1, w2.2.2.1 b2, w3.2.2.1 b3, w4.2.2.1 b4, w5.2.2.1 b5,
        w6.2.2.1 b6, w7.2.2.1 b7] at hp
      rcases hp with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ |
          ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
    exact ⟨cs, hnb, sfTcCaches_wf_mono_on hle hcl hNoRoots hwf, hmT⟩

/-- Exact unification bridge (`[P0-5]`): any `SfTcCicInvAt` state with unallocated caches
(`cs.noBufs`, hence `cs.bufLive = AllocMap.empty`) satisfies `SF-2a1`'s `lkUnivTcZoneInv`
under `sfToUnivTcCfg` directly (sharing the exact same `LkTwoZoneInv`, `lkTcFieldsMem`,
`lkTcStateHdrMem`, `lkEnvLiveMem`, `LiveVLCtxChainIn`, and `LiveLpsIn`)! -/
theorem sfTcCicInvAt_to_univTcZoneInv {cfg env lkenv Ψ fvSt H Δ lps k m}
    (hm : ∃ (R : Mem 64 → Prop) (dyn : SfTcDyn) (cs : SfTcCaches),
      cs.noBufs ∧ LkHeapTcWf cfg.M H ∧ (∀ p o, H p = some o → LkObjCsSzWf o) ∧
      cs.Wf env lkenv lps fvSt H ∧ dyn.fl.toNat ≤ k ∧
      SfCtxCompat env lkenv lps fvSt Δ ∧
      VLCtx.WF env lps.length Δ.entries ∧ VLCtx.FVarsNodup Δ.entries ∧
      LiveVLCtxChainWf env lkenv lps H dyn.head Δ.entries ∧ LiveLpsIn H dyn.lpP lps ∧
      (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
       lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      lkUnivTcZoneInv (sfToUnivTcCfg cfg env lkenv Ψ fvSt lps F) H Δ lps k m := by
  rcases hm with ⟨R, dyn, cs, hnb, htc, hcs0, hcs, hfl, hcompat, _, _, hch, hlp, hmem⟩
  refine ⟨R, hcompat.1, cfg.tc8Ne, htc, hcs0, dyn.head, dyn.numIdx, cfg.pool, dyn.lpP, dyn.recD,
    dyn.maxRecD, dyn.fl, dyn.d1, dyn.d2, dyn.dn, cfg.hooks, cfg.natMax, cfg.defSafety, dyn.er,
    dyn.err, dyn.pad, hfl, liveVLCtxChainWf_to_chainIn hch, hlp, ?_⟩
  rw [sfTcCaches_bufLive_of_noBufs hnb, lkTypeCheckerMem_eq_lkTcFieldsMem] at hmem
  have htz := lkTwoZoneExt_empty_to_inv (by fperm hmem :
    (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty AllocMap.empty ⋆ _) m)
  have henv := sep_mono (P' := lkEnvLiveMem H cfg.envP lkenv) (fun _ h => h.1)
    (by fperm htz : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ _) m)
  have htail : ((region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
      cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      SfHooksMem cfg env lkenv Ψ) ⋆
      (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ lkEnvLiveMem H cfg.envP lkenv ⋆
       lkTcFieldsMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ R)) m := by
    unfold lkTcStateHdrMem; fperm henv
  have hpack := sep_mono
    (P' := (sfToUnivTcCfg cfg env lkenv Ψ fvSt lps R).stTail H)
    (fun _ h => ⟨cs, hnb, hcs, h⟩) htail
  dsimp only [sfToUnivTcCfg] at hpack ⊢; fperm hpack

/-! ### 5C. Concrete Positive Non-Vacuity Witness for Mode-V `SfModeVAccelSound` (`[P0-2]`) -/

/-- Concrete zero-side-effect miss callback environment (`return 0#64`) for `[P0-2]` non-vacuity. -/
@[expose] def sfMissCodeSpecEnv : CodeSpecEnv :=
  fun _ _ bs =>
    if h : bs = [i64] then
      h ▸ (fun _ m (Q : Post [i64]) _ => Q (0#64, ()) m)
    else fun _ _ _ _ => False

/-- Concrete positive finite-memory non-vacuity witness for `[P0-2]`: for ANY `cfg` with
`cfg.hooks ≠ 0#64` and real miss callback `sfMissCodeSpecEnv`, `SfModeVAccelSound cfg env lkenv
sfMissCodeSpecEnv` holds non-vacuously (proving `SfModeVAccelSound` is genuinely inhabitable when
`hooks ≠ 0#64`, `cb ≠ 0#64`, `wpMode ≠ 0#32`, `inHook = 0#32`, and `live raw = some capRaw`)! -/
theorem sfModeVAccelSound_miss_witness (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (hHooksNe : cfg.hooks ≠ 0#64) :
    SfModeVAccelSound cfg env lkenv sfMissCodeSpecEnv := by
  intro fvSt H Δ lps k raw e eE e' A cb cbCtx inHook wpMode hits misses rej fuel0 capRaw R m2 Q
    he _ _ hcb0 hwp0 hin0 hraw0 _ hfl0 hCore hQ
  rcases hCore with ⟨dyn, cs, hrawNone, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp, hm2⟩
  have hinv : LkLiveHeapInv cfg.rt H m2 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hcs0
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide), ite_eq_right hHooksNe]
  let Frest : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (AllocMap.insert cs.bufLive raw capRaw) ⋆
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
    cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
    TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
      0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ region (raw + 96#64) (capRaw - 96) ⋆ R
  have hmH : (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Frest) m2 := by
    dsimp only [Frest]; fperm hm2
  have hRet0 : ∀ (ih' : BitVec 32) (hi' mi' rj' : BitVec 64) (m3 : Mem 64),
      (lkAccelHooksMem cfg.hooks cb cbCtx ih' wpMode hi' mi' rj' ⋆ Frest) m3 →
      Q (0#64, ()) m3 := fun ih' hi' mi' rj' m3 hm3 =>
    hQ 0#64 H cb cbCtx ih' wpMode hi' mi' rj' 0#32 0#32 1#32 1#32 cfg.envP 0#64 0#64 0#64 0#64
      0#64 0#64 fuel0 cfg.envP cfg.envVer m3 (LkHeapLe.refl H) hfl0 (fun _ => rfl)
      (fun _ h => absurd rfl h)
      ⟨dyn, cs, hrawNone, htc, hcs0, hcs, hwf, hnd, hch, hlp, fun _ h => absurd rfl h,
        by dsimp only [Frest] at hm3; fperm hm3⟩
  have hExprProps : ∀ {p : BitVec 64} {ex : LkExpr}, LiveExprIn H p ex →
      p ≠ 0#64 ∧ isTaggedScalar p = false := by
    intro p ex hex; cases ex <;>
      first
      | (rcases hex with ⟨_, hc, _⟩; exact ⟨hc.1, hc.2.1⟩)
      | (rcases hex with ⟨_, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩)
      | (rcases hex with ⟨_, _, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩)
      | (rcases hex with ⟨_, _, _, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩)
  have heP := hExprProps he
  have hnotDis : ¬ (cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32) := by
    rintro (h | h | h); exact hcb0 h; exact hwp0 h; exact h hin0
  have hnotBadE : ¬ (e = 0#64 ∨ isTaggedScalar e = true) := by
    rintro (h | h); exact heP.1 h; rw [heP.2] at h; cases h
  refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, Frest, hmH, ?_⟩
  rw [ite_eq_right hnotDis, ite_eq_right hnotBadE]
  obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv he
  refine ⟨eHdr, _, by fperm hmED, ?_⟩
  by_cases htag5 : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag5]; exact hRet0 inHook hits misses (rej + 1#64)
  · rw [ite_eq_right htag5]
    refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
    by_cases hgrE : lkDataIsGround eE.data = false
    · rw [ite_eq_left hgrE]; exact hRet0 inHook hits misses (rej + 1#64)
    · rw [ite_eq_right hgrE]
      have htag5Eq : eHdr.tag = 5#8 := Decidable.of_not_not htag5
      have hApp : ∃ fp ap f a, LkTwoZoneCtor H LkPersistMap.empty e 5 [fp, ap]
          (scalarToBytes i64 (LkExpr.app f a).data) ∧ LiveExprIn H ap a := by
        have hTagNE : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
            t ≠ 5 → LkTwoZoneCtor H LkPersistMap.empty e t objs sc → False := by
          intro t objs sc ht hc
          obtain ⟨hdr', _, htg', _, _, hmH'⟩ := liveCtor_sep hinv hc
          have hmH'c : ∃ F', (cell64 e hdr'.toWord ⋆ F') m2 := by
            have h1 := hmH'; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at h1; exact ⟨_, by fperm h1⟩
          have hmEDc : ∃ F', (cell64 e eHdr.toWord ⋆ F') m2 := by
            have h2 := hmED; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at h2; exact ⟨_, by fperm h2⟩
          obtain ⟨_, hmH'c⟩ := hmH'c; obtain ⟨_, hmEDc⟩ := hmEDc
          have hwEq : hdr'.toWord = eHdr.toWord :=
            Option.some.inj ((loadVal_cell64 hmH'c).symm.trans (loadVal_cell64 hmEDc))
          have hEq : hdr' = eHdr := by
            rw [← LeanObjHdr.fromWord_toWord hdr', hwEq, LeanObjHdr.fromWord_toWord eHdr]
          rw [hEq, htag5Eq] at htg'; exact ht htg'.symm
        cases eE with
        | app f a => rcases he with ⟨fp, ap, hc, _, ha⟩; exact ⟨fp, ap, f, a, hc, ha⟩
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
          rcases he with ⟨_, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
        | const _ _ | mdata _ _ =>
          rcases he with ⟨_, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
        | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
          rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
        | letE _ _ _ _ _ =>
          rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
      obtain ⟨fp, ap, f, a, hcApp, ha⟩ := hApp
      obtain ⟨Ra, hmAp⟩ := liveCtor_field_cell64 hinv hcApp (i := 1) (by simp)
      refine ⟨ap, Ra, hmAp, ?_⟩
      have haP := hExprProps ha
      have hnotBadA : ¬ (ap = 0#64 ∨ isTaggedScalar ap = true) := by
        rintro (h | h); exact haP.1 h; rw [haP.2] at h; cases h
      rw [ite_eq_right hnotBadA]
      obtain ⟨aHdr, RaD, hmAD⟩ := lkLiveHeapInv_extract_expr_data hinv ha
      refine ⟨aHdr, a.data, ⟨RaD, hmAD⟩, ?_⟩
      by_cases hgrA : lkDataIsGround a.data = false
      · rw [ite_eq_left hgrA]; exact hRet0 inHook hits misses (rej + 1#64)
      · rw [ite_eq_right hgrA]; intro m1 hm1
        dsimp only [sfMissCodeSpecEnv]; rw [dite_eq_left rfl]
        refine ⟨cb, cbCtx, 1#32, wpMode, hits, misses, rej, Frest, hm1, ?_⟩
        rw [ite_eq_left rfl, ite_eq_right hraw0]
        refine ⟨0#32, _, by
          dsimp only [Frest, TypeChecker.LiveAccelWp.lkWhnfCtxMem] at hm1; fperm hm1, ?_⟩
        rw [ite_eq_left rfl]; exact hRet0 0#32 hits (misses + 1#64) rej

/-- Every node in `SfTcRootSet lkenv H dyn cs E` (when `E ⊆ LiveObjPtrOrNull H`) lies in
`LiveObjPtrOrNull H` (no dangling or post-call fresh pointers). -/
theorem sfTcRootSet_liveObjPtrOrNull {M : Nat} {env : SpecVEnv} {lkenv : LkEnv}
    {lps : List LkName} {fvSt : SfFVarStore} {Δ : VLCtx} {H : LkHeapMap}
    {dyn : SfTcDyn} {cs : SfTcCaches} {E : BitVec 64 → Prop}
    (htc : LkHeapTcWf M H) (hcs : cs.Wf env lkenv lps fvSt H)
    (hch : LiveVLCtxChainWf env lkenv lps H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hE : ∀ p, E p → LiveObjPtrOrNull H p) :
    ∀ p, SfTcRootSet lkenv H dyn cs E p → LiveObjPtrOrNull H p := by
  have hExprDom : ∀ q ex, LiveExprIn H q ex → LiveObjPtrOrNull H q := by
    intro q ex hex; have go : ∀ t os sc, LkTwoZoneCtor H LkPersistMap.empty q t os sc →
        LiveObjPtrOrNull H q := fun _ _ _ ⟨_, _, h⟩ => by
      rcases h with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact Or.inr (Or.inr ⟨o, ho⟩); cases hp
    cases ex <;> first
      | (rcases hex with ⟨_, hc, _⟩; exact go _ _ _ hc)
      | (rcases hex with ⟨_, _, hc, _⟩; exact go _ _ _ hc)
      | (rcases hex with ⟨_, _, _, hc, _⟩; exact go _ _ _ hc)
      | (rcases hex with ⟨_, _, _, _, hc, _⟩; exact go _ _ _ hc)
  rcases hcs with ⟨_, hs1, _, hs2, _, hs3, _, hs4, _, hs5, _, hs6, _, hs7⟩
  intro p hp; induction hp with
  | @root p hr =>
    rcases hr with rfl | rfl | hcsR | hEp | ⟨nm, hnm, _⟩ | ⟨ci, _, hci, _⟩
    · cases hEnt : Δ.entries with
      | nil => rw [hEnt] at hch
               exact Or.inr (Or.inl (by unfold LiveVLCtxChainWf at hch; rw [hch]; decide))
      | cons hd _ =>
        rw [hEnt] at hch; rcases hd with ⟨_, d⟩; cases d with
        | vlam _ =>
          rcases hch with ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, _, h⟩, _⟩
          rcases h with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact Or.inr (Or.inr ⟨o, ho⟩); cases hp
        | vlet _ _ =>
          rcases hch with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, h⟩, _⟩
          rcases h with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact Or.inr (Or.inr ⟨o, ho⟩); cases hp
    · cases lps with
      | nil => exact Or.inr (Or.inl (by rw [hlp]; decide))
      | cons _ _ =>
        rcases hlp with ⟨_, _, ⟨_, _, h⟩, _⟩
        rcases h with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact Or.inr (Or.inr ⟨o, ho⟩); cases hp
    · have hMapDom : ∀ {slot : SfCacheSlot} {ms : SfMapState},
          SfMapSemOk (slot.entryOk env lkenv lps fvSt H) ms.es →
          (∃ e ∈ ms.es, e.state ≠ 0#32 ∧ (p = e.key ∨ p = e.val)) → LiveObjPtrOrNull H p := by
        intro slot ms hs ⟨e, he, hst, hp⟩
        have hok := hs e he hst
        cases slot <;> (rcases hok with ⟨_, _, hk, hv, _⟩; rcases hp with rfl | rfl
                        · exact hExprDom _ _ hk
                        · exact hExprDom _ _ hv)
      rcases hcsR with h | h | h | h | h | ⟨e, he, hst, hpe⟩ | ⟨e, he, hst, hpe⟩
      · exact hMapDom (slot := .infer) hs1 h
      · exact hMapDom (slot := .inferOnly) hs2 h
      · exact hMapDom (slot := .whnf) hs3 h
      · exact hMapDom (slot := .whnfCore) hs4 h
      · exact hMapDom (slot := .unfold) hs5 h
      · rcases hs6 e he hst with ⟨_, _, ha, hb, _⟩
        rcases hpe with rfl | rfl; exact hExprDom _ _ ha; exact hExprDom _ _ hb
      · rcases hs7 e he hst with ⟨⟨_, ha⟩, ⟨_, hb⟩⟩
        rcases hpe with rfl | rfl; exact hExprDom _ _ ha; exact hExprDom _ _ hb
    · exact hE _ hEp
    · cases nm with
      | anonymous => exact Or.inr (Or.inl (by rw [hnm]; decide))
      | str _ _ =>
        rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
        · exact Or.inr (Or.inr ⟨o, ho⟩)
        · cases hp
      | num _ _ =>
        rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
        · exact Or.inr (Or.inr ⟨o, ho⟩)
        · cases hp
    · cases ci <;>
        (rcases hci with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩ <;>
         first | exact Or.inr (Or.inr ⟨o, ho⟩) | cases hp)
  | @step q1 q2 _ hedge ih =>
    rcases hedge with ⟨_, objs, _, ⟨h0, hns, ⟨o, ho, _, _, hpay⟩ | ⟨_, hpr, _⟩⟩, hq⟩ |
        ⟨elems, ⟨h0, hns, ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, hpr, _⟩⟩, hq⟩
    · exact htc.2.1 q1 o ho q2 (by rw [hpay]; exact hq)
    · cases hpr
    · exact htc.2.1 q1 o ho q2 (by rw [hpay]; exact hq)
    · cases hpr

/-- Positive non-vacuity witness (`[R2-P0-1]`): a freshly allocated `rc = 1#32` object
`r ∉ dom(H)` (`Expr.bvar 0` in `H' := H.insert r eo`) satisfies BOTH the scoped
`SfModeVAccelSound` dec-safety clause (`∀ E ⊆ dom(H), LkDecOomSafeOnExt M H' (SfTcRootSet ... E) r`)
AND the scoped `SfPolyInstBridge` dec-safety clause (`∀ S, HeapClosed H' S → S ⊆ LiveObjPtrOrNull H
→ LkDecOomSafeOnExt M H' S r`)! -/
theorem sfFreshRc1_scoped_dec_witness {M : Nat} {env : SpecVEnv} {lkenv : LkEnv}
    {lps : List LkName} {fvSt : SfFVarStore} {Δ : VLCtx} {H : LkHeapMap}
    {dyn : SfTcDyn} {cs : SfTcCaches} {r : BitVec 64}
    (htc : LkHeapTcWf M H) (hcs0 : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hcs : cs.Wf env lkenv lps fvSt H)
    (hch : LiveVLCtxChainWf env lkenv lps H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hr0 : r ≠ 0#64) (hrNs : isTaggedScalar r = false) (hfresh : H r = none) :
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 1 8, cap := 24
        pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.bvar 0).data) }
    let H' := H.insert r eo
    eo.hdr.rc = 1#32 ∧ LiveExprIn H' r (.bvar 0) ∧
    (∀ S : BitVec 64 → Prop, HeapClosed H' S → (∀ p, S p → LiveObjPtrOrNull H p) →
      LkDecOomSafeOnExt M H' S r) ∧
    (∀ E : BitVec 64 → Prop, (∀ p, E p → ∃ o, H p = some o) →
      LkDecOomSafeOnExt M H' (SfTcRootSet lkenv H' dyn cs E) r) := by
  intro eo H'
  have hrc1 : eo.hdr.rc = 1#32 := rfl
  have hCtorR : LkTwoZoneCtor H' LkPersistMap.empty r 0 [1#64]
      (scalarToBytes i64 (LkExpr.bvar 0).data) :=
    ⟨hr0, hrNs, Or.inl ⟨eo, by simp [H', LkHeapMap.insert],
      by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
  have hLiveR : LiveExprIn H' r (.bvar 0) :=
    ⟨1#64, hCtorR, Or.inl (Or.inl ⟨by decide, rfl⟩), by decide⟩
  have hEr : H'.erase r = H := by
    funext q; dsimp only [H']; by_cases hq : q = r
    · subst hq; rw [lkHeapMap_erase_self, hfresh]
    · rw [lkHeapMap_erase_ne _ hq, lkHeapMap_insert_ne _ hq]
  have hOomOfNotIn : ∀ (S : BitVec 64 → Prop), ¬ S r → LkDecOomSafeOnExt M H' S r := by
    intro S hnotR
    refine Or.inr ⟨eo, 0, by simp [H', LkHeapMap.insert], by dsimp only [eo, lkMkCtorHdr]; decide,
      ?_⟩
    simp only [LkWorklistDropOomSafe, eo, LkObjPayload.children, LkDecChildrenOomPost,
      LkDecChildOomPost]
    rw [hEr, ite_eq_left (Or.inr (by decide))]
    refine ⟨trivial, trivial, fun q o hSq hq => ?_, htc, hcs0⟩
    have hqr : q ≠ r := fun h => hnotR (h ▸ hSq)
    dsimp only [H'] at hq; rw [lkHeapMap_insert_ne _ hqr] at hq
    exact ⟨o, hq, rfl, rfl, rfl, rfl⟩
  have hPolyOk : ∀ S : BitVec 64 → Prop, HeapClosed H' S → (∀ p, S p → LiveObjPtrOrNull H p) →
      LkDecOomSafeOnExt M H' S r := fun S _ hsub =>
    hOomOfNotIn S fun hSr => by
      rcases hsub r hSr with h0 | hsc | ⟨o, ho⟩
      · exact hr0 h0
      · rw [hrNs] at hsc; cases hsc
      · rw [hfresh] at ho; cases ho
  refine ⟨hrc1, hLiveR, hPolyOk, fun E hE => hOomOfNotIn _ ?_⟩
  have hNotNameR : ∀ nm, ¬ LiveNameIn H' r nm := by
    intro nm hnm; cases nm with
    | anonymous => rw [hnm] at hrNs; simp [isTaggedScalar] at hrNs
    | str _ _ =>
      rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, htg, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
        dsimp only [eo, lkMkCtorHdr] at htg; cases htg
      · cases hp
    | num _ _ =>
      rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, htg, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
        dsimp only [eo, lkMkCtorHdr] at htg; cases htg
      · cases hp
  have hNotCInfoR : ∀ ci, ¬ LiveCInfoIn H' r ci := by
    have hno1 : ∀ tag vp, ¬ LkTwoZoneCtor H' LkPersistMap.empty r tag [vp] [] := by
      intro _ _ ⟨_, _, h⟩
      rcases h with ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩
      · simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
        dsimp only [eo] at hpay; injection hpay with _ hSc
        have hlen := congrArg List.length hSc; rw [scalarToBytes_length] at hlen; cases hlen
      · cases hp
    intro ci hci; cases ci <;> (rcases hci with ⟨vp, hc, _⟩; exact hno1 _ vp hc)
  have hReachSub : ∀ p, SfTcRootSet lkenv H' dyn cs E p → LiveObjPtrOrNull H p := by
    intro p hp; induction hp with
    | @root p hr =>
      rcases hr with rfl | rfl | hcsR | hEp | ⟨nm, hnm, _⟩ | ⟨ci, _, hci, _⟩
      · exact sfTcRootSet_liveObjPtrOrNull htc hcs hch hlp (fun _ h => Or.inr (Or.inr (hE _ h)))
          _ (TwoZoneReach.root (Or.inl rfl))
      · exact sfTcRootSet_liveObjPtrOrNull htc hcs hch hlp (fun _ h => Or.inr (Or.inr (hE _ h)))
          _ (TwoZoneReach.root (Or.inr (Or.inl rfl)))
      · exact sfTcRootSet_liveObjPtrOrNull htc hcs hch hlp (fun _ h => Or.inr (Or.inr (hE _ h)))
          _ (TwoZoneReach.root (Or.inr (Or.inr (Or.inl hcsR))))
      · exact Or.inr (Or.inr (hE _ hEp))
      · by_cases hpr : p = r
        · subst hpr; exact absurd hnm (hNotNameR nm)
        · cases nm with
          | anonymous => exact Or.inr (Or.inl (by rw [hnm]; decide))
          | str _ _ =>
            rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
            · dsimp only [H'] at ho; rw [lkHeapMap_insert_ne _ hpr] at ho
              exact Or.inr (Or.inr ⟨o, ho⟩)
            · cases hp
          | num _ _ =>
            rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
            · dsimp only [H'] at ho; rw [lkHeapMap_insert_ne _ hpr] at ho
              exact Or.inr (Or.inr ⟨o, ho⟩)
            · cases hp
      · by_cases hpr : p = r
        · subst hpr; exact absurd hci (hNotCInfoR ci)
        · cases ci <;>
            (rcases hci with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩ <;>
             first
             | (dsimp only [H'] at ho; rw [lkHeapMap_insert_ne _ hpr] at ho
                exact Or.inr (Or.inr ⟨o, ho⟩))
             | cases hp)
    | @step q1 q2 _ hedge ih =>
      rcases hedge with ⟨_, objs, _, ⟨h0, hns, ⟨o, ho, _, _, hpay⟩ | ⟨_, hpr, _⟩⟩, hq⟩ |
          ⟨elems, ⟨h0, hns, ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, hpr, _⟩⟩, hq⟩
      · rcases ih with rfl | hsc | ⟨o0, ho0⟩
        · exact absurd rfl h0
        · rw [hns] at hsc; cases hsc
        · have hqr : q1 ≠ r := fun h => by rw [h, hfresh] at ho0; cases ho0
          dsimp only [H'] at ho; rw [lkHeapMap_insert_ne _ hqr, ho0] at ho
          injection ho with hEq; subst hEq; exact htc.2.1 q1 o0 ho0 q2 (by rw [hpay]; exact hq)
      · cases hpr
      · rcases ih with rfl | hsc | ⟨o0, ho0⟩
        · exact absurd rfl h0
        · rw [hns] at hsc; cases hsc
        · have hqr : q1 ≠ r := fun h => by rw [h, hfresh] at ho0; cases ho0
          dsimp only [H'] at ho; rw [lkHeapMap_insert_ne _ hqr, ho0] at ho
          injection ho with hEq; subst hEq; exact htc.2.1 q1 o0 ho0 q2 (by rw [hpay]; exact hq)
      · cases hpr
  intro hSr; rcases hReachSub r hSr with h0 | hsc | ⟨o, ho⟩
  · exact hr0 h0
  · rw [hrNs] at hsc; cases hsc
  · rw [hfresh] at ho; cases ho

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfTcCicEnvMeta
#assert_std3 SfTcCicEnvMeta.toTcEnvMeta
#assert_std3 SfTcCicEnvMeta.defeq_cast
#assert_std3 hasType_lift_closed0
#assert_std3 lkUnfoldConst_isDefEq
#assert_std3 lkUnfoldAppSpine_isDefEq
#assert_std3 SfTcConfig
#assert_std3 SfMapState
#assert_std3 SfMapState.Wf
#assert_std3 SfMapState.mem
#assert_std3 SfPsetState
#assert_std3 SfPsetState.Wf
#assert_std3 SfPsetState.mem
#assert_std3 SfInferEntryOk
#assert_std3 SfWhnfEntryOk
#assert_std3 SfDefEqEntryOk
#assert_std3 SfFailEntryOk
#assert_std3 SfMapSemOk
#assert_std3 SfPsetSemOk
#assert_std3 SfCacheSlot
#assert_std3 SfCacheSlot.addr
#assert_std3 SfCacheSlot.entryOk
#assert_std3 SfPsetSlot
#assert_std3 SfPsetSlot.addr
#assert_std3 SfPsetSlot.entryOk
#assert_std3 SfTcCaches
#assert_std3 SfTcCaches.Wf
#assert_std3 SfTcCaches.semEmpty
#assert_std3 SfTcCaches.noBufs
#assert_std3 SfTcCaches.mem
#assert_std3 SfTcCaches.roots
#assert_std3 SfTcCaches.bufLive
#assert_std3 sfTcCaches_bufLive_of_noBufs
#assert_std3 sfTcCaches_extFramed
#assert_std3 sfInferEntryOk_polySort_witness
#assert_std3 sfInferEntryOk_fvar_witness
#assert_std3 sfWhnfEntryOk_letFvar_witness
#assert_std3 sfDefEqEntryOk_letFvar_witness
#assert_std3 SfTcDyn
#assert_std3 lkEnvLiveMemVer
#assert_std3 SfTcCoreInv
#assert_std3 SfModeVAccelSound
#assert_std3 SfHooksMem
#assert_std3 SfTcCicInvAt
#assert_std3 SfTcCicInv
#assert_std3 LiveObjPtrOrNull
#assert_std3 SfTcRootSet
#assert_std3 SfTcCicInvAt.to_liveHeapInv
#assert_std3 SfTcCicInvAt.to_heapWf
#assert_std3 liveVLCtxChainWf_mono_on
#assert_std3 sfInferEntryOk_mono_on
#assert_std3 sfWhnfEntryOk_mono_on
#assert_std3 sfDefEqEntryOk_mono_on
#assert_std3 sfFailEntryOk_mono_on
#assert_std3 sfTcCaches_wf_mono_on
#assert_std3 sfTcCaches_wf_storeLe
#assert_std3 sfTcCaches_wf_rekey_lps
#assert_std3 lkEnvLiveMemVer_mono_on
#assert_std3 sfTcCaches_wf_mono
#assert_std3 sf_inv_mono
#assert_std3 sf_inv_ctx_wf
#assert_std3 sf_inv_ptrs
#assert_std3 sf_inv_err
#assert_std3 sf_inv_hooks
#assert_std3 sf_inv_eager
#assert_std3 sf_inv_lparams
#assert_std3 sf_inv_fuel
#assert_std3 sf_inv_rec
#assert_std3 sf_inv_rec_exit
#assert_std3 sf_inv_lctx_save
#assert_std3 lkTypeCheckerMem_eq_lkTcFieldsMem
#assert_std3 sfToUnivTcCfg
#assert_std3 sfTcCicInvAt_to_univTcZoneInv
#assert_std3 sfMissCodeSpecEnv
#assert_std3 sfModeVAccelSound_miss_witness
#assert_std3 sfTcRootSet_liveObjPtrOrNull
#assert_std3 sfFreshRc1_scoped_dec_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
