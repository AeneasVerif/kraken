/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Heap-Indexed `Whnf`/`Nat`/`Proj`/`Recursor`/`Quot` Deep-WP Foundation (`UnivTcWhnfDeepWpBase`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) heap-indexed foundation for
`SingleFile/UnivTcWhnfDeepWp{Rec,Inst,}.lean`:

1. **Pure Declarative CIC Spine, Congruence, Multi-λ β-Reduction, & Exact Major-Induct Mirror**:
   - `TcEnvMetaPure`: heap-independent `CtxWF`-guarded `closed`, `type_uniq`, `app_inv`, `lam_inv`,
     `pi_dom_inj`, `tr_defeq`.
   - `lkPeelBindersPure`, `lkAppHeadConstNamePure`, `lkRecMajorInductName` (1-to-1 mirror of
     compiled `lkRecValMajorInductSpec`, handling `rv.all = []` and non-first mutual recursors).
   - `WhnfRecCicRules`: declarative CIC reduction rules (`TrEnv'`, `NatOpsDefEqSound`,
     `proj`/`iota`/`K`/`structEta`, `Quot.lift`/`Quot.ind`, `< 2^64 - 1` recursor index bound,
     `lkExprLevelsReduced` on rule RHS, `< 2^64` level-param length bound).
2. **Heap-Indexed Tracked-`LkHeapMap` Denotations, Exact `LkRcAcc`, & Scratch Buffers**:
   - `WhnfRecCfg` (pins `env, lkenv, rt, pool, st, envP, tc`).
   - `u64VecMem` (carrying the 16-byte-aligned `MultiHeap` slab slack tail `region`), `bufA`,
     `bufF`, `BufTok`, `lkExtFramed_bufF`.
   - `LkLiveObjAtH`, `LkDecNonFreeAtH`, `LkHeapMpzWf`, `LkHeapNoDanglingH`, `LkHeapCsSzStWf`,
     `LiveFootprint`, `rcAdd1`, `rcSupp`, `lkInDeg`, `LkRcAcc`, `LkRcInv`.
   - Direct `UnivHeapDen` `Live*In` shorthands with `_mono_on`/`_mono`/`_func` derived from
     `LkHeapWf H` (ZERO static `toTcDenUnion Reach` or global `denExpr_func`).
3. **Guarded Heap-Indexed Lower-Layer Extern Bundle (`WhnfRecLowerCoreH`, `WhnfRecLowerExtH`)**:
   - Every extern pointer/handle/list/nat/env/pool/cache argument is explicitly guarded and pinned
     to `(cfg, H, R, A)`.
4. **Reusable Heap-Indexed CPS Combinator Lemmas & Core Callee Contracts**:
   - `wTag{Expr,Lit}H`, `wGet*H`, `wFailH`, `wErrCodeH`, `wAdopt*H`, `wCollect*ArgsH`, `wVecFreeH`,
     `wTcFindCinfoH`, `wTcGetCinfoH`, `wNameEqH`, `OptDefEqQH`, `ExpDefEqQH`, and core callee
     abbreviations.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcWhnfDeepWpBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure `Nat.*` Classification, Declarative CIC Metatheory, & Major-Induct Mirror -/

/-- Exact correspondence between binary `Nat.*` arithmetic/bitwise constant names and
`lk_name_is_nat_op` opcodes dispatched to `lean__tc_reduce_bin_nat_op` (`op ∈ {2..7,11..13,15}`). -/
@[expose] def LkNatBinOpMatch (fnm : LkName) (op : BitVec 32) : Prop :=
  (op = 2#32 ∧ fnm = lkStrName2 "Nat" "add") ∨
  (op = 3#32 ∧ fnm = lkStrName2 "Nat" "sub") ∨
  (op = 4#32 ∧ fnm = lkStrName2 "Nat" "mul") ∨
  (op = 5#32 ∧ fnm = lkStrName2 "Nat" "div") ∨
  (op = 6#32 ∧ fnm = lkStrName2 "Nat" "mod") ∨
  (op = 7#32 ∧ fnm = lkStrName2 "Nat" "gcd") ∨
  (op = 11#32 ∧ fnm = lkStrName2 "Nat" "land") ∨
  (op = 12#32 ∧ fnm = lkStrName2 "Nat" "lor") ∨
  (op = 13#32 ∧ fnm = lkStrName2 "Nat" "xor") ∨
  (op = 15#32 ∧ fnm = lkStrName2 "Nat" "shiftRight")

/-- Exact correspondence between binary `Nat.*` predicate names (`Nat.beq`, `Nat.ble`) and
`lk_name_is_nat_op` opcodes dispatched to `lean__tc_reduce_bin_nat_pred` (`op ∈ {9, 10}`). -/
@[expose] def LkNatPredMatch (fnm : LkName) (op : BitVec 32) : Prop :=
  (op = 9#32 ∧ fnm = lkStrName2 "Nat" "beq") ∨
  (op = 10#32 ∧ fnm = lkStrName2 "Nat" "ble")

/-- Pure arithmetic/bitwise evaluation for `lk_reduce_nat_binop` (`op ∈ {2..8, 11..15}`). -/
@[expose] def lkNatBinOpEval (op : BitVec 32) (a b : Nat) : Nat :=
  if op = 2#32 then a + b
  else if op = 3#32 then a - b
  else if op = 4#32 then a * b
  else if op = 5#32 then a / b
  else if op = 6#32 then a % b
  else if op = 7#32 then Nat.gcd a b
  else if op = 8#32 then a ^ b
  else if op = 11#32 then a &&& b
  else if op = 12#32 then a ||| b
  else if op = 13#32 then a ^^^ b
  else if op = 14#32 then a <<< b
  else a >>> b

/-- Pure Boolean predicate evaluation for `lk_reduce_nat_binop` (`op ∈ {9, 10}`). -/
@[expose] def lkNatPredEval (op : BitVec 32) (a b : Nat) : Bool :=
  if op = 9#32 then a == b else decide (a ≤ b)

/-- Pure heap-independent `CtxWF`-guarded declarative CIC metatheory (`closed`, `type_uniq`,
`app_inv`, `lam_inv`, `pi_dom_inj`, `tr_defeq`). -/
structure TcEnvMetaPure (env : SpecVEnv) (lkenv : LkEnv) : Prop where
  closed : env.Closed
  type_uniq : ∀ {U Γ e T1 T2}, env.CtxWF U Γ →
    env.HasType U Γ e T1 → env.HasType U Γ e T2 → ∃ u, env.IsDefEq U Γ T1 T2 (.sort u)
  app_inv : ∀ {U Γ f a A}, env.CtxWF U Γ →
    env.HasType U Γ (.app f a) A →
    ∃ B C, env.HasType U Γ f (.forallE B C) ∧ env.HasType U Γ a B ∧
      ∃ u, env.IsDefEq U Γ (C.inst a 0) A (.sort u)
  lam_inv : ∀ {U Γ A b T}, env.CtxWF U Γ →
    env.HasType U Γ (.lam A b) T →
    ∃ u B, env.HasType U Γ A (.sort u) ∧ env.HasType U (A :: Γ) b B ∧
      ∃ w, env.IsDefEq U Γ (.forallE A B) T (.sort w)
  pi_dom_inj : ∀ {U Γ A1 B1 A2 B2 w}, env.CtxWF U Γ →
    env.IsDefEq U Γ (.forallE A1 B1) (.forallE A2 B2) (.sort w) →
    ∃ u, env.IsDefEq U Γ A1 A2 (.sort u)
  tr_defeq : ∀ {lps Δ e e1 e2 T}, env.CtxWF lps.length Δ.toVCtx →
    TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
    env.HasType lps.length Δ.toVCtx e1 T → env.IsDefEq lps.length Δ.toVCtx e1 e2 T

theorem TcEnvMetaPure.cast_defeq {env lkenv} (hm : TcEnvMetaPure env lkenv)
    {U Γ e1 e2 T1 T2} (hwf : env.CtxWF U Γ)
    (h12 : env.IsDefEq U Γ e1 e2 T1) (he1 : env.HasType U Γ e1 T2) :
    env.IsDefEq U Γ e1 e2 T2 :=
  let ⟨_, hT⟩ := hm.type_uniq hwf h12.refl_l he1
  .defeq hT h12

/-- Pure binder-peeling mirror of `lkBinderPeelAt` in compiled `lk_rec_val_get_major_induct`. -/
@[expose] def lkPeelBindersPure : Nat → LkExpr → Option LkExpr
  | 0, e => some e
  | n + 1, .forallE _ _ body _ => lkPeelBindersPure n body
  | n + 1, .lam _ _ body _ => lkPeelBindersPure n body
  | _ + 1, _ => none

/-- Pure app-spine head constant name mirror of `lkAppHeadConstAt` in compiled
`lk_rec_val_get_major_induct`. -/
@[expose] def lkAppHeadConstNamePure : LkExpr → LkName
  | .app fn _ => lkAppHeadConstNamePure fn
  | .const nm _ => nm
  | _ => .anonymous

/-- Exact pure major-premise inductive name computed by compiled `lk_rec_val_get_major_induct`
(`Env/ProofsDeclExtra.lean:859-880`): peels `majorIdx := numParams + numMotives + numMinors +
numIndices` binders from `rv.toConstantVal.type` and takes the head constant name of the major
binder's domain (or `.anonymous` if malformed). -/
@[expose] def lkRecMajorInductName (rv : LkRecursorVal) : LkName :=
  let idx := rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices
  match lkPeelBindersPure idx rv.toConstantVal.type with
  | some (.forallE _ dom _ _) => lkAppHeadConstNamePure dom
  | some (.lam _ dom _ _) => lkAppHeadConstNamePure dom
  | _ => .anonymous

/-- Every universe level's `.succ` offset is bounded by its structural depth. -/
theorem lkLevel_getOffset_le_structDepth (u : LkLevel) : u.getOffset ≤ u.structDepth := by
  induction u with
  | zero | param _ | mvar _ | max _ _ | imax _ _ => simp [LkLevel.getOffset, LkLevel.structDepth]
  | succ v ih => simp only [LkLevel.getOffset, LkLevel.structDepth]; omega

/-- `LkLevel.DepthBounded u` implies `u.getOffset < 2 ^ 63`. -/
theorem lkLevel_depthBounded_getOffset_lt {u : LkLevel} (hd : u.DepthBounded) :
    u.getOffset < 2 ^ 63 := by
  have h1 := lkLevel_getOffset_le_structDepth u
  unfold LkLevel.DepthBounded lkLevelMaxDepth at hd; omega

private theorem lkAppSpineAcc_mkAppSpine :
    ∀ (as : List LkExpr) (h : LkExpr) (acc : List LkExpr),
      lkAppSpineAcc (lkMkAppSpine h as) acc = lkAppSpineAcc h (as ++ acc)
  | [], _, _ => rfl
  | a :: rest, h, acc => lkAppSpineAcc_mkAppSpine rest (.app h a) acc

private theorem lkAppSpineAcc_nonApp {h : LkExpr} (hn : ∀ f a, h ≠ .app f a) (acc : List LkExpr) :
    lkAppSpineAcc h acc = (h, acc) := by
  cases h with
  | app f a => exact absurd rfl (hn f a)
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _
  | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => rfl

/-- Uniqueness of spine decomposition when neither head is an `.app`. -/
theorem lkMkAppSpine_inj {h1 h2 : LkExpr} {as1 as2 : List LkExpr}
    (hn1 : ∀ f a, h1 ≠ .app f a) (hn2 : ∀ f a, h2 ≠ .app f a)
    (heq : lkMkAppSpine h1 as1 = lkMkAppSpine h2 as2) : h1 = h2 ∧ as1 = as2 := by
  have h := congrArg (fun e => lkAppSpineAcc e []) heq
  rw [lkAppSpineAcc_mkAppSpine, lkAppSpineAcc_mkAppSpine,
    lkAppSpineAcc_nonApp hn1, lkAppSpineAcc_nonApp hn2,
    List.append_nil, List.append_nil] at h
  exact Prod.mk.inj h

/-- Pure `TrExprS` decomposition of an application spine `lkMkAppSpine hdE argEs`. -/
theorem trExprS_mkAppSpine_inv {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx} :
    ∀ {hdE : LkExpr} {argEs : List LkExpr} {e' : VExpr},
      TrExprS env lkenv lps Δ (lkMkAppSpine hdE argEs) e' →
      ∃ (hd' : VExpr) (argVs : List VExpr) (hlen : argVs.length = argEs.length),
        TrExprS env lkenv lps Δ hdE hd' ∧
        (∀ (i : Nat) (hi : i < argEs.length),
          TrExprS env lkenv lps Δ argEs[i] (argVs[i]'(hlen.symm ▸ hi))) ∧
        e' = VExpr.apps hd' argVs
  | _, [], e', htr =>
    ⟨e', [], rfl, htr, fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩
  | hdE, a :: rest, e', htr => by
    obtain ⟨hd1', vs1, hlen1, htr1, hget1, heq1⟩ :=
      trExprS_mkAppSpine_inv (hdE := .app hdE a) (argEs := rest) htr
    cases htr1 with
    | app htrHd htrA =>
      refine ⟨_, _ :: vs1, by simp [hlen1], htrHd, fun i hi => ?_, by simpa [VExpr.apps] using heq1⟩
      cases i with
      | zero => exact htrA
      | succ j => exact hget1 j (Nat.lt_of_succ_lt_succ hi)

/-- Converse: assemble `TrExprS` for an application spine `lkMkAppSpine hdE argEs`. -/
theorem trExprS_mkAppSpine {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx} :
    ∀ {hdE : LkExpr} {hd' : VExpr} {argEs : List LkExpr} {argVs : List VExpr}
      (hlen : argVs.length = argEs.length),
      TrExprS env lkenv lps Δ hdE hd' →
      (∀ (i : Nat) (hi : i < argEs.length),
        TrExprS env lkenv lps Δ argEs[i] (argVs[i]'(hlen.symm ▸ hi))) →
      TrExprS env lkenv lps Δ (lkMkAppSpine hdE argEs) (VExpr.apps hd' argVs)
  | _, _, [], [], _, htrHd, _ => htrHd
  | _, _, [], _ :: _, hlen, _, _ => by cases hlen
  | _, _, _ :: _, [], hlen, _, _ => by cases hlen
  | hdE, hd', a :: restE, v :: restV, hlen, htrHd, hget => by
    have hlen' : restV.length = restE.length := Nat.succ.inj hlen
    have h0 := hget 0 (Nat.zero_lt_succ _)
    exact trExprS_mkAppSpine (hdE := .app hdE a) (hd' := .app hd' v) hlen' (.app htrHd h0)
      fun i hi => hget (i + 1) (Nat.succ_lt_succ hi)

/-- Head well-typedness of a well-typed application spine. -/
theorem hasType_apps_head {env lkenv} (hm : TcEnvMetaPure env lkenv)
    {U Γ} (hwf : env.CtxWF U Γ) :
    ∀ {f : VExpr} {args : List VExpr} {A : VExpr},
      env.HasType U Γ (VExpr.apps f args) A → ∃ T, env.HasType U Γ f T
  | _, [], A, h => ⟨A, h⟩
  | f, a :: rest, A, h => by
    obtain ⟨T1, hT1⟩ := hasType_apps_head hm hwf (f := .app f a) (args := rest) h
    obtain ⟨B, C, hf, _, _⟩ := hm.app_inv hwf hT1
    exact ⟨.forallE B C, hf⟩

/-- Argument well-typedness for every index `i < args.length` of a well-typed spine. -/
theorem hasType_apps_arg {env lkenv} (hm : TcEnvMetaPure env lkenv)
    {U Γ} (hwf : env.CtxWF U Γ) :
    ∀ {f : VExpr} {args : List VExpr} {A : VExpr},
      env.HasType U Γ (VExpr.apps f args) A →
      ∀ (i : Nat) (hi : i < args.length), ∃ Ti, env.HasType U Γ args[i] Ti
  | _, [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | f, a :: rest, A, h, i, hi => by
    cases i with
    | zero =>
      obtain ⟨T1, hT1⟩ := hasType_apps_head hm hwf (f := .app f a) (args := rest) h
      obtain ⟨B, _, _, ha, _⟩ := hm.app_inv hwf hT1
      exact ⟨B, ha⟩
    | succ j =>
      exact hasType_apps_arg hm hwf (f := .app f a) (args := rest) h j (Nat.lt_of_succ_lt_succ hi)

/-- Congruence on the head of a well-typed application spine (`VExpr.apps f1 args ≡ apps f2 args`).
-/
theorem isDefEq_apps_head {env lkenv} (hm : TcEnvMetaPure env lkenv)
    {U Γ} (hwf : env.CtxWF U Γ) :
    ∀ {f1 f2 : VExpr} {args : List VExpr} {Tf A : VExpr},
      env.HasType U Γ (VExpr.apps f1 args) A →
      env.IsDefEq U Γ f1 f2 Tf →
      env.IsDefEq U Γ (VExpr.apps f1 args) (VExpr.apps f2 args) A
  | _, _, [], _, _, hT, h12 => hm.cast_defeq hwf h12 hT
  | f1, f2, a :: rest, _, A, hT, h12 => by
    obtain ⟨T1, hT1⟩ := hasType_apps_head hm hwf (f := .app f1 a) (args := rest) hT
    obtain ⟨B, C, hf1, ha, _⟩ := hm.app_inv hwf hT1
    have h12Pi : env.IsDefEq U Γ f1 f2 (.forallE B C) := hm.cast_defeq hwf h12 hf1
    have happ : env.IsDefEq U Γ (.app f1 a) (.app f2 a) (C.inst a 0) := .appDF h12Pi ha
    exact isDefEq_apps_head hm hwf (f1 := .app f1 a) (f2 := .app f2 a) (args := rest) hT happ

/-- Congruence on both arguments of a binary application `f a1 a2 ≡ f b1 b2`. -/
theorem isDefEq_binNat_congr {env lkenv} (hm : TcEnvMetaPure env lkenv)
    {U Γ f a1 a2 b1 b2 T1 T2 A} (hwf : env.CtxWF U Γ)
    (heT : env.HasType U Γ (.app (.app f a1) a2) A)
    (h1 : env.IsDefEq U Γ a1 b1 T1) (h2 : env.IsDefEq U Γ a2 b2 T2) :
    env.IsDefEq U Γ (.app (.app f a1) a2) (.app (.app f b1) b2) A := by
  obtain ⟨B2, C2, hf1, ha2, hA⟩ := hm.app_inv hwf heT
  obtain ⟨B1, C1, hf, ha1, hC1⟩ := hm.app_inv hwf hf1
  have h1B : env.IsDefEq U Γ a1 b1 B1 := hm.cast_defeq hwf h1 ha1
  have h2B : env.IsDefEq U Γ a2 b2 B2 := hm.cast_defeq hwf h2 ha2
  have hfa1 : env.IsDefEq U Γ (.app f a1) (.app f b1) (.forallE B2 C2) :=
    let ⟨_, hEq⟩ := hC1
    .defeq hEq (.appDF hf h1B)
  have hfa12 : env.IsDefEq U Γ (.app (.app f a1) a2) (.app (.app f b1) b2) (C2.inst a2 0) :=
    .appDF hfa1 h2B
  obtain ⟨_, hEqA⟩ := hA
  exact .defeq hEqA hfa12

/-- Single-step β-reduction for a well-typed application `(.app (.lam D body) a) : A`. -/
theorem isDefEq_beta_one {env lkenv} (hm : TcEnvMetaPure env lkenv)
    {U Γ D body a A} (hwf : env.CtxWF U Γ)
    (hT : env.HasType U Γ (.app (.lam D body) a) A) :
    env.IsDefEq U Γ (.app (.lam D body) a) (body.inst a 0) A := by
  obtain ⟨B, C, hlam, ha, _⟩ := hm.app_inv hwf hT
  obtain ⟨u, BodyT, hD, hbody, _, hPiEq⟩ := hm.lam_inv hwf hlam
  obtain ⟨_, hDB⟩ := hm.pi_dom_inj hwf hPiEq
  have haD : env.HasType U Γ a D := .defeq (.symm hDB) ha
  exact hm.cast_defeq hwf (.beta hD hbody haD) hT

private theorem vExpr_inst_lams (e0 : VExpr) :
    ∀ (ds : List VExpr) (body : VExpr) (k : Nat),
      (VExpr.lams ds body).inst e0 k =
        VExpr.lams (ds.mapIdx fun i d => d.inst e0 (k + i)) (body.inst e0 (k + ds.length))
  | [], body, k => by simp [VExpr.lams]
  | d :: ds, body, k => by
    rw [List.mapIdx_cons]
    change VExpr.lam (d.inst e0 k) ((VExpr.lams ds body).inst e0 (k + 1)) =
      VExpr.lam (d.inst e0 (k + 0))
        (VExpr.lams (ds.mapIdx fun i d => d.inst e0 (k + (i + 1)))
          (body.inst e0 (k + (ds.length + 1))))
    rw [Nat.add_zero, vExpr_inst_lams e0 ds body (k + 1)]
    congr 1; congr 1
    · rw [List.mapIdx_eq_mapIdx_iff]
      intro i _; congr 1; omega
    · congr 1; omega

/-- Multi-lambda β-reduction `VExpr.apps (VExpr.lams doms body) args ≡ body.instList args`
(for `doms.length = args.length`), proved directly by induction from `VEnv.IsDefEq.beta`! -/
theorem isDefEq_beta_many {env lkenv} (hm : TcEnvMetaPure env lkenv)
    {U Γ} (hwf : env.CtxWF U Γ) :
    ∀ {doms : List VExpr} {body : VExpr} {args : List VExpr} {A : VExpr},
      doms.length = args.length →
      env.HasType U Γ (VExpr.apps (VExpr.lams doms body) args) A →
      env.IsDefEq U Γ (VExpr.apps (VExpr.lams doms body) args) (body.instList args) A
  | [], _, [], _, _, hT => hT
  | [], _, _ :: _, _, hlen, _ => by cases hlen
  | _ :: _, _, [], _, hlen, _ => by cases hlen
  | d :: ds, body, a :: rest, A, hlen, hT => by
    have hlen' : ds.length = rest.length := Nat.succ.inj hlen
    obtain ⟨T1, hT1⟩ := hasType_apps_head hm hwf
      (f := .app (.lam d (VExpr.lams ds body)) a) (args := rest) hT
    have hstep1 : env.IsDefEq U Γ
        (.app (.lam d (VExpr.lams ds body)) a) ((VExpr.lams ds body).inst a 0) T1 :=
      isDefEq_beta_one hm hwf hT1
    have hhead : env.IsDefEq U Γ
        (VExpr.apps (.app (.lam d (VExpr.lams ds body)) a) rest)
        (VExpr.apps ((VExpr.lams ds body).inst a 0) rest) A :=
      isDefEq_apps_head hm hwf hT hstep1
    rw [vExpr_inst_lams a ds body 0, Nat.zero_add, hlen'] at hhead
    have hlenMap : (ds.mapIdx fun i di => di.inst a (0 + i)).length = rest.length := by
      simp [hlen']
    have hrec := isDefEq_beta_many hm hwf hlenMap hhead.refl_r
    exact .trans hhead hrec

/-- Multi-lambda β-reduction with trailing unconsumed arguments `extra`. -/
theorem isDefEq_beta_many_extra {env lkenv} (hm : TcEnvMetaPure env lkenv)
    {U Γ doms body args1 args2 A} (hwf : env.CtxWF U Γ)
    (hlen : doms.length = args1.length)
    (hT : env.HasType U Γ (VExpr.apps (VExpr.lams doms body) (args1 ++ args2)) A) :
    env.IsDefEq U Γ (VExpr.apps (VExpr.lams doms body) (args1 ++ args2))
      (VExpr.apps (body.instList args1) args2) A := by
  rw [VExpr.apps_append] at hT ⊢
  obtain ⟨T1, hT1⟩ := hasType_apps_head hm hwf hT
  exact isDefEq_apps_head hm hwf hT (isDefEq_beta_many hm hwf hlen hT1)

/-- Lift any binary `Nat.*` arithmetic/bitwise reduction from `NatOpsDefEqSound` to `(U, Γ)`. -/
theorem isDefEq_natBinOp_of_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {fnm : LkName} {op : BitVec 32} {a b : Nat}
    (hcl : env.Closed) (hnat : NatOpsDefEqSound env) (hm : LkNatBinOpMatch fnm op) :
    env.IsDefEq U Γ (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b))
      (trNatLit (lkNatBinOpEval op a b)) (.const vNameNat []) := by
  have hclN : (VExpr.const vNameNat []).ClosedN 0 := trivial
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact tc_reduce_nat_sound hcl (hnat.nat_add a b) hclN
  · exact tc_reduce_nat_sound hcl (hnat.nat_sub a b) hclN
  · exact tc_reduce_nat_sound hcl (hnat.nat_mul a b) hclN
  · exact tc_reduce_nat_sound hcl (hnat.nat_div a b) hclN
  · exact tc_reduce_nat_sound hcl (hnat.nat_mod a b) hclN
  · exact tc_reduce_nat_sound hcl (hnat.nat_gcd a b) hclN
  · exact tc_reduce_nat_sound hcl (hnat.nat_land a b) hclN
  · exact tc_reduce_nat_sound hcl (hnat.nat_lor a b) hclN
  · exact tc_reduce_nat_sound hcl (hnat.nat_xor a b) hclN
  · exact tc_reduce_nat_sound hcl (hnat.nat_shiftRight a b) hclN

/-- Lift any binary `Nat.*` predicate (`Nat.beq`, `Nat.ble`) from `NatOpsDefEqSound` to `(U, Γ)`. -/
theorem isDefEq_natPred_of_sound {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {fnm : LkName} {op : BitVec 32} {a b : Nat}
    (hcl : env.Closed) (hnat : NatOpsDefEqSound env) (hm : LkNatPredMatch fnm op) :
    env.IsDefEq U Γ (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b))
      (vBoolCtor (lkNatPredEval op a b)) (.const vNameBool []) := by
  have hclB : (VExpr.const vNameBool []).ClosedN 0 := trivial
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact tc_reduce_nat_sound hcl (hnat.nat_beq a b) hclB
  · exact tc_reduce_nat_sound hcl (hnat.nat_ble a b) hclB

/-- Direct proof-irrelevance discharge of `mk_nullary_cnstr`'s universal K-equality:
for any `ty' : Prop` and `nc' : T`, every `e' : ty'` with `ty' ≡ T : Sort w'` satisfies
`e' ≡ nc' : ty'` by `VEnv.IsDefEq.proofIrrel`! -/
theorem isDefEq_of_proofIrrel_nullary {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {ty' nc' T : VExpr}
    (htyProp : env.HasType U Γ ty' (.sort .zero))
    (hncT : env.HasType U Γ nc' T) :
    ∀ e' w', env.HasType U Γ e' ty' →
      env.IsDefEq U Γ ty' T (.sort w') →
      env.IsDefEq U Γ e' nc' ty' :=
  fun _ _ he' hTyT => .proofIrrel htyProp he' (.defeq (.symm hTyT) hncT)

/-! ## 2. Declarative CIC Environment Reduction Rules (`WhnfRecCicRules`) -/

/-- Pure predicate asserting `indV` is a K-target inductive in `(env, lkenv)`. -/
@[expose] def IsKTargetInEnv (env : SpecVEnv) (lkenv : LkEnv) (indV : LkInductiveVal) : Prop :=
  lkenv.find? indV.toConstantVal.name = some (.inductInfo indV) ∧
  indV.isK = true ∧
  ∃ ctorNm, indV.ctors = [ctorNm] ∧
    ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
      {argVs : List VExpr} {w : VLevel},
      env.CtxWF lps.length Δ.toVCtx →
      lkLevelsToVLevels lps us = some us' →
      env.HasType lps.length Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName indV.toConstantVal.name) us') argVs) (.sort w) →
      indV.numParams ≤ argVs.length ∧
      env.HasType lps.length Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName indV.toConstantVal.name) us') argVs) (.sort .zero) ∧
      ∃ T, env.HasType lps.length Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take indV.numParams)) T

/-- Pure predicate asserting `indV` is a non-recursive large-eliminating η-structure in
`(env, lkenv)`. -/
@[expose] def IsEtaStructInEnv (env : SpecVEnv) (lkenv : LkEnv) (indV : LkInductiveVal) : Prop :=
  lkenv.find? indV.toConstantVal.name = some (.inductInfo indV) ∧
  indV.hasEta = true ∧
  ∃ (ctorNm : LkName) (cv : LkConstructorVal),
    indV.ctors = [ctorNm] ∧
    lkenv.find? ctorNm = some (.ctorInfo cv) ∧
    cv.induct = indV.toConstantVal.name ∧
    cv.numParams = indV.numParams ∧
    cv.numFields < 2 ^ 63 ∧
    ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
      {argVs : List VExpr} {eE : LkExpr} {e' : VExpr},
      env.CtxWF lps.length Δ.toVCtx →
      lkLevelsToVLevels lps us = some us' →
      TrExprS env lkenv lps Δ eE e' →
      env.HasType lps.length Δ.toVCtx e'
        (VExpr.apps (.const (lkNameToVName indV.toConstantVal.name) us') argVs) →
      cv.numParams ≤ argVs.length ∧
      ∃ (fieldVs : List VExpr) (hlenF : fieldVs.length = cv.numFields),
        (∀ (i : Nat) (hi : i < cv.numFields),
          TrExprS env lkenv lps Δ (.proj indV.toConstantVal.name i eE)
            (fieldVs[i]'(hlenF.symm ▸ hi))) ∧
        env.IsDefEq lps.length Δ.toVCtx e'
          (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take cv.numParams ++ fieldVs))
          (VExpr.apps (.const (lkNameToVName indV.toConstantVal.name) us') argVs)

/-- Clean declarative CIC reduction rules for `(env, lkenv)` (`0` C0/heap assumptions), using exact
binder-peel `lkRecMajorInductName rv` and explicit `< 2^64 - 1` / `lkExprLevelsReduced` bounds
matching compiled `lkRecValMajor{Idx,Induct}Spec` and `lkExprInstantiateLParamsSpec`. -/
structure WhnfRecCicRules (env : SpecVEnv) (lkenv : LkEnv) : Prop where
  natOps : NatOpsDefEqSound env
  rec_idx_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1
  rec_lparams_len_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.toConstantVal.levelParams.length < 2 ^ 64
  rec_us_len_eq :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {recUs : List LkLevel} {recUs' : List VLevel} {T : VExpr},
      lkenv.find? recNm = some (.recInfo rv) →
      lkLevelsToVLevels lps recUs = some recUs' →
      env.HasType lps.length Δ.toVCtx (.const (lkNameToVName recNm) recUs') T →
      recUs.length = rv.toConstantVal.levelParams.length
  rec_rule_rhs_reduced :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprLevelsReduced rule.rhs
  proj_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {snN : LkName} {idxN : Nat} {mkNm : LkName}
      {mkUs : List LkLevel} {mkUs' : List VLevel} {argVs : List VExpr}
      {inner' innerTy cur' proj' projTy : VExpr} {cv : LkConstructorVal},
      env.CtxWF lps.length Δ.toVCtx →
      TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy →
      env.IsDefEq lps.length Δ.toVCtx inner' cur' innerTy →
      lkLevelsToVLevels lps mkUs = some mkUs' →
      cur' = VExpr.apps (.const (lkNameToVName mkNm) mkUs') argVs →
      lkenv.find? mkNm = some (.ctorInfo cv) →
      cv.induct = snN →
      (hidx : cv.numParams + idxN < argVs.length) →
      env.IsDefEq lps.length Δ.toVCtx proj' (argVs[cv.numParams + idxN]'hidx) projTy
  quot_lift_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
      {α r β f h maj αM rM a Tmaj A : VExpr},
      env.CtxWF lps.length Δ.toVCtx →
      lkenv.quotInit = true →
      env.HasType lps.length Δ.toVCtx
        (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) A →
      env.IsDefEq lps.length Δ.toVCtx maj
        (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj →
      env.IsDefEq lps.length Δ.toVCtx
        (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) (.app f a) A
  quot_ind_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
      {α r β h maj αM rM a Tmaj A : VExpr},
      env.CtxWF lps.length Δ.toVCtx →
      lkenv.quotInit = true →
      env.HasType lps.length Δ.toVCtx
        (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) A →
      env.IsDefEq lps.length Δ.toVCtx maj
        (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj →
      env.IsDefEq lps.length Δ.toVCtx
        (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) (.app h a) A
  rec_k_target :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {iv : LkInductiveVal},
      lkenv.find? recNm = some (.recInfo rv) →
      lkenv.find? (lkRecMajorInductName rv) = some (.inductInfo iv) →
      rv.k = true →
      IsKTargetInEnv env lkenv iv ∧ rv.numParams = iv.numParams
  ind_has_eta :
    ∀ {indNm : LkName} {iv : LkInductiveVal},
      lkenv.find? indNm = some (.inductInfo iv) →
      iv.hasEta = true →
      IsEtaStructInEnv env lkenv iv
  induct_iota_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {iv : LkInductiveVal} {rule : LkRecursorRule}
      {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
      {majUs' : List VLevel} {majArgVs : List VExpr} {Tmaj A : VExpr},
      env.CtxWF lps.length Δ.toVCtx →
      lkenv.find? recNm = some (.recInfo rv) →
      lkenv.find? (lkRecMajorInductName rv) = some (.inductInfo iv) →
      rule ∈ rv.rules →
      recUs.length = rv.toConstantVal.levelParams.length →
      lkLevelsToVLevels lps recUs = some recUs' →
      (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length) →
      rule.nfields ≤ majArgVs.length →
      env.HasType lps.length Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A →
      env.IsDefEq lps.length Δ.toVCtx
        (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj)
        (VExpr.apps (.const (lkNameToVName rule.ctor) majUs') majArgVs) Tmaj →
      ∃ rhs',
        TrExprS env lkenv lps Δ
          (rule.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs) rhs' ∧
        env.IsDefEq lps.length Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs)
          (VExpr.apps rhs'
            (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) ++
             majArgVs.drop (majArgVs.length - rule.nfields) ++
             recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1))) A

/-! ## 3. Heap-Indexed Tracked-`LkHeapMap` Denotations, RC Safety, & Scratch Buffers -/

/-- Pinned static configuration of a TypeChecker session
(`env, lkenv, rt, pool, st, envP, tc`, plus read-only environment root RC map `R_env`). -/
structure WhnfRecCfg where
  env   : SpecVEnv
  lkenv : LkEnv
  rt    : BitVec 64
  pool  : BitVec 64
  st    : BitVec 64
  envP  : BitVec 64
  tc    : BitVec 64
  R_env : BitVec 64 → Nat

/-- Tracked-heap shorthands for auxiliary `Level` lists and `ConstantInfo`/`*Val`/`RecRule`
objects (all backed directly by `UnivHeapDen` `Realizes H LkPersistMap.empty`). -/
@[expose] def LiveLvlsIn (H : LkHeapMap) (p : BitVec 64) (us : List LkLevel) : Prop :=
  LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us p
@[expose] def LiveCValIn (H : LkHeapMap) (p : BitVec 64) (cv : LkConstantVal) : Prop :=
  cv.Realizes H LkPersistMap.empty p
@[expose] def LiveInductValIn (H : LkHeapMap) (p : BitVec 64) (iv : LkInductiveVal) : Prop :=
  iv.Realizes H LkPersistMap.empty p
@[expose] def LiveCtorValIn (H : LkHeapMap) (p : BitVec 64) (cv : LkConstructorVal) : Prop :=
  cv.Realizes H LkPersistMap.empty p
@[expose] def LiveRecValIn (H : LkHeapMap) (p : BitVec 64) (rv : LkRecursorVal) : Prop :=
  rv.Realizes H LkPersistMap.empty p
@[expose] def LiveRecRuleIn (H : LkHeapMap) (p : BitVec 64) (r : LkRecursorRule) : Prop :=
  r.Realizes H LkPersistMap.empty p

/-- Heap-indexed `VExpr` denotation (`denVOf` at tracked heap `H`). -/
@[expose] def denVOfH (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (H : LkHeapMap) (Δ : VLCtx) (p : BitVec 64) (v : VExpr) : Prop :=
  denVOf env lkenv lps (LiveExprIn H) Δ p v

/-- Heap-indexed `TcInferPost` at tracked heap `H`. -/
@[expose] def TcInferPostH (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (H : LkHeapMap) (Δ : VLCtx) (eE : LkExpr) (r : BitVec 64) : Prop :=
  TcInferPost env lkenv lps (LiveExprIn H) Δ eE r

/-- Heap-indexed head-constant predicate at tracked heap `H`. -/
@[expose] def HeadIsConstH (H : LkHeapMap) (e : BitVec 64) (nm : LkName) : Prop :=
  ∃ (us : List LkLevel) (args : List LkExpr), LiveExprIn H e (lkMkAppSpine (.const nm us) args)

/-- Pointer `p` is null, a tagged scalar, or a live object in tracked heap `H`. -/
@[expose] def LkLiveObjAtH (H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ o, H p = some o

/-- Pointer `p` is safely decrementable in-place without freeing (`0`, tagged scalar, or live
object in `H` with `lkRcIsLastRef o.hdr.rc = false`). -/
@[expose] def LkDecNonFreeAtH (H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ o, H p = some o ∧ lkRcIsLastRef o.hdr.rc = false

/-- Every `.mpz` object in `H` has canonical positive non-zero-top-limb `limbs` and valid `mpSize`.
-/
@[expose] def LkHeapMpzWf (H : LkHeapMap) : Prop :=
  ∀ p o mpAlloc mpSize mpD limbs limbCap, H p = some o →
    o.pay = .mpz mpAlloc mpSize mpD limbs limbCap →
    mpD ≠ 0#64 ∧ mpSize.toNat = limbs.length ∧ 0 < limbs.length ∧
    limbs[limbs.length - 1]! ≠ 0#64

/-- Every child pointer of every live object in `H` is null, scalar, or also live in `H`. -/
@[expose] def LkHeapNoDanglingH (H : LkHeapMap) : Prop :=
  ∀ p o, H p = some o → ∀ c ∈ o.pay.children, LkLiveObjAtH H c

/-- Every live object in `H` satisfies `LkObjCsSzWf` and lies in the single-threaded/sticky band
`(0 < rc < 2^31 ∨ rc = lkRcStuckSt)`. -/
@[expose] def LkHeapCsSzStWf (H : LkHeapMap) : Prop :=
  ∀ p o, H p = some o →
    LkObjCsSzWf o ∧ ((0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 2 ^ 31) ∨ o.hdr.rc = lkRcStuckSt)

/-- Live, child-closed footprint `S` in tracked heap `H`. -/
@[expose] def LiveFootprint (H : LkHeapMap) (S : BitVec 64 → Prop) : Prop :=
  (∀ p, S p → LkLiveObjAtH H p) ∧ HeapClosed H S

theorem liveFootprint_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hfp : LiveFootprint H S) (hle : LkHeapLeOn S H H') : LiveFootprint H' S := by
  refine ⟨fun p hS => ?_, fun p q hSp hedge => ?_⟩
  · rcases hfp.1 p hS with rfl | hsc | ⟨o, ho⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · obtain ⟨o', ho', _⟩ := hle p o hS ho; exact Or.inr (Or.inr ⟨o', ho'⟩)
  · rcases hedge with ⟨tag, objs, sc, ⟨hne, hns, ⟨o', ho', ht, hoth, hpay⟩ | ⟨_, hp, _⟩⟩, hq⟩ |
      ⟨elems, ⟨hne, hns, ⟨o', arrCap, ho', ht, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hq⟩
    · rcases hfp.1 p hSp with h0 | hsc | ⟨o, ho⟩
      · exact False.elim (hne h0)
      · rw [hns] at hsc; exact Bool.noConfusion hsc
      · obtain ⟨o'', ho'', hpayEq, htEq, hothEq, _⟩ := hle p o hSp ho
        rw [ho'] at ho''; cases ho''
        exact hfp.2 p q hSp (Or.inl ⟨tag, objs, sc,
          ⟨hne, hns, Or.inl ⟨o, ho, (congrArg BitVec.toNat htEq).symm.trans ht,
            (congrArg BitVec.toNat hothEq).symm.trans hoth, hpayEq.symm.trans hpay⟩⟩, hq⟩)
    · cases hp
    · rcases hfp.1 p hSp with h0 | hsc | ⟨o, ho⟩
      · exact False.elim (hne h0)
      · rw [hns] at hsc; exact Bool.noConfusion hsc
      · obtain ⟨o'', ho'', hpayEq, htEq, _, _⟩ := hle p o hSp ho
        rw [ho'] at ho''; cases ho''
        exact hfp.2 p q hSp (Or.inr ⟨elems,
          ⟨hne, hns, Or.inl ⟨o, arrCap, ho, (congrArg BitVec.toNat htEq).symm.trans ht,
            hpayEq.symm.trans hpay⟩⟩, hq⟩)
    · cases hp

theorem liveFootprint_reach {H : LkHeapMap} {R : BitVec 64 → Prop}
    (hnd : LkHeapNoDanglingH H) (hR : ∀ p, R p → LkLiveObjAtH H p) :
    LiveFootprint H (HeapReach H R) := by
  refine ⟨fun p hp => ?_, heapClosed_reach H R⟩
  induction hp with
  | root hr => exact hR _ hr
  | step _ hedge _ =>
    rcases hedge with ⟨_, objs, sc, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
      ⟨elems, ⟨_, _, ⟨o, arrCap, ho, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hmem⟩
    · exact hnd _ o ho _ (by simp [LkObjPayload.children, hpay, hmem])
    · cases hp
    · exact hnd _ o ho _ (by simp [LkObjPayload.children, hpay, hmem])
    · cases hp

theorem liveFootprint_extend {H : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hnd : LkHeapNoDanglingH H) (hfp : LiveFootprint H S) (hr : LkLiveObjAtH H r) :
    LiveFootprint H (HeapReach H (fun p => S p ∨ p = r)) :=
  liveFootprint_reach hnd fun _ h => h.elim (hfp.1 _) (fun heq => heq ▸ hr)

theorem heapReach_sub_of_closed {H : LkHeapMap} {S R : BitVec 64 → Prop}
    (hcl : HeapClosed H S) (hRS : ∀ p, R p → S p) : ∀ p, HeapReach H R p → S p := by
  intro p hp
  induction hp with
  | root hr => exact hRS _ hr
  | step _ hedge ih => exact hcl _ _ ih hedge

theorem heapReach_mono_root {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop}
    (hsub : ∀ p, R1 p → R2 p) : ∀ p, HeapReach H R1 p → HeapReach H R2 p :=
  heapReach_sub_of_closed (heapClosed_reach H R2) fun p hp => TwoZoneReach.root (hsub p hp)

theorem heapReach_of_heapLeOn {S R : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hfp : LiveFootprint H S) (hle : LkHeapLeOn S H H') (hRS : ∀ p, R p → S p) :
    ∀ p, HeapReach H R p → HeapReach H' R p := by
  intro p hp
  induction hp with
  | root hr => exact TwoZoneReach.root hr
  | step hreach hedge ih =>
    have hSp : S _ := heapReach_sub_of_closed hfp.2 hRS _ hreach
    rcases hedge with ⟨tag, objs, sc, ⟨hne, hns, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
      ⟨elems, ⟨hne, hns, ⟨o, arrCap, ho, ht, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hmem⟩
    · obtain ⟨o', ho', hpay', ht', hoth', _⟩ := hle _ o hSp ho
      exact TwoZoneReach.step ih (Or.inl ⟨tag, objs, sc,
        ⟨hne, hns, Or.inl ⟨o', ho', (congrArg BitVec.toNat ht').trans ht,
          (congrArg BitVec.toNat hoth').trans hoth, hpay'.trans hpay⟩⟩, hmem⟩)
    · cases hp
    · obtain ⟨o', ho', hpay', ht', _, _⟩ := hle _ o hSp ho
      exact TwoZoneReach.step ih (Or.inr ⟨elems,
        ⟨hne, hns, Or.inl ⟨o', arrCap, ho', (congrArg BitVec.toNat ht').trans ht,
          hpay'.trans hpay⟩⟩, hmem⟩)
    · cases hp

/-! ### `Live*In` Basic Monotonicity, Functionality, & Non-Nullity Bridges -/

theorem liveExprIn_heap_some {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : ∃ o, H p = some o := by
  have hcz : ∀ {t os sc}, LkTwoZoneCtor H LkPersistMap.empty p t os sc → ∃ o, H p = some o := by
    intro _ _ _ hc; rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩; exact ⟨o, ho⟩; cases hp
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hcz hc
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hcz hc
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hcz hc
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hcz hc

theorem liveExprIn_ne_zero {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : p ≠ 0#64 := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hc.1
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hc.1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hc.1
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hc.1

theorem liveExprIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : LkLiveObjAtH H p :=
  Or.inr (Or.inr (liveExprIn_heap_some he))

theorem liveLitIn_heap_some {H : LkHeapMap} {p : BitVec 64} {l : LkLiteral}
    (hl : LiveLitIn H p l) : ∃ o, H p = some o := by
  cases l with
  | natVal _ =>
    rcases hl with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩; exact ⟨o, ho⟩; cases hp
  | strVal _ =>
    rcases hl with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩; exact ⟨o, ho⟩; cases hp

theorem liveNameIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (hnm : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous =>
    dsimp only [LiveNameIn, LkName.Realizes] at hnm; subst hnm; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

theorem liveLvlsIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (hus : LiveLvlsIn H p us) : LkLiveObjAtH H p := by
  cases us with
  | nil =>
    dsimp only [LiveLvlsIn, LkListRealizes] at hus; subst hus; exact Or.inr (Or.inl (by decide))
  | cons _ _ =>
    rcases hus with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

theorem liveNatIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (hn : LiveNatIn H p n) : LkLiveObjAtH H p := by
  rcases hn with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
  · exact Or.inr (Or.inl (by
      unfold isTaggedScalar lkBox; simp only [bne_iff_ne, ne_eq]
      intro h; have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) h; simp at h0))
  · exact Or.inr (Or.inr ⟨o, ho⟩)
  · cases hp

theorem liveLvlsIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {us : List LkLevel}
    (h : LiveLvlsIn H p us) : LiveLvlsIn H' p us :=
  lkListRealizes_monoOn hm.to_lkHeapMonoOn hcl
    (fun _ _ hSq => liveLevelIn_mono_on hm hcl hSq) hS h

theorem liveLvlsIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64} {us : List LkLevel}
    (h : LiveLvlsIn H p us) : LiveLvlsIn H' p us :=
  liveLvlsIn_mono_on hm (heapClosed_true H) trivial h

theorem liveCValIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {cv : LkConstantVal}
    (h : LiveCValIn H p cv) : LiveCValIn H' p cv := by
  rcases cv with ⟨nm, lps, ty⟩
  rcases h with ⟨np, lp, tp, hc, hn, hl, ht⟩
  have ch : ∀ q, q ∈ [np, lp, tp] → S q := fun q hq => hcl p q hS (Or.inl ⟨0, _, [], hc, hq⟩)
  exact ⟨np, lp, tp, lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS hc,
    liveNameIn_mono_on hm hcl (ch np (by simp)) hn,
    liveLpsIn_mono_on hm hcl (ch lp (by simp)) hl,
    liveExprIn_mono_on hm hcl (ch tp (by simp)) ht⟩

theorem liveInductValIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {iv : LkInductiveVal}
    (h : LiveInductValIn H p iv) : LiveInductValIn H' p iv := by
  rcases iv with ⟨cv, np, ni, all, ctors, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
  rcases h with ⟨hir, cvp, npp, nip, ap, cp, nnp, hc, hcv, hnp, hni, hall, hct, hnn⟩
  have ch : ∀ q, q ∈ [cvp, npp, nip, ap, cp, nnp] → S q :=
    fun q hq => hcl p q hS (Or.inl ⟨0, _, _, hc, hq⟩)
  exact ⟨hir, cvp, npp, nip, ap, cp, nnp, lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS hc,
    liveCValIn_mono_on hm hcl (ch cvp (by simp)) hcv,
    liveNatIn_mono_on hm (ch npp (by simp)) hnp,
    liveNatIn_mono_on hm (ch nip (by simp)) hni,
    liveLpsIn_mono_on hm hcl (ch ap (by simp)) hall,
    liveLpsIn_mono_on hm hcl (ch cp (by simp)) hct,
    liveNatIn_mono_on hm (ch nnp (by simp)) hnn⟩

theorem liveCtorValIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {cv : LkConstructorVal}
    (h : LiveCtorValIn H p cv) : LiveCtorValIn H' p cv := by
  rcases cv with ⟨cval, ind, cidx, np, nf, iu⟩
  rcases h with ⟨cvp, ip, cip, npp, nfp, hc, hcv, hind, hcidx, hnp, hnf⟩
  have ch : ∀ q, q ∈ [cvp, ip, cip, npp, nfp] → S q :=
    fun q hq => hcl p q hS (Or.inl ⟨0, _, _, hc, hq⟩)
  exact ⟨cvp, ip, cip, npp, nfp, lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS hc,
    liveCValIn_mono_on hm hcl (ch cvp (by simp)) hcv,
    liveNameIn_mono_on hm hcl (ch ip (by simp)) hind,
    liveNatIn_mono_on hm (ch cip (by simp)) hcidx,
    liveNatIn_mono_on hm (ch npp (by simp)) hnp,
    liveNatIn_mono_on hm (ch nfp (by simp)) hnf⟩

theorem liveRecRuleIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {r : LkRecursorRule}
    (h : LiveRecRuleIn H p r) : LiveRecRuleIn H' p r := by
  rcases r with ⟨ctor, nf, rhs⟩
  rcases h with ⟨cp, nfp, rp, hc, hct, hnf, hrhs⟩
  have ch : ∀ q, q ∈ [cp, nfp, rp] → S q := fun q hq => hcl p q hS (Or.inl ⟨0, _, [], hc, hq⟩)
  exact ⟨cp, nfp, rp, lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS hc,
    liveNameIn_mono_on hm hcl (ch cp (by simp)) hct,
    liveNatIn_mono_on hm (ch nfp (by simp)) hnf,
    liveExprIn_mono_on hm hcl (ch rp (by simp)) hrhs⟩

theorem liveRecValIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {rv : LkRecursorVal}
    (h : LiveRecValIn H p rv) : LiveRecValIn H' p rv := by
  rcases rv with ⟨cv, all, np, ni, nm, nmin, rules, k, iu⟩
  rcases h with ⟨cvp, ap, npp, nip, nmp, nminp, rp, hc, hcv, hall, hnp, hni, hnm, hnmin, hrules⟩
  have ch : ∀ q, q ∈ [cvp, ap, npp, nip, nmp, nminp, rp] → S q :=
    fun q hq => hcl p q hS (Or.inl ⟨0, _, _, hc, hq⟩)
  exact ⟨cvp, ap, npp, nip, nmp, nminp, rp, lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS hc,
    liveCValIn_mono_on hm hcl (ch cvp (by simp)) hcv,
    liveLpsIn_mono_on hm hcl (ch ap (by simp)) hall,
    liveNatIn_mono_on hm (ch npp (by simp)) hnp,
    liveNatIn_mono_on hm (ch nip (by simp)) hni,
    liveNatIn_mono_on hm (ch nmp (by simp)) hnm,
    liveNatIn_mono_on hm (ch nminp (by simp)) hnmin,
    lkListRealizes_monoOn hm.to_lkHeapMonoOn hcl
      (fun _ _ hSq => liveRecRuleIn_mono_on hm hcl hSq) (ch rp (by simp)) hrules⟩

theorem liveInductValIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64}
    {iv : LkInductiveVal} (h : LiveInductValIn H p iv) : LiveInductValIn H' p iv :=
  liveInductValIn_mono_on hm (heapClosed_true H) trivial h

theorem liveCtorValIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64}
    {cv : LkConstructorVal} (h : LiveCtorValIn H p cv) : LiveCtorValIn H' p cv :=
  liveCtorValIn_mono_on hm (heapClosed_true H) trivial h

theorem liveRecValIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64}
    {rv : LkRecursorVal} (h : LiveRecValIn H p rv) : LiveRecValIn H' p rv :=
  liveRecValIn_mono_on hm (heapClosed_true H) trivial h

theorem liveRecRuleIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64}
    {r : LkRecursorRule} (h : LiveRecRuleIn H p r) : LiveRecRuleIn H' p r :=
  liveRecRuleIn_mono_on hm (heapClosed_true H) trivial h

theorem denVOfH_mono_on {env lkenv lps S H H' Δ p v} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) (hS : S p) (h : denVOfH env lkenv lps H Δ p v) :
    denVOfH env lkenv lps H' Δ p v :=
  let ⟨eE, hd, htr⟩ := h; ⟨eE, liveExprIn_mono_on hm hcl hS hd, htr⟩

theorem denVOfH_mono {env lkenv lps H H' Δ p v} (hm : H ⊆_heap H')
    (h : denVOfH env lkenv lps H Δ p v) : denVOfH env lkenv lps H' Δ p v :=
  denVOfH_mono_on hm (heapClosed_true H) trivial h

theorem liveInductValIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {iv : LkInductiveVal}
    (h : LiveInductValIn H p iv) : LkLiveObjAtH H p := by
  rcases iv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases h with ⟨_, _, _, _, _, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
  · exact Or.inr (Or.inr ⟨o, ho⟩)
  · cases hp

theorem liveRecValIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {rv : LkRecursorVal}
    (h : LiveRecValIn H p rv) : LkLiveObjAtH H p := by
  rcases rv with ⟨_, _, _, _, _, _, _, _, _⟩
  rcases h with ⟨_, _, _, _, _, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
  · exact Or.inr (Or.inr ⟨o, ho⟩)
  · cases hp

theorem liveCInfoIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : LkLiveObjAtH H p := by
  cases ci <;>
    (rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩; exact Or.inr (Or.inr ⟨o, ho⟩); cases hp)

theorem liveTwoZoneCtor_child_in_closed {H : LkHeapMap} {S : BitVec 64 → Prop}
    (hcl : HeapClosed H S) {p q : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (hS : S p) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hq : q ∈ objs) : S q :=
  hcl p q hS (Or.inl ⟨tag, objs, sc, hc, hq⟩)

theorem liveExprIn_const_offsets_lt {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    {us : List LkLevel} (he : LiveExprIn H p (.const nm us)) :
    ∀ v ∈ us, v.getOffset < 2 ^ 63 := by
  rcases he with ⟨_, _, _, _, _, hdb⟩
  exact fun v hv => lkLevel_depthBounded_getOffset_lt (hdb v hv)

/-! ### Owned `u64` Scratch Buffer (`u64VecMem`) & `LkExtFramed` -/

/-- Owned `u64` scratch buffer of slab capacity `cap` bytes (`16 ≤ cap`, `8 * xs.length ≤ cap`,
`cap < 2 ^ 64`) storing `xs` followed by the `MultiHeap` slab slack tail `region`. -/
@[expose] def u64VecMem (p : BitVec 64) (cap : Nat) (xs : List (BitVec 64)) : Mem 64 → Prop :=
  array64 p xs ⋆ region (p + BitVec.ofNat 64 (8 * xs.length)) (cap - 8 * xs.length)

/-- Read element `i < xs.length` from a framed `array64 data xs ⋆ F`. -/
theorem array64_frame_rd64 :
    ∀ {data : BitVec 64} {xs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64},
      (array64 data xs ⋆ F) m →
      ∀ (i : Nat) (hi : i < xs.length),
        ∃ R, (cell64 (data + BitVec.ofNat 64 (i * 8)) xs[i] ⋆ R) m
  | _, [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | data, x :: xs, F, m, hm, 0, _ => by
    rw [array64_cons, sep_assoc] at hm
    simpa [Nat.zero_mul, BitVec.add_zero] using ⟨array64 (data + 8#64) xs ⋆ F, hm⟩
  | data, x :: xs, F, m, hm, i + 1, hi => by
    rw [array64_cons, sep_assoc, sep_comm (cell64 data x), sep_assoc] at hm
    have ih := array64_frame_rd64 (data := data + 8#64) (xs := xs) (F := F ⋆ cell64 data x) hm
      i (Nat.lt_of_succ_lt_succ hi)
    have haddr : data + 8#64 + BitVec.ofNat 64 (i * 8) = data + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add]; congr 2; omega
    simpa [haddr] using ih

theorem u64VecMem_mem_base {p : BitVec 64} {cap : Nat} {xs : List (BitVec 64)}
    (hcap : 16 ≤ cap) {m : Mem 64} (hm : u64VecMem p cap xs m) : p ∈ m := by
  unfold u64VecMem at hm
  cases xs with
  | nil =>
    simp only [array64_nil, emp_sep, List.length_nil, Nat.mul_zero, Nat.sub_zero,
      BitVec.add_zero] at hm
    exact mem_dom_of_region_pos (by omega) hm
  | cons x tl =>
    obtain ⟨m1, m2, rfl, _, h1, _⟩ := sep_iff.mp hm
    have hp1 : m1[p]?.isSome = true :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mp (mem_dom_of_array64_pos (by simp) h1)
    rw [Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union]
    cases hm2 : m2[p]? <;> simp [hp1]

/-- Scratch allocation-map extension for an optional buffer `data` (`0` = empty, non-zero = insert).
-/
@[expose] def bufA (A : AllocMap) (data : BitVec 64) (capB : Nat) : AllocMap :=
  if data = 0#64 then A else A.insert data capB

/-- Spatial frame extension for an optional scratch buffer `data` carrying slab slack tail. -/
@[expose] def bufF (data : BitVec 64) (capB : Nat) (ptrs : List (BitVec 64))
    (F : Mem 64 → Prop) : Mem 64 → Prop :=
  if data = 0#64 then F else u64VecMem data capB ptrs ⋆ F

/-- Ownership side-condition for optional scratch buffer `(data, capB, ptrs)` over base `A`. -/
@[expose] def BufTok (A : AllocMap) (data : BitVec 64) (capB : Nat)
    (ptrs : List (BitVec 64)) : Prop :=
  data ≠ 0#64 → A data = none ∧ 16 ≤ capB ∧ 8 * ptrs.length ≤ capB ∧ capB < 2 ^ 64

theorem lkExtFramed_bufF {A : AllocMap} {data : BitVec 64} {capB : Nat}
    {ptrs : List (BitVec 64)} {F : Mem 64 → Prop}
    (hFr : LkExtFramed A F) (htok : BufTok A data capB ptrs) :
    LkExtFramed (bufA A data capB) (bufF data capB ptrs F) := by
  unfold bufA bufF
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd, ite_eq_left hd]; exact hFr
  · rw [ite_eq_right hd, ite_eq_right hd]
    exact lkExtFramed_insert (fun _ h => u64VecMem_mem_base (htok hd).2.1 h) hFr

theorem bufF_rd64 {P : Mem 64 → Prop}
    {data : BitVec 64} {capB : Nat} {ptrs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ bufF data capB ptrs F) m) (hd : data ≠ 0#64)
    {i : Nat} (hi : i < ptrs.length) :
    ∃ R, (cell64 (data + BitVec.ofNat 64 (i * 8)) ptrs[i] ⋆ R) m := by
  unfold bufF at hm; rw [ite_eq_right hd] at hm
  unfold u64VecMem at hm
  have hm' : (array64 data ptrs ⋆
      (region (data + BitVec.ofNat 64 (8 * ptrs.length)) (capB - 8 * ptrs.length) ⋆ P ⋆ F)) m := by
    fperm hm
  exact array64_frame_rd64 hm' i hi

theorem bufF_swap {d1 d2 : BitVec 64} {c1 c2 : Nat} {p1 p2 : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} :
    bufF d2 c2 p2 (bufF d1 c1 p1 F) m ↔ bufF d1 c1 p1 (bufF d2 c2 p2 F) m := by
  unfold bufF
  by_cases h1 : d1 = 0#64 <;> by_cases h2 : d2 = 0#64
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]
    constructor <;> intro h <;> fperm h

/-! ### Exact External-Refcount Accounting (`LkRcAcc`) & Worklist-Drop Soundness -/

/-- External reference-count multiset: `rcAdd1 R x` increments the external count at `x` by `1`. -/
@[expose] def rcAdd1 (R : BitVec 64 → Nat) (x : BitVec 64) : BitVec 64 → Nat :=
  fun p => R p + if p = x then 1 else 0

/-- Support (`0 < R p`) of external reference-count map `R`. -/
@[expose] def rcSupp (R : BitVec 64 → Nat) : BitVec 64 → Prop :=
  fun p => 0 < R p

theorem rcAdd1_comm (R : BitVec 64 → Nat) (x y : BitVec 64) :
    rcAdd1 (rcAdd1 R x) y = rcAdd1 (rcAdd1 R y) x := by
  funext p; unfold rcAdd1; omega

theorem rcAdd1_self_pos (R : BitVec 64 → Nat) (x : BitVec 64) : rcSupp (rcAdd1 R x) x := by
  unfold rcSupp rcAdd1; simp

theorem rcSupp_sub_add1 (R : BitVec 64 → Nat) (x : BitVec 64) :
    ∀ p, rcSupp R p → rcSupp (rcAdd1 R x) p := by
  intro p hp; unfold rcSupp rcAdd1 at *; omega

/-- Total internal incoming child-edge count into `q` from live objects listed in `addrs`. -/
@[expose] def lkInDeg (H : LkHeapMap) : List (BitVec 64) → BitVec 64 → Nat
  | [], _ => 0
  | p :: ps, q =>
    (match H p with | some o => o.pay.children.count q | none => 0) + lkInDeg H ps q

/-- Exact separation-logic reference-count accounting invariant (`LkRcAcc H addrs R`):
every live non-sticky object `p` in `H` has `m_rc ≥ inDeg(p) + R(p)` (`< 2^31`), so dropping any
owned handle `o` from `rcAdd1 R o` NEVER creates dangling pointers and NEVER frees any object in
`HeapReach H (rcSupp R)`! -/
@[expose] def LkRcAcc (H : LkHeapMap) (addrs : List (BitVec 64)) (R : BitVec 64 → Nat) : Prop :=
  addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
  ∀ p o, H p = some o →
    o.hdr.rc = lkRcStuckSt ∨
    (lkInDeg H addrs p + R p ≤ o.hdr.rc.toNat ∧ 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 2 ^ 31)

/-- Existential wrapper (`∃ addrs, LkRcAcc H addrs R`) for heap-indexed contracts. -/
@[expose] def LkRcInv (H : LkHeapMap) (R : BitVec 64 → Nat) : Prop :=
  ∃ addrs, LkRcAcc H addrs R


/-- Reachability preservation helper: `LkHeapLeOn (HeapReach H (rcSupp R)) H H'` implies
`LkHeapLeOn (HeapReach H (rcSupp R0)) H H'` for any `R0 ≤ R`. -/
theorem lkHeapLeOn_reach_weaken {H H' : LkHeapMap} {R1 R2 : BitVec 64 → Nat}
    (hle : ∀ p, R2 p ≤ R1 p) (hm : LkHeapLeOn (HeapReach H (rcSupp R1)) H H') :
    LkHeapLeOn (HeapReach H (rcSupp R2)) H H' :=
  LkHeapLeOn.anti (heapReach_mono_root fun p hp => Nat.lt_of_lt_of_le hp (hle p)) hm

theorem lkHeapLeOn_reach_trans {H1 H2 H3 : LkHeapMap} {R : BitVec 64 → Nat}
    (hnd1 : LkHeapNoDanglingH H1) (hR1 : ∀ p, rcSupp R p → LkLiveObjAtH H1 p)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R)) H2 H3) :
    LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H3 := by
  have hfp1 : LiveFootprint H1 (HeapReach H1 (rcSupp R)) := liveFootprint_reach hnd1 hR1
  have hsub : ∀ p, HeapReach H1 (rcSupp R) p → HeapReach H2 (rcSupp R) p :=
    heapReach_of_heapLeOn hfp1 h12 fun _ hp => TwoZoneReach.root hp
  exact LkHeapLeOn.trans h12 (LkHeapLeOn.anti hsub h23)

theorem rcAdd1_le_of_le {R1 R2 : BitVec 64 → Nat} (h : ∀ p, R1 p ≤ R2 p) (x : BitVec 64) :
    ∀ p, rcAdd1 R1 x p ≤ rcAdd1 R2 x p := fun p => by unfold rcAdd1; have := h p; omega

theorem rc_le_add1 (R : BitVec 64 → Nat) (x : BitVec 64) : ∀ p, R p ≤ rcAdd1 R x p :=
  fun p => by unfold rcAdd1; omega

theorem lkLiveObjAtH_of_rcReach {H : LkHeapMap} {R : BitVec 64 → Nat}
    (hnd : LkHeapNoDanglingH H) (hR : ∀ p, rcSupp R p → LkLiveObjAtH H p)
    {p : BitVec 64} (hp : HeapReach H (rcSupp R) p) : LkLiveObjAtH H p :=
  (liveFootprint_reach hnd hR).1 p hp

/-- Combined environment + caller root RC map (`R_env + R`), ensuring read-only `LkEnv` constant
roots and caller-owned handles both survive every `lk_dec` and recursive call (`[R2-P0-1]`). -/
@[expose] def rcFull (R_env R : BitVec 64 → Nat) : BitVec 64 → Nat :=
  fun p => R_env p + R p

/-- Reachability from combined environment (`cfg.R_env`) and caller (`R`) RC roots. -/
@[expose] def RcReach (cfg : WhnfRecCfg) (H : LkHeapMap) (R : BitVec 64 → Nat) :
    BitVec 64 → Prop :=
  HeapReach H (rcSupp (rcFull cfg.R_env R))

theorem rcFull_add1 (R_env R : BitVec 64 → Nat) (x : BitVec 64) :
    rcFull R_env (rcAdd1 R x) = rcAdd1 (rcFull R_env R) x := by
  funext p; unfold rcFull rcAdd1; dsimp only; split <;> omega

theorem rcFull_le_of_le (R_env : BitVec 64 → Nat) {R1 R2 : BitVec 64 → Nat}
    (h : ∀ p, R1 p ≤ R2 p) : ∀ p, rcFull R_env R1 p ≤ rcFull R_env R2 p :=
  fun p => Nat.add_le_add_left (h p) (R_env p)

theorem rcFSub {R_env : BitVec 64 → Nat} (R : BitVec 64 → Nat) (x : BitVec 64) :
    ∀ p, rcSupp (rcFull R_env R) p → rcSupp (rcFull R_env (rcAdd1 R x)) p := by
  intro p hp; rw [rcFull_add1]; exact rcSupp_sub_add1 (rcFull R_env R) x p hp

theorem rcReach_closed (cfg : WhnfRecCfg) (H : LkHeapMap) (R : BitVec 64 → Nat) :
    HeapClosed H (RcReach cfg H R) :=
  heapClosed_reach H (rcSupp (rcFull cfg.R_env R))

theorem rcReach_of_env {cfg : WhnfRecCfg} {H : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64}
    (h : HeapReach H (rcSupp cfg.R_env) p) : RcReach cfg H R p :=
  heapReach_mono_root (fun q hq => by unfold rcSupp rcFull at *; omega) p h

theorem rcReach_of_R {cfg : WhnfRecCfg} {H : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64}
    (h : HeapReach H (rcSupp R) p) : RcReach cfg H R p :=
  heapReach_mono_root (fun q hq => by unfold rcSupp rcFull at *; omega) p h

theorem rcReach_self_add1 {cfg : WhnfRecCfg} {H : LkHeapMap} {R : BitVec 64 → Nat} (x : BitVec 64) :
    RcReach cfg H (rcAdd1 R x) x :=
  rcReach_of_R (TwoZoneReach.root (rcAdd1_self_pos R x))

theorem rcReach_add1 {cfg : WhnfRecCfg} {H : LkHeapMap} {R : BitVec 64 → Nat} {x p : BitVec 64}
    (h : RcReach cfg H R p) : RcReach cfg H (rcAdd1 R x) p :=
  heapReach_mono_root (fun q hq => by unfold rcSupp rcFull rcAdd1 at *; omega) p h

theorem lkHeapLeOn_rcReach_weaken {cfg : WhnfRecCfg} {H H' : LkHeapMap} {R1 R2 : BitVec 64 → Nat}
    (hle : ∀ p, R2 p ≤ R1 p) (hm : LkHeapLeOn (RcReach cfg H R1) H H') :
    LkHeapLeOn (RcReach cfg H R2) H H' :=
  lkHeapLeOn_reach_weaken (rcFull_le_of_le cfg.R_env hle) hm

theorem lkHeapLeOn_rcReach_trans {cfg : WhnfRecCfg} {H1 H2 H3 : LkHeapMap} {R : BitVec 64 → Nat}
    (hnd1 : LkHeapNoDanglingH H1)
    (hR1 : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H1 p)
    (h12 : LkHeapLeOn (RcReach cfg H1 R) H1 H2)
    (h23 : LkHeapLeOn (RcReach cfg H2 R) H2 H3) :
    LkHeapLeOn (RcReach cfg H1 R) H1 H3 :=
  lkHeapLeOn_reach_trans hnd1 hR1 h12 h23

/-! ## 4. Guarded Heap-Indexed Lower-Layer Extern Bundle (`WhnfRecLowerExtH`) & CPS Helpers -/

/-- Core framed state, RC, tag/ctor, spine, and scratch-vector lower-layer externs (`Part 1`). -/
structure WhnfRecLowerCoreH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  -- Framed structural state & heap well-formedness invariants
  inv_wf : ∀ H R A Δ lps k F m, (invH H R A Δ lps k ⋆ F) m →
    cfg.env.CtxWF lps.length Δ.toVCtx ∧ LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapMpzWf H ∧
    LkRcInv H (rcFull cfg.R_env R) ∧ (∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H p)
  inv_ptrs : ∀ H R A Δ lps k F m, (invH H R A Δ lps k ⋆ F) m →
    ∃ R1 R2 R3 R4,
      (cell64 cfg.tc cfg.st ⋆ R1) m ∧ (cell64 cfg.st cfg.rt ⋆ R2) m ∧
      (cell64 (cfg.st + 8#64) cfg.pool ⋆ R3) m ∧ (cell64 (cfg.st + 16#64) cfg.envP ⋆ R4) m
  inv_err : ∀ H R A Δ lps k F m, (invH H R A Δ lps k ⋆ F) m →
    ∃ err Re, (cell (t := i32) (cfg.tc + 72#64) err ⋆ Re) m
  inv_rec_exit : ∀ H R A Δ lps k F m, (invH H R A Δ lps k ⋆ F) m →
    ∃ rd Re, (cell64 (cfg.tc + 48#64) rd ⋆ Re) m ∧
      ∀ m', (cell64 (cfg.tc + 48#64) (rd - 1#64) ⋆ Re) m' → (invH H R A Δ lps k ⋆ F) m'
  inv_nat_depth : ∀ H R A Δ lps k F m, (invH H R A Δ lps k ⋆ F) m →
    ∃ (nd : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (cfg.tc + 76#64) nd ⋆ Re) m ∧
      ∀ v m', (cell (t := i32) (cfg.tc + 76#64) v ⋆ Re) m' → (invH H R A Δ lps k ⋆ F) m'
  inv_nat_max : ∀ H R A Δ lps k F m, (invH H R A Δ lps k ⋆ F) m →
    ∃ maxSz Re, (cell64 (cfg.tc + 112#64) maxSz ⋆ Re) m
  -- Guarded RC & runtime/state externs
  inc_ok : ∀ H R A Δ lps k o F m (Q : Post []), (invH H R A Δ lps k ⋆ F) m →
    LkLiveObjAtH H o →
    (∀ m', (invH (H.incAtN o 1) (rcAdd1 R o) A Δ lps k ⋆ F) m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ H R A Δ lps k o F m (Q : Post [i32]),
    LkExtFramed A F → (invH H (rcAdd1 R o) A Δ lps k ⋆ F) m → LkLiveObjAtH H o →
    (∀ r H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (invH H' R A Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_dec" t2 [i32] (cfg.rt, o, ()) m Q (fun _ _ _ _ => False)
  dec_one_ok : ∀ H R A Δ lps k F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m →
    (∀ r m', (invH H R A Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_dec" t2 [i32] (cfg.rt, 1#64, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ H R A Δ lps k c e1 e2 nm F m (Q : Post []),
    (invH H R A Δ lps k ⋆ F) m →
    LkLiveObjAtH H e1 → LkLiveObjAtH H e2 → LkLiveObjAtH H nm →
    (∀ H' m', H ⊆_heap H' → (invH H' R A Δ lps k ⋆ F) m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (cfg.tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  mapInsert_ok : ∀ H R A Δ lps k kE kEVal v vVal F m (Q : Post [i32]),
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    LiveExprIn H kE kEVal → LiveExprIn H v vVal →
    (∀ r H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (invH H' R A Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_expr_map_insert" t5 [i32] (cfg.rt, cfg.pool, cfg.st + 88#64, kE, v, ()) m Q
      (fun _ _ _ _ => False)
  exprEqv_ok : ∀ H R A Δ lps k a aE b bE F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m → LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r m', (invH H R A Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_expr_eqv" t4 [i32] (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False)
  natSizeInBytes_ok : ∀ H R A Δ lps k n nVal F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveNatIn H n nVal →
    (∀ r, Q (r, ()) m) →
    Γext "lk_nat_size_in_bytes" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  checkNatSize_ok : ∀ H R A Δ lps k nb F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m →
    (∀ r m', (invH H R A Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_tc_check_nat_size" t2 [i32] (cfg.tc, nb, ()) m Q (fun _ _ _ _ => False)
  getCountArg_ok : ∀ H R A Δ lps k exp nExp F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveNatIn H exp nExp →
    (∀ r m', (invH H R A Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_tc_get_count_arg" t2 t1 (cfg.tc, exp, ()) m Q (fun _ _ _ _ => False)
  tag_ok : ∀ H R A Δ lps k e obj F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m → H e = some obj →
    Q (obj.hdr.tag.setWidth 32, ()) m →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  ctorGet_ok : ∀ H R A Δ lps k o obj objs sc idx F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → H o = some obj → obj.pay = .ctor objs sc →
    (hi : idx.toNat < objs.length) →
    Q (objs[idx.toNat]'hi, ()) m →
    Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False)
  -- Application-spine & slab-slack-framed `ScopedU64Vec` externs (`[P0-2]`)
  getAppFn_ok : ∀ H R A Δ lps k e eE F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveExprIn H e eE →
    (∀ hd, (∃ hdE args, eE = lkMkAppSpine hdE args ∧ LiveExprIn H hd hdE ∧
      HeapReach H (fun p => p = e) hd ∧ (∀ f a, hdE ≠ .app f a)) → Q (hd, ()) m) →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  getAppNumArgs_ok : ∀ H R A Δ lps k e eE F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveExprIn H e eE →
    (∀ n, (∃ hdE args, eE = lkMkAppSpine hdE args ∧ args.length = n.toNat ∧
      (∀ f a, hdE ≠ .app f a)) → Q (n, ()) m) →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_ok : ∀ H R A Δ lps k n F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m →
    (∀ raw m',
      (raw = 0#64 → (invH H R A Δ lps k ⋆ F) m') →
      (raw ≠ 0#64 → n.toNat ≤ 0x01000000 ∧ A raw = none ∧
        ∃ (capB : Nat) (old : List (BitVec 64)),
          16 ≤ capB ∧ 8 * n.toNat ≤ capB ∧ capB < 2 ^ 64 ∧ old.length = n.toNat ∧
          (invH H R (A.insert raw capB) Δ lps k ⋆ (u64VecMem raw capB old ⋆ F)) m') →
      Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (cfg.rt, 0#64, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFillFwd_ok : ∀ H R A Δ lps k e eE data capB n old F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ (u64VecMem data capB old ⋆ F)) m → LiveExprIn H e eE →
    old.length = n.toNat → n.toNat < 2 ^ 61 → 8 * n.toNat ≤ capB → capB < 2 ^ 64 →
    (∃ hdE argEs, eE = lkMkAppSpine hdE argEs ∧ argEs.length = n.toNat ∧
      (∀ f a, hdE ≠ .app f a)) →
    (∀ hd m',
      (∃ (hdE : LkExpr) (argEs : List LkExpr) (argPtrs : List (BitVec 64))
        (hlenE : argEs.length = n.toNat) (hlenP : argPtrs.length = n.toNat),
        eE = lkMkAppSpine hdE argEs ∧ (∀ f a, hdE ≠ .app f a) ∧ LiveExprIn H hd hdE ∧
        HeapReach H (fun p => p = e) hd ∧
        (∀ (i : Nat) (hi : i < n.toNat),
          LiveExprIn H (argPtrs[i]'(hlenP.symm ▸ hi)) (argEs[i]'(hlenE.symm ▸ hi)) ∧
          HeapReach H (fun p => p = e) (argPtrs[i]'(hlenP.symm ▸ hi))) ∧
        (invH H R A Δ lps k ⋆ (u64VecMem data capB argPtrs ⋆ F)) m') →
      Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_fwd" t3 t1 (e, data, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFillRev_ok : ∀ H R A Δ lps k e eE data capB n old F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ (u64VecMem data capB old ⋆ F)) m → LiveExprIn H e eE →
    old.length = n.toNat → n.toNat < 2 ^ 61 → 8 * n.toNat ≤ capB → capB < 2 ^ 64 →
    (∃ hdE argEs, eE = lkMkAppSpine hdE argEs ∧ argEs.length = n.toNat) →
    (∀ hd m',
      (∃ (hdE : LkExpr) (argEs : List LkExpr) (revPtrs : List (BitVec 64))
        (hlenE : argEs.length = n.toNat) (hlenP : revPtrs.length = n.toNat),
        eE = lkMkAppSpine hdE argEs ∧ LiveExprIn H hd hdE ∧
        HeapReach H (fun p => p = e) hd ∧
        (∀ (i : Nat) (hi : i < n.toNat),
          LiveExprIn H (revPtrs[n.toNat - 1 - i]'(by omega)) (argEs[i]'(hlenE.symm ▸ hi)) ∧
          HeapReach H (fun p => p = e) (revPtrs[n.toNat - 1 - i]'(by omega))) ∧
        (invH H R A Δ lps k ⋆ (u64VecMem data capB revPtrs ⋆ F)) m') →
      Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_rev" t3 t1 (e, data, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFree_ok : ∀ H R A Δ lps k data capB ptrs F m (Q : Post []),
    BufTok A data capB ptrs →
    (invH H R (bufA A data capB) Δ lps k ⋆ bufF data capB ptrs F) m →
    (∀ m', (invH H R A Δ lps k ⋆ F) m' → Q () m') →
    Γext "lk_tc_u64_vec_free" t2 [] (cfg.rt, data, ()) m Q (fun _ _ _ _ => False)

/-- Full guarded heap-indexed lower-layer extern bundle extending `WhnfRecLowerCoreH` with
environment, declaration-accessor, list/nat, and expression-builder externs (`Part 2`). -/
structure WhnfRecLowerExtH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop extends WhnfRecLowerCoreH cfg invH Γext where
  -- Environment lookup, name equality, & `ConstInfo`/`*Val`/`RecRule` accessors
  envFindRt_ok : ∀ H R A Δ lps k nm nmN F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveNameIn H nm nmN →
    (∀ ci H' m', H ⊆_heap H' → (invH H' R A Δ lps k ⋆ F) m' →
      (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nmN ∧
        cfg.lkenv.find? nmN = some ciV ∧ HeapReach H' (rcSupp cfg.R_env) ci) →
      Q (ci, ()) m') →
    Γext "lk_env_find_rt" t4 t1 (cfg.rt, cfg.pool, cfg.envP, nm, ()) m Q (fun _ _ _ _ => False)
  nameEq_ok : ∀ H R A Δ lps k a b aN bN F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m → LiveNameIn H a aN → LiveNameIn H b bN →
    (∀ r, (r ≠ 0#32 → aN = bN) → Q (r, ()) m) →
    Γext "lk_name_eq" t3 [i32] (cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False)
  cinfoIsCtor_ok : ∀ H R A Δ lps k ci ciV F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m → LiveCInfoIn H ci ciV →
    (∀ r, (r ≠ 0#32 → ∃ cv, ciV = .ctorInfo cv) → Q (r, ()) m) →
    Γext "lk_cinfo_is_ctor" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsInduct_ok : ∀ H R A Δ lps k ci ciV F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m → LiveCInfoIn H ci ciV →
    (∀ r, (r ≠ 0#32 → ∃ iv, ciV = .inductInfo iv) → Q (r, ()) m) →
    Γext "lk_cinfo_is_induct" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsRec_ok : ∀ H R A Δ lps k ci ciV F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m → LiveCInfoIn H ci ciV →
    (∀ r, (r ≠ 0#32 → ∃ rv, ciV = .recInfo rv) → Q (r, ()) m) →
    Γext "lk_cinfo_is_rec" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoVal_ok : ∀ H R A Δ lps k ci ciV F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveCInfoIn H ci ciV →
    (∀ v, HeapReach H (fun p => p = ci) v →
      (∀ cv, ciV = .ctorInfo cv → LiveCtorValIn H v cv) →
      (∀ iv, ciV = .inductInfo iv → LiveInductValIn H v iv) →
      (∀ rv, ciV = .recInfo rv → LiveRecValIn H v rv) → Q (v, ()) m) →
    Γext "lk_cinfo_val" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoLparams_ok : ∀ H R A Δ lps k ci ciV F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveCInfoIn H ci ciV →
    (∀ lp, LiveLpsIn H lp ciV.toConstantVal.levelParams → HeapReach H (fun p => p = ci) lp →
      Q (lp, ()) m) →
    Γext "lk_cinfo_lparams" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cvalName_ok : ∀ H R A Δ lps k cvP cv F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveCValIn H cvP cv →
    (∀ nmP, LiveNameIn H nmP cv.name → HeapReach H (fun p => p = cvP) nmP → Q (nmP, ()) m) →
    Γext "lk_cval_name" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  ctorValInduct_ok : ∀ H R A Δ lps k cvP cv F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveCtorValIn H cvP cv →
    (∀ nmP, LiveNameIn H nmP cv.induct → HeapReach H (fun p => p = cvP) nmP → Q (nmP, ()) m) →
    Γext "lk_ctor_val_induct" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  ctorValNparams_ok : ∀ H R A Δ lps k cvP cv F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveCtorValIn H cvP cv →
    (∀ npP, LiveNatIn H npP cv.numParams → Q (npP, ()) m) →
    Γext "lk_ctor_val_nparams" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  ctorValNfields_ok : ∀ H R A Δ lps k cvP cv F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveCtorValIn H cvP cv →
    (∀ nfP, LiveNatIn H nfP cv.numFields → Q (nfP, ()) m) →
    Γext "lk_ctor_val_nfields" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  inductValCtors_ok : ∀ H R A Δ lps k ivP iv F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveInductValIn H ivP iv →
    (∀ cs, LiveLpsIn H cs iv.ctors → HeapReach H (fun p => p = ivP) cs →
      (cs ≠ 0#64 → (cs &&& 1#64) = 0#64 → ∃ c0 rest, iv.ctors = c0 :: rest) → Q (cs, ()) m) →
    Γext "lk_induct_val_ctors" t1 t1 (ivP, ()) m Q (fun _ _ _ _ => False)
  inductValHasEta_ok : ∀ H R A Δ lps k ivP iv F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m → LiveInductValIn H ivP iv →
    (∀ r, (r ≠ 0#32 → iv.hasEta = true) → Q (r, ()) m) →
    Γext "lk_induct_val_has_eta" t1 [i32] (ivP, ()) m Q (fun _ _ _ _ => False)
  inductValHasLargeElim_ok : ∀ H R A Δ lps k ivP iv F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m → LiveInductValIn H ivP iv →
    (∀ r, Q (r, ()) m) →
    Γext "lk_induct_val_has_large_elim" t1 [i32] (ivP, ()) m Q (fun _ _ _ _ => False)
  recValRules_ok : ∀ H R A Δ lps k rvP rv F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveRecValIn H rvP rv →
    (∀ rs, Q (rs, ()) m) →
    Γext "lk_rec_val_rules" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValGetMajorInduct_ok : ∀ H R A Δ lps k rvP rv F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveRecValIn H rvP rv →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1 →
    (∀ nmP, LiveNameIn H nmP (lkRecMajorInductName rv) →
      (isTaggedScalar nmP = true ∨ HeapReach H (fun p => p = rvP) nmP) →
      Q (nmP, ()) m) →
    Γext "lk_rec_val_get_major_induct" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValGetMajorIdx_ok : ∀ H R A Δ lps k rvP rv F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveRecValIn H rvP rv →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1 →
    (∀ idx, idx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices →
      Q (idx, ()) m) →
    Γext "lk_rec_val_get_major_idx" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValK_ok : ∀ H R A Δ lps k rvP rv F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m → LiveRecValIn H rvP rv →
    (∀ r, (r ≠ 0#32 → rv.k = true) → Q (r, ()) m) →
    Γext "lk_rec_val_k" t1 [i32] (rvP, ()) m Q (fun _ _ _ _ => False)
  recValNparams_ok : ∀ H R A Δ lps k rvP rv F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveRecValIn H rvP rv →
    (∀ npP, LiveNatIn H npP rv.numParams → Q (npP, ()) m) →
    Γext "lk_rec_val_nparams" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValNmotives_ok : ∀ H R A Δ lps k rvP rv F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveRecValIn H rvP rv →
    (∀ nmP, LiveNatIn H nmP rv.numMotives → Q (nmP, ()) m) →
    Γext "lk_rec_val_nmotives" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValNminors_ok : ∀ H R A Δ lps k rvP rv F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveRecValIn H rvP rv →
    (∀ nmiP, LiveNatIn H nmiP rv.numMinors → Q (nmiP, ()) m) →
    Γext "lk_rec_val_nminors" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recRuleNfields_ok : ∀ H R A Δ lps k rP rV F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveRecRuleIn H rP rV →
    (∀ nfP, LiveNatIn H nfP rV.nfields → Q (nfP, ()) m) →
    Γext "lk_rec_rule_nfields" t1 t1 (rP, ()) m Q (fun _ _ _ _ => False)
  recRuleRhs_ok : ∀ H R A Δ lps k rP rV F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveRecRuleIn H rP rV →
    (∀ rhsP, LiveExprIn H rhsP rV.rhs → HeapReach H (fun p => p = rP) rhsP → Q (rhsP, ()) m) →
    Γext "lk_rec_rule_rhs" t1 t1 (rP, ()) m Q (fun _ _ _ _ => False)
  getRecRuleFor_ok : ∀ H R A Δ lps k rvP rv maj majE F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveRecValIn H rvP rv → LiveExprIn H maj majE →
    (∀ rP H' m', H ⊆_heap H' → (invH H' R A Δ lps k ⋆ F) m' →
      (rP ≠ 0#64 → ∃ rV us args, LiveRecRuleIn H' rP rV ∧ rV ∈ rv.rules ∧
        HeapReach H' (fun p => p = rvP) rP ∧
        majE = lkMkAppSpine (.const rV.ctor us) args) → Q (rP, ()) m') →
    Γext "lk_tc_get_rec_rule_for" t3 t1 (cfg.tc, rvP, maj, ()) m Q (fun _ _ _ _ => False)
  isCtorApp_ok : ∀ H R A Δ lps k e eE F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m → LiveExprIn H e eE →
    (∀ r H' m', H ⊆_heap H' → (invH H' R A Δ lps k ⋆ F) m' → Q (r, ()) m') →
    Γext "lk_tc_is_constructor_app" t2 [i32] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)
  isQuotName_ok : ∀ H R A Δ lps k nm nmN F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m → LiveNameIn H nm nmN →
    (∀ r,
      (r = 1#32 → nmN = lkStrName2 "Quot" "mk") →
      (r = 2#32 → nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 → nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m) →
    Γext "lk_tc_is_quot_name" t1 [i32] (nm, ()) m Q (fun _ _ _ _ => False)
  -- `List`, `Nat`, `String`, & `Expr` builder externs
  listHead_ok : ∀ H R A Δ lps k xs c0 rest F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveLpsIn H xs (c0 :: rest) →
    (∀ h, LiveNameIn H h c0 → HeapReach H (fun p => p = xs) h → Q (h, ()) m) →
    Γext "lk_list_head" t1 t1 (xs, ()) m Q (fun _ _ _ _ => False)
  listLength_ok : ∀ H R A Δ lps k xs F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m →
    ((∃ lps0, LiveLpsIn H xs lps0 ∧ lps0.length < 2 ^ 64) ∨
     (∃ us0, LiveLvlsIn H xs us0 ∧ us0.length < 2 ^ 64)) →
    (∀ n,
      (∀ lps0, LiveLpsIn H xs lps0 → lps0.length < 2 ^ 64 → n.toNat = lps0.length) →
      (∀ us0, LiveLvlsIn H xs us0 → us0.length < 2 ^ 64 → n.toNat = us0.length) → Q (n, ()) m) →
    Γext "lk_list_length" t1 t1 (xs, ()) m Q (fun _ _ _ _ => False)
  natToU64Sat_ok : ∀ H R A Δ lps k np n F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveNatIn H np n →
    (∀ r,
      (r ≠ 0xFFFFFFFFFFFFFFFF#64 → r.toNat = n) ∧
      (n < 2 ^ 64 - 1 → r.toNat = n) → Q (r, ()) m) →
    Γext "lk_nat_to_u64_sat" t1 t1 (np, ()) m Q (fun _ _ _ _ => False)
  box_ok : ∀ H R A Δ lps k i F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → i.toNat < 2 ^ 63 →
    (∀ b, LiveNatIn H b i.toNat → isTaggedScalar b = true → Q (b, ()) m) →
    Γext "lk_box" t1 t1 (i, ()) m Q (fun _ _ _ _ => False)
  exprToNatVal_ok : ∀ H R A Δ lps k e eE F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveExprIn H e eE →
    (∀ v,
      (v ≠ 0#64 → ∃ n : Nat, LiveNatIn H v n ∧
        (isTaggedScalar v = true ∨ HeapReach H (fun p => p = e) v) ∧
        ∀ e', TrExprS cfg.env cfg.lkenv lps Δ eE e' → e' = trNatLit n) → Q (v, ()) m) →
    Γext "lk_expr_to_nat_val" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  nameIsNatOp_ok : ∀ H R A Δ lps k fnm nm F m (Q : Post [i32]),
    (invH H R A Δ lps k ⋆ F) m → LiveNameIn H fnm nm →
    (∀ op,
      (op = 1#32 → nm = lkStrName2 "Nat" "succ") →
      (op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
       op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 15#32 → LkNatBinOpMatch nm op) →
      (op = 8#32 → nm = lkStrName2 "Nat" "pow") →
      (op = 9#32 ∨ op = 10#32 → LkNatPredMatch nm op) →
      (op = 14#32 → nm = lkStrName2 "Nat" "shiftLeft") → Q (op, ()) m) →
    Γext "lk_name_is_nat_op" t1 [i32] (fnm, ()) m Q (fun _ _ _ _ => False)
  reduceNatBinop_ok : ∀ H R A Δ lps k op v1 v2 n1 n2 F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveNatIn H v1 n1 → LiveNatIn H v2 n2 →
    (∀ r H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (r = 0#64 → (invH H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' r (.lit (.natVal (lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' r (.const (if lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
            else lkStrName2 "Bool" "false") []))) → Q (r, ()) m') →
    Γext "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] t1
      (cfg.rt, cfg.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False)
  natSucc_ok : ∀ H R A Δ lps k v0 n F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveNatIn H v0 n →
    (∀ v1 H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (v1 = 0#64 → (invH H' R A Δ lps k ⋆ F) m') →
      (v1 ≠ 0#64 → (invH H' (rcAdd1 R v1) A Δ lps k ⋆ F) m' ∧ LiveNatIn H' v1 (n + 1)) →
      Q (v1, ()) m') →
    Γext "lk_nat_succ" t3 t1 (cfg.rt, cfg.pool, v0, ()) m Q (fun _ _ _ _ => False)
  litMkNat_ok : ∀ H R A Δ lps k v n F m (Q : Post t1),
    LkExtFramed A F → (invH H (rcAdd1 R v) A Δ lps k ⋆ F) m → LiveNatIn H v n →
    (∀ lit H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (lit = 0#64 → (invH H' R A Δ lps k ⋆ F) m') →
      (lit ≠ 0#64 → (invH H' (rcAdd1 R lit) A Δ lps k ⋆ F) m' ∧ LiveLitIn H' lit (.natVal n)) →
      Q (lit, ()) m') →
    Γext "lk_lit_mk_nat" t2 t1 (cfg.rt, v, ()) m Q (fun _ _ _ _ => False)
  exprMkLit_ok : ∀ H R A Δ lps k lit l F m (Q : Post t1),
    LkExtFramed A F → (invH H (rcAdd1 R lit) A Δ lps k ⋆ F) m → LiveLitIn H lit l →
    (∀ e H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (e = 0#64 → (invH H' R A Δ lps k ⋆ F) m') →
      (e ≠ 0#64 → (invH H' (rcAdd1 R e) A Δ lps k ⋆ F) m' ∧ LiveExprIn H' e (.lit l)) →
      Q (e, ()) m') →
    Γext "lk_expr_mk_lit" t2 t1 (cfg.rt, lit, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_ok : ∀ H R A Δ lps k e eE F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveExprIn H e eE →
    (∀ r H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (r = 0#64 → (invH H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
        ∀ e' Aty, TrExprS cfg.env cfg.lkenv lps Δ eE e' →
          cfg.env.HasType lps.length Δ.toVCtx e' Aty →
          ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
            cfg.env.IsDefEq lps.length Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') →
    Γext "lk_str_lit_to_ctor" t2 t1 (cfg.rt, e, ()) m Q (fun _ _ _ _ => False)
  natLitToCtor_ok : ∀ H R A Δ lps k e eE F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m → LiveExprIn H e eE →
    (∀ r H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (r = 0#64 → (invH H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
        ∀ e' Aty, TrExprS cfg.env cfg.lkenv lps Δ eE e' →
          cfg.env.HasType lps.length Δ.toVCtx e' Aty →
          ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
            cfg.env.IsDefEq lps.length Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') →
    Γext "lk_nat_lit_to_ctor" t3 t1 (cfg.rt, cfg.pool, e, ()) m Q (fun _ _ _ _ => False)
  exprMkConst_ok : ∀ H R A Δ lps k nm nmN lvls us F m (Q : Post t1),
    LkExtFramed A F → (invH H (rcAdd1 (rcAdd1 R nm) lvls) A Δ lps k ⋆ F) m →
    LiveNameIn H nm nmN → LiveLvlsIn H lvls us →
    (∀ r H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (r = 0#64 → (invH H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧ LiveExprIn H' r (.const nmN us)) →
      Q (r, ()) m') →
    Γext "lk_expr_mk_const" t3 t1 (cfg.rt, nm, lvls, ()) m Q (fun _ _ _ _ => False)
  exprMkApp_ok : ∀ H R A Δ lps k f a fE aE F m (Q : Post t1),
    LkExtFramed A F → (invH H (rcAdd1 (rcAdd1 R f) a) A Δ lps k ⋆ F) m →
    LiveExprIn H f fE → LiveExprIn H a aE →
    (∀ r H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (r = 0#64 → (invH H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧ LiveExprIn H' r (.app fE aE)) →
      Q (r, ()) m') →
    Γext "lk_expr_mk_app" t3 t1 (cfg.rt, f, a, ()) m Q (fun _ _ _ _ => False)
  exprMkProj_ok : ∀ H R A Δ lps k nm nmN idxP idx e eE F m (Q : Post t1),
    LkExtFramed A F → (invH H (rcAdd1 (rcAdd1 R nm) e) A Δ lps k ⋆ F) m →
    LiveNameIn H nm nmN → LiveNatIn H idxP idx → isTaggedScalar idxP = true →
    LiveExprIn H e eE →
    (∀ r H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (r = 0#64 → (invH H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
        LiveExprIn H' r (.proj nmN idx eE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (cfg.rt, nm, idxP, e, ()) m Q (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ H R A Δ lps k fn fnE data capB (ptrs : List (BitVec 64))
      (argEs : List LkExpr) start cnt F m (Q : Post t1),
    LkExtFramed A (bufF data capB ptrs F) →
    (invH H (rcAdd1 R fn) A Δ lps k ⋆ bufF data capB ptrs F) m →
    (data = 0#64 → argEs = []) → LiveExprIn H fn fnE →
    (hplen : ptrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length), LiveExprIn H (ptrs[i]'(hplen.symm ▸ hi)) argEs[i]) →
    start.toNat + cnt.toNat ≤ argEs.length →
    (∀ r H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (r = 0#64 → (invH H' R A Δ lps k ⋆ bufF data capB ptrs F) m') →
      (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ bufF data capB ptrs F) m' ∧
        LiveExprIn H' r (lkMkAppSpine fnE ((argEs.drop start.toNat).take cnt.toNat))) →
      Q (r, ()) m') →
    Γext "lk_tc_mk_app_slice" t5 t1 (cfg.rt, fn, data, start, cnt, ()) m Q (fun _ _ _ _ => False)
  applyRevArgs_ok : ∀ H R A Δ lps k fn fnE data capB (revPtrs : List (BitVec 64))
      (argEs : List LkExpr) (cnt : BitVec 64) F m (Q : Post t1),
    LkExtFramed A (u64VecMem data capB revPtrs ⋆ F) →
    (invH H (rcAdd1 R fn) A Δ lps k ⋆ (u64VecMem data capB revPtrs ⋆ F)) m →
    LiveExprIn H fn fnE →
    (hrlen : revPtrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i]) →
    cnt.toNat ≤ argEs.length →
    (∀ r H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (r = 0#64 → (invH H' R A Δ lps k ⋆ (u64VecMem data capB revPtrs ⋆ F)) m') →
      (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ (u64VecMem data capB revPtrs ⋆ F)) m' ∧
        LiveExprIn H' r (lkMkAppSpine fnE (argEs.drop (argEs.length - cnt.toNat)))) →
      Q (r, ()) m') →
    Γext "lk_apply_rev_args" t4 t1 (cfg.rt, fn, data, cnt, ()) m Q (fun _ _ _ _ => False)
  exprInstantiate_ok : ∀ H R A Δ lps k body bodyE (doms : List VExpr) (body' : VExpr)
      (mCnt data : BitVec 64) (capB : Nat) (revPtrs : List (BitVec 64)) (argEs : List LkExpr)
      (argVs : List VExpr) F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ (u64VecMem data capB revPtrs ⋆ F)) m →
    LiveExprIn H body bodyE →
    (hrlen : revPtrs.length = argEs.length) → (hvlen : argVs.length = argEs.length) →
    doms.length = mCnt.toNat → mCnt.toNat ≤ argEs.length →
    (∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i] ∧
      TrExprS cfg.env cfg.lkenv lps Δ argEs[i] (argVs[i]'(hvlen.symm ▸ hi))) →
    TrExprS cfg.env cfg.lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE body' →
    (∀ r H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (r = 0#64 → (invH H' R A Δ lps k ⋆ (u64VecMem data capB revPtrs ⋆ F)) m') →
      (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ (u64VecMem data capB revPtrs ⋆ F)) m' ∧
        denVOfH cfg.env cfg.lkenv lps H' Δ r (body'.instList (argVs.take mCnt.toNat))) →
      Q (r, ()) m') →
    Γext "lk_expr_instantiate" t4 t1
      (cfg.rt, body, mCnt, data + BitVec.ofNat 64 ((argEs.length - mCnt.toNat) * 8), ()) m Q
      (fun _ _ _ _ => False)
  exprInstLparams_ok : ∀ H R A Δ lps k e eE lpsP lps0 usP us F m (Q : Post t1),
    (invH H R A Δ lps k ⋆ F) m →
    LiveExprIn H e eE → LiveLpsIn H lpsP lps0 → LiveLvlsIn H usP us →
    lkExprLevelsReduced eE → lkExprLevelsDepthLt eE (2 ^ 63) →
    (∀ v ∈ us, v.getOffset < 2 ^ 63) →
    (∀ r H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (r = 0#64 → (invH H' R A Δ lps k ⋆ F) m') →
      (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
        LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (cfg.rt, cfg.pool, e, lpsP, usP, ()) m Q
      (fun _ _ _ _ => False)

end

/-! ## 5. Reusable Heap-Indexed CPS Combinator Lemmas & Callee Contracts -/

private theorem ext_mem_by_anyW (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩
  rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
  exact he

public section

theorem cCall_of_extSub {Γext Γc : Env} (hext : ExtSub Γext Γc)
    {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall Γc nm as bs xs cont m :=
  ⟨cont, hext (Extern.mk nm as bs) (ext_mem_by_anyW _ hex) xs m cont _ h, fun _ _ hq => hq⟩

/-! ### Derived Typed `tag_ok` & `ctorGet_ok` Helpers -/

theorem wTagExprH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k e eE F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (he : LiveExprIn H e eE)
    (hc : ∀ t,
      (t = 4#32 → ∃ nm us, eE = .const nm us) →
      (t = 6#32 → ∃ nm dom b bi, eE = .lam nm dom b bi) →
      (t = 9#32 → ∃ l, eE = .lit l) → cont t m) :
    cTag Γc e cont m := by
  obtain ⟨o, ho⟩ := liveExprIn_heap_some he
  refine cCall_of_extSub hext (hl.tag_ok H R A Δ lps k e o F m _ hm ho ?_) (by decide)
  have htg : ∀ tag objs sc, LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
      o.hdr.tag.toNat = tag :=
    fun tag objs sc hcz => by
      rcases hcz with ⟨_, _, ⟨o', ho', ht, _, _⟩ | ⟨_, hp, _⟩⟩
      · rw [ho] at ho'; cases ho'; exact ht
      · cases hp
  have hEq : ∀ n, o.hdr.tag.setWidth 32 = BitVec.ofNat 32 n → n < 256 → o.hdr.tag.toNat = n := by
    intro n heq hn
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by have := o.hdr.tag.isLt; omega)] at h1
    exact h1
  refine hc (o.hdr.tag.setWidth 32) (fun h4 => ?_) (fun h6 => ?_) (fun h9 => ?_)
  · have ht4 := hEq 4 h4 (by decide)
    cases eE with
    | const nm us => exact ⟨nm, us, rfl⟩
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases he with ⟨_, hcz, _⟩; have := htg _ _ _ hcz; omega
    | app _ _ | mdata _ _ => rcases he with ⟨_, _, hcz, _⟩; have := htg _ _ _ hcz; omega
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hcz, _⟩; have := htg _ _ _ hcz; omega
    | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hcz, _⟩; have := htg _ _ _ hcz; omega
  · have ht6 := hEq 6 h6 (by decide)
    cases eE with
    | lam nm d b bi => exact ⟨nm, d, b, bi, rfl⟩
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases he with ⟨_, hcz, _⟩; have := htg _ _ _ hcz; omega
    | const _ _ | app _ _ | mdata _ _ =>
      rcases he with ⟨_, _, hcz, _⟩; have := htg _ _ _ hcz; omega
    | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hcz, _⟩; have := htg _ _ _ hcz; omega
    | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hcz, _⟩; have := htg _ _ _ hcz; omega
  · have ht9 := hEq 9 h9 (by decide)
    cases eE with
    | lit l => exact ⟨l, rfl⟩
    | bvar _ | fvar _ | mvar _ | sort _ =>
      rcases he with ⟨_, hcz, _⟩; have := htg _ _ _ hcz; omega
    | const _ _ | app _ _ | mdata _ _ =>
      rcases he with ⟨_, _, hcz, _⟩; have := htg _ _ _ hcz; omega
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hcz, _⟩; have := htg _ _ _ hcz; omega
    | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hcz, _⟩; have := htg _ _ _ hcz; omega

theorem wTagLitH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k lit l F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (hlit : LiveLitIn H lit l)
    (hc : ∀ t, (t = 0#32 → ∃ n, l = .natVal n) → (t = 1#32 → ∃ bs, l = .strVal bs) → cont t m) :
    cTag Γc lit cont m := by
  obtain ⟨o, ho⟩ := liveLitIn_heap_some hlit
  refine cCall_of_extSub hext (hl.tag_ok H R A Δ lps k lit o F m _ hm ho ?_) (by decide)
  have hEq : ∀ n, o.hdr.tag.setWidth 32 = BitVec.ofNat 32 n → n < 256 → o.hdr.tag.toNat = n := by
    intro n heq hn
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by have := o.hdr.tag.isLt; omega)] at h1; exact h1
  refine hc (o.hdr.tag.setWidth 32) (fun h0 => ?_) (fun h1 => ?_)
  · cases l with
    | natVal n => exact ⟨n, rfl⟩
    | strVal _ =>
      rcases hlit with ⟨_, ⟨_, _, ⟨o', ho', ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · rw [ho] at ho'; cases ho'; have := hEq 0 h0 (by decide); omega
      · cases hp
  · cases l with
    | strVal bs => exact ⟨bs, rfl⟩
    | natVal _ =>
      rcases hlit with ⟨_, ⟨_, _, ⟨o', ho', ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · rw [ho] at ho'; cases ho'; have := hEq 1 h1 (by decide); omega
      · cases hp

private theorem ctor_of_twoZone {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ o, H p = some o ∧ o.pay = .ctor objs sc := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hpe, _⟩⟩
  · exact ⟨o, ho, hp⟩
  · cases hpe

theorem wGetLitH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k e l F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (he : LiveExprIn H e (.lit l))
    (hc : ∀ v, LiveLitIn H v l → HeapReach H (fun p => p = e) v → cont v m) :
    cGet Γc e 0#32 cont m := by
  rcases he with ⟨lp, hcz, hlp⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone hcz
  exact cCall_of_extSub hext (hl.ctorGet_ok H R A Δ lps k e o [lp] _ 0#32 F m _ hm ho hpay
    (by simp) (hc lp hlp (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨_, _, _, hcz, by simp⟩)))) (by decide)

theorem wGetLitNatH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k lit n F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (hlit : LiveLitIn H lit (.natVal n))
    (hc : ∀ v, LiveNatIn H v n → cont v m) :
    cGet Γc lit 0#32 cont m := by
  rcases hlit with ⟨np, hcz, hnp⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone hcz
  exact cCall_of_extSub hext (hl.ctorGet_ok H R A Δ lps k lit o [np] _ 0#32 F m _ hm ho hpay
    (by simp) (hc np hnp)) (by decide)

theorem wGetAppFnH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k e f a F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (he : LiveExprIn H e (.app f a))
    (hc : ∀ fp, LiveExprIn H fp f → HeapReach H (fun p => p = e) fp → cont fp m) :
    cGet Γc e 0#32 cont m := by
  rcases he with ⟨fp, ap, hcz, hfp, _⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone hcz
  exact cCall_of_extSub hext (hl.ctorGet_ok H R A Δ lps k e o [fp, ap] _ 0#32 F m _ hm ho hpay
    (by simp) (hc fp hfp (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨_, _, _, hcz, by simp⟩)))) (by decide)

theorem wGetAppArgH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k e f a F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (he : LiveExprIn H e (.app f a))
    (hc : ∀ ap, LiveExprIn H ap a → HeapReach H (fun p => p = e) ap → cont ap m) :
    cGet Γc e 1#32 cont m := by
  rcases he with ⟨fp, ap, hcz, _, hap⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone hcz
  exact cCall_of_extSub hext (hl.ctorGet_ok H R A Δ lps k e o [fp, ap] _ 1#32 F m _ hm ho hpay
    (by simp) (hc ap hap (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨_, _, _, hcz, by simp⟩)))) (by decide)

theorem wGetConstNmH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k e nm us F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (he : LiveExprIn H e (.const nm us))
    (hc : ∀ nmP, LiveNameIn H nmP nm → HeapReach H (fun p => p = e) nmP → cont nmP m) :
    cGet Γc e 0#32 cont m := by
  rcases he with ⟨nmP, lvlsP, hcz, hnm, _, _⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone hcz
  exact cCall_of_extSub hext (hl.ctorGet_ok H R A Δ lps k e o [nmP, lvlsP] _ 0#32 F m _ hm ho hpay
    (by simp) (hc nmP hnm (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨_, _, _, hcz, by simp⟩)))) (by decide)

theorem wGetConstLvlsH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k e nm us F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (he : LiveExprIn H e (.const nm us))
    (hc : ∀ lvlsP, LiveLvlsIn H lvlsP us → HeapReach H (fun p => p = e) lvlsP →
      ((lvlsP &&& 1#64) ≠ 0#64 → us = []) → cont lvlsP m) :
    cGet Γc e 1#32 cont m := by
  rcases he with ⟨nmP, lvlsP, hcz, _, hus, _⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone hcz
  refine cCall_of_extSub hext (hl.ctorGet_ok H R A Δ lps k e o [nmP, lvlsP] _ 1#32 F m _ hm ho hpay
    (by simp) (hc lvlsP hus
      (TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨_, _, _, hcz, by simp⟩)) fun hodd => ?_))
    (by decide)
  cases us with
  | nil => rfl
  | cons _ _ =>
    rcases hus with ⟨_, _, ⟨_, hns, _⟩, _, _⟩
    unfold isTaggedScalar at hns; exact absurd (by simpa using hns) hodd

theorem wGetLamBodyH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k e nm dom b bi F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (he : LiveExprIn H e (.lam nm dom b bi))
    (hc : ∀ bP, LiveExprIn H bP b → HeapReach H (fun p => p = e) bP → cont bP m) :
    cGet Γc e 2#32 cont m := by
  rcases he with ⟨nmP, domP, bP, hcz, _, _, hb⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone hcz
  exact cCall_of_extSub hext (hl.ctorGet_ok H R A Δ lps k e o [nmP, domP, bP] _ 2#32 F m _ hm
    ho hpay (by simp) (hc bP hb (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨_, _, _, hcz, by simp⟩)))) (by decide)

theorem wGetInductCValH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k ivP iv F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (hiv : LiveInductValIn H ivP iv)
    (hc : ∀ cvP, LiveCValIn H cvP iv.toConstantVal →
      HeapReach H (fun p => p = ivP) cvP → cont cvP m) :
    cGet Γc ivP 0#32 cont m := by
  rcases iv with ⟨cv, np, ni, all, ctors, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
  rcases hiv with ⟨_, cvP, npp, nip, ap, cp, nnp, hcz, hcv, _⟩
  obtain ⟨o, ho, hpay⟩ := ctor_of_twoZone hcz
  exact cCall_of_extSub hext (hl.ctorGet_ok H R A Δ lps k ivP o [cvP, npp, nip, ap, cp, nnp] _ 0#32
    F m _ hm ho hpay (by simp)
    (hc cvP hcv (TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨_, _, _, hcz, by simp⟩))))
    (by decide)

theorem wFailH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k c e1 e2 nm F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hc : ∀ ec H' m', H ⊆_heap H' → (invH H' R A Δ lps k ⋆ F) m' → cont ec m') :
    mTcFail Γc cfg.tc c e1 e2 nm cont m := by
  refine cCall_of_extSub hext (hl.setErr_ok H R A Δ lps k c e1 e2 nm F m _ hm he1 he2 hnm
    fun H1 m1 hle hm1 => ?_) (by decide)
  obtain ⟨err, Re, hme⟩ := hl.inv_err H1 R A Δ lps k F m1 hm1
  exact ⟨err, Re, hme, hc _ H1 m1 hle hm1⟩

theorem wErrCodeH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k fb F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m)
    (hc : ∀ ec H' m', H ⊆_heap H' → (invH H' R A Δ lps k ⋆ F) m' → cont ec m') :
    mTcErrCode Γc cfg.tc fb cont m := by
  obtain ⟨err, Re, hme⟩ := hl.inv_err H R A Δ lps k F m hm
  refine ⟨err, Re, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hc err H m (LkHeapLe.refl H) hm
  · rw [ite_eq_right he]
    exact wFailH hext hl hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hc

theorem wAdoptExprH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k raw F m onErr onOk}
    (h0 : raw = 0#64 → (invH H R A Δ lps k ⋆ F) m)
    (herr : ∀ ec H' m', H ⊆_heap H' → (invH H' R A Δ lps k ⋆ F) m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptExpr Γc cfg.tc raw onErr onOk m := by
  dsimp only [mAdoptExpr]
  by_cases hr : raw = 0#64
  · rw [ite_eq_left hr]
    exact wFailH hext hl (h0 hr) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) herr
  · rw [ite_eq_right hr]; exact hok hr

theorem wAdoptTcResH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k raw F m onErr onOk}
    (hFr : LkExtFramed A F)
    (h0 : raw = 0#64 → (invH H R A Δ lps k ⋆ F) m)
    (h1 : raw ≠ 0#64 → (invH H (rcAdd1 R raw) A Δ lps k ⋆ F) m ∧ LkLiveObjAtH H raw)
    (herr : ∀ ec H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (invH H' R A Δ lps k ⋆ F) m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptTcRes Γc cfg.rt cfg.tc raw onErr onOk m := by
  by_cases hr0 : raw = 0#64
  · have hm := h0 hr0
    obtain ⟨e1, R1, hme1⟩ := hl.inv_err H R A Δ lps k F m hm
    refine ⟨e1, R1, hme1, ?_⟩; dsimp only
    by_cases he : e1 ≠ 0#32
    · rw [ite_eq_left he, ite_eq_right (fun h => h hr0)]
      exact herr e1 H m (LkHeapLeOn.refl _ H) hm
    · rw [ite_eq_right he, ite_eq_left hr0]
      exact wFailH hext hl hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H' m' hle hm' => herr ec H' m' hle.to_on hm'
  · obtain ⟨hm, hlive⟩ := h1 hr0
    obtain ⟨e1, R1, hme1⟩ := hl.inv_err H (rcAdd1 R raw) A Δ lps k F m hm
    refine ⟨e1, R1, hme1, ?_⟩; dsimp only
    by_cases he : e1 ≠ 0#32
    · rw [ite_eq_left he, ite_eq_left hr0]
      exact cCall_of_extSub hext (hl.dec_ok H R A Δ lps k raw F m _ hFr hm hlive
        fun _ H2 m2 hle hm2 =>
          let ⟨e2, R2, hme2⟩ := hl.inv_err H2 R A Δ lps k F m2 hm2
          ⟨e2, R2, hme2, herr e2 H2 m2 hle hm2⟩) (by decide)
    · rw [ite_eq_right he, ite_eq_right hr0]; exact hok hr0

theorem wAdoptTcOptResH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k raw F m onErr onNone onSome}
    (hFr : LkExtFramed A F)
    (h0 : raw = 0#64 → (invH H R A Δ lps k ⋆ F) m)
    (h1 : raw ≠ 0#64 → (invH H (rcAdd1 R raw) A Δ lps k ⋆ F) m ∧ LkLiveObjAtH H raw)
    (herr : ∀ ec H' m', LkHeapLeOn (RcReach cfg H R) H H' →
      (invH H' R A Δ lps k ⋆ F) m' → onErr ec m')
    (hnone : raw = 0#64 → onNone m) (hsome : raw ≠ 0#64 → onSome raw m) :
    mAdoptTcOptRes Γc cfg.rt cfg.tc raw onErr onNone onSome m := by
  by_cases hr0 : raw = 0#64
  · have hm := h0 hr0
    obtain ⟨e1, R1, hme1⟩ := hl.inv_err H R A Δ lps k F m hm
    refine ⟨e1, R1, hme1, ?_⟩; dsimp only
    by_cases he : e1 ≠ 0#32
    · rw [ite_eq_left he, ite_eq_right (fun h => h hr0)]
      exact herr e1 H m (LkHeapLeOn.refl _ H) hm
    · rw [ite_eq_right he, ite_eq_left hr0]; exact hnone hr0
  · obtain ⟨hm, hlive⟩ := h1 hr0
    obtain ⟨e1, R1, hme1⟩ := hl.inv_err H (rcAdd1 R raw) A Δ lps k F m hm
    refine ⟨e1, R1, hme1, ?_⟩; dsimp only
    by_cases he : e1 ≠ 0#32
    · rw [ite_eq_left he, ite_eq_left hr0]
      exact cCall_of_extSub hext (hl.dec_ok H R A Δ lps k raw F m _ hFr hm hlive
        fun _ H2 m2 hle hm2 =>
          let ⟨e2, R2, hme2⟩ := hl.inv_err H2 R A Δ lps k F m2 hm2
          ⟨e2, R2, hme2, herr e2 H2 m2 hle hm2⟩) (by decide)
    · rw [ite_eq_right he, ite_eq_right hr0]; exact hsome hr0

theorem wRecDepthExitH {cfg invH Γext} (hl : WhnfRecLowerExtH cfg invH Γext)
    {H R A Δ lps k F m cont} (hm : (invH H R A Δ lps k ⋆ F) m)
    (hc : ∀ m', (invH H R A Δ lps k ⋆ F) m' → cont m') :
    scopedRecDepthExit cfg.tc cont m :=
  let ⟨rd, Re, hmr, hupd⟩ := hl.inv_rec_exit H R A Δ lps k F m hm
  ⟨rd, Re, hmr, fun m' hm' => hc m' (hupd m' hm')⟩

theorem wNatDepthExitH {cfg invH Γext} (hl : WhnfRecLowerExtH cfg invH Γext)
    {H R A Δ lps k F m cont} (hm : (invH H R A Δ lps k ⋆ F) m)
    (hc : ∀ m', (invH H R A Δ lps k ⋆ F) m' → cont m') :
    scopedNatDepthExit cfg.tc cont m :=
  let ⟨nd, Re, hmn, hupd⟩ := hl.inv_nat_depth H R A Δ lps k F m hm
  ⟨nd, Re, hmn, fun m' hm' => hc m' (hupd (nd - 1#32) m' hm')⟩

theorem wNatDepthEnterH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k F m onFail onOk}
    (hm : (invH H R A Δ lps k ⋆ F) m)
    (hfail : ∀ H' m', H ⊆_heap H' → (invH H' R A Δ lps k ⋆ F) m' → onFail m')
    (hok : ∀ m', (invH H R A Δ lps k ⋆ F) m' → onOk m') :
    scopedNatDepthEnter Γc cfg.tc onFail onOk m := by
  obtain ⟨err, Re, hme⟩ := hl.inv_err H R A Δ lps k F m hm
  refine ⟨err, Re, hme, ?_⟩; dsimp only
  by_cases herr : err ≠ 0#32
  · rw [ite_eq_left herr]; exact hfail H m (LkHeapLe.refl H) hm
  · rw [ite_eq_right herr]
    obtain ⟨nd, Rn, hmn, hupd⟩ := hl.inv_nat_depth H R A Δ lps k F m hm
    refine ⟨nd, Rn, hmn, ?_⟩
    by_cases hlim : (nd &&& 0xFFFFF#32).ult (scopedNatDepthLim nd) = false
    · rw [ite_eq_left hlim]
      exact cCall_of_extSub hext (hl.setErr_ok H R A Δ lps k 14#32 0#64 0#64 0#64 F m _ hm
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hfail) (by decide)
    · rw [ite_eq_right hlim]; exact fun m1 hm1 => hok m1 (hupd (nd + 1#32) m1 hm1)

theorem wCollectArgsH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k e eE F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (he : LiveExprIn H e eE)
    (hOom : ∀ m1, (invH H R A Δ lps k ⋆ F) m1 → cont 0#64 0#64 0#64 m1)
    (hOk : ∀ data capB sz hd hdE (argEs : List LkExpr) (argPtrs : List (BitVec 64)) m1,
      hd ≠ 0#64 → (data = 0#64 → sz = 0#64) → sz.toNat < 2 ^ 61 →
      BufTok A data capB argPtrs →
      eE = lkMkAppSpine hdE argEs → (∀ f a, hdE ≠ .app f a) →
      (hlenE : argEs.length = sz.toNat) → (hlenP : argPtrs.length = sz.toNat) →
      LiveExprIn H hd hdE → HeapReach H (fun p => p = e) hd →
      (∀ (i : Nat) (hi : i < sz.toNat),
        LiveExprIn H (argPtrs[i]'(hlenP.symm ▸ hi)) (argEs[i]'(hlenE.symm ▸ hi)) ∧
        HeapReach H (fun p => p = e) (argPtrs[i]'(hlenP.symm ▸ hi))) →
      (invH H R (bufA A data capB) Δ lps k ⋆ bufF data capB argPtrs F) m1 →
      cont data sz hd m1) :
    collectAppArgsSpec Γc cfg.rt e cont m := by
  dsimp only [collectAppArgsSpec]
  refine cCall_of_extSub hext (hl.getAppNumArgs_ok H R A Δ lps k e eE F m _ hm he fun n hn => ?_)
    (by decide)
  dsimp only
  rcases hn with ⟨hdE0, argEs0, heq0, hlen0, hna0⟩
  by_cases hn0 : n = 0#64
  · rw [ite_eq_left hn0]
    have hnil : argEs0 = [] := List.eq_nil_of_length_eq_zero (by rw [hlen0, hn0]; rfl)
    subst hnil; dsimp only [lkMkAppSpine, List.foldl] at heq0; subst heq0
    exact hOk 0#64 0 0#64 e eE [] [] m (liveExprIn_ne_zero he) (fun _ => rfl) (by decide)
      (fun h => absurd rfl h) rfl hna0 rfl rfl he (TwoZoneReach.root rfl)
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) (by simpa [bufA, bufF] using hm)
  · rw [ite_eq_right hn0]
    refine cCall_of_extSub hext (hl.u64VecAlloc_ok H R A Δ lps k n F m _ hm
      fun raw m2 hraw0 hrawOk => ?_) (by decide)
    dsimp only
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact hOom m2 (hraw0 hr0)
    · rw [ite_eq_right hr0]
      obtain ⟨hnle, hfresh, capB, old, hcap16, hcapLe, hcapLt, holdLen, hm2⟩ := hrawOk hr0
      have hnlt : n.toNat < 2 ^ 61 := by have : 0x01000000 < 2 ^ 61 := (by decide); omega
      refine cCall_of_extSub hext (hl.u64VecFillFwd_ok H R (A.insert raw capB) Δ lps k e eE raw
        capB n old F m2 _ hm2 he holdLen hnlt hcapLe hcapLt ⟨hdE0, argEs0, heq0, hlen0, hna0⟩
        fun hd m3 hfill => ?_) (by decide)
      rcases hfill with ⟨hdE, argEs, argPtrs, hlenE, hlenP, heq, hna, hdHd, hrHd, hdenArgs, hm3⟩
      exact hOk raw capB n hd hdE argEs argPtrs m3 (liveExprIn_ne_zero hdHd)
        (fun h => absurd h hr0) hnlt (fun _ => ⟨hfresh, hcap16, hlenP.symm ▸ hcapLe, hcapLt⟩)
        heq hna hlenE hlenP hdHd hrHd hdenArgs
        (by simpa [bufA, bufF, hr0] using hm3)

theorem wCollectRevArgsH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k e fE aE F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (he : LiveExprIn H e (.app fE aE))
    (hOom : ∀ m1, (invH H R A Δ lps k ⋆ F) m1 → cont 0#64 0#64 0#64 m1)
    (hOk : ∀ data capB sz hd hdE (argEs : List LkExpr) (revPtrs : List (BitVec 64)) m1,
      data ≠ 0#64 → hd ≠ 0#64 → 0 < sz.toNat → sz.toNat < 2 ^ 61 →
      BufTok A data capB revPtrs →
      LkExpr.app fE aE = lkMkAppSpine hdE argEs →
      (hlenE : argEs.length = sz.toNat) → (hlenP : revPtrs.length = sz.toNat) →
      LiveExprIn H hd hdE → HeapReach H (fun p => p = e) hd →
      (∀ (i : Nat) (hi : i < sz.toNat),
        LiveExprIn H (revPtrs[sz.toNat - 1 - i]'(by omega)) (argEs[i]'(hlenE.symm ▸ hi)) ∧
        HeapReach H (fun p => p = e) (revPtrs[sz.toNat - 1 - i]'(by omega))) →
      (invH H R (A.insert data capB) Δ lps k ⋆ (u64VecMem data capB revPtrs ⋆ F)) m1 →
      cont data sz hd m1) :
    whnfCollectAppRevArgs Γc cfg.rt e cont m := by
  dsimp only [whnfCollectAppRevArgs]
  refine cCall_of_extSub hext (hl.getAppNumArgs_ok H R A Δ lps k e (.app fE aE) F m _ hm he
    fun n hn => ?_) (by decide)
  dsimp only
  rcases hn with ⟨hdE0, argEs0, heq0, hlen0, hna0⟩
  have hn0 : n ≠ 0#64 := by
    intro hz
    have hnil : argEs0 = [] := List.eq_nil_of_length_eq_zero (by rw [hlen0, hz]; rfl)
    subst hnil; dsimp only [lkMkAppSpine, List.foldl] at heq0; exact hna0 fE aE heq0.symm
  have hnpos : 0 < n.toNat := by
    have : n.toNat ≠ 0 := fun hz => hn0 (BitVec.eq_of_toNat_eq hz); omega
  rw [ite_eq_right hn0]
  refine cCall_of_extSub hext (hl.u64VecAlloc_ok H R A Δ lps k n F m _ hm
    fun raw m2 hraw0 hrawOk => ?_) (by decide)
  dsimp only
  by_cases hr0 : raw = 0#64
  · rw [ite_eq_left hr0]; exact hOom m2 (hraw0 hr0)
  · rw [ite_eq_right hr0]
    obtain ⟨hnle, hfresh, capB, old, hcap16, hcapLe, hcapLt, holdLen, hm2⟩ := hrawOk hr0
    have hnlt : n.toNat < 2 ^ 61 := by have : 0x01000000 < 2 ^ 61 := (by decide); omega
    refine cCall_of_extSub hext (hl.u64VecFillRev_ok H R (A.insert raw capB) Δ lps k e
      (.app fE aE) raw capB n old F m2 _ hm2 he holdLen hnlt hcapLe hcapLt
      ⟨hdE0, argEs0, heq0, hlen0⟩ fun hd m3 hfill => ?_) (by decide)
    rcases hfill with ⟨hdE, argEs, revPtrs, hlenE, hlenP, heq, hdHd, hrHd, hdenArgs, hm3⟩
    exact hOk raw capB n hd hdE argEs revPtrs m3 hr0 (liveExprIn_ne_zero hdHd) hnpos hnlt
      (fun _ => ⟨hfresh, hcap16, hlenP.symm ▸ hcapLe, hcapLt⟩) heq hlenE hlenP hdHd hrHd hdenArgs
      hm3

theorem wVecFreeH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k data capB ptrs F m cont}
    (htok : BufTok A data capB ptrs)
    (hm : (invH H R (bufA A data capB) Δ lps k ⋆ bufF data capB ptrs F) m)
    (hc : ∀ m', (invH H R A Δ lps k ⋆ F) m' → cont m') :
    cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, data, ()) cont m :=
  cCall_of_extSub hext (hl.u64VecFree_ok H R A Δ lps k data capB ptrs F m _ htok hm hc) (by decide)

theorem wTcFindCinfoH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k nm nmN F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (hnm : LiveNameIn H nm nmN)
    (hc : ∀ ci H' m', H ⊆_heap H' → (invH H' R A Δ lps k ⋆ F) m' →
      (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nmN ∧
        cfg.lkenv.find? nmN = some ciV ∧ RcReach cfg H' R ci) → cont ci m') :
    whnfTcFindCinfo Γc cfg.tc nm cont m := by
  obtain ⟨R1, R2, R3, R4, h1, h2, h3, h4⟩ := hl.inv_ptrs H R A Δ lps k F m hm
  refine ⟨cfg.st, R1, h1, cfg.envP, R4, h4, ?_⟩; dsimp only
  by_cases henv : cfg.envP ≠ 0#64
  · rw [ite_eq_left henv]
    refine ⟨cfg.rt, R2, h2, cfg.pool, R3, h3, ?_⟩
    exact cCall_of_extSub hext (hl.envFindRt_ok H R A Δ lps k nm nmN F m _ hm hnm
      fun ci H' m' hle hm' hci => hc ci H' m' hle hm' fun hne =>
        let ⟨ciV, h1, h2, h3, h4⟩ := hci hne; ⟨ciV, h1, h2, h3, rcReach_of_env h4⟩) (by decide)
  · rw [ite_eq_right henv]; exact hc 0#64 H m (LkHeapLe.refl H) hm fun h => (h rfl).elim

theorem wRecTcFindCinfoH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k nm nmN F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (hnm : LiveNameIn H nm nmN)
    (hc : ∀ ci H' m', H ⊆_heap H' → (invH H' R A Δ lps k ⋆ F) m' →
      (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nmN ∧
        cfg.lkenv.find? nmN = some ciV ∧ RcReach cfg H' R ci) → cont ci m') :
    recTcFindCinfo Γc cfg.tc nm cont m :=
  wTcFindCinfoH hext hl hm hnm hc

theorem wTcGetCinfoH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k nm nmN F m onErr onOk}
    (hm : (invH H R A Δ lps k ⋆ F) m) (hnm : LiveNameIn H nm nmN)
    (herr : ∀ ec H' m', H ⊆_heap H' → (invH H' R A Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ ci ciV H' m', H ⊆_heap H' → (invH H' R A Δ lps k ⋆ F) m' →
      LiveCInfoIn H' ci ciV → cfg.lkenv.find? nmN = some ciV →
      RcReach cfg H' R ci → onOk ci m') :
    whnfTcGetCinfo Γc cfg.tc nm onErr onOk m := by
  refine wTcFindCinfoH hext hl hm hnm fun ci H1 m1 hle1 hm1 hci => ?_
  by_cases hc0 : ci = 0#64
  · rw [ite_eq_left hc0]
    exact wFailH hext hl hm1 (Or.inl rfl) (Or.inl rfl)
      (liveNameIn_liveObjAtH (liveNameIn_mono hle1 hnm))
      fun ec H2 m2 hle2 hm2 => herr ec H2 m2 (LkHeapLe.trans hle1 hle2) hm2
  · rw [ite_eq_right hc0]
    obtain ⟨ciV, haci, _, hfind, hrci⟩ := hci hc0
    exact hok ci ciV H1 m1 hle1 hm1 haci hfind hrci

theorem wNameEqH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k a b aN bN F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (ha : LiveNameIn H a aN) (hb : LiveNameIn H b bN)
    (hc : ∀ eq, (eq = true → aN = bN) → cont eq m) :
    whnfNameEq Γc cfg.pool a b cont m := by
  dsimp only [whnfNameEq]
  have hwf := (hl.inv_wf H R A Δ lps k F m hm).2.1
  by_cases hab : a = b
  · rw [ite_eq_left hab]; subst hab
    exact hc true fun _ => liveNameIn_func hwf ha hb
  · rw [ite_eq_right hab]
    exact cCall_of_extSub hext (hl.nameEq_ok H R A Δ lps k a b aN bN F m _ hm ha hb
      fun r hr => hc (decide (r ≠ 0#32)) fun h => hr (of_decide_eq_true h)) (by decide)

theorem wRecNameEqH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k a b aN bN F m cont}
    (hm : (invH H R A Δ lps k ⋆ F) m) (ha : LiveNameIn H a aN) (hb : LiveNameIn H b bN)
    (hc : ∀ eq, (eq = true → aN = bN) → cont eq m) :
    recNameEq Γc cfg.pool a b cont m :=
  wNameEqH hext hl hm ha hb hc

/-! ### BitVec & Spine Utilities -/

theorem bv64_mul8_eq (x : BitVec 64) (hlt : x.toNat < 2 ^ 61) :
    x * 8#64 = BitVec.ofNat 64 (x.toNat * 8) := by
  have _ := hlt; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat]

theorem bv64_add_toNat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv64_sub_toNat (a b : BitVec 64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

theorem bv64_ult_iff (a b : BitVec 64) : a.ult b = true ↔ a.toNat < b.toNat := by simp [BitVec.ult]

theorem bv64_ult_false_iff (a b : BitVec 64) : a.ult b = false ↔ b.toNat ≤ a.toNat := by
  simp [BitVec.ult]

theorem lkMkAppSpine_append (f : LkExpr) (as bs : List LkExpr) :
    lkMkAppSpine f (as ++ bs) = lkMkAppSpine (lkMkAppSpine f as) bs := by
  simp [lkMkAppSpine, List.foldl_append]

theorem trExprS_mkAppSpine_drop {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {hdE : LkExpr} {hd' : VExpr} {argEs : List LkExpr} {argVs : List VExpr}
    (hlen : argVs.length = argEs.length) (k : Nat)
    (htrHd : TrExprS env lkenv lps Δ hdE hd')
    (hargs : ∀ (i : Nat) (hi : i < argEs.length),
      TrExprS env lkenv lps Δ argEs[i] (argVs[i]'(hlen.symm ▸ hi))) :
    TrExprS env lkenv lps Δ (lkMkAppSpine hdE (argEs.drop k)) (VExpr.apps hd' (argVs.drop k)) := by
  refine trExprS_mkAppSpine (by simp [hlen]) htrHd fun i hi => ?_
  have hi' : k + i < argEs.length := by simp only [List.length_drop] at hi; omega
  simpa only [List.getElem_drop] using hargs (k + i) hi'

theorem trExprS_mkAppSpine_slice {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {hdE : LkExpr} {hd' : VExpr} {argEs : List LkExpr} {argVs : List VExpr}
    (hlen : argVs.length = argEs.length) (s c : Nat)
    (htrHd : TrExprS env lkenv lps Δ hdE hd')
    (hargs : ∀ (i : Nat) (hi : i < argEs.length),
      TrExprS env lkenv lps Δ argEs[i] (argVs[i]'(hlen.symm ▸ hi))) :
    TrExprS env lkenv lps Δ
      (lkMkAppSpine hdE ((argEs.drop s).take c))
      (VExpr.apps hd' ((argVs.drop s).take c)) := by
  refine trExprS_mkAppSpine (by simp [hlen]) htrHd fun i hi => ?_
  have hi1 : i < (argEs.drop s).length := by simp only [List.length_take] at hi; omega
  have hi2 : s + i < argEs.length := by simp only [List.length_drop] at hi1; omega
  simpa only [List.getElem_take, List.getElem_drop] using hargs (s + i) hi2

/-! ### Heap-Indexed Framed Postcondition & Internal-Callee Abbreviations -/

abbrev OptDefEqQH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (k : Nat) (Δ : VLCtx) (lps : List LkName)
    (e' Aty : VExpr) (F : Mem 64 → Prop) (Q : Post tExpOE) : Prop :=
  ∀ ok hv r err H' m', LkHeapLeOn (RcReach cfg H R) H H' →
    ((ok = false ∨ hv = false) → (invH H' R A Δ lps k ⋆ F) m') →
    (ok = true → hv = true → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
      ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
        cfg.env.IsDefEq lps.length Δ.toVCtx e' r' Aty) →
    Q (ok, hv, r, err, ()) m'

abbrev ExpDefEqQH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (k : Nat) (Δ : VLCtx) (lps : List LkName)
    (e' Aty : VExpr) (F : Mem 64 → Prop) (Q : Post tExpE) : Prop :=
  ∀ ok r err H' m', LkHeapLeOn (RcReach cfg H R) H H' →
    (ok = false → (invH H' R A Δ lps k ⋆ F) m') →
    (ok = true → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
      ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
        cfg.env.IsDefEq lps.length Δ.toVCtx e' r' Aty) →
    Q (ok, r, err, ()) m'

abbrev WhnfFnOkH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {H R A x xE x' T F m' Q'}, LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m' →
    LiveExprIn H x xE → RcReach cfg H R x →
    TrExprS cfg.env cfg.lkenv lps Δ xE x' → cfg.env.HasType lps.length Δ.toVCtx x' T →
    ExpDefEqQH cfg invH H R A k Δ lps x' T F Q' →
    Γc "lean__tc_whnf" t3 tExpE (cfg.rt, cfg.tc, x, ()) m' Q' (fun _ _ _ _ => False)

abbrev LkWhnfOkH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {H R A x x' T F m' Q'}, LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m' →
    denVOfH cfg.env cfg.lkenv lps H Δ x x' → RcReach cfg H R x →
    cfg.env.HasType lps.length Δ.toVCtx x' T →
    (∀ r H' m'', LkHeapLeOn (RcReach cfg H R) H H' →
      (r = 0#64 → (invH H' R A Δ lps k ⋆ F) m'') →
      (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m'' ∧
        ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
          cfg.env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
    Γc "lk_tc_whnf" t2 t1 (cfg.tc, x, ()) m' Q' (fun _ _ _ _ => False)

abbrev LkWhnfCoreOkH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {H R A x x' T cr' cp' F m' Q'}, LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m' →
    denVOfH cfg.env cfg.lkenv lps H Δ x x' → RcReach cfg H R x →
    cfg.env.HasType lps.length Δ.toVCtx x' T →
    (∀ r H' m'', LkHeapLeOn (RcReach cfg H R) H H' →
      (r = 0#64 → (invH H' R A Δ lps k ⋆ F) m'') →
      (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m'' ∧
        ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
          cfg.env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
    Γc "lk_tc_whnf_core" t2ii t1 (cfg.tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)

abbrev LkInferOkH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {H R A x xE F m' Q'}, LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m' →
    LiveExprIn H x xE → RcReach cfg H R x → TcInferPre cfg.env cfg.lkenv lps Δ true xE →
    (∀ r H' m'', LkHeapLeOn (RcReach cfg H R) H H' →
      (r = 0#64 → (invH H' R A Δ lps k ⋆ F) m'') →
      (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m'' ∧
        TcInferPostH cfg.env cfg.lkenv lps H' Δ xE r) → Q' (r, ()) m'') →
    Γc "lk_tc_infer" t2 t1 (cfg.tc, x, ()) m' Q' (fun _ _ _ _ => False)

abbrev LkIsDefEqOkH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {H R A t s t' s' T F m' Q'}, LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m' →
    denVOfH cfg.env cfg.lkenv lps H Δ t t' → denVOfH cfg.env cfg.lkenv lps H Δ s s' →
    RcReach cfg H R t → RcReach cfg H R s →
    cfg.env.HasType lps.length Δ.toVCtx t' T → (∃ Ts, cfg.env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ res H' m'', LkHeapLeOn (RcReach cfg H R) H H' →
      (invH H' R A Δ lps k ⋆ F) m'' →
      (res ≠ 2#32 → res ≠ 0#32 → cfg.env.IsDefEq lps.length Δ.toVCtx t' s' T) →
      Q' (res, ()) m'') →
    Γc "lk_tc_is_def_eq" t3 [i32] (cfg.tc, t, s, ()) m' Q' (fun _ _ _ _ => False)

abbrev LkIsPropOkH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {H R A x xE F m' Q'}, LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m' →
    LiveExprIn H x xE → RcReach cfg H R x → TcInferPre cfg.env cfg.lkenv lps Δ true xE →
    (∀ res H' m'', LkHeapLeOn (RcReach cfg H R) H H' →
      (invH H' R A Δ lps k ⋆ F) m'' → Q' (res, ()) m'') →
    Γc "lk_tc_is_prop" t2 [i32] (cfg.tc, x, ()) m' Q' (fun _ _ _ _ => False)

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkNatBinOpMatch
#assert_std3 LkNatPredMatch
#assert_std3 lkNatBinOpEval
#assert_std3 lkNatPredEval
#assert_std3 TcEnvMetaPure
#assert_std3 TcEnvMetaPure.cast_defeq
#assert_std3 lkPeelBindersPure
#assert_std3 lkAppHeadConstNamePure
#assert_std3 lkRecMajorInductName
#assert_std3 lkLevel_getOffset_le_structDepth
#assert_std3 lkLevel_depthBounded_getOffset_lt
#assert_std3 lkMkAppSpine_inj
#assert_std3 trExprS_mkAppSpine_inv
#assert_std3 trExprS_mkAppSpine
#assert_std3 hasType_apps_head
#assert_std3 hasType_apps_arg
#assert_std3 isDefEq_apps_head
#assert_std3 isDefEq_binNat_congr
#assert_std3 isDefEq_beta_one
#assert_std3 isDefEq_beta_many
#assert_std3 isDefEq_beta_many_extra
#assert_std3 isDefEq_natBinOp_of_sound
#assert_std3 isDefEq_natPred_of_sound
#assert_std3 isDefEq_of_proofIrrel_nullary
#assert_std3 IsKTargetInEnv
#assert_std3 IsEtaStructInEnv
#assert_std3 WhnfRecCicRules
#assert_std3 WhnfRecCfg
#assert_std3 LiveLvlsIn
#assert_std3 LiveCValIn
#assert_std3 LiveInductValIn
#assert_std3 LiveCtorValIn
#assert_std3 LiveRecValIn
#assert_std3 LiveRecRuleIn
#assert_std3 denVOfH
#assert_std3 TcInferPostH
#assert_std3 HeadIsConstH
#assert_std3 LkLiveObjAtH
#assert_std3 LkDecNonFreeAtH
#assert_std3 LkHeapMpzWf
#assert_std3 LkHeapNoDanglingH
#assert_std3 LkHeapCsSzStWf
#assert_std3 LiveFootprint
#assert_std3 liveFootprint_mono_on
#assert_std3 liveFootprint_reach
#assert_std3 liveFootprint_extend
#assert_std3 heapReach_sub_of_closed
#assert_std3 heapReach_mono_root
#assert_std3 heapReach_of_heapLeOn
#assert_std3 liveExprIn_heap_some
#assert_std3 liveExprIn_ne_zero
#assert_std3 liveExprIn_liveObjAtH
#assert_std3 liveLitIn_heap_some
#assert_std3 liveNameIn_liveObjAtH
#assert_std3 liveLvlsIn_liveObjAtH
#assert_std3 liveNatIn_liveObjAtH
#assert_std3 liveLvlsIn_mono_on
#assert_std3 liveLvlsIn_mono
#assert_std3 liveCValIn_mono_on
#assert_std3 liveInductValIn_mono_on
#assert_std3 liveCtorValIn_mono_on
#assert_std3 liveRecRuleIn_mono_on
#assert_std3 liveRecValIn_mono_on
#assert_std3 liveInductValIn_mono
#assert_std3 liveCtorValIn_mono
#assert_std3 liveRecValIn_mono
#assert_std3 liveRecRuleIn_mono
#assert_std3 denVOfH_mono_on
#assert_std3 denVOfH_mono
#assert_std3 liveInductValIn_liveObjAtH
#assert_std3 liveRecValIn_liveObjAtH
#assert_std3 liveCInfoIn_liveObjAtH
#assert_std3 liveTwoZoneCtor_child_in_closed
#assert_std3 liveExprIn_const_offsets_lt
#assert_std3 u64VecMem
#assert_std3 array64_frame_rd64
#assert_std3 u64VecMem_mem_base
#assert_std3 bufA
#assert_std3 bufF
#assert_std3 BufTok
#assert_std3 lkExtFramed_bufF
#assert_std3 bufF_rd64
#assert_std3 bufF_swap
#assert_std3 rcAdd1
#assert_std3 rcSupp
#assert_std3 rcAdd1_comm
#assert_std3 rcAdd1_self_pos
#assert_std3 rcSupp_sub_add1
#assert_std3 lkInDeg
#assert_std3 LkRcAcc
#assert_std3 LkRcInv
#assert_std3 lkHeapLeOn_reach_weaken
#assert_std3 lkHeapLeOn_reach_trans
#assert_std3 rcAdd1_le_of_le
#assert_std3 rc_le_add1
#assert_std3 lkLiveObjAtH_of_rcReach
#assert_std3 rcFull
#assert_std3 RcReach
#assert_std3 rcFull_add1
#assert_std3 rcFull_le_of_le
#assert_std3 rcFSub
#assert_std3 rcReach_closed
#assert_std3 rcReach_of_env
#assert_std3 rcReach_of_R
#assert_std3 rcReach_self_add1
#assert_std3 rcReach_add1
#assert_std3 lkHeapLeOn_rcReach_weaken
#assert_std3 lkHeapLeOn_rcReach_trans
#assert_std3 WhnfRecLowerCoreH
#assert_std3 WhnfRecLowerExtH
#assert_std3 cCall_of_extSub
#assert_std3 wTagExprH
#assert_std3 wTagLitH
#assert_std3 wGetLitH
#assert_std3 wGetLitNatH
#assert_std3 wGetAppFnH
#assert_std3 wGetAppArgH
#assert_std3 wGetConstNmH
#assert_std3 wGetConstLvlsH
#assert_std3 wGetLamBodyH
#assert_std3 wGetInductCValH
#assert_std3 wFailH
#assert_std3 wErrCodeH
#assert_std3 wAdoptExprH
#assert_std3 wAdoptTcResH
#assert_std3 wAdoptTcOptResH
#assert_std3 wRecDepthExitH
#assert_std3 wNatDepthExitH
#assert_std3 wNatDepthEnterH
#assert_std3 wCollectArgsH
#assert_std3 wCollectRevArgsH
#assert_std3 wVecFreeH
#assert_std3 wTcFindCinfoH
#assert_std3 wRecTcFindCinfoH
#assert_std3 wTcGetCinfoH
#assert_std3 wNameEqH
#assert_std3 wRecNameEqH
#assert_std3 bv64_mul8_eq
#assert_std3 bv64_add_toNat
#assert_std3 bv64_sub_toNat
#assert_std3 bv64_ult_iff
#assert_std3 bv64_ult_false_iff
#assert_std3 lkMkAppSpine_append
#assert_std3 trExprS_mkAppSpine_drop
#assert_std3 trExprS_mkAppSpine_slice
#assert_std3 OptDefEqQH
#assert_std3 ExpDefEqQH
#assert_std3 WhnfFnOkH
#assert_std3 LkWhnfOkH
#assert_std3 LkWhnfCoreOkH
#assert_std3 LkInferOkH
#assert_std3 LkIsDefEqOkH
#assert_std3 LkIsPropOkH

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
