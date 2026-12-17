/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Tracked-Heap `Whnf`/`Nat`/`Proj`/`Recursor`/`Quot` Deep-WP Foundation (`UnivTcWhnfDeepWpBase`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) foundation for
`SingleFile/UnivTcWhnfDeepWp.lean`:

1. **Pure Declarative CIC Spine, Congruence, Multi-λ β-Reduction, & `Nat`/`K` Lemmas**:
   - `TcEnvMetaExt`: extends `TcEnvMeta` with `CtxWF`-guarded `type_uniq`, `app_inv`, `lam_inv`,
     `pi_dom_inj`.
   - `trExprS_mkAppSpine_inv` / `trExprS_mkAppSpine`, `hasType_apps_head`, `hasType_apps_arg`,
     `isDefEq_apps_head`, `isDefEq_apps_arg_at`, `isDefEq_binNat_congr`.
   - `isDefEq_beta_one`, `isDefEq_beta_many`, `isDefEq_beta_many_extra` (multi-lambda
     β-reduction proved directly from `VEnv.IsDefEq.beta`!).
   - `LkNatBinOpMatch`, `LkNatPredMatch`, `isDefEq_natBinOp_of_sound`,
     `isDefEq_natPred_of_sound`, and `isDefEq_of_proofIrrel_nullary` (direct `proofIrrel`
     K-equality for `mk_nullary_cnstr`!).
2. **`WhnfRecCicRules`**: clean declarative CIC reduction rules (`TrEnv'`, `NatOpsDefEqSound`,
   inductive `proj`/`iota`/`K`/`structEta`, `Quot.lift`/`Quot.ind`).
3. **Concrete `SingleFile/UnivHeapDen` Spatial & Monotonicity Bridges**:
   - `TcConcreteInvCore` (`LkLiveHeapInvCore rt H ⋆ lkTypeCheckerMem ... ⋆ lkEnvLiveMem H ...`),
   - Proved spatial lemmas directly from `UnivHeapDen` (`tcConcreteInvCore_nat_depth_upd`,
     `tcConcreteInvCore_nat_max_read`, `liveHeapInv_lit_tag`, `liveHeapInv_const_fields`,
     `liveHeapInv_lam_body`, `array64_frame_rd64`).
4. **Framed Lower-Layer Extern Bundle (`WhnfRecLowerExt`), Callee Contracts, & CPS Helpers**:
   - Exact framed contracts for the lower-layer externs in `lkTcFullRecMod.externs` referenced by
     the `13` compiled `Whnf`/`Nat`/`Proj`/`Recursor`/`Quot` specs, reusable CPS helpers
     (`wFail`, `wErrCode`, `wAdoptExpr`, `wAdoptTcRes`, `wAdoptTcOptRes`, `wNatDepthEnter`,
     `wNatDepthExit`, `wRecDepthExit`, `wCollectArgs`, `wCollectRevArgs`), and shared framed
     callee/postcondition abbreviations.
5. **All `4` Binary `Nat` Compiled-Spec Deep-WP Proofs (Fields 2–5 of `TcLowerDeepInv`):**
   - `reduce_bin_nat_op_deep_wp`, `reduce_pow_deep_wp`, `reduce_shiftLeft_deep_wp`, and
     `reduce_bin_nat_pred_deep_wp` (with exact operator guards discharged by `reduce_nat_deep_wp`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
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

/-! ## 1. Pure `Nat.*` Operator Classification & Declarative CIC Metatheory (`TcEnvMetaExt`) -/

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

/-- Extended `CtxWF`-guarded declarative CIC metatheory (`type_uniq`, `app_inv`, `lam_inv`,
`pi_dom_inj`) extending `EngineWpFullCic.TcEnvMeta`. -/
structure TcEnvMetaExt (env : SpecVEnv) (lkenv : LkEnv)
    (denE : BitVec 64 → LkExpr → Prop) : Prop extends TcEnvMeta env lkenv denE where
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

theorem TcEnvMetaExt.cast_defeq {env lkenv denE} (hm : TcEnvMetaExt env lkenv denE)
    {U Γ e1 e2 T1 T2} (hwf : env.CtxWF U Γ)
    (h12 : env.IsDefEq U Γ e1 e2 T1) (he1 : env.HasType U Γ e1 T2) :
    env.IsDefEq U Γ e1 e2 T2 :=
  let ⟨_, hT⟩ := hm.type_uniq hwf h12.refl_l he1
  .defeq hT h12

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
theorem hasType_apps_head {env lkenv denE} (hm : TcEnvMetaExt env lkenv denE)
    {U Γ} (hwf : env.CtxWF U Γ) :
    ∀ {f : VExpr} {args : List VExpr} {A : VExpr},
      env.HasType U Γ (VExpr.apps f args) A → ∃ T, env.HasType U Γ f T
  | _, [], A, h => ⟨A, h⟩
  | f, a :: rest, A, h => by
    obtain ⟨T1, hT1⟩ := hasType_apps_head hm hwf (f := .app f a) (args := rest) h
    obtain ⟨B, C, hf, _, _⟩ := hm.app_inv hwf hT1
    exact ⟨.forallE B C, hf⟩

/-- Argument well-typedness for every index `i < args.length` of a well-typed spine. -/
theorem hasType_apps_arg {env lkenv denE} (hm : TcEnvMetaExt env lkenv denE)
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
theorem isDefEq_apps_head {env lkenv denE} (hm : TcEnvMetaExt env lkenv denE)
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

/-- Congruence replacing a single argument `args[k]` in a well-typed application spine. -/
theorem isDefEq_apps_arg_at {env lkenv denE} (hm : TcEnvMetaExt env lkenv denE)
    {U Γ} (hwf : env.CtxWF U Γ) :
    ∀ {f : VExpr} {args : List VExpr} {k : Nat} (hk : k < args.length) {a' Tk A : VExpr},
      env.HasType U Γ (VExpr.apps f args) A →
      env.IsDefEq U Γ args[k] a' Tk →
      env.IsDefEq U Γ (VExpr.apps f args) (VExpr.apps f (args.set k a')) A
  | _, [], _, hk, _, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | f, a :: rest, 0, _, a', Tk, A, hT, haEq => by
    obtain ⟨T1, hT1⟩ := hasType_apps_head hm hwf (f := .app f a) (args := rest) hT
    obtain ⟨B, C, hf, ha, _⟩ := hm.app_inv hwf hT1
    have haB : env.IsDefEq U Γ a a' B := hm.cast_defeq hwf haEq ha
    have happ : env.IsDefEq U Γ (.app f a) (.app f a') (C.inst a 0) := .appDF hf haB
    exact isDefEq_apps_head hm hwf (f1 := .app f a) (f2 := .app f a') (args := rest) hT happ
  | f, a :: rest, k + 1, hk, a', Tk, A, hT, haEq =>
    isDefEq_apps_arg_at hm hwf (f := .app f a) (args := rest) (k := k)
      (Nat.lt_of_succ_lt_succ hk) hT haEq

/-- Congruence on both arguments of a binary application `f a1 a2 ≡ f b1 b2`. -/
theorem isDefEq_binNat_congr {env lkenv denE} (hm : TcEnvMetaExt env lkenv denE)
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
theorem isDefEq_beta_one {env lkenv denE} (hm : TcEnvMetaExt env lkenv denE)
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
theorem isDefEq_beta_many {env lkenv denE} (hm : TcEnvMetaExt env lkenv denE)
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
theorem isDefEq_beta_many_extra {env lkenv denE} (hm : TcEnvMetaExt env lkenv denE)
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

/-- Clean declarative CIC reduction rules for `(env, lkenv)` (`0` C0/heap assumptions):
- `trEnv`: `TrEnv' lkenv env`,
- `natOps`: all 15 kernel `Nat.*` reductions (`NatOpsDefEqSound env`),
- `proj_red_sound`: structure projection reduction on constructor application,
- `quot_lift_red_sound` & `quot_ind_red_sound`: `Quot.lift`/`Quot.ind` on `Quot.mk`,
- `rec_k_target` / `ind_has_eta`: consistency of `LkRecursorVal.k` & `LkInductiveVal.hasEta`,
- `induct_iota_sound`: inductive recursor ι-reduction. -/
structure WhnfRecCicRules (env : SpecVEnv) (lkenv : LkEnv) : Prop where
  trEnv : TrEnv' lkenv env
  natOps : NatOpsDefEqSound env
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
    ∀ {recNm : LkName} {rv : LkRecursorVal} {majIndNm : LkName} {iv : LkInductiveVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.all.head? = some majIndNm →
      lkenv.find? majIndNm = some (.inductInfo iv) →
      rv.k = true →
      IsKTargetInEnv env lkenv iv ∧ rv.numParams = iv.numParams
  ind_has_eta :
    ∀ {indNm : LkName} {iv : LkInductiveVal},
      lkenv.find? indNm = some (.inductInfo iv) →
      iv.hasEta = true →
      IsEtaStructInEnv env lkenv iv
  induct_iota_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {majIndNm : LkName} {iv : LkInductiveVal} {rule : LkRecursorRule}
      {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
      {majUs' : List VLevel} {majArgVs : List VExpr} {Tmaj A : VExpr},
      env.CtxWF lps.length Δ.toVCtx →
      lkenv.find? recNm = some (.recInfo rv) →
      rv.all.head? = some majIndNm →
      lkenv.find? majIndNm = some (.inductInfo iv) →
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

/-! ## 3. Concrete `SingleFile/UnivHeapDen` Spatial & Monotonicity Bridges -/

/-- Exact-footprint TypeChecker spatial invariant backed directly by `UnivHeapDen.LkLiveHeapInvCore`
and `UnivHeapDen.lkEnvLiveMem` separated from `lkTypeCheckerMem` via `⋆`. -/
@[expose] def TcConcreteInvCore (rt tc st pool envP : BitVec 64)
    (env : SpecVEnv) (lkenv : LkEnv) (Reach : LkHeapMap → Prop)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  env.CtxWF lps.length Δ.toVCtx ∧
  ∃ (H : LkHeapMap) (head numIdx : BitVec 64) (defSafety eagerRed : BitVec 32)
    (lparams recDepth maxRecDepth fl : BitVec 64) (err pad : BitVec 32)
    (e1 e2 nm hooks natMax : BitVec 64) (stRest : Mem 64 → Prop),
    Reach H ∧ fl.toNat ≤ k ∧
    LiveLpsIn H lparams lps ∧ LiveVLCtxChainIn env lkenv lps H head Δ ∧
    (LkLiveHeapInvCore rt H ⋆
     lkTypeCheckerMem tc st head numIdx pool defSafety eagerRed lparams
       recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
     cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
     lkEnvLiveMem H envP lkenv ⋆ stRest) m

/-- Concrete `ScopedNatDepth` cell update on `tc + 76#64` (`diag.pad`) proved directly from
`UnivHeapDen.sep_cell32_replace` (leaving `LkLiveHeapInvCore rt H` and `lkEnvLiveMem` untouched!).
-/
theorem tcConcreteInvCore_nat_depth_upd {rt tc st pool envP : BitVec 64}
    {env : SpecVEnv} {lkenv : LkEnv} {Reach : LkHeapMap → Prop}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (TcConcreteInvCore rt tc st pool envP env lkenv Reach Δ lps k ⋆ F) m) :
    ∃ (nd : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (tc + 76#64) nd ⋆ R) m ∧
      ∀ v m', (cell (t := i32) (tc + 76#64) v ⋆ R) m' →
        (TcConcreteInvCore rt tc st pool envP env lkenv Reach Δ lps k ⋆ F) m' := by
  obtain ⟨m1, m2, hu, hd, hcore, hF⟩ := sep_iff.mp h
  rcases hcore with ⟨hwf, H, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth,
    fl, err, pad, e1, e2, nm, hooks, natMax, stRest, hR, hfl, hlp, hlc, hm1⟩
  have hmAll : ((LkLiveHeapInvCore rt H ⋆
      lkTypeCheckerMem tc st head numIdx pool defSafety eagerRed lparams
        recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      lkEnvLiveMem H envP lkenv ⋆ stRest) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkTypeCheckerMem lkKernelDiagMem at hmAll
  have haddr : tc + 72#64 + 4#64 = tc + 76#64 := by rw [BitVec.add_assoc]; rfl
  rw [haddr] at hmAll
  let P0 : Mem 64 → Prop :=
    LkLiveHeapInvCore rt H ⋆
    (cell64 tc st ⋆
     TypeChecker.LocalCtxProofs.lkLocalCtxMem (tc + 8#64) head numIdx pool ⋆
     cell (t := i32) (tc + 32#64) defSafety ⋆ cell (t := i32) (tc + 36#64) eagerRed ⋆
     cell64 (tc + 40#64) lparams ⋆ cell64 (tc + 48#64) recDepth ⋆
     cell64 (tc + 56#64) maxRecDepth ⋆ cell64 (tc + 64#64) fl ⋆
     (cell (t := i32) (tc + 72#64) err ⋆
      cell64 (tc + 72#64 + 8#64) e1 ⋆ cell64 (tc + 72#64 + 16#64) e2 ⋆
      cell64 (tc + 72#64 + 24#64) nm) ⋆
     cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) natMax) ⋆
    cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
    lkEnvLiveMem H envP lkenv ⋆ stRest
  have hsplit : (cell (t := i32) (tc + 76#64) pad ⋆ (P0 ⋆ F)) m := by
    dsimp only [P0]; fperm hmAll
  refine ⟨pad, P0 ⋆ F, hsplit, fun v m' hm' => ?_⟩
  have hre : ((LkLiveHeapInvCore rt H ⋆
      lkTypeCheckerMem tc st head numIdx pool defSafety eagerRed lparams
        recDepth maxRecDepth fl err v e1 e2 nm hooks natMax ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      lkEnvLiveMem H envP lkenv ⋆ stRest) ⋆ F) m' := by
    unfold lkTypeCheckerMem lkKernelDiagMem; rw [haddr]
    dsimp only [P0] at hm'; fperm hm'
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp hre
  exact sep_iff.mpr ⟨ma, mb, hua, hda,
    ⟨hwf, H, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth,
      fl, err, v, e1, e2, nm, hooks, natMax, stRest, hR, hfl, hlp, hlc, ha⟩, hb⟩

/-- Concrete `tc + 112#64` (`natMax`) cell read from `TcConcreteInvCore`. -/
theorem tcConcreteInvCore_nat_max_read {rt tc st pool envP : BitVec 64}
    {env : SpecVEnv} {lkenv : LkEnv} {Reach : LkHeapMap → Prop}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (TcConcreteInvCore rt tc st pool envP env lkenv Reach Δ lps k ⋆ F) m) :
    ∃ (maxSz : BitVec 64) (R : Mem 64 → Prop), (cell64 (tc + 112#64) maxSz ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hcore, hF⟩ := sep_iff.mp h
  rcases hcore with ⟨_, H, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth,
    fl, err, pad, e1, e2, nm, hooks, natMax, stRest, _, _, _, _, hm1⟩
  have hmAll : ((LkLiveHeapInvCore rt H ⋆
      lkTypeCheckerMem tc st head numIdx pool defSafety eagerRed lparams
        recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      lkEnvLiveMem H envP lkenv ⋆ stRest) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkTypeCheckerMem at hmAll
  exact ⟨natMax, _, by framecalc using hmAll⟩

/-- Context well-formedness directly from `TcConcreteInvCore`. -/
theorem tcConcreteInvCore_ctx_wf {rt tc st pool envP : BitVec 64}
    {env : SpecVEnv} {lkenv : LkEnv} {Reach : LkHeapMap → Prop}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (TcConcreteInvCore rt tc st pool envP env lkenv Reach Δ lps k ⋆ F) m) :
    env.CtxWF lps.length Δ.toVCtx :=
  let ⟨_, _, _, _, hcore, _⟩ := sep_iff.mp h; hcore.1

/-- Concrete `(tc -> st -> rt, pool, envP)` pointer reads directly from `TcConcreteInvCore`. -/
theorem tcConcreteInvCore_ptrs {rt tc st pool envP : BitVec 64}
    {env : SpecVEnv} {lkenv : LkEnv} {Reach : LkHeapMap → Prop}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (TcConcreteInvCore rt tc st pool envP env lkenv Reach Δ lps k ⋆ F) m) :
    ∃ st0 R1, (cell64 tc st0 ⋆ R1) m ∧
    ∃ rt0 R2, (cell64 st0 rt0 ⋆ R2) m ∧ rt0 = rt ∧
    ∃ pool0 R3, (cell64 (st0 + 8#64) pool0 ⋆ R3) m ∧
    ∃ envP0 R4, (cell64 (st0 + 16#64) envP0 ⋆ R4) m ∧ True := by
  obtain ⟨m1, m2, hu, hd, hcore, hF⟩ := sep_iff.mp h
  rcases hcore with ⟨_, H, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth,
    fl, err, pad, e1, e2, nm, hooks, natMax, stRest, _, _, _, _, hm1⟩
  have hmAll : ((LkLiveHeapInvCore rt H ⋆
      lkTypeCheckerMem tc st head numIdx pool defSafety eagerRed lparams
        recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      lkEnvLiveMem H envP lkenv ⋆ stRest) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkTypeCheckerMem at hmAll
  exact ⟨st, _, by framecalc using hmAll, rt, _, by framecalc using hmAll, rfl,
    pool, _, by framecalc using hmAll, envP, _, by framecalc using hmAll, trivial⟩

/-- Concrete `tc + 72#64` (`diag.err`) cell read directly from `TcConcreteInvCore`. -/
theorem tcConcreteInvCore_err {rt tc st pool envP : BitVec 64}
    {env : SpecVEnv} {lkenv : LkEnv} {Reach : LkHeapMap → Prop}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (TcConcreteInvCore rt tc st pool envP env lkenv Reach Δ lps k ⋆ F) m) :
    ∃ err R, (cell (t := i32) (tc + 72#64) err ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hcore, hF⟩ := sep_iff.mp h
  rcases hcore with ⟨_, H, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth,
    fl, err, pad, e1, e2, nm, hooks, natMax, stRest, _, _, _, _, hm1⟩
  have hmAll : ((LkLiveHeapInvCore rt H ⋆
      lkTypeCheckerMem tc st head numIdx pool defSafety eagerRed lparams
        recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      lkEnvLiveMem H envP lkenv ⋆ stRest) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkTypeCheckerMem lkKernelDiagMem at hmAll
  exact ⟨err, _, by framecalc using hmAll⟩

/-- Concrete `tc + 48#64` (`recDepth`) decrement update directly from `TcConcreteInvCore`. -/
theorem tcConcreteInvCore_rec_exit {rt tc st pool envP : BitVec 64}
    {env : SpecVEnv} {lkenv : LkEnv} {Reach : LkHeapMap → Prop}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (TcConcreteInvCore rt tc st pool envP env lkenv Reach Δ lps k ⋆ F) m) :
    ∃ rd R, (cell64 (tc + 48#64) rd ⋆ R) m ∧
      ∀ m', (cell64 (tc + 48#64) (rd - 1#64) ⋆ R) m' →
        (TcConcreteInvCore rt tc st pool envP env lkenv Reach Δ lps k ⋆ F) m' := by
  obtain ⟨m1, m2, hu, hd, hcore, hF⟩ := sep_iff.mp h
  rcases hcore with ⟨hwf, H, head, numIdx, defSafety, eagerRed, lparams, recDepth, maxRecDepth,
    fl, err, pad, e1, e2, nm, hooks, natMax, stRest, hR, hfl, hlp, hlc, hm1⟩
  have hmAll : ((LkLiveHeapInvCore rt H ⋆
      lkTypeCheckerMem tc st head numIdx pool defSafety eagerRed lparams
        recDepth maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      lkEnvLiveMem H envP lkenv ⋆ stRest) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkTypeCheckerMem at hmAll
  let P0 : Mem 64 → Prop :=
    LkLiveHeapInvCore rt H ⋆
    (cell64 tc st ⋆
     TypeChecker.LocalCtxProofs.lkLocalCtxMem (tc + 8#64) head numIdx pool ⋆
     cell (t := i32) (tc + 32#64) defSafety ⋆ cell (t := i32) (tc + 36#64) eagerRed ⋆
     cell64 (tc + 40#64) lparams ⋆ cell64 (tc + 56#64) maxRecDepth ⋆
     cell64 (tc + 64#64) fl ⋆ lkKernelDiagMem (tc + 72#64) err pad e1 e2 nm ⋆
     cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) natMax) ⋆
    cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
    lkEnvLiveMem H envP lkenv ⋆ stRest
  have hsplit : (cell64 (tc + 48#64) recDepth ⋆ (P0 ⋆ F)) m := by dsimp only [P0]; fperm hmAll
  refine ⟨recDepth, P0 ⋆ F, hsplit, fun m' hm' => ?_⟩
  have hre : ((LkLiveHeapInvCore rt H ⋆
      lkTypeCheckerMem tc st head numIdx pool defSafety eagerRed lparams
        (recDepth - 1#64) maxRecDepth fl err pad e1 e2 nm hooks natMax ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      lkEnvLiveMem H envP lkenv ⋆ stRest) ⋆ F) m' := by
    unfold lkTypeCheckerMem; dsimp only [P0] at hm'; fperm hm'
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp hre
  exact sep_iff.mpr ⟨ma, mb, hua, hda,
    ⟨hwf, H, head, numIdx, defSafety, eagerRed, lparams, recDepth - 1#64, maxRecDepth,
      fl, err, pad, e1, e2, nm, hooks, natMax, stRest, hR, hfl, hlp, hlc, ha⟩, hb⟩

/-- Every `LiveExprIn H p e` pointer is non-null (`p ≠ 0#64`). -/
theorem liveExprIn_ne_zero {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : p ≠ 0#64 := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | const _ _ | app _ _ | mdata _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact hc.1
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hc, _⟩; exact hc.1

/-- Non-nullity of `((lkConcreteHeapDen rt).toTcDenUnion Reach).expr`. -/
theorem toTcDenUnion_expr_ne_zero {rt : BitVec 64} {Reach : LkHeapMap → Prop}
    {p : BitVec 64} {e : LkExpr} (h : ((lkConcreteHeapDen rt).toTcDenUnion Reach).expr p e) :
    p ≠ 0#64 :=
  let ⟨_, _, he⟩ := h; liveExprIn_ne_zero he

/-- Functionality of `((lkConcreteHeapDen rt).toTcDenUnion Reach).name` on directed `Reach`. -/
theorem toTcDenUnion_name_func {rt : BitVec 64} {Reach : LkHeapMap → Prop}
    (hdir : ∀ H1 H2, Reach H1 → Reach H2 →
      ∃ H3, LkHeapWf H3 ∧ LkHeapLe H1 H3 ∧ LkHeapLe H2 H3)
    {p : BitVec 64} {n1 n2 : LkName}
    (h1 : ((lkConcreteHeapDen rt).toTcDenUnion Reach).name p n1)
    (h2 : ((lkConcreteHeapDen rt).toTcDenUnion Reach).name p n2) : n1 = n2 := by
  rcases h1 with ⟨H1, hr1, hn1⟩; rcases h2 with ⟨H2, hr2, hn2⟩
  obtain ⟨H3, hwf3, h13, h23⟩ := hdir H1 H2 hr1 hr2
  exact liveNameIn_func hwf3 (liveNameIn_mono h13 hn1) (liveNameIn_mono h23 hn2)

/-- Functionality of `((lkConcreteHeapDen rt).toTcDenUnion Reach).nat` on directed `Reach`. -/
theorem toTcDenUnion_nat_func {rt : BitVec 64} {Reach : LkHeapMap → Prop}
    (hdir : ∀ H1 H2, Reach H1 → Reach H2 →
      ∃ H3, LkHeapWf H3 ∧ LkHeapLe H1 H3 ∧ LkHeapLe H2 H3)
    {p : BitVec 64} {n1 n2 : Nat}
    (h1 : ((lkConcreteHeapDen rt).toTcDenUnion Reach).nat p n1)
    (h2 : ((lkConcreteHeapDen rt).toTcDenUnion Reach).nat p n2) : n1 = n2 := by
  rcases h1 with ⟨H1, hr1, hn1⟩; rcases h2 with ⟨H2, hr2, hn2⟩
  obtain ⟨H3, hwf3, h13, h23⟩ := hdir H1 H2 hr1 hr2
  exact liveNatIn_func hwf3 (liveNatIn_mono h13 hn1) (liveNatIn_mono h23 hn2)

/-- Direct `UnivHeapDen` tag lemma for `LiveLitIn H lit l`: tag `0` iff `natVal`, `1` iff `strVal`.
-/
theorem liveHeapInv_lit_tag {rt : BitVec 64} {H : LkHeapMap} {lit : BitVec 64} {l : LkLiteral}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hl : LiveLitIn H lit l) :
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr lit hdr ⋆ R) m ∧
      (∀ n, l = .natVal n → hdr.tag = 0#8) ∧ (∀ bs, l = .strVal bs → hdr.tag = 1#8) := by
  cases l with
  | natVal _ =>
    rcases hl with ⟨_, ⟨_, _, ⟨o, ho, htag, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
      dsimp only [LkHeapObj.atPtr] at hobj; rw [sep_assoc] at hobj
      exact ⟨o.hdr, _, hobj, fun _ _ => BitVec.eq_of_toNat_eq (by simpa using htag),
        fun _ hc => by cases hc⟩
    · cases hp
  | strVal _ =>
    rcases hl with ⟨_, ⟨_, _, ⟨o, ho, htag, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
      dsimp only [LkHeapObj.atPtr] at hobj; rw [sep_assoc] at hobj
      exact ⟨o.hdr, _, hobj, (fun _ hc => by cases hc),
        fun _ _ => BitVec.eq_of_toNat_eq (by simpa using htag)⟩
    · cases hp

/-- Direct `UnivHeapDen` extraction of `.const nm us` fields (`0` = `nm`, `1` = `us`) from
`LiveExprIn H p (.const nm us)`. -/
theorem liveHeapInv_const_fields {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {nm : LkName} {us : List LkLevel} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.const nm us)) :
    ∃ (nmP lvlsP : BitVec 64) (R0 R1 : Mem 64 → Prop),
      (cell64 (p + 8#64) nmP ⋆ R0) m ∧ (cell64 (p + 16#64) lvlsP ⋆ R1) m ∧
      LiveNameIn H nmP nm ∧
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us lvlsP ∧
      ((lvlsP &&& 1#64) ≠ 0#64 → us = []) := by
  rcases he with ⟨nmP, lvlsP, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hnm, hus, _⟩
  · obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    rw [array64_cons, array64_cons] at hobj
    have h0 : ∃ R0, (cell64 (p + 8#64) nmP ⋆ R0) m := ⟨_, by framecalc using hobj⟩
    have ha16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha16] at hobj
    have h1 : ∃ R1, (cell64 (p + 16#64) lvlsP ⋆ R1) m := ⟨_, by framecalc using hobj⟩
    obtain ⟨R0, hR0⟩ := h0; obtain ⟨R1, hR1⟩ := h1
    refine ⟨nmP, lvlsP, R0, R1, hR0, hR1, hnm, hus, fun hodd => ?_⟩
    cases us with
    | nil => rfl
    | cons _ _ =>
      rcases hus with ⟨_, _, ⟨_, hns, _⟩, _, _⟩
      unfold isTaggedScalar at hns
      exact absurd (by simpa using hns) hodd
  · cases hp

/-- Direct `UnivHeapDen` extraction of `.lam nm dom body bi` body pointer (`idx = 2`) from
`LiveExprIn H p (.lam nm dom body bi)`. -/
theorem liveHeapInv_lam_body {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {nm : LkName} {dom body : LkExpr} {bi : LkBinderInfo} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.lam nm dom body bi)) :
    ∃ (bodyP : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (p + 24#64) bodyP ⋆ R) m ∧ LiveExprIn H bodyP body := by
  rcases he with ⟨nmP, domP, bodyP, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, _, _, hbody⟩
  · obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    rw [array64_cons, array64_cons, array64_cons] at hobj
    have ha24 : p + 8#64 + 8 + 8 = p + 24#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [ha24] at hobj
    exact ⟨bodyP, _, by framecalc using hobj, hbody⟩
  · cases hp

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

/-! ## 4. Framed Lower-Layer Extern Contracts (`WhnfRecLowerExt`) & CPS Helpers -/

/-- Auxiliary denotation predicates for `ConstantInfo` / `*Val` / `Level` list / `RecursorRule`
heap pointers walked by `Whnf` & `Recursor` specs (all directly instantiated from `UnivHeapDen`
`LiveCInfoIn` / `Live*In`!). -/
structure TcAuxDen where
  cinfo : BitVec 64 → LkConstInfo → Prop
  inductVal : BitVec 64 → LkInductiveVal → Prop
  ctorVal : BitVec 64 → LkConstructorVal → Prop
  recVal : BitVec 64 → LkRecursorVal → Prop
  recRule : BitVec 64 → LkRecursorRule → Prop
  lvls : BitVec 64 → List LkLevel → Prop

/-- Concrete `TcAuxDen` derived directly from `UnivHeapDen` tracked-heap union `Reach`. -/
@[expose] def mkConcreteAuxDen (Reach : LkHeapMap → Prop) : TcAuxDen where
  cinfo p ci := ∃ H, Reach H ∧ LiveCInfoIn H p ci
  inductVal p iv := ∃ H, Reach H ∧ iv.Realizes H LkPersistMap.empty p
  ctorVal p cv := ∃ H, Reach H ∧ cv.Realizes H LkPersistMap.empty p
  recVal p rv := ∃ H, Reach H ∧ rv.Realizes H LkPersistMap.empty p
  recRule p r := ∃ H, Reach H ∧ r.Realizes H LkPersistMap.empty p
  lvls p us := ∃ H, Reach H ∧
    LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us p

/-- Expression `e` denotes an application spine whose head is `.const nm us`. -/
@[expose] def HeadIsConst (denE : BitVec 64 → LkExpr → Prop) (e : BitVec 64) (nm : LkName) :
    Prop :=
  ∃ (us : List LkLevel) (args : List LkExpr), denE e (lkMkAppSpine (.const nm us) args)

/-- Framed lower-layer extern contract for ALL externs in `lkTcFullRecMod.externs` called by the
`13` `Whnf`/`Nat`/`Proj`/`Recursor`/`Quot` deep specs, parameterized over an exact-footprint
invariant `invCore : VLCtx → List LkName → Nat → Mem 64 → Prop` (instantiated by
`TcConcreteInvCore`!) and a runtime-pointer predicate `rtOk : BitVec 64 → Prop` (instantiated by
`fun r => r = rt0` for `LkLiveHeapInv rt0` or `fun _ => True` for unpinned compatibility). -/
structure WhnfRecLowerExt (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (rtOk : BitVec 64 → Prop)
    (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (aux : TcAuxDen) (Γext : Env) : Prop where
  -- Functionality & non-nullity of pointer denotations (`UnivHeapDen.live*In_func` / `LkHeapWf`)
  denExpr_func : ∀ p e1 e2, den.expr p e1 → den.expr p e2 → e1 = e2
  denExpr_ne_zero : ∀ p e, den.expr p e → p ≠ 0#64
  denName_func : ∀ p n1 n2, den.name p n1 → den.name p n2 → n1 = n2
  denNat_func : ∀ p n1 n2, den.nat p n1 → den.nat p n2 → n1 = n2
  -- Framed structural state invariants
  inv_ctx_wf : ∀ Δ lps k F m, (invCore Δ lps k ⋆ F) m → env.CtxWF lps.length Δ.toVCtx
  inv_ptrs : ∀ Δ lps k F m, (invCore Δ lps k ⋆ F) m →
    ∃ st R1, (cell64 tc st ⋆ R1) m ∧
    ∃ rt R2, (cell64 st rt ⋆ R2) m ∧ rtOk rt ∧
    ∃ pool R3, (cell64 (st + 8#64) pool ⋆ R3) m ∧
    ∃ envP R4, (cell64 (st + 16#64) envP ⋆ R4) m ∧ True
  inv_err : ∀ Δ lps k F m, (invCore Δ lps k ⋆ F) m →
    ∃ err R, (cell (t := i32) (tc + 72#64) err ⋆ R) m
  inv_rec_exit : ∀ Δ lps k F m, (invCore Δ lps k ⋆ F) m →
    ∃ rd R, (cell64 (tc + 48#64) rd ⋆ R) m ∧
      ∀ m', (cell64 (tc + 48#64) (rd - 1#64) ⋆ R) m' → (invCore Δ lps k ⋆ F) m'
  inv_nat_depth : ∀ Δ lps k F m, (invCore Δ lps k ⋆ F) m →
    ∃ (nd : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (tc + 76#64) nd ⋆ R) m ∧
      ∀ v m', (cell (t := i32) (tc + 76#64) v ⋆ R) m' → (invCore Δ lps k ⋆ F) m'
  inv_nat_max : ∀ Δ lps k F m, (invCore Δ lps k ⋆ F) m →
    ∃ maxSz R, (cell64 (tc + 112#64) maxSz ⋆ R) m
  -- Framed core/runtime/state externs
  inc_ok : ∀ Δ lps k o F m (Q : Post []), (invCore Δ lps k ⋆ F) m →
    (∀ m', (invCore Δ lps k ⋆ F) m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ Δ lps k rt o F m (Q : Post [i32]), rtOk rt → (invCore Δ lps k ⋆ F) m →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ Δ lps k c e1 e2 nm F m (Q : Post []), (invCore Δ lps k ⋆ F) m →
    (∀ m', (invCore Δ lps k ⋆ F) m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  mapInsert_ok : ∀ Δ lps k rt pool mp kE v F m (Q : Post [i32]), rtOk rt →
    (invCore Δ lps k ⋆ F) m → (∀ r m', (invCore Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_expr_map_insert" t5 [i32] (rt, pool, mp, kE, v, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ Δ lps k rt pool a b F m (Q : Post [i32]), rtOk rt →
    (invCore Δ lps k ⋆ F) m → (∀ r m', (invCore Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  natSizeInBytes_ok : ∀ Δ lps k n F m (Q : Post t1), (invCore Δ lps k ⋆ F) m →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_nat_size_in_bytes" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  checkNatSize_ok : ∀ Δ lps k nb F m (Q : Post [i32]), (invCore Δ lps k ⋆ F) m →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_tc_check_nat_size" t2 [i32] (tc, nb, ()) m Q (fun _ _ _ _ => False)
  getCountArg_ok : ∀ Δ lps k exp F m (Q : Post t1), (invCore Δ lps k ⋆ F) m →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_tc_get_count_arg" t2 t1 (tc, exp, ()) m Q (fun _ _ _ _ => False)
  tag_ok : ∀ Δ lps k e F m (Q : Post [i32]), (invCore Δ lps k ⋆ F) m →
    (∀ t m', (invCore Δ lps k ⋆ F) m' →
      (t = 4#32 → ∀ eE, den.expr e eE → ∃ nm us, eE = .const nm us) →
      (t = 6#32 → ∀ eE, den.expr e eE → ∃ nm dom b bi, eE = .lam nm dom b bi) →
      (t = 9#32 → ∀ eE, den.expr e eE → ∃ l, eE = .lit l) →
      (t = 0#32 → ∀ l, den.lit e l → ∃ n, l = .natVal n) →
      (t = 1#32 → ∀ l, den.lit e l → ∃ bs, l = .strVal bs) →
      Q (t, ()) m') →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  ctorGet_ok : ∀ Δ lps k o idx F m (Q : Post t1), (invCore Δ lps k ⋆ F) m →
    (∀ v m', (invCore Δ lps k ⋆ F) m' →
      (idx = 0#32 → ∀ l, den.expr o (.lit l) → den.lit v l) →
      (idx = 0#32 → ∀ f a, den.expr o (.app f a) → den.expr v f) →
      (idx = 1#32 → ∀ f a, den.expr o (.app f a) → den.expr v a) →
      (idx = 0#32 → ∀ nm us, den.expr o (.const nm us) → den.name v nm) →
      (idx = 1#32 → ∀ nm us, den.expr o (.const nm us) →
        aux.lvls v us ∧ ((v &&& 1#64) ≠ 0#64 → us = [])) →
      (idx = 2#32 → ∀ nm dom b bi, den.expr o (.lam nm dom b bi) → den.expr v b) →
      (idx = 0#32 → ∀ iv, aux.inductVal o iv →
        ∀ m1 F1 (Q1 : Post t1), (invCore Δ lps k ⋆ F1) m1 →
          (∀ nmP m2, (invCore Δ lps k ⋆ F1) m2 → den.name nmP iv.toConstantVal.name →
            Q1 (nmP, ()) m2) →
          Γext "lk_cval_name" t1 t1 (v, ()) m1 Q1 (fun _ _ _ _ => False)) →
      Q (v, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False)
  -- Application-spine & framed `ScopedU64Vec` externs
  getAppFn_ok : ∀ Δ lps k e eE F m (Q : Post t1), (invCore Δ lps k ⋆ F) m → den.expr e eE →
    (∀ hd m', (invCore Δ lps k ⋆ F) m' →
      (∃ hdE args, eE = lkMkAppSpine hdE args ∧ den.expr hd hdE ∧
        (∀ f a, hdE ≠ .app f a)) → Q (hd, ()) m') →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  getAppNumArgs_ok : ∀ Δ lps k e eE F m (Q : Post t1), (invCore Δ lps k ⋆ F) m → den.expr e eE →
    (∀ n m', (invCore Δ lps k ⋆ F) m' →
      (∃ hdE args, eE = lkMkAppSpine hdE args ∧ args.length = n.toNat ∧
        (∀ f a, hdE ≠ .app f a)) → Q (n, ()) m') →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_ok : ∀ Δ lps k rt n F m (Q : Post t1), rtOk rt → (invCore Δ lps k ⋆ F) m →
    (∀ raw m',
      (raw = 0#64 → (invCore Δ lps k ⋆ F) m') →
      (raw ≠ 0#64 → n.toNat < 2 ^ 61 ∧
        ∃ old : List (BitVec 64), old.length = n.toNat ∧
          (invCore Δ lps k ⋆ (array64 raw old ⋆ F)) m') →
      Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, 0#64, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFillFwd_ok : ∀ Δ lps k e eE data n old F m (Q : Post t1),
    (invCore Δ lps k ⋆ (array64 data old ⋆ F)) m → den.expr e eE →
    old.length = n.toNat → n.toNat < 2 ^ 61 →
    (∃ hdE argEs, eE = lkMkAppSpine hdE argEs ∧ argEs.length = n.toNat) →
    (∀ hd m',
      (∃ (hdE : LkExpr) (argEs : List LkExpr) (argPtrs : List (BitVec 64))
        (hlenE : argEs.length = n.toNat) (hlenP : argPtrs.length = n.toNat),
        eE = lkMkAppSpine hdE argEs ∧ (∀ f a, hdE ≠ .app f a) ∧ den.expr hd hdE ∧
        (∀ (i : Nat) (hi : i < n.toNat),
          den.expr (argPtrs[i]'(hlenP.symm ▸ hi)) (argEs[i]'(hlenE.symm ▸ hi))) ∧
        (invCore Δ lps k ⋆ (array64 data argPtrs ⋆ F)) m') →
      Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_fwd" t3 t1 (e, data, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFillRev_ok : ∀ Δ lps k e eE data n old F m (Q : Post t1),
    (invCore Δ lps k ⋆ (array64 data old ⋆ F)) m → den.expr e eE →
    old.length = n.toNat → n.toNat < 2 ^ 61 →
    (∃ hdE argEs, eE = lkMkAppSpine hdE argEs ∧ argEs.length = n.toNat) →
    (∀ hd m',
      (∃ (hdE : LkExpr) (argEs : List LkExpr) (revPtrs : List (BitVec 64))
        (hlenE : argEs.length = n.toNat) (hlenP : revPtrs.length = n.toNat),
        eE = lkMkAppSpine hdE argEs ∧ den.expr hd hdE ∧
        (∀ (i : Nat) (hi : i < n.toNat),
          den.expr (revPtrs[n.toNat - 1 - i]'(by omega)) (argEs[i]'(hlenE.symm ▸ hi))) ∧
        (invCore Δ lps k ⋆ (array64 data revPtrs ⋆ F)) m') →
      Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_rev" t3 t1 (e, data, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFree_ok : ∀ Δ lps k rt data F m (Q : Post []), rtOk rt →
    (if data = 0#64 then (invCore Δ lps k ⋆ F) m
     else ∃ ptrs : List (BitVec 64), (invCore Δ lps k ⋆ (array64 data ptrs ⋆ F)) m) →
    (∀ m', (invCore Δ lps k ⋆ F) m' → Q () m') →
    Γext "lk_tc_u64_vec_free" t2 [] (rt, data, ()) m Q (fun _ _ _ _ => False)
  -- Environment lookup, name equality, `ConstInfo`/`*Val`/`RecRule` accessors
  envFindRt_ok : ∀ Δ lps k rt2 pool2 envP nm nmN F m (Q : Post t1),
    rtOk rt2 → (invCore Δ lps k ⋆ F) m → den.name nm nmN →
    (∀ ci m', (invCore Δ lps k ⋆ F) m' →
      (ci ≠ 0#64 → ∃ ciV, aux.cinfo ci ciV ∧ ciV.name = nmN ∧ lkenv.find? nmN = some ciV) →
      Q (ci, ()) m') →
    Γext "lk_env_find_rt" t4 t1 (rt2, pool2, envP, nm, ()) m Q (fun _ _ _ _ => False)
  nameEq_ok : ∀ Δ lps k pool a b aN bN F m (Q : Post [i32]),
    (invCore Δ lps k ⋆ F) m → den.name a aN → den.name b bN →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → (r ≠ 0#32 → aN = bN) → Q (r, ()) m') →
    Γext "lk_name_eq" t3 [i32] (pool, a, b, ()) m Q (fun _ _ _ _ => False)
  cinfoIsCtor_ok : ∀ Δ lps k ci ciV F m (Q : Post [i32]),
    (invCore Δ lps k ⋆ F) m → aux.cinfo ci ciV →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → (r ≠ 0#32 → ∃ cv, ciV = .ctorInfo cv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_ctor" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsInduct_ok : ∀ Δ lps k ci ciV F m (Q : Post [i32]),
    (invCore Δ lps k ⋆ F) m → aux.cinfo ci ciV →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → (r ≠ 0#32 → ∃ iv, ciV = .inductInfo iv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_induct" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsRec_ok : ∀ Δ lps k ci ciV F m (Q : Post [i32]),
    (invCore Δ lps k ⋆ F) m → aux.cinfo ci ciV →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → (r ≠ 0#32 → ∃ rv, ciV = .recInfo rv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_rec" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoVal_ok : ∀ Δ lps k ci ciV F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.cinfo ci ciV →
    (∀ v m', (invCore Δ lps k ⋆ F) m' →
      (∀ cv, ciV = .ctorInfo cv → aux.ctorVal v cv) →
      (∀ iv, ciV = .inductInfo iv → aux.inductVal v iv) →
      (∀ rv, ciV = .recInfo rv → aux.recVal v rv) → Q (v, ()) m') →
    Γext "lk_cinfo_val" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoLparams_ok : ∀ Δ lps k ci ciV F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.cinfo ci ciV →
    (∀ lp m', (invCore Δ lps k ⋆ F) m' → den.lps lp ciV.toConstantVal.levelParams →
      Q (lp, ()) m') →
    Γext "lk_cinfo_lparams" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  ctorValInduct_ok : ∀ Δ lps k cvP cv F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.ctorVal cvP cv →
    (∀ nmP m', (invCore Δ lps k ⋆ F) m' → den.name nmP cv.induct → Q (nmP, ()) m') →
    Γext "lk_ctor_val_induct" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  ctorValNparams_ok : ∀ Δ lps k cvP cv F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.ctorVal cvP cv →
    (∀ npP m', (invCore Δ lps k ⋆ F) m' → den.nat npP cv.numParams → Q (npP, ()) m') →
    Γext "lk_ctor_val_nparams" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  ctorValNfields_ok : ∀ Δ lps k cvP cv F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.ctorVal cvP cv →
    (∀ nfP m', (invCore Δ lps k ⋆ F) m' → den.nat nfP cv.numFields → Q (nfP, ()) m') →
    Γext "lk_ctor_val_nfields" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  inductValCtors_ok : ∀ Δ lps k ivP iv F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.inductVal ivP iv →
    (∀ cs m', (invCore Δ lps k ⋆ F) m' → den.lps cs iv.ctors →
      (cs ≠ 0#64 → (cs &&& 1#64) = 0#64 → ∃ c0 rest, iv.ctors = c0 :: rest) → Q (cs, ()) m') →
    Γext "lk_induct_val_ctors" t1 t1 (ivP, ()) m Q (fun _ _ _ _ => False)
  inductValHasEta_ok : ∀ Δ lps k ivP iv F m (Q : Post [i32]),
    (invCore Δ lps k ⋆ F) m → aux.inductVal ivP iv →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → (r ≠ 0#32 → iv.hasEta = true) → Q (r, ()) m') →
    Γext "lk_induct_val_has_eta" t1 [i32] (ivP, ()) m Q (fun _ _ _ _ => False)
  inductValHasLargeElim_ok : ∀ Δ lps k ivP iv F m (Q : Post [i32]),
    (invCore Δ lps k ⋆ F) m → aux.inductVal ivP iv →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → Q (r, ()) m') →
    Γext "lk_induct_val_has_large_elim" t1 [i32] (ivP, ()) m Q (fun _ _ _ _ => False)
  recValRules_ok : ∀ Δ lps k rvP rv F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.recVal rvP rv →
    (∀ rs m', (invCore Δ lps k ⋆ F) m' → Q (rs, ()) m') →
    Γext "lk_rec_val_rules" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValGetMajorInduct_ok : ∀ Δ lps k rvP rv F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.recVal rvP rv →
    (∀ nmP m', (invCore Δ lps k ⋆ F) m' →
      (∃ majNm, rv.all.head? = some majNm ∧ den.name nmP majNm) → Q (nmP, ()) m') →
    Γext "lk_rec_val_get_major_induct" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValGetMajorIdx_ok : ∀ Δ lps k rvP rv F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.recVal rvP rv →
    (∀ idx m', (invCore Δ lps k ⋆ F) m' →
      (idx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices) → Q (idx, ()) m') →
    Γext "lk_rec_val_get_major_idx" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValK_ok : ∀ Δ lps k rvP rv F m (Q : Post [i32]),
    (invCore Δ lps k ⋆ F) m → aux.recVal rvP rv →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → (r ≠ 0#32 → rv.k = true) → Q (r, ()) m') →
    Γext "lk_rec_val_k" t1 [i32] (rvP, ()) m Q (fun _ _ _ _ => False)
  recValNparams_ok : ∀ Δ lps k rvP rv F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.recVal rvP rv →
    (∀ npP m', (invCore Δ lps k ⋆ F) m' → den.nat npP rv.numParams → Q (npP, ()) m') →
    Γext "lk_rec_val_nparams" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValNmotives_ok : ∀ Δ lps k rvP rv F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.recVal rvP rv →
    (∀ nmP m', (invCore Δ lps k ⋆ F) m' → den.nat nmP rv.numMotives → Q (nmP, ()) m') →
    Γext "lk_rec_val_nmotives" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValNminors_ok : ∀ Δ lps k rvP rv F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.recVal rvP rv →
    (∀ nmiP m', (invCore Δ lps k ⋆ F) m' → den.nat nmiP rv.numMinors → Q (nmiP, ()) m') →
    Γext "lk_rec_val_nminors" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recRuleNfields_ok : ∀ Δ lps k rP rV F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.recRule rP rV →
    (∀ nfP m', (invCore Δ lps k ⋆ F) m' → den.nat nfP rV.nfields → Q (nfP, ()) m') →
    Γext "lk_rec_rule_nfields" t1 t1 (rP, ()) m Q (fun _ _ _ _ => False)
  recRuleRhs_ok : ∀ Δ lps k rP rV F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.recRule rP rV →
    (∀ rhsP m', (invCore Δ lps k ⋆ F) m' → den.expr rhsP rV.rhs → Q (rhsP, ()) m') →
    Γext "lk_rec_rule_rhs" t1 t1 (rP, ()) m Q (fun _ _ _ _ => False)
  getRecRuleFor_ok : ∀ Δ lps k rvP rv maj majE F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → aux.recVal rvP rv → den.expr maj majE →
    (∀ rP m', (invCore Δ lps k ⋆ F) m' →
      (rP ≠ 0#64 → ∃ rV us args, aux.recRule rP rV ∧ rV ∈ rv.rules ∧
        majE = lkMkAppSpine (.const rV.ctor us) args) → Q (rP, ()) m') →
    Γext "lk_tc_get_rec_rule_for" t3 t1 (tc, rvP, maj, ()) m Q (fun _ _ _ _ => False)
  isCtorApp_ok : ∀ Δ lps k e F m (Q : Post [i32]),
    (invCore Δ lps k ⋆ F) m → (∀ r m', (invCore Δ lps k ⋆ F) m' → Q (r, ()) m') →
    Γext "lk_tc_is_constructor_app" t2 [i32] (tc, e, ()) m Q (fun _ _ _ _ => False)
  isQuotName_ok : ∀ Δ lps k nm nmN F m (Q : Post [i32]),
    (invCore Δ lps k ⋆ F) m → den.name nm nmN →
    (∀ r m', (invCore Δ lps k ⋆ F) m' →
      (r = 1#32 → nmN = lkStrName2 "Quot" "mk") →
      (r = 2#32 → nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 → nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m') →
    Γext "lk_tc_is_quot_name" t1 [i32] (nm, ()) m Q (fun _ _ _ _ => False)
  -- `List`, `Nat`, `String`, & `Expr` builder externs
  listHead_ok : ∀ Δ lps k xs c0 rest F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → den.lps xs (c0 :: rest) →
    (∀ h m', (invCore Δ lps k ⋆ F) m' → den.name h c0 → Q (h, ()) m') →
    Γext "lk_list_head" t1 t1 (xs, ()) m Q (fun _ _ _ _ => False)
  listLength_ok : ∀ Δ lps k xs F m (Q : Post t1), (invCore Δ lps k ⋆ F) m →
    (∀ n m', (invCore Δ lps k ⋆ F) m' →
      (∀ lps0, den.lps xs lps0 → n.toNat = lps0.length) →
      (∀ us0, aux.lvls xs us0 → n.toNat = us0.length) → Q (n, ()) m') →
    Γext "lk_list_length" t1 t1 (xs, ()) m Q (fun _ _ _ _ => False)
  natToU64Sat_ok : ∀ Δ lps k np n F m (Q : Post t1),
    (invCore Δ lps k ⋆ F) m → den.nat np n →
    (∀ r m', (invCore Δ lps k ⋆ F) m' →
      (r ≠ 0xFFFFFFFFFFFFFFFF#64 → r.toNat = n) ∧
      (n < 2 ^ 64 - 1 → r.toNat = n) → Q (r, ()) m') →
    Γext "lk_nat_to_u64_sat" t1 t1 (np, ()) m Q (fun _ _ _ _ => False)
  box_ok : ∀ Δ lps k i F m (Q : Post t1), (invCore Δ lps k ⋆ F) m → i.toNat < 2 ^ 63 →
    (∀ b m', (invCore Δ lps k ⋆ F) m' → den.nat b i.toNat → Q (b, ()) m') →
    Γext "lk_box" t1 t1 (i, ()) m Q (fun _ _ _ _ => False)
  exprToNatVal_ok : ∀ Δ lps k e F m (Q : Post t1), (invCore Δ lps k ⋆ F) m →
    (∀ v m', (invCore Δ lps k ⋆ F) m' →
      (v ≠ 0#64 → ∃ n : Nat, den.nat v n ∧
        ∀ e', denVOf env lkenv lps den.expr Δ e e' → e' = trNatLit n) → Q (v, ()) m') →
    Γext "lk_expr_to_nat_val" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  nameIsNatOp_ok : ∀ Δ lps k fnm nm F m (Q : Post [i32]),
    (invCore Δ lps k ⋆ F) m → den.name fnm nm →
    (∀ op m', (invCore Δ lps k ⋆ F) m' →
      (op = 1#32 → nm = lkStrName2 "Nat" "succ") →
      (op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
       op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 15#32 → LkNatBinOpMatch nm op) →
      (op = 8#32 → nm = lkStrName2 "Nat" "pow") →
      (op = 9#32 ∨ op = 10#32 → LkNatPredMatch nm op) →
      (op = 14#32 → nm = lkStrName2 "Nat" "shiftLeft") → Q (op, ()) m') →
    Γext "lk_name_is_nat_op" t1 [i32] (fnm, ()) m Q (fun _ _ _ _ => False)
  reduceNatBinop_ok : ∀ Δ lps k rt pool op v1 v2 n1 n2 F m (Q : Post t1),
    rtOk rt → (invCore Δ lps k ⋆ F) m → den.nat v1 n1 → den.nat v2 n2 →
    (∀ r m', (invCore Δ lps k ⋆ F) m' →
      (r ≠ 0#64 →
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          den.expr r (.lit (.natVal (lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          den.expr r (.const (if lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
            else lkStrName2 "Bool" "false") []))) → Q (r, ()) m') →
    Γext "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] t1 (rt, pool, op, v1, v2, ()) m Q
      (fun _ _ _ _ => False)
  natSucc_ok : ∀ Δ lps k rt pool v0 n F m (Q : Post t1),
    rtOk rt → (invCore Δ lps k ⋆ F) m → den.nat v0 n →
    (∀ v1 m', (invCore Δ lps k ⋆ F) m' → (v1 ≠ 0#64 → den.nat v1 (n + 1)) → Q (v1, ()) m') →
    Γext "lk_nat_succ" t3 t1 (rt, pool, v0, ()) m Q (fun _ _ _ _ => False)
  litMkNat_ok : ∀ Δ lps k rt v n F m (Q : Post t1),
    rtOk rt → (invCore Δ lps k ⋆ F) m → den.nat v n →
    (∀ lit m', (invCore Δ lps k ⋆ F) m' → (lit ≠ 0#64 → den.lit lit (.natVal n)) → Q (lit, ()) m') →
    Γext "lk_lit_mk_nat" t2 t1 (rt, v, ()) m Q (fun _ _ _ _ => False)
  exprMkLit_ok : ∀ Δ lps k rt lit l F m (Q : Post t1),
    rtOk rt → (invCore Δ lps k ⋆ F) m → den.lit lit l →
    (∀ e m', (invCore Δ lps k ⋆ F) m' → (e ≠ 0#64 → den.expr e (.lit l)) → Q (e, ()) m') →
    Γext "lk_expr_mk_lit" t2 t1 (rt, lit, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_ok : ∀ Δ lps k rt e F m (Q : Post t1),
    rtOk rt → (invCore Δ lps k ⋆ F) m →
    (∀ r m', (invCore Δ lps k ⋆ F) m' →
      (r ≠ 0#64 → ∀ e' A, denVOf env lkenv lps den.expr Δ e e' →
        env.HasType lps.length Δ.toVCtx e' A →
        ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (r, ()) m') →
    Γext "lk_str_lit_to_ctor" t2 t1 (rt, e, ()) m Q (fun _ _ _ _ => False)
  natLitToCtor_ok : ∀ Δ lps k rt pool e F m (Q : Post t1),
    rtOk rt → (invCore Δ lps k ⋆ F) m →
    (∀ r m', (invCore Δ lps k ⋆ F) m' →
      (r ≠ 0#64 → ∀ e' A, denVOf env lkenv lps den.expr Δ e e' →
        env.HasType lps.length Δ.toVCtx e' A →
        ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (r, ()) m') →
    Γext "lk_nat_lit_to_ctor" t3 t1 (rt, pool, e, ()) m Q (fun _ _ _ _ => False)
  exprMkConst_ok : ∀ Δ lps k rt nm nmN lvls us F m (Q : Post t1),
    rtOk rt → (invCore Δ lps k ⋆ F) m → den.name nm nmN → aux.lvls lvls us →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → (r ≠ 0#64 → den.expr r (.const nmN us)) → Q (r, ()) m') →
    Γext "lk_expr_mk_const" t3 t1 (rt, nm, lvls, ()) m Q (fun _ _ _ _ => False)
  exprMkApp_ok : ∀ Δ lps k rt f a fE aE F m (Q : Post t1),
    rtOk rt → (invCore Δ lps k ⋆ F) m → den.expr f fE → den.expr a aE →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → (r ≠ 0#64 → den.expr r (.app fE aE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_app" t3 t1 (rt, f, a, ()) m Q (fun _ _ _ _ => False)
  exprMkProj_ok : ∀ Δ lps k rt nm nmN idxP idx e eE F m (Q : Post t1),
    rtOk rt → (invCore Δ lps k ⋆ F) m → den.name nm nmN → den.nat idxP idx → den.expr e eE →
    (∀ r m', (invCore Δ lps k ⋆ F) m' → (r ≠ 0#64 → den.expr r (.proj nmN idx eE)) →
      Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (rt, nm, idxP, e, ()) m Q (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ Δ lps k rt fn fnE data (ptrs : List (BitVec 64)) (argEs : List LkExpr)
      start cnt F m (Q : Post t1),
    rtOk rt →
    (if data = 0#64 then (invCore Δ lps k ⋆ F) m
     else (invCore Δ lps k ⋆ (array64 data ptrs ⋆ F)) m) →
    (data = 0#64 → argEs = []) → den.expr fn fnE →
    (hplen : ptrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length), den.expr (ptrs[i]'(hplen.symm ▸ hi)) argEs[i]) →
    start.toNat + cnt.toNat ≤ argEs.length →
    (∀ r m',
      (if data = 0#64 then (invCore Δ lps k ⋆ F) m'
       else (invCore Δ lps k ⋆ (array64 data ptrs ⋆ F)) m') →
      (r ≠ 0#64 → den.expr r (lkMkAppSpine fnE ((argEs.drop start.toNat).take cnt.toNat))) →
      Q (r, ()) m') →
    Γext "lk_tc_mk_app_slice" t5 t1 (rt, fn, data, start, cnt, ()) m Q (fun _ _ _ _ => False)
  applyRevArgs_ok : ∀ Δ lps k rt fn fnE data (revPtrs : List (BitVec 64)) (argEs : List LkExpr)
      (cnt : BitVec 64) F m (Q : Post t1),
    rtOk rt → (invCore Δ lps k ⋆ (array64 data revPtrs ⋆ F)) m → den.expr fn fnE →
    (hrlen : revPtrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length),
      den.expr (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i]) →
    cnt.toNat ≤ argEs.length →
    (∀ r m', (invCore Δ lps k ⋆ (array64 data revPtrs ⋆ F)) m' →
      (r ≠ 0#64 → den.expr r (lkMkAppSpine fnE (argEs.drop (argEs.length - cnt.toNat)))) →
      Q (r, ()) m') →
    Γext "lk_apply_rev_args" t4 t1 (rt, fn, data, cnt, ()) m Q (fun _ _ _ _ => False)
  exprInstantiate_ok : ∀ Δ lps k rt body bodyE (doms : List VExpr) (body' : VExpr)
      (mCnt data : BitVec 64) (revPtrs : List (BitVec 64)) (argEs : List LkExpr)
      (argVs : List VExpr) F m (Q : Post t1),
    rtOk rt → (invCore Δ lps k ⋆ (array64 data revPtrs ⋆ F)) m →
    den.expr body bodyE →
    (hrlen : revPtrs.length = argEs.length) → (hvlen : argVs.length = argEs.length) →
    doms.length = mCnt.toNat → mCnt.toNat ≤ argEs.length →
    (∀ (i : Nat) (hi : i < argEs.length),
      den.expr (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i] ∧
      TrExprS env lkenv lps Δ argEs[i] (argVs[i]'(hvlen.symm ▸ hi))) →
    TrExprS env lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE body' →
    (∀ r m', (invCore Δ lps k ⋆ (array64 data revPtrs ⋆ F)) m' →
      (r ≠ 0#64 → denVOf env lkenv lps den.expr Δ r (body'.instList (argVs.take mCnt.toNat))) →
      Q (r, ()) m') →
    Γext "lk_expr_instantiate" t4 t1
      (rt, body, mCnt, data + BitVec.ofNat 64 ((argEs.length - mCnt.toNat) * 8), ()) m Q
      (fun _ _ _ _ => False)
  exprInstLparams_ok : ∀ Δ lps k rt pool e eE lpsP lps0 usP us F m (Q : Post t1),
    rtOk rt → (invCore Δ lps k ⋆ F) m → den.expr e eE → den.lps lpsP lps0 → aux.lvls usP us →
    (∀ r m', (invCore Δ lps k ⋆ F) m' →
      (r ≠ 0#64 → den.expr r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (rt, pool, e, lpsP, usP, ()) m Q
      (fun _ _ _ _ => False)

end

/-! ## 5. Reusable Framed CPS Combinator Lemmas over `ExtSub Γext Γc` -/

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

theorem wFail {env lkenv tc rtOk invCore den aux Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k c e1 e2 nm F m cont}
    (hm : (invCore Δ lps k ⋆ F) m)
    (hc : ∀ ec m', (invCore Δ lps k ⋆ F) m' → cont ec m') :
    mTcFail Γc tc c e1 e2 nm cont m :=
  cCall_of_extSub hext (hl.setErr_ok Δ lps k c e1 e2 nm F m _ hm fun m1 hm1 =>
    let ⟨err, R, hme⟩ := hl.inv_err Δ lps k F m1 hm1
    ⟨err, R, hme, hc _ m1 hm1⟩) (by decide)

theorem wErrCode {env lkenv tc rtOk invCore den aux Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k fb F m cont}
    (hm : (invCore Δ lps k ⋆ F) m)
    (hc : ∀ ec m', (invCore Δ lps k ⋆ F) m' → cont ec m') :
    mTcErrCode Γc tc fb cont m := by
  obtain ⟨err, R, hme⟩ := hl.inv_err Δ lps k F m hm
  refine ⟨err, R, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hc err m hm
  · rw [ite_eq_right he]; exact wFail hext hl hm hc

theorem wAdoptExpr {env lkenv tc rtOk invCore den aux Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k raw F m onErr onOk}
    (hm : (invCore Δ lps k ⋆ F) m)
    (herr : ∀ ec m', (invCore Δ lps k ⋆ F) m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptExpr Γc tc raw onErr onOk m := by
  dsimp only [mAdoptExpr]
  by_cases hr : raw = 0#64
  · rw [ite_eq_left hr]; exact wFail hext hl hm herr
  · rw [ite_eq_right hr]; exact hok hr

theorem wAdoptTcRes {env lkenv tc rtOk invCore den aux Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k rt raw F m onErr onOk}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (herr : ∀ ec m', (invCore Δ lps k ⋆ F) m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptTcRes Γc rt tc raw onErr onOk m := by
  obtain ⟨e1, R1, hme1⟩ := hl.inv_err Δ lps k F m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      exact cCall_of_extSub hext (hl.dec_ok Δ lps k rt raw F m _ hrt hm fun _ m2 hm2 =>
        let ⟨e2, R2, hme2⟩ := hl.inv_err Δ lps k F m2 hm2
        ⟨e2, R2, hme2, herr e2 m2 hm2⟩) (by decide)
    · rw [ite_eq_right hr]; exact herr e1 m hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact wFail hext hl hm herr
    · rw [ite_eq_right hr0]; exact hok hr0

theorem wAdoptTcOptRes {env lkenv tc rtOk invCore den aux Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k rt raw F m onErr onNone onSome}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (herr : ∀ ec m', (invCore Δ lps k ⋆ F) m' → onErr ec m')
    (hnone : onNone m) (hsome : raw ≠ 0#64 → onSome raw m) :
    mAdoptTcOptRes Γc rt tc raw onErr onNone onSome m := by
  obtain ⟨e1, R1, hme1⟩ := hl.inv_err Δ lps k F m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      exact cCall_of_extSub hext (hl.dec_ok Δ lps k rt raw F m _ hrt hm fun _ m2 hm2 =>
        let ⟨e2, R2, hme2⟩ := hl.inv_err Δ lps k F m2 hm2
        ⟨e2, R2, hme2, herr e2 m2 hm2⟩) (by decide)
    · rw [ite_eq_right hr]; exact herr e1 m hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact hnone
    · rw [ite_eq_right hr0]; exact hsome hr0

theorem wRecDepthExit {env lkenv tc rtOk invCore den aux Γext}
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k F m cont} (hm : (invCore Δ lps k ⋆ F) m)
    (hc : ∀ m', (invCore Δ lps k ⋆ F) m' → cont m') :
    scopedRecDepthExit tc cont m :=
  let ⟨rd, R, hmr, hupd⟩ := hl.inv_rec_exit Δ lps k F m hm
  ⟨rd, R, hmr, fun m' hm' => hc m' (hupd m' hm')⟩

theorem wNatDepthExit {env lkenv tc rtOk invCore den aux Γext}
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k F m cont} (hm : (invCore Δ lps k ⋆ F) m)
    (hc : ∀ m', (invCore Δ lps k ⋆ F) m' → cont m') :
    scopedNatDepthExit tc cont m :=
  let ⟨nd, R, hmn, hupd⟩ := hl.inv_nat_depth Δ lps k F m hm
  ⟨nd, R, hmn, fun m' hm' => hc m' (hupd (nd - 1#32) m' hm')⟩

theorem wNatDepthEnter {env lkenv tc rtOk invCore den aux Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k F m onFail onOk} (hm : (invCore Δ lps k ⋆ F) m)
    (hfail : ∀ m', (invCore Δ lps k ⋆ F) m' → onFail m')
    (hok : ∀ m', (invCore Δ lps k ⋆ F) m' → onOk m') :
    scopedNatDepthEnter Γc tc onFail onOk m := by
  obtain ⟨err, Re, hme⟩ := hl.inv_err Δ lps k F m hm
  refine ⟨err, Re, hme, ?_⟩; dsimp only
  by_cases herr : err ≠ 0#32
  · rw [ite_eq_left herr]; exact hfail m hm
  · rw [ite_eq_right herr]
    obtain ⟨nd, Rn, hmn, hupd⟩ := hl.inv_nat_depth Δ lps k F m hm
    refine ⟨nd, Rn, hmn, ?_⟩
    by_cases hlim : (nd &&& 0xFFFFF#32).ult (scopedNatDepthLim nd) = false
    · rw [ite_eq_left hlim]
      exact cCall_of_extSub hext (hl.setErr_ok Δ lps k 14#32 0#64 0#64 0#64 F m _ hm hfail)
        (by decide)
    · rw [ite_eq_right hlim]; exact fun m1 hm1 => hok m1 (hupd (nd + 1#32) m1 hm1)

/-- Unified framed buffer predicate (`invCore ⋆ F` when `data = 0`, else `invCore ⋆ array64 ⋆ F`).
-/
@[expose] def bufFrame (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (data : BitVec 64)
    (ptrs : List (BitVec 64)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  invCore Δ lps k ⋆ (if data = 0#64 then F else array64 data ptrs ⋆ F)

theorem bufFrame_eq_ite {invCore : VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Δ lps k data ptrs F m} :
    bufFrame invCore Δ lps k data ptrs F m ↔
      (if data = 0#64 then (invCore Δ lps k ⋆ F) m
       else (invCore Δ lps k ⋆ (array64 data ptrs ⋆ F)) m) := by
  unfold bufFrame; split <;> rfl

theorem bufFrame_rd64 {invCore : VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Δ lps k data ptrs F m} (h : bufFrame invCore Δ lps k data ptrs F m)
    (hd : data ≠ 0#64) {i : Nat} (hi : i < ptrs.length) :
    ∃ R, (cell64 (data + BitVec.ofNat 64 (i * 8)) ptrs[i] ⋆ R) m := by
  have hm := bufFrame_eq_ite.mp h; rw [ite_eq_right hd] at hm
  rw [sep_comm (invCore Δ lps k), sep_assoc] at hm
  exact array64_frame_rd64 hm i hi

theorem wCollectArgs {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen} {Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k rt e eE F m cont}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m) (he : den.expr e eE)
    (hOom : ∀ m1, (invCore Δ lps k ⋆ F) m1 → cont 0#64 0#64 0#64 m1)
    (hOk : ∀ data sz hd hdE (argEs : List LkExpr) (argPtrs : List (BitVec 64)) m1,
      hd ≠ 0#64 → (data = 0#64 → sz = 0#64) → sz.toNat < 2 ^ 61 →
      eE = lkMkAppSpine hdE argEs → (∀ f a, hdE ≠ .app f a) →
      (hlenE : argEs.length = sz.toNat) → (hlenP : argPtrs.length = sz.toNat) → den.expr hd hdE →
      (∀ (i : Nat) (hi : i < sz.toNat),
        den.expr (argPtrs[i]'(hlenP.symm ▸ hi)) (argEs[i]'(hlenE.symm ▸ hi))) →
      bufFrame invCore Δ lps k data argPtrs F m1 →
      cont data sz hd m1) :
    collectAppArgsSpec Γc rt e cont m := by
  dsimp only [collectAppArgsSpec]
  refine cCall_of_extSub hext (hl.getAppNumArgs_ok Δ lps k e eE F m _ hm he fun n m1 hm1 hn => ?_)
    (by decide)
  dsimp only
  rcases hn with ⟨hdE0, argEs0, heq0, hlen0, hna0⟩
  by_cases hn0 : n = 0#64
  · rw [ite_eq_left hn0]
    have hnil : argEs0 = [] := List.eq_nil_of_length_eq_zero (by rw [hlen0, hn0]; rfl)
    subst hnil; dsimp only [lkMkAppSpine, List.foldl] at heq0; subst heq0
    exact hOk 0#64 0#64 e eE [] [] m1 (hl.denExpr_ne_zero e eE he) (fun _ => rfl) (by decide)
      rfl hna0 rfl rfl he (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (bufFrame_eq_ite.mpr (by simp [hm1]))
  · rw [ite_eq_right hn0]
    refine cCall_of_extSub hext (hl.u64VecAlloc_ok Δ lps k rt n F m1 _ hrt hm1
      fun raw m2 hraw0 hrawOk => ?_) (by decide)
    dsimp only
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact hOom m2 (hraw0 hr0)
    · rw [ite_eq_right hr0]
      obtain ⟨hnlt, old, holdLen, hm2⟩ := hrawOk hr0
      refine cCall_of_extSub hext (hl.u64VecFillFwd_ok Δ lps k e eE raw n old F m2 _ hm2 he
        holdLen hnlt ⟨hdE0, argEs0, heq0, hlen0⟩ fun hd m3 hfill => ?_) (by decide)
      rcases hfill with ⟨hdE, argEs, argPtrs, hlenE, hlenP, heq, hna, hdHd, hdenArgs, hm3⟩
      exact hOk raw n hd hdE argEs argPtrs m3 (hl.denExpr_ne_zero hd hdE hdHd)
        (fun h => absurd h hr0) hnlt heq hna hlenE hlenP hdHd hdenArgs
        (bufFrame_eq_ite.mpr (by rw [ite_eq_right hr0]; exact hm3))

theorem wCollectRevArgs {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen} {Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k rt e fE aE F m cont}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m) (he : den.expr e (.app fE aE))
    (hOom : ∀ m1, (invCore Δ lps k ⋆ F) m1 → cont 0#64 0#64 0#64 m1)
    (hOk : ∀ data sz hd hdE (argEs : List LkExpr) (revPtrs : List (BitVec 64)) m1,
      data ≠ 0#64 → hd ≠ 0#64 → 0 < sz.toNat → sz.toNat < 2 ^ 61 →
      LkExpr.app fE aE = lkMkAppSpine hdE argEs →
      (hlenE : argEs.length = sz.toNat) → (hlenP : revPtrs.length = sz.toNat) → den.expr hd hdE →
      (∀ (i : Nat) (hi : i < sz.toNat),
        den.expr (revPtrs[sz.toNat - 1 - i]'(by omega)) (argEs[i]'(hlenE.symm ▸ hi))) →
      (invCore Δ lps k ⋆ (array64 data revPtrs ⋆ F)) m1 →
      cont data sz hd m1) :
    whnfCollectAppRevArgs Γc rt e cont m := by
  dsimp only [whnfCollectAppRevArgs]
  refine cCall_of_extSub hext (hl.getAppNumArgs_ok Δ lps k e (.app fE aE) F m _ hm he
    fun n m1 hm1 hn => ?_) (by decide)
  dsimp only
  rcases hn with ⟨hdE0, argEs0, heq0, hlen0, hna0⟩
  have hn0 : n ≠ 0#64 := by
    intro hz
    have hnil : argEs0 = [] := List.eq_nil_of_length_eq_zero (by rw [hlen0, hz]; rfl)
    subst hnil; dsimp only [lkMkAppSpine, List.foldl] at heq0
    exact hna0 fE aE heq0.symm
  have hnpos : 0 < n.toNat := by
    have : n.toNat ≠ 0 := fun hz => hn0 (BitVec.eq_of_toNat_eq hz); omega
  rw [ite_eq_right hn0]
  refine cCall_of_extSub hext (hl.u64VecAlloc_ok Δ lps k rt n F m1 _ hrt hm1
    fun raw m2 hraw0 hrawOk => ?_) (by decide)
  dsimp only
  by_cases hr0 : raw = 0#64
  · rw [ite_eq_left hr0]; exact hOom m2 (hraw0 hr0)
  · rw [ite_eq_right hr0]
    obtain ⟨hnlt, old, holdLen, hm2⟩ := hrawOk hr0
    refine cCall_of_extSub hext (hl.u64VecFillRev_ok Δ lps k e (.app fE aE) raw n old F m2 _ hm2
      he holdLen hnlt ⟨hdE0, argEs0, heq0, hlen0⟩ fun hd m3 hfill => ?_) (by decide)
    rcases hfill with ⟨hdE, argEs, revPtrs, hlenE, hlenP, heq, hdHd, hdenArgs, hm3⟩
    exact hOk raw n hd hdE argEs revPtrs m3 hr0 (hl.denExpr_ne_zero hd hdE hdHd) hnpos hnlt heq
      hlenE hlenP hdHd hdenArgs hm3

theorem wVecFree {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen} {Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k rt data ptrs F m cont}
    (hrt : rtOk rt) (hm : bufFrame invCore Δ lps k data ptrs F m)
    (hc : ∀ m', (invCore Δ lps k ⋆ F) m' → cont m') :
    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) cont m := by
  refine cCall_of_extSub hext (hl.u64VecFree_ok Δ lps k rt data F m _ hrt ?_ hc) (by decide)
  have hm' := bufFrame_eq_ite.mp hm
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at hm' ⊢; exact hm'
  · rw [ite_eq_right hd] at hm' ⊢; exact ⟨ptrs, hm'⟩

theorem wTcFindCinfo {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen} {Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k nm nmN F m cont}
    (hm : (invCore Δ lps k ⋆ F) m) (hnm : den.name nm nmN)
    (hc : ∀ ci m', (invCore Δ lps k ⋆ F) m' →
      (ci ≠ 0#64 → ∃ ciV, aux.cinfo ci ciV ∧ ciV.name = nmN ∧ lkenv.find? nmN = some ciV) →
      cont ci m') :
    whnfTcFindCinfo Γc tc nm cont m := by
  obtain ⟨st, R1, h1, rt2, R2, h2, hrt2, pool2, R3, h3, envP, R4, h4, _⟩ :=
    hl.inv_ptrs Δ lps k F m hm
  refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
  by_cases henv : envP ≠ 0#64
  · rw [ite_eq_left henv]
    refine ⟨rt2, R2, h2, pool2, R3, h3, ?_⟩
    exact cCall_of_extSub hext
      (hl.envFindRt_ok Δ lps k rt2 pool2 envP nm nmN F m _ hrt2 hm hnm hc) (by decide)
  · rw [ite_eq_right henv]; exact hc 0#64 m hm fun h => (h rfl).elim

theorem wRecTcFindCinfo {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen} {Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k nm nmN F m cont}
    (hm : (invCore Δ lps k ⋆ F) m) (hnm : den.name nm nmN)
    (hc : ∀ ci m', (invCore Δ lps k ⋆ F) m' →
      (ci ≠ 0#64 → ∃ ciV, aux.cinfo ci ciV ∧ ciV.name = nmN ∧ lkenv.find? nmN = some ciV) →
      cont ci m') :
    recTcFindCinfo Γc tc nm cont m :=
  wTcFindCinfo hext hl hm hnm hc

theorem wTcGetCinfo {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen} {Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k nm nmN F m onErr onOk}
    (hm : (invCore Δ lps k ⋆ F) m) (hnm : den.name nm nmN)
    (herr : ∀ ec m', (invCore Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ ci ciV m', (invCore Δ lps k ⋆ F) m' → aux.cinfo ci ciV →
      lkenv.find? nmN = some ciV → onOk ci m') :
    whnfTcGetCinfo Γc tc nm onErr onOk m := by
  refine wTcFindCinfo hext hl hm hnm fun ci m1 hm1 hci => ?_
  by_cases hc0 : ci = 0#64
  · rw [ite_eq_left hc0]; exact wFail hext hl hm1 herr
  · rw [ite_eq_right hc0]
    obtain ⟨ciV, haci, _, hfind⟩ := hci hc0
    exact hok ci ciV m1 hm1 haci hfind

theorem wNameEq {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen} {Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k pool a b aN bN F m cont}
    (hm : (invCore Δ lps k ⋆ F) m) (ha : den.name a aN) (hb : den.name b bN)
    (hc : ∀ eq m', (invCore Δ lps k ⋆ F) m' → (eq = true → aN = bN) → cont eq m') :
    whnfNameEq Γc pool a b cont m := by
  dsimp only [whnfNameEq]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; subst hab
    exact hc true m hm fun _ => hl.denName_func a aN bN ha hb
  · rw [ite_eq_right hab]
    exact cCall_of_extSub hext (hl.nameEq_ok Δ lps k pool a b aN bN F m _ hm ha hb
      fun r m1 hm1 hr => hc (decide (r ≠ 0#32)) m1 hm1 fun h => hr (of_decide_eq_true h))
      (by decide)

theorem wRecNameEq {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen} {Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k pool a b aN bN F m cont}
    (hm : (invCore Δ lps k ⋆ F) m) (ha : den.name a aN) (hb : den.name b bN)
    (hc : ∀ eq m', (invCore Δ lps k ⋆ F) m' → (eq = true → aN = bN) → cont eq m') :
    recNameEq Γc pool a b cont m :=
  wNameEq hext hl hm ha hb hc

theorem wRecIsInductConst {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen} {Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k iv ivV fn fnE F m onNo onYes}
    (hm : (invCore Δ lps k ⋆ F) m) (hiv : aux.inductVal iv ivV) (hfn : den.expr fn fnE)
    (hno : ∀ m', (invCore Δ lps k ⋆ F) m' → onNo m')
    (hyes : ∀ us m', (invCore Δ lps k ⋆ F) m' → fnE = .const ivV.toConstantVal.name us → onYes m') :
    recIsInductConst Γc tc iv fn onNo onYes m := by
  dsimp only [recIsInductConst]
  refine cCall_of_extSub hext (hl.tag_ok Δ lps k fn F m _ hm
    fun ft m1 hm1 h4 _ _ _ _ => ?_) (by decide)
  dsimp only
  by_cases hft : ft ≠ 4#32
  · rw [ite_eq_left hft]; exact hno m1 hm1
  · rw [ite_eq_right hft]
    have hft4 : ft = 4#32 := Decidable.of_not_not hft
    obtain ⟨fnNmN, us, rfl⟩ := h4 hft4 fnE hfn
    refine cCall_of_extSub hext (hl.ctorGet_ok Δ lps k fn 0#32 F m1 _ hm1
      fun fnNm m2 hm2 _ _ _ hnm _ _ _ => ?_) (by decide)
    obtain ⟨st, R1, h1, _, _, _, _, pool, R3, h3, _, _, _, _⟩ := hl.inv_ptrs Δ lps k F m2 hm2
    refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
    refine cCall_of_extSub hext (hl.ctorGet_ok Δ lps k iv 0#32 F m2 _ hm2
      fun cval m3 hm3 _ _ _ _ _ _ hcval => ?_) (by decide)
    refine cCall_of_extSub hext (hcval rfl ivV hiv m3 F _ hm3 fun indNm m4 hm4 hindNm => ?_)
      (by decide)
    refine wRecNameEq hext hl hm4 (hnm rfl fnNmN us hfn) hindNm fun eq m5 hm5 heq => ?_
    cases eq
    · simp only [↓reduceIte]; exact hno m5 hm5
    · simp only [Bool.true_eq_false, ↓reduceIte]; exact hyes us m5 hm5 (by rw [heq rfl])

theorem wRecIsDefEqExt {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen} {Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k t s t' s' T F m onErr onOk}
    (hm : (invCore Δ lps k ⋆ F) m)
    (hDefEq : ∀ {m' Q'}, (invCore Δ lps k ⋆ F) m' →
      (∀ res m'', (invCore Δ lps k ⋆ F) m'' →
        (res ≠ 2#32 → res ≠ 0#32 → env.IsDefEq lps.length Δ.toVCtx t' s' T) → Q' (res, ()) m'') →
      Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m' Q' (fun _ _ _ _ => False))
    (herr : ∀ ec m', (invCore Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ b m', (invCore Δ lps k ⋆ F) m' →
      (b = true → env.IsDefEq lps.length Δ.toVCtx t' s' T) → onOk b m') :
    recIsDefEqExt Γc tc t s onErr onOk m := by
  dsimp only [recIsDefEqExt]
  refine cCall_intro (hDefEq hm fun r m1 hm1 hr => ?_); dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]; exact wErrCode hext hl hm1 herr
  · rw [ite_eq_right hr2]
    exact hok (decide (r ≠ 0#32)) m1 hm1 fun hne => hr hr2 (of_decide_eq_true hne)

theorem wRecIsPropExt {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen} {Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k e F m onErr onOk}
    (hm : (invCore Δ lps k ⋆ F) m)
    (hIsProp : ∀ {m' Q'}, (invCore Δ lps k ⋆ F) m' →
      (∀ res m'', (invCore Δ lps k ⋆ F) m'' → Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, e, ()) m' Q' (fun _ _ _ _ => False))
    (herr : ∀ ec m', (invCore Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ b m', (invCore Δ lps k ⋆ F) m' → onOk b m') :
    recIsPropExt Γc tc e onErr onOk m := by
  dsimp only [recIsPropExt]
  refine cCall_intro (hIsProp hm fun r m1 hm1 => ?_); dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]; exact wErrCode hext hl hm1 herr
  · rw [ite_eq_right hr2]; exact hok (decide (r ≠ 0#32)) m1 hm1

theorem wRecInferExt {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen} {Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k rt e eE F m onErr onOk}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hInf : ∀ {m' Q'}, (invCore Δ lps k ⋆ F) m' →
      (∀ r m'', (invCore Δ lps k ⋆ F) m'' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, e, ()) m' Q' (fun _ _ _ _ => False))
    (herr : ∀ ec m', (invCore Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ r m', (invCore Δ lps k ⋆ F) m' →
      TcInferPost env lkenv lps den.expr Δ eE r → onOk r m') :
    recInferExt Γc rt tc e onErr onOk m := by
  dsimp only [recInferExt]
  refine cCall_intro (hInf hm fun raw m1 hm1 hraw => ?_)
  exact wAdoptTcRes hext hl hrt hm1 herr fun h0 => hok raw m1 hm1 (hraw h0)

theorem wRecWhnfMajor {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen} {Γext Γc}
    (hext : ExtSub Γext Γc) (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    {Δ lps k rt e flags e' T F m onErr onOk}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hWhnf : ∀ {m' Q'}, (invCore Δ lps k ⋆ F) m' →
      (∀ r m'', (invCore Δ lps k ⋆ F) m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, e, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnfC : ∀ {cr' cp' m' Q'}, (invCore Δ lps k ⋆ F) m' →
      (∀ r m'', (invCore Δ lps k ⋆ F) m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, e, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (herr : ∀ ec m', (invCore Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ r r' m', (invCore Δ lps k ⋆ F) m' →
      denVOf env lkenv lps den.expr Δ r r' → env.IsDefEq lps.length Δ.toVCtx e' r' T → onOk r m') :
    recWhnfMajor Γc rt tc e flags onErr onOk m := by
  dsimp only [recWhnfMajor]
  by_cases hfl : (flags &&& 1#32) ≠ 0#32
  · rw [ite_eq_left hfl]
    refine cCall_intro (hWhnfC hm fun raw m1 hm1 hraw => ?_)
    exact wAdoptTcRes hext hl hrt hm1 herr fun h0 =>
      let ⟨r', hdr', hdeq⟩ := hraw h0; hok raw r' m1 hm1 hdr' hdeq
  · rw [ite_eq_right hfl]
    refine cCall_intro (hWhnf hm fun raw m1 hm1 hraw => ?_)
    exact wAdoptTcRes hext hl hrt hm1 herr fun h0 =>
      let ⟨r', hdr', hdeq⟩ := hraw h0; hok raw r' m1 hm1 hdr' hdeq

/-! ### BitVec, Spine, & Buffer-Swap Utilities -/

theorem bv64_mul8_eq (x : BitVec 64) (hlt : x.toNat < 2 ^ 61) :
    x * 8#64 = BitVec.ofNat 64 (x.toNat * 8) := by
  have _ := hlt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat]

theorem bv64_add_toNat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv64_sub_toNat (a b : BitVec 64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

theorem bv64_ult_iff (a b : BitVec 64) : a.ult b = true ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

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

theorem bufFrame_swap {invCore : VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Δ lps k d1 d2 p1 p2 F m} :
    bufFrame invCore Δ lps k d2 p2 (if d1 = 0#64 then F else array64 d1 p1 ⋆ F) m ↔
      bufFrame invCore Δ lps k d1 p1 (if d2 = 0#64 then F else array64 d2 p2 ⋆ F) m := by
  unfold bufFrame
  by_cases h1 : d1 = 0#64 <;> by_cases h2 : d2 = 0#64
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]
    constructor <;> intro h <;> fperm h

/-! ### Shared Framed Postcondition & Internal-Callee Abbreviations -/

abbrev OptDefEqQ (env : SpecVEnv) (lkenv : LkEnv)
    (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (k : Nat) (Δ : VLCtx) (lps : List LkName) (e' A : VExpr)
    (F : Mem 64 → Prop) (Q : Post tExpOE) : Prop :=
  ∀ ok hv r err m', (invCore Δ lps k ⋆ F) m' →
    (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
      env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m'

abbrev ExpDefEqQ (env : SpecVEnv) (lkenv : LkEnv)
    (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (k : Nat) (Δ : VLCtx) (lps : List LkName) (e' A : VExpr)
    (F : Mem 64 → Prop) (Q : Post tExpE) : Prop :=
  ∀ ok r err m', (invCore Δ lps k ⋆ F) m' →
    (ok = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
      env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, r, err, ()) m'

abbrev WhnfFnOk (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (Δ : VLCtx) (lps : List LkName) (rt : BitVec 64) (F : Mem 64 → Prop) : Prop :=
  ∀ {x xE x' T m' Q'}, (invCore Δ lps k ⋆ F) m' → den.expr x xE →
    TrExprS env lkenv lps Δ xE x' → env.HasType lps.length Δ.toVCtx x' T →
    ExpDefEqQ env lkenv invCore den k Δ lps x' T F Q' →
    Γc "lean__tc_whnf" t3 tExpE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)

abbrev LkWhnfOk (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (Δ : VLCtx) (lps : List LkName) (F : Mem 64 → Prop) : Prop :=
  ∀ {x x' T m' Q'}, (invCore Δ lps k ⋆ F) m' →
    denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
    (∀ r m'', (invCore Δ lps k ⋆ F) m'' →
      (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
    Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)

abbrev LkWhnfCoreOk (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (Δ : VLCtx) (lps : List LkName) (F : Mem 64 → Prop) : Prop :=
  ∀ {x x' T cr' cp' m' Q'}, (invCore Δ lps k ⋆ F) m' →
    denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
    (∀ r m'', (invCore Δ lps k ⋆ F) m'' →
      (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
    Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)

abbrev LkInferOk (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (Δ : VLCtx) (lps : List LkName) (F : Mem 64 → Prop) : Prop :=
  ∀ {x xE m' Q'}, (invCore Δ lps k ⋆ F) m' → den.expr x xE →
    TcInferPre env lkenv lps Δ true xE →
    (∀ r m'', (invCore Δ lps k ⋆ F) m'' →
      (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ xE r) → Q' (r, ()) m'') →
    Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)

abbrev LkIsDefEqOk (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (Δ : VLCtx) (lps : List LkName) (F : Mem 64 → Prop) : Prop :=
  ∀ {t s t' s' T m' Q'}, (invCore Δ lps k ⋆ F) m' →
    denVOf env lkenv lps den.expr Δ t t' → denVOf env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' T → (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ res m'', (invCore Δ lps k ⋆ F) m'' →
      (res ≠ 2#32 → res ≠ 0#32 → env.IsDefEq lps.length Δ.toVCtx t' s' T) → Q' (res, ()) m'') →
    Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m' Q' (fun _ _ _ _ => False)

abbrev LkIsPropOk (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (Δ : VLCtx) (lps : List LkName) (F : Mem 64 → Prop) : Prop :=
  ∀ {x xE m' Q'}, (invCore Δ lps k ⋆ F) m' → den.expr x xE →
    TcInferPre env lkenv lps Δ true xE →
    (∀ res m'', (invCore Δ lps k ⋆ F) m'' → Q' (res, ()) m'') →
    Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False)

abbrev MkNullaryOk (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (aux : TcAuxDen)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (rt : BitVec 64)
    (F : Mem 64 → Prop) : Prop :=
  ∀ {iv' ty np' indV' ty' w m' Q'}, (invCore Δ lps k ⋆ F) m' →
    aux.inductVal iv' indV' → IsKTargetInEnv env lkenv indV' → np'.toNat = indV'.numParams →
    HeadIsConst den.expr ty indV'.toConstantVal.name →
    denVOf env lkenv lps den.expr Δ ty ty' → env.HasType lps.length Δ.toVCtx ty' (.sort w) →
    (∀ ok hv nc err m'', (invCore Δ lps k ⋆ F) m'' →
      (ok = true → hv = true → ∃ ncE nc' T,
        den.expr nc ncE ∧ TrExprS env lkenv lps Δ ncE nc' ∧
        env.HasType lps.length Δ.toVCtx nc' T ∧
        (∀ x' w', env.HasType lps.length Δ.toVCtx x' ty' →
          env.IsDefEq lps.length Δ.toVCtx ty' T (.sort w') →
          env.IsDefEq lps.length Δ.toVCtx x' nc' ty')) →
      Q' (ok, hv, nc, err, ()) m'') →
    Γc "lean__tc_mk_nullary_cnstr" t5 tExpOE (rt, tc, iv', ty, np', ()) m' Q'
      (fun _ _ _ _ => False)

abbrev ExpandEtaOk (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (aux : TcAuxDen)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (rt : BitVec 64)
    (F : Mem 64 → Prop) : Prop :=
  ∀ {iv' eTy x indV' eTy' x' T m' Q'}, (invCore Δ lps k ⋆ F) m' →
    aux.inductVal iv' indV' → IsEtaStructInEnv env lkenv indV' →
    HeadIsConst den.expr eTy indV'.toConstantVal.name →
    denVOf env lkenv lps den.expr Δ eTy eTy' → denVOf env lkenv lps den.expr Δ x x' →
    env.HasType lps.length Δ.toVCtx x' eTy' → env.HasType lps.length Δ.toVCtx x' T →
    ExpDefEqQ env lkenv invCore den k Δ lps x' T F Q' →
    Γc "lean__tc_expand_eta_struct" t5 tExpE (rt, tc, iv', eTy, x, ()) m' Q'
      (fun _ _ _ _ => False)

abbrev ToCnstrWhenKOk (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (aux : TcAuxDen)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (rt : BitVec 64)
    (F : Mem 64 → Prop) : Prop :=
  ∀ {iv np x flags indV x' T m' Q'}, (invCore Δ lps k ⋆ F) m' →
    aux.inductVal iv indV → IsKTargetInEnv env lkenv indV → np.toNat = indV.numParams →
    denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
    ExpDefEqQ env lkenv invCore den k Δ lps x' T F Q' →
    Γc "lean__tc_to_cnstr_when_K" recT5i tExpE (rt, tc, iv, np, x, flags, ()) m' Q'
      (fun _ _ _ _ => False)

abbrev ToCnstrWhenStructOk (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invCore : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (aux : TcAuxDen)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (rt : BitVec 64)
    (F : Mem 64 → Prop) : Prop :=
  ∀ {iv x flags indV x' T m' Q'}, (invCore Δ lps k ⋆ F) m' →
    aux.inductVal iv indV → lkenv.find? indV.toConstantVal.name = some (.inductInfo indV) →
    denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
    ExpDefEqQ env lkenv invCore den k Δ lps x' T F Q' →
    Γc "lean__tc_to_cnstr_when_structure" recT4i tExpE (rt, tc, iv, x, flags, ()) m' Q'
      (fun _ _ _ _ => False)

end

/-! ## 6. Fields 2–5: Binary `Nat` Deep-WP Proofs (`bin_nat_op`, `pow`, `shiftLeft`, `pred`) -/

local macro "wcallB" hext:ident h:term : tactic =>
  `(tactic| (refine cCall_of_extSub $hext ($h) (by decide)))

private theorem binNat_args_prefix {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hmE : TcEnvMetaExt env lkenv den.expr)
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt e fnm a1E a2E e' A F m} {Q : Post tExpOE}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hd : den.expr e (.app (.app (.const fnm []) a1E) a2E))
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hWhnf : WhnfFnOk env lkenv tc invCore den Γc k Δ lps rt F)
    (hQ : OptDefEqQ env lkenv invCore den k Δ lps e' A F Q)
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hcont : ∀ arg1 arg2 v1 v2 n1 n2 m4, (invCore Δ lps k ⋆ F) m4 →
      den.nat v1 n1 → den.nat v2 n2 →
      env.IsDefEq lps.length Δ.toVCtx e'
        (.app (.app (.const (lkNameToVName fnm) []) (trNatLit n1)) (trNatLit n2)) A →
      cont arg1 arg2 v1 v2 m4) :
    cGet Γc e 0#32 (fun ef => cGet Γc ef 1#32 (fun a1 =>
    cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, a1, ()) (fun (ok1, arg1, err1, ()) m1 =>
      if ok1 = false then Q (false, false, 0#64, err1, ()) m1
      else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg1, ()) (fun v1 m2 =>
        if v1 = 0#64 then cDec Γc rt arg1 (fun m' => Q (true, false, 0#64, 0#32, ()) m') m2
        else cGet Γc e 1#32 (fun a2 =>
          cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, a2, ()) (fun (ok2, arg2, err2, ()) m3 =>
            if ok2 = false then
              cDec Γc rt arg1 (fun m' => Q (false, false, 0#64, err2, ()) m') m3
            else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg2, ()) (fun v2 m4 =>
              if v2 = 0#64 then
                cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (true, false, 0#64, 0#32, ()) m')) m4
              else cont arg1 arg2 v1 v2 m4) m3)) m2) m1))) m := by
  have hwf := hl.inv_ctx_wf Δ lps k F m hm
  cases htr with
  | app htr1 htrA2 =>
    cases htr1 with
    | app htrC htrA1 =>
      cases htrC with
      | const hls =>
        cases hls
        obtain ⟨B2, C2, hf1T, ha2T, _⟩ := hmE.app_inv hwf heT
        obtain ⟨B1, _, _, ha1T, _⟩ := hmE.app_inv hwf hf1T
        wcallB hext (hl.ctorGet_ok Δ lps k e 0#32 F m _ hm fun ef m0 hm0 _ hf _ _ _ _ _ => ?_)
        have hdEf := hf rfl _ _ hd
        wcallB hext (hl.ctorGet_ok Δ lps k ef 1#32 F m0 _ hm0
          fun a1 m0b hm0b _ _ ha1 _ _ _ _ => ?_)
        refine cCall_intro (hWhnf hm0b (ha1 rfl _ _ hdEf) htrA1 ha1T
          fun ok1 arg1 err1 m1 hm1 harg1 => ?_)
        dsimp only; cases ok1
        · simp only [↓reduceIte]; exact hQ false false 0#64 err1 m1 hm1 fun hc => by cases hc
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨a1', hda1', hdeq1⟩ := harg1 rfl
          wcallB hext (hl.exprToNatVal_ok Δ lps k arg1 F m1 _ hm1 fun v1 m2 hm2 hv1 => ?_)
          dsimp only; by_cases hv10 : v1 = 0#64
          · rw [ite_eq_left hv10]
            wcallB hext (hl.dec_ok Δ lps k rt arg1 F m2 _ hrt hm2 fun _ m' hm' =>
              hQ true false 0#64 0#32 m' hm' fun _ hc => by cases hc)
          · rw [ite_eq_right hv10]
            obtain ⟨n1, hdn1, heq1⟩ := hv1 hv10
            have ha1Eq : a1' = trNatLit n1 := heq1 a1' hda1'
            wcallB hext (hl.ctorGet_ok Δ lps k e 1#32 F m2 _ hm2
              fun a2 m2b hm2b _ _ ha2 _ _ _ _ => ?_)
            refine cCall_intro (hWhnf hm2b (ha2 rfl _ _ hd) htrA2 ha2T
              fun ok2 arg2 err2 m3 hm3 harg2 => ?_)
            dsimp only; cases ok2
            · simp only [↓reduceIte]
              wcallB hext (hl.dec_ok Δ lps k rt arg1 F m3 _ hrt hm3 fun _ m' hm' =>
                hQ false false 0#64 err2 m' hm' fun hc => by cases hc)
            · simp only [Bool.true_eq_false, ↓reduceIte]
              obtain ⟨a2', hda2', hdeq2⟩ := harg2 rfl
              wcallB hext (hl.exprToNatVal_ok Δ lps k arg2 F m3 _ hm3 fun v2 m4 hm4 hv2 => ?_)
              dsimp only; by_cases hv20 : v2 = 0#64
              · rw [ite_eq_left hv20]
                wcallB hext (hl.dec_ok Δ lps k rt arg2 F m4 _ hrt hm4 fun _ m5 hm5 => ?_)
                wcallB hext (hl.dec_ok Δ lps k rt arg1 F m5 _ hrt hm5 fun _ m6 hm6 =>
                  hQ true false 0#64 0#32 m6 hm6 fun _ hc => by cases hc)
              · rw [ite_eq_right hv20]
                obtain ⟨n2, hdn2, heq2⟩ := hv2 hv20
                have ha2Eq : a2' = trNatLit n2 := heq2 a2' hda2'
                exact hcont arg1 arg2 v1 v2 n1 n2 m4 hm4 hdn1 hdn2
                  (isDefEq_binNat_congr hmE hwf heT (ha1Eq ▸ hdeq1) (ha2Eq ▸ hdeq2))

private theorem binNat_do_arith {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hmE : TcEnvMetaExt env lkenv den.expr)
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt op arg1 arg2 v1 v2 n1 n2 fnm e' A F m} {Q : Post tExpOE}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hdn1 : den.nat v1 n1) (hdn2 : den.nat v2 n2)
    (hop : op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
      op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32)
    (hcongr : env.IsDefEq lps.length Δ.toVCtx e'
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit n1)) (trNatLit n2)) A)
    (hred : env.IsDefEq lps.length Δ.toVCtx
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit n1)) (trNatLit n2))
      (trNatLit (lkNatBinOpEval op n1 n2)) (.const vNameNat []))
    (hQ : OptDefEqQ env lkenv invCore den k Δ lps e' A F Q) :
    mTcStPool tc (fun _ pool =>
      cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
        (rt, pool, op, v1, v2, ()) (fun rRaw =>
          mAdoptExpr Γc tc rRaw
            (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
              (fun m' => Q (false, false, 0#64, ec, ()) m')))
            (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
              (fun m' => Q (true, true, res, 0#32, ()) m'))))) m := by
  have hwf := hl.inv_ctx_wf Δ lps k F m hm
  obtain ⟨st, R1, h1, _, _, _, _, pool, R3, h3, _, _, _, _⟩ := hl.inv_ptrs Δ lps k F m hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  wcallB hext (hl.reduceNatBinop_ok Δ lps k rt pool op v1 v2 n1 n2 F m _ hrt hm hdn1 hdn2
    fun rRaw m5 hm5 hrRaw => ?_)
  refine wAdoptExpr hext hl hm5
    (fun ec m6 hm6 => by
      wcallB hext (hl.dec_ok Δ lps k rt arg2 F m6 _ hrt hm6 fun _ m7 hm7 => ?_)
      wcallB hext (hl.dec_ok Δ lps k rt arg1 F m7 _ hrt hm7 fun _ m8 hm8 =>
        hQ false false 0#64 ec m8 hm8 fun hc => by cases hc))
    (fun hr0 => ?_)
  have hdRes := (hrRaw hr0).1 hop
  wcallB hext (hl.dec_ok Δ lps k rt arg2 F m5 _ hrt hm5 fun _ m6 hm6 => ?_)
  wcallB hext (hl.dec_ok Δ lps k rt arg1 F m6 _ hrt hm6 fun _ m7 hm7 =>
    hQ true true rRaw 0#32 m7 hm7 fun _ _ =>
      ⟨trNatLit (lkNatBinOpEval op n1 n2), ⟨.lit (.natVal _), hdRes, .lit⟩,
        .trans hcongr (hmE.cast_defeq hwf hred hcongr.refl_r)⟩)

public section

/-- Field 2: `lean__tc_reduce_bin_nat_op` (`leanTcReduceBinNatOpSpec`, guarded by
`LkNatBinOpMatch fnm op`). -/
theorem reduce_bin_nat_op_deep_wp {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hmE : TcEnvMetaExt env lkenv den.expr)
    (hr : WhnfRecCicRules env lkenv)
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt op e cs fnm a1E a2E e' A F m Q}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hd : den.expr e (.app (.app (.const fnm []) a1E) a2E))
    (hop : LkNatBinOpMatch fnm op)
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hWhnf : WhnfFnOk env lkenv tc invCore den Γc k Δ lps rt F)
    (hQ : OptDefEqQ env lkenv invCore den k Δ lps e' A F Q) :
    leanTcReduceBinNatOpSpec Γc (rt, tc, op, e, cs, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hl.inv_ctx_wf Δ lps k F m hm
  have hopDisj : op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
      op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32 := by
    rcases hop with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  dsimp only [leanTcReduceBinNatOpSpec]
  refine binNat_args_prefix hmE hl hext hrt hm hd htr heT hWhnf hQ (cont := fun arg1 arg2 v1 v2 =>
    mTcStPool tc (fun _ pool =>
      cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
        (rt, pool, op, v1, v2, ()) (fun rRaw =>
          mAdoptExpr Γc tc rRaw
            (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
              (fun m' => Q (false, false, 0#64, ec, ()) m')))
            (fun res m5 =>
              let retOk (m6 : Mem 64) : Prop :=
                cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (true, true, res, 0#32, ()) m')) m6
              if cs = true then
                cGet Γc res 0#32 (fun lit => cGet Γc lit 0#32 (fun rnat =>
                  cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (rnat, ()) (fun nb =>
                    cCall1 Γc "lk_tc_check_nat_size" t2 i32 (tc, nb, ()) (fun ok m6 =>
                      if ok = 0#32 then
                        mRd32 (tc + 72#64) (fun ec =>
                          cDec Γc rt res (cDec Γc rt arg2 (cDec Γc rt arg1
                            (fun m' => Q (false, false, 0#64, ec, ()) m')))) m6
                      else retOk m6)))) m5
              else retOk m5))))
    fun arg1 arg2 v1 v2 n1 n2 m4 hm4 hdn1 hdn2 hcongr => ?_
  obtain ⟨st, R1, h1, _, _, _, _, pool, R3, h3, _, _, _, _⟩ := hl.inv_ptrs Δ lps k F m4 hm4
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  wcallB hext (hl.reduceNatBinop_ok Δ lps k rt pool op v1 v2 n1 n2 F m4 _ hrt hm4 hdn1 hdn2
    fun rRaw m5 hm5 hrRaw => ?_)
  refine wAdoptExpr hext hl hm5
    (fun ec m6 hm6 => by
      wcallB hext (hl.dec_ok Δ lps k rt arg2 F m6 _ hrt hm6 fun _ m7 hm7 => ?_)
      wcallB hext (hl.dec_ok Δ lps k rt arg1 F m7 _ hrt hm7 fun _ m8 hm8 =>
        hQ false false 0#64 ec m8 hm8 fun hc => by cases hc))
    (fun hr0 => ?_)
  have hdRes := (hrRaw hr0).1 hopDisj
  have hred := isDefEq_natBinOp_of_sound (U := lps.length) (Γ := Δ.toVCtx) (a := n1) (b := n2)
    hmE.closed hr.natOps hop
  have hRetOk : ∀ m6, (invCore Δ lps k ⋆ F) m6 →
      cDec Γc rt arg2 (cDec Γc rt arg1 (fun m' => Q (true, true, rRaw, 0#32, ()) m')) m6 :=
    fun m6 hm6 => by
      wcallB hext (hl.dec_ok Δ lps k rt arg2 F m6 _ hrt hm6 fun _ m7 hm7 => ?_)
      wcallB hext (hl.dec_ok Δ lps k rt arg1 F m7 _ hrt hm7 fun _ m8 hm8 =>
        hQ true true rRaw 0#32 m8 hm8 fun _ _ =>
          ⟨trNatLit (lkNatBinOpEval op n1 n2), ⟨.lit (.natVal _), hdRes, .lit⟩,
            .trans hcongr (hmE.cast_defeq hwf hred hcongr.refl_r)⟩)
  cases cs
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hRetOk m5 hm5
  · simp only [↓reduceIte]
    wcallB hext (hl.ctorGet_ok Δ lps k rRaw 0#32 F m5 _ hm5 fun lit m6 hm6 _ _ _ _ _ _ _ => ?_)
    wcallB hext (hl.ctorGet_ok Δ lps k lit 0#32 F m6 _ hm6 fun rnat m7 hm7 _ _ _ _ _ _ _ => ?_)
    wcallB hext (hl.natSizeInBytes_ok Δ lps k rnat F m7 _ hm7 fun (nb, ()) m8 hm8 => ?_)
    wcallB hext (hl.checkNatSize_ok Δ lps k nb F m8 _ hm8 fun (okS, ()) m9 hm9 => ?_); dsimp only
    by_cases hok0 : okS = 0#32
    · rw [ite_eq_left hok0]
      obtain ⟨ec, Rec, hmec⟩ := hl.inv_err Δ lps k F m9 hm9
      refine ⟨ec, Rec, hmec, ?_⟩
      wcallB hext (hl.dec_ok Δ lps k rt rRaw F m9 _ hrt hm9 fun _ m10 hm10 => ?_)
      wcallB hext (hl.dec_ok Δ lps k rt arg2 F m10 _ hrt hm10 fun _ m11 hm11 => ?_)
      wcallB hext (hl.dec_ok Δ lps k rt arg1 F m11 _ hrt hm11 fun _ m12 hm12 =>
        hQ false false 0#64 ec m12 hm12 fun hc => by cases hc)
    · rw [ite_eq_right hok0]; exact hRetOk m9 hm9

/-- Field 3: `lean__tc_reduce_pow` (`leanTcReducePowSpec`, guarded by `fnm = Nat.pow`). -/
theorem reduce_pow_deep_wp {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hmE : TcEnvMetaExt env lkenv den.expr)
    (hr : WhnfRecCicRules env lkenv)
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt e fnm a1E a2E e' A F m Q}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hd : den.expr e (.app (.app (.const fnm []) a1E) a2E))
    (hfnm : fnm = lkStrName2 "Nat" "pow")
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hWhnf : WhnfFnOk env lkenv tc invCore den Γc k Δ lps rt F)
    (hQ : OptDefEqQ env lkenv invCore den k Δ lps e' A F Q) :
    leanTcReducePowSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  subst hfnm
  dsimp only [leanTcReducePowSpec]
  refine binNat_args_prefix hmE hl hext hrt hm hd htr heT hWhnf hQ
    (cont := fun arg1 arg2 base exp =>
    cCall1 Γc "lk_tc_get_count_arg" t2 i64 (tc, exp, ()) (fun cnt m5 =>
      let doPow (m6 : Mem 64) : Prop :=
        mTcStPool tc (fun _ pool =>
          cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
            (rt, pool, 8#32, base, exp, ()) (fun rRaw =>
              mAdoptExpr Γc tc rRaw
                (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (false, false, 0#64, ec, ()) m')))
                (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (true, true, res, 0#32, ()) m'))))) m6
      if cnt = 0xFFFFFFFFFFFFFFFF#64 then
        mRd32 (tc + 72#64) (fun ec =>
          cDec Γc rt arg2 (cDec Γc rt arg1 (fun m' => Q (false, false, 0#64, ec, ()) m'))) m5
      else if base ≠ 1#64 ∧ base ≠ 3#64 ∧ cnt ≠ 0#64 then
        cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (base, ()) (fun bsz =>
          mRd64 (tc + 112#64) (fun maxSz m6 =>
            if (maxSz / cnt).ult bsz = true then
              mTcFail Γc tc 16#32 0#64 0#64 0#64 (fun ec =>
                cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (false, false, 0#64, ec, ()) m'))) m6
            else doPow m6)) m5
      else doPow m5))
    fun arg1 arg2 base exp n1 n2 m4 hm4 hdn1 hdn2 hcongr => ?_
  have hred := tc_reduce_nat_sound (U := lps.length) (Γ := Δ.toVCtx) hmE.closed
    (hr.natOps.nat_pow n1 n2) trivial
  have hdoPow : ∀ m6, (invCore Δ lps k ⋆ F) m6 →
      mTcStPool tc (fun _ pool =>
        cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
          (rt, pool, 8#32, base, exp, ()) (fun rRaw =>
            mAdoptExpr Γc tc rRaw
              (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                (fun m' => Q (false, false, 0#64, ec, ()) m')))
              (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
                (fun m' => Q (true, true, res, 0#32, ()) m'))))) m6 := fun m6 hm6 =>
    binNat_do_arith hmE hl hext hrt hm6 hdn1 hdn2 (by simp) hcongr hred hQ
  wcallB hext (hl.getCountArg_ok Δ lps k exp F m4 _ hm4 fun (cnt, ()) m5 hm5 => ?_); dsimp only
  by_cases hcnt : cnt = 0xFFFFFFFFFFFFFFFF#64
  · rw [ite_eq_left hcnt]
    obtain ⟨ec, Rec, hmec⟩ := hl.inv_err Δ lps k F m5 hm5
    refine ⟨ec, Rec, hmec, ?_⟩
    wcallB hext (hl.dec_ok Δ lps k rt arg2 F m5 _ hrt hm5 fun _ m6 hm6 => ?_)
    wcallB hext (hl.dec_ok Δ lps k rt arg1 F m6 _ hrt hm6 fun _ m7 hm7 =>
      hQ false false 0#64 ec m7 hm7 fun hc => by cases hc)
  · rw [ite_eq_right hcnt]
    by_cases hbig : base ≠ 1#64 ∧ base ≠ 3#64 ∧ cnt ≠ 0#64
    · rw [ite_eq_left hbig]
      wcallB hext (hl.natSizeInBytes_ok Δ lps k base F m5 _ hm5 fun (bsz, ()) m6 hm6 => ?_)
      obtain ⟨maxSz, Rm, hmM⟩ := hl.inv_nat_max Δ lps k F m6 hm6
      refine ⟨maxSz, Rm, hmM, ?_⟩; dsimp only
      by_cases hov : (maxSz / cnt).ult bsz = true
      · rw [ite_eq_left hov]
        refine wFail hext hl hm6 fun ec m7 hm7 => ?_
        wcallB hext (hl.dec_ok Δ lps k rt arg2 F m7 _ hrt hm7 fun _ m8 hm8 => ?_)
        wcallB hext (hl.dec_ok Δ lps k rt arg1 F m8 _ hrt hm8 fun _ m9 hm9 =>
          hQ false false 0#64 ec m9 hm9 fun hc => by cases hc)
      · rw [ite_eq_right hov]; exact hdoPow m6 hm6
    · rw [ite_eq_right hbig]; exact hdoPow m5 hm5

/-- Field 4: `lean__tc_reduce_shiftLeft` (`leanTcReduceShiftLeftSpec`, guarded by
`fnm = Nat.shiftLeft`). -/
theorem reduce_shiftLeft_deep_wp {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hmE : TcEnvMetaExt env lkenv den.expr)
    (hr : WhnfRecCicRules env lkenv)
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt e fnm a1E a2E e' A F m Q}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hd : den.expr e (.app (.app (.const fnm []) a1E) a2E))
    (hfnm : fnm = lkStrName2 "Nat" "shiftLeft")
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hWhnf : WhnfFnOk env lkenv tc invCore den Γc k Δ lps rt F)
    (hQ : OptDefEqQ env lkenv invCore den k Δ lps e' A F Q) :
    leanTcReduceShiftLeftSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  subst hfnm
  dsimp only [leanTcReduceShiftLeftSpec]
  refine binNat_args_prefix hmE hl hext hrt hm hd htr heT hWhnf hQ (cont := fun arg1 arg2 v sh m4 =>
    let doShl (m5 : Mem 64) : Prop :=
      mTcStPool tc (fun _ pool =>
        cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
          (rt, pool, 14#32, v, sh, ()) (fun rRaw =>
            mAdoptExpr Γc tc rRaw
              (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                (fun m' => Q (false, false, 0#64, ec, ()) m')))
              (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
                (fun m' => Q (true, true, res, 0#32, ()) m'))))) m5
    if v ≠ 1#64 then
      cCall1 Γc "lk_tc_get_count_arg" t2 i64 (tc, sh, ()) (fun cnt m5 =>
        if cnt = 0xFFFFFFFFFFFFFFFF#64 then
          mRd32 (tc + 72#64) (fun ec =>
            cDec Γc rt arg2 (cDec Γc rt arg1 (fun m' => Q (false, false, 0#64, ec, ()) m'))) m5
        else cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (v, ()) (fun bsz =>
          mRd64 (tc + 112#64) (fun maxSz m6 =>
            if maxSz.ult bsz = true ∨ (maxSz - bsz).ult ((cnt >>> 3#64) + 1#64) = true then
              mTcFail Γc tc 16#32 0#64 0#64 0#64 (fun ec =>
                cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (false, false, 0#64, ec, ()) m'))) m6
            else doShl m6)) m5) m4
    else doShl m4)
    fun arg1 arg2 v sh n1 n2 m4 hm4 hdn1 hdn2 hcongr => ?_
  have hred := tc_reduce_nat_sound (U := lps.length) (Γ := Δ.toVCtx) hmE.closed
    (hr.natOps.nat_shiftLeft n1 n2) trivial
  have hdoShl : ∀ m5, (invCore Δ lps k ⋆ F) m5 →
      mTcStPool tc (fun _ pool =>
        cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
          (rt, pool, 14#32, v, sh, ()) (fun rRaw =>
            mAdoptExpr Γc tc rRaw
              (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                (fun m' => Q (false, false, 0#64, ec, ()) m')))
              (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
                (fun m' => Q (true, true, res, 0#32, ()) m'))))) m5 := fun m5 hm5 =>
    binNat_do_arith hmE hl hext hrt hm5 hdn1 hdn2 (by simp) hcongr hred hQ
  by_cases hv1 : v ≠ 1#64
  · rw [ite_eq_left hv1]
    wcallB hext (hl.getCountArg_ok Δ lps k sh F m4 _ hm4 fun (cnt, ()) m5 hm5 => ?_); dsimp only
    by_cases hcnt : cnt = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hcnt]
      obtain ⟨ec, Rec, hmec⟩ := hl.inv_err Δ lps k F m5 hm5
      refine ⟨ec, Rec, hmec, ?_⟩
      wcallB hext (hl.dec_ok Δ lps k rt arg2 F m5 _ hrt hm5 fun _ m6 hm6 => ?_)
      wcallB hext (hl.dec_ok Δ lps k rt arg1 F m6 _ hrt hm6 fun _ m7 hm7 =>
        hQ false false 0#64 ec m7 hm7 fun hc => by cases hc)
    · rw [ite_eq_right hcnt]
      wcallB hext (hl.natSizeInBytes_ok Δ lps k v F m5 _ hm5 fun (bsz, ()) m6 hm6 => ?_)
      obtain ⟨maxSz, Rm, hmM⟩ := hl.inv_nat_max Δ lps k F m6 hm6
      refine ⟨maxSz, Rm, hmM, ?_⟩; dsimp only
      by_cases hov : maxSz.ult bsz = true ∨ (maxSz - bsz).ult ((cnt >>> 3#64) + 1#64) = true
      · rw [ite_eq_left hov]
        refine wFail hext hl hm6 fun ec m7 hm7 => ?_
        wcallB hext (hl.dec_ok Δ lps k rt arg2 F m7 _ hrt hm7 fun _ m8 hm8 => ?_)
        wcallB hext (hl.dec_ok Δ lps k rt arg1 F m8 _ hrt hm8 fun _ m9 hm9 =>
          hQ false false 0#64 ec m9 hm9 fun hc => by cases hc)
      · rw [ite_eq_right hov]; exact hdoShl m6 hm6
  · rw [ite_eq_right hv1]; exact hdoShl m4 hm4

/-- Field 5: `lean__tc_reduce_bin_nat_pred` (`leanTcReduceBinNatPredSpec`, guarded by
`LkNatPredMatch fnm op`). -/
theorem reduce_bin_nat_pred_deep_wp {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hmE : TcEnvMetaExt env lkenv den.expr)
    (hr : WhnfRecCicRules env lkenv)
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt op e fnm a1E a2E e' A F m Q}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hd : den.expr e (.app (.app (.const fnm []) a1E) a2E))
    (hop : LkNatPredMatch fnm op)
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hWhnf : WhnfFnOk env lkenv tc invCore den Γc k Δ lps rt F)
    (hQ : OptDefEqQ env lkenv invCore den k Δ lps e' A F Q) :
    leanTcReduceBinNatPredSpec Γc (rt, tc, op, e, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hl.inv_ctx_wf Δ lps k F m hm
  have hopDisj : op = 9#32 ∨ op = 10#32 := by rcases hop with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  dsimp only [leanTcReduceBinNatPredSpec]
  refine binNat_args_prefix hmE hl hext hrt hm hd htr heT hWhnf hQ (cont := fun arg1 arg2 v1 v2 =>
    mTcStPool tc (fun _ pool =>
      cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
        (rt, pool, op, v1, v2, ()) (fun rRaw =>
          mAdoptExpr Γc tc rRaw
            (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
              (fun m' => Q (false, false, 0#64, ec, ()) m')))
            (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
              (fun m' => Q (true, true, res, 0#32, ()) m'))))))
    fun arg1 arg2 v1 v2 n1 n2 m4 hm4 hdn1 hdn2 hcongr => ?_
  obtain ⟨st, R1, h1, _, _, _, _, pool, R3, h3, _, _, _, _⟩ := hl.inv_ptrs Δ lps k F m4 hm4
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  wcallB hext (hl.reduceNatBinop_ok Δ lps k rt pool op v1 v2 n1 n2 F m4 _ hrt hm4 hdn1 hdn2
    fun rRaw m5 hm5 hrRaw => ?_)
  refine wAdoptExpr hext hl hm5
    (fun ec m6 hm6 => by
      wcallB hext (hl.dec_ok Δ lps k rt arg2 F m6 _ hrt hm6 fun _ m7 hm7 => ?_)
      wcallB hext (hl.dec_ok Δ lps k rt arg1 F m7 _ hrt hm7 fun _ m8 hm8 =>
        hQ false false 0#64 ec m8 hm8 fun hc => by cases hc))
    (fun hr0 => ?_)
  have hdRes := (hrRaw hr0).2 hopDisj
  have hred := isDefEq_natPred_of_sound (U := lps.length) (Γ := Δ.toVCtx) (a := n1) (b := n2)
    hmE.closed hr.natOps hop
  have htrBool : TrExprS env lkenv lps Δ
      (.const (if lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
        else lkStrName2 "Bool" "false") [])
      (vBoolCtor (lkNatPredEval op n1 n2)) := by
    cases lkNatPredEval op n1 n2 <;> exact .const rfl
  wcallB hext (hl.dec_ok Δ lps k rt arg2 F m5 _ hrt hm5 fun _ m6 hm6 => ?_)
  wcallB hext (hl.dec_ok Δ lps k rt arg1 F m6 _ hrt hm6 fun _ m7 hm7 =>
    hQ true true rRaw 0#32 m7 hm7 fun _ _ =>
      ⟨vBoolCtor (lkNatPredEval op n1 n2), ⟨_, hdRes, htrBool⟩,
        .trans hcongr (hmE.cast_defeq hwf hred hcongr.refl_r)⟩)

end

/-! ## 7. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkNatBinOpMatch
#assert_std3 LkNatPredMatch
#assert_std3 lkNatBinOpEval
#assert_std3 lkNatPredEval
#assert_std3 TcEnvMetaExt
#assert_std3 TcEnvMetaExt.cast_defeq
#assert_std3 lkMkAppSpine_inj
#assert_std3 trExprS_mkAppSpine_inv
#assert_std3 trExprS_mkAppSpine
#assert_std3 hasType_apps_head
#assert_std3 hasType_apps_arg
#assert_std3 isDefEq_apps_head
#assert_std3 isDefEq_apps_arg_at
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
#assert_std3 TcConcreteInvCore
#assert_std3 tcConcreteInvCore_nat_depth_upd
#assert_std3 tcConcreteInvCore_nat_max_read
#assert_std3 tcConcreteInvCore_ctx_wf
#assert_std3 tcConcreteInvCore_ptrs
#assert_std3 tcConcreteInvCore_err
#assert_std3 tcConcreteInvCore_rec_exit
#assert_std3 liveExprIn_ne_zero
#assert_std3 toTcDenUnion_expr_ne_zero
#assert_std3 toTcDenUnion_name_func
#assert_std3 toTcDenUnion_nat_func
#assert_std3 liveHeapInv_lit_tag
#assert_std3 liveHeapInv_const_fields
#assert_std3 liveHeapInv_lam_body
#assert_std3 array64_frame_rd64
#assert_std3 TcAuxDen
#assert_std3 mkConcreteAuxDen
#assert_std3 HeadIsConst
#assert_std3 WhnfRecLowerExt
#assert_std3 cCall_of_extSub
#assert_std3 wFail
#assert_std3 wErrCode
#assert_std3 wAdoptExpr
#assert_std3 wAdoptTcRes
#assert_std3 wAdoptTcOptRes
#assert_std3 wRecDepthExit
#assert_std3 wNatDepthExit
#assert_std3 wNatDepthEnter
#assert_std3 bufFrame
#assert_std3 bufFrame_eq_ite
#assert_std3 bufFrame_rd64
#assert_std3 wCollectArgs
#assert_std3 wCollectRevArgs
#assert_std3 wVecFree
#assert_std3 wTcFindCinfo
#assert_std3 wRecTcFindCinfo
#assert_std3 wTcGetCinfo
#assert_std3 wNameEq
#assert_std3 wRecNameEq
#assert_std3 wRecIsInductConst
#assert_std3 wRecIsDefEqExt
#assert_std3 wRecIsPropExt
#assert_std3 wRecInferExt
#assert_std3 wRecWhnfMajor
#assert_std3 bv64_mul8_eq
#assert_std3 bv64_add_toNat
#assert_std3 bv64_sub_toNat
#assert_std3 bv64_ult_iff
#assert_std3 bv64_ult_false_iff
#assert_std3 lkMkAppSpine_append
#assert_std3 trExprS_mkAppSpine_drop
#assert_std3 trExprS_mkAppSpine_slice
#assert_std3 bufFrame_swap
#assert_std3 OptDefEqQ
#assert_std3 ExpDefEqQ
#assert_std3 WhnfFnOk
#assert_std3 LkWhnfOk
#assert_std3 LkWhnfCoreOk
#assert_std3 LkInferOk
#assert_std3 LkIsDefEqOk
#assert_std3 LkIsPropOk
#assert_std3 MkNullaryOk
#assert_std3 ExpandEtaOk
#assert_std3 ToCnstrWhenKOk
#assert_std3 ToCnstrWhenStructOk
#assert_std3 reduce_bin_nat_op_deep_wp
#assert_std3 reduce_pow_deep_wp
#assert_std3 reduce_shiftLeft_deep_wp
#assert_std3 reduce_bin_nat_pred_deep_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
