/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.LinkRec
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Typing
public import LeanQbe.T.Examples.LeanKernel.Spec.TrExpr
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Mutual-Induction CIC Semantic Soundness Bridge — Part 1 (`EngineWpFullCic`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
foundation for Part 2's well-founded mutual induction on `(fuel, rank)` across the unified
`102/102` cyclic module `lkTcFullRecMod` (eliminating Wave 4c's cyclic `TcCicCalleeSound`
hypothesis):

### Candid Statement of Scope & Assumed Boundaries
- **Part 1 (`EngineWpFullRec.lean`)** closes **100% (`102/102`)** of the cyclic TypeChecker engine
  at the C0/FrameCalc `ModuleRecOk` level (plus `336`-fn LIVE `LiveAccelWp` = `438` total certified
  functions, `0` internal externs).
- **Part 2 (`EngineWpFullCic{,2,3}.lean`, `EngineWpFullSound.lean`)** eliminates the cyclic
  `EngineWpCore2.TcCicCalleeSound` hypothesis by well-founded mutual induction on `(fuel, rank)`
  across all cyclic back-edges, parameterized explicitly over:
  1. `TcEnvMeta env lkenv den.expr`: standard declarative CIC metatheory properties (`Closed`,
     `CtxWF`-guarded `defeq_cast`, `pi_inv`, `tr_defeq`),
  2. `TcLowerCicInv`: representation and extern contracts for the lower-layer `Core`/`Env`/
     `LocalCtx`/`Runtime`/`State`/`AccelHook` externs in `lkTcFullRecMod.externs` and
     `TypeCheckerState` memory layout (pruned to ONLY the actually used fields, with disjoint
     cache offsets `st + 40/64` vs `st + 88/112` vs `st + 160` and explicit `den.{expr,level,lit,
     lps,name,nat}` pointer links),
  3. `TcLowerDeepInv` (`EngineWpFullCic2.lean`) & `TcLowerDefEqInv` (`EngineWpFullCic3.lean`):
     per-function non-recursive single-step loop-body relational contracts for the enumerated inner
     loop helpers (`infer_{const,lambda,pi,app_io,let,proj}`, `reduce_proj_core`,
     `reduce_{bin_nat_op,pow,shiftLeft,bin_nat_pred,nat}`, `whnf_core_app`, `quot_rec`,
     `mk_nullary_cnstr`, `expand_eta_struct`, `to_cnstr_when_{K,structure}`, `induct_rec`,
     `is_unit_like` loop, `is_def_eq_{binding,app,args}`, `eta_expand_iota`,
     `try_eta_{exp,struct}`, `lazy_delta_{step,proj}`, and post-delta structural checks), with
     EVERY cyclic TypeChecker callee passed explicitly and discharged by `lkTcFullCic_ind`!

### Contents of Part 1 (`EngineWpFullCic.lean`)
1. `TcDen`, `denVOf`, `denUOf`, `TcEnvMeta` (+ `TcEnvMeta.of_type_uniq`), and exact call-depth
   budget `kBudget M fl rk md` (`13`-slot fuel stride, `rk ≤ 11`, `md ≤ M`).
2. Pruned lower-layer contract `TcLowerCicInv` (ONLY used fields, zero dead fields, disjoint cache
   maps, linked `den.{level,lit,lps,name,nat}`, and `lparams`-preserving `inv_lparams`).
3. Mutual-induction interfaces `TcFuelCutAt` (Rank `0`) & `TcFullCicAt` (Ranks `0..7`), reusable
   CPS/wrapper helpers, and direct proofs of Ranks `1..7` core functions from their compiled specs.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.EngineWpFullCic leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pointer Denotations `TcDen`, CIC Metatheory `TcEnvMeta`, & Budget `kBudget` -/

/-- Pointer-to-kernel-AST representation relations for `Expr`, `Level`, `Literal`, `List Name`
(`lparams`), `Name`, and `Nat` used by `TcLowerCicInv`. Every extern contract links its concrete
64-bit heap pointer arguments explicitly through `TcDen` (zero unlinked quantifiers!). -/
structure TcDen where
  expr : BitVec 64 → LkExpr → Prop
  level : BitVec 64 → LkLevel → Prop
  lit : BitVec 64 → LkLiteral → Prop
  lps : BitVec 64 → List LkName → Prop
  name : BitVec 64 → LkName → Prop
  nat : BitVec 64 → Nat → Prop

/-- Induced `VExpr` denotation under `(lps, Δ)` from pointer-to-`LkExpr` realization `denE`
and Layer 1B structural translation `TrExprS`. -/
@[expose] def denVOf (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (denE : BitVec 64 → LkExpr → Prop) (Δ : VLCtx) (p : BitVec 64) (v : VExpr) : Prop :=
  ∃ eE, denE p eE ∧ TrExprS env lkenv lps Δ eE v

/-- Induced `VLevel` denotation under `lps` from pointer-to-`LkLevel` realization `denLevel`
and Layer 1B universe-level translation `lkLevelToVLevel`. -/
@[expose] def denUOf (lps : List LkName) (denLevel : BitVec 64 → LkLevel → Prop)
    (p : BitVec 64) (u' : VLevel) : Prop :=
  ∃ uE, denLevel p uE ∧ lkLevelToVLevel lps uE = some u'

/-- Declarative CIC metatheory properties of `(env, lkenv)` on `CtxWF` contexts scoped to
expressions denoted by `denE`:
- `closed`: every constant type and extra `defeq` in `env` is closed;
- `defeq_cast`: definitional equality between denoted expressions respects alternative types;
- `pi_inv`: domain well-typedness inversion for denoted `Π`-types;
- `tr_defeq`: structural `TrExprS` translations of a denoted `LkExpr` agree up to `IsDefEq`.

`TcEnvMeta.of_type_uniq` constructs `TcEnvMeta` directly from standard `env.CtxWF`-guarded
textbook CIC metatheory (`type_uniq`, `pi_inv`, `tr_defeq`). Guarding by `env.CtxWF` is
mathematically essential because `VEnv.IsDefEq.bvar` admits ill-formed contexts like `[.bvar 99]`
where unguarded `type_uniq` is false for every closed environment. -/
structure TcEnvMeta (env : SpecVEnv) (lkenv : LkEnv)
    (denE : BitVec 64 → LkExpr → Prop) : Prop where
  closed : env.Closed
  defeq_cast : ∀ {lps Δ p1 p2 e1 e2 T1 T2},
    env.CtxWF lps.length Δ.toVCtx →
    denVOf env lkenv lps denE Δ p1 e1 → denVOf env lkenv lps denE Δ p2 e2 →
    env.IsDefEq lps.length Δ.toVCtx e1 e2 T1 →
    env.HasType lps.length Δ.toVCtx e1 T2 →
    env.IsDefEq lps.length Δ.toVCtx e1 e2 T2
  pi_inv : ∀ {lps Δ p A B u},
    env.CtxWF lps.length Δ.toVCtx →
    denVOf env lkenv lps denE Δ p (.forallE A B) →
    env.HasType lps.length Δ.toVCtx (.forallE A B) (.sort u) →
    ∃ uA, env.HasType lps.length Δ.toVCtx A (.sort uA)
  tr_defeq : ∀ {lps Δ p e e1 e2 T},
    env.CtxWF lps.length Δ.toVCtx →
    denE p e →
    TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
    env.HasType lps.length Δ.toVCtx e1 T → env.IsDefEq lps.length Δ.toVCtx e1 e2 T

/-- Build `TcEnvMeta` directly from standard `env.CtxWF`-guarded CIC typing uniqueness, `Π`-domain
inversion, and `TrExprS` coherence. -/
theorem TcEnvMeta.of_type_uniq {env : SpecVEnv} {lkenv : LkEnv}
    {denE : BitVec 64 → LkExpr → Prop}
    (hcl : env.Closed)
    (huniq : ∀ {U Γ e T1 T2}, env.CtxWF U Γ →
      env.HasType U Γ e T1 → env.HasType U Γ e T2 → ∃ u, env.IsDefEq U Γ T1 T2 (.sort u))
    (hpi : ∀ {U Γ A B u}, env.CtxWF U Γ →
      env.HasType U Γ (.forallE A B) (.sort u) → ∃ uA, env.HasType U Γ A (.sort uA))
    (htr : ∀ {lps Δ e e1 e2 T}, env.CtxWF lps.length Δ.toVCtx →
      TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
      env.HasType lps.length Δ.toVCtx e1 T → env.IsDefEq lps.length Δ.toVCtx e1 e2 T) :
    TcEnvMeta env lkenv denE where
  closed := hcl
  defeq_cast := fun hwf _ _ hd ht =>
    let ⟨_, hT⟩ := huniq hwf hd.refl_l ht
    .defeq hT hd
  pi_inv := fun hwf _ h => hpi hwf h
  tr_defeq := fun hwf _ h1 h2 ht => htr hwf h1 h2 ht

/-- Leading `.mdata` wrapper depth of a kernel `LkExpr`. -/
@[expose] def lkMDataDepth : LkExpr → Nat
  | .mdata _ e => lkMDataDepth e + 1
  | _ => 0

/-- Exact finite call-depth budget `kBudget M fl rk md` for `lkTcFullRecEnv Γext`:
- `fl`: `tc->fuel` upper bound (`fl.toNat ≤ fl`),
- `rk`: exact verified DAG rank (`0` for the `4` `ScopedRecDepth` `fuelCut` entries; `1..11` for
  all remaining `98` functions in topological order),
- `md`: leading `.mdata` depth (`md ≤ M`). -/
@[expose] def kBudget (M fl rk md : Nat) : Nat :=
  fl * (13 * (M + 2)) + rk * (M + 2) + md + 1

theorem kBudget_fuel_lt {M fl' fl rk' rk md' md : Nat}
    (hfl : fl' < fl) (hrk : rk' ≤ 11) (hmd : md' ≤ M) :
    kBudget M fl' rk' md' < kBudget M fl rk md := by
  unfold kBudget
  have h1 : fl' + 1 ≤ fl := hfl
  have h2 : (fl' + 1) * (13 * (M + 2)) ≤ fl * (13 * (M + 2)) :=
    Nat.mul_le_mul_right _ h1
  have h3 : rk' * (M + 2) ≤ 11 * (M + 2) := Nat.mul_le_mul_right _ hrk
  have h4 : (fl' + 1) * (13 * (M + 2)) = fl' * (13 * (M + 2)) + 13 * (M + 2) :=
    Nat.succ_mul _ _
  have h5 : 11 * (M + 2) + M + 1 < 13 * (M + 2) := by omega
  omega

theorem kBudget_rank_lt {M fl rk' rk md' md : Nat}
    (hrk : rk' < rk) (hmd : md' ≤ M) :
    kBudget M fl rk' md' < kBudget M fl rk md := by
  unfold kBudget
  have h1 : (rk' + 1) * (M + 2) ≤ rk * (M + 2) := Nat.mul_le_mul_right _ hrk
  have h2 : (rk' + 1) * (M + 2) = rk' * (M + 2) + (M + 2) := Nat.succ_mul _ _
  omega

theorem kBudget_md_lt {M fl rk md' md : Nat} (hmd : md' < md) :
    kBudget M fl rk md' < kBudget M fl rk md := by
  unfold kBudget; omega

theorem kBudget_pos (M fl rk md : Nat) : 0 < kBudget M fl rk md := by
  unfold kBudget; omega

theorem kBudget_sub1_fuel {M fl' fl rk' rk md' md : Nat}
    (hfl : fl' < fl) (hrk : rk' ≤ 11) (hmd : md' ≤ M) :
    kBudget M fl' rk' md' ≤ kBudget M fl rk md - 1 :=
  Nat.le_sub_one_of_lt (kBudget_fuel_lt hfl hrk hmd)

theorem kBudget_sub1_rank {M fl rk' rk md' md : Nat}
    (hrk : rk' < rk) (hmd : md' ≤ M) :
    kBudget M fl rk' md' ≤ kBudget M fl rk md - 1 :=
  Nat.le_sub_one_of_lt (kBudget_rank_lt hrk hmd)

theorem kBudget_sub1_md {M fl rk md' md : Nat} (hmd : md' < md) :
    kBudget M fl rk md' ≤ kBudget M fl rk md - 1 :=
  Nat.le_sub_one_of_lt (kBudget_md_lt hmd)

/-- Honest bidirectional typing precondition for `lean__tc_infer_type_core(e, io)`:
- When `io = false` (`lk_tc_check`): **NO typing assumption on untrusted `eE`**!
- When `io = true` (`lk_tc_infer`): assumes `eE` is already well-typed in `(env, lkenv, lps, Δ)`,
  matching Lean 4's real `type_checker.cpp` (where `infer_only = true` skips domain/arg checks). -/
@[expose] def TcInferPre (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (Δ : VLCtx) (io : Bool) (eE : LkExpr) : Prop :=
  io = true → ∃ e' T, TrExprS env lkenv lps Δ eE e' ∧ env.HasType lps.length Δ.toVCtx e' T

/-- Unified CIC typing postcondition for `infer_type_core` / `infer` / `check`:
produces `rE`, `TcCheckRule`, `TrExprS`, `VEnv.HasType e' r'`, and sort witness `r' : Sort u`. -/
@[expose] def TcInferPost (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (denE : BitVec 64 → LkExpr → Prop) (Δ : VLCtx) (eE : LkExpr) (r : BitVec 64) : Prop :=
  ∃ rE e' r' u,
    denE r rE ∧
    TcCheckRule env lkenv lps Δ eE rE ∧
    TrExprS env lkenv lps Δ eE e' ∧
    TrExprS env lkenv lps Δ rE r' ∧
    env.HasType lps.length Δ.toVCtx e' r' ∧
    env.HasType lps.length Δ.toVCtx r' (.sort u)

theorem TcInferPost.trTyping {env lkenv lps denE Δ eE r}
    (h : TcInferPost env lkenv lps denE Δ eE r) :
    ∃ rE, denE r rE ∧ TrTyping env lkenv lps Δ eE rE :=
  let ⟨rE, _, _, _, hdr, hchk, _, _, _, _⟩ := h
  ⟨rE, hdr, hchk.sound⟩

/-! ## 2. Pruned Lower-Layer Representation & Extern Contract (`TcLowerCicInv`) -/

/-- Pruned lower-layer representation and extern contract over the actually used lower-layer
externs in `lkTcFullRecMod.externs` (`Runtime`, `Core`, `ExprMap`, `Env`, `LocalCtx`, `State`,
`AccelHook`) and `TypeCheckerState` memory layout (`inv : VLCtx → List LkName → Nat → Mem 64 →
Prop`):
- **Zero dead fields**: every field is actively used in `EngineWpFullCic{,2,3}` or
  `EngineWpFullSound`.
- **Disjoint cache addresses**: `mapFind_infer_sound` covers ONLY `st + 40#64` / `st + 64#64`,
  `mapFind_whnf_sound` covers ONLY `st + 88#64` / `st + 112#64`, and `psetContains_defEq_sound`
  covers ONLY `st + 160#64` (disjoint from `st + 184#64` failure cache).
- **Explicit pointer links**: `checkLevel_ok`, `levelMkSucc_ok`, `exprMkSort_ok`, `normZero_ok`,
  `levelEquiv_ok` link via `den.level`; `litType_ok` and `litEq_ok` link via `den.lit`;
  `toProjIdx_ok` links via `den.nat`; `inv_lparams` links `tc + 40#64` via `den.lps` and preserves
  the saved previous `lparams` pointer!
- **Per-function non-recursive loop helpers** are carried separately in `TcLowerDeepInv`
  (`EngineWpFullCic2.lean`) and `TcLowerDefEqInv` (`EngineWpFullCic3.lean`). -/
structure TcLowerCicInv (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (M : Nat) (Γext : Env) : Prop where
  -- Heap / context / fuel / rec-depth / lctx / lparams structural invariants (11 fields)
  inv_mono : ∀ {Δ lps k1 k2 m}, k1 ≤ k2 → inv Δ lps k1 m → inv Δ lps k2 m
  inv_ctx_wf : ∀ Δ lps k m, inv Δ lps k m → env.CtxWF lps.length Δ.toVCtx
  inv_ptrs : ∀ Δ lps k m, inv Δ lps k m →
    ∃ st R1, (cell64 tc st ⋆ R1) m ∧
    ∃ rt R2, (cell64 st rt ⋆ R2) m ∧
    ∃ pool R3, (cell64 (st + 8#64) pool ⋆ R3) m ∧
    ∃ envP R4, (cell64 (st + 16#64) envP ⋆ R4) m ∧ True
  inv_err : ∀ Δ lps k m, inv Δ lps k m → ∃ err R, (cell (t := i32) (tc + 72#64) err ⋆ R) m
  inv_hooks : ∀ Δ lps k m, inv Δ lps k m → ∃ hooks R, (cell64 (tc + 104#64) hooks ⋆ R) m
  inv_eager : ∀ Δ lps k m, inv Δ lps k m →
    ∃ er R, (cell (t := i32) (tc + 36#64) er ⋆ R) m ∧
      ∀ v m', (cell (t := i32) (tc + 36#64) v ⋆ R) m' → inv Δ lps k m'
  inv_lparams : ∀ Δ lpsOld lpsNew lp k m, inv Δ lpsOld k m → den.lps lp lpsNew →
    ∃ prevLp R, (cell64 (tc + 40#64) prevLp ⋆ R) m ∧
      (∀ m1, (cell64 (tc + 40#64) lp ⋆ R) m1 → inv Δ lpsNew k m1) ∧
      (∀ k' m2, inv Δ lpsNew k' m2 →
        ∃ curLp R2, (cell64 (tc + 40#64) curLp ⋆ R2) m2 ∧
          ∀ m3, (cell64 (tc + 40#64) prevLp ⋆ R2) m3 → inv Δ lpsOld k' m3)
  inv_fuel : ∀ Δ lps k m, inv Δ lps k m →
    ∃ fl R, (cell64 (tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (tc + 64#64) (fl - 1#64) ⋆ R) m' → inv Δ lps (fl.toNat - 1) m')
  inv_rec : ∀ Δ lps k m, inv Δ lps k m →
    ∃ rd maxRd fl R,
      (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆ cell64 (tc + 64#64) fl ⋆ R) m ∧
      fl.toNat ≤ k ∧
      (rd.ult maxRd = true → fl ≠ 0#64 →
        ∀ m1, (cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆
               cell64 (tc + 64#64) (fl - 1#64) ⋆ R) m1 → inv Δ lps (fl.toNat - 1) m1)
  inv_rec_exit : ∀ Δ lps k m, inv Δ lps k m →
    ∃ rd R, (cell64 (tc + 48#64) rd ⋆ R) m ∧
      ∀ m', (cell64 (tc + 48#64) (rd - 1#64) ⋆ R) m' → inv Δ lps k m'
  inv_lctx_save : ∀ Δ lps k m, inv Δ lps k m →
    ∃ sh sn R, (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R) m ∧
      ∀ Δ' k' m', inv Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' → inv Δ lps k' m''
  -- Pure invariant-preserving lower-layer externs (16 fields)
  inc_ok : ∀ Δ lps k o m (Q : Post []), inv Δ lps k m → (∀ m', inv Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ Δ lps k rt o m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ Δ lps k c e1 e2 nm m (Q : Post []), inv Δ lps k m →
    (∀ m', inv Δ lps k m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  syncEnv_ok : ∀ Δ lps k m (Q : Post []), inv Δ lps k m →
    (∀ m', inv Δ lps k m' →
      (∀ st, (∃ R, (cell64 tc st ⋆ R) m) → ∃ R', (cell64 tc st ⋆ R') m') → Q () m') →
    Γext "lk_tc_sync_env" t1 [] (tc, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ Δ lps k e m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' → Q r m') →
    Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  hasFvar_ok : ∀ Δ lps k e m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' → Q r m') →
    Γext "lk_expr_has_fvar" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  mapInsert_ok : ∀ Δ lps k rt pool mp kE v m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' → Q r m') →
    Γext "lk_expr_map_insert" t5 [i32] (rt, pool, mp, kE, v, ()) m Q (fun _ _ _ _ => False)
  psetInsert_ok : ∀ Δ lps k rt pool ps a b m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' → Q r m') →
    Γext "lk_expr_pset_insert" t5 [i32] (rt, pool, ps, a, b, ()) m Q (fun _ _ _ _ => False)
  isLetFvar_ok : ∀ Δ lps k lctx e m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' → Q r m') →
    Γext "lk_lctx_is_let_fvar" t2 [i32] (lctx, e, ()) m Q (fun _ _ _ _ => False)
  isEagerReduce_ok : ∀ Δ lps k e m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' → Q r m') →
    Γext "lk_tc_is_eager_reduce" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isQuotInit_ok : ∀ Δ lps k envP m (Q : Post [i32]), inv Δ lps k m →
    (∀ qi m', inv Δ lps k m' → (qi ≠ 0#32 → lkenv.quotInit = true) → Q (qi, ()) m') →
    Γext "lk_env_is_quot_init" t1 [i32] (envP, ()) m Q (fun _ _ _ _ => False)
  toProjIdx_ok : ∀ Δ lps k idxNat n m (Q : Post t1), inv Δ lps k m → den.nat idxNat n →
    (∀ idx m', inv Δ lps k m' → (idx ≠ 0xFFFFFFFFFFFFFFFF#64 → idx.toNat = n) → Q (idx, ()) m') →
    Γext "lk_tc_to_proj_idx" t1 t1 (idxNat, ()) m Q (fun _ _ _ _ => False)
  natSizeInBytes_ok : ∀ Δ lps k n m (Q : Post t1), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' → Q r m') →
    Γext "lk_nat_size_in_bytes" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  checkNatSize_ok : ∀ Δ lps k nb m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' → Q r m') →
    Γext "lk_tc_check_nat_size" t2 [i32] (tc, nb, ()) m Q (fun _ _ _ _ => False)
  isStrOfList_ok : ∀ Δ lps k s m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' → Q r m') →
    Γext "lk_is_str_oflist_app" t1 [i32] (s, ()) m Q (fun _ _ _ _ => False)
  getAppFn_ok : ∀ Δ lps k e m (Q : Post t1), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' → Q r m') →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  -- Semantic lower-layer `Core`/`Env`/`LocalCtx`/`State` realization invariants (22 fields)
  denE_mdata_le : ∀ p eE, den.expr p eE → lkMDataDepth eE ≤ M
  tag_ok : ∀ Δ lps k e m (Q : Post [i32]), inv Δ lps k m →
    (∀ t m', inv Δ lps k m' →
      (t = 3#32 → ∀ eE, den.expr e eE → ∃ uE, eE = .sort uE) →
      (t = 10#32 → ∀ eE, den.expr e eE → ∃ md ch, eE = .mdata md ch) →
      (t = 6#32 → ∀ eE, den.expr e eE → ∃ nm dom b bi, eE = .lam nm dom b bi) →
      (t = 7#32 → ∀ eE, den.expr e eE → ∃ nm dom b bi, eE = .forallE nm dom b bi) →
      (t = 8#32 → ∀ eE, den.expr e eE → ∃ nm ty v b nd, eE = .letE nm ty v b nd) →
      (t = 5#32 → ∀ eE, den.expr e eE → ∃ f a, eE = .app f a) →
      (t = 11#32 → ∀ eE, den.expr e eE → ∃ sn idx pe, eE = .proj sn idx pe) →
      (t = 4#32 → ∀ eE, den.expr e eE → ∃ nm us, eE = .const nm us) →
      (t = 1#32 → ∀ eE, den.expr e eE → ∃ id, eE = .fvar id) →
      (t = 9#32 → ∀ eE, den.expr e eE → ∃ l, eE = .lit l) →
      (∀ eE, den.expr e eE →
        (t = 0#32 ∨ t = 3#32 ∨ t = 2#32 ∨ t = 7#32 ∨ t = 4#32 ∨ t = 6#32 ∨
          t = 9#32 ∨ t = 10#32 ∨ t = 1#32 ∨ t = 11#32 ∨ t = 5#32) ∨
        ∃ nm ty v b nd, eE = .letE nm ty v b nd) →
      Q (t, ()) m') →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  ctorGet_ok : ∀ Δ lps k o idx m (Q : Post t1), inv Δ lps k m →
    (∀ v m', inv Δ lps k m' →
      (idx = 0#32 → ∀ uE, den.expr o (.sort uE) → den.level v uE) →
      (idx = 0#32 → ∀ l, den.expr o (.lit l) → den.lit v l) →
      (idx = 1#32 → ∀ md ch, den.expr o (.mdata md ch) → den.expr v ch) →
      (idx = 0#32 → ∀ f a, den.expr o (.app f a) → den.expr v f) →
      (idx = 1#32 → ∀ f a, den.expr o (.app f a) → den.expr v a) →
      (idx = 1#32 → ∀ nm d b bi, den.expr o (.forallE nm d b bi) → den.expr v d) →
      (idx = 2#32 → ∀ nm d b bi, den.expr o (.forallE nm d b bi) → den.expr v b) →
      (idx = 2#32 → ∀ nm ty val b nd, den.expr o (.letE nm ty val b nd) → den.expr v val) →
      (idx = 3#32 → ∀ nm ty val b nd, den.expr o (.letE nm ty val b nd) → den.expr v b) →
      (idx = 0#32 → ∀ sn i pe, den.expr o (.proj sn i pe) → den.name v sn) →
      (idx = 1#32 → ∀ sn i pe, den.expr o (.proj sn i pe) → den.nat v i) →
      (idx = 2#32 → ∀ sn i pe, den.expr o (.proj sn i pe) → den.expr v pe) →
      Q (v, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False)
  normZero_ok : ∀ Δ lps k rt u m (Q : Post [i32]), inv Δ lps k m →
    (∀ z m', inv Δ lps k m' →
      (z ≠ 2#32 → z ≠ 0#32 → ∀ u', denUOf lps den.level u u' → u'.IsZero) → Q (z, ()) m') →
    Γext "lk_level_normalizes_to_zero" t2 [i32] (rt, u, ()) m Q (fun _ _ _ _ => False)
  levelEquiv_ok : ∀ Δ lps k rt pool u1 u2 m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 →
        ∀ l1 l2, denUOf lps den.level u1 l1 → denUOf lps den.level u2 l2 → l1.Equiv l2) →
      Q (r, ()) m') →
    Γext "lk_level_is_equivalent" t4 [i32] (rt, pool, u1, u2, ()) m Q (fun _ _ _ _ => False)
  checkLevel_ok : ∀ Δ lps k u uE m (Q : Post [i32]), inv Δ lps k m → den.level u uE →
    (∀ r m', inv Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') →
    Γext "lk_tc_check_level" t2 [i32] (tc, u, ()) m Q (fun _ _ _ _ => False)
  levelMkSucc_ok : ∀ Δ lps k rt u uE m (Q : Post t1), inv Δ lps k m → den.level u uE →
    (∀ r m', inv Δ lps k m' → (r ≠ 0#64 → den.level r (.succ uE)) → Q (r, ()) m') →
    Γext "lk_level_mk_succ" t2 t1 (rt, u, ()) m Q (fun _ _ _ _ => False)
  exprMkSort_ok : ∀ Δ lps k rt u uE m (Q : Post t1), inv Δ lps k m → den.level u uE →
    (∀ r m', inv Δ lps k m' → (r ≠ 0#64 → den.expr r (.sort uE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_sort" t2 t1 (rt, u, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ Δ lps k rt pool a b m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ a' b' A,
        denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
        env.HasType lps.length Δ.toVCtx a' A → env.IsDefEq lps.length Δ.toVCtx a' b' A) →
      Q (r, ()) m') →
    Γext "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  litEq_ok : ∀ Δ lps k pool l1 l2 v1 v2 m (Q : Post [i32]), inv Δ lps k m →
    den.lit l1 v1 → den.lit l2 v2 →
    (∀ r m', inv Δ lps k m' → (r ≠ 0#32 → v1 = v2) → Q (r, ()) m') →
    Γext "lk_lit_eq" t3 [i32] (pool, l1, l2, ()) m Q (fun _ _ _ _ => False)
  litType_ok : ∀ Δ lps k rt lit l m (Q : Post t1), inv Δ lps k m → den.lit lit l →
    (∀ ty m', inv Δ lps k m' →
      (ty ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ (.lit l) ty) → Q (ty, ()) m') →
    Γext "lk_lit_type" t2 t1 (rt, lit, ()) m Q (fun _ _ _ _ => False)
  lctxFindDeclFvar_ok : ∀ Δ lps k e m (Q : Post t1), inv Δ lps k m →
    (∀ d m', inv Δ lps k m' →
      (d ≠ 0#64 → ∀ id, den.expr e (.fvar id) →
        ∀ k1 m1 (Q1 : Post t1), inv Δ lps k1 m1 →
          (∀ ty m2, inv Δ lps k1 m2 → TcInferPost env lkenv lps den.expr Δ (.fvar id) ty →
            Q1 (ty, ()) m2) →
          Γext "lk_ctor_get" [i64, i32] t1 (d, 3#32, ()) m1 Q1 (fun _ _ _ _ => False)) →
      Q (d, ()) m') →
    Γext "lk_lctx_find_decl_fvar" t2 t1 (tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  lctxWhnfFvar_ok : ∀ Δ lps k e m (Q : Post t1), inv Δ lps k m →
    (∀ v m', inv Δ lps k m' →
      (v ≠ 0#64 → ∀ e',
        denVOf env lkenv lps den.expr Δ e e' → denVOf env lkenv lps den.expr Δ v e') →
      Q (v, ()) m') →
    Γext "lk_lctx_whnf_fvar" t2 t1 (tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  -- Disjoint cache, unfold, Nat/Str, Bool.true, & Mode-V AccelHook soundness contracts
  mapFind_whnf_sound : ∀ Δ lps k rt pool st mp e e' A m (Q : Post t1), inv Δ lps k m →
    (∃ R1, (cell64 tc st ⋆ R1) m) → (mp = st + 88#64 ∨ mp = st + 112#64) →
    denVOf env lkenv lps den.expr Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ hit m', inv Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ r', denVOf env lkenv lps den.expr Δ hit r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (hit, ()) m') →
    Γext "lk_expr_map_find" t4 t1 (rt, pool, mp, e, ()) m Q (fun _ _ _ _ => False)
  mapFind_infer_sound : ∀ Δ lps k rt pool st (io : Bool) e eE m (Q : Post t1), inv Δ lps k m →
    (∃ R1, (cell64 tc st ⋆ R1) m) →
    den.expr e eE → TcInferPre env lkenv lps Δ io eE →
    (∀ hit m', inv Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE hit) →
      Q (hit, ()) m') →
    Γext "lk_expr_map_find" t4 t1
      (rt, pool, if io = true then st + 64#64 else st + 40#64, e, ()) m Q (fun _ _ _ _ => False)
  psetContains_defEq_sound : ∀ Δ lps k rt pool st a b a' b' A m (Q : Post [i32]), inv Δ lps k m →
    (∃ R1, (cell64 tc st ⋆ R1) m) →
    denVOf env lkenv lps den.expr Δ a a' → denVOf env lkenv lps den.expr Δ b b' →
    env.HasType lps.length Δ.toVCtx a' A →
    (∀ r m', inv Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) →
      Q (r, ()) m') →
    Γext "lk_expr_pset_contains" t5 [i32] (rt, pool, st + 160#64, a, b, ()) m Q
      (fun _ _ _ _ => False)
  unfoldDef_sound : ∀ Δ lps k e e' A m (Q : Post t1), inv Δ lps k m →
    denVOf env lkenv lps den.expr Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ nxt m', inv Δ lps k m' →
      (nxt ≠ 0#64 →
        ∃ r', denVOf env lkenv lps den.expr Δ nxt r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (nxt, ()) m') →
    Γext "lk_tc_unfold_definition" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  accel_sound : ∀ Δ lps k e e' A m (Q : Post t1), inv Δ lps k m →
    denVOf env lkenv lps den.expr Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ ar m', inv Δ lps k m' →
      (ar ≠ 0#64 →
        ∃ r', denVOf env lkenv lps den.expr Δ ar r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ar, ()) m') →
    Γext "lk_tc_accel_dispatch" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  isBoolTrue_sound : ∀ Δ lps k e m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' →
      (r ≠ 0#32 → ∀ e', denVOf env lkenv lps den.expr Δ e e' → e' = vBoolCtor true) →
      Q (r, ()) m') →
    Γext "lk_tc_is_bool_true" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isNatZero_sound : ∀ Δ lps k e m (Q : Post [i32]), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' →
      (r ≠ 0#32 → ∀ e', denVOf env lkenv lps den.expr Δ e e' → e' = trNatLit 0) →
      Q (r, ()) m') →
    Γext "lk_tc_is_nat_zero" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isNatSucc_sound : ∀ Δ lps k e m (Q : Post t1), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → ∀ e' A, denVOf env lkenv lps den.expr Δ e e' →
        env.HasType lps.length Δ.toVCtx e' A →
        ∃ p', denVOf env lkenv lps den.expr Δ r p' ∧
          env.HasType lps.length Δ.toVCtx p' (.const vNameNat []) ∧
          env.IsDefEq lps.length Δ.toVCtx e' (.app vNatSucc p') (.const vNameNat []) ∧
          env.HasType lps.length Δ.toVCtx vNatSucc
            (.forallE (.const vNameNat []) (.const vNameNat []))) →
      Q (r, ()) m') →
    Γext "lk_tc_is_nat_succ" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_sound : ∀ Δ lps k rt e m (Q : Post t1), inv Δ lps k m →
    (∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → ∀ e' A, denVOf env lkenv lps den.expr Δ e e' →
        env.HasType lps.length Δ.toVCtx e' A →
        ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (r, ()) m') →
    Γext "lk_str_lit_to_ctor" t2 t1 (rt, e, ()) m Q (fun _ _ _ _ => False)

end

/-! ## 3. Fast Extern Membership Helpers (Tiny `.olean` Footprint) -/

private theorem ext_mem_by_any (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩
  rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
  exact he

private theorem cCall_ext_by_any {Γext : Env} {k : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext k) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_by_any _ hex) h

local macro "ext_call" h:term : tactic =>
  `(tactic| (refine cCall_ext_by_any ($h) (by decide)))

local macro "mem_list" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-! ## 4. Reusable CPS Combinator & C-ABI Wrapper Lemmas over `lkTcFullStepPrev` -/

public section

theorem fullFail_inv {env lkenv tc inv den M Γext}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {k fl : Nat} {Δ : VLCtx} {lps : List LkName} {c : BitVec 32} {e1 e2 nm : BitVec 64}
    {m : Mem 64} {cont : BitVec 32 → Mem 64 → Prop}
    (hm : inv Δ lps fl m) (hcont : ∀ ec m', inv Δ lps fl m' → cont ec m') :
    mTcFail (lkTcFullStepPrev Γext k) tc c e1 e2 nm cont m := by
  dsimp only [mTcFail]
  ext_call hs.setErr_ok Δ lps fl c e1 e2 nm m _ hm fun m1 hm1 =>
    let ⟨err, R, hme⟩ := hs.inv_err Δ lps fl m1 hm1
    ⟨err, R, hme, hcont _ m1 hm1⟩

theorem fullErrCode_inv {env lkenv tc inv den M Γext}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {k fl : Nat} {Δ : VLCtx} {lps : List LkName} {fb : BitVec 32} {m : Mem 64}
    {cont : BitVec 32 → Mem 64 → Prop}
    (hm : inv Δ lps fl m) (hcont : ∀ ec m', inv Δ lps fl m' → cont ec m') :
    mTcErrCode (lkTcFullStepPrev Γext k) tc fb cont m := by
  obtain ⟨err, R, hme⟩ := hs.inv_err Δ lps fl m hm
  refine ⟨err, R, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hcont err m hm
  · rw [ite_eq_right he]; exact fullFail_inv hs hm hcont

theorem fullEnsureErr_inv {env lkenv tc inv den M Γext}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {k fl : Nat} {Δ : VLCtx} {lps : List LkName} {c : BitVec 32} {m : Mem 64}
    {cont : Mem 64 → Prop}
    (hm : inv Δ lps fl m) (hcont : ∀ m', inv Δ lps fl m' → cont m') :
    mTcEnsureErr (lkTcFullStepPrev Γext k) tc c cont m := by
  obtain ⟨err, R, hme⟩ := hs.inv_err Δ lps fl m hm
  refine ⟨err, R, hme, ?_⟩; dsimp only
  by_cases h : err = 0#32 ∧ c ≠ 0#32
  · rw [ite_eq_left h]
    ext_call hs.setErr_ok Δ lps fl c 0#64 0#64 0#64 m _ hm hcont
  · rw [ite_eq_right h]; exact hcont m hm

theorem fullAdoptExpr_inv {env lkenv tc inv den M Γext}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {k fl : Nat} {Δ : VLCtx} {lps : List LkName} {raw : BitVec 64} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hm : inv Δ lps fl m) (herr : ∀ ec m', inv Δ lps fl m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptExpr (lkTcFullStepPrev Γext k) tc raw onErr onOk m := by
  dsimp only [mAdoptExpr]
  by_cases hr : raw = 0#64
  · rw [ite_eq_left hr]; exact fullFail_inv hs hm herr
  · rw [ite_eq_right hr]; exact hok hr

theorem fullAdoptTcRes_inv {env lkenv tc inv den M Γext}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {k fl : Nat} {Δ : VLCtx} {lps : List LkName} {rt raw : BitVec 64} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hm : inv Δ lps fl m) (herr : ∀ ec m', inv Δ lps fl m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptTcRes (lkTcFullStepPrev Γext k) rt tc raw onErr onOk m := by
  obtain ⟨e1, R1, hme1⟩ := hs.inv_err Δ lps fl m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      ext_call hs.dec_ok Δ lps fl rt raw m _ hm fun _ m2 hm2 =>
        let ⟨e2, R2, hme2⟩ := hs.inv_err Δ lps fl m2 hm2
        ⟨e2, R2, hme2, herr e2 m2 hm2⟩
    · rw [ite_eq_right hr]; exact herr e1 m hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact fullFail_inv hs hm herr
    · rw [ite_eq_right hr0]; exact hok hr0

theorem fullAdoptTcOptRes_inv {env lkenv tc inv den M Γext}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {k fl : Nat} {Δ : VLCtx} {lps : List LkName} {rt raw : BitVec 64} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onNone : Mem 64 → Prop}
    {onSome : BitVec 64 → Mem 64 → Prop}
    (hm : inv Δ lps fl m) (herr : ∀ ec m', inv Δ lps fl m' → onErr ec m')
    (hnone : onNone m) (hsome : raw ≠ 0#64 → onSome raw m) :
    mAdoptTcOptRes (lkTcFullStepPrev Γext k) rt tc raw onErr onNone onSome m := by
  obtain ⟨e1, R1, hme1⟩ := hs.inv_err Δ lps fl m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      ext_call hs.dec_ok Δ lps fl rt raw m _ hm fun _ m2 hm2 =>
        let ⟨e2, R2, hme2⟩ := hs.inv_err Δ lps fl m2 hm2
        ⟨e2, R2, hme2, herr e2 m2 hm2⟩
    · rw [ite_eq_right hr]; exact herr e1 m hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact hnone
    · rw [ite_eq_right hr0]; exact hsome hr0

theorem fullDec1N_inv {env lkenv tc inv den M Γext}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {k fl : Nat} {Δ : VLCtx} {lps : List LkName} {rt : BitVec 64} {cont : Mem 64 → Prop} :
    ∀ (n : Nat) {m : Mem 64}, inv Δ lps fl m → (∀ m', inv Δ lps fl m' → cont m') →
      cDec1N (lkTcFullStepPrev Γext k) rt n cont m
  | 0, _, hm, hc => hc _ hm
  | n + 1, _, hm, hc => by
      dsimp only [cDec1N]
      ext_call hs.dec_ok Δ lps fl rt 1#64 _ _ hm fun _ m1 hm1 =>
        fullDec1N_inv hs n hm1 hc

theorem fullRecDepthExit_inv {env lkenv tc inv den M Γext}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {fl : Nat} {Δ : VLCtx} {lps : List LkName} {m : Mem 64} {cont : Mem 64 → Prop}
    (hm : inv Δ lps fl m) (hcont : ∀ m', inv Δ lps fl m' → cont m') :
    scopedRecDepthExit tc cont m :=
  let ⟨rd, R, hmr, hdec⟩ := hs.inv_rec_exit Δ lps fl m hm
  ⟨rd, R, hmr, fun m' hm' => hcont m' (hdec m' hm')⟩

theorem fullWrapExpE {env lkenv tc inv den M Γext}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {k j fl : Nat} (hj : j ≤ k) {Δ : VLCtx} {lps : List LkName}
    (fn : Fn) (hfn : fn ∈ lkTcFullRecMod.fns)
    {mkArgs : BitVec 64 → Tup Val fn.as} {m : Mem 64} {P : BitVec 64 → Prop}
    {Q : Post [i64]} (X : XPost) (hrs : fn.rs = tExpE) (hm : inv Δ lps fl m)
    (hQ : ∀ r m', inv Δ lps fl m' → (r ≠ 0#64 → P r) → Q (r, ()) m')
    (hbody : ∀ rt, lkTcFullRecEnv Γext j fn.name fn.as fn.rs (mkArgs rt) m
      (fun r m' => inv Δ lps fl m' ∧ ((hrs ▸ r).1 = true → P (hrs ▸ r).2.1))
      (fun _ _ _ _ => False)) :
    cWrapExpE (lkTcFullStepPrev Γext k) fn.name fn.as tc mkArgs m Q X := by
  rcases fn with ⟨nm, as, rs, body⟩; dsimp only at hrs mkArgs hbody ⊢; subst hrs
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs Δ lps fl m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_mono (cCall_fullRec_fn hj hfn (hbody rt)) fun ⟨ok, v, err, ⟨⟩⟩ m1 ⟨hm1, hok⟩ => ?_⟩
  cases ok
  · simp only [↓reduceIte]
    exact fullEnsureErr_inv hs hm1 fun m' hm' => hQ 0#64 m' hm' fun h0 => (h0 rfl).elim
  · simp only [Bool.true_eq_false, ↓reduceIte]
    ext_call hs.dec_ok Δ lps fl rt 1#64 m1 _ hm1 fun _ m' hm' => hQ v m' hm' fun _ => hok rfl

theorem fullWrapExpOE {env lkenv tc inv den M Γext}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {k j fl : Nat} (hj : j ≤ k) {Δ : VLCtx} {lps : List LkName}
    (fn : Fn) (hfn : fn ∈ lkTcFullRecMod.fns)
    {mkArgs : BitVec 64 → Tup Val fn.as} {m : Mem 64} {P : BitVec 64 → Prop}
    {Q : Post [i64]} (X : XPost) (hrs : fn.rs = tExpOE) (hm : inv Δ lps fl m)
    (hQ : ∀ r m', inv Δ lps fl m' → (r ≠ 0#64 → P r) → Q (r, ()) m')
    (hbody : ∀ rt, lkTcFullRecEnv Γext j fn.name fn.as fn.rs (mkArgs rt) m
      (fun r m' => inv Δ lps fl m' ∧
        ((hrs ▸ r).1 = true → (hrs ▸ r).2.1 = true → P (hrs ▸ r).2.2.1))
      (fun _ _ _ _ => False)) :
    cWrapExpOE (lkTcFullStepPrev Γext k) fn.name fn.as tc mkArgs m Q X := by
  rcases fn with ⟨nm, as, rs, body⟩; dsimp only at hrs mkArgs hbody ⊢; subst hrs
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs Δ lps fl m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_mono (cCall_fullRec_fn hj hfn (hbody rt))
      fun ⟨ok, hv, v, err, ⟨⟩⟩ m1 ⟨hm1, hok⟩ => ?_⟩
  cases ok
  · simp only [↓reduceIte]
    exact fullEnsureErr_inv hs hm1 fun m' hm' => hQ 0#64 m' hm' fun h0 => (h0 rfl).elim
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases hv
    · simp only [↓reduceIte]; exact hQ 0#64 m1 hm1 fun h0 => (h0 rfl).elim
    · simp only [Bool.true_eq_false, ↓reduceIte]
      ext_call hs.dec_ok Δ lps fl rt 1#64 m1 _ hm1 fun _ m' hm' =>
        hQ v m' hm' fun _ => hok rfl rfl

theorem fullWrapExpB {env lkenv tc inv den M Γext}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {k j fl : Nat} (hj : j ≤ k) {Δ : VLCtx} {lps : List LkName}
    (fn : Fn) (hfn : fn ∈ lkTcFullRecMod.fns)
    {mkArgs : BitVec 64 → Tup Val fn.as} {m : Mem 64} {P : Prop}
    {Q : Post [i32]} (X : XPost) (hrs : fn.rs = tExpB) (hm : inv Δ lps fl m)
    (hQ : ∀ res m', inv Δ lps fl m' → (res = 1#32 → P) → Q (res, ()) m')
    (hbody : ∀ rt, lkTcFullRecEnv Γext j fn.name fn.as fn.rs (mkArgs rt) m
      (fun r m' => inv Δ lps fl m' ∧ ((hrs ▸ r).1 = true → (hrs ▸ r).2.1 = true → P))
      (fun _ _ _ _ => False)) :
    cWrapExpB (lkTcFullStepPrev Γext k) fn.name fn.as tc mkArgs m Q X := by
  rcases fn with ⟨nm, as, rs, body⟩; dsimp only at hrs mkArgs hbody ⊢; subst hrs
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs Δ lps fl m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_mono (cCall_fullRec_fn hj hfn (hbody rt)) fun ⟨ok, v, err, ⟨⟩⟩ m1 ⟨hm1, hok⟩ => ?_⟩
  cases ok
  · simp only [↓reduceIte]
    exact fullEnsureErr_inv hs hm1 fun m' hm' => hQ 2#32 m' hm' fun hc => by cases hc
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases v
    · exact hQ 0#32 m1 hm1 fun hc => by cases hc
    · exact hQ 1#32 m1 hm1 fun _ => hok rfl rfl

theorem fullWrapExpU {env lkenv tc inv den M Γext}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {k j fl : Nat} (hj : j ≤ k) {Δ : VLCtx} {lps : List LkName}
    (fn : Fn) (hfn : fn ∈ lkTcFullRecMod.fns)
    {mkArgs : BitVec 64 → Tup Val fn.as} {m : Mem 64} {P : Prop}
    {Q : Post [i32]} (X : XPost) (hrs : fn.rs = tExpU) (hm : inv Δ lps fl m)
    (hQ : ∀ res m', inv Δ lps fl m' → (res = 1#32 → P) → Q (res, ()) m')
    (hbody : ∀ rt, lkTcFullRecEnv Γext j fn.name fn.as fn.rs (mkArgs rt) m
      (fun r m' => inv Δ lps fl m' ∧ ((hrs ▸ r).1 = true → (hrs ▸ r).2.1 = 1#32 → P))
      (fun _ _ _ _ => False)) :
    cWrapExpU (lkTcFullStepPrev Γext k) fn.name fn.as tc mkArgs m Q X := by
  rcases fn with ⟨nm, as, rs, body⟩; dsimp only at hrs mkArgs hbody ⊢; subst hrs
  obtain ⟨st, R1, h1, rt, R2, h2, _, _, _, _, _, _, _⟩ := hs.inv_ptrs Δ lps fl m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_mono (cCall_fullRec_fn hj hfn (hbody rt)) fun ⟨ok, v, err, ⟨⟩⟩ m1 ⟨hm1, hok⟩ => ?_⟩
  cases ok
  · simp only [↓reduceIte]
    exact fullEnsureErr_inv hs hm1 fun m' hm' => hQ 3#32 m' hm' fun hc => by cases hc
  · simp only [Bool.true_eq_false, ↓reduceIte]
    exact hQ v m1 hm1 fun hv => hok rfl hv

/-! ## 5. Mutual-Induction Interfaces `TcFuelCutAt` (Rank `0`) & `TcFullCicAt` (Ranks `0..7`) -/

/-- The `4` `ScopedRecDepth` `fuelCut` cyclic functions at fuel bound `≤ fl` (Rank `0`):
every cycle in the entire `102`-function TypeChecker passes through one of these `4` functions
(or `.mdata` / `whnf` fuel decrement)! -/
structure TcFuelCutAt (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (M : Nat)
    (Γext : Env) (fl : Nat) : Prop where
  inferTypeCore_ok : ∀ {k Δ lps rt e io eE m Q}, k ≤ fl →
    inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ io eE →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ eE r) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_infer_type_core" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  whnfCoreCached_ok : ∀ {k Δ lps rt e cr cp cache e' A m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ k' < k, inv Δ lps k' m' ∧
        ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_whnf_core_cached" t3bbb tExpE
      (rt, tc, e, cr, cp, cache, ()) m Q (fun _ _ _ _ => False)
  isUnitLike_ok : ∀ {k Δ lps rt ty ty' w m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ ty ty' →
    env.HasType lps.length Δ.toVCtx ty' (.sort w) →
    (∀ ok res err m', inv Δ lps k m' →
      (ok = true → res = true → env.IsUnitLike lps.length Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_is_unit_like" t3 tExpB
      (rt, tc, ty, ()) m Q (fun _ _ _ _ => False)
  isDefEqCore_ok : ∀ {k Δ lps rt t s t' s' A m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ t t' →
    denVOf env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' A →
    (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_is_def_eq_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)

/-- Complete unified CIC soundness bundle across `Whnf`, `Infer`, `DefEq`, and C-ABI wrappers
at fuel bound `≤ fl` inside `lkTcFullRecEnv Γext (kBudget M k rk md)`. -/
structure TcFullCicAt (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (M : Nat)
    (Γext : Env) (fl : Nat) : Prop where
  cut : TcFuelCutAt env lkenv tc inv den M Γext fl
  -- Rank 1
  whnfCore_ok : ∀ {k Δ lps rt e cr cp e' A m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ k' < k, inv Δ lps k' m' ∧
        ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_whnf_core" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  infer_ok : ∀ {k Δ lps rt e eE m Q}, k ≤ fl →
    inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ eE r) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  check_ok : ∀ {k Δ lpsOld lps rt e lp eE m Q}, k ≤ fl →
    inv Δ lpsOld k m → den.expr e eE → den.lps lp lps →
    (∀ ok r err m', inv Δ lpsOld k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ eE r) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_check" t4 tExpE
      (rt, tc, e, lp, ()) m Q (fun _ _ _ _ => False)
  isDefEq_ok : ∀ {k Δ lps rt t s t' s' A m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ t t' →
    denVOf env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' A →
    (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  isDefEqOffset_ok : ∀ {k Δ lps rt t s t' s' A m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ t t' →
    denVOf env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' A →
    (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq_offset" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  inferLit_ok : ∀ {k Δ lps rt e l m Q}, k ≤ fl →
    inv Δ lps k m → den.expr e (.lit l) →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.lit l) r) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_lit" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  -- Rank 2
  lkInfer_ok : ∀ {k Δ lps e eE m Q}, k ≤ fl →
    inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
    (∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r) → Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False)
  lkCheck_ok : ∀ {k Δ lpsOld lps e lp eE m Q}, k ≤ fl →
    inv Δ lpsOld k m → den.expr e eE → den.lps lp lps →
    (∀ r m', inv Δ lpsOld k m' →
      (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r) → Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_check" t3 t1
      (tc, e, lp, ()) m Q (fun _ _ _ _ => False)
  lkWhnfCore_ok : ∀ {k Δ lps e cr cp e' A m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_whnf_core" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  lkIsDefEq_ok : ∀ {k Δ lps t s t' s' A m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ t t' →
    denVOf env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' A →
    (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ res m', inv Δ lps k m' →
      (res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A) → Q (res, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_is_def_eq" t3 [i32]
      (tc, t, s, ()) m Q (fun _ _ _ _ => False)
  whnfFvar_ok : ∀ {k Δ lps rt e cr cp e' A m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_whnf_fvar" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  whnf_ok : ∀ {k Δ lps rt e eE e' A m Q}, k ≤ fl →
    inv Δ lps k m → den.expr e eE → TrExprS env lkenv lps Δ eE e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  -- Rank 3
  lkWhnf_ok : ∀ {k Δ lps e e' A m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False)
  ensureSortCore_ok : ∀ {k Δ lps rt e e' s w m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
    env.HasType lps.length Δ.toVCtx e' (.sort w) →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False)
  ensurePiCore_ok : ∀ {k Δ lps rt e e' s w m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
    env.HasType lps.length Δ.toVCtx e' (.sort w) →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ nm domE bodyE bi A B,
        den.expr r (.forallE nm domE bodyE bi) ∧
        TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.forallE A B) (.sort w)) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_pi_core" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False)
  tryUnfoldProjApp_ok : ∀ {k Δ lps rt e e' A m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ ok hv r err m', inv Δ lps k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_try_unfold_proj_app" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  -- Rank 4
  lkEnsureSortCore_ok : ∀ {k Δ lps e e' s w m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
    env.HasType lps.length Δ.toVCtx e' (.sort w) →
    (∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_ensure_sort_core" t3 t1
      (tc, e, s, ()) m Q (fun _ _ _ _ => False)
  lkEnsurePiCore_ok : ∀ {k Δ lps e e' s w m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
    env.HasType lps.length Δ.toVCtx e' (.sort w) →
    (∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → ∃ nm domE bodyE bi A B,
        den.expr r (.forallE nm domE bodyE bi) ∧
        TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.forallE A B) (.sort w)) → Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_ensure_pi_core" t3 t1
      (tc, e, s, ()) m Q (fun _ _ _ _ => False)
  ensureSort_ok : ∀ {k Δ lps rt e e' s w m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
    env.HasType lps.length Δ.toVCtx e' (.sort w) →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_sort" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False)
  ensureType_ok : ∀ {k Δ lps rt e eE m Q}, k ≤ fl →
    inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ e' u', TrExprS env lkenv lps Δ eE e' ∧
        env.HasType lps.length Δ.toVCtx e' (.sort u')) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_type" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  isDefEqUnitLike_ok : ∀ {k Δ lps rt t s tE sE t' s' A m Q}, k ≤ fl →
    inv Δ lps k m → den.expr t tE → den.expr s sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    env.HasType lps.length Δ.toVCtx t' A →
    (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ ok res err m', inv Δ lps k m' →
      (ok = true → res = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, res, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_is_def_eq_unit_like" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  tryStrLitExp_ok : ∀ {k Δ lps rt t s t' s' A m Q}, k ≤ fl →
    inv Δ lps k m → denVOf env lkenv lps den.expr Δ t t' →
    denVOf env lkenv lps den.expr Δ s s' →
    env.HasType lps.length Δ.toVCtx t' A →
    (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ ok res err m', inv Δ lps k m' →
      (ok = true → res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, res, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_try_string_lit_expansion_core" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  -- Rank 5
  isProp_ok : ∀ {k Δ lps rt e eE m Q}, k ≤ fl →
    inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
    (∀ ok res err m', inv Δ lps k m' →
      (ok = true → res = true → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
        env.HasType lps.length Δ.toVCtx e' (.sort .zero)) → Q (ok, res, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_is_prop" t3 tExpB
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  -- Rank 6
  lkIsProp_ok : ∀ {k Δ lps e eE m Q}, k ≤ fl →
    inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
    (∀ res m', inv Δ lps k m' →
      (res = 1#32 → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
        env.HasType lps.length Δ.toVCtx e' (.sort .zero)) → Q (res, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32]
      (tc, e, ()) m Q (fun _ _ _ _ => False)
  -- Rank 7
  isDefEqProofIrrel_ok : ∀ {k Δ lps rt t s tE sE t' s' A m Q}, k ≤ fl →
    inv Δ lps k m → den.expr t tE → den.expr s sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    env.HasType lps.length Δ.toVCtx t' A →
    (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
    (∀ ok res err m', inv Δ lps k m' →
      (ok = true → res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, res, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_def_eq_proof_irrel" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)

/-! ## 6. Rank 1–7 Construction Lemmas from `TcFuelCutAt fl` & `∀ fl' < fl, TcFullCicAt fl'` -/

theorem rank1_whnfCore {env lkenv tc inv den M Γext fl}
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt e cr cp e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ k' < k, inv Δ lps k' m' ∧
        ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_whnf_core" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf_core ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemW : lean__tc_whnf_core_cached ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mem_list)
  have hlt : kBudget M k 0 0 ≤ kBudget M k 1 0 - 1 :=
    kBudget_sub1_rank (by omega) (Nat.zero_le M)
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_whnf_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfCoreSpec]
  exact cCall_fullRec_fn hlt hmemW (hcut.whnfCoreCached_ok hk hm hd heT hQ)

theorem rank1_infer {env lkenv tc inv den M Γext fl}
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt e eE m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : den.expr e eE) (hpre : TcInferPre env lkenv lps Δ true eE)
    (hQ : ∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ eE r) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hlt : kBudget M k 0 0 ≤ kBudget M k 1 0 - 1 :=
    kBudget_sub1_rank (by omega) (Nat.zero_le M)
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferSpec]
  exact cCall_fullRec_fn hlt hmemC (hcut.inferTypeCore_ok hk hm hd hpre hQ)

theorem rank1_check {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    {k Δ lpsOld lps rt e lp eE m Q} (hk : k ≤ fl) (hm : inv Δ lpsOld k m)
    (hd : den.expr e eE) (hdlp : den.lps lp lps)
    (hQ : ∀ ok r err m', inv Δ lpsOld k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ eE r) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_check" t4 tExpE
      (rt, tc, e, lp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_check ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hlt : kBudget M k 0 0 ≤ kBudget M k 1 0 - 1 :=
    kBudget_sub1_rank (by omega) (Nat.zero_le M)
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_check) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcCheckSpec, mUpd64, mWr64]
  obtain ⟨prevLp, R, hlp, hupd, hrest⟩ := hs.inv_lparams Δ lpsOld lps lp k m hm hdlp
  refine ⟨prevLp, R, hlp, fun m1 hm1 => ?_⟩
  have hm1' := hupd m1 hm1
  refine cCall_fullRec_fn hlt hmemC (hcut.inferTypeCore_ok hk hm1' hd (fun hc => by cases hc)
    fun ok r err m2 hm2 hok => ?_)
  obtain ⟨curLp, R2, hlp2, hrest2⟩ := hrest k m2 hm2
  exact ⟨curLp, R2, hlp2, fun m3 hm3 => hQ ok r err m3 (hrest2 m3 hm3) hok⟩

theorem rank1_isDefEq {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt t s t' s' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ ok eq err m', inv Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mem_list)
  have hlt : kBudget M k 0 0 ≤ kBudget M k 1 0 - 1 :=
    kBudget_sub1_rank (by omega) (Nat.zero_le M)
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqSpec]
  refine cCall_fullRec_fn hlt hmemC (hcut.isDefEqCore_ok hk hm hdt hds htT hsT
    fun ok r err m1 hm1 hr => ?_); dsimp only
  cases ok
  · simp only [↓reduceIte]; exact hQ false false err m1 hm1 fun hc => by cases hc
  · simp only [Bool.true_eq_false, ↓reduceIte]; cases r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hQ true false 0#32 m1 hm1 fun _ hc => by cases hc
    · simp only [↓reduceIte]
      obtain ⟨st, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs Δ lps k m1 hm1
      refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
      ext_call hs.psetInsert_ok Δ lps k rt pool (st + 160#64) t s m1 _ hm1
        fun (ins, ()) m2 hm2 => ?_
      dsimp only; by_cases hi2 : ins = 2#32
      · rw [ite_eq_left hi2]
        exact fullFail_inv hs hm2 fun ec m3 hm3 => hQ false false ec m3 hm3 fun hc => by cases hc
      · rw [ite_eq_right hi2]; exact hQ true true 0#32 m2 hm2 fun _ _ => hr rfl rfl

theorem rank1_isDefEqOffset {env lkenv tc inv den M Γext fl}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt t s t' s' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ ok r err m', inv Δ lps k m' →
      (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq_offset" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hs.inv_ctx_wf Δ lps k m hm
  have hmem : lean__tc_is_def_eq_offset ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mem_list)
  have hlt : kBudget M k 0 0 ≤ kBudget M k 1 0 - 1 :=
    kBudget_sub1_rank (by omega) (Nat.zero_le M)
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq_offset) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqOffsetSpec]
  have hbody : ∀ m0, inv Δ lps k m0 → leanTcOffsetBody (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1))
      rt tc t s Q m0 := fun m0 hm0 => by
    dsimp only [leanTcOffsetBody]
    ext_call hs.isNatSucc_sound Δ lps k t m0 _ hm0 fun rawPt m1 hm1 hpt => ?_
    refine fullAdoptTcOptRes_inv hs hm1
      (fun ec m' hm' => hQ false 0#32 ec m' hm' fun hc => by cases hc) ?_ (fun hpt0 => ?_)
    · ext_call hs.isNatSucc_sound Δ lps k s m1 _ hm1 fun rawPs m2 hm2 _ => ?_
      refine fullAdoptTcOptRes_inv hs hm2
        (fun ec m' hm' => hQ false 0#32 ec m' hm' fun hc => by cases hc)
        (hQ true 2#32 0#32 m2 hm2 fun _ hc => by cases hc) (fun _ => ?_)
      ext_call hs.dec_ok Δ lps k rt rawPs m2 _ hm2 fun _ m3 hm3 =>
        hQ true 2#32 0#32 m3 hm3 fun _ hc => by cases hc
    · obtain ⟨pt', hdpt, hptT, htEq, hsuccT⟩ := hpt hpt0 t' A hdt htT
      ext_call hs.isNatSucc_sound Δ lps k s m1 _ hm1 fun rawPs m2 hm2 hps => ?_
      refine fullAdoptTcOptRes_inv hs hm2
        (fun ec m' hm' => by
          ext_call hs.dec_ok Δ lps k rt rawPt m' _ hm' fun _ m3 hm3 =>
            hQ false 0#32 ec m3 hm3 fun hc => by cases hc)
        (by ext_call hs.dec_ok Δ lps k rt rawPt m2 _ hm2 fun _ m3 hm3 =>
              hQ true 2#32 0#32 m3 hm3 fun _ hc => by cases hc)
        (fun hps0 => ?_)
      obtain ⟨Ts, hsTs⟩ := hsT
      obtain ⟨ps', hdps, hpsT, hsEq, _⟩ := hps hps0 s' Ts hds hsTs
      refine cCall_fullRec_fn hlt hmemC
        (hcut.isDefEqCore_ok hk hm2 hdpt hdps hptT ⟨_, hpsT⟩ fun ok eq err m3 hm3 heq => ?_)
      dsimp only; cases ok
      · simp only [↓reduceIte]
        ext_call hs.dec_ok Δ lps k rt rawPs m3 _ hm3 fun _ m4 hm4 => by
          ext_call hs.dec_ok Δ lps k rt rawPt m4 _ hm4 fun _ m5 hm5 =>
            hQ false 0#32 err m5 hm5 fun hc => by cases hc
      · simp only [Bool.true_eq_false, ↓reduceIte]
        ext_call hs.dec_ok Δ lps k rt rawPs m3 _ hm3 fun _ m4 hm4 => by
          ext_call hs.dec_ok Δ lps k rt rawPt m4 _ hm4 fun _ m5 hm5 =>
            hQ true (if eq then 1#32 else 0#32) 0#32 m5 hm5 fun _ h1 => by
              cases eq
              · cases h1
              · have hsuccEq := tc_defeq_offset_succ_sound hsuccT (heq rfl rfl)
                exact hmE.defeq_cast hwf hdt hds (.trans htEq (.trans hsuccEq (.symm hsEq))) htT
  ext_call hs.isNatZero_sound Δ lps k t m _ hm fun zt m1 hm1 hzt => ?_; dsimp only
  by_cases hz1 : zt ≠ 0#32
  · rw [ite_eq_left hz1]
    ext_call hs.isNatZero_sound Δ lps k s m1 _ hm1 fun zs m2 hm2 hzs => ?_; dsimp only
    by_cases hz2 : zs ≠ 0#32
    · rw [ite_eq_left hz2]
      refine hQ true 1#32 0#32 m2 hm2 fun _ _ => ?_
      have ht0 := hzt hz1 t' hdt; have hs0 := hzs hz2 s' hds
      rw [ht0, hs0]; rw [ht0] at htT; exact htT
    · rw [ite_eq_right hz2]; exact hbody m2 hm2
  · rw [ite_eq_right hz1]; exact hbody m1 hm1

theorem rank1_inferLit {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    {k Δ lps rt e l m Q} (_hk : k ≤ fl) (hm : inv Δ lps k m) (hd : den.expr e (.lit l))
    (hQ : ∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.lit l) r) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_lit" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_lit ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_lit) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferLitSpec]
  have hmk : ∀ lit m2, inv Δ lps k m2 → den.lit lit l →
      cCall1 (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) "lk_lit_type" t2 i64 (rt, lit, ())
        (fun ty => mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) tc ty
          (fun ec m' => Q (false, 0#64, ec, ()) m') (fun v m' => Q (true, v, 0#32, ()) m')) m2 :=
    fun lit m2 hm2 hdlit => by
      ext_call hs.litType_ok Δ lps k rt lit l m2 _ hm2 hdlit fun ty m3 hm3 hty => ?_
      exact fullAdoptExpr_inv hs hm3
        (fun ec m' hm' => hQ false 0#64 ec m' hm' fun hc => by cases hc)
        (fun hty0 => hQ true ty 0#32 m3 hm3 fun _ => hty hty0)
  ext_call hs.ctorGet_ok Δ lps k e 0#32 m _ hm fun lit m1 hm1 _ hdlit _ _ _ _ _ _ _ _ _ _ => ?_
  have hlit : den.lit lit l := hdlit rfl l hd
  ext_call hs.tag_ok Δ lps k lit m1 _ hm1 fun t m2 hm2 _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases ht0 : t = 0#32
  · rw [ite_eq_left ht0]
    ext_call hs.ctorGet_ok Δ lps k lit 0#32 m2 _ hm2 fun nv m3 hm3 _ _ _ _ _ _ _ _ _ _ _ _ => ?_
    ext_call hs.natSizeInBytes_ok Δ lps k nv m3 _ hm3 fun (nb, ()) m4 hm4 => ?_
    ext_call hs.checkNatSize_ok Δ lps k nb m4 _ hm4 fun (ok, ()) m5 hm5 => ?_; dsimp only
    by_cases hok0 : ok = 0#32
    · rw [ite_eq_left hok0]
      exact fullErrCode_inv hs hm5 fun ec m' hm' => hQ false 0#64 ec m' hm' fun hc => by cases hc
    · rw [ite_eq_right hok0]; exact hmk lit m5 hm5 hlit
  · rw [ite_eq_right ht0]; exact hmk lit m2 hm2 hlit

theorem rank2_whnfFvar {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    {k Δ lps rt e cr cp e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_whnf_fvar" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf_fvar ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemWC : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hlt : kBudget M k 1 0 ≤ kBudget M k 2 0 - 1 :=
    kBudget_sub1_rank (by omega) (Nat.zero_le M)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_whnf_fvar) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfFvarSpec]
  ext_call hs.lctxWhnfFvar_ok Δ lps k e m _ hm fun v m1 hm1 hv => ?_; dsimp only
  by_cases hv0 : v ≠ 0#64
  · rw [ite_eq_left hv0]
    refine cCall_fullRec_fn hlt hmemWC
      (rank1_whnfCore hcut hk hm1 (hv hv0 e' hd) heT fun ok r err m2 hm2 hr => ?_)
    ext_call hs.dec_ok Δ lps k rt v m2 _ hm2 fun _ m3 hm3 =>
      hQ ok r err m3 hm3 fun hok => let ⟨_, _, _, r', hdr', hdeq⟩ := hr hok; ⟨r', hdr', hdeq⟩
  · rw [ite_eq_right hv0]
    ext_call hs.inc_ok Δ lps k e m1 _ hm1 fun m2 hm2 => hQ true e 0#32 m2 hm2 fun _ => ⟨e', hd, heT⟩

private theorem whnfLoop_sound_aux {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    (hprev : ∀ fl' < fl, TcFullCicAt env lkenv tc inv den M Γext fl')
    (hredNat : ∀ {fl' k' Δ lps rt e e' A m Q}, fl' < fl → k' ≤ fl' →
      inv Δ lps k' m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' A →
      (∀ ok hv v err m', inv Δ lps k' m' →
        (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ v r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, v, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k' 4 0) "lean__tc_reduce_nat" t3 tExpOE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {Δ : VLCtx} {lps : List LkName} {rt st pool e : BitVec 64} {e' A : VExpr} {Q : Post tExpE}
    (kOut k : Nat) (hkOut : kOut ≤ fl) (hk : k ≤ kOut) (mdOut : Nat)
    (hQ : ∀ ok r err m', inv Δ lps kOut m' →
      (ok = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, r, err, ()) m')
    (t : BitVec 64) (t' : VExpr)
    (m : Mem 64) (hm : inv Δ lps k m) (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hdeq : env.IsDefEq lps.length Δ.toVCtx e' t' A) :
    leanTcWhnfLoop (lkTcFullStepPrev Γext (kBudget M kOut 2 mdOut - 1)) rt tc st pool e
      Q (k + 1) t m := by
  have htT : env.HasType lps.length Δ.toVCtx t' A := hdeq.refl_r
  have hmemWC : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hmemRN : lean__tc_reduce_nat ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mem_list)
  have hltWC : kBudget M k 1 0 ≤ kBudget M kOut 2 mdOut - 1 := by
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
    · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M)
  dsimp only [leanTcWhnfLoop]
  refine cCall_fullRec_fn hltWC hmemWC
    (rank1_whnfCore hcut (Nat.le_trans hk hkOut) hm hdt htT fun ok1 t1 err1 m1 hm1 ht1 => ?_)
  dsimp only; cases ok1
  · simp only [↓reduceIte]
    ext_call hs.dec_ok Δ lps k rt t m1 _ hm1 fun _ m2 hm2 =>
      hQ false 0#64 err1 m2 (hs.inv_mono hk hm2) fun hc => by cases hc
  · simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨k1, hk1lt, hm1k1, t1', hdt1, hdeq1⟩ := ht1 rfl
    have hdeqE1 : env.IsDefEq lps.length Δ.toVCtx e' t1' A := .trans hdeq hdeq1
    have hk1fl : k1 < fl := Nat.lt_of_lt_of_le hk1lt (Nat.le_trans hk hkOut)
    have hltRN : kBudget M k1 4 0 ≤ kBudget M kOut 2 mdOut - 1 :=
      kBudget_sub1_fuel (Nat.lt_of_lt_of_le hk1lt hk) (by omega) (Nat.zero_le M)
    refine cCall_fullRec_fn hltRN hmemRN
      (hredNat hk1fl (Nat.le_refl k1) hm1k1 hdt1 hdeqE1.refl_r fun okN hv v errN m2 hm2 hv_ok => ?_)
    dsimp only; cases okN
    · simp only [↓reduceIte]
      ext_call hs.dec_ok Δ lps k1 rt t1 m2 _ hm2 fun _ m3 hm3 => by
        ext_call hs.dec_ok Δ lps k1 rt t m3 _ hm3 fun _ m4 hm4 =>
          hQ false 0#64 errN m4 (hs.inv_mono (Nat.le_trans (Nat.le_of_lt hk1lt) hk) hm4)
            fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]; cases hv
      · simp only [Bool.false_eq_true, ↓reduceIte]
        ext_call hs.unfoldDef_sound Δ lps k1 t1 t1' A m2 _ hm2 hdt1 hdeqE1.refl_r
          fun rawU m3 hm3 hnxt => ?_
        refine fullAdoptTcOptRes_inv hs hm3
          (fun ec m' hm' => by
            ext_call hs.dec_ok Δ lps k1 rt t1 m' _ hm' fun _ m4 hm4 => by
              ext_call hs.dec_ok Δ lps k1 rt t m4 _ hm4 fun _ m5 hm5 =>
                hQ false 0#64 ec m5 (hs.inv_mono (Nat.le_trans (Nat.le_of_lt hk1lt) hk) hm5)
                  fun hc => by cases hc)
          ?_ (fun hn0 => ?_)
        · ext_call hs.mapInsert_ok Δ lps k1 rt pool (st + 112#64) e t1 m3 _ hm3
            fun (ins, ()) m4 hm4 => ?_
          dsimp only; by_cases hi2 : ins = 2#32
          · rw [ite_eq_left hi2]
            refine fullFail_inv hs hm4 fun ec m5 hm5 => by
              ext_call hs.dec_ok Δ lps k1 rt t1 m5 _ hm5 fun _ m6 hm6 => by
                ext_call hs.dec_ok Δ lps k1 rt t m6 _ hm6 fun _ m7 hm7 =>
                  hQ false 0#64 ec m7 (hs.inv_mono (Nat.le_trans (Nat.le_of_lt hk1lt) hk) hm7)
                    fun hc => by cases hc
          · rw [ite_eq_right hi2]
            ext_call hs.dec_ok Δ lps k1 rt t m4 _ hm4 fun _ m5 hm5 =>
              hQ true t1 0#32 m5 (hs.inv_mono (Nat.le_trans (Nat.le_of_lt hk1lt) hk) hm5)
                fun _ => ⟨t1', hdt1, hdeqE1⟩
        · obtain ⟨nxt', hdnxt, hdeqn⟩ := hnxt hn0
          obtain ⟨flV, Rfl, hmfl, hfle, hupd⟩ := hs.inv_fuel Δ lps k1 m3 hm3
          refine ⟨flV, Rfl, hmfl, ?_⟩
          by_cases hfl0 : flV = 0#64
          · rw [ite_eq_left hfl0]
            refine fullFail_inv hs hm3 fun ec m4 hm4 => by
              ext_call hs.dec_ok Δ lps k1 rt rawU m4 _ hm4 fun _ m5 hm5 => by
                ext_call hs.dec_ok Δ lps k1 rt t1 m5 _ hm5 fun _ m6 hm6 => by
                  ext_call hs.dec_ok Δ lps k1 rt t m6 _ hm6 fun _ m7 hm7 =>
                    hQ false 0#64 ec m7 (hs.inv_mono (Nat.le_trans (Nat.le_of_lt hk1lt) hk) hm7)
                      fun hc => by cases hc
          · rw [ite_eq_right hfl0]; intro m4 hm4
            cases k with
            | zero => omega
            | succ k' =>
              have hm4k : inv Δ lps k' m4 := hs.inv_mono (by omega) (hupd hfl0 m4 hm4)
              ext_call hs.dec_ok Δ lps k' rt t m4 _ hm4k fun _ m5 hm5 => by
                ext_call hs.dec_ok Δ lps k' rt 1#64 m5 _ hm5 fun _ m6 hm6 => by
                  ext_call hs.dec_ok Δ lps k' rt t1 m6 _ hm6 fun _ m7 hm7 =>
                    whnfLoop_sound_aux hs hcut hprev hredNat kOut k' hkOut (Nat.le_of_succ_le hk)
                      mdOut hQ rawU nxt' m7 hm7 hdnxt (.trans hdeqE1 hdeqn)
      · simp only [↓reduceIte]; obtain ⟨v', hdv, hdeqv⟩ := hv_ok rfl rfl
        ext_call hs.mapInsert_ok Δ lps k1 rt pool (st + 112#64) e v m2 _ hm2
          fun (ins, ()) m3 hm3 => ?_
        dsimp only; by_cases hi2 : ins = 2#32
        · rw [ite_eq_left hi2]
          refine fullFail_inv hs hm3 fun ec m4 hm4 => by
            ext_call hs.dec_ok Δ lps k1 rt v m4 _ hm4 fun _ m5 hm5 => by
              ext_call hs.dec_ok Δ lps k1 rt t1 m5 _ hm5 fun _ m6 hm6 => by
                ext_call hs.dec_ok Δ lps k1 rt t m6 _ hm6 fun _ m7 hm7 =>
                  hQ false 0#64 ec m7 (hs.inv_mono (Nat.le_trans (Nat.le_of_lt hk1lt) hk) hm7)
                    fun hc => by cases hc
        · rw [ite_eq_right hi2]
          ext_call hs.dec_ok Δ lps k1 rt t1 m3 _ hm3 fun _ m4 hm4 => by
            ext_call hs.dec_ok Δ lps k1 rt t m4 _ hm4 fun _ m5 hm5 =>
              hQ true v 0#32 m5 (hs.inv_mono (Nat.le_trans (Nat.le_of_lt hk1lt) hk) hm5)
                fun _ => ⟨v', hdv, .trans hdeqE1 hdeqv⟩
termination_by k

theorem rank2_whnf {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    (hprev : ∀ fl' < fl, TcFullCicAt env lkenv tc inv den M Γext fl')
    (hredNat : ∀ {fl' k' Δ lps rt e e' A m Q}, fl' < fl → k' ≤ fl' →
      inv Δ lps k' m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' A →
      (∀ ok hv v err m', inv Δ lps k' m' →
        (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ v r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, v, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k' 4 0) "lean__tc_reduce_nat" t3 tExpOE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps rt e eE e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdE : den.expr e eE) (htrE : TrExprS env lkenv lps Δ eE e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns := lkTcFullRecMod_mem_core hmem
  have hdV : denVOf env lkenv lps den.expr Δ e e' := ⟨eE, hdE, htrE⟩
  have hpos := kBudget_pos M k 2 (lkMDataDepth eE)
  rw [show kBudget M k 2 (lkMDataDepth eE) = (kBudget M k 2 (lkMDataDepth eE) - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_whnf) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfSpec]
  obtain ⟨err0, R0, hme0⟩ := hs.inv_err Δ lps k m hm
  refine ⟨err0, R0, hme0, ?_⟩; dsimp only
  by_cases herr0 : err0 ≠ 0#32
  · rw [ite_eq_left herr0]; exact hQ false 0#64 err0 m hm fun hc => by cases hc
  · rw [ite_eq_right herr0]
    ext_call hs.tag_ok Δ lps k e m _ hm fun tag m1 hm1 _ hmdTag _ _ _ _ _ _ _ _ _ => ?_; dsimp only
    have hafter : ∀ m2, inv Δ lps k m2 →
        leanTcWhnfAfterFvar (lkTcFullStepPrev Γext (kBudget M k 2 (lkMDataDepth eE) - 1))
          rt tc e Q m2 := fun m2 hm2 => by
      dsimp only [leanTcWhnfAfterFvar]
      ext_call hs.syncEnv_ok Δ lps k m2 _ hm2 fun m3 hm3 _ => ?_
      obtain ⟨st, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs Δ lps k m3 hm3
      refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
      ext_call hs.mapFind_whnf_sound Δ lps k rt pool st (st + 112#64) e e' A m3 _ hm3
        ⟨R1, h1⟩ (Or.inr rfl) hdV heT fun hit m4 hm4 hhit => ?_; dsimp only
      by_cases h2' : hit = 2#64
      · rw [ite_eq_left h2']
        exact fullFail_inv hs hm4 fun ec m5 hm5 => hQ false 0#64 ec m5 hm5 fun hc => by cases hc
      · rw [ite_eq_right h2']; by_cases hh0 : hit ≠ 0#64
        · rw [ite_eq_left hh0]; obtain ⟨r', hdr', hdeq'⟩ := hhit h2' hh0
          ext_call hs.inc_ok Δ lps k hit m4 _ hm4 fun m5 hm5 =>
            hQ true hit 0#32 m5 hm5 fun _ => ⟨r', hdr', hdeq'⟩
        · rw [ite_eq_right hh0]
          have hrunLoop : ∀ m5, inv Δ lps k m5 →
              scopedRecDepthEnter (lkTcFullStepPrev Γext (kBudget M k 2 (lkMDataDepth eE) - 1)) tc
                (mTcErrCode (lkTcFullStepPrev Γext (kBudget M k 2 (lkMDataDepth eE) - 1)) tc 14#32
                  (fun ec m' => Q (false, 0#64, ec, ()) m'))
                (cInc (lkTcFullStepPrev Γext (kBudget M k 2 (lkMDataDepth eE) - 1)) e
                  (fun m6 => ∃ n, leanTcWhnfLoop
                    (lkTcFullStepPrev Γext (kBudget M k 2 (lkMDataDepth eE) - 1))
                    rt tc st pool e (fun res m' => scopedRecDepthExit tc (Q res) m') n e m6)) m5 :=
            fun m5 hm5 => by
              dsimp only [scopedRecDepthEnter]
              obtain ⟨err1, Re1, hme1⟩ := hs.inv_err Δ lps k m5 hm5
              refine ⟨err1, Re1, hme1, ?_⟩; dsimp only
              by_cases herr1 : err1 ≠ 0#32
              · rw [ite_eq_left herr1]
                exact fullErrCode_inv hs hm5 fun ec m' hm' =>
                  hQ false 0#64 ec m' hm' fun hc => by cases hc
              · rw [ite_eq_right herr1]
                obtain ⟨rd, maxRd, flV, Rr, hmr, hfle, hokR⟩ := hs.inv_rec Δ lps k m5 hm5
                refine ⟨rd, maxRd, flV, Rr, hmr, ?_⟩
                by_cases hult : rd.ult maxRd = false
                · rw [ite_eq_left hult]
                  ext_call hs.setErr_ok Δ lps k 14#32 0#64 0#64 0#64 m5 _ hm5 fun m5' hm5' =>
                    fullErrCode_inv hs hm5' fun ec m' hm' =>
                      hQ false 0#64 ec m' hm' fun hc => by cases hc
                · rw [ite_eq_right hult]
                  have hultT : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
                  by_cases hfl0 : flV = 0#64
                  · rw [ite_eq_left hfl0]
                    ext_call hs.setErr_ok Δ lps k 17#32 0#64 0#64 0#64 m5 _ hm5 fun m5' hm5' =>
                      fullErrCode_inv hs hm5' fun ec m' hm' =>
                        hQ false 0#64 ec m' hm' fun hc => by cases hc
                  · rw [ite_eq_right hfl0]; intro m5' hm5'
                    have hflpos : 0 < flV.toNat := by
                      have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
                    cases k with
                    | zero => omega
                    | succ k' =>
                      have hm5k' : inv Δ lps k' m5' :=
                        hs.inv_mono (by omega) (hokR hultT hfl0 m5' hm5')
                      ext_call hs.inc_ok Δ lps k' e m5' _ hm5k' fun m6 hm6 =>
                        ⟨k' + 1, whnfLoop_sound_aux hs hcut hprev hredNat
                          (rt := rt) (st := st) (pool := pool) (e := e)
                          (k' + 1) k' hk (Nat.le_succ k') (lkMDataDepth eE)
                          (fun ok r err m' hm' hr =>
                            fullRecDepthExit_inv hs hm' fun m'' hm'' => hQ ok r err m'' hm'' hr)
                          e e' m6 hm6 hdV heT⟩
          obtain ⟨hooks, Rhk, hmhk⟩ := hs.inv_hooks Δ lps k m4 hm4
          refine ⟨hooks, Rhk, hmhk, ?_⟩; dsimp only
          by_cases hhk : hooks ≠ 0#64
          · rw [ite_eq_left hhk]
            ext_call hs.accel_sound Δ lps k e e' A m4 _ hm4 hdV heT fun rawA m5 hm5 har => ?_
            refine fullAdoptTcOptRes_inv hs hm5
              (fun ec m' hm' => hQ false 0#64 ec m' hm' fun hc => by cases hc)
              (hrunLoop m5 hm5) (fun har0 => ?_)
            obtain ⟨r', hdr', hdeq'⟩ := har har0
            ext_call hs.mapInsert_ok Δ lps k rt pool (st + 112#64) e rawA m5 _ hm5
              fun (ins, ()) m6 hm6 => ?_; dsimp only
            by_cases hi2 : ins = 2#32
            · rw [ite_eq_left hi2]
              refine fullFail_inv hs hm6 fun ec m7 hm7 => by
                ext_call hs.dec_ok Δ lps k rt rawA m7 _ hm7 fun _ m8 hm8 =>
                  hQ false 0#64 ec m8 hm8 fun hc => by cases hc
            · rw [ite_eq_right hi2]; exact hQ true rawA 0#32 m6 hm6 fun _ => ⟨r', hdr', hdeq'⟩
          · rw [ite_eq_right hhk]; exact hrunLoop m4 hm4
    by_cases heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 9#32
    · rw [ite_eq_left heasy]
      ext_call hs.inc_ok Δ lps k e m1 _ hm1 fun m2 hm2 =>
        hQ true e 0#32 m2 hm2 fun _ => ⟨e', hdV, heT⟩
    · rw [ite_eq_right heasy]; by_cases hmd : tag = 10#32
      · rw [ite_eq_left hmd]; obtain ⟨md, ch, rfl⟩ := hmdTag hmd eE hdE
        have htrCh : TrExprS env lkenv lps Δ ch e' := tc_whnf_mdata_sound htrE
        ext_call hs.ctorGet_ok Δ lps k e 1#32 m1 _ hm1
          fun chP m2 hm2 _ _ hch _ _ _ _ _ _ _ _ _ => ?_
        have hdCh := hch rfl md ch hdE
        have hltMd : kBudget M k 2 (lkMDataDepth ch) ≤
            kBudget M k 2 (lkMDataDepth (.mdata md ch)) - 1 :=
          kBudget_sub1_md (Nat.lt_succ_self _)
        exact cCall_fullRec_fn hltMd hmemW
          (rank2_whnf hs hcut hprev hredNat hk hm2 hdCh htrCh heT hQ)
      · rw [ite_eq_right hmd]; by_cases hfv : tag = 1#32
        · rw [ite_eq_left hfv]
          ext_call hs.isLetFvar_ok Δ lps k (tc + 8#64) e m1 _ hm1 fun (il, ()) m2 hm2 => ?_
          dsimp only
          by_cases hil : il = 0#32
          · rw [ite_eq_left hil]
            ext_call hs.inc_ok Δ lps k e m2 _ hm2 fun m3 hm3 =>
              hQ true e 0#32 m3 hm3 fun _ => ⟨e', hdV, heT⟩
          · rw [ite_eq_right hil]; exact hafter m2 hm2
        · rw [ite_eq_right hfv]; exact hafter m1 hm1
termination_by lkMDataDepth eE
decreasing_by
  simp only [*, lkMDataDepth]; omega

theorem rank3_lkWhnf {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hwhnf : ∀ {k Δ lps rt e eE e' A m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TrExprS env lkenv lps Δ eE e' →
      env.HasType lps.length Δ.toVCtx e' A →
      (∀ ok r err m', inv Δ lps k m' →
        (ok = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps e e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ r m', inv Δ lps k m' →
      (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, htrE⟩ := hd
  have hmem : lk_tc_whnf ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemL : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hlt : kBudget M k 2 (lkMDataDepth eE) ≤ kBudget M k 3 0 - 1 :=
    kBudget_sub1_rank (by omega) (hs.denE_mdata_le e eE hdE)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_whnf) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcWhnfSpec]
  exact fullWrapExpE hs hlt lean__tc_whnf hmemL _ rfl hm hQ fun rt =>
    hwhnf hk hm hdE htrE heT fun _ _ _ _ hm' hr => ⟨hm', hr⟩

theorem rank3_ensureSortCore {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hwhnf : ∀ {k Δ lps rt e eE e' A m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TrExprS env lkenv lps Δ eE e' →
      env.HasType lps.length Δ.toVCtx e' A →
      (∀ ok r err m', inv Δ lps k m' →
        (ok = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps rt e e' s w m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' (.sort w))
    (hQ : ∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, htrE⟩ := hd
  have hmem : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hlt : kBudget M k 2 (lkMDataDepth eE) ≤ kBudget M k 3 0 - 1 :=
    kBudget_sub1_rank (by omega) (hs.denE_mdata_le e eE hdE)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureSortCoreSpec]
  ext_call hs.tag_ok Δ lps k e m _ hm fun t m1 hm1 h3 _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases ht : t = 3#32
  · rw [ite_eq_left ht]; obtain ⟨uE, rfl⟩ := h3 ht eE hdE
    cases htrE with
    | sort huL =>
      ext_call hs.inc_ok Δ lps k e m1 _ hm1 fun m2 hm2 =>
        hQ true e 0#32 m2 hm2 fun _ => ⟨uE, _, hdE, huL, heT⟩
  · rw [ite_eq_right ht]
    refine cCall_fullRec_fn hlt hmemW (hwhnf hk hm1 hdE htrE heT fun ok nw err m2 hm2 hnw => ?_)
    dsimp only; cases ok
    · simp only [↓reduceIte]; exact hQ false 0#64 err m2 hm2 fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]; obtain ⟨nw', ⟨nwE, hdnwE, htrNw⟩, hdeq⟩ := hnw rfl
      ext_call hs.tag_ok Δ lps k nw m2 _ hm2 fun t2 m3 hm3 h3' _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
      by_cases ht2 : t2 = 3#32
      · rw [ite_eq_left ht2]; obtain ⟨uE, rfl⟩ := h3' ht2 nwE hdnwE
        cases htrNw with
        | sort huL => exact hQ true nw 0#32 m3 hm3 fun _ => ⟨uE, _, hdnwE, huL, hdeq⟩
      · rw [ite_eq_right ht2]
        refine fullFail_inv hs hm3 fun ec m4 hm4 => by
          ext_call hs.dec_ok Δ lps k rt nw m4 _ hm4 fun _ m5 hm5 =>
            hQ false 0#64 ec m5 hm5 fun hc => by cases hc

theorem rank3_ensurePiCore {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hwhnf : ∀ {k Δ lps rt e eE e' A m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TrExprS env lkenv lps Δ eE e' →
      env.HasType lps.length Δ.toVCtx e' A →
      (∀ ok r err m', inv Δ lps k m' →
        (ok = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps rt e e' s w m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' (.sort w))
    (hQ : ∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ nm domE bodyE bi A B,
        den.expr r (.forallE nm domE bodyE bi) ∧
        TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.forallE A B) (.sort w)) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_pi_core" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, htrE⟩ := hd
  have hmem : lean__tc_ensure_pi_core ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hlt : kBudget M k 2 (lkMDataDepth eE) ≤ kBudget M k 3 0 - 1 :=
    kBudget_sub1_rank (by omega) (hs.denE_mdata_le e eE hdE)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_pi_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsurePiCoreSpec]
  ext_call hs.tag_ok Δ lps k e m _ hm fun t m1 hm1 _ _ _ h7 _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases ht : t = 7#32
  · rw [ite_eq_left ht]; obtain ⟨nm, domE, bodyE, bi, rfl⟩ := h7 ht eE hdE
    cases htrE with
    | forallE hdom hbod =>
      ext_call hs.inc_ok Δ lps k e m1 _ hm1 fun m2 hm2 =>
        hQ true e 0#32 m2 hm2 fun _ => ⟨nm, domE, bodyE, bi, _, _, hdE, .forallE hdom hbod, heT⟩
  · rw [ite_eq_right ht]
    refine cCall_fullRec_fn hlt hmemW (hwhnf hk hm1 hdE htrE heT fun ok nw err m2 hm2 hnw => ?_)
    dsimp only; cases ok
    · simp only [↓reduceIte]; exact hQ false 0#64 err m2 hm2 fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]; obtain ⟨nw', ⟨nwE, hdnwE, htrNw⟩, hdeq⟩ := hnw rfl
      ext_call hs.tag_ok Δ lps k nw m2 _ hm2 fun t2 m3 hm3 _ _ _ h7' _ _ _ _ _ _ _ => ?_; dsimp only
      by_cases ht2 : t2 = 7#32
      · rw [ite_eq_left ht2]; obtain ⟨nm, domE, bodyE, bi, rfl⟩ := h7' ht2 nwE hdnwE
        cases htrNw with
        | forallE hdom hbod =>
          exact hQ true nw 0#32 m3 hm3 fun _ =>
            ⟨nm, domE, bodyE, bi, _, _, hdnwE, .forallE hdom hbod, hdeq⟩
      · rw [ite_eq_right ht2]
        refine fullFail_inv hs hm3 fun ec m4 hm4 => by
          ext_call hs.dec_ok Δ lps k rt nw m4 _ hm4 fun _ m5 hm5 =>
            hQ false 0#64 ec m5 hm5 fun hc => by cases hc

theorem rank3_tryUnfoldProjApp {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hlkWC : ∀ {k Δ lps e cr cp e' A m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' A →
      (∀ r m', inv Δ lps k m' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_whnf_core" t2ii t1
        (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps rt e e' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err m', inv Δ lps k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_try_unfold_proj_app" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_try_unfold_proj_app ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemWC : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hlt : kBudget M k 2 0 ≤ kBudget M k 3 0 - 1 :=
    kBudget_sub1_rank (by omega) (Nat.zero_le M)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_try_unfold_proj_app) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcTryUnfoldProjAppSpec]
  ext_call hs.getAppFn_ok Δ lps k e m _ hm fun (f, ()) m1 hm1 => ?_
  ext_call hs.tag_ok Δ lps k f m1 _ hm1 fun ft m2 hm2 _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases hft : ft ≠ 11#32
  · rw [ite_eq_left hft]; exact hQ true false 0#64 0#32 m2 hm2 fun _ hc => by cases hc
  · rw [ite_eq_right hft]
    refine cCall_fullRec_fn hlt hmemWC (hlkWC hk hm2 hd heT fun rawEn m3 hm3 hen => ?_)
    refine fullAdoptTcRes_inv hs hm3
      (fun ec m' hm' => hQ false false 0#64 ec m' hm' fun hc => by cases hc) (fun hne0 => ?_)
    by_cases hsame : rawEn = e
    · rw [ite_eq_left hsame]
      ext_call hs.dec_ok Δ lps k rt rawEn m3 _ hm3 fun _ m4 hm4 =>
        hQ true false 0#64 0#32 m4 hm4 fun _ hc => by cases hc
    · rw [ite_eq_right hsame]
      obtain ⟨st, R1, h1, _, _, _, pool, R3, h3, _, _, _, _⟩ := hs.inv_ptrs Δ lps k m3 hm3
      refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
      ext_call hs.exprEqv_ok Δ lps k rt pool rawEn e m3 _ hm3 fun eqv m4 hm4 _ => ?_; dsimp only
      by_cases he2 : eqv = 2#32
      · rw [ite_eq_left he2]
        refine fullFail_inv hs hm4 fun ec m5 hm5 => by
          ext_call hs.dec_ok Δ lps k rt rawEn m5 _ hm5 fun _ m6 hm6 =>
            hQ false false 0#64 ec m6 hm6 fun hc => by cases hc
      · rw [ite_eq_right he2]; by_cases he0 : eqv = 0#32
        · rw [ite_eq_left he0]; exact hQ true true rawEn 0#32 m4 hm4 fun _ _ => hen hne0
        · rw [ite_eq_right he0]
          ext_call hs.dec_ok Δ lps k rt rawEn m4 _ hm4 fun _ m5 hm5 =>
            hQ true false 0#64 0#32 m5 hm5 fun _ hc => by cases hc

theorem rank4_isDefEqUnitLike {env lkenv tc inv den M Γext fl}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    (hlkInf : ∀ {k Δ lps e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ r m', inv Δ lps k m' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r) → Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
        (tc, e, ()) m Q (fun _ _ _ _ => False))
    (hlkWhnf : ∀ {k Δ lps e e' A m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' A →
      (∀ r m', inv Δ lps k m' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1
        (tc, e, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps rt t s tE sE t' s' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdtE : den.expr t tE) (hdsE : den.expr s sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ ok res err m', inv Δ lps k m' →
      (ok = true → res = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, res, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_is_def_eq_unit_like" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hs.inv_ctx_wf Δ lps k m hm
  have hmem : lean__tc_is_def_eq_unit_like ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hmemU : lean__tc_is_unit_like ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mem_list)
  have hmemD : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mem_list)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq_unit_like) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqUnitLikeSpec]
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
    (hlkInf hk hm hdtE (fun _ => ⟨t', A, htrT, htT⟩) fun rawTt0 m1 hm1 htt0 => ?_)
  refine fullAdoptTcRes_inv hs hm1
    (fun ec m' hm' => hQ false false ec m' hm' fun hc => by cases hc) (fun h0 => ?_)
  obtain ⟨ty0E, t1', ty0, u, hdTy0E, _, htrT1, htrTy0, ht1T, hty0Sort⟩ := htt0 h0
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
    (hlkWhnf hk hm1 ⟨ty0E, hdTy0E, htrTy0⟩ hty0Sort fun rawTty m2 hm2 htTy => ?_)
  refine fullAdoptTcRes_inv hs hm2
    (fun ec m' hm' => by
      ext_call hs.dec_ok Δ lps k rt rawTt0 m' _ hm' fun _ m3 hm3 =>
        hQ false false ec m3 hm3 fun hc => by cases hc)
    (fun hty0 => ?_)
  obtain ⟨T1, hdT1, hdeqT⟩ := htTy hty0
  have ht1T1 : env.HasType lps.length Δ.toVCtx t1' T1 := VEnv.HasType.defeq hdeqT ht1T
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemU
    (hcut.isUnitLike_ok hk hm2 hdT1 hdeqT.refl_r fun okU ul errU m3 hm3 hul => ?_); dsimp only
  cases okU
  · simp only [↓reduceIte]
    ext_call hs.dec_ok Δ lps k rt rawTty m3 _ hm3 fun _ m4 hm4 => by
      ext_call hs.dec_ok Δ lps k rt rawTt0 m4 _ hm4 fun _ m5 hm5 =>
        hQ false false errU m5 hm5 fun hc => by cases hc
  · simp only [Bool.true_eq_false, ↓reduceIte]; cases ul
    · simp only [↓reduceIte]
      ext_call hs.dec_ok Δ lps k rt rawTty m3 _ hm3 fun _ m4 hm4 => by
        ext_call hs.dec_ok Δ lps k rt rawTt0 m4 _ hm4 fun _ m5 hm5 =>
          hQ true false 0#32 m5 hm5 fun _ hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨Ts, hsTs⟩ := hsT
      refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (hlkInf hk hm3 hdsE (fun _ => ⟨s', Ts, htrS, hsTs⟩) fun rawSty m4 hm4 hsTy => ?_)
      refine fullAdoptTcRes_inv hs hm4
        (fun ec m' hm' => by
          ext_call hs.dec_ok Δ lps k rt rawTty m' _ hm' fun _ m5 hm5 => by
            ext_call hs.dec_ok Δ lps k rt rawTt0 m5 _ hm5 fun _ m6 hm6 =>
              hQ false false ec m6 hm6 fun hc => by cases hc)
        (fun hst0 => ?_)
      obtain ⟨T2E, s1', T2, u2, hdT2E, _, htrS1, htrT2, hs1T, hT2Sort⟩ := hsTy hst0
      refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hcut.isDefEqCore_ok hk hm4 hdT1 ⟨T2E, hdT2E, htrT2⟩ hdeqT.refl_r ⟨_, hT2Sort⟩
          fun ok r err m5 hm5 hr => ?_)
      ext_call hs.dec_ok Δ lps k rt rawSty m5 _ hm5 fun _ m6 hm6 => by
        ext_call hs.dec_ok Δ lps k rt rawTty m6 _ hm6 fun _ m7 hm7 => by
          ext_call hs.dec_ok Δ lps k rt rawTt0 m7 _ hm7 fun _ m8 hm8 =>
            hQ ok r err m8 hm8 fun hok hrT => by
              have hdeq1 :=
                tc_defeq_unit_like_sound hmE.closed (hul rfl rfl) ht1T1 hs1T (hr hok hrT)
              have htEq : env.IsDefEq lps.length Δ.toVCtx t' t1' A :=
                hmE.tr_defeq hwf hdtE htrT htrT1 htT
              have hdeqA : env.IsDefEq lps.length Δ.toVCtx t1' s1' A :=
                hmE.defeq_cast hwf ⟨tE, hdtE, htrT1⟩ ⟨sE, hdsE, htrS1⟩ hdeq1 htEq.refl_r
              have hsEq : env.IsDefEq lps.length Δ.toVCtx s1' s' A :=
                hmE.tr_defeq hwf hdsE htrS1 htrS hdeqA.refl_r
              exact .trans htEq (.trans hdeqA hsEq)

theorem rank4_tryStrLitExp {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hcut : TcFuelCutAt env lkenv tc inv den M Γext fl)
    (hlkWhnf : ∀ {k Δ lps e e' A m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' A →
      (∀ r m', inv Δ lps k m' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1
        (tc, e, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps rt t s t' s' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ ok res err m', inv Δ lps k m' →
      (ok = true → res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, res, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_try_string_lit_expansion_core" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_try_string_lit_expansion_core ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hmemD : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mem_list)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_try_string_lit_expansion_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcTryStrLitExpSpec]
  ext_call hs.tag_ok Δ lps k t m _ hm fun tt m1 hm1 _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases htt : tt ≠ 9#32
  · rw [ite_eq_left htt]; exact hQ true 2#32 0#32 m1 hm1 fun _ hc => by cases hc
  · rw [ite_eq_right htt]
    ext_call hs.ctorGet_ok Δ lps k t 0#32 m1 _ hm1 fun l m2 hm2 _ _ _ _ _ _ _ _ _ _ _ _ => ?_
    ext_call hs.tag_ok Δ lps k l m2 _ hm2 fun lt m3 hm3 _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
    by_cases hlt : lt ≠ 1#32
    · rw [ite_eq_left hlt]; exact hQ true 2#32 0#32 m3 hm3 fun _ hc => by cases hc
    · rw [ite_eq_right hlt]
      ext_call hs.isStrOfList_ok Δ lps k s m3 _ hm3 fun (iso, ()) m4 hm4 => ?_; dsimp only
      by_cases hiso : iso = 0#32
      · rw [ite_eq_left hiso]; exact hQ true 2#32 0#32 m4 hm4 fun _ hc => by cases hc
      · rw [ite_eq_right hiso]
        ext_call hs.strLitToCtor_sound Δ lps k rt t m4 _ hm4 fun scRaw m5 hm5 hsc => ?_
        refine fullAdoptExpr_inv hs hm5
          (fun ec m' hm' => hQ false 0#32 ec m' hm' fun hc => by cases hc) (fun hsc0 => ?_)
        obtain ⟨sc', hdsc, hdeqSc⟩ := hsc hsc0 t' A hdt htT
        refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
          (hlkWhnf hk hm5 hdsc hdeqSc.refl_r fun wscRaw m6 hm6 hwsc => ?_)
        refine fullAdoptTcRes_inv hs hm6
          (fun ec m' hm' => by
            ext_call hs.dec_ok Δ lps k rt scRaw m' _ hm' fun _ m7 hm7 =>
              hQ false 0#32 ec m7 hm7 fun hc => by cases hc)
          (fun hwsc0 => ?_)
        obtain ⟨wsc', hdwsc, hdeqW⟩ := hwsc hwsc0
        refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
          (hcut.isDefEqCore_ok hk hm6 hdwsc hds hdeqW.refl_r hsT fun ok eq err m7 hm7 heq => ?_)
        dsimp only; cases ok
        · simp only [↓reduceIte]
          ext_call hs.dec_ok Δ lps k rt wscRaw m7 _ hm7 fun _ m8 hm8 => by
            ext_call hs.dec_ok Δ lps k rt scRaw m8 _ hm8 fun _ m9 hm9 =>
              hQ false 0#32 err m9 hm9 fun hc => by cases hc
        · simp only [Bool.true_eq_false, ↓reduceIte]
          ext_call hs.dec_ok Δ lps k rt wscRaw m7 _ hm7 fun _ m8 hm8 => by
            ext_call hs.dec_ok Δ lps k rt scRaw m8 _ hm8 fun _ m9 hm9 =>
              hQ true (if eq then 1#32 else 0#32) 0#32 m9 hm9 fun _ h1 => by
                cases eq
                · cases h1
                · exact .trans hdeqSc (.trans hdeqW (heq rfl rfl))

theorem rank4_ensureSort {env lkenv tc} {inv : VLCtx → List LkName → Nat → Mem 64 → Prop}
    {den : TcDen} {M Γext fl}
    (hes : ∀ {k Δ lps rt e e' s w m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' (.sort w) →
      (∀ ok r err m', inv Δ lps k m' →
        (ok = true → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps rt e e' s w m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' (.sort w))
    (hQ : ∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_sort" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_ensure_sort ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemC : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureSortSpec]
  exact cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
    (hes hk hm hd heT hQ)

theorem rank4_ensureType {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hlkInf : ∀ {k Δ lps e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ r m', inv Δ lps k m' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r) → Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
        (tc, e, ()) m Q (fun _ _ _ _ => False))
    (hes : ∀ {k Δ lps rt e e' s w m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' (.sort w) →
      (∀ ok r err m', inv Δ lps k m' →
        (ok = true → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps rt e eE m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : den.expr e eE) (hpre : TcInferPre env lkenv lps Δ true eE)
    (hQ : ∀ ok r err m', inv Δ lps k m' →
      (ok = true → ∃ e' u', TrExprS env lkenv lps Δ eE e' ∧
        env.HasType lps.length Δ.toVCtx e' (.sort u')) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_type" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_ensure_type ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hmemS : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_type) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureTypeSpec]
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
    (hlkInf hk hm hd hpre fun raw m1 hm1 hty => ?_)
  refine fullAdoptTcRes_inv hs hm1
    (fun ec m' hm' => hQ false 0#64 ec m' hm' fun hc => by cases hc) (fun hraw => ?_)
  obtain ⟨rE, e', r', u, hdrE, _, htrE, htrR, hT, hrSort⟩ := hty hraw
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemS
    (hes hk hm1 ⟨rE, hdrE, htrR⟩ hrSort fun ok s err m2 hm2 hs2 => ?_)
  ext_call hs.dec_ok Δ lps k rt raw m2 _ hm2 fun _ m3 hm3 =>
    hQ ok s err m3 hm3 fun hok =>
      let ⟨_, u', _, _, hdeq⟩ := hs2 hok; ⟨e', u', htrE, VEnv.HasType.defeq hdeq hT⟩

theorem rank5_isProp {env lkenv tc inv den M Γext fl}
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hlkInf : ∀ {k Δ lps e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ r m', inv Δ lps k m' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r) → Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
        (tc, e, ()) m Q (fun _ _ _ _ => False))
    (hsort : ∀ {k Δ lps rt e e' s w m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' (.sort w) →
      (∀ ok r err m', inv Δ lps k m' →
        (ok = true → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_sort" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps rt e eE m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hd : den.expr e eE) (hpre : TcInferPre env lkenv lps Δ true eE)
    (hQ : ∀ ok res err m', inv Δ lps k m' →
      (ok = true → res = true → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
        env.HasType lps.length Δ.toVCtx e' (.sort .zero)) → Q (ok, res, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_is_prop" t3 tExpB
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_prop ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hmemS : lean__tc_ensure_sort ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_prop) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsPropSpec]
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
    (hlkInf hk hm hd hpre fun raw m1 hm1 hty => ?_)
  refine fullAdoptTcRes_inv hs hm1
    (fun ec m' hm' => hQ false false ec m' hm' fun hc => by cases hc) (fun hraw => ?_)
  obtain ⟨rE, e', r', u, hdrE, _, htrE, htrR, hT, hrSort⟩ := hty hraw
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemS
    (hsort hk hm1 ⟨rE, hdrE, htrR⟩ hrSort fun okS s errS m2 hm2 hs2 => ?_); dsimp only
  cases okS
  · simp only [↓reduceIte]
    ext_call hs.dec_ok Δ lps k rt raw m2 _ hm2 fun _ m3 hm3 =>
      hQ false false errS m3 hm3 fun hc => by cases hc
  · simp only [Bool.true_eq_false, ↓reduceIte]; obtain ⟨uE, u', hdS, huL, hdeq⟩ := hs2 rfl
    have hwfU : u'.WF lps.length := lkLevelToVLevel_wf huL
    ext_call hs.ctorGet_ok Δ lps k s 0#32 m2 _ hm2 fun uP m3 hm3 huP _ _ _ _ _ _ _ _ _ _ _ => ?_
    have hdU : denUOf lps den.level uP u' := ⟨uE, huP rfl uE hdS, huL⟩
    ext_call hs.normZero_ok Δ lps k rt uP m3 _ hm3 fun z m4 hm4 hz => ?_; dsimp only
    by_cases hz2 : z = 2#32
    · rw [ite_eq_left hz2]
      refine fullFail_inv hs hm4 fun ec m5 hm5 => by
        ext_call hs.dec_ok Δ lps k rt s m5 _ hm5 fun _ m6 hm6 => by
          ext_call hs.dec_ok Δ lps k rt raw m6 _ hm6 fun _ m7 hm7 =>
            hQ false false ec m7 hm7 fun hc => by cases hc
    · rw [ite_eq_right hz2]
      ext_call hs.dec_ok Δ lps k rt s m4 _ hm4 fun _ m5 hm5 => by
        ext_call hs.dec_ok Δ lps k rt raw m5 _ hm5 fun _ m6 hm6 =>
          hQ true (decide (z ≠ 0#32)) 0#32 m6 hm6 fun _ hdec =>
            ⟨e', htrE, VEnv.HasType.sort_equiv (VEnv.HasType.defeq hdeq hT)
              hwfU trivial (hz hz2 (of_decide_eq_true hdec) u' hdU)⟩

theorem rank7_isDefEqProofIrrel {env lkenv tc inv den M Γext fl}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hlkInf : ∀ {k Δ lps e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ r m', inv Δ lps k m' →
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r) → Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
        (tc, e, ()) m Q (fun _ _ _ _ => False))
    (hlkProp : ∀ {k Δ lps e eE m Q}, k ≤ fl →
      inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      (∀ res m', inv Δ lps k m' →
        (res = 1#32 → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
          env.HasType lps.length Δ.toVCtx e' (.sort .zero)) → Q (res, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32]
        (tc, e, ()) m Q (fun _ _ _ _ => False))
    (hdefEq : ∀ {k Δ lps rt t s t' s' A m Q}, k ≤ fl →
      inv Δ lps k m → denVOf env lkenv lps den.expr Δ t t' →
      denVOf env lkenv lps den.expr Δ s s' →
      env.HasType lps.length Δ.toVCtx t' A →
      (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
      (∀ ok eq err m', inv Δ lps k m' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
        Q (ok, eq, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq" t4 tExpB
        (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False))
    {k Δ lps rt t s tE sE t' s' A m Q} (hk : k ≤ fl)
    (hm : inv Δ lps k m) (hdtE : den.expr t tE) (hdsE : den.expr s sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hQ : ∀ ok res err m', inv Δ lps k m' →
      (ok = true → res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, res, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_def_eq_proof_irrel" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hs.inv_ctx_wf Δ lps k m hm
  have hmem : lean__tc_is_def_eq_proof_irrel ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mem_list
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hmemP : lk_tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mem_list)
  have hpos := kBudget_pos M k 7 0
  rw [show kBudget M k 7 0 = (kBudget M k 7 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq_proof_irrel) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqProofIrrelSpec]
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
    (hlkInf hk hm hdtE (fun _ => ⟨t', A, htrT, htT⟩) fun rawT m1 hm1 htt => ?_)
  refine fullAdoptTcRes_inv hs hm1
    (fun ec m' hm' => hQ false 0#32 ec m' hm' fun hc => by cases hc) (fun hrawT => ?_)
  obtain ⟨p1E, t1', p1, u1, hdP1E, _, htrT1, htrP1, ht1T, hp1Sort⟩ := htt hrawT
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemP
    (hlkProp hk hm1 hdP1E (fun _ => ⟨p1, .sort u1, htrP1, hp1Sort⟩) fun p m2 hm2 hp => ?_)
  dsimp only; by_cases hp2 : p = 2#32
  · rw [ite_eq_left hp2]
    exact fullErrCode_inv hs hm2 fun ec m3 hm3 => by
      ext_call hs.dec_ok Δ lps k rt rawT m3 _ hm3 fun _ m4 hm4 =>
        hQ false 0#32 ec m4 hm4 fun hc => by cases hc
  · rw [ite_eq_right hp2]; by_cases hp1 : p ≠ 1#32
    · rw [ite_eq_left hp1]
      ext_call hs.dec_ok Δ lps k rt rawT m2 _ hm2 fun _ m3 hm3 =>
        hQ true 2#32 0#32 m3 hm3 fun _ hc => by cases hc
    · rw [ite_eq_right hp1]; have hp1E : p = 1#32 := Decidable.of_not_not hp1
      obtain ⟨p1b, htrP1b, hp1bProp⟩ := hp hp1E
      have hp1Eq : env.IsDefEq lps.length Δ.toVCtx p1b p1 (.sort .zero) :=
        hmE.tr_defeq hwf hdP1E htrP1b htrP1 hp1bProp
      have hp1Prop : env.HasType lps.length Δ.toVCtx p1 (.sort .zero) := hp1Eq.refl_r
      obtain ⟨Ts, hsTs⟩ := hsT
      refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (hlkInf hk hm2 hdsE (fun _ => ⟨s', Ts, htrS, hsTs⟩) fun rawS m3 hm3 hst => ?_)
      refine fullAdoptTcRes_inv hs hm3
        (fun ec m' hm' => by
          ext_call hs.dec_ok Δ lps k rt rawT m' _ hm' fun _ m4 hm4 =>
            hQ false 0#32 ec m4 hm4 fun hc => by cases hc) (fun hrawS => ?_)
      obtain ⟨p2E, s1', p2, u2, hdP2E, _, htrS1, htrP2, hs1T, hp2Sort⟩ := hst hrawS
      refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hdefEq hk hm3 ⟨p1E, hdP1E, htrP1⟩ ⟨p2E, hdP2E, htrP2⟩ hp1Prop ⟨_, hp2Sort⟩
          fun ok eq err m4 hm4 heq => ?_); dsimp only
      cases ok
      · simp only [↓reduceIte]
        ext_call hs.dec_ok Δ lps k rt rawS m4 _ hm4 fun _ m5 hm5 => by
          ext_call hs.dec_ok Δ lps k rt rawT m5 _ hm5 fun _ m6 hm6 =>
            hQ false 0#32 err m6 hm6 fun hc => by cases hc
      · simp only [Bool.true_eq_false, ↓reduceIte]
        ext_call hs.dec_ok Δ lps k rt rawS m4 _ hm4 fun _ m5 hm5 => by
          ext_call hs.dec_ok Δ lps k rt rawT m5 _ hm5 fun _ m6 hm6 =>
            hQ true (if eq then 1#32 else 0#32) 0#32 m6 hm6 fun _ h1 => by
              cases eq
              · cases h1
              · have hdeq1 := tc_defeq_proof_irrel_sound hp1Prop trivial (fun _ => rfl)
                  ht1T hs1T (heq rfl rfl)
                have htEq : env.IsDefEq lps.length Δ.toVCtx t' t1' A :=
                  hmE.tr_defeq hwf hdtE htrT htrT1 htT
                have hdeqA : env.IsDefEq lps.length Δ.toVCtx t1' s1' A :=
                  hmE.defeq_cast hwf ⟨tE, hdtE, htrT1⟩ ⟨sE, hdsE, htrS1⟩ hdeq1 htEq.refl_r
                have hsEq : env.IsDefEq lps.length Δ.toVCtx s1' s' A :=
                  hmE.tr_defeq hwf hdsE htrS1 htrS hdeqA.refl_r
                exact .trans htEq (.trans hdeqA hsEq)

end

private theorem lkTcFullCic1_std3_bundle : True := by
  let _ := @kBudget_fuel_lt; let _ := @kBudget_rank_lt; let _ := @kBudget_md_lt
  let _ := @rank1_whnfCore; let _ := @rank1_infer; let _ := @rank1_check
  let _ := @rank1_isDefEq; let _ := @rank1_isDefEqOffset; let _ := @rank1_inferLit
  let _ := @rank2_whnfFvar; let _ := @rank2_whnf; let _ := @rank3_lkWhnf
  let _ := @rank3_ensureSortCore; let _ := @rank3_ensurePiCore; let _ := @rank3_tryUnfoldProjApp
  let _ := @rank4_isDefEqUnitLike; let _ := @rank4_tryStrLitExp; let _ := @rank4_ensureSort
  let _ := @rank4_ensureType; let _ := @rank5_isProp; let _ := @rank7_isDefEqProofIrrel
  trivial

#assert_std3 lkTcFullCic1_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
