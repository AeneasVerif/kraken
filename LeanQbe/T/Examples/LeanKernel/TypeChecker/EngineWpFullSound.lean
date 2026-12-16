/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Top-Level `102`-Fn Cyclic & `438`-Fn Live-Accel CIC Soundness Theorems (`EngineWpFullSound`)

Architecture-free (`0` ISA imports, `XPost := False` / polymorphic `X`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`) public soundness API closing Wave 4f Track 4f-A with **ZERO**
`EngineWpCore2.TcCicCalleeSound` hypothesis:

1. **Clean Top-Level Soundness Theorems on Closed `102/102` `Env.ofModuleRec lkTcFullRecMod`**:
   - `lkTcFull_whnf_sound_isDefEq` (`lk_tc_whnf.body` -> `SpecVEnv.IsDefEq`),
   - `lkTcFull_infer_sound_hasType` (`lk_tc_infer.body` -> `TcInferPost` / `HasType` & `TrTyping`),
   - `lkTcFull_isDefEq_sound` (`lk_tc_is_def_eq.body` -> `SpecVEnv.IsDefEq`),
   - `lkTcFull_check_sound` (`lk_tc_check.body` -> `TcInferPost` / `HasType` & `TrTyping`, with
     **ZERO** typing precondition on untrusted input `eE`, explicit `den.lps lp lps` linking, and
     restoration of the previous `tc->lparams` pointer `inv Δ lpsOld k m'`!),
   - plus all `7` additional bridges (`ensureSort`, `ensureType`, `isProp`, `proofIrrel`,
     `unitLike`, `reduceRecursor`, `.mvar` rejection).
2. **Mutual-Induction Callee-Soundness Discharge & Candid Legacy Analysis**:
   - `TcFullCicCalleeSound` & `lkTcFull_calleeSound_discharge`: discharges ALL `14` cyclic
     TypeChecker callees + `lk_tc_accel_dispatch` inside `Env.ofModuleRec lkTcFullRecMod` directly
     from `lkTcFullCic_ind`.
   - `lkTcFull_legacy_inferCore_P_obstruction`: candidly proves why Wave 4c's legacy
     `EngineWpCore2.TcCicCalleeSound.inferCore_sound` (whose universal quantifier `∀ P : Mem 64 →
     Prop` allows pinning `tc->fuel` across `lean__tc_infer_type_core`) cannot hold on any live
     `tc->fuel > 0` state because `lean__tc_infer_type_core` genuinely decrements `tc->fuel`.
3. **Unified `438`-Fn (`102` Cyclic + `336` Live-Accel) `Func.wpRoInd` Corollaries**:
   - `lkTcFullWithLive_whnf_sound_isDefEq`, `lkTcFullWithLive_infer_sound_hasType`,
     `lkTcFullWithLive_isDefEq_sound`, `lkTcFullWithLive_check_sound` directly over
     `lkTcFullWithLiveEnv Ψ Γrem` (calling compiled LIVE `lk_tc_accel_dispatch.body`!), plus
     `lkTcFull_liveAccel_topSpec_of_jitWpBackend` and master certificate `LkTcFullCicCert`!

### Candid Statement of Scope & Assumed Boundaries
- **Part 1 (`EngineWpFullRec.lean`)** closes **100% (`102/102`)** of the cyclic TypeChecker engine
  (`Recursor`, `Whnf`, `Infer`, `DefEq`) at the C0/FrameCalc `ModuleRecOk` level (plus `336`-fn
  LIVE `LiveAccelWp` = `438` total certified functions, `0` internal externs).
- **Part 2 (`lkTcFullCic_ind` and this file)** eliminates the cyclic
  `EngineWpCore2.TcCicCalleeSound` hypothesis by well-founded mutual induction on `(fuel, rank)`
  across ALL cyclic back-edges, parameterized transparently over:
  - `hmE : TcEnvMeta env lkenv den.expr` (standard declarative CIC metatheory on `SpecVEnv`:
    `Closed`, `CtxWF`-guarded `defeq_cast`, `pi_inv`, `tr_defeq`),
  - `hs : TcLowerCicInv env lkenv tc inv den M Γext` (pruned lower-layer `Core`/`Env`/`LocalCtx`/
    `Runtime`/`State`/`AccelHook` externs in `lkTcFullRecMod.externs` and `TypeCheckerState`
    memory layout, with disjoint cache addresses and linked `den.{expr,level,lit,lps,name,nat}`),
  - `hdI : TcLowerDeepInv env lkenv tc inv den Γext` and
    `hdE : TcLowerDefEqInv env lkenv tc inv den Γext` (explicit per-function non-recursive
    single-step loop-body relational contracts for the enumerated inner loop helpers in
    `Infer`/`Whnf`/`Recursor`/`DefEq`, with EVERY cyclic TypeChecker callee passed explicitly over
    `∀ {Γc}, ExtSub Γext Γc` and discharged by `lkTcFullCic_ind`!).
- Non-vacuity of the ENTIRE Part 2 bundle `(TcEnvMeta, TcLowerCicInv, TcLowerDeepInv,
  TcLowerDefEqInv, inv)` is proved constructively on concrete finite `Mem 64` byte images in
  `EngineWpFullWitness.lean`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullSound

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.EngineWpFullSound leaked arch imports: {arch.toList}"

local macro "mlistS" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem ext_mem_by_anyS (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩
  rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
  exact he

private theorem sound_fn_xpost {Γext : Env} {k : Nat} {fn : Fn}
    (hfn : fn ∈ lkTcFullRecMod.fns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} (X : XPost)
    (h : lkTcFullRecEnv Γext k fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) fn.body xs m Q X :=
  wp_mono (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx) _ m
    (lkTcFullRecMod_sound_rec_at Γext k fn hfn xs m Q (fun _ _ _ _ => False) h)

private theorem sound_fn_withLive {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {k : Nat} {fn : Fn} (hfn : fn ∈ lkTcFullRecMod.fns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} (X : XPost)
    (h : lkTcFullRecEnv (lkTcFullLiveExtEnv Ψ Γrem) k fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ fn.body xs m Q X := by
  have hwp := sound_fn_xpost hfn X h
  exact func_wp_to_wpRoInd (wp_env_mono (lkTcFullRec_envSub_withLive Ψ Γrem) _ m hwp)

public section

/-! ## 1. Clean Top-Level Soundness Theorems (ZERO `TcCicCalleeSound` Hypothesis!) -/

/-- **Top-Level Theorem 1 (`lkTcFull_whnf_sound_isDefEq`, ZERO `TcCicCalleeSound`!):**
Executing compiled `lk_tc_whnf.body` inside the closed `102/102` cyclic TypeChecker module
`Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext` preserves `inv Δ lps k` and guarantees
that any non-zero return `r` denotes `r'` with `SpecVEnv.IsDefEq lps.length Δ.toVCtx e' r' A`! -/
theorem lkTcFull_whnf_sound_isDefEq {env lkenv tc inv den M Γext}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {e : BitVec 64} {e' A : VExpr}
    {m : Mem 64} {X : XPost}
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_whnf.body (tc, e, ()) m
      (fun (r, ()) m' => inv Δ lps k m' ∧
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A)) X :=
  sound_fn_xpost (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCic_ind hmE hs hdI hdE k).lkWhnf_ok (Nat.le_refl k) hm hd heT
      fun _ _ hm' h => ⟨hm', h⟩)

/-- **Top-Level Theorem 2 (`lkTcFull_infer_sound_hasType`, ZERO `TcCicCalleeSound`!):**
Executing compiled `lk_tc_infer.body` (`infer_only = true`) inside the closed `102/102` cyclic
TypeChecker module on a well-typed expression (`TcInferPre ... true eE`) preserves `inv Δ lps k`
and guarantees that any non-zero return `r` satisfies `TcInferPost` (`VEnv.HasType e' r'`,
`VEnv.HasType r' (.sort u)`, `TcCheckRule`, and `TrTyping`)! -/
theorem lkTcFull_infer_sound_hasType {env lkenv tc inv den M Γext}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {e : BitVec 64} {eE : LkExpr}
    {m : Mem 64} {X : XPost}
    (hm : inv Δ lps k m) (hd : den.expr e eE) (hpre : TcInferPre env lkenv lps Δ true eE) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_infer.body (tc, e, ()) m
      (fun (r, ()) m' => inv Δ lps k m' ∧
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r)) X :=
  sound_fn_xpost (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCic_ind hmE hs hdI hdE k).lkInfer_ok (Nat.le_refl k) hm hd hpre
      fun _ _ hm' h => ⟨hm', h⟩)

/-- **Top-Level Theorem 3 (`lkTcFull_isDefEq_sound`, ZERO `TcCicCalleeSound`!):**
Executing compiled `lk_tc_is_def_eq.body` inside the closed `102/102` cyclic TypeChecker module
preserves `inv Δ lps k` and guarantees that returning `LK_TC_TRUE` (`1#32`) implies
`SpecVEnv.IsDefEq lps.length Δ.toVCtx t' s' A`! -/
theorem lkTcFull_isDefEq_sound {env lkenv tc inv den M Γext}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {t s : BitVec 64} {t' s' A : VExpr}
    {m : Mem 64} {X : XPost}
    (hm : inv Δ lps k m) (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_is_def_eq.body (tc, t, s, ()) m
      (fun (res, ()) m' => inv Δ lps k m' ∧
        (res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A)) X :=
  sound_fn_xpost (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCic_ind hmE hs hdI hdE k).lkIsDefEq_ok (Nat.le_refl k) hm hdt hds htT hsT
      fun _ _ hm' h => ⟨hm', h⟩)

/-- **Top-Level Theorem 4 (`lkTcFull_check_sound`, ZERO `TcCicCalleeSound`, UNTRUSTED `eE`!):**
Executing compiled `lk_tc_check.body` (`infer_only = false`) inside the closed `102/102` cyclic
TypeChecker module on ANY untrusted expression `eE` (**NO** typing assumption on `eE`!) with
universe-parameter list `lp` denoting `lps` (`den.lps lp lps`) preserves `inv Δ lpsOld k`
(saving and restoring the previous `tc->lparams` pointer!) and guarantees that any non-zero return
`r` satisfies `TcInferPost` (`VEnv.HasType e' r'`, `VEnv.HasType r' (.sort u)`, `TcCheckRule`, and
`TrTyping`) under `lps`! -/
theorem lkTcFull_check_sound {env lkenv tc inv den M Γext}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    {k : Nat} {Δ : VLCtx} {lpsOld lps : List LkName} {e lp : BitVec 64} {eE : LkExpr}
    {m : Mem 64} {X : XPost}
    (hm : inv Δ lpsOld k m) (hd : den.expr e eE) (hdlp : den.lps lp lps) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_check.body (tc, e, lp, ()) m
      (fun (r, ()) m' => inv Δ lpsOld k m' ∧
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r)) X :=
  sound_fn_xpost (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCic_ind hmE hs hdI hdE k).lkCheck_ok (Nat.le_refl k) hm hd hdlp
      fun _ _ hm' h => ⟨hm', h⟩)

/-! ## 2. All 7 Additional Closed `102`-Fn Semantic Bridges (Replacing `EngineWpCore2`) -/

theorem lkTcFull_ensureSort_sound_hasType {env lkenv tc inv den M Γext}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {e s : BitVec 64} {x' e' : VExpr} {w : VLevel}
    {m : Mem 64} {X : XPost}
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (hx : env.HasType lps.length Δ.toVCtx x' e')
    (heT : env.HasType lps.length Δ.toVCtx e' (.sort w)) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_ensure_sort_core.body (tc, e, s, ()) m
      (fun (r, ()) m' => inv Δ lps k m' ∧
        (r ≠ 0#64 → ∃ u', u'.WF lps.length ∧ denVOf env lkenv lps den.expr Δ r (.sort u') ∧
          env.HasType lps.length Δ.toVCtx x' (.sort u'))) X :=
  sound_fn_xpost (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCic_ind hmE hs hdI hdE k).lkEnsureSortCore_ok (Nat.le_refl k) hm hd heT
      fun _ _ hm' h => ⟨hm', fun hr =>
        let ⟨uE, u', hduE, huL, hdeq⟩ := h hr
        ⟨u', lkLevelToVLevel_wf huL, ⟨.sort uE, hduE, .sort huL⟩, VEnv.HasType.defeq hdeq hx⟩⟩)

theorem lkTcFull_ensureType_sound_hasType {env lkenv tc inv den M Γext}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {e : BitVec 64} {eE : LkExpr}
    {m : Mem 64} {X : XPost}
    (hm : inv Δ lps k m) (hd : den.expr e eE) (hpre : TcInferPre env lkenv lps Δ true eE) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_ensure_type.body (tc, e, ()) m
      (fun (r, ()) m' => inv Δ lps k m' ∧
        (r ≠ 0#64 → ∃ e' u', TrExprS env lkenv lps Δ eE e' ∧
          env.HasType lps.length Δ.toVCtx e' (.sort u'))) X := by
  have hmem : lk_tc_ensure_type ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistS
  have hmemL : lean__tc_ensure_type ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)
  refine sound_fn_xpost (k := kBudget M k 9 0) (lkTcFullRecMod_mem_core hmem) X ?_
  have hpos := kBudget_pos M k 9 0
  rw [show kBudget M k 9 0 = (kBudget M k 9 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_type) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsureTypeSpec]
  exact fullWrapExpE hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_ensure_type hmemL
    _ rfl hm (fun _ _ hm' h => ⟨hm', h⟩) fun rt =>
      (lkTcFullCic_ind hmE hs hdI hdE k).ensureType_ok (Nat.le_refl k) hm hd hpre
        fun _ _ _ _ hm' hr => ⟨hm', hr⟩

theorem lkTcFull_isProp_sound_prop {env lkenv tc inv den M Γext}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {e : BitVec 64} {eE : LkExpr}
    {m : Mem 64} {X : XPost}
    (hm : inv Δ lps k m) (hd : den.expr e eE) (hpre : TcInferPre env lkenv lps Δ true eE) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_is_prop.body (tc, e, ()) m
      (fun (res, ()) m' => inv Δ lps k m' ∧
        (res = 1#32 → ∃ e', TrExprS env lkenv lps Δ eE e' ∧
          env.HasType lps.length Δ.toVCtx e' (.sort .zero))) X :=
  sound_fn_xpost (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCic_ind hmE hs hdI hdE k).lkIsProp_ok (Nat.le_refl k) hm hd hpre
      fun _ _ hm' h => ⟨hm', h⟩)

theorem lkTcFull_isDefEqProofIrrel_sound {env lkenv tc inv den M Γext}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {t s : BitVec 64} {tE sE : LkExpr}
    {t' s' A : VExpr} {m : Mem 64} {X : XPost}
    (hm : inv Δ lps k m) (hdt : den.expr t tE) (hds : den.expr s sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_is_def_eq_proof_irrel.body (tc, t, s, ()) m
      (fun (res, ()) m' => inv Δ lps k m' ∧
        (res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A)) X := by
  have hmem : lk_tc_is_def_eq_proof_irrel ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistS
  have hmemL : lean__tc_is_def_eq_proof_irrel ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)
  refine sound_fn_xpost (k := kBudget M k 8 0) (lkTcFullRecMod_mem_core hmem) X ?_
  have hpos := kBudget_pos M k 8 0
  rw [show kBudget M k 8 0 = (kBudget M k 8 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_is_def_eq_proof_irrel) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcIsDefEqProofIrrelSpec]
  exact fullWrapExpU hs (kBudget_sub1_rank (by omega) (Nat.zero_le M))
    lean__tc_is_def_eq_proof_irrel hmemL _ rfl hm (fun _ _ hm' h => ⟨hm', h⟩) fun rt =>
      (lkTcFullCic_ind hmE hs hdI hdE k).isDefEqProofIrrel_ok (Nat.le_refl k) hm hdt hds
        htrT htrS htT hsT fun _ _ _ _ hm' hr => ⟨hm', hr⟩

theorem lkTcFull_isDefEqUnitLike_sound {env lkenv tc inv den M Γext}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {t s : BitVec 64} {tE sE : LkExpr}
    {t' s' A : VExpr} {m : Mem 64} {X : XPost}
    (hm : inv Δ lps k m) (hdt : den.expr t tE) (hds : den.expr s sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_is_def_eq_unit_like.body (tc, t, s, ()) m
      (fun (res, ()) m' => inv Δ lps k m' ∧
        (res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A)) X := by
  have hmem : lk_tc_is_def_eq_unit_like ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistS
  have hmemL : lean__tc_is_def_eq_unit_like ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)
  refine sound_fn_xpost (k := kBudget M k 9 0) (lkTcFullRecMod_mem_core hmem) X ?_
  have hpos := kBudget_pos M k 9 0
  rw [show kBudget M k 9 0 = (kBudget M k 9 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_is_def_eq_unit_like) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcIsDefEqUnitLikeSpec]
  exact fullWrapExpB hs (kBudget_sub1_rank (by omega) (Nat.zero_le M))
    lean__tc_is_def_eq_unit_like hmemL _ rfl hm (fun _ _ hm' h => ⟨hm', h⟩) fun rt =>
      (lkTcFullCic_ind hmE hs hdI hdE k).isDefEqUnitLike_ok (Nat.le_refl k) hm hdt hds
        htrT htrS htT hsT fun _ _ _ _ hm' hr => ⟨hm', hr⟩

theorem lkTcFull_reduceRecursor_sound_isDefEq {env lkenv tc inv den M Γext}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {e : BitVec 64} {cr cp : BitVec 32} {e' A : VExpr}
    {m : Mem 64} {X : XPost} (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_reduce_recursor.body (tc, e, cr, cp, ()) m
      (fun (r, ()) m' => inv Δ lps k m' ∧
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A)) X :=
  sound_fn_xpost (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    (rank9_lkReduceRecursor hs hdI (lkTcFullCic_ind hmE hs hdI hdE k) (Nat.le_refl k) hm hd heT
      fun _ _ hm' h => ⟨hm', h⟩)

/-- `.mvar` rejection directly on closed `102`-fn `Env.ofModuleRec lkTcFullRecMod`! -/
theorem lkTcFull_inferTypeCore_mvar_rejected {env lkenv tc inv den M Γext}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {e : BitVec 64} {io : BitVec 32} {id : LkName}
    {m : Mem 64} {X : XPost}
    (hm : inv Δ lps k m) (hd : den.expr e (.mvar id))
    (hpre : TcInferPre env lkenv lps Δ (decide (io ≠ 0#32)) (.mvar id)) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_infer_type_core.body (tc, e, io, ()) m
      (fun (r, ()) m' => r = 0#64 ∧ inv Δ lps k m') X ∧
    (∀ ty, ¬ TcCheckRule env lkenv lps Δ (.mvar id) ty) := by
  refine ⟨?_, fun _ => tc_check_mvar_rejected⟩
  have hmem : lk_tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistS
  have hmemL : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)
  refine sound_fn_xpost (k := kBudget M k 1 0) (lkTcFullRecMod_mem_core hmem) X ?_
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_infer_type_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcInferTypeCoreSpec]
  refine fullWrapExpE hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_infer_type_core
    hmemL _ rfl hm (fun r m' hm' h => ⟨by
      by_cases h0 : r = 0#64
      · exact h0
      · exact False.elim (h h0), hm'⟩) fun rt =>
      (lkTcFullCic_ind hmE hs hdI hdE k).cut.inferTypeCore_plain (Nat.le_refl k) hm hd hpre
        fun _ _ _ _ hm' hok => ⟨hm', fun h =>
          let ⟨rE, _, _, _, _, hchk, _, _, _, _⟩ := hok h
          tc_check_mvar_rejected hchk⟩

/-! ## 3. Mutual-Induction Callee-Soundness Discharge & Candid Legacy Obstruction -/

/-- Fuel-aware, bidirectional-precondition-honest successor to `EngineWpCore2.TcCicCalleeSound`:
bundles ALL `14` cyclic TypeChecker callees plus `lk_tc_accel_dispatch` inside `Γ`, discharged
directly from `lkTcFullCic_ind` (parameterized over `TcEnvMeta`, `TcLowerCicInv`, `TcLowerDeepInv`,
and `TcLowerDefEqInv`). -/
structure TcFullCicCalleeSound (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName) (Δ : VLCtx)
    (tc : BitVec 64) (inv : Nat → Mem 64 → Prop)
    (denE : BitVec 64 → LkExpr → Prop) (Γ : Env) : Prop where
  inferCore_sound : ∀ k rt e io eE m (Q : Post tExpE),
    inv k m → denE e eE → TcInferPre env lkenv lps Δ io eE →
    (∀ ok r err m', inv k m' →
      (ok = true → TcInferPost env lkenv lps denE Δ eE r) → Q (ok, r, err, ()) m') →
    Γ "lean__tc_infer_type_core" t3b tExpE (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  infer_sound : ∀ k e eE m (Q : Post t1),
    inv k m → denE e eE → TcInferPre env lkenv lps Δ true eE →
    (∀ r m', inv k m' →
      (r ≠ 0#64 → TcInferPost env lkenv lps denE Δ eE r) → Q (r, ()) m') →
    Γ "lk_tc_infer" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  ensureSortCore_sound : ∀ k rt e e' s w m (Q : Post tExpE),
    inv k m → denVOf env lkenv lps denE Δ e e' → env.HasType lps.length Δ.toVCtx e' (.sort w) →
    (∀ ok r err m', inv k m' →
      (ok = true → ∃ u', u'.WF lps.length ∧ denVOf env lkenv lps denE Δ r (.sort u') ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') →
    Γ "lean__tc_ensure_sort_core" t4 tExpE (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False)
  ensureSort_sound : ∀ k rt e e' s w m (Q : Post tExpE),
    inv k m → denVOf env lkenv lps denE Δ e e' → env.HasType lps.length Δ.toVCtx e' (.sort w) →
    (∀ ok r err m', inv k m' →
      (ok = true → ∃ u', u'.WF lps.length ∧ denVOf env lkenv lps denE Δ r (.sort u') ∧
        env.IsDefEq lps.length Δ.toVCtx e' (.sort u') (.sort w)) → Q (ok, r, err, ()) m') →
    Γ "lean__tc_ensure_sort" t4 tExpE (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False)
  isProp_sound : ∀ k p pE m (Q : Post [i32]),
    inv k m → denE p pE → TcInferPre env lkenv lps Δ true pE →
    (∀ res m', inv k m' →
      (res = 1#32 → ∃ p', TrExprS env lkenv lps Δ pE p' ∧
        env.HasType lps.length Δ.toVCtx p' (.sort .zero)) → Q (res, ()) m') →
    Γ "lk_tc_is_prop" t2 [i32] (tc, p, ()) m Q (fun _ _ _ _ => False)
  isUnitLike_sound : ∀ k rt ty ty' w m (Q : Post tExpB),
    inv k m → denVOf env lkenv lps denE Δ ty ty' → env.HasType lps.length Δ.toVCtx ty' (.sort w) →
    (∀ ok res err m', inv k m' →
      (ok = true → res = true → env.IsUnitLike lps.length Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') →
    Γ "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty, ()) m Q (fun _ _ _ _ => False)
  defEq_sound : ∀ k rt a b a' b' T m (Q : Post tExpB),
    inv k m → denVOf env lkenv lps denE Δ a a' → denVOf env lkenv lps denE Δ b b' →
    env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
    (∀ ok res err m', inv k m' →
      (ok = true → res = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
      Q (ok, res, err, ()) m') →
    Γ "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)
  defEqCore_sound : ∀ k rt a b a' b' T m (Q : Post tExpB),
    inv k m → denVOf env lkenv lps denE Δ a a' → denVOf env lkenv lps denE Δ b b' →
    env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
    (∀ ok res err m', inv k m' →
      (ok = true → res = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
      Q (ok, res, err, ()) m') →
    Γ "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)
  whnf_sound : ∀ k rt e e' A m (Q : Post tExpE),
    inv k m → denVOf env lkenv lps denE Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ ok r err m', inv k m' →
      (ok = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, r, err, ()) m') →
    Γ "lean__tc_whnf" t3 tExpE (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  lkWhnf_sound : ∀ k e e' A m (Q : Post t1),
    inv k m → denVOf env lkenv lps denE Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ r m', inv k m' →
      (r ≠ 0#64 → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') →
    Γ "lk_tc_whnf" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  whnfCore_sound : ∀ k rt e e' A cr cp m (Q : Post tExpE),
    inv k m → denVOf env lkenv lps denE Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ ok r err m', inv k m' →
      (ok = true → ∃ r', denVOf env lkenv lps denE Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, r, err, ()) m') →
    Γ "lean__tc_whnf_core" t3bb tExpE (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  reduceNat_sound : ∀ k rt e e' A m (Q : Post tExpOE),
    inv k m → denVOf env lkenv lps denE Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ ok hv v err m', inv k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ v r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, v, err, ()) m') →
    Γ "lean__tc_reduce_nat" t3 tExpOE (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  quotRec_sound : ∀ k rt e e' A m (Q : Post tExpOE),
    inv k m → denVOf env lkenv lps denE Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    lkenv.quotInit = true →
    (∀ ok hv qr err m', inv k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ qr r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, qr, err, ()) m') →
    Γ "lean__tc_quot_reduce_rec" t3 tExpOE (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  inductRec_sound : ∀ k rt e e' A cr cp m (Q : Post tExpOE),
    inv k m → denVOf env lkenv lps denE Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ ok hv ir err m', inv k m' →
      (ok = true → hv = true → ∃ r', denVOf env lkenv lps denE Δ ir r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ok, hv, ir, err, ()) m') →
    Γ "lean__tc_inductive_reduce_rec" t3bb tExpOE (rt, tc, e, cr, cp, ()) m Q
      (fun _ _ _ _ => False)
  accel_sound : ∀ k e e' A m (Q : Post t1),
    inv k m → denVOf env lkenv lps denE Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ ar m', inv k m' →
      (ar ≠ 0#64 → ∃ r', denVOf env lkenv lps denE Δ ar r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (ar, ()) m') →
    Γ "lk_tc_accel_dispatch" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)

/-- **Mutual-Induction Discharge of ALL `14` Cyclic Callees (`lkTcFull_calleeSound_discharge`):**
Constructs `TcFullCicCalleeSound` on the closed `102/102` cyclic environment
`Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext` directly from `lkTcFullCic_ind`! -/
theorem lkTcFull_calleeSound_discharge {env lkenv tc inv den M Γext}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M Γext)
    (hdI : TcLowerDeepInv env lkenv tc inv den Γext)
    (hdE : TcLowerDefEqInv env lkenv tc inv den Γext)
    (Δ : VLCtx) (lps : List LkName) :
    TcFullCicCalleeSound env lkenv lps Δ tc (fun k => inv Δ lps k) den.expr
      (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) where
  inferCore_sound := fun k _ _ _ _ _ _ hm hd hpre hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lean__tc_infer_type_core)
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS))
      ((lkTcFullCic_ind hmE hs hdI hdE k).cut.inferTypeCore_plain (Nat.le_refl k) hm hd hpre hQ)
  infer_sound := fun k _ _ _ _ hm hd hpre hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lk_tc_infer)
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS))
      ((lkTcFullCic_ind hmE hs hdI hdE k).lkInfer_ok (Nat.le_refl k) hm hd hpre hQ)
  ensureSortCore_sound := fun k _ _ _ _ _ _ _ hm hd heT hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lean__tc_ensure_sort_core)
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS))
      ((lkTcFullCic_ind hmE hs hdI hdE k).ensureSortCore_ok (Nat.le_refl k) hm hd heT
        fun ok r err m' hm' h => hQ ok r err m' hm' fun hok =>
          let ⟨uE, u', hduE, huL, hdeq⟩ := h hok
          ⟨u', lkLevelToVLevel_wf huL, ⟨.sort uE, hduE, .sort huL⟩, hdeq⟩)
  ensureSort_sound := fun k _ _ _ _ _ _ _ hm hd heT hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lean__tc_ensure_sort)
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS))
      ((lkTcFullCic_ind hmE hs hdI hdE k).ensureSort_ok (Nat.le_refl k) hm hd heT
        fun ok r err m' hm' h => hQ ok r err m' hm' fun hok =>
          let ⟨uE, u', hduE, huL, hdeq⟩ := h hok
          ⟨u', lkLevelToVLevel_wf huL, ⟨.sort uE, hduE, .sort huL⟩, hdeq⟩)
  isProp_sound := fun k _ _ _ _ hm hd hpre hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lk_tc_is_prop)
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS))
      ((lkTcFullCic_ind hmE hs hdI hdE k).lkIsProp_ok (Nat.le_refl k) hm hd hpre hQ)
  isUnitLike_sound := fun k _ _ _ _ _ _ hm hd htyT hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lean__tc_is_unit_like)
      (lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistS))
      ((lkTcFullCic_ind hmE hs hdI hdE k).isUnitLike_ok (Nat.le_refl k) hm hd htyT hQ)
  defEq_sound := fun k _ _ _ _ _ _ _ _ hm ha hb haT hbT hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lean__tc_is_def_eq)
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS))
      ((lkTcFullCic_ind hmE hs hdI hdE k).isDefEq_ok (Nat.le_refl k) hm ha hb haT hbT hQ)
  defEqCore_sound := fun k _ _ _ _ _ _ _ _ hm ha hb haT hbT hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lean__tc_is_def_eq_core)
      (lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistS))
      ((lkTcFullCic_ind hmE hs hdI hdE k).cut.isDefEqCore_ok (Nat.le_refl k) hm ha hb haT hbT hQ)
  whnf_sound := fun k _ _ _ _ _ _ hm ⟨eE, hdE', htrE⟩ heT hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lean__tc_whnf)
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS))
      ((lkTcFullCic_ind hmE hs hdI hdE k).whnf_ok (Nat.le_refl k) hm hdE' htrE heT hQ)
  lkWhnf_sound := fun k _ _ _ _ _ hm hd heT hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lk_tc_whnf)
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS))
      ((lkTcFullCic_ind hmE hs hdI hdE k).lkWhnf_ok (Nat.le_refl k) hm hd heT hQ)
  whnfCore_sound := fun k _ _ _ _ _ _ _ _ hm hd heT hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lean__tc_whnf_core)
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS))
      ((lkTcFullCic_ind hmE hs hdI hdE k).whnfCore_ok (Nat.le_refl k) hm hd heT
        fun ok r err m' hm' hr => hQ ok r err m' hm' fun hok =>
          let ⟨_, _, _, r', hdr, hdeq⟩ := hr hok; ⟨r', hdr, hdeq⟩)
  reduceNat_sound := fun k _ _ _ _ _ _ hm hd heT hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lean__tc_reduce_nat)
      (lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistS))
      (rank4_reduceNat hs hdI (lkTcFullCic_ind hmE hs hdI hdE k) (Nat.le_refl k) hm hd heT hQ)
  quotRec_sound := fun k _ _ _ _ _ _ hm hd heT hqi hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lean__tc_quot_reduce_rec)
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS))
      (rank4_quotRec hdI (lkTcFullCic_ind hmE hs hdI hdE k) (Nat.le_refl k) hm hd heT hqi hQ)
  inductRec_sound := fun k _ _ _ _ _ _ _ _ hm hd heT hQ =>
    lkTcFullRec_ofModuleRec_fn (fn := lean__tc_inductive_reduce_rec)
      (lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlistS))
      (rank7_inductRec hdI (lkTcFullCic_ind hmE hs hdI hdE k) (Nat.le_refl k) hm hd heT hQ)
  accel_sound := fun k e e' A m Q hm hd heT hQ =>
    lkTcFullRec_ofModuleRec_ext (ex := Extern.mk "lk_tc_accel_dispatch" t2 t1)
      (ext_mem_by_anyS _ (by decide)) (hs.accel_sound Δ lps k e e' A m Q hm hd heT hQ)

/-- **Candid Legacy Obstruction (`lkTcFull_legacy_inferCore_P_obstruction`):**
Proves why Wave 4c's legacy `EngineWpCore2.TcCicCalleeSound.inferCore_sound` (whose universal
quantifier `∀ P : Mem 64 → Prop, P m → ... P m'` permits pinning `tc->fuel` across
`lean__tc_infer_type_core`) cannot hold on ANY state `m` where `lean__tc_infer_type_core` enters
`scopedRecDepthEnter` with `fl ≠ 0#64` (because `scopedRecDepthEnter` genuinely decrements
`tc->fuel` from `fl` to `fl - 1#64`!). This is why `TcFullCicCalleeSound` replaces arbitrary `P`
with the fuel-aware invariant `inv`. -/
theorem lkTcFull_legacy_inferCore_P_obstruction {tc fl rd maxRd : BitVec 64}
    {R : Mem 64 → Prop} {m m1 : Mem 64} (hfl : fl ≠ 0#64)
    (hm : (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆ cell64 (tc + 64#64) fl ⋆ R) m)
    (hm1 : (cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆
      cell64 (tc + 64#64) (fl - 1#64) ⋆ R) m1) :
    let P : Mem 64 → Prop := fun mx => ∃ Rf, (cell64 (tc + 64#64) fl ⋆ Rf) mx
    P m ∧ ¬ P m1 := by
  refine ⟨⟨cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆ R, by fperm hm⟩, ?_⟩
  rintro ⟨Rf, hP1⟩
  have h1 : (cell64 (tc + 64#64) (fl - 1#64) ⋆
      (cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆ R)) m1 := by fperm hm1
  have heq : fl - 1#64 = fl := by
    have hl1 := loadVal_cell64 h1
    have hl2 := loadVal_cell64 hP1
    rw [hl1] at hl2
    exact Option.some.inj hl2
  have h1ne : fl.toNat ≠ 0 := fun hz => hfl (BitVec.eq_of_toNat_eq hz)
  have hlt := congrArg BitVec.toNat heq
  rw [BitVec.toNat_sub_of_le (show (1#64 : BitVec 64) ≤ fl from
    BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega))] at hlt
  simp only [BitVec.toNat_ofNat] at hlt
  omega

/-! ## 4. Unified `438`-Fn LIVE Mode-V `Func.wpRoInd` Soundness & `LkTcFullCicCert` -/

/-- Unified `438`-fn (`102` cyclic TypeChecker + `336` LIVE `LiveAccelWp`) `whnf` soundness! -/
theorem lkTcFullWithLive_whnf_sound_isDefEq {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {env lkenv tc inv den M}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M (lkTcFullLiveExtEnv Ψ Γrem))
    (hdI : TcLowerDeepInv env lkenv tc inv den (lkTcFullLiveExtEnv Ψ Γrem))
    (hdE : TcLowerDefEqInv env lkenv tc inv den (lkTcFullLiveExtEnv Ψ Γrem))
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {e : BitVec 64} {e' A : VExpr}
    {m : Mem 64} {X : XPost}
    (hm : inv Δ lps k m) (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A) :
    Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_whnf.body (tc, e, ()) m
      (fun (r, ()) m' => inv Δ lps k m' ∧
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A)) X :=
  sound_fn_withLive (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCic_ind hmE hs hdI hdE k).lkWhnf_ok (Nat.le_refl k) hm hd heT
      fun _ _ hm' h => ⟨hm', h⟩)

/-- Unified `438`-fn (`102` cyclic TypeChecker + `336` LIVE `LiveAccelWp`) `infer` soundness! -/
theorem lkTcFullWithLive_infer_sound_hasType {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {env lkenv tc inv den M}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M (lkTcFullLiveExtEnv Ψ Γrem))
    (hdI : TcLowerDeepInv env lkenv tc inv den (lkTcFullLiveExtEnv Ψ Γrem))
    (hdE : TcLowerDefEqInv env lkenv tc inv den (lkTcFullLiveExtEnv Ψ Γrem))
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {e : BitVec 64} {eE : LkExpr}
    {m : Mem 64} {X : XPost}
    (hm : inv Δ lps k m) (hd : den.expr e eE) (hpre : TcInferPre env lkenv lps Δ true eE) :
    Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_infer.body (tc, e, ()) m
      (fun (r, ()) m' => inv Δ lps k m' ∧
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r)) X :=
  sound_fn_withLive (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCic_ind hmE hs hdI hdE k).lkInfer_ok (Nat.le_refl k) hm hd hpre
      fun _ _ hm' h => ⟨hm', h⟩)

/-- Unified `438`-fn (`102` cyclic TypeChecker + `336` LIVE `LiveAccelWp`) `is_def_eq` soundness! -/
theorem lkTcFullWithLive_isDefEq_sound {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {env lkenv tc inv den M}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M (lkTcFullLiveExtEnv Ψ Γrem))
    (hdI : TcLowerDeepInv env lkenv tc inv den (lkTcFullLiveExtEnv Ψ Γrem))
    (hdE : TcLowerDefEqInv env lkenv tc inv den (lkTcFullLiveExtEnv Ψ Γrem))
    {k : Nat} {Δ : VLCtx} {lps : List LkName} {t s : BitVec 64} {t' s' A : VExpr}
    {m : Mem 64} {X : XPost}
    (hm : inv Δ lps k m) (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) :
    Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_is_def_eq.body (tc, t, s, ()) m
      (fun (res, ()) m' => inv Δ lps k m' ∧
        (res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A)) X :=
  sound_fn_withLive (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCic_ind hmE hs hdI hdE k).lkIsDefEq_ok (Nat.le_refl k) hm hdt hds htT hsT
      fun _ _ hm' h => ⟨hm', h⟩)

/-- Unified `438`-fn (`102` cyclic TypeChecker + `336` LIVE `LiveAccelWp`) `check` soundness
(untrusted `eE`, ZERO typing precondition, `den.lps lp lps` linked, `lparams` restored)! -/
theorem lkTcFullWithLive_check_sound {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {env lkenv tc inv den M}
    (hmE : TcEnvMeta env lkenv den.expr)
    (hs : TcLowerCicInv env lkenv tc inv den M (lkTcFullLiveExtEnv Ψ Γrem))
    (hdI : TcLowerDeepInv env lkenv tc inv den (lkTcFullLiveExtEnv Ψ Γrem))
    (hdE : TcLowerDefEqInv env lkenv tc inv den (lkTcFullLiveExtEnv Ψ Γrem))
    {k : Nat} {Δ : VLCtx} {lpsOld lps : List LkName} {e lp : BitVec 64} {eE : LkExpr}
    {m : Mem 64} {X : XPost}
    (hm : inv Δ lpsOld k m) (hd : den.expr e eE) (hdlp : den.lps lp lps) :
    Func.wpRoInd ro (lkTcFullWithLiveEnv Ψ Γrem) Ψ lk_tc_check.body (tc, e, lp, ()) m
      (fun (r, ()) m' => inv Δ lpsOld k m' ∧
        (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r)) X :=
  sound_fn_withLive (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistS)) X
    ((lkTcFullCic_ind hmE hs hdI hdE k).lkCheck_ok (Nat.le_refl k) hm hd hdlp
      fun _ _ hm' h => ⟨hm', h⟩)

/-- Mode-V `JitWpBackend` -> `LkWhnfAccelTopSpec` bridge paired with unified `438`-fn
`lkTcFullWithLiveEnv` (exact connection to `lk_tc_accel_dispatch_topSpec_of_jitWpBackend`)! -/
theorem lkTcFull_liveAccel_topSpec_of_jitWpBackend (ns : LkAccelNames)
    (emptyLctxCheck : LkEnv → LkExpr → LkExpr → Prop)
    (hCheck : ∀ env, LkEmptyLctxCheckContract ns env (emptyLctxCheck env))
    (B : JitWpBackend) :
    LkWhnfAccelTopSpec (lkVerifiedAccelKernel ns emptyLctxCheck B.toSoundInterp) :=
  lk_tc_accel_dispatch_topSpec_of_jitWpBackend ns emptyLctxCheck hCheck B

/-- Master architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`) certificate bundling
unified `102/102` cyclic `LkTcFullRecCert`, mutual induction `lkTcFullCic_ind`, callee-soundness
discharge `lkTcFull_calleeSound_discharge`, and all four clean top-level soundness theorems
(`whnf`, `infer`, `isDefEq`, `check`) with ZERO `TcCicCalleeSound` hypothesis! -/
structure LkTcFullCicCert : Prop where
  rec_cert : LkTcFullRecCert
  whnf_sound : ∀ {env lkenv tc inv den M Γext},
    TcEnvMeta env lkenv den.expr → TcLowerCicInv env lkenv tc inv den M Γext →
    TcLowerDeepInv env lkenv tc inv den Γext →
    TcLowerDefEqInv env lkenv tc inv den Γext →
    ∀ {k Δ lps e e' A m X}, inv Δ lps k m → denVOf env lkenv lps den.expr Δ e e' →
      env.HasType lps.length Δ.toVCtx e' A →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_whnf.body (tc, e, ()) m
        (fun (r, ()) m' => inv Δ lps k m' ∧
          (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
            env.IsDefEq lps.length Δ.toVCtx e' r' A)) X
  infer_sound : ∀ {env lkenv tc inv den M Γext},
    TcEnvMeta env lkenv den.expr → TcLowerCicInv env lkenv tc inv den M Γext →
    TcLowerDeepInv env lkenv tc inv den Γext →
    TcLowerDefEqInv env lkenv tc inv den Γext →
    ∀ {k Δ lps e eE m X}, inv Δ lps k m → den.expr e eE → TcInferPre env lkenv lps Δ true eE →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_infer.body (tc, e, ()) m
        (fun (r, ()) m' => inv Δ lps k m' ∧
          (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r)) X
  isDefEq_sound : ∀ {env lkenv tc inv den M Γext},
    TcEnvMeta env lkenv den.expr → TcLowerCicInv env lkenv tc inv den M Γext →
    TcLowerDeepInv env lkenv tc inv den Γext →
    TcLowerDefEqInv env lkenv tc inv den Γext →
    ∀ {k Δ lps t s t' s' A m X}, inv Δ lps k m →
      denVOf env lkenv lps den.expr Δ t t' → denVOf env lkenv lps den.expr Δ s s' →
      env.HasType lps.length Δ.toVCtx t' A →
      (∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts) →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_is_def_eq.body (tc, t, s, ()) m
        (fun (res, ()) m' => inv Δ lps k m' ∧
          (res = 1#32 → env.IsDefEq lps.length Δ.toVCtx t' s' A)) X
  check_sound : ∀ {env lkenv tc inv den M Γext},
    TcEnvMeta env lkenv den.expr → TcLowerCicInv env lkenv tc inv den M Γext →
    TcLowerDeepInv env lkenv tc inv den Γext →
    TcLowerDefEqInv env lkenv tc inv den Γext →
    ∀ {k Δ lpsOld lps e lp eE m X}, inv Δ lpsOld k m → den.expr e eE → den.lps lp lps →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_check.body (tc, e, lp, ()) m
        (fun (r, ()) m' => inv Δ lpsOld k m' ∧
          (r ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ eE r)) X
  callee_discharge : ∀ {env lkenv tc inv den M Γext},
    TcEnvMeta env lkenv den.expr → TcLowerCicInv env lkenv tc inv den M Γext →
    TcLowerDeepInv env lkenv tc inv den Γext →
    TcLowerDefEqInv env lkenv tc inv den Γext →
    ∀ Δ lps, TcFullCicCalleeSound env lkenv lps Δ tc (fun k => inv Δ lps k) den.expr
      (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
  live_top_spec : ∀ ns emptyLctxCheck,
    (∀ env, LkEmptyLctxCheckContract ns env (emptyLctxCheck env)) →
    ∀ B : JitWpBackend,
      LkWhnfAccelTopSpec (lkVerifiedAccelKernel ns emptyLctxCheck B.toSoundInterp)

theorem lkTcFullCicCert : LkTcFullCicCert where
  rec_cert := lkTcFullRecCert
  whnf_sound := @lkTcFull_whnf_sound_isDefEq
  infer_sound := @lkTcFull_infer_sound_hasType
  isDefEq_sound := @lkTcFull_isDefEq_sound
  check_sound := @lkTcFull_check_sound
  callee_discharge := @lkTcFull_calleeSound_discharge
  live_top_spec := lkTcFull_liveAccel_topSpec_of_jitWpBackend

end

private theorem lkTcFullSound_std3_bundle : True := by
  let _ := @lkTcFull_whnf_sound_isDefEq
  let _ := @lkTcFull_infer_sound_hasType
  let _ := @lkTcFull_isDefEq_sound
  let _ := @lkTcFull_check_sound
  let _ := @lkTcFull_ensureSort_sound_hasType
  let _ := @lkTcFull_ensureType_sound_hasType
  let _ := @lkTcFull_isProp_sound_prop
  let _ := @lkTcFull_isDefEqProofIrrel_sound
  let _ := @lkTcFull_isDefEqUnitLike_sound
  let _ := @lkTcFull_reduceRecursor_sound_isDefEq
  let _ := @lkTcFull_inferTypeCore_mvar_rejected
  let _ := @lkTcFull_calleeSound_discharge
  let _ := @lkTcFull_legacy_inferCore_P_obstruction
  let _ := @lkTcFullWithLive_whnf_sound_isDefEq
  let _ := @lkTcFullWithLive_infer_sound_hasType
  let _ := @lkTcFullWithLive_isDefEq_sound
  let _ := @lkTcFullWithLive_check_sound
  let _ := @lkTcFull_liveAccel_topSpec_of_jitWpBackend
  let _ := @lkTcFullCicCert
  trivial

#assert_std3 lkTcFullSound_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullSound
