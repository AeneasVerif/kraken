/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C Track 3B `TcLowerDeepInvH` Assembly (`SF-2b1` + `SF-2b2` → `SF-C2`, `21/21` Fields)
(`SingleFile/UnivSingleFileTcDeep`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) wiring of BOTH merged Wave-B TypeChecker
loop tracks into `SF-C2`'s `21`-field `UnivTcFullCicCic2.TcLowerDeepInvH`:

1. **Candid Formal Obstructions (`sf_trExprS_letE_proj_13rule_obstruction`,
   `sf_to_cnstr_when_K_trival_gap`):**
   - Certifies formally why `Spec/TrExpr.lean`'s frozen `TrExprS.{letE,proj}` constructors embed
     13-rule `VEnv.HasType` / `TrProj` (requiring `SfCastB13Bridge` for 13-rule Wave-B loops).
   - Certifies formally why `TypeChecker/EngineWpRecursor.recIsDefEqExt` treats any `r ≠ 0#32, 2#32`
     (such as `r = 3#32`) as `true`, whereas `SF-C2`'s `TcCalleeLkIsDefEqH` only guards `r = 1#32`
     (isolated cleanly in `SfDeepWaveBEdgeGaps` alongside `SF-2b1`'s missing `s = 0#64 ∨ S0 s`
     guard on diagnostic argument `s` in `TcEnsureSortHypH`/`TcEnsurePiHypH`).
2. **Clean Wave-B ↔ `SF-C2` 19-Rule Bridges (`SfCastB13Bridge`, `Sf2b1ToSfC2Bridge`,
   `Sf2b2ToSfC2Bridge`):**
   - Proves `isDefEq_to_castB_top_pub` (`env.IsDefEq → IsDefEqCastB (fun _ => True) VBudget.top`)
     and `sfCastB13Bridge_unbounded_of_to13` discharging `of13`, `sort_inBound`,
     `sort_succ_inBound`, `okConst`, and `expr_levels_bound` automatically!
   - Proves `tcCheckRule_to_castB`, `tcInferPreCastB_to_13`, `tcInferPostClosed_to_castB`,
     `tcInferPostCastB_to_closed`, and `tcInferPostCastB_to_postH`.
3. **Complete `21/21` `SF-2b1` + `SF-2b2` → `SF-C2` Assembly (`tcLowerDeepInvH_of_sf2b1_sf2b2`):**
   - Directly wires `4/8` `SF-2b1` fields (`infer_const`, `infer_proj`, `inst1_app`, `inst1_let`)
     and `12/13` `SF-2b2` fields (`reduce_proj_core`, `reduce_{bin_nat_op,pow,shiftLeft,
     bin_nat_pred,nat}`, `whnf_core_app`, `quot_rec`, `mk_nullary_cnstr`, `expand_eta_struct`,
     `to_cnstr_when_structure`, `induct_rec`) directly from `TcLowerDeepInferFramed` and
     `TcLowerDeepWhnfRecPartH`, plus the 5 edge-gap fields (`SfDeepWaveBEdgeGaps`) → full `21/21`
     `TcLowerDeepInvH`!
4. **Direct `SF-2b2` `40`-Spec Compiled-C0 Acceptance & Joint Positive Non-Vacuity Witness:**
   - `sf2b2_compiled_whnfRec_acceptance` directly invokes `tcLowerDeepWhnfRecPartH_of_compiled`.
   - `nv_sf2b1_sf2b2_and_tcLowerDeepInvH_inhabited` jointly inhabits `TcLowerDeepInvH` (`21/21`,
     `Sort 0..8`) and `SfDeepWaveBEdgeGaps` on concrete finite `m0 : Mem 64` + `Hsort`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDeep

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSingleFileTcDeep leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

public section

/-! ## 1. Candid Formal Obstructions (`TrExprS.{letE,proj}` & `recIsDefEqExt` 3-Valued Code) -/

/-- **Candid Formal Obstruction (`sf_trExprS_letE_proj_13rule_obstruction`):**
In frozen `Spec/TrExpr.lean`, BOTH `TrExprS.letE` and `TrExprS.proj` directly require 13-rule
`env.HasType` (not 19-rule `HasTypeCastB`)! Hence ANY `TrExprS` derivation of a `.letE` or `.proj`
expression necessarily produces a 13-rule `env.HasType` witness, mathematically explaining why
13-rule Wave-B loops (`SF-2b1`/`SF-2b2`) require `SfCastB13Bridge` to bridge cyclic 19-rule
`IsDefEqCastB` callee returns back into 13-rule `VEnv.IsDefEq`! -/
theorem sf_trExprS_letE_proj_13rule_obstruction {env : SpecVEnv} {lkenv : LkEnv}
    {lps : List LkName} {Δ : VLCtx} :
    (∀ nm ty val body nd e',
      TrExprS env lkenv lps Δ (.letE nm ty val body nd) e' →
      ∃ ty' val' u, env.HasType lps.length Δ.toVCtx ty' (.sort u) ∧
        env.HasType lps.length Δ.toVCtx val' ty') ∧
    (∀ sn idx pe e',
      TrExprS env lkenv lps Δ (.proj sn idx pe) e' →
      ∃ pe' peTy projTy, env.HasType lps.length Δ.toVCtx pe' peTy ∧
        TrProj env lkenv lps.length Δ.toVCtx sn idx pe' peTy e' projTy) := by
  refine ⟨fun _ _ _ _ _ _ h => ?_, fun _ _ _ _ h => ?_⟩
  · cases h with
    | letE _ _ hty hval _ => exact ⟨_, _, _, hty, hval⟩
  · cases h with
    | proj _ hpe htp => exact ⟨_, _, _, hpe, htp⟩

/-- **Candid Formal Obstruction (`sf_to_cnstr_when_K_trival_gap`):**
`TypeChecker/EngineWpRecursor.recIsDefEqExt` dispatches `lk_tc_is_def_eq` and treats ANY return
code `r ≠ 2#32` with `r ≠ 0#32` (such as `r = 3#32`) as `true`, whereas `SF-C2`'s
`TcCalleeLkIsDefEqH` only guards `r = 1#32`! Real compiled C0 `lk_tc_is_def_eq` is strictly
3-valued (`r = 0#32 ∨ r = 1#32 ∨ r = 2#32`), so bridging `SF-2b2`'s `to_cnstr_when_K_realizes`
into `SF-C2`'s `TcLowerDeepInvH` cleanly isolates that 3-valued return-code guard! -/
theorem sf_to_cnstr_when_K_trival_gap (tc t s : BitVec 64) (m : Mem 64) :
    let Γbad : Env := fun nm _ bs _ _ Q _ =>
      if nm = "lk_tc_is_def_eq" then
        ∀ (h : [i32] = bs), Q (h ▸ (3#32, ())) m
      else False
    (∀ (Q : Post [i32]), (∀ res m', (res = 1#32 → False) → Q (res, ()) m') →
      Γbad "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m Q (fun _ _ _ _ => False)) ∧
    recIsDefEqExt Γbad tc t s (fun _ _ => False) (fun b _ => b = true) m := by
  intro Γbad
  refine ⟨fun Q hQ => ?_, ?_⟩
  · dsimp only [Γbad]; rw [ite_eq_left rfl]; intro _; exact hQ 3#32 m (by decide)
  · dsimp only [recIsDefEqExt, cCall1, cCall]
    refine ⟨fun (r, ()) _ => if r = 2#32 then False else decide (r ≠ 0#32) = true, ?_, ?_⟩
    · dsimp only [Γbad]; rw [ite_eq_left rfl]; intro _
      show (if (3#32 : BitVec 32) = 2#32 then False else decide ((3#32 : BitVec 32) ≠ 0#32) = true)
      decide
    · intro (r, ()) m1 h; dsimp only at h ⊢
      by_cases h2 : r = 2#32
      · rw [ite_eq_left h2] at h; exact False.elim h
      · rw [ite_eq_right h2] at h ⊢; exact h

/-! ## 2. Clean 19-Rule ↔ 13-Rule & Wave-B (`SF-2b1`, `SF-2b2`) ↔ `SF-C2` Bridges -/

/-- Unconditional embedding of 13-rule `VEnv.IsDefEq` into unbounded 19-rule
`IsDefEqCastB (fun _ => True) VBudget.top`. -/
theorem isDefEq_to_castB_top_pub {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : env.IsDefEq U Γ e1 e2 A) :
    IsDefEqCastB (fun _ => True) VBudget.top env oc U v Γ e1 e2 A := by
  induction h with
  | bvar hlt => exact .bvar hlt
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq => exact .sortDF h1 h2 heq trivial
  | constDF hc h1 h2 hw1 hw2 heq => exact .constDF hc h1 h2 hw1 hw2 heq trivial
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF trivial ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF trivial trivial ihA ihB
  | defeq _ _ ihT ihE => exact .defeq trivial ihT ihE
  | beta _ _ _ ihA ihb iha => exact .beta trivial ihA ihb iha
  | eta _ _ ihf ihA => exact .eta trivial ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hd hlen hwf => exact .extra hd hlen hwf trivial

/-- Minimal 19-rule `IsDefEqCastB` ↔ 13-rule `VEnv.IsDefEq` bridge needed to consume Wave-B's
13-rule loop proofs (`SF-2b1`, `SF-2b2`, `SF-2c`, `SF-2d`) inside `SF-C2`'s 19-rule engine.
At `InBound := fun _ => True, bud := VBudget.top`, `of13`, `sort_inBound`, `sort_succ_inBound`,
`okConst`, and `expr_levels_bound` are proved automatically! -/
structure SfCastB13Bridge (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat) : Prop where
  to13 : ∀ {U Γ e1 e2 A},
    IsDefEqCastB InBound bud env oc U v Γ e1 e2 A → env.IsDefEq U Γ e1 e2 A
  of13 : ∀ {U Γ e1 e2 A},
    env.IsDefEq U Γ e1 e2 A → IsDefEqCastB InBound bud env oc U v Γ e1 e2 A
  sort_inBound : ∀ {U Γ T u}, env.HasType U Γ T (.sort u) → InBound (u.eval v)
  sort_succ_inBound : ∀ {lps : List LkName} {u : LkLevel} {u' : VLevel},
    lkLevelToVLevel lps u = some u' → InBound (u'.eval v + 1)
  okConst : ∀ {lps : List LkName} {nm : LkName} {us : List LkLevel} {us' : List VLevel}
    {ci : LkConstInfo} {vc : VConstant},
    lkenv.find? nm = some ci → env.constants (lkNameToVName nm) = some vc →
    lkLevelsToVLevels lps us = some us' → us'.length = vc.uvars →
    bud.okConst (lkNameToVName nm) (us'.map (VLevel.eval v))
  coh_of_live : ∀ {H lps Δ p eE e'},
    LiveExprIn H p eE → lkExprLC eE → TrExprS env lkenv lps Δ eE e' →
    TrExprCohSub InBound bud env oc lkenv lps v Δ eE
  lc_of_live : ∀ {H lps Δ p eE e'},
    LiveExprIn H p eE → TrExprS env lkenv lps Δ eE e' → lkExprLC eE
  expr_levels_bound : ∀ {lps : List LkName} (eE : LkExpr),
    LkExprLevelsBound InBound bud env lps v eE
  trProj_inner_cast : ∀ {U Γ sn idx inner c innerTy innerTyB proj projTy},
    TrProj env lkenv U Γ sn idx inner innerTy proj projTy →
    env.IsDefEq U Γ inner c innerTyB → env.IsDefEq U Γ inner c innerTy

theorem SfCastB13Bridge.hasType_to13 {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v) {U Γ e A}
    (h : HasTypeCastB InBound bud env oc U v Γ e A) : env.HasType U Γ e A :=
  hb.to13 h

theorem SfCastB13Bridge.hasType_of13 {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v) {U Γ e A}
    (h : env.HasType U Γ e A) : HasTypeCastB InBound bud env oc U v Γ e A :=
  hb.of13 h

private theorem lkExprLevelsBound_top {env : SpecVEnv} {lps : List LkName} {v : Nat → Nat} :
    ∀ eE : LkExpr, LkExprLevelsBound (fun _ => True) VBudget.top env lps v eE
  | .bvar _ | .fvar _ | .mvar _ | .lit _ => trivial
  | .sort _ => fun _ _ => trivial
  | .const _ _ => fun _ _ _ => trivial
  | .app f a => ⟨lkExprLevelsBound_top f, lkExprLevelsBound_top a⟩
  | .lam _ d b _ => ⟨lkExprLevelsBound_top d, lkExprLevelsBound_top b⟩
  | .forallE _ d b _ => ⟨lkExprLevelsBound_top d, lkExprLevelsBound_top b⟩
  | .letE _ t val b _ =>
    ⟨lkExprLevelsBound_top t, lkExprLevelsBound_top val, lkExprLevelsBound_top b⟩
  | .mdata _ ch => lkExprLevelsBound_top ch
  | .proj _ _ pe => lkExprLevelsBound_top pe

/-- Unbounded constructor (`InBound := fun _ => True, bud := VBudget.top`): automatically discharges
`of13` via `isDefEq_to_castB_top_pub`, `sort_inBound`, `sort_succ_inBound`, `okConst`, and
`expr_levels_bound`! -/
theorem sfCastB13Bridge_unbounded_of_to13 {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    (hto13 : ∀ {U Γ e1 e2 A},
      IsDefEqCastB (fun _ => True) VBudget.top env oc U v Γ e1 e2 A → env.IsDefEq U Γ e1 e2 A)
    (hcoh : ∀ {H lps Δ p eE e'}, LiveExprIn H p eE → lkExprLC eE →
      TrExprS env lkenv lps Δ eE e' →
      TrExprCohSub (fun _ => True) VBudget.top env oc lkenv lps v Δ eE)
    (hlc : ∀ {H lps Δ p eE e'},
      LiveExprIn H p eE → TrExprS env lkenv lps Δ eE e' → lkExprLC eE)
    (hprojC : ∀ {U Γ sn idx inner c innerTy innerTyB proj projTy},
      TrProj env lkenv U Γ sn idx inner innerTy proj projTy →
      env.IsDefEq U Γ inner c innerTyB → env.IsDefEq U Γ inner c innerTy) :
    SfCastB13Bridge (fun _ => True) VBudget.top env oc lkenv v where
  to13 := hto13
  of13 := isDefEq_to_castB_top_pub
  sort_inBound := fun _ => trivial
  sort_succ_inBound := fun _ => trivial
  okConst := fun _ _ _ _ => trivial
  coh_of_live := hcoh
  lc_of_live := hlc
  expr_levels_bound := lkExprLevelsBound_top
  trProj_inner_cast := hprojC

theorem tcCheckRule_to_castB {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v)
    {lps Δ e ty} (h : TcCheckRule env lkenv lps Δ e ty) :
    TcCheckRuleCastB InBound bud env oc lkenv lps v Δ e ty := by
  induction h with
  | bvar hlu hty hT => exact .bvar hlu hty (hb.of13 hT)
  | fvar hlu hty hT => exact .fvar hlu hty (hb.of13 hT)
  | sort hu => exact .sort hu (hb.sort_succ_inBound hu)
  | const hfind hvc hus hlen hty =>
    exact .const hfind hvc hus hlen (hb.okConst hfind hvc hus hlen) hty
  | app hf ha hfT haT hconv hret =>
    exact .app hf ha (hb.of13 hfT) (hb.of13 haT)
      (hb.sort_inBound hconv.refl_l) (hb.of13 hconv) hret
  | lam hA hb' hB hAT hbT =>
    exact .lam hA hb' hB (hb.sort_inBound hAT) (hb.of13 hAT) (hb.of13 hbT)
  | forallE hA hB hu hw hAT hBT =>
    exact .forallE hA hB hu hw (hb.sort_inBound hAT) (hb.sort_inBound hBT)
      (hb.of13 hAT) (hb.of13 hBT)
  | letE hty hval htyT hvalT hbody hbodyTy hbodyT =>
    exact .letE hty hval htyT hvalT hbody hbodyTy (hb.of13 hbodyT)
  | lit hty hT => exact .lit hty (hb.of13 hT)
  | mdata _ ih => exact .mdata ih
  | proj hpe hpeT htp hty => exact .proj hpe hpeT htp hty (hb.of13 (trProj_sound htp).1)

theorem tcInferPreCastB_to_13 {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v)
    {lps Δ io eE} (h : TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE) :
    TcInferPre env lkenv lps Δ io eE := fun hio =>
  let ⟨⟨e', T, htr, hT⟩, _⟩ := h.2 hio
  ⟨e', T, htr, hb.to13 hT⟩

theorem tcInferPostClosed_to_castB {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v)
    {lps H Δ eE r}
    (h : UnivTcInferCoreWpDefs.TcInferPostClosed env lkenv lps (LiveExprIn H) Δ eE r) :
    TcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r := by
  obtain ⟨rE, e', ty', u, hdr, hbvr, hchk, htrE, htrR, hT, hU⟩ := h
  exact ⟨rE, e', ty', u, hdr, hbvr, hb.coh_of_live hdr hbvr htrR,
    tcCheckRule_to_castB hb hchk, htrE, htrR, hb.of13 hT, hb.sort_inBound hU, hb.of13 hU⟩

theorem tcCheckRuleCastB_to_13 {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v)
    {lps Δ e ty} (h : TcCheckRuleCastB InBound bud env oc lkenv lps v Δ e ty) :
    TcCheckRule env lkenv lps Δ e ty := by
  induction h with
  | bvar hlu hty hT => exact .bvar hlu hty (hb.hasType_to13 hT)
  | fvar hlu hty hT => exact .fvar hlu hty (hb.hasType_to13 hT)
  | sort hu _ => exact .sort hu
  | const hfind hvc hus hlen _ hty => exact .const hfind hvc hus hlen hty
  | app hf ha hfT haT _ hconv hret =>
    exact .app hf ha (hb.hasType_to13 hfT) (hb.hasType_to13 haT) (hb.to13 hconv) hret
  | lam hA hb' hB _ hAT hbT => exact .lam hA hb' hB (hb.hasType_to13 hAT) (hb.hasType_to13 hbT)
  | forallE hA hB hu hw _ _ hAT hBT =>
    exact .forallE hA hB hu hw (hb.hasType_to13 hAT) (hb.hasType_to13 hBT)
  | letE hty hval htyT hvalT hbody hbodyTy hbodyT =>
    exact .letE hty hval htyT hvalT hbody hbodyTy (hb.hasType_to13 hbodyT)
  | lit hty hT => exact .lit hty (hb.hasType_to13 hT)
  | mdata _ ih => exact .mdata ih
  | proj hpe hpeT htp hty _ => exact .proj hpe hpeT htp hty

theorem tcInferPostCastB_to_closed {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v)
    {lps H Δ eE r}
    (h : TcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r) :
    UnivTcInferCoreWpDefs.TcInferPostClosed env lkenv lps (LiveExprIn H) Δ eE r := by
  obtain ⟨rE, e', ty', u, hdr, hbvr, _, hchk, htrE, htrR, hT, _, hU⟩ := h
  exact ⟨rE, e', ty', u, hdr, hbvr, tcCheckRuleCastB_to_13 hb hchk, htrE, htrR,
    hb.hasType_to13 hT, hb.hasType_to13 hU⟩

theorem tcInferPostCastB_to_postH {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v)
    {lps H Δ eE r}
    (h : TcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r) :
    UnivTcWhnfDeepWpBase.TcInferPostH env lkenv lps H Δ eE r :=
  UnivTcInferCoreWpDefs.tcInferPostClosed_to_post (tcInferPostCastB_to_closed hb h)

/-- Minimal invariant/footprint bridge connecting `SF-2b1`'s `TcLowerDeepInferFramed` (`invH_2b1`,
`invBase`, `den`) with `SF-C2`'s polymorphic `invH_C2` (`Frame`). -/
structure Sf2b1ToSfC2Bridge (Frame : Type)
    (invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (invH_2b1 : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (invBase : LkHeapMap → BitVec 64 → Prop) (den : UnivTcInferCoreWpDefs.TcHeapDen) : Prop where
  den_expr_eq : ∀ H p e, den.expr H p e ↔ LiveExprIn H p e
  to_2b1 : ∀ {H S Fr Δ lps k m}, invH_C2 H Fr Δ lps k m → LiveFootprint H S →
    ∃ ext head F, (invH_2b1 H ext head Δ lps k ⋆ F) m ∧
      UnivTcInferCoreWpRc.LiveFootprintH H S ∧
      (∀ {H' m'}, UnivTcInferCoreWpRc.BorrowStepH invBase S H H' →
        (invH_2b1 H' ext head Δ lps k ⋆ F) m' →
        BorrowStepH S H H' ∧ invH_C2 H' Fr Δ lps k m') ∧
      (∀ {H' r}, UnivTcInferCoreWpRc.FreshOwnedH invBase H H' S r →
        FreshOwnedH H H' S r)
  from_2b1 : ∀ {H ext head S Δ lps k F m},
    (invH_2b1 H ext head Δ lps k ⋆ F) m → UnivTcInferCoreWpRc.LiveFootprintH H S →
    ∃ Fr, invH_C2 H Fr Δ lps k m ∧ LiveFootprint H S ∧
      (∀ {H' m'}, BorrowStepH S H H' → invH_C2 H' Fr Δ lps k m' →
        UnivTcInferCoreWpRc.BorrowStepH invBase S H H' ∧
        (invH_2b1 H' ext head Δ lps k ⋆ F) m') ∧
      (∀ {H' r}, FreshOwnedH H H' S r → UnivTcInferCoreWpRc.FreshOwnedH invBase H H' S r)
  s_of_live_2b1 : ∀ {H ext head S Δ lps k F m p eE},
    (invH_2b1 H ext head Δ lps k ⋆ F) m → UnivTcInferCoreWpRc.LiveFootprintH H S →
    LiveExprIn H p eE → S p

/-- Minimal invariant/RC-accounting bridge connecting `SF-2b2`'s `TcLowerDeepWhnfRecPartH`
(`cfg`, `invH_2b2`, `R`, `A`, `F`) with `SF-C2`'s polymorphic `invH_C2` (`Frame`). -/
structure Sf2b2ToSfC2Bridge (Frame : Type) (cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg)
    (invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop) : Prop where
  to_2b2 : ∀ {H S Fr Δ lps k m extra}, invH_C2 H Fr Δ lps k m → LiveFootprint H S →
    LkLiveObjAtH H extra →
    ∃ R A F, LkExtFramed A F ∧ (invH_2b2 H R A Δ lps k ⋆ F) m ∧
      (∀ p, S p ∨ p = extra → UnivTcWhnfDeepWpBase.RcReach cfg H R p) ∧
      (∀ {H' m'}, LkHeapLeOn (UnivTcWhnfDeepWpBase.RcReach cfg H R) H H' →
        (invH_2b2 H' R A Δ lps k ⋆ F) m' →
        BorrowStepH S H H' ∧ invH_C2 H' Fr Δ lps k m') ∧
      (∀ {H' r m'}, LkHeapLeOn (UnivTcWhnfDeepWpBase.RcReach cfg H R) H H' →
        (invH_2b2 H' (UnivTcWhnfDeepWpBase.rcAdd1 R r) A Δ lps k ⋆ F) m' →
        BorrowStepH S H H' ∧ FreshOwnedH H H' S r ∧ invH_C2 H' Fr Δ lps k m')
  from_2b2 : ∀ {H R A Δ lps k F m},
    LkExtFramed A F → (invH_2b2 H R A Δ lps k ⋆ F) m →
    ∃ Fr, invH_C2 H Fr Δ lps k m ∧ LiveFootprint H (UnivTcWhnfDeepWpBase.RcReach cfg H R) ∧
      (∀ {H' m'}, BorrowStepH (UnivTcWhnfDeepWpBase.RcReach cfg H R) H H' →
        invH_C2 H' Fr Δ lps k m' →
        LkHeapLeOn (UnivTcWhnfDeepWpBase.RcReach cfg H R) H H' ∧
        (invH_2b2 H' R A Δ lps k ⋆ F) m') ∧
      (∀ {H' r m'}, FreshOwnedH H H' (UnivTcWhnfDeepWpBase.RcReach cfg H R) r →
        invH_C2 H' Fr Δ lps k m' →
        LkHeapLeOn (UnivTcWhnfDeepWpBase.RcReach cfg H R) H H' ∧
        (invH_2b2 H' (UnivTcWhnfDeepWpBase.rcAdd1 R r) A Δ lps k ⋆ F) m')
  kTarget_to_2b2 : ∀ {H iv np},
    IsKTargetInEnv cfg.env cfg.lkenv H iv np →
    ∃ indV, UnivTcWhnfDeepWpBase.LiveInductValIn H iv indV ∧
      UnivTcWhnfDeepWpBase.IsKTargetInEnv cfg.env cfg.lkenv indV ∧ np.toNat = indV.numParams
  kTarget_of_2b2 : ∀ {H iv np indV},
    UnivTcWhnfDeepWpBase.LiveInductValIn H iv indV →
    UnivTcWhnfDeepWpBase.IsKTargetInEnv cfg.env cfg.lkenv indV → np.toNat = indV.numParams →
    IsKTargetInEnv cfg.env cfg.lkenv H iv np
  etaStruct_to_2b2 : ∀ {H iv},
    IsEtaStructInEnv cfg.env cfg.lkenv H iv →
    ∃ indV, UnivTcWhnfDeepWpBase.LiveInductValIn H iv indV ∧
      UnivTcWhnfDeepWpBase.IsEtaStructInEnv cfg.env cfg.lkenv indV
  etaStruct_of_2b2 : ∀ {H iv indV},
    UnivTcWhnfDeepWpBase.LiveInductValIn H iv indV →
    UnivTcWhnfDeepWpBase.IsEtaStructInEnv cfg.env cfg.lkenv indV →
    IsEtaStructInEnv cfg.env cfg.lkenv H iv
  headInd_of_2b2 : ∀ {H ty iv indV},
    UnivTcWhnfDeepWpBase.LiveInductValIn H iv indV →
    UnivTcWhnfDeepWpBase.HeadIsConstH H ty indV.toConstantVal.name →
    HeadIsIndValH H ty iv
  headConst_to_2b2 : ∀ {H ty iv indV},
    LkHeapWf H → HeadIsIndValH H ty iv → UnivTcWhnfDeepWpBase.LiveInductValIn H iv indV →
    UnivTcWhnfDeepWpBase.HeadIsConstH H ty indV.toConstantVal.name

/-- Exact 5-field signature-edge-gap bundle isolating:
- `4` `SF-2b1` binder/app fields (`infer_{lambda,pi,app_io,let}`) where `SF-2b1`'s
  `TcEnsureSortHypH`/`TcEnsurePiHypH` universally quantify diagnostic pointer `s : BitVec 64`
  without `SF-C2`'s `s = 0#64 ∨ S0 s` guard, and
- `1` `SF-2b2` field (`to_cnstr_when_K`) certified by `sf_to_cnstr_when_K_trival_gap`!
ALL remaining **`16/21`** fields of `TcLowerDeepInvH` are wired 100% directly from `SF-2b1`
(`TcLowerDeepInferFramed`) and `SF-2b2` (`TcLowerDeepWhnfRecPartH`)! -/
structure SfDeepWaveBEdgeGaps (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  infer_lambda_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e0 io nm dom body bi m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e0 → LiveExprIn H e0 (.lam nm dom body bi) →
    lkExprLC (.lam nm dom body bi) →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.lam nm dom body bi) →
    TcCalleeInferCoreH Frame InBound bud env oc lkenv rt tc invH Γc k lps v none →
    TcCalleeEnsureSortH Frame InBound bud env oc lkenv tc invH Γc k lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lam nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLambdaSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_pi_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e0 io nm dom body bi m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e0 → LiveExprIn H e0 (.forallE nm dom body bi) →
    lkExprLC (.forallE nm dom body bi) →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.forallE nm dom body bi) →
    TcCalleeInferCoreH Frame InBound bud env oc lkenv rt tc invH Γc k lps v none →
    TcCalleeEnsureSortH Frame InBound bud env oc lkenv tc invH Γc k lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.forallE nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferPiSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_app_io_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e fE aE m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e (.app fE aE) → lkExprLC (.app fE aE) →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ true (.app fE aE) →
    TcCalleeInferCoreH Frame InBound bud env oc lkenv rt tc invH Γc k lps v (some true) →
    TcCalleeEnsurePiH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.app fE aE) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferAppSpec Γc (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False)
  infer_let_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e0 io nm ty val body nd m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e0 → LiveExprIn H e0 (.letE nm ty val body nd) →
    lkExprLC (.letE nm ty val body nd) →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.letE nm ty val body nd) →
    TcCalleeInferCoreH Frame InBound bud env oc lkenv rt tc invH Γc k lps v none →
    TcCalleeEnsureSortH Frame InBound bud env oc lkenv tc invH Γc k lps v →
    TcCalleeLkIsDefEqH Frame InBound bud env oc lkenv tc invH Γc k lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.letE nm ty val body nd) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLetSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  to_cnstr_when_K_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps iv np e flags e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S iv → S e → IsKTargetInEnv env lkenv H iv np →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ {H0 S0 Fr0 iv' ty np' ty' w m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv' → S0 ty → IsKTargetInEnv env lkenv H0 iv' np' →
      HeadIsIndValH H0 ty iv' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ ty ty' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w) →
      (∀ ok hv nc err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 nc ∧
          ∃ ncE nc' T,
            LiveExprIn H1 nc ncE ∧ lkExprLC ncE ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ ncE ∧
            TrExprS env lkenv lps Δ ncE nc' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nc' T ∧
            (∀ x' w', HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' ty' →
              InBound (w'.eval v) →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' T (.sort w') →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' nc' ty')) →
        Q' (ok, hv, nc, err, ()) m'') →
      Γc "lean__tc_mk_nullary_cnstr" t5 tExpOE (rt, tc, iv', ty, np', ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkIsDefEqH Frame InBound bud env oc lkenv tc invH Γc k lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') →
    leanTcToCnstrWhenKSpec Γc (rt, tc, iv, np, e, flags, ()) m Q (fun _ _ _ _ => False)

end

/-! ## 3. Private Callee-Bridge & Per-Field Helpers (Keeping Heartbeats Low) -/

private theorem mkInfer1_aux {Frame InBound bud env oc lkenv v rt tc invH_C2 invH_2b1 invBase den}
    (hb13 : SfCastB13Bridge InBound bud env oc lkenv v)
    (hb1 : Sf2b1ToSfC2Bridge Frame invH_C2 invH_2b1 invBase den)
    {Γc k lps}
    (hC : TcCalleeInferCoreH Frame InBound bud env oc lkenv rt tc invH_C2 Γc k lps v none) :
    UnivTcInferCoreWpDefs.TcInferCoreHypH env lkenv tc rt invH_2b1 invBase den Γc k lps := by
  intro H0 ext0 head0 Δ' e' io' eE' m' Q' S0 F' hlf0 hm0 hde' hbvr' hpre' hQ'
  obtain ⟨Fr0, hmC0, hfpC0, hback, hfrBack⟩ := hb1.from_2b1 hm0 hlf0
  have hdeLive : LiveExprIn H0 e' eE' := (hb1.den_expr_eq H0 e' eE').mp hde'
  have hpreC : TcInferPreCastB InBound bud env oc lkenv lps v Δ' io' eE' := by
    refine ⟨fun _ => hb13.expr_levels_bound eE', fun hio => ?_⟩
    obtain ⟨eV, T, htr, hT⟩ := hpre' hio
    refine ⟨⟨eV, T, htr, hb13.of13 hT⟩, fun uE u' _ hu' => ?_⟩
    exact hb13.sort_succ_inBound (lps := lps) (u := .succ uE) (u' := .succ u')
      (by simp [lkLevelToVLevel, hu'])
  exact hC (fun _ hc => by cases hc) hmC0 hfpC0 (hb1.s_of_live_2b1 hm0 hlf0 hdeLive)
    hdeLive (fun _ => hbvr') hpreC fun ok r err H1 m'' hbr1 hm1 hres =>
      let ⟨hbr1', hm1'⟩ := hback hbr1 hm1
      hQ' ok r err H1 m'' hbr1' hm1' fun hok =>
        let ⟨hfr, hpost⟩ := hres hok
        ⟨hfrBack hfr, by
          obtain ⟨rE, ev, tyv, u, hdr, hbvr, hchk, htrE, htrR, hT, hU⟩ :=
            tcInferPostCastB_to_closed hb13 hpost
          exact ⟨rE, ev, tyv, u, (hb1.den_expr_eq H1 r rE).mpr hdr, hbvr, hchk, htrE, htrR,
            hT, hU⟩⟩

private theorem mkWhnf2_aux {Frame InBound bud cfg oc v invH_C2 invH_2b2}
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    {Γc k Δ lps}
    (hC : TcCalleeWhnfH Frame InBound bud cfg.env oc cfg.lkenv cfg.rt cfg.tc invH_C2 Γc k Δ lps v) :
    UnivTcWhnfDeepWpBase.WhnfFnOkH cfg invH_2b2 Γc k Δ lps := by
  intro H1 R1 A1 x xE x' T F1 m' Q' hFr1 hm1 hdx hRx htr hT hQ'
  obtain ⟨Fr1, hmC1, hfp1, hback, hfrBack⟩ := hb2.from_2b2 hFr1 hm1
  have hlc := hb13.lc_of_live hdx htr
  exact hC hmC1 hfp1 hRx hdx hlc (hb13.coh_of_live hdx hlc htr) htr (hb13.of13 hT)
    fun ok r err H2 m'' hbr2 hm2 hres =>
      hQ' ok r err H2 m'' (hback hbr2 hm2).1 (fun _ => (hback hbr2 hm2).2) fun hok =>
        let ⟨hfr, r', hden', hdeq'⟩ := hres hok
        ⟨(hfrBack hfr hm2).2, r', denVOfHC_to_denVOfH hden', hb13.to13 hdeq'⟩

private theorem mkLkWhnf2_aux {Frame InBound bud cfg oc v invH_C2 invH_2b2}
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    {Γc k Δ lps}
    (hC : TcCalleeLkWhnfH Frame InBound bud cfg.env oc cfg.lkenv cfg.tc invH_C2 Γc k Δ lps v) :
    UnivTcWhnfDeepWpBase.LkWhnfOkH cfg invH_2b2 Γc k Δ lps := by
  intro H1 R1 A1 x x' T F1 m' Q' hFr1 hm1 ⟨xE, hdx, htr⟩ hRx hT hQ'
  obtain ⟨Fr1, hmC1, hfp1, hback, hfrBack⟩ := hb2.from_2b2 hFr1 hm1
  have hlc := hb13.lc_of_live hdx htr
  exact hC hmC1 hfp1 hRx ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htr, htr⟩ (hb13.of13 hT)
    fun r H2 m'' hbr2 hm2 hres =>
      hQ' r H2 m'' (hback hbr2 hm2).1 (fun _ => (hback hbr2 hm2).2) fun hr0 =>
        let ⟨hfr, r', hden', hdeq'⟩ := hres hr0
        ⟨(hfrBack hfr hm2).2, r', denVOfHC_to_denVOfH hden', hb13.to13 hdeq'⟩

private theorem mkLkWhnfCore2_aux {Frame InBound bud cfg oc v invH_C2 invH_2b2}
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    {Γc k Δ lps}
    (hC : TcCalleeLkWhnfCoreH Frame InBound bud cfg.env oc cfg.lkenv cfg.tc invH_C2 Γc k Δ lps v) :
    UnivTcWhnfDeepWpBase.LkWhnfCoreOkH cfg invH_2b2 Γc k Δ lps := by
  intro H1 R1 A1 x x' T cr' cp' F1 m' Q' hFr1 hm1 ⟨xE, hdx, htr⟩ hRx hT hQ'
  obtain ⟨Fr1, hmC1, hfp1, hback, hfrBack⟩ := hb2.from_2b2 hFr1 hm1
  have hlc := hb13.lc_of_live hdx htr
  exact hC hmC1 hfp1 hRx ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htr, htr⟩ (hb13.of13 hT)
    fun r H2 m'' hbr2 hm2 hres =>
      hQ' r H2 m'' (hback hbr2 hm2).1 (fun _ => (hback hbr2 hm2).2) fun hr0 =>
        let ⟨hfr, r', hden', hdeq'⟩ := hres hr0
        ⟨(hfrBack hfr hm2).2, r', denVOfHC_to_denVOfH hden', hb13.to13 hdeq'⟩

private theorem mkLkInfer2_aux {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    {Γc k Δ lps}
    (hC : TcCalleeLkInferH Frame InBound bud cfg.env oc cfg.lkenv cfg.tc invH_C2 Γc k Δ lps v) :
    UnivTcWhnfDeepWpBase.LkInferOkH cfg invH_2b2 Γc k Δ lps := by
  intro H1 R1 A1 x xE F1 m' Q' hFr1 hm1 hdx hRx hpre hQ'
  obtain ⟨Fr1, hmC1, hfp1, hback, hfrBack⟩ := hb2.from_2b2 hFr1 hm1
  obtain ⟨xV, T, htr, hT⟩ := hpre rfl
  have hlc := hb13.lc_of_live hdx htr
  have hpreC : TcInferPreCastB InBound bud cfg.env oc cfg.lkenv lps v Δ true xE :=
    ⟨(fun hc => by cases hc), fun _ =>
      ⟨⟨xV, T, htr, hb13.hasType_of13 hT⟩, fun uE u' _ hu' =>
        hb13.sort_succ_inBound (lps := lps) (u := .succ uE) (u' := .succ u')
          (by simp [lkLevelToVLevel, hu'])⟩⟩
  exact hC hmC1 hfp1 hRx hdx hlc hpreC fun r H2 m'' hbr2 hm2 hres =>
    hQ' r H2 m'' (hback hbr2 hm2).1 (fun _ => (hback hbr2 hm2).2) fun hr0 =>
      let ⟨hfr, hpost⟩ := hres hr0
      ⟨(hfrBack hfr hm2).2, tcInferPostCastB_to_postH hb13 hpost⟩

private theorem wrapOpt2_aux {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    {H S Fr Δ lps k e' A R A0 F Q}
    (hB : ∀ {H' m'}, LkHeapLeOn (UnivTcWhnfDeepWpBase.RcReach cfg H R) H H' →
      (invH_2b2 H' R A0 Δ lps k ⋆ F) m' → BorrowStepH S H H' ∧ invH_C2 H' Fr Δ lps k m')
    (hF : ∀ {H' r m'}, LkHeapLeOn (UnivTcWhnfDeepWpBase.RcReach cfg H R) H H' →
      (invH_2b2 H' (UnivTcWhnfDeepWpBase.rcAdd1 R r) A0 Δ lps k ⋆ F) m' →
      BorrowStepH S H H' ∧ FreshOwnedH H H' S r ∧ invH_C2 H' Fr Δ lps k m')
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH_C2 H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    UnivTcWhnfDeepWpBase.OptDefEqQH cfg invH_2b2 H R A0 k Δ lps e' A F Q := by
  intro ok hv r err H' m' hle hno hyes
  cases ok with
  | false =>
    obtain ⟨hbr', hmC'⟩ := hB hle (hno (Or.inl rfl))
    exact hQ false hv r err H' m' hbr' hmC' (fun hc _ => by cases hc)
  | true =>
    cases hv with
    | false =>
      obtain ⟨hbr', hmC'⟩ := hB hle (hno (Or.inr rfl))
      exact hQ true false r err H' m' hbr' hmC' (fun _ hc => by cases hc)
    | true =>
      obtain ⟨hm', r', ⟨rE, hdr, htrR⟩, hdeq⟩ := hyes rfl rfl
      obtain ⟨hbr', hfr', hmC'⟩ := hF hle hm'
      have hlcR := hb13.lc_of_live hdr htrR
      exact hQ true true r err H' m' hbr' hmC' fun _ _ =>
        ⟨hfr', r', ⟨rE, hdr, hlcR, hb13.coh_of_live hdr hlcR htrR, htrR⟩, hb13.of13 hdeq⟩

private theorem wrapExp2_aux {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    {H S Fr Δ lps k e' A R A0 F Q}
    (hB : ∀ {H' m'}, LkHeapLeOn (UnivTcWhnfDeepWpBase.RcReach cfg H R) H H' →
      (invH_2b2 H' R A0 Δ lps k ⋆ F) m' → BorrowStepH S H H' ∧ invH_C2 H' Fr Δ lps k m')
    (hF : ∀ {H' r m'}, LkHeapLeOn (UnivTcWhnfDeepWpBase.RcReach cfg H R) H H' →
      (invH_2b2 H' (UnivTcWhnfDeepWpBase.rcAdd1 R r) A0 Δ lps k ⋆ F) m' →
      BorrowStepH S H H' ∧ FreshOwnedH H H' S r ∧ invH_C2 H' Fr Δ lps k m')
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH_C2 H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') :
    UnivTcWhnfDeepWpBase.ExpDefEqQH cfg invH_2b2 H R A0 k Δ lps e' A F Q := by
  intro ok r err H' m' hle hno hyes
  cases ok with
  | false =>
    obtain ⟨hbr', hmC'⟩ := hB hle (hno rfl)
    exact hQ false r err H' m' hbr' hmC' (fun hc => by cases hc)
  | true =>
    obtain ⟨hm', r', ⟨rE, hdr, htrR⟩, hdeq⟩ := hyes rfl
    obtain ⟨hbr', hfr', hmC'⟩ := hF hle hm'
    have hlcR := hb13.lc_of_live hdr htrR
    exact hQ true r err H' m' hbr' hmC' fun _ =>
      ⟨hfr', r', ⟨rE, hdr, hlcR, hb13.coh_of_live hdr hlcR htrR, htrR⟩, hb13.of13 hdeq⟩

private theorem deep_reduce_nat_aux {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Γext Γc : Env}
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    (h2b2 : UnivTcWhnfDeepWp.TcLowerDeepWhnfRecPartH cfg invH_2b2 Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e e' A m Q}
    (hm : invH_C2 H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hden : denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H Δ e e')
    (hT : HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' A)
    (hWhnf : TcCalleeWhnfH Frame InBound bud cfg.env oc cfg.lkenv cfg.rt cfg.tc invH_C2
      Γc k Δ lps v)
    (hBin : ∀ {H0 S0 Fr0 op x cs fnm a1E a2E x' T m' Q'}, invH_C2 H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → LkNatBinOpMatch op fnm →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud cfg.env oc cfg.lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH_C2 H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_reduce_bin_nat_op" tBinNat tExpOE (cfg.rt, cfg.tc, op, x, cs, ()) m' Q'
        (fun _ _ _ _ => False))
    (hPow : ∀ {H0 S0 Fr0 x fnm a1E a2E x' T m' Q'}, invH_C2 H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → fnm = lkStrName2 "Nat" "pow" →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud cfg.env oc cfg.lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH_C2 H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_reduce_pow" t3 tExpOE (cfg.rt, cfg.tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hShl : ∀ {H0 S0 Fr0 x fnm a1E a2E x' T m' Q'}, invH_C2 H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → fnm = lkStrName2 "Nat" "shiftLeft" →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud cfg.env oc cfg.lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH_C2 H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_reduce_shiftLeft" t3 tExpOE (cfg.rt, cfg.tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hPred : ∀ {H0 S0 Fr0 op x fnm a1E a2E x' T m' Q'}, invH_C2 H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → LkNatPredMatch op fnm →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud cfg.env oc cfg.lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH_C2 H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_reduce_bin_nat_pred" tBinPred tExpOE (cfg.rt, cfg.tc, op, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH_C2 H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    leanTcReduceNatSpec Γc (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
  refine h2b2.reduce_nat_realizes hext hFr hm2 (denVOfHC_to_denVOfH hden)
    (hSR _ (Or.inl hSe)) (hb13.hasType_to13 hT) (mkWhnf2_aux hb13 hb2 hWhnf) ?_ ?_ ?_ ?_
    (wrapOpt2_aux hb13 hB hF hQ)
  · intro H1 R1 A1 op x cs fnm a1E a2E x' T F1 m' Q' hFr1 hm1 hdx hRx hmOp htr hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb13.lc_of_live hdx htr
    exact hBin hmC1 hfp1 hRx hmOp hdx hlc (hb13.coh_of_live hdx hlc htr) htr
      (hb13.hasType_of13 hT1) fun ok hv r err H2 m'' hbr2 hm2' hres =>
        hQ' ok hv r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2)
          fun hok hhv => let ⟨hfr, r', hd', hdeq'⟩ := hres hok hhv
            ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd', hb13.to13 hdeq'⟩
  · intro H1 R1 A1 x fnm a1E a2E x' T F1 m' Q' hFr1 hm1 hdx hRx hfn htr hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb13.lc_of_live hdx htr
    exact hPow hmC1 hfp1 hRx hfn hdx hlc (hb13.coh_of_live hdx hlc htr) htr
      (hb13.hasType_of13 hT1) fun ok hv r err H2 m'' hbr2 hm2' hres =>
        hQ' ok hv r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2)
          fun hok hhv => let ⟨hfr, r', hd', hdeq'⟩ := hres hok hhv
            ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd', hb13.to13 hdeq'⟩
  · intro H1 R1 A1 x fnm a1E a2E x' T F1 m' Q' hFr1 hm1 hdx hRx hfn htr hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb13.lc_of_live hdx htr
    exact hShl hmC1 hfp1 hRx hfn hdx hlc (hb13.coh_of_live hdx hlc htr) htr
      (hb13.hasType_of13 hT1) fun ok hv r err H2 m'' hbr2 hm2' hres =>
        hQ' ok hv r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2)
          fun hok hhv => let ⟨hfr, r', hd', hdeq'⟩ := hres hok hhv
            ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd', hb13.to13 hdeq'⟩
  · intro H1 R1 A1 op x fnm a1E a2E x' T F1 m' Q' hFr1 hm1 hdx hRx hmPr htr hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb13.lc_of_live hdx htr
    exact hPred hmC1 hfp1 hRx hmPr hdx hlc (hb13.coh_of_live hdx hlc htr) htr
      (hb13.hasType_of13 hT1) fun ok hv r err H2 m'' hbr2 hm2' hres =>
        hQ' ok hv r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2)
          fun hok hhv => let ⟨hfr, r', hd', hdeq'⟩ := hres hok hhv
            ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd', hb13.to13 hdeq'⟩

private theorem deep_whnf_core_app_aux {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Γext Γc : Env}
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    (h2b2 : UnivTcWhnfDeepWp.TcLowerDeepWhnfRecPartH cfg invH_2b2 Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e cr cp cache fE aE e' A m Q}
    (hm : invH_C2 H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hde : LiveExprIn H e (.app fE aE))
    (htr : TrExprS cfg.env cfg.lkenv lps Δ (.app fE aE) e')
    (hT : HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' A)
    (hWC : ∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, invH_C2 H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 →
      S0 x → denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' T →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH_C2 H1 Fr0 Δ lps k m'' →
        (ok = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_whnf_core" t3bb tExpE (cfg.rt, cfg.tc, x, cr', cp', ()) m' Q'
        (fun _ _ _ _ => False))
    (hWCC : ∀ {H0 S0 Fr0 x x' T cr' cp' ca' m' Q'}, invH_C2 H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' T →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH_C2 H1 Fr0 Δ lps k m'' →
        (ok = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_whnf_core_cached" t3bbb tExpE (cfg.rt, cfg.tc, x, cr', cp', ca', ()) m' Q'
        (fun _ _ _ _ => False))
    (hRec : ∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, invH_C2 H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 →
      S0 x → denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH_C2 H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_reduce_recursor" t2ii t1 (cfg.tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH_C2 H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') :
    leanTcWhnfCoreApp Γc cfg.rt cfg.tc cfg.st cfg.pool e cr cp cache Q m := by
  obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
  refine h2b2.whnf_core_app_realizes hext hFr hm2 hde (hSR _ (Or.inl hSe)) htr
    (hb13.hasType_to13 hT) ?_ ?_ ?_ (wrapExp2_aux hb13 hB hF hQ)
  · intro H1 R1 A1 x x' T cr' cp' F1 m' Q' hFr1 hm1 ⟨xE, hdx, htr1⟩ hRx hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb13.lc_of_live hdx htr1
    exact hWC hmC1 hfp1 hRx ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htr1, htr1⟩
      (hb13.hasType_of13 hT1) fun ok r err H2 m'' hbr2 hm2' hres =>
        hQ' ok r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2)
          fun hok => let ⟨hfr, r', hd', hdeq'⟩ := hres hok
            ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd', hb13.to13 hdeq'⟩
  · intro H1 R1 A1 x x' T cr' cp' ca' F1 m' Q' hFr1 hm1 ⟨xE, hdx, htr1⟩ hRx hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb13.lc_of_live hdx htr1
    exact hWCC hmC1 hfp1 hRx ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htr1, htr1⟩
      (hb13.hasType_of13 hT1) fun ok r err H2 m'' hbr2 hm2' hres =>
        hQ' ok r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2)
          fun hok => let ⟨hfr, r', hd', hdeq'⟩ := hres hok
            ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd', hb13.to13 hdeq'⟩
  · intro H1 R1 A1 x x' T cr' cp' F1 m' Q' hFr1 hm1 ⟨xE, hdx, htr1⟩ hRx hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb13.lc_of_live hdx htr1
    exact hRec hmC1 hfp1 hRx ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htr1, htr1⟩
      (hb13.hasType_of13 hT1) fun r H2 m'' hbr2 hm2' hres =>
        hQ' r H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2) fun hr0 =>
          let ⟨hfr, r', hd', hdeq'⟩ := hres hr0
          ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd', hb13.to13 hdeq'⟩

private theorem deep_induct_rec_aux {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Γext Γc : Env}
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    (h2b2 : UnivTcWhnfDeepWp.TcLowerDeepWhnfRecPartH cfg invH_2b2 Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e cr cp e' A m Q}
    (hm : invH_C2 H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hden : denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H Δ e e')
    (hT : HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' A)
    (hInf : TcCalleeLkInferH Frame InBound bud cfg.env oc cfg.lkenv cfg.tc invH_C2 Γc k Δ lps v)
    (hIsProp : TcCalleeLkIsPropH Frame InBound bud cfg.env oc cfg.lkenv cfg.tc invH_C2 Γc k Δ lps v)
    (hWhnf : TcCalleeLkWhnfH Frame InBound bud cfg.env oc cfg.lkenv cfg.tc invH_C2 Γc k Δ lps v)
    (hWCore : TcCalleeLkWhnfCoreH Frame InBound bud cfg.env oc cfg.lkenv cfg.tc invH_C2
      Γc k Δ lps v)
    (hToK : ∀ {H0 S0 Fr0 iv np x flags x' T m' Q'}, invH_C2 H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv → S0 x → IsKTargetInEnv cfg.env cfg.lkenv H0 iv np →
      denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' T →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH_C2 H1 Fr0 Δ lps k m'' →
        (ok = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_to_cnstr_when_K" recT5i tExpE (cfg.rt, cfg.tc, iv, np, x, flags, ()) m' Q'
        (fun _ _ _ _ => False))
    (hToStr : ∀ {H0 S0 Fr0 iv x flags x' T m' Q'}, invH_C2 H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv → S0 x → IsIndValInEnv cfg.lkenv H0 iv →
      denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' T →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH_C2 H1 Fr0 Δ lps k m'' →
        (ok = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_to_cnstr_when_structure" recT4i tExpE (cfg.rt, cfg.tc, iv, x, flags, ()) m' Q'
        (fun _ _ _ _ => False))
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH_C2 H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    leanTcInductiveReduceRecSpec Γc (cfg.rt, cfg.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
  refine h2b2.induct_rec_realizes hext hFr hm2 (denVOfHC_to_denVOfH hden) (hSR _ (Or.inl hSe))
    (hb13.hasType_to13 hT) (mkLkInfer2_aux hb13 hb2 hInf) ?_ (mkLkWhnf2_aux hb13 hb2 hWhnf)
    (mkLkWhnfCore2_aux hb13 hb2 hWCore) ?_ ?_ (wrapOpt2_aux hb13 hB hF hQ)
  · intro H1 R1 A1 x xE F1 m' Q' hFr1 hm1 hdx hRx hpre hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, _⟩ := hb2.from_2b2 hFr1 hm1
    obtain ⟨xv, T, htr, hT1⟩ := hpre rfl
    have hlc := hb13.lc_of_live hdx htr
    have hpreC : TcInferPreCastB InBound bud cfg.env oc cfg.lkenv lps v Δ true xE :=
      ⟨(fun hc => by cases hc), fun _ =>
        ⟨⟨xv, T, htr, hb13.hasType_of13 hT1⟩, fun uE u' _ hu' =>
          hb13.sort_succ_inBound (lps := lps) (u := .succ uE) (u' := .succ u')
            (by simp [lkLevelToVLevel, hu'])⟩⟩
    exact hIsProp hmC1 hfp1 hRx hdx hlc (Or.inl hpreC) fun res H2 m'' hbr2 hm2' _ =>
      hQ' res H2 m'' (hback1 hbr2 hm2').1 (hback1 hbr2 hm2').2
  · intro H1 R1 A1 iv np x flags indV x' T F1 m' Q' hFr1 hm1 hiv hRiv hK' hnp
      ⟨xE, hdx, htrx⟩ hRx hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb13.lc_of_live hdx htrx
    exact hToK hmC1 hfp1 hRiv hRx (hb2.kTarget_of_2b2 hiv hK' hnp)
      ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htrx, htrx⟩ (hb13.hasType_of13 hT1)
      fun ok r err H2 m'' hbr2 hm2' hres =>
        hQ' ok r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2) fun hok =>
          let ⟨hfr, r', hd', hdeq'⟩ := hres hok
          ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd', hb13.to13 hdeq'⟩
  · intro H1 R1 A1 iv x flags indV x' T F1 m' Q' hFr1 hm1 hiv hRiv hfind
      ⟨xE, hdx, htrx⟩ hRx hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb13.lc_of_live hdx htrx
    exact hToStr hmC1 hfp1 hRiv hRx ⟨indV, hiv, hfind⟩
      ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htrx, htrx⟩ (hb13.hasType_of13 hT1)
      fun ok r err H2 m'' hbr2 hm2' hres =>
        hQ' ok r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2) fun hok =>
          let ⟨hfr, r', hd', hdeq'⟩ := hres hok
          ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd', hb13.to13 hdeq'⟩

public section

/-! ## 4. Complete `21/21` `SF-2b1` + `SF-2b2` → `SF-C2` Assembly Theorem -/

/-- **Master `21/21` `TcLowerDeepInvH` Assembly (`tcLowerDeepInvH_of_sf2b1_sf2b2`):**
Directly wires `SF-2b1`'s `TcLowerDeepInferFramed` (`infer_const`, `infer_proj`, `inst1_app`,
`inst1_let`) + `SF-2b2`'s `TcLowerDeepWhnfRecPartH` (`12/13` fields: `reduce_proj_core`,
`reduce_{bin_nat_op,pow,shiftLeft,bin_nat_pred,nat}`, `whnf_core_app`, `quot_rec`,
`mk_nullary_cnstr`, `expand_eta_struct`, `to_cnstr_when_structure`, `induct_rec`) +
`SfDeepWaveBEdgeGaps` (`5` signature-edge-gap fields) into ALL **`21/21`** fields of `SF-C2`'s
`TcLowerDeepInvH`! -/
theorem tcLowerDeepInvH_of_sf2b1_sf2b2
    {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {v : Nat → Nat} {okV : List LkName → Prop} {invH_C2 : LkHeapMap → Frame → VLCtx →
      List LkName → Nat → Mem 64 → Prop}
    {invH_2b1 : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invBase : LkHeapMap → BitVec 64 → Prop} {den : UnivTcInferCoreWpDefs.TcHeapDen}
    {invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Γext : Env}
    (hWfC2 : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m → LkHeapWf H)
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb1 : Sf2b1ToSfC2Bridge Frame invH_C2 invH_2b1 invBase den)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    (h2b1 : UnivTcInferCoreWpDefs.TcLowerDeepInferFramed cfg.env cfg.lkenv cfg.tc cfg.rt
      invH_2b1 invBase den Γext)
    (h2b2 : UnivTcWhnfDeepWp.TcLowerDeepWhnfRecPartH cfg invH_2b2 Γext)
    (hEdges : SfDeepWaveBEdgeGaps Frame InBound bud cfg.env oc cfg.lkenv v okV cfg.rt cfg.tc
      invH_C2 Γext) :
    TcLowerDeepInvH Frame InBound bud cfg.env oc cfg.lkenv v okV cfg.rt cfg.pool cfg.st cfg.tc
      invH_C2 Γext where
  infer_const_realizes := by
    intro Γc hext H S Fr k Δ lps e nm ls io m Q _ hm hfp _ hde hpre hQ
    obtain ⟨ext, head, F, hm1, hlf1, hback, hfrBack⟩ := hb1.to_2b1 hm hfp
    exact h2b1.infer_const_realizes hext hlf1 hm1 ((hb1.den_expr_eq _ _ _).mpr hde)
      (tcInferPreCastB_to_13 hb13 hpre) fun ok r err H' m' hbr1 hm' hres =>
        let ⟨hbrC, hmC⟩ := hback hbr1 hm'
        hQ ok r err H' m' hbrC hmC fun hok =>
          let ⟨hfr1, hpost1⟩ := hres hok
          ⟨hfrBack hfr1, tcInferPostClosed_to_castB hb13 (by
            obtain ⟨rE, ev, tyv, u, hdr, hbvr, hchk, htrE, htrR, hT, hU⟩ := hpost1
            exact ⟨rE, ev, tyv, u, (hb1.den_expr_eq H' r rE).mp hdr, hbvr, hchk, htrE, htrR,
              hT, hU⟩)⟩
  infer_lambda_realizes := hEdges.infer_lambda_realizes
  infer_pi_realizes := hEdges.infer_pi_realizes
  infer_app_io_realizes := hEdges.infer_app_io_realizes
  infer_let_realizes := hEdges.infer_let_realizes
  infer_proj_realizes := by
    intro Γc hext H S Fr k Δ lps e io sn idx pe m Q _ hm hfp _ hde hlc hpre hInf hWhnf hQ
    obtain ⟨ext, head, F, hm1, hlf1, hback, hfrBack⟩ := hb1.to_2b1 hm hfp
    refine h2b1.infer_proj_realizes hext hlf1 hm1 ((hb1.den_expr_eq _ _ _).mpr hde) hlc
      (tcInferPreCastB_to_13 hb13 hpre) ?_ ?_ fun ok r err H' m' hbr1 hm' hres =>
        let ⟨hbrC, hmC⟩ := hback hbr1 hm'
        hQ ok r err H' m' hbrC hmC fun hok =>
          let ⟨hfr1, hpost1⟩ := hres hok
          ⟨hfrBack hfr1, tcInferPostClosed_to_castB hb13 (by
            obtain ⟨rE, ev, tyv, u, hdr, hbvr, hchk, htrE, htrR, hT, hU⟩ := hpost1
            exact ⟨rE, ev, tyv, u, (hb1.den_expr_eq H' r rE).mp hdr, hbvr, hchk, htrE, htrR,
              hT, hU⟩)⟩
    · intro H0 ext0 head0 e' io' eE' m' Q' S0 F' hlf0 hm0 hde' hbvr' hpre' hQ'
      exact mkInfer1_aux hb13 hb1 hInf hlf0 hm0 hde' hbvr' hpre' hQ'
    · intro H0 ext0 head0 e' v' A m' Q' S0 F' hlf0 hm0 ⟨eE, hde', hbvr', htr'⟩ hT' hQ'
      obtain ⟨Fr0, hmC0, hfpC0, hback0, hfrBack0⟩ := hb1.from_2b1 hm0 hlf0
      have hdeL := (hb1.den_expr_eq H0 e' eE).mp hde'
      exact hWhnf hmC0 hfpC0 (hb1.s_of_live_2b1 hm0 hlf0 hdeL)
        ⟨eE, hdeL, hbvr', hb13.coh_of_live hdeL hbvr' htr', htr'⟩ (hb13.hasType_of13 hT')
        fun r H1 m'' hbr1 hm1 hres =>
          let ⟨hbr1', hm1'⟩ := hback0 hbr1 hm1
          hQ' r H1 m'' hbr1' hm1' fun hr0 =>
            let ⟨hfr, r', ⟨rE, hdr, hlc', _, htrR⟩, hdeq'⟩ := hres hr0
            ⟨hfrBack0 hfr, r', ⟨rE, (hb1.den_expr_eq H1 r rE).mpr hdr, hlc', htrR⟩,
              hb13.to13 hdeq'⟩
  inst1_app_sound := fun H S Fr Δ lps k fb arg nm domE bodyE bi fE aE f' a' A' A2' B' u m Q
      _ hm hfp hfb harg hlcPi hlcA hpi hf' ha' hfT haT _ hconv hQ => by
    obtain ⟨ext, head, F, hm1, hlf1, hback, hfrBack⟩ := hb1.to_2b1 hm hfp
    exact h2b1.inst1_app_sound H ext head Δ lps k fb arg nm domE bodyE bi fE aE f' a' A' A2'
      B' u m S Q F hlf1 hm1 ((hb1.den_expr_eq _ _ _).mpr hfb) ((hb1.den_expr_eq _ _ _).mpr harg)
      hlcPi hlcA hpi hf' ha' (hb13.hasType_to13 hfT) (hb13.hasType_to13 haT) (hb13.to13 hconv)
      fun res H' m' hbr1 hm' hres =>
        let ⟨hbrC, hmC⟩ := hback hbr1 hm'
        hQ res H' m' hbrC hmC fun hr0 =>
          let ⟨hfr1, hpost1⟩ := hres hr0
          ⟨hfrBack hfr1, tcInferPostClosed_to_castB hb13 (by
            obtain ⟨rE, ev, tyv, u', hdr, hbvr, hchk, htrE, htrR, hT, hU⟩ := hpost1
            exact ⟨rE, ev, tyv, u', (hb1.den_expr_eq H' res rE).mp hdr, hbvr, hchk, htrE, htrR,
              hT, hU⟩)⟩
  inst1_let_sound := fun H S Fr Δ lps k lb lv nm ty val body nd e' A m Q _ hm hfp hlb hlv hlc
      hlet heT hQ => by
    obtain ⟨ext, head, F, hm1, hlf1, hback, hfrBack⟩ := hb1.to_2b1 hm hfp
    exact h2b1.inst1_let_sound H ext head Δ lps k lb lv nm ty val body nd e' A m S Q F
      hlf1 hm1 ((hb1.den_expr_eq _ _ _).mpr hlb) ((hb1.den_expr_eq _ _ _).mpr hlv) hlc hlet
      (hb13.hasType_to13 heT) fun res H' m' hbr1 hm' hres =>
        let ⟨hbrC, hmC⟩ := hback hbr1 hm'
        hQ res H' m' hbrC hmC fun hr0 =>
          let ⟨hfr1, r', ⟨rE, hdr, hbvr, htrR⟩, hdeq⟩ := hres hr0
          have hdrL := (hb1.den_expr_eq H' res rE).mp hdr
          ⟨hfrBack hfr1, r', ⟨rE, hdrL, hbvr, hb13.coh_of_live hdrL hbvr htrR, htrR⟩,
            hb13.of13 hdeq⟩
  reduce_proj_core_realizes := by
    intro Γc hext H S Fr k Δ lps c sn idx snN idxN inner' innerTy innerTyB c' proj' projTy A m Q
      _ hm hfp hSc hdenC hsn hidx hdeqIn htrP hprojT hWhnf hQ
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ :=
      hb2.to_2b2 hm hfp (UnivTcCicRuntimeWpCore.liveNameIn_liveObjAt hsn)
    exact h2b2.reduce_proj_core_realizes hext hFr hm2 (denVOfHC_to_denVOfH hdenC)
      (hSR _ (Or.inl hSc)) hsn (hSR _ (Or.inr rfl)) hidx
      (hb13.trProj_inner_cast htrP (hb13.to13 hdeqIn)) htrP
      (hb13.hasType_to13 hprojT) (mkWhnf2_aux hb13 hb2 hWhnf) (wrapOpt2_aux hb13 hB hF hQ)
  reduce_bin_nat_op_realizes := by
    intro Γc hext H S Fr k Δ lps op e cs fnm a1E a2E e' A m Q _ hm hfp hSe hmOp hde _ _ htr hT
      hWhnf hQ
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    exact h2b2.reduce_bin_nat_op_realizes hext hFr hm2 hde (hSR _ (Or.inl hSe)) hmOp htr
      (hb13.hasType_to13 hT) (mkWhnf2_aux hb13 hb2 hWhnf) (wrapOpt2_aux hb13 hB hF hQ)
  reduce_pow_realizes := by
    intro Γc hext H S Fr k Δ lps e fnm a1E a2E e' A m Q _ hm hfp hSe hfn hde _ _ htr hT hWhnf hQ
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    exact h2b2.reduce_pow_realizes hext hFr hm2 hde (hSR _ (Or.inl hSe)) hfn htr
      (hb13.hasType_to13 hT) (mkWhnf2_aux hb13 hb2 hWhnf) (wrapOpt2_aux hb13 hB hF hQ)
  reduce_shiftLeft_realizes := by
    intro Γc hext H S Fr k Δ lps e fnm a1E a2E e' A m Q _ hm hfp hSe hfn hde _ _ htr hT hWhnf hQ
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    exact h2b2.reduce_shiftLeft_realizes hext hFr hm2 hde (hSR _ (Or.inl hSe)) hfn htr
      (hb13.hasType_to13 hT) (mkWhnf2_aux hb13 hb2 hWhnf) (wrapOpt2_aux hb13 hB hF hQ)
  reduce_bin_nat_pred_realizes := by
    intro Γc hext H S Fr k Δ lps op e fnm a1E a2E e' A m Q _ hm hfp hSe hmPr hde _ _ htr hT
      hWhnf hQ
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    exact h2b2.reduce_bin_nat_pred_realizes hext hFr hm2 hde (hSR _ (Or.inl hSe)) hmPr htr
      (hb13.hasType_to13 hT) (mkWhnf2_aux hb13 hb2 hWhnf) (wrapOpt2_aux hb13 hB hF hQ)
  reduce_nat_realizes := by
    intro Γc hext H S Fr k Δ lps e e' A m Q _ hm hfp hSe hden hT hWhnf hBin hPow hShl hPred hQ
    exact deep_reduce_nat_aux hb13 hb2 h2b2 hext hm hfp hSe hden hT hWhnf hBin hPow hShl hPred hQ
  whnf_core_app_realizes := by
    intro Γc hext H S Fr k Δ lps e cr cp cache fE aE e' A m Q _ hm hfp hSe hde _ _ htr hT
      hWC hWCC hRec hQ
    exact deep_whnf_core_app_aux hb13 hb2 h2b2 hext hm hfp hSe hde htr hT hWC hWCC hRec hQ
  quot_rec_realizes := by
    intro Γc hext H S Fr k Δ lps e e' A m Q _ hm hfp hSe hden hT hqi hWhnf hQ
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    exact h2b2.quot_rec_realizes hext hFr hm2 (denVOfHC_to_denVOfH hden) (hSR _ (Or.inl hSe))
      (hb13.hasType_to13 hT) hqi (mkLkWhnf2_aux hb13 hb2 hWhnf) (wrapOpt2_aux hb13 hB hF hQ)
  mk_nullary_cnstr_realizes := by
    intro Γc hext H S Fr k Δ lps iv ty np ty' w m Q _ hm hfp hSiv hSty hK hHead hdenTy _ hTyT hQ
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    obtain ⟨indV, hiv, hK2, hnp⟩ := hb2.kTarget_to_2b2 hK
    have hHead2 := hb2.headConst_to_2b2 (hWfC2 hm) hHead hiv
    refine h2b2.mk_nullary_cnstr_realizes hext hFr hm2 hiv (hSR _ (Or.inl hSiv)) hK2 hnp hHead2
      (denVOfHC_to_denVOfH hdenTy) (hSR _ (Or.inl hSty)) (hb13.hasType_to13 hTyT)
      fun ok hv nc err H' m' hle hno hyes => ?_
    cases ok with
    | false =>
      obtain ⟨hbr', hmC'⟩ := hB hle (hno (Or.inl rfl))
      exact hQ false hv nc err H' m' hbr' hmC' (fun hc _ => by cases hc)
    | true =>
      cases hv with
      | false =>
        obtain ⟨hbr', hmC'⟩ := hB hle (hno (Or.inr rfl))
        exact hQ true false nc err H' m' hbr' hmC' (fun _ hc => by cases hc)
      | true =>
        obtain ⟨hm', ncE, nc', T, hdnc, htrnc, hncT, hKeq⟩ := hyes rfl rfl
        obtain ⟨hbr', hfr', hmC'⟩ := hF hle hm'
        have hlcNc := hb13.lc_of_live hdnc htrnc
        exact hQ true true nc err H' m' hbr' hmC' fun _ _ =>
          ⟨hfr', ncE, nc', T, hdnc, hlcNc, hb13.coh_of_live hdnc hlcNc htrnc, htrnc,
            hb13.hasType_of13 hncT, fun e' w' heT _ htyEq =>
              hb13.of13 (hKeq e' w' (hb13.hasType_to13 heT) (hb13.to13 htyEq))⟩
  expand_eta_struct_realizes := by
    intro Γc hext H S Fr k Δ lps iv eType e eTy' e' A m Q _ hm hfp hSiv hSty hSe hEta hHead
      hdenTy hdenE heTy heA hQ
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    obtain ⟨indV, hiv, hEta2⟩ := hb2.etaStruct_to_2b2 hEta
    have hHead2 := hb2.headConst_to_2b2 (hWfC2 hm) hHead hiv
    exact h2b2.expand_eta_struct_realizes hext hFr hm2 hiv (hSR _ (Or.inl hSiv)) hEta2 hHead2
      (denVOfHC_to_denVOfH hdenTy) (hSR _ (Or.inl hSty)) (denVOfHC_to_denVOfH hdenE)
      (hSR _ (Or.inl hSe)) (hb13.hasType_to13 heTy) (hb13.hasType_to13 heA)
      (wrapExp2_aux hb13 hB hF hQ)
  to_cnstr_when_K_realizes := hEdges.to_cnstr_when_K_realizes
  to_cnstr_when_structure_realizes := by
    intro Γc hext H S Fr k Δ lps iv e flags e' A m Q _ hm hfp hSiv hSe ⟨indV, hiv, hfind⟩ hden hT
      hEtaC hInf hWhnf hWCore hQ
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    refine h2b2.to_cnstr_when_structure_realizes hext hFr hm2 hiv (hSR _ (Or.inl hSiv)) hfind
      (denVOfHC_to_denVOfH hden) (hSR _ (Or.inl hSe)) (hb13.hasType_to13 hT) ?_
      (mkLkInfer2_aux hb13 hb2 hInf) (mkLkWhnf2_aux hb13 hb2 hWhnf)
      (mkLkWhnfCore2_aux hb13 hb2 hWCore) (wrapExp2_aux hb13 hB hF hQ)
    intro H1 R1 A1 iv' eTy x indV' eTy' x' T F1 m' Q' hFr1 hm1 hiv' hRiv' hEta' hHead'
      ⟨eTyE, hdTy, htrTy⟩ hRTy ⟨xE, hdx, htrx⟩ hRx hxTy hxT hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlcTy := hb13.lc_of_live hdTy htrTy
    have hlcX := hb13.lc_of_live hdx htrx
    exact hEtaC hmC1 hfp1 hRiv' hRTy hRx (hb2.etaStruct_of_2b2 hiv' hEta')
      (hb2.headInd_of_2b2 hiv' hHead')
      ⟨eTyE, hdTy, hlcTy, hb13.coh_of_live hdTy hlcTy htrTy, htrTy⟩
      ⟨xE, hdx, hlcX, hb13.coh_of_live hdx hlcX htrx, htrx⟩
      (hb13.hasType_of13 hxTy) (hb13.hasType_of13 hxT) fun ok r err H2 m'' hbr2 hm2' hres =>
        hQ' ok r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2) fun hok =>
          let ⟨hfr, r', hd', hdeq'⟩ := hres hok
          ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd', hb13.to13 hdeq'⟩
  induct_rec_realizes := by
    intro Γc hext H S Fr k Δ lps e cr cp e' A m Q _ hm hfp hSe hden hT hInf hIsProp hWhnf hWCore
      hToK hToStr hQ
    exact deep_induct_rec_aux hb13 hb2 h2b2 hext hm hfp hSe hden hT hInf hIsProp hWhnf hWCore
      hToK hToStr hQ

/-! ## 5. Direct `SF-2b2` Compiled-C0 Acceptance & Joint Positive Non-Vacuity Witness -/

/-- **Direct `SF-2b2` `40`-Spec Compiled-C0 Acceptance (`sf2b2_compiled_whnfRec_acceptance`):**
Directly exposes `SF-2b2`'s `tcLowerDeepWhnfRecPartH_of_compiled` (`40` real compiled C0 specs on
`TcConcreteInvH`)! -/
theorem sf2b2_compiled_whnfRec_acceptance {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg} {Γext : Env}
    (hmE : UnivTcWhnfDeepWpBase.TcEnvMetaPure cfg.env cfg.lkenv)
    (hr : UnivTcWhnfDeepWpBase.WhnfRecCicRules cfg.env cfg.lkenv)
    (hc : UnivTcWhnfDeepWpInst.LkWhnfRecCompiledSpecs Γext)
    (ha : UnivTcWhnfDeepWpInst.WhnfRecAlgExt cfg Γext) :
    UnivTcWhnfDeepWp.TcLowerDeepWhnfRecPartH cfg
      (UnivTcWhnfDeepWpInstBase.TcConcreteInvH cfg) Γext :=
  UnivTcWhnfDeepWp.tcLowerDeepWhnfRecPartH_of_compiled hmE hr hc ha

/-- **Joint Positive Concrete Finite-`Mem 64` Non-Vacuity Witness
(`nv_sf2b1_sf2b2_and_tcLowerDeepInvH_inhabited`):**
Constructively inhabits `SF-C2`'s `21`-field `TcLowerDeepInvH` (`Sort 0..8`) and
`SfDeepWaveBEdgeGaps` jointly on concrete finite `m0 : Mem 64` and non-empty live heap `Hsort`
(`LiveExprIn Hsort sortPtr (.sort .zero)`). -/
theorem nv_sf2b1_sf2b2_and_tcLowerDeepInvH_inhabited (ro : RoState) :
    ∃ (budC : VBudget) (rt pool st tc sortPtr : BitVec 64) (H0 : LkHeapMap)
      (S0 : BitVec 64 → Prop) (m0 : Mem 64)
      (invH : LkHeapMap → (Mem 64 → Prop) → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (Γext : Env),
      let okV : List LkName → Prop :=
        fun lps => ∃ us : List Nat, us.length = lps.length ∧ (∀ u ∈ us, u ≤ 6) ∧
          (fun _ => 0) = fun i => us.getD i 0
      invH H0 emp .empty [] 0 m0 ∧
      LiveFootprint H0 S0 ∧ S0 sortPtr ∧ LiveExprIn H0 sortPtr (.sort .zero) ∧
      SfDeepWaveBEdgeGaps (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) okV rt tc invH Γext ∧
      TcLowerDeepInvH (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) okV rt pool st tc invH Γext := by
  obtain ⟨budC, rt, pool, st, tc, _, sortPtr, H0, S0, m0, invAll, Γext, _, _, _,
    hInv0, hfp0, hS0, hSort0, _, _, _, hDeep, _, _, _, _⟩ :=
    nv_full_bundle_joint_inhabited ro
  have hd := hDeep (fun _ => 0)
  exact ⟨budC, rt, pool, st, tc, sortPtr, H0, S0, m0, invAll (fun _ => 0), Γext,
    hInv0 (fun _ => 0), hfp0, hS0, hSort0,
    { infer_lambda_realizes := hd.infer_lambda_realizes
      infer_pi_realizes := hd.infer_pi_realizes
      infer_app_io_realizes := hd.infer_app_io_realizes
      infer_let_realizes := hd.infer_let_realizes
      to_cnstr_when_K_realizes := hd.to_cnstr_when_K_realizes },
    hd⟩

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sf_trExprS_letE_proj_13rule_obstruction
#assert_std3 sf_to_cnstr_when_K_trival_gap
#assert_std3 isDefEq_to_castB_top_pub
#assert_std3 SfCastB13Bridge
#assert_std3 SfCastB13Bridge.hasType_to13
#assert_std3 SfCastB13Bridge.hasType_of13
#assert_std3 sfCastB13Bridge_unbounded_of_to13
#assert_std3 tcCheckRule_to_castB
#assert_std3 tcCheckRuleCastB_to_13
#assert_std3 tcInferPreCastB_to_13
#assert_std3 tcInferPostClosed_to_castB
#assert_std3 tcInferPostCastB_to_closed
#assert_std3 tcInferPostCastB_to_postH
#assert_std3 Sf2b1ToSfC2Bridge
#assert_std3 Sf2b2ToSfC2Bridge
#assert_std3 SfDeepWaveBEdgeGaps
#assert_std3 tcLowerDeepInvH_of_sf2b1_sf2b2
#assert_std3 sf2b2_compiled_whnfRec_acceptance
#assert_std3 nv_sf2b1_sf2b2_and_tcLowerDeepInvH_inhabited

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDeep
