/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Logic.MemLemmas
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

1. **Obstructions & Wave-E Closure (`sf_trExprS_letE_proj_13rule_obstruction`,
   `sf_to_cnstr_when_K_trival_gap`, `sf_2b2_concreteInvH_freshOwned_closed`):**
   - Certifies formally why `Spec/TrExpr.lean`'s frozen `TrExprS.{letE,proj}` constructors embed
     13-rule `VEnv.HasType` / `TrProj` (requiring `SfCastB13Bridge` for 13-rule Wave-B loops).
   - Certifies formally why `TypeChecker/EngineWpRecursor.recIsDefEqExt` treats any `r ≠ 0#32, 2#32`
     (such as `r = 3#32`) as `true`, whereas `SF-C2`'s `TcCalleeLkIsDefEqH` only guards `r = 1#32`
     (isolated cleanly in `SfDeepWaveBEdgeGaps` alongside `SF-2b1`'s missing `s = 0#64 ∨ S0 s`
     guard on diagnostic argument `s` in `TcEnsureSortHypH`/`TcEnsurePiHypH`).
   - Certifies formally (`[P0-4]`) why non-sticky `rc = 1#32` `TcConcreteInvH cfg H' (rcAdd1 R r)`
     cannot unconditionally imply `SF-C2`'s `FreshOwnedH` (via `lk_inc` on an `rc = 1#32` leaf),
     motivating the clean split between `sf2b2_concreteInvH_rcAcc_decOom_bridge` (exact `LkRcAcc` +
     `LkWorklistDropOomSafe` on real 40-spec compiled `TcConcreteInvH`) and `Sf2b2ToSfC2Bridge`
     (scoped to `FreshOwnedH`-compatible `invH_2b2`).
2. **Contradiction-Free Wave-B ↔ `SF-C2` Bridges (`[P0-1, P0-2, P0-4]`):**
   - Consumes `UnivSingleFileTcBase.SfCastB13Bridge` + `LkHeapLevelsBound` (ZERO `Sort 8 → 9 ≤ 8`
     contradiction!).
   - `Sf2b1ToSfC2Bridge` has ZERO over-quantified `s_of_live_2b1` (enlarges footprints cleanly via
     `liveFootprint_union_reach_obj` + `borrowStepH_anti` + `freshOwnedH_anti`!).
   - `sf2b2_concreteInvH_rcAcc_decOom_bridge` aligns real 40-spec compiled `SF-2b2` `TcConcreteInvH`
     with `LkRcAcc` / `LkWorklistDropOomSafe` / `lk_dec_ext_uncond_wp` (ZERO `FreshOwnedH` demand!).
3. **Complete `21/21` `SF-2b1` + `SF-2b2` → `SF-C2` Assembly (`tcLowerDeepInvH_of_sf2b1_sf2b2`):**
   - Directly wires `4/8` `SF-2b1` fields (`infer_const`, `infer_proj`, `inst1_app`, `inst1_let`)
     and `12/13` `SF-2b2` fields (`reduce_proj_core`, `reduce_{bin_nat_op,pow,shiftLeft,
     bin_nat_pred,nat}`, `whnf_core_app`, `quot_rec`, `mk_nullary_cnstr`, `expand_eta_struct`,
     `to_cnstr_when_structure`, `induct_rec`) directly from `TcLowerDeepInferFramed` and
     `TcLowerDeepWhnfRecPartH`, plus the 5 edge-gap fields (`SfDeepWaveBEdgeGaps`) → full `21/21`
     `TcLowerDeepInvH`!
4. **Direct `SF-2b2` `40`-Spec Compiled-C0 Acceptance & Genuine Non-Vacuity Witnesses (`[P0-5]`):**
   - `sf2b2_compiled_whnfRec_acceptance` + `sf2b2_concreteInvH_rcAcc_decOom_bridge` directly expose
     `tcLowerDeepWhnfRecPartH_of_compiled` and `nonvacuity_tcLowerDeepWhnfRecPartH_compiled`.
   - `nv_sf2b1_sf2b2_and_tcLowerDeepInvH_inhabited` genuinely inhabits `Sf2b1ToSfC2Bridge`,
     `Sf2b2ToSfC2Bridge` (on concrete finite `Mem 64` + non-empty `rc = 1#32` `Hsort` with
     `LkRcAcc` AND `LkHeapLevelsBound (· ≤ 8)`!), `SfDeepWaveBEdgeGaps`, and `TcLowerDeepInvH`
     (`21/21`, `Sort 0..8`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDeep

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcCic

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

/-- **Wave-E Positive Closure (`sf_2b2_concreteInvH_freshOwned_closed`):**
Replacing the former `sf_2b2_concreteInvH_freshOwned_obstruction` under `SF-E0`'s strengthened
`UnivTcDefEqDeltaWpBase.LkDecStep`: on a concrete live `rc = 1#32` leaf `o` inside `S`, `lk_inc`
advances `LkRcAcc`, preserves `LkHeapLeOn S`, AND satisfies `FreshOwnedH H0 (H0.incAtN o 1) S o`
via `sf_c2_inc_freshOwned_rc2_closed`! -/
theorem sf_2b2_concreteInvH_freshOwned_closed :
    let o : BitVec 64 := 0x2000#64
    let obj0 : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 1 8
      , cap := 24, pay := .ctor [1#64] (List.replicate 8 0) }
    let H0 : LkHeapMap := LkHeapMap.empty.insert o obj0
    let S : BitVec 64 → Prop := fun p => p = o ∨ p = 1#64
    UnivTcWhnfDeepWpBase.LkRcAcc H0 [o] (fun p => if p = o then 1 else 0) ∧
    UnivTcWhnfDeepWpBase.LkRcAcc (H0.incAtN o 1) [o]
      (UnivTcWhnfDeepWpBase.rcAdd1 (fun p => if p = o then 1 else 0) o) ∧
    LkHeapLeOn S H0 (H0.incAtN o 1) ∧
    FreshOwnedH H0 (H0.incAtN o 1) S o := by
  intro o obj0 H0 S
  have hAcc0 : UnivTcWhnfDeepWpBase.LkRcAcc H0 [o] (fun p => if p = o then 1 else 0) := by
    refine ⟨by simp, fun p => ?_, fun p op hp => ?_⟩
    · simp only [H0, LkHeapMap.insert, LkHeapMap.empty, List.mem_singleton]
      by_cases hpo : p = o <;> simp [hpo]
    · by_cases hpo : p = o
      · subst hpo; simp only [H0, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        right; refine ⟨?_, by decide, by decide⟩
        simp [UnivTcWhnfDeepWpBase.lkInDeg, H0, LkHeapMap.insert, LkObjPayload.children, obj0]
        decide
      · simp [H0, LkHeapMap.insert, hpo, LkHeapMap.empty] at hp
  have hAcc1 := UnivTcWhnfDeepWpInstBase.lkRcAcc_inc hAcc0 o
  have hLe : LkHeapLeOn S H0 (H0.incAtN o 1) := by
    intro p op hSp hop
    rcases hSp with rfl | rfl
    · simp only [H0, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hop; subst hop
      refine ⟨{ obj0 with hdr := lkIncRcN obj0.hdr 1 }, ?_, rfl, ?_, ?_, ?_⟩
      · simp [LkHeapMap.incAtN, H0, LkHeapMap.insert]
      · decide
      · decide
      · decide
    · simp [H0, LkHeapMap.insert, LkHeapMap.empty, o] at hop
  exact ⟨hAcc0, hAcc1, hLe, sf_c2_inc_freshOwned_rc2_closed.2.2⟩

/-! ## 2. Contradiction-Free 19-Rule ↔ 13-Rule & Wave-B (`SF-2b1`, `SF-2b2`) ↔ `SF-C2` Bridges -/

theorem tcInferPreCastB_to_13 {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v)
    {lps Δ io eE}
    (hΔ : VLCtxLevelsOk InBound bud lps.length v Δ)
    (h : TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE) :
    TcInferPre env lkenv lps Δ io eE := fun hio =>
  let ⟨⟨e', T, htr, hT⟩, _⟩ := h.2 hio
  ⟨e', T, htr, hb.to13 (vLCtxLevelsOk_toVCtx hΔ) hT⟩

theorem tcInferPostClosed_to_castB {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v)
    {lps H Δ eE r}
    (hΔ : VLCtxLevelsOk InBound bud lps.length v Δ)
    (hBe : LkExprLevelsBound InBound bud env lps v eE)
    (hHeapB : LkHeapLevelsBound InBound bud env lps v H)
    (h : UnivTcInferCoreWpDefs.TcInferPostClosed env lkenv lps (LiveExprIn H) Δ eE r) :
    TcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r := by
  obtain ⟨rE, e', ty', u, hdr, hbvr, hchk, htrE, htrR, hT, hU⟩ := h
  have hCtx := vLCtxLevelsOk_toVCtx hΔ
  have ⟨hBr, hSr, _⟩ := hHeapB r rE hdr
  have ⟨heW, heOk⟩ := hb.tr_term_levels_ok hΔ hBe htrE
  have ⟨hrW, hrOk⟩ := hb.tr_term_levels_ok hΔ hBr htrR
  obtain ⟨u_b, hu_b, hU_b⟩ := hb.bounded_sort_of13 hCtx hrW hrOk hU
  exact ⟨rE, e', ty', u_b, hdr, hbvr, hb.coh_of_live hdr hbvr htrR,
    hb.tcCheckRule_to_castB_live hΔ hBe hBr hSr hchk, htrE, htrR,
    hb.hasType_of13 hCtx heW heOk hrW (hb.term_to_type_levels_ok hrOk) hT, hu_b, hU_b⟩

theorem tcCheckRuleCastB_to_13 {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v)
    {lps Δ e ty} (hΔ : VLCtxLevelsOk InBound bud lps.length v Δ)
    (h : TcCheckRuleCastB InBound bud env oc lkenv lps v Δ e ty) :
    TcCheckRule env lkenv lps Δ e ty := by
  have hCtx := vLCtxLevelsOk_toVCtx hΔ
  induction h with
  | bvar hlu hty hT => exact .bvar hlu hty (hb.hasType_to13 hCtx hT)
  | fvar hlu hty hT => exact .fvar hlu hty (hb.hasType_to13 hCtx hT)
  | sort hu _ => exact .sort hu
  | const hfind hvc hus hlen _ hty => exact .const hfind hvc hus hlen hty
  | app hf ha hfT haT _ hconv hret =>
    exact .app hf ha (hb.hasType_to13 hCtx hfT) (hb.hasType_to13 hCtx haT)
      (hb.to13 hCtx hconv) hret
  | lam hA hb' hB _ hAT hbT =>
    have ⟨⟨hAW, hAOk⟩, _, _⟩ := hb.castB_levels_ok hCtx hAT
    have hCtx' : VExprCtxLevelsOk InBound bud lps.length v (_ :: Δ.toVCtx) := fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hrest
      · exact ⟨hAW, hb.term_to_type_levels_ok hAOk⟩
      · exact hCtx T hrest
    exact .lam hA hb' hB (hb.hasType_to13 hCtx hAT) (hb.hasType_to13 hCtx' hbT)
  | forallE hA hB hu hw _ _ hAT hBT =>
    have ⟨⟨hAW, hAOk⟩, _, _⟩ := hb.castB_levels_ok hCtx hAT
    have hCtx' : VExprCtxLevelsOk InBound bud lps.length v (_ :: Δ.toVCtx) := fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hrest
      · exact ⟨hAW, hb.term_to_type_levels_ok hAOk⟩
      · exact hCtx T hrest
    exact .forallE hA hB hu hw (hb.hasType_to13 hCtx hAT) (hb.hasType_to13 hCtx' hBT)
  | letE hty hval htyT hvalT hbody hbodyTy hbodyT =>
    exact .letE hty hval htyT hvalT hbody hbodyTy (hb.hasType_to13 hCtx hbodyT)
  | lit hty hT => exact .lit hty (hb.hasType_to13 hCtx hT)
  | mdata _ ih => exact .mdata ih
  | proj hpe hpeT htp hty _ => exact .proj hpe hpeT htp hty

theorem tcInferPostCastB_to_closed {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v)
    {lps H Δ eE r}
    (hΔ : VLCtxLevelsOk InBound bud lps.length v Δ)
    (h : TcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r) :
    UnivTcInferCoreWpDefs.TcInferPostClosed env lkenv lps (LiveExprIn H) Δ eE r := by
  have hCtx := vLCtxLevelsOk_toVCtx hΔ
  obtain ⟨rE, e', ty', u, hdr, hbvr, _, hchk, htrE, htrR, hT, _, hU⟩ := h
  exact ⟨rE, e', ty', u, hdr, hbvr, tcCheckRuleCastB_to_13 hb hΔ hchk, htrE, htrR,
    hb.hasType_to13 hCtx hT, hb.hasType_to13 hCtx hU⟩

theorem tcInferPostCastB_to_postH {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v)
    {lps H Δ eE r}
    (hΔ : VLCtxLevelsOk InBound bud lps.length v Δ)
    (h : TcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r) :
    UnivTcWhnfDeepWpBase.TcInferPostH env lkenv lps H Δ eE r :=
  UnivTcInferCoreWpDefs.tcInferPostClosed_to_post (tcInferPostCastB_to_closed hb hΔ h)

/-- **`[P0-2]` Contradiction-Free `SF-2b1` ↔ `SF-C2` Invariant Bridge (`Sf2b1ToSfC2Bridge`):**
ZERO over-quantified `s_of_live_2b1`! Footprints are enlarged cleanly on demand via
`liveFootprint_union_reach_obj` + `borrowStepH_anti` + `freshOwnedH_anti`, and `FreshOwnedH`
conversions are gated by the post-state invariant `invH_2b1` / `invH_C2`! -/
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
      (∀ {H' r m'}, (invH_2b1 H' ext head Δ lps k ⋆ F) m' →
        UnivTcInferCoreWpRc.FreshOwnedH invBase H H' S r →
        FreshOwnedH H H' S r)
  from_2b1 : ∀ {H ext head S Δ lps k F m},
    (invH_2b1 H ext head Δ lps k ⋆ F) m → UnivTcInferCoreWpRc.LiveFootprintH H S →
    ∃ Fr, invH_C2 H Fr Δ lps k m ∧ LiveFootprint H S ∧
      (∀ {H' m'}, BorrowStepH S H H' → invH_C2 H' Fr Δ lps k m' →
        UnivTcInferCoreWpRc.BorrowStepH invBase S H H' ∧
        (invH_2b1 H' ext head Δ lps k ⋆ F) m') ∧
      (∀ {H' r m'}, invH_C2 H' Fr Δ lps k m' → FreshOwnedH H H' S r →
        UnivTcInferCoreWpRc.FreshOwnedH invBase H H' S r)

/-- **`[P0-4]` `SF-2b2` → `SF-C2` `FreshOwnedH`-Compatible Bridge (`Sf2b2ToSfC2Bridge`):**
Connects a `FreshOwnedH`-compatible `invH_2b2` instance of `SF-2b2`'s polymorphic
`TcLowerDeepWhnfRecPartH` with `SF-C2`'s `invH_C2` (`Frame`).
**Wave-E note (`sf_2b2_concreteInvH_freshOwned_closed`):** under `SF-E0`'s strengthened
`LkDecStep`, `lk_inc` on a live `rc = 1#32` leaf now satisfies `FreshOwnedH`, while full
`TcConcreteInvH` RC accounting also aligns directly via `sf2b2_concreteInvH_rcAcc_decOom_bridge`
below! -/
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
        LkLiveObjAtH H' r →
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
  lc_reach : ∀ {H R A Δ lps k F m x xE},
    LkExtFramed A F → (invH_2b2 H R A Δ lps k ⋆ F) m →
    UnivTcWhnfDeepWpBase.RcReach cfg H R x → LiveExprIn H x xE → lkExprLC xE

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
            (∀ uE, lkStripMData ncE ≠ .sort uE) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nc' T ∧
            (∀ x' w', HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' ty' →
              InBound (w'.eval v) →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' T (.sort w') →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' nc' ty')) →
        Q' (ok, hv, nc, err, ()) m'') →
      Γc "lean__tc_mk_nullary_cnstr" t5 tExpOE (rt, tc, iv', ty, np', ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkInferSortH Frame lps tc invH Γc k Δ →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfSortH Frame lps tc invH Γc k Δ →
    TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfCoreSortH Frame lps tc invH Γc k Δ →
    TcCalleeLkIsDefEqTriH Frame InBound bud env oc lkenv tc invH Γc k lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') →
    leanTcToCnstrWhenKSpec Γc (rt, tc, iv, np, e, flags, ()) m Q (fun _ _ _ _ => False)

end

/-! ## 3. Private Callee-Bridge & Per-Field Helpers (Keeping Heartbeats Low) -/

private theorem mkInfer1_aux {Frame InBound bud env oc lkenv v rt tc invH_C2 invH_2b1 invBase den}
    (hNoDang : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m → LkHeapNoDanglingH H)
    (hHeapB : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m →
      VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud env lps v H)
    (hb13 : SfCastB13Bridge InBound bud env oc lkenv v)
    (hb1 : Sf2b1ToSfC2Bridge Frame invH_C2 invH_2b1 invBase den)
    {Γc k lps}
    (hC : TcCalleeInferCoreH Frame InBound bud env oc lkenv rt tc invH_C2 Γc k lps v none) :
    UnivTcInferCoreWpDefs.TcInferCoreHypH env lkenv tc rt invH_2b1 invBase den Γc k lps := by
  intro H0 ext0 head0 Δ' e' io' eE' m' Q' S0 F' hlf0 hm0 hde' hbvr' hpre' hQ'
  obtain ⟨Fr0, hmC0, hfpC0, hback, hfrBack⟩ := hb1.from_2b1 hm0 hlf0
  have hdeLive : LiveExprIn H0 e' eE' := (hb1.den_expr_eq H0 e' eE').mp hde'
  have ⟨hΔ0, hHB0⟩ := hHeapB hmC0
  have hCtx0 := vLCtxLevelsOk_toVCtx hΔ0
  have ⟨hBe, _, hSort2⟩ := hHB0 e' eE' hdeLive
  have hpreC : TcInferPreCastB InBound bud env oc lkenv lps v Δ' io' eE' := by
    refine ⟨fun _ => hBe, fun hio => ?_⟩
    obtain ⟨eV, T, htr, hT⟩ := hpre' hio
    have ⟨heW, heOk⟩ := hb13.tr_term_levels_ok hΔ0 hBe htr
    obtain ⟨T_b, hTb, _, _⟩ := hb13.bounded_type_of13 hCtx0 heW heOk hT
    exact ⟨⟨eV, T_b, htr, hTb⟩, fun uE u' hst hu' => hSort2 uE u' hst hu'⟩
  obtain ⟨hfp1, hS1e, hsub⟩ :=
    liveFootprint_union_reach_obj (hNoDang hmC0) hfpC0
      (UnivTcCicRuntimeWpCore.liveExprIn_liveObjAt hdeLive)
  exact hC (fun _ hc => by cases hc) hmC0 hfp1 hS1e
    hdeLive (fun _ => hbvr') hpreC fun ok r err H1 m'' hbr1 hm1 hres =>
      let ⟨hbr1', hm1'⟩ := hback (borrowStepH_anti hsub hbr1) hm1
      hQ' ok r err H1 m'' hbr1' hm1' fun hok =>
        let ⟨hfr, hpost⟩ := hres hok
        ⟨hfrBack hm1 (freshOwnedH_anti hsub hfr), by
          obtain ⟨rE, ev, tyv, u, hdr, hbvr, hchk, htrE, htrR, hT, hU⟩ :=
            tcInferPostCastB_to_closed hb13 hΔ0 hpost
          exact ⟨rE, ev, tyv, u, (hb1.den_expr_eq H1 r rE).mpr hdr, hbvr, hchk, htrE, htrR,
            hT, hU⟩⟩

private theorem mkWhnf2_aux {Frame InBound bud cfg oc v invH_C2 invH_2b2}
    (hHeapB : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m →
      VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud cfg.env lps v H)
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    {Γc k Δ lps}
    (hC : TcCalleeWhnfH Frame InBound bud cfg.env oc cfg.lkenv cfg.rt cfg.tc invH_C2 Γc k Δ lps v) :
    UnivTcWhnfDeepWpBase.WhnfFnOkH cfg invH_2b2 Γc k Δ lps := by
  intro H1 R1 A1 x xE x' T F1 m' Q' hFr1 hm1 hdx hRx htr hT hQ'
  obtain ⟨Fr1, hmC1, hfp1, hback, hfrBack⟩ := hb2.from_2b2 hFr1 hm1
  have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
  have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
  have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
  have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 x xE hdx).1 htr
  obtain ⟨T_b, hTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT
  exact hC hmC1 hfp1 hRx hdx hlc (hb13.coh_of_live hdx hlc htr) htr hTb
    fun ok r err H2 m'' hbr2 hm2 hres =>
      hQ' ok r err H2 m'' (hback hbr2 hm2).1 (fun _ => (hback hbr2 hm2).2) fun hok =>
        let ⟨hfr, r', hden', hdeq'⟩ := hres hok
        ⟨(hfrBack hfr hm2).2, r', denVOfHC_to_denVOfH hden',
          .defeq hconvT (hb13.to13 hCtx1 hdeq')⟩

private theorem mkLkWhnf2_aux {Frame InBound bud cfg oc v invH_C2 invH_2b2}
    (hHeapB : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m →
      VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud cfg.env lps v H)
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    {Γc k Δ lps}
    (hC : TcCalleeLkWhnfH Frame InBound bud cfg.env oc cfg.lkenv cfg.tc invH_C2 Γc k Δ lps v) :
    UnivTcWhnfDeepWpBase.LkWhnfOkH cfg invH_2b2 Γc k Δ lps := by
  intro H1 R1 A1 x x' T F1 m' Q' hFr1 hm1 ⟨xE, hdx, htr⟩ hRx hT hQ'
  obtain ⟨Fr1, hmC1, hfp1, hback, hfrBack⟩ := hb2.from_2b2 hFr1 hm1
  have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
  have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
  have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
  have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 x xE hdx).1 htr
  obtain ⟨T_b, hTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT
  exact hC hmC1 hfp1 hRx ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htr, htr⟩ hTb
    fun r H2 m'' hbr2 hm2 hres =>
      hQ' r H2 m'' (hback hbr2 hm2).1 (fun _ => (hback hbr2 hm2).2) fun hr0 =>
        let ⟨hfr, r', hden', hdeq'⟩ := hres hr0
        ⟨(hfrBack hfr hm2).2, r', denVOfHC_to_denVOfH hden',
          .defeq hconvT (hb13.to13 hCtx1 hdeq')⟩

private theorem mkLkWhnfCore2_aux {Frame InBound bud cfg oc v invH_C2 invH_2b2}
    (hHeapB : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m →
      VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud cfg.env lps v H)
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    {Γc k Δ lps}
    (hC : TcCalleeLkWhnfCoreH Frame InBound bud cfg.env oc cfg.lkenv cfg.tc invH_C2 Γc k Δ lps v) :
    UnivTcWhnfDeepWpBase.LkWhnfCoreOkH cfg invH_2b2 Γc k Δ lps := by
  intro H1 R1 A1 x x' T cr' cp' F1 m' Q' hFr1 hm1 ⟨xE, hdx, htr⟩ hRx hT hQ'
  obtain ⟨Fr1, hmC1, hfp1, hback, hfrBack⟩ := hb2.from_2b2 hFr1 hm1
  have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
  have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
  have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
  have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 x xE hdx).1 htr
  obtain ⟨T_b, hTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT
  exact hC hmC1 hfp1 hRx ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htr, htr⟩ hTb
    fun r H2 m'' hbr2 hm2 hres =>
      hQ' r H2 m'' (hback hbr2 hm2).1 (fun _ => (hback hbr2 hm2).2) fun hr0 =>
        let ⟨hfr, r', hden', hdeq'⟩ := hres hr0
        ⟨(hfrBack hfr hm2).2, r', denVOfHC_to_denVOfH hden',
          .defeq hconvT (hb13.to13 hCtx1 hdeq')⟩

private theorem mkLkInfer2_aux {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hHeapB : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m →
      VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud cfg.env lps v H)
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    {Γc k Δ lps}
    (hC : TcCalleeLkInferH Frame InBound bud cfg.env oc cfg.lkenv cfg.tc invH_C2 Γc k Δ lps v) :
    UnivTcWhnfDeepWpBase.LkInferOkH cfg invH_2b2 Γc k Δ lps := by
  intro H1 R1 A1 x xE F1 m' Q' hFr1 hm1 hdx hRx hpre hQ'
  obtain ⟨Fr1, hmC1, hfp1, hback, hfrBack⟩ := hb2.from_2b2 hFr1 hm1
  obtain ⟨xV, T, htr, hT⟩ := hpre rfl
  have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
  have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
  have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
  have ⟨hBx, _, hSort2⟩ := hHB1 x xE hdx
  have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 hBx htr
  obtain ⟨T_b, hTb, _, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT
  have hpreC : TcInferPreCastB InBound bud cfg.env oc cfg.lkenv lps v Δ true xE :=
    ⟨(fun hc => by cases hc), fun _ =>
      ⟨⟨xV, T_b, htr, hTb⟩, fun uE u' hst hu' => hSort2 uE u' hst hu'⟩⟩
  exact hC hmC1 hfp1 hRx hdx hlc hpreC fun r H2 m'' hbr2 hm2 hres =>
    hQ' r H2 m'' (hback hbr2 hm2).1 (fun _ => (hback hbr2 hm2).2) fun hr0 =>
      let ⟨hfr, hpost⟩ := hres hr0
      ⟨(hfrBack hfr hm2).2, tcInferPostCastB_to_postH hb13 hΔ1 hpost⟩

private theorem wrapOpt2_aux {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    {H S Fr Δ lps k e' A R A0 F Q}
    (hFr : LkExtFramed A0 F)
    (hHeapB : ∀ {H' m'}, invH_C2 H' Fr Δ lps k m' →
      VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud cfg.env lps v H')
    (heT : HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' A)
    (hB : ∀ {H' m'}, LkHeapLeOn (UnivTcWhnfDeepWpBase.RcReach cfg H R) H H' →
      (invH_2b2 H' R A0 Δ lps k ⋆ F) m' → BorrowStepH S H H' ∧ invH_C2 H' Fr Δ lps k m')
    (hF : ∀ {H' r m'}, LkHeapLeOn (UnivTcWhnfDeepWpBase.RcReach cfg H R) H H' →
      LkLiveObjAtH H' r →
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
      obtain ⟨hbr', hfr', hmC'⟩ := hF hle (UnivTcCicRuntimeWpCore.liveExprIn_liveObjAt hdr) hm'
      have hRr : UnivTcWhnfDeepWpBase.RcReach cfg H' (UnivTcWhnfDeepWpBase.rcAdd1 R r) r :=
        TwoZoneReach.root (by
          dsimp only [UnivTcWhnfDeepWpBase.rcSupp, UnivTcWhnfDeepWpBase.rcFull,
            UnivTcWhnfDeepWpBase.rcAdd1]
          rw [ite_eq_left rfl]; omega)
      have hlcR := hb2.lc_reach hFr hm' hRr hdr
      have ⟨hΔ', hHB'⟩ := hHeapB hmC'
      have hCtx' := vLCtxLevelsOk_toVCtx hΔ'
      have ⟨⟨heW, heOk⟩, _, ⟨hAW, hAOk⟩⟩ := hb13.castB_levels_ok hCtx' heT
      have ⟨hrW, hrOk⟩ := hb13.tr_term_levels_ok hΔ' (hHB' r rE hdr).1 htrR
      exact hQ true true r err H' m' hbr' hmC' fun _ _ =>
        ⟨hfr', r', ⟨rE, hdr, hlcR, hb13.coh_of_live hdr hlcR htrR, htrR⟩,
          hb13.of13 hCtx' heW heOk hrW hrOk hAW hAOk hdeq⟩

private theorem wrapExp2_aux {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hb2 : Sf2b2ToSfC2Bridge Frame cfg invH_C2 invH_2b2)
    {H S Fr Δ lps k e' A R A0 F Q}
    (hFr : LkExtFramed A0 F)
    (hHeapB : ∀ {H' m'}, invH_C2 H' Fr Δ lps k m' →
      VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud cfg.env lps v H')
    (heT : HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx e' A)
    (hB : ∀ {H' m'}, LkHeapLeOn (UnivTcWhnfDeepWpBase.RcReach cfg H R) H H' →
      (invH_2b2 H' R A0 Δ lps k ⋆ F) m' → BorrowStepH S H H' ∧ invH_C2 H' Fr Δ lps k m')
    (hF : ∀ {H' r m'}, LkHeapLeOn (UnivTcWhnfDeepWpBase.RcReach cfg H R) H H' →
      LkLiveObjAtH H' r →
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
    obtain ⟨hbr', hfr', hmC'⟩ := hF hle (UnivTcCicRuntimeWpCore.liveExprIn_liveObjAt hdr) hm'
    have hRr : UnivTcWhnfDeepWpBase.RcReach cfg H' (UnivTcWhnfDeepWpBase.rcAdd1 R r) r :=
      TwoZoneReach.root (by
        dsimp only [UnivTcWhnfDeepWpBase.rcSupp, UnivTcWhnfDeepWpBase.rcFull,
          UnivTcWhnfDeepWpBase.rcAdd1]
        rw [ite_eq_left rfl]; omega)
    have hlcR := hb2.lc_reach hFr hm' hRr hdr
    have ⟨hΔ', hHB'⟩ := hHeapB hmC'
    have hCtx' := vLCtxLevelsOk_toVCtx hΔ'
    have ⟨⟨heW, heOk⟩, _, ⟨hAW, hAOk⟩⟩ := hb13.castB_levels_ok hCtx' heT
    have ⟨hrW, hrOk⟩ := hb13.tr_term_levels_ok hΔ' (hHB' r rE hdr).1 htrR
    exact hQ true r err H' m' hbr' hmC' fun _ =>
      ⟨hfr', r', ⟨rE, hdr, hlcR, hb13.coh_of_live hdr hlcR htrR, htrR⟩,
        hb13.of13 hCtx' heW heOk hrW hrOk hAW hAOk hdeq⟩

private theorem deep_reduce_nat_aux {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Γext Γc : Env}
    (hHeapB : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m →
      VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud cfg.env lps v H)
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
  have hCtx := vLCtxLevelsOk_toVCtx (hHeapB hm).1
  refine h2b2.reduce_nat_realizes hext hFr hm2 (denVOfHC_to_denVOfH hden)
    (hSR _ (Or.inl hSe)) (hb13.hasType_to13 hCtx hT) (mkWhnf2_aux hHeapB hb13 hb2 hWhnf) ?_ ?_ ?_ ?_
    (wrapOpt2_aux hb13 hb2 hFr (fun hm' => hHeapB hm') hT hB hF hQ)
  · intro H1 R1 A1 op x cs fnm a1E a2E x' T F1 m' Q' hFr1 hm1 hdx hRx hmOp htr hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
    have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
    have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
    have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 x _ hdx).1 htr
    obtain ⟨T_b, hTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT1
    exact hBin hmC1 hfp1 hRx hmOp hdx hlc (hb13.coh_of_live hdx hlc htr) htr hTb
      fun ok hv r err H2 m'' hbr2 hm2' hres =>
        hQ' ok hv r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2)
          fun hok hhv => let ⟨hfr, r', hd', hdeq'⟩ := hres hok hhv
            ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd',
              .defeq hconvT (hb13.to13 hCtx1 hdeq')⟩
  · intro H1 R1 A1 x fnm a1E a2E x' T F1 m' Q' hFr1 hm1 hdx hRx hfn htr hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
    have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
    have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
    have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 x _ hdx).1 htr
    obtain ⟨T_b, hTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT1
    exact hPow hmC1 hfp1 hRx hfn hdx hlc (hb13.coh_of_live hdx hlc htr) htr hTb
      fun ok hv r err H2 m'' hbr2 hm2' hres =>
        hQ' ok hv r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2)
          fun hok hhv => let ⟨hfr, r', hd', hdeq'⟩ := hres hok hhv
            ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd',
              .defeq hconvT (hb13.to13 hCtx1 hdeq')⟩
  · intro H1 R1 A1 x fnm a1E a2E x' T F1 m' Q' hFr1 hm1 hdx hRx hfn htr hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
    have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
    have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
    have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 x _ hdx).1 htr
    obtain ⟨T_b, hTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT1
    exact hShl hmC1 hfp1 hRx hfn hdx hlc (hb13.coh_of_live hdx hlc htr) htr hTb
      fun ok hv r err H2 m'' hbr2 hm2' hres =>
        hQ' ok hv r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2)
          fun hok hhv => let ⟨hfr, r', hd', hdeq'⟩ := hres hok hhv
            ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd',
              .defeq hconvT (hb13.to13 hCtx1 hdeq')⟩
  · intro H1 R1 A1 op x fnm a1E a2E x' T F1 m' Q' hFr1 hm1 hdx hRx hmPr htr hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
    have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
    have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
    have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 x _ hdx).1 htr
    obtain ⟨T_b, hTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT1
    exact hPred hmC1 hfp1 hRx hmPr hdx hlc (hb13.coh_of_live hdx hlc htr) htr hTb
      fun ok hv r err H2 m'' hbr2 hm2' hres =>
        hQ' ok hv r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2)
          fun hok hhv => let ⟨hfr, r', hd', hdeq'⟩ := hres hok hhv
            ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd',
              .defeq hconvT (hb13.to13 hCtx1 hdeq')⟩

private theorem deep_whnf_core_app_aux {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Γext Γc : Env}
    (hHeapB : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m →
      VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud cfg.env lps v H)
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
  have hCtx := vLCtxLevelsOk_toVCtx (hHeapB hm).1
  refine h2b2.whnf_core_app_realizes hext hFr hm2 hde (hSR _ (Or.inl hSe)) htr
    (hb13.hasType_to13 hCtx hT) ?_ ?_ ?_
    (wrapExp2_aux hb13 hb2 hFr (fun hm' => hHeapB hm') hT hB hF hQ)
  · intro H1 R1 A1 x x' T cr' cp' F1 m' Q' hFr1 hm1 ⟨xE, hdx, htr1⟩ hRx hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
    have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
    have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
    have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 x xE hdx).1 htr1
    obtain ⟨T_b, hTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT1
    exact hWC hmC1 hfp1 hRx ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htr1, htr1⟩ hTb
      fun ok r err H2 m'' hbr2 hm2' hres =>
        hQ' ok r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2)
          fun hok => let ⟨hfr, r', hd', hdeq'⟩ := hres hok
            ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd',
              .defeq hconvT (hb13.to13 hCtx1 hdeq')⟩
  · intro H1 R1 A1 x x' T cr' cp' ca' F1 m' Q' hFr1 hm1 ⟨xE, hdx, htr1⟩ hRx hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
    have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
    have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
    have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 x xE hdx).1 htr1
    obtain ⟨T_b, hTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT1
    exact hWCC hmC1 hfp1 hRx ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htr1, htr1⟩ hTb
      fun ok r err H2 m'' hbr2 hm2' hres =>
        hQ' ok r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2)
          fun hok => let ⟨hfr, r', hd', hdeq'⟩ := hres hok
            ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd',
              .defeq hconvT (hb13.to13 hCtx1 hdeq')⟩
  · intro H1 R1 A1 x x' T cr' cp' F1 m' Q' hFr1 hm1 ⟨xE, hdx, htr1⟩ hRx hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
    have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
    have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
    have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 x xE hdx).1 htr1
    obtain ⟨T_b, hTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT1
    exact hRec hmC1 hfp1 hRx ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htr1, htr1⟩ hTb
      fun r H2 m'' hbr2 hm2' hres =>
        hQ' r H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2) fun hr0 =>
          let ⟨hfr, r', hd', hdeq'⟩ := hres hr0
          ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd',
            .defeq hconvT (hb13.to13 hCtx1 hdeq')⟩

private theorem deep_induct_rec_aux {Frame : Type} {InBound : Nat → Prop} {bud : VBudget}
    {cfg : UnivTcWhnfDeepWpBase.WhnfRecCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    {invH_C2 : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {invH_2b2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap →
      VLCtx → List LkName → Nat → Mem 64 → Prop}
    {Γext Γc : Env}
    (hHeapB : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m →
      VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud cfg.env lps v H)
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
  have hCtx := vLCtxLevelsOk_toVCtx (hHeapB hm).1
  refine h2b2.induct_rec_realizes hext hFr hm2 (denVOfHC_to_denVOfH hden) (hSR _ (Or.inl hSe))
    (hb13.hasType_to13 hCtx hT) (mkLkInfer2_aux hHeapB hb13 hb2 hInf) ?_
    (mkLkWhnf2_aux hHeapB hb13 hb2 hWhnf) (mkLkWhnfCore2_aux hHeapB hb13 hb2 hWCore) ?_ ?_
    (wrapOpt2_aux hb13 hb2 hFr (fun hm' => hHeapB hm') hT hB hF hQ)
  · intro H1 R1 A1 x xE F1 m' Q' hFr1 hm1 hdx hRx hpre hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, _⟩ := hb2.from_2b2 hFr1 hm1
    obtain ⟨xv, T, htr, hT1⟩ := hpre rfl
    have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
    have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
    have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
    have ⟨hBx, _, hSort2⟩ := hHB1 x xE hdx
    have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 hBx htr
    obtain ⟨T_b, hTb, _, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT1
    have hpreC : TcInferPreCastB InBound bud cfg.env oc cfg.lkenv lps v Δ true xE :=
      ⟨(fun hc => by cases hc), fun _ =>
        ⟨⟨xv, T_b, htr, hTb⟩, fun uE u' hst hu' => hSort2 uE u' hst hu'⟩⟩
    exact hIsProp hmC1 hfp1 hRx hdx hlc (Or.inl hpreC) fun res H2 m'' hbr2 hm2' _ =>
      hQ' res H2 m'' (hback1 hbr2 hm2').1 (hback1 hbr2 hm2').2
  · intro H1 R1 A1 iv np x flags indV x' T F1 m' Q' hFr1 hm1 hiv hRiv hK' hnp
      ⟨xE, hdx, htrx⟩ hRx hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
    have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
    have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
    have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 x xE hdx).1 htrx
    obtain ⟨T_b, hTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT1
    exact hToK hmC1 hfp1 hRiv hRx (hb2.kTarget_of_2b2 hiv hK' hnp)
      ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htrx, htrx⟩ hTb
      fun ok r err H2 m'' hbr2 hm2' hres =>
        hQ' ok r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2) fun hok =>
          let ⟨hfr, r', hd', hdeq'⟩ := hres hok
          ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd',
            .defeq hconvT (hb13.to13 hCtx1 hdeq')⟩
  · intro H1 R1 A1 iv x flags indV x' T F1 m' Q' hFr1 hm1 hiv hRiv hfind
      ⟨xE, hdx, htrx⟩ hRx hT1 hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlc := hb2.lc_reach hFr1 hm1 hRx hdx
    have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
    have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
    have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 x xE hdx).1 htrx
    obtain ⟨T_b, hTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hT1
    exact hToStr hmC1 hfp1 hRiv hRx ⟨indV, hiv, hfind⟩
      ⟨xE, hdx, hlc, hb13.coh_of_live hdx hlc htrx, htrx⟩ hTb
      fun ok r err H2 m'' hbr2 hm2' hres =>
        hQ' ok r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2) fun hok =>
          let ⟨hfr, r', hd', hdeq'⟩ := hres hok
          ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd',
            .defeq hconvT (hb13.to13 hCtx1 hdeq')⟩

public section

/-! ## 4. Complete `21/21` `SF-2b1` + `SF-2b2` → `SF-C2` Assembly Theorem -/

/-- **Master `21/21` `TcLowerDeepInvH` Assembly (`tcLowerDeepInvH_of_sf2b1_sf2b2`):**
Directly wires `SF-2b1`'s `TcLowerDeepInferFramed` (`infer_const`, `infer_proj`, `inst1_app`,
`inst1_let`) + `SF-2b2`'s `TcLowerDeepWhnfRecPartH` (`12/13` fields: `reduce_proj_core`,
`reduce_{bin_nat_op,pow,shiftLeft,bin_nat_pred,nat}`, `whnf_core_app`, `quot_rec`,
`mk_nullary_cnstr`, `expand_eta_struct`, `to_cnstr_when_structure`, `induct_rec`) +
`SfDeepWaveBEdgeGaps` (`5` signature-edge-gap fields) into ALL **`21/21`** fields of `SF-C2`'s
`TcLowerDeepInvH` — using contradiction-free `SfCastB13Bridge` + `LkHeapLevelsBound` (`[P0-1]`)
and `liveFootprint_union_reach_obj` (`[P0-2]`)! -/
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
    (hNoDang : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m → LkHeapNoDanglingH H)
    (hHeapB : ∀ {H Fr Δ lps k m}, invH_C2 H Fr Δ lps k m →
      VLCtxLevelsOk InBound bud lps.length v Δ ∧ LkHeapLevelsBound InBound bud cfg.env lps v H)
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
    have ⟨hΔ, hHB⟩ := hHeapB hm
    have hBe := (hHB e _ hde).1
    obtain ⟨ext, head, F, hm1, hlf1, hback, hfrBack⟩ := hb1.to_2b1 hm hfp
    exact h2b1.infer_const_realizes hext hlf1 hm1 ((hb1.den_expr_eq _ _ _).mpr hde)
      (tcInferPreCastB_to_13 hb13 hΔ hpre) fun ok r err H' m' hbr1 hm' hres =>
        let ⟨hbrC, hmC⟩ := hback hbr1 hm'
        hQ ok r err H' m' hbrC hmC fun hok =>
          let ⟨hfr1, hpost1⟩ := hres hok
          ⟨hfrBack hm' hfr1, tcInferPostClosed_to_castB hb13 (hHeapB hmC).1 hBe (hHeapB hmC).2 (by
            obtain ⟨rE, ev, tyv, u, hdr, hbvr, hchk, htrE, htrR, hT, hU⟩ := hpost1
            exact ⟨rE, ev, tyv, u, (hb1.den_expr_eq H' r rE).mp hdr, hbvr, hchk, htrE, htrR,
              hT, hU⟩)⟩
  infer_lambda_realizes := hEdges.infer_lambda_realizes
  infer_pi_realizes := hEdges.infer_pi_realizes
  infer_app_io_realizes := hEdges.infer_app_io_realizes
  infer_let_realizes := hEdges.infer_let_realizes
  infer_proj_realizes := by
    intro Γc hext H S Fr k Δ lps e io sn idx pe m Q _ hm hfp _ hde hlc hpre hInf hWhnf hQ
    have ⟨hΔ, hHB⟩ := hHeapB hm
    have hBe := (hHB e _ hde).1
    obtain ⟨ext, head, F, hm1, hlf1, hback, hfrBack⟩ := hb1.to_2b1 hm hfp
    refine h2b1.infer_proj_realizes hext hlf1 hm1 ((hb1.den_expr_eq _ _ _).mpr hde) hlc
      (tcInferPreCastB_to_13 hb13 hΔ hpre) ?_ ?_ fun ok r err H' m' hbr1 hm' hres =>
        let ⟨hbrC, hmC⟩ := hback hbr1 hm'
        hQ ok r err H' m' hbrC hmC fun hok =>
          let ⟨hfr1, hpost1⟩ := hres hok
          ⟨hfrBack hm' hfr1, tcInferPostClosed_to_castB hb13 (hHeapB hmC).1 hBe (hHeapB hmC).2 (by
            obtain ⟨rE, ev, tyv, u, hdr, hbvr, hchk, htrE, htrR, hT, hU⟩ := hpost1
            exact ⟨rE, ev, tyv, u, (hb1.den_expr_eq H' r rE).mp hdr, hbvr, hchk, htrE, htrR,
              hT, hU⟩)⟩
    · intro H0 ext0 head0 e' io' eE' m' Q' S0 F' hlf0 hm0 hde' hbvr' hpre' hQ'
      exact mkInfer1_aux hNoDang hHeapB hb13 hb1 hInf hlf0 hm0 hde' hbvr' hpre' hQ'
    · intro H0 ext0 head0 e' v' A m' Q' S0 F' hlf0 hm0 ⟨eE, hde', hbvr', htr'⟩ hT' hQ'
      obtain ⟨Fr0, hmC0, hfpC0, hback0, hfrBack0⟩ := hb1.from_2b1 hm0 hlf0
      have hdeL := (hb1.den_expr_eq H0 e' eE).mp hde'
      have ⟨hΔ0, hHB0⟩ := hHeapB hmC0
      have hCtx0 := vLCtxLevelsOk_toVCtx hΔ0
      have ⟨heW, heOk⟩ := hb13.tr_term_levels_ok hΔ0 (hHB0 e' eE hdeL).1 htr'
      obtain ⟨A_b, hAb, ⟨uA, hconvA⟩, _⟩ := hb13.bounded_type_of13 hCtx0 heW heOk hT'
      obtain ⟨hfp1, hS1e, hsub⟩ :=
        liveFootprint_union_reach_obj (hNoDang hmC0) hfpC0
          (UnivTcCicRuntimeWpCore.liveExprIn_liveObjAt hdeL)
      exact hWhnf hmC0 hfp1 hS1e
        ⟨eE, hdeL, hbvr', hb13.coh_of_live hdeL hbvr' htr', htr'⟩ hAb
        fun r H1 m'' hbr1 hm1 hres =>
          let ⟨hbr1', hm1'⟩ := hback0 (borrowStepH_anti hsub hbr1) hm1
          hQ' r H1 m'' hbr1' hm1' fun hr0 =>
            let ⟨hfr, r', ⟨rE, hdr, hlc', _, htrR⟩, hdeq'⟩ := hres hr0
            ⟨hfrBack0 hm1 (freshOwnedH_anti hsub hfr), r',
              ⟨rE, (hb1.den_expr_eq H1 r rE).mpr hdr, hlc', htrR⟩,
              .defeq hconvA (hb13.to13 hCtx0 hdeq')⟩
  inst1_app_sound := fun H S Fr Δ lps k fb arg nm domE bodyE bi fE aE f' a' A' A2' B' u m Q
      _ hm hfp hfb harg hlcPi hlcA hpi hf' ha' hfT haT hBu hconv hQ => by
    have hΔ := (hHeapB hm).1
    have hCtx := vLCtxLevelsOk_toVCtx hΔ
    obtain ⟨ext, head, F, hm1, hlf1, hback, hfrBack⟩ := hb1.to_2b1 hm hfp
    exact h2b1.inst1_app_sound H ext head Δ lps k fb arg nm domE bodyE bi fE aE f' a' A' A2'
      B' u m S Q F hlf1 hm1 ((hb1.den_expr_eq _ _ _).mpr hfb) ((hb1.den_expr_eq _ _ _).mpr harg)
      hlcPi hlcA hpi hf' ha' (hb13.hasType_to13 hCtx hfT) (hb13.hasType_to13 hCtx haT)
      (hb13.to13 hCtx hconv) fun res H' m' hbr1 hm' hres =>
        let ⟨hbrC, hmC⟩ := hback hbr1 hm'
        hQ res H' m' hbrC hmC fun hr0 => by
          obtain ⟨hfr1, rE, ev, tyv, u', hdr, hbvr, hchk, htrE, htrR, hT, hU⟩ := hres hr0
          have hdrL := (hb1.den_expr_eq H' res rE).mp hdr
          have ⟨hΔ', hHB'⟩ := hHeapB hmC
          have hCtx' := vLCtxLevelsOk_toVCtx hΔ'
          have hBr := (hHB' res rE hdrL).1
          have happT : HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx
              (.app f' a') (B'.inst a' 0) := .appDF hfT (.defeq hBu hconv haT)
          have ⟨heW, heOk⟩ := hb13.tr_term_levels_ok_of_hasTypeCastB hΔ' (.app hf' ha') happT htrE
          have ⟨hrW, hrOk⟩ := hb13.tr_term_levels_ok hΔ' hBr htrR
          obtain ⟨u_b, hu_b, hU_b⟩ := hb13.bounded_sort_of13 hCtx' hrW hrOk hU
          exact ⟨hfrBack hm' hfr1, rE, ev, tyv, u_b, hdrL, hbvr,
            hb13.coh_of_live hdrL hbvr htrR,
            hb13.tcCheckRule_app_to_castB hΔ' hf' ha' hfT haT hBu hconv hBr hchk,
            htrE, htrR,
            hb13.hasType_of13 hCtx' heW heOk hrW (hb13.term_to_type_levels_ok hrOk) hT,
            hu_b, hU_b⟩
  inst1_let_sound := fun H S Fr Δ lps k lb lv nm ty val body nd e' A m Q _ hm hfp hlb hlv hlc
      hlet heT hQ => by
    have hΔ := (hHeapB hm).1
    have hCtx := vLCtxLevelsOk_toVCtx hΔ
    obtain ⟨ext, head, F, hm1, hlf1, hback, hfrBack⟩ := hb1.to_2b1 hm hfp
    exact h2b1.inst1_let_sound H ext head Δ lps k lb lv nm ty val body nd e' A m S Q F
      hlf1 hm1 ((hb1.den_expr_eq _ _ _).mpr hlb) ((hb1.den_expr_eq _ _ _).mpr hlv) hlc hlet
      (hb13.hasType_to13 hCtx heT) fun res H' m' hbr1 hm' hres =>
        let ⟨hbrC, hmC⟩ := hback hbr1 hm'
        hQ res H' m' hbrC hmC fun hr0 =>
          let ⟨hfr1, r', ⟨rE, hdr, hbvr, htrR⟩, hdeq⟩ := hres hr0
          have hdrL := (hb1.den_expr_eq H' res rE).mp hdr
          have ⟨hΔ', hHB'⟩ := hHeapB hmC
          have hCtx' := vLCtxLevelsOk_toVCtx hΔ'
          have ⟨⟨heW, heOk⟩, _, ⟨hAW, hAOk⟩⟩ := hb13.castB_levels_ok hCtx' heT
          have ⟨hrW, hrOk⟩ := hb13.tr_term_levels_ok hΔ' (hHB' res rE hdrL).1 htrR
          ⟨hfrBack hm' hfr1, r', ⟨rE, hdrL, hbvr, hb13.coh_of_live hdrL hbvr htrR, htrR⟩,
            hb13.of13 hCtx' heW heOk hrW hrOk hAW hAOk hdeq⟩
  reduce_proj_core_realizes := by
    intro Γc hext H S Fr k Δ lps c sn idx snN idxN inner' innerTy innerTyB c' proj' projTy A m Q
      _ hm hfp hSc hdenC hsn hidx hdeqIn htrP hprojT hWhnf hQ
    have hCtx := vLCtxLevelsOk_toVCtx (hHeapB hm).1
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ :=
      hb2.to_2b2 hm hfp (UnivTcCicRuntimeWpCore.liveNameIn_liveObjAt hsn)
    exact h2b2.reduce_proj_core_realizes hext hFr hm2 (denVOfHC_to_denVOfH hdenC)
      (hSR _ (Or.inl hSc)) hsn (hSR _ (Or.inr rfl)) hidx
      (hb13.trProj_inner_cast htrP (hb13.to13 hCtx hdeqIn)) htrP
      (hb13.hasType_to13 hCtx hprojT) (mkWhnf2_aux hHeapB hb13 hb2 hWhnf)
      (wrapOpt2_aux hb13 hb2 hFr (fun hm' => hHeapB hm') hprojT hB hF hQ)
  reduce_bin_nat_op_realizes := by
    intro Γc hext H S Fr k Δ lps op e cs fnm a1E a2E e' A m Q _ hm hfp hSe hmOp hde _ _ htr hT
      hWhnf hQ
    have hCtx := vLCtxLevelsOk_toVCtx (hHeapB hm).1
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    exact h2b2.reduce_bin_nat_op_realizes hext hFr hm2 hde (hSR _ (Or.inl hSe)) hmOp htr
      (hb13.hasType_to13 hCtx hT) (mkWhnf2_aux hHeapB hb13 hb2 hWhnf)
      (wrapOpt2_aux hb13 hb2 hFr (fun hm' => hHeapB hm') hT hB hF hQ)
  reduce_pow_realizes := by
    intro Γc hext H S Fr k Δ lps e fnm a1E a2E e' A m Q _ hm hfp hSe hfn hde _ _ htr hT hWhnf hQ
    have hCtx := vLCtxLevelsOk_toVCtx (hHeapB hm).1
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    exact h2b2.reduce_pow_realizes hext hFr hm2 hde (hSR _ (Or.inl hSe)) hfn htr
      (hb13.hasType_to13 hCtx hT) (mkWhnf2_aux hHeapB hb13 hb2 hWhnf)
      (wrapOpt2_aux hb13 hb2 hFr (fun hm' => hHeapB hm') hT hB hF hQ)
  reduce_shiftLeft_realizes := by
    intro Γc hext H S Fr k Δ lps e fnm a1E a2E e' A m Q _ hm hfp hSe hfn hde _ _ htr hT hWhnf hQ
    have hCtx := vLCtxLevelsOk_toVCtx (hHeapB hm).1
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    exact h2b2.reduce_shiftLeft_realizes hext hFr hm2 hde (hSR _ (Or.inl hSe)) hfn htr
      (hb13.hasType_to13 hCtx hT) (mkWhnf2_aux hHeapB hb13 hb2 hWhnf)
      (wrapOpt2_aux hb13 hb2 hFr (fun hm' => hHeapB hm') hT hB hF hQ)
  reduce_bin_nat_pred_realizes := by
    intro Γc hext H S Fr k Δ lps op e fnm a1E a2E e' A m Q _ hm hfp hSe hmPr hde _ _ htr hT
      hWhnf hQ
    have hCtx := vLCtxLevelsOk_toVCtx (hHeapB hm).1
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    exact h2b2.reduce_bin_nat_pred_realizes hext hFr hm2 hde (hSR _ (Or.inl hSe)) hmPr htr
      (hb13.hasType_to13 hCtx hT) (mkWhnf2_aux hHeapB hb13 hb2 hWhnf)
      (wrapOpt2_aux hb13 hb2 hFr (fun hm' => hHeapB hm') hT hB hF hQ)
  reduce_nat_realizes := by
    intro Γc hext H S Fr k Δ lps e e' A m Q _ hm hfp hSe hden hT hWhnf hBin hPow hShl hPred hQ
    exact deep_reduce_nat_aux hHeapB hb13 hb2 h2b2 hext hm hfp hSe hden hT hWhnf hBin hPow hShl
      hPred hQ
  whnf_core_app_realizes := by
    intro Γc hext H S Fr k Δ lps e cr cp cache fE aE e' A m Q _ hm hfp hSe hde _ _ htr hT
      hWC hWCC hRec hQ
    exact deep_whnf_core_app_aux hHeapB hb13 hb2 h2b2 hext hm hfp hSe hde htr hT hWC hWCC hRec hQ
  quot_rec_realizes := by
    intro Γc hext H S Fr k Δ lps e e' A m Q _ hm hfp hSe hden hT hqi hWhnf hQ
    have hCtx := vLCtxLevelsOk_toVCtx (hHeapB hm).1
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    exact h2b2.quot_rec_realizes hext hFr hm2 (denVOfHC_to_denVOfH hden) (hSR _ (Or.inl hSe))
      (hb13.hasType_to13 hCtx hT) hqi (mkLkWhnf2_aux hHeapB hb13 hb2 hWhnf)
      (wrapOpt2_aux hb13 hb2 hFr (fun hm' => hHeapB hm') hT hB hF hQ)
  mk_nullary_cnstr_realizes := by
    intro Γc hext H S Fr k Δ lps iv ty np ty' w m Q _ hm hfp hSiv hSty hK hHead hdenTy _ hTyT hQ
    have hCtx := vLCtxLevelsOk_toVCtx (hHeapB hm).1
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    obtain ⟨indV, hiv, hK2, hnp⟩ := hb2.kTarget_to_2b2 hK
    have hHead2 := hb2.headConst_to_2b2 (hWfC2 hm) hHead hiv
    refine h2b2.mk_nullary_cnstr_realizes hext hFr hm2 hiv (hSR _ (Or.inl hSiv)) hK2 hnp hHead2
      (denVOfHC_to_denVOfH hdenTy) (hSR _ (Or.inl hSty)) (hb13.hasType_to13 hCtx hTyT)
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
        obtain ⟨hm', ncE, nc', T, hdnc, htrnc, hncShape, hncT, hKeq⟩ := hyes rfl rfl
        have hneSort : ∀ uE, lkStripMData ncE ≠ .sort uE := fun uE hEq => by
          rcases hncShape with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hEq
        obtain ⟨hbr', hfr', hmC'⟩ := hF hle (UnivTcCicRuntimeWpCore.liveExprIn_liveObjAt hdnc) hm'
        have hRnc : UnivTcWhnfDeepWpBase.RcReach cfg H' (UnivTcWhnfDeepWpBase.rcAdd1 R nc) nc :=
          TwoZoneReach.root (by
            dsimp only [UnivTcWhnfDeepWpBase.rcSupp, UnivTcWhnfDeepWpBase.rcFull,
              UnivTcWhnfDeepWpBase.rcAdd1]
            rw [ite_eq_left rfl]; omega)
        have hlcNc := hb2.lc_reach hFr hm' hRnc hdnc
        have ⟨hΔ', hHB'⟩ := hHeapB hmC'
        have hCtx' := vLCtxLevelsOk_toVCtx hΔ'
        have ⟨hncW, hncOk⟩ := hb13.tr_term_levels_ok hΔ' (hHB' nc ncE hdnc).1 htrnc
        obtain ⟨T_b, hncTb, _, hconvAll⟩ := hb13.bounded_type_of13 hCtx' hncW hncOk hncT
        exact hQ true true nc err H' m' hbr' hmC' fun _ _ =>
          ⟨hfr', ncE, nc', T_b, hdnc, hlcNc, hb13.coh_of_live hdnc hlcNc htrnc, htrnc, hneSort,
            hncTb, fun e' w' heT _ htyEq =>
              have ⟨⟨heW, heOk⟩, _, ⟨htyW, htyOk⟩⟩ := hb13.castB_levels_ok hCtx' heT
              have ⟨_, _, ⟨hwW, _⟩⟩ := hb13.castB_levels_ok hCtx' htyEq
              have htyEq13 := hb13.to13 hCtx' htyEq
              have hTbW : cfg.env.HasType lps.length Δ.toVCtx T_b (.sort w') :=
                .trans (.symm htyEq13) htyEq13
              hb13.of13 hCtx' heW heOk hncW hncOk htyW htyOk
                (hKeq e' w' (hb13.hasType_to13 hCtx' heT)
                  (.trans htyEq13 (hconvAll w' hwW hTbW)))⟩
  expand_eta_struct_realizes := by
    intro Γc hext H S Fr k Δ lps iv eType e eTy' e' A m Q _ hm hfp hSiv hSty hSe hEta hHead
      hdenTy hdenE heTy heA hQ
    have hCtx := vLCtxLevelsOk_toVCtx (hHeapB hm).1
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    obtain ⟨indV, hiv, hEta2⟩ := hb2.etaStruct_to_2b2 hEta
    have hHead2 := hb2.headConst_to_2b2 (hWfC2 hm) hHead hiv
    exact h2b2.expand_eta_struct_realizes hext hFr hm2 hiv (hSR _ (Or.inl hSiv)) hEta2 hHead2
      (denVOfHC_to_denVOfH hdenTy) (hSR _ (Or.inl hSty)) (denVOfHC_to_denVOfH hdenE)
      (hSR _ (Or.inl hSe)) (hb13.hasType_to13 hCtx heTy) (hb13.hasType_to13 hCtx heA)
      (wrapExp2_aux hb13 hb2 hFr (fun hm' => hHeapB hm') heA hB hF hQ)
  to_cnstr_when_K_realizes := hEdges.to_cnstr_when_K_realizes
  to_cnstr_when_structure_realizes := by
    intro Γc hext H S Fr k Δ lps iv e flags e' A m Q _ hm hfp hSiv hSe ⟨indV, hiv, hfind⟩ hden hT
      hEtaC hInf _ hWhnf _ hWCore _ hQ
    have hCtx := vLCtxLevelsOk_toVCtx (hHeapB hm).1
    obtain ⟨R, A0, F, hFr, hm2, hSR, hB, hF⟩ := hb2.to_2b2 hm hfp (Or.inl rfl)
    refine h2b2.to_cnstr_when_structure_realizes hext hFr hm2 hiv (hSR _ (Or.inl hSiv)) hfind
      (denVOfHC_to_denVOfH hden) (hSR _ (Or.inl hSe)) (hb13.hasType_to13 hCtx hT) ?_
      (mkLkInfer2_aux hHeapB hb13 hb2 hInf) (mkLkWhnf2_aux hHeapB hb13 hb2 hWhnf)
      (mkLkWhnfCore2_aux hHeapB hb13 hb2 hWCore)
      (wrapExp2_aux hb13 hb2 hFr (fun hm' => hHeapB hm') hT hB hF hQ)
    intro H1 R1 A1 iv' eTy x indV' eTy' x' T F1 m' Q' hFr1 hm1 hiv' hRiv' hEta' hHead'
      ⟨eTyE, hdTy, htrTy⟩ hRTy ⟨xE, hdx, htrx⟩ hRx hxTy hxT hQ'
    obtain ⟨Fr1, hmC1, hfp1, hback1, hfrBack1⟩ := hb2.from_2b2 hFr1 hm1
    have hlcTy := hb2.lc_reach hFr1 hm1 hRTy hdTy
    have hlcX := hb2.lc_reach hFr1 hm1 hRx hdx
    have ⟨hΔ1, hHB1⟩ := hHeapB hmC1
    have hCtx1 := vLCtxLevelsOk_toVCtx hΔ1
    have ⟨heTyW, heTyOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 eTy eTyE hdTy).1 htrTy
    have ⟨hxW, hxOk⟩ := hb13.tr_term_levels_ok hΔ1 (hHB1 x xE hdx).1 htrx
    obtain ⟨T_b, hTb, ⟨uT, hconvT⟩, _⟩ := hb13.bounded_type_of13 hCtx1 hxW hxOk hxT
    exact hEtaC hmC1 hfp1 hRiv' hRTy hRx (hb2.etaStruct_of_2b2 hiv' hEta')
      (hb2.headInd_of_2b2 hiv' hHead')
      ⟨eTyE, hdTy, hlcTy, hb13.coh_of_live hdTy hlcTy htrTy, htrTy⟩
      ⟨xE, hdx, hlcX, hb13.coh_of_live hdx hlcX htrx, htrx⟩
      (hb13.hasType_of13 hCtx1 hxW hxOk heTyW (hb13.term_to_type_levels_ok heTyOk) hxTy) hTb
      fun ok r err H2 m'' hbr2 hm2' hres =>
        hQ' ok r err H2 m'' (hback1 hbr2 hm2').1 (fun _ => (hback1 hbr2 hm2').2) fun hok =>
          let ⟨hfr, r', hd', hdeq'⟩ := hres hok
          ⟨(hfrBack1 hfr hm2').2, r', denVOfHC_to_denVOfH hd',
            .defeq hconvT (hb13.to13 hCtx1 hdeq')⟩
  induct_rec_realizes := by
    intro Γc hext H S Fr k Δ lps e cr cp e' A m Q _ hm hfp hSe hden hT hInf hIsProp hWhnf hWCore
      hToK hToStr hQ
    exact deep_induct_rec_aux hHeapB hb13 hb2 h2b2 hext hm hfp hSe hden hT hInf hIsProp hWhnf
      hWCore hToK hToStr hQ

/-! ## 5. Direct `SF-2b2` Compiled-C0 `LkRcAcc` / `LkDecOomSafe` Alignment & Genuine Non-Vacuity -/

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

/-- **Direct `SF-2b2` Compiled `TcConcreteInvH` ↔ `LkRcAcc` / `LkWorklistDropOomSafe` Bridge
(`sf2b2_concreteInvH_rcAcc_decOom_bridge`, `[P0-4]`):**
Aligns `SF-2b2`'s REAL 40-spec compiled `TcConcreteInvH` directly with exact `LkRcAcc` /
`LkRcInv` + unconditional OOM-safe `lkRcAcc_drop_oom_safe` (`LkWorklistDropOomSafe`) and
`UnivTcWhnfDeepWpDecOom.lk_dec_ext_uncond_wp` — ZERO `FreshOwnedH` demand, 100% compatible with
real `rc = 1#32 → rc = 2#32` `lk_inc`, and constructively inhabited on `SF-2b2`'s real
`nonvacuity_tcLowerDeepWhnfRecPartH_compiled`! -/
theorem sf2b2_concreteInvH_rcAcc_decOom_bridge :
    (∀ {H : LkHeapMap} {addrs : List (BitVec 64)} {R : BitVec 64 → Nat} {o : BitVec 64}
      {eo : LkHeapObj},
      LkHeapWf H → LkHeapNoDanglingH H →
      UnivTcWhnfDeepWpBase.LkRcAcc H addrs (UnivTcWhnfDeepWpBase.rcAdd1 R o) →
      H o = some eo → lkRcIsLastRef eo.hdr.rc = true →
      LkWorklistDropOomSafe LkPersistMap.empty (UnivTcWhnfDeepWpInstBase.LkRcDropPost H R)
        (addrs.erase o).length o eo (H.erase o) [] LkHeapMap.empty) ∧
    (UnivTcWhnfDeepWpInst.LkWhnfRecCompiledSpecs UnivTcWhnfDeepWpNv.nvCompiledΓ ∧
      ∃ (p1 : BitVec 64) (mLive : Mem 64),
        let H1 := LkHeapMap.empty.insert p1 UnivTcWhnfDeepWpNv.nvSort0Obj
        p1 ≠ 0#64 ∧ H1 p1 = some UnivTcWhnfDeepWpNv.nvSort0Obj ∧
        LiveExprIn H1 p1 (.sort .zero) ∧
        UnivTcWhnfDeepWpInstBase.TcConcreteInvH UnivTcWhnfDeepWpNv.nvCfg H1
          (UnivTcWhnfDeepWpBase.rcAdd1 (fun _ => 0) p1) AllocMap.empty .empty [] 5 mLive) :=
  ⟨fun hwf hnd hacc ho hlast =>
     UnivTcWhnfDeepWpInstBase.lkRcAcc_drop_oom_safe hwf hnd hacc ho hlast,
   UnivTcWhnfDeepWpNv.nv_compiledSpecs, UnivTcWhnfDeepWpNv.nv_tcConcreteInvH_nonempty⟩

private theorem lkHandlesSafe_cons_scalar_deep {H : LkHeapMap} {S : BitVec 64 → Prop}
    {o : BitVec 64} {rest : List (BitVec 64)} (hsc : o = 0#64 ∨ isTaggedScalar o = true)
    (h : LkHandlesSafe H S rest) : LkHandlesSafe H S (o :: rest) := by
  intro H0 hwf0 hnd0 hext0
  refine ⟨hsc.elim (fun h0 => h0 ▸ Or.inl rfl) (fun hs => Or.inr (Or.inl hs)),
    fun H' _ _ hst => ?_⟩
  have hReachEq : ∀ q, HeapReach H0 (fun r => r = o) q → q = o := fun q hq => by
    induction hq with
    | root heq => exact heq
    | step _ he ih =>
      subst ih
      rcases he with ⟨_, _, _, ⟨ho0, hns, _⟩, _⟩ | ⟨_, ⟨ho0, hns, _⟩, _⟩
      · rcases hsc with rfl | hs
        · exact (ho0 rfl).elim
        · rw [hns] at hs; cases hs
      · rcases hsc with rfl | hs
        · exact (ho0 rfl).elim
        · rw [hns] at hs; cases hs
  have hExt : LkHeapExt H0 H' := by
    have hall : ∀ p obj, H0 p = some obj → H' p = some obj := fun p obj hp => by
      refine hst.2.2.1 p obj hp fun hr => ?_
      have heq := hReachEq p hr; subst heq
      rcases hsc with rfl | hs
      · exact (hwf0 0#64 obj hp).1 rfl
      · rw [(hwf0 _ obj hp).2] at hs; cases hs
    refine ⟨fun p obj _ hp => ⟨obj, hall p obj hp, rfl, rfl, rfl, rfl⟩,
      fun p obj obj' _ hp hp' hrc => ?_⟩
    rw [hall p obj hp] at hp'; cases hp'; exact hrc
  exact lkHandlesSafe_mono_ext (LkHeapExt.trans hext0 hExt) h

private theorem lkHandlesSafe_insert_scalar_deep {H : LkHeapMap} {S : BitVec 64 → Prop}
    {o : BitVec 64} (hsc : o = 0#64 ∨ isTaggedScalar o = true) :
    ∀ {hs1 hs2 : List (BitVec 64)},
      LkHandlesSafe H S (hs1 ++ hs2) → LkHandlesSafe H S (hs1 ++ o :: hs2)
  | [], _, h => lkHandlesSafe_cons_scalar_deep hsc h
  | x :: rest, hs2, h => by
    intro H0 hwf0 hnd0 hext0
    obtain ⟨hd, htl⟩ := h H0 hwf0 hnd0 hext0
    have hSub : ∀ p, HeapReach H0 (fun q => S q ∨ ∃ y ∈ rest ++ o :: hs2, q = y) p →
        HeapReach H0 (fun q => S q ∨ ∃ y ∈ rest ++ hs2, q = y) p ∨ p = o := by
      intro p hp
      induction hp with
      | root hr =>
        rcases hr with hS | ⟨y, hy, hqy⟩
        · exact Or.inl (TwoZoneReach.root (Or.inl hS))
        · simp only [List.mem_append, List.mem_cons] at hy
          rcases hy with h1 | rfl | h2
          · exact Or.inl (TwoZoneReach.root (Or.inr ⟨y, List.mem_append_left _ h1, hqy⟩))
          · exact Or.inr hqy
          · exact Or.inl (TwoZoneReach.root (Or.inr ⟨y, List.mem_append_right _ h2, hqy⟩))
      | step _ he ih =>
        rcases ih with ih1 | rfl
        · exact Or.inl (TwoZoneReach.step ih1 he)
        · rcases he with ⟨_, _, _, ⟨ho0, hns, _⟩, _⟩ | ⟨_, ⟨ho0, hns, _⟩, _⟩
          · rcases hsc with rfl | hs
            · exact (ho0 rfl).elim
            · rw [hns] at hs; cases hs
          · rcases hsc with rfl | hs
            · exact (ho0 rfl).elim
            · rw [hns] at hs; cases hs
    have hLeEq : ∀ H',
        LkHeapLeOn (HeapReach H0 (fun q => S q ∨ ∃ y ∈ rest ++ hs2, q = y)) H0 H' →
        LkHeapLeOn (HeapReach H0 (fun q => S q ∨ ∃ y ∈ rest ++ o :: hs2, q = y)) H0 H' := by
      intro H' hle p obj hp ho
      rcases hSub p hp with hp1 | rfl
      · exact hle p obj hp1 ho
      · rcases hsc with rfl | hs
        · exact ((hwf0 0#64 obj ho).1 rfl).elim
        · rw [(hwf0 _ obj ho).2] at hs; cases hs
    have hd' : LkDecDropSafe H0
        (HeapReach H0 (fun q => S q ∨ ∃ y ∈ rest ++ o :: hs2, q = y)) x := by
      rcases hd with rfl | hxs | hsh | ⟨eo, steps, hxo, hlast, hdrop⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxs)
      · exact Or.inr (Or.inr (Or.inl hsh))
      · exact Or.inr (Or.inr (Or.inr ⟨eo, steps, hxo, hlast,
          UnivTcInferCoreWpRc.lkWorklistDropOomSafe_mono (fun H' hst => ⟨hLeEq H' hst.1, hst.2⟩)
            steps _ _ _ _ _ hdrop⟩))
    refine ⟨hd', fun H' hwf' hnd' hst => ?_⟩
    have hst' : LkDecStep (HeapReach H0 (fun q => S q ∨ ∃ y ∈ rest ++ hs2, q = y)) x H0 H' :=
      ⟨LkHeapLeOn.anti (fun _ hp => UnivTcInferCoreWpRc.heapReach_mono (fun _ hr =>
        hr.elim Or.inl fun ⟨y, hy, hqy⟩ => Or.inr ⟨y, by
          rcases List.mem_append.mp hy with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2), hqy⟩) hp) hst.1, hst.2⟩
    exact lkHandlesSafe_insert_scalar_deep hsc (htl H' hwf' hnd' hst')

private theorem lkHandlesSafe_of_scalars_deep {H : LkHeapMap} {S : BitVec 64 → Prop} :
    ∀ (hs : List (BitVec 64)), (∀ x ∈ hs, x = 0#64 ∨ isTaggedScalar x = true) →
      LkHandlesSafe H S hs
  | [], _ => trivial
  | x :: rest, hsc =>
    lkHandlesSafe_cons_scalar_deep (hsc x List.mem_cons_self)
      (lkHandlesSafe_of_scalars_deep rest fun y hy => hsc y (List.mem_cons_of_mem _ hy))

private theorem lkHandlesSafeR_of_scalars_deep {H : LkHeapMap} {S : BitVec 64 → Prop} :
    ∀ (hs : List (BitVec 64)), (∀ x ∈ hs, x = 0#64 ∨ isTaggedScalar x = true) →
      UnivTcInferCoreWpRc.LkHandlesSafeR (fun _ _ => False) H S hs
  | [], _ => trivial
  | x :: rest, hsc =>
    UnivTcInferCoreWpRc.lkHandlesSafeR_cons_scalar (hsc x List.mem_cons_self)
      (lkHandlesSafeR_of_scalars_deep rest fun y hy => hsc y (List.mem_cons_of_mem _ hy))

private theorem freshOwnedH_scalar_deep {H : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hsc : r = 0#64 ∨ isTaggedScalar r = true) : FreshOwnedH H H S r :=
  ⟨borrowStepH_refl S H, hsc.elim (fun h0 => h0 ▸ Or.inl rfl) (fun hs => Or.inr (Or.inl hs)),
   fun _ _ _ _ _ _ hSafe => lkHandlesSafe_insert_scalar_deep hsc hSafe⟩

private theorem inferFreshOwnedH_scalar_deep {H : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hsc : r = 0#64 ∨ isTaggedScalar r = true) :
    UnivTcInferCoreWpRc.FreshOwnedH (fun _ _ => False) H H S r :=
  ⟨UnivTcInferCoreWpRc.borrowStepH_refl (fun _ _ => False) S H,
   hsc.elim (fun h0 => h0 ▸ Or.inl rfl) (fun hs => Or.inr (Or.inl hs)),
   fun _ _ _ _ _ _ hSafe => UnivTcInferCoreWpRc.lkHandlesSafeR_insert_scalar hsc hSafe⟩

private theorem heapReach_all_scalars {H : LkHeapMap} {R : BitVec 64 → Prop}
    (hR : ∀ p, R p → p = 0#64 ∨ isTaggedScalar p = true) :
    ∀ {q}, HeapReach H R q → q = 0#64 ∨ isTaggedScalar q = true := by
  intro q hq
  induction hq with
  | root hr => exact hR _ hr
  | step _ hedge ih =>
    rcases hedge with ⟨_, _, _, ⟨h0, hns, _⟩, _⟩ | ⟨_, ⟨h0, hns, _⟩, _⟩
    · rcases ih with hq0 | hqs
      · exact False.elim (h0 hq0)
      · rw [hns] at hqs; cases hqs
    · rcases ih with hq0 | hqs
      · exact False.elim (h0 hq0)
      · rw [hns] at hqs; cases hqs

private theorem sort0_leaf_not_dropSafe {u : BitVec 64} {o : LkHeapObj}
    (hu : u = 0x2000#64) (hrc : o.hdr.rc = 1#32)
    (hch : o.pay.children = [1#64]) {S : BitVec 64 → Prop} (hSu : S u) :
    let H := LkHeapMap.empty.insert u o
    ¬ LkDecDropSafe H S u ∧ ¬ UnivTcInferCoreWpRc.LkDecDropSafe H S u := by
  intro H
  have hHu : H u = some o := by simp [H, LkHeapMap.insert]
  have hBad1 : ∀ {steps : Nat} {Post : LkHeapMap → Prop},
      (∀ H', Post H' → LkHeapLeOn S H H') →
      ¬ LkWorklistDropOomSafe LkPersistMap.empty Post steps u o (H.erase u) [] LkHeapMap.empty := by
    intro steps Post hPost hdrop
    cases steps with
    | zero =>
      dsimp only [LkWorklistDropOomSafe, LkDecChildrenOomPost] at hdrop
      rw [hch] at hdrop
      dsimp only [LkDecChildrenOomPost, LkDecChildOomPost] at hdrop
      rw [ite_eq_left (Or.inr (by decide))] at hdrop
      obtain ⟨o', ho', _⟩ := hPost _ hdrop.2.2 u o hSu hHu
      simp [LkHeapMap.erase] at ho'
    | succ k =>
      dsimp only [LkWorklistDropOomSafe, LkDecChildrenOomPost] at hdrop
      rw [hch] at hdrop
      dsimp only [LkDecChildrenOomPost, LkDecChildOomPost] at hdrop
      rw [ite_eq_left (Or.inr (by decide))] at hdrop
      rcases hdrop with ⟨_, _, hp⟩ | ⟨_, _, _, hq, _⟩
      · obtain ⟨o', ho', _⟩ := hPost _ hp u o hSu hHu
        simp [LkHeapMap.erase] at ho'
      · simp at hq
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h0 | hsc | ⟨op, hop, hgt⟩ | ⟨ep, steps, hep, _, hdrop⟩
    · subst hu; exact absurd h0 (by decide)
    · subst hu; exact absurd hsc (by decide)
    · rw [hHu] at hop; cases hop; rw [hrc] at hgt
      rcases hgt with ⟨hlt, _⟩ | hsk
      · exact absurd hlt (by decide)
      · exact absurd hsk (by decide)
    · rw [hHu] at hep; cases hep
      exact hBad1 (fun _ hst => hst.1) hdrop
  · rcases h with h0 | hsc | ⟨op, hop, hgt⟩ | ⟨ep, steps, hep, _, hdrop⟩
    · subst hu; exact absurd h0 (by decide)
    · subst hu; exact absurd hsc (by decide)
    · rw [hHu] at hop; cases hop; rw [hrc] at hgt
      rcases hgt with ⟨hlt, _⟩ | hsk
      · exact absurd hlt (by decide)
      · exact absurd hsk (by decide)
    · rw [hHu] at hep; cases hep
      exact hBad1 (fun _ hst => hst.1) hdrop

private theorem sort0_leaf_freshOwned_iff :
    let u : BitVec 64 := 0x2000#64
    let o : LkHeapObj :=
      { hdr := lkMkCtorHdr 3 1 8, cap := 24
      , pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data) }
    let H0 : LkHeapMap := LkHeapMap.empty.insert u o
    ∀ {S : BitVec 64 → Prop} {r : BitVec 64}, LiveFootprint H0 S →
      (UnivTcInferCoreWpRc.FreshOwnedH (fun _ _ => False) H0 H0 S r ↔ FreshOwnedH H0 H0 S r) := by
  intro u o H0 S r hfp
  have hHu : H0 u = some o := by simp [H0, LkHeapMap.insert]
  have hrc : o.hdr.rc = 1#32 := by decide
  have hch : o.pay.children = [1#64] := rfl
  have hscC : ∀ c ∈ o.pay.children, c = 0#64 ∨ isTaggedScalar c = true := fun c hc => by
    rw [hch] at hc; simp at hc; subst hc; exact Or.inr (by decide)
  by_cases hrsc : r = 0#64 ∨ isTaggedScalar r = true
  · exact ⟨fun _ => freshOwnedH_scalar_deep hrsc, fun _ => inferFreshOwnedH_scalar_deep hrsc⟩
  by_cases hru : r = u
  · subst hru
    by_cases hSu : S u
    · have ⟨hN1, hN2⟩ := sort0_leaf_not_dropSafe rfl hrc hch hSu
      exact ⟨fun h => False.elim (hN2 (UnivTcInferCoreWpRc.lkDecDropSafe_anti
          (fun _ hp => TwoZoneReach.root (Or.inl hp)) h.2.1)),
        fun h => False.elim (hN1 h.2.1)⟩
    · have hSsc : ∀ p, S p → p = 0#64 ∨ isTaggedScalar p = true := fun p hSp => by
        rcases hfp.2 p hSp with h0 | hsc | ⟨op, hop⟩
        · exact Or.inl h0
        · exact Or.inr hsc
        · by_cases hpu : p = u
          · exact False.elim (hSu (hpu ▸ hSp))
          · simp [H0, LkHeapMap.insert, hpu, LkHeapMap.empty] at hop
      have hExtU : ∀ {H1 : LkHeapMap} {S1 : BitVec 64 → Prop},
          (∀ p, S1 p → p = 0#64 ∨ isTaggedScalar p = true) → LkHeapExt H0 H1 →
          LkDecDropSafe H1 S1 u ∧ UnivTcInferCoreWpRc.LkDecDropSafe H1 S1 u := by
        intro H1 S1 hS1 hext
        obtain ⟨o1, ho1, hpay1, _⟩ := hext.1 u o trivial hHu
        have hgt0 : lkRcGt 0 o1.hdr.rc :=
          hext.2 u o o1 0 hHu ho1 (Or.inl ⟨by rw [hrc]; decide, by rw [hrc]; decide⟩)
        have hnotS1 : ¬ S1 u := fun h => by
          rcases hS1 u h with h0 | hsc <;> exact absurd (by assumption) (by decide)
        by_cases hgt1 : lkRcGt 1 o1.hdr.rc
        · exact ⟨Or.inr (Or.inr (Or.inl ⟨o1, ho1, hgt1⟩)),
                 Or.inr (Or.inr (Or.inl ⟨o1, ho1, hgt1⟩))⟩
        · have hrc1 : o1.hdr.rc = 1#32 := by
            rcases hgt0 with ⟨h0, hlt⟩ | hsk
            · have hle1 : o1.hdr.rc.toNat ≤ 1 :=
                Nat.le_of_not_lt fun hgt => hgt1 (Or.inl ⟨hgt, hlt⟩)
              apply BitVec.eq_of_toNat_eq; show o1.hdr.rc.toNat = 1; omega
            · exact False.elim (hgt1 (Or.inr hsk))
          have hch1 : ∀ c ∈ o1.pay.children, c = 0#64 ∨ isTaggedScalar c = true := by
            rw [hpay1]; exact hscC
          exact ⟨lkDecDropSafe_of_free_leaf ho1 hrc1 hch1 hnotS1,
                 UnivTcInferCoreWpRc.lkDecDropSafe_of_free_leaf ho1 hrc1 hch1 hnotS1⟩
      have hMk1 : FreshOwnedH H0 H0 S u := by
        refine ⟨borrowStepH_refl S H0, (hExtU hSsc (LkHeapExt.refl H0)).1,
          fun S0 hs1 hs2 _ hS0 hhs hSafe => ?_⟩
        have hsc1 : ∀ x ∈ hs1, x = 0#64 ∨ isTaggedScalar x = true :=
          fun x hx => hSsc x (hhs x (List.mem_append_left _ hx))
        have hsc2 : ∀ x ∈ hs2, x = 0#64 ∨ isTaggedScalar x = true :=
          fun x hx => hSsc x (hhs x (List.mem_append_right _ hx))
        have hTail : LkHandlesSafe H0 S0 (u :: hs2) := fun H1 _ _ hext =>
          ⟨(hExtU (fun p hp => heapReach_all_scalars (fun q hq => by
              rcases hq with h0q | ⟨y, hy, rfl⟩
              · exact hSsc q (hS0 q h0q)
              · exact hsc2 _ hy) hp) hext).1,
           fun H' _ _ _ => lkHandlesSafe_of_scalars_deep hs2 hsc2⟩
        clear hhs hSafe
        induction hs1 with
        | nil => exact hTail
        | cons a as ih =>
          exact lkHandlesSafe_cons_scalar_deep (hsc1 a List.mem_cons_self)
            (ih fun y hy => hsc1 y (List.mem_cons_of_mem _ hy))
      have hMk2 : UnivTcInferCoreWpRc.FreshOwnedH (fun _ _ => False) H0 H0 S u := by
        refine ⟨UnivTcInferCoreWpRc.borrowStepH_refl _ S H0,
          (hExtU (fun p hp => heapReach_all_scalars (fun q hq => by
            rcases hq with hSq | hF
            · exact hSsc q hSq
            · exact False.elim hF) hp) (LkHeapExt.refl H0)).2,
          fun S0 hs1 hs2 _ hS0 hhs hSafe => ?_⟩
        have hsc1 : ∀ x ∈ hs1, x = 0#64 ∨ isTaggedScalar x = true :=
          fun x hx => hSsc x (hhs x (List.mem_append_left _ hx))
        have hsc2 : ∀ x ∈ hs2, x = 0#64 ∨ isTaggedScalar x = true :=
          fun x hx => hSsc x (hhs x (List.mem_append_right _ hx))
        have hTail : UnivTcInferCoreWpRc.LkHandlesSafeR (fun _ _ => False) H0 S0 (u :: hs2) :=
          fun H1 _ _ hext =>
            ⟨(hExtU (fun p hp => heapReach_all_scalars (fun q hq => by
                rcases hq with h0q | hfalse | hmem
                · exact hSsc q (hS0 q h0q)
                · exact False.elim hfalse
                · exact hsc2 q hmem) hp) hext).2,
             fun H' _ _ _ => lkHandlesSafeR_of_scalars_deep hs2 hsc2⟩
        clear hhs hSafe
        induction hs1 with
        | nil => exact hTail
        | cons a as ih =>
          exact UnivTcInferCoreWpRc.lkHandlesSafeR_cons_scalar (hsc1 a List.mem_cons_self)
            (ih fun y hy => hsc1 y (List.mem_cons_of_mem _ hy))
      exact ⟨fun _ => hMk1, fun _ => hMk2⟩
  · have hNone : H0 r = none := by simp [H0, LkHeapMap.insert, hru, LkHeapMap.empty]
    have hBad : ¬ LkDecDropSafe H0 S r ∧
        ¬ UnivTcInferCoreWpRc.LkDecDropSafe H0 (HeapReach H0 (fun p => S p ∨ False)) r := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with h0 | hsc | ⟨_, hop, _⟩ | ⟨_, _, hop, _⟩
        · exact hrsc (Or.inl h0)
        · exact hrsc (Or.inr hsc)
        · rw [hNone] at hop; cases hop
        · rw [hNone] at hop; cases hop
      · rcases h with h0 | hsc | ⟨_, hop, _⟩ | ⟨_, _, hop, _⟩
        · exact hrsc (Or.inl h0)
        · exact hrsc (Or.inr hsc)
        · rw [hNone] at hop; cases hop
        · rw [hNone] at hop; cases hop
    exact ⟨fun h => False.elim (hBad.2 h.2.1), fun h => False.elim (hBad.1 h.2.1)⟩

/-- **Genuine Concrete Finite-`Mem 64` Non-Vacuity Witness
(`nv_sf2b1_sf2b2_and_tcLowerDeepInvH_inhabited`, `[P0-5]`):**
Simultaneously inhabits:
1. **`Sf2b1ToSfC2Bridge`** (WITHOUT `s_of_live_2b1`) and **`Sf2b2ToSfC2Bridge`** directly on a
   concrete non-empty finite `mSort : Mem 64` (`mSort ≠ ∅`, 24 bytes!) + non-empty `rc = 1#32`
   heap `Hsort` carrying `LiveExprIn Hsort 0x2000#64 (.sort .zero)` with BOTH
   `LkHeapLevelsBound (fun k => k ≤ 8)` AND `LkRcAcc Hsort [0x2000#64] (rcFull cfg.R_env 0)`!
2. **`SfDeepWaveBEdgeGaps`** and **`TcLowerDeepInvH`** (`21/21`, `Sort 0..8`) on concrete finite
   `m0 : Mem 64` and non-empty live heap `H0` (`LiveExprIn H0 sortPtr (.sort .zero)`). -/
theorem nv_sf2b1_sf2b2_and_tcLowerDeepInvH_inhabited (ro : RoState) :
    (∃ (cfg2 : UnivTcWhnfDeepWpBase.WhnfRecCfg) (Hsort : LkHeapMap) (mSort : Mem 64)
      (invC : LkHeapMap → (Mem 64 → Prop) → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (inv1 : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (inv2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (den : UnivTcInferCoreWpDefs.TcHeapDen),
      mSort ≠ ∅ ∧
      LiveExprIn Hsort 0x2000#64 (.sort .zero) ∧
      LkHeapLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [] (fun _ => 0) Hsort ∧
      UnivTcWhnfDeepWpBase.LkRcAcc Hsort [0x2000#64]
        (UnivTcWhnfDeepWpBase.rcFull cfg2.R_env (fun _ => 0)) ∧
      invC Hsort emp .empty [] 0 mSort ∧
      Sf2b1ToSfC2Bridge (Mem 64 → Prop) invC inv1 (fun _ _ => False) den ∧
      Sf2b2ToSfC2Bridge (Mem 64 → Prop) cfg2 invC inv2) ∧
    (∃ (budC : VBudget) (rt pool st tc sortPtr : BitVec 64) (H0 : LkHeapMap)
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
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) okV rt pool st tc invH Γext) := by
  let u : BitVec 64 := 0x2000#64
  let o : LkHeapObj :=
    { hdr := lkMkCtorHdr 3 1 8, cap := 24
    , pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data) }
  let Hsort : LkHeapMap := LkHeapMap.empty.insert u o
  let bsSort : List UInt8 := LeanObjHdr.bytesRep.toBytes o.hdr ++
    (bytes64 [1#64] ++ scalarToBytes i64 (LkExpr.sort .zero).data)
  let mSort : Mem 64 := bsSort.At u
  have hmNe : mSort ≠ ∅ := by
    intro hEmpty
    have hmem : u ∈ mSort :=
      mem_dom_of_region_pos (by
        simp [bsSort, LeanObjHdr.bytesRep.toBytes_length, bytes64_length, scalarToBytes,
          Int.toBytes_length]; decide) (bytes_to_region (show bytes u bsSort mSort from rfl))
    rw [hEmpty] at hmem; simp at hmem
  obtain ⟨hSortL, hOnlySort, hBound8⟩ := nv_lkHeapLevelsBound_bounded8_sort0
  let R_env : BitVec 64 → Nat :=
    fun p => if p = u ∨ p = 0#64 ∨ isTaggedScalar p = true then 1 else 0
  let cfg2 : UnivTcWhnfDeepWpBase.WhnfRecCfg :=
    { env := Spec.VEnv.empty, lkenv := {}, rt := 0x3000#64, pool := 0x4000#64,
      st := 0x1050#64, envP := 0x5000#64, tc := 0x1000#64, R_env := R_env }
  have hAcc : UnivTcWhnfDeepWpBase.LkRcAcc Hsort [u]
      (UnivTcWhnfDeepWpBase.rcFull cfg2.R_env (fun _ => 0)) := by
    refine ⟨by simp, fun p => ?_, fun p op hp => ?_⟩
    · simp only [Hsort, LkHeapMap.insert, LkHeapMap.empty, List.mem_singleton]
      by_cases hpu : p = u <;> simp [hpu]
    · by_cases hpu : p = u
      · subst hpu; simp only [Hsort, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
        subst hp; right; refine ⟨?_, by decide, by decide⟩
        simp [UnivTcWhnfDeepWpBase.lkInDeg, UnivTcWhnfDeepWpBase.rcFull, cfg2, R_env,
          Hsort, LkHeapMap.insert, LkObjPayload.children, o]
        decide
      · simp [Hsort, LkHeapMap.insert, hpu, LkHeapMap.empty] at hp
  have hndS : LkHeapNoDanglingH Hsort := fun p op hp q hq => by
    by_cases hpu : p = u
    · subst hpu; simp only [Hsort, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
      subst hp; simp [o, LkObjPayload.children] at hq; subst hq; exact Or.inr (Or.inl (by decide))
    · simp [Hsort, LkHeapMap.insert, hpu, LkHeapMap.empty] at hp
  have hLiveOfR : ∀ {R : BitVec 64 → Nat},
      (∀ p, 0 < R p → p = 0#64 ∨ isTaggedScalar p = true) →
      ∀ p, UnivTcWhnfDeepWpBase.rcSupp (UnivTcWhnfDeepWpBase.rcFull cfg2.R_env R) p →
        LkLiveObjAtH Hsort p := by
    intro R hR p hp
    dsimp only [UnivTcWhnfDeepWpBase.rcSupp, UnivTcWhnfDeepWpBase.rcFull, cfg2, R_env] at hp
    by_cases h1 : p = u ∨ p = 0#64 ∨ isTaggedScalar p = true
    · rcases h1 with rfl | rfl | hsc
      · exact Or.inr (Or.inr ⟨o, by simp [Hsort, LkHeapMap.insert]⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
    · rw [ite_eq_right h1] at hp
      rcases hR p (by omega) with rfl | hsc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
  let invC : LkHeapMap → (Mem 64 → Prop) → VLCtx → List LkName → Nat → Mem 64 → Prop :=
    fun H Fr Δ lps _ m => (Eq mSort ⋆ Fr) m ∧ H = Hsort ∧ Δ = .empty ∧ lps = []
  let inv1 : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop :=
    fun H ext head Δ lps _ m =>
      m = mSort ∧ H = Hsort ∧ ext = AllocMap.empty ∧ head = 1#64 ∧ Δ = .empty ∧ lps = []
  let inv2 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop :=
    fun H R A Δ lps _ m =>
      m = mSort ∧ H = Hsort ∧ A = AllocMap.empty ∧ Δ = .empty ∧ lps = [] ∧
      ∀ p, 0 < R p → p = 0#64 ∨ isTaggedScalar p = true
  let den1 : UnivTcInferCoreWpDefs.TcHeapDen :=
    { expr := LiveExprIn, level := LiveLevelIn, name := LiveNameIn, lit := LiveLitIn,
      lps := LiveLpsIn, nat := LiveNatIn }
  have hNoInd : ∀ {iv indV}, ¬ UnivTcWhnfDeepWpBase.LiveInductValIn Hsort iv indV := by
    intro iv indV h
    rcases indV with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases h with ⟨_, _, _, _, _, _, _, ⟨_, _, ⟨op, hop, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · by_cases hiu : iv = u
      · subst hiu; simp only [Hsort, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hop
        subst hop; exact absurd ht (by decide)
      · simp [Hsort, LkHeapMap.insert, hiu, LkHeapMap.empty] at hop
    · cases hp
  have hBr1 : Sf2b1ToSfC2Bridge (Mem 64 → Prop) invC inv1 (fun _ _ => False) den1 :=
    { den_expr_eq := fun _ _ _ => Iff.rfl
      to_2b1 := fun {H S Fr Δ lps k m} hmC hfp => by
        rcases hmC with ⟨hsep, rfl, rfl, rfl⟩
        exact ⟨AllocMap.empty, 1#64, Fr,
          sep_mono (fun _ h => ⟨h.symm, rfl, rfl, rfl, rfl, rfl⟩) hsep,
          hfp,
          fun _ hm' => by
            obtain ⟨m1, m2, hu, hd, ⟨rfl, rfl, _, _, _, _⟩, hF⟩ := sep_iff.mp hm'
            exact ⟨borrowStepH_refl S Hsort, sep_iff.mpr ⟨mSort, m2, hu, hd, rfl, hF⟩,
              rfl, rfl, rfl⟩,
          fun hm' hfr => by
            obtain ⟨_, _, _, _, ⟨_, rfl, _, _, _, _⟩, _⟩ := sep_iff.mp hm'
            exact (sort0_leaf_freshOwned_iff hfp).mp hfr⟩
      from_2b1 := fun {H ext head S Δ lps k F m} hmF hlf => by
        obtain ⟨m1, m2, hu, hd, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hF⟩ := sep_iff.mp hmF
        exact ⟨F, ⟨sep_iff.mpr ⟨mSort, m2, hu, hd, rfl, hF⟩, rfl, rfl, rfl⟩, hlf,
          fun _ hmC' => by
            rcases hmC' with ⟨hsep', rfl, _, _⟩
            exact ⟨UnivTcInferCoreWpRc.borrowStepH_refl _ S Hsort,
             sep_mono (fun _ h => ⟨h.symm, rfl, rfl, rfl, rfl, rfl⟩) hsep'⟩,
          fun hmC' hfr => by
            rcases hmC' with ⟨_, rfl, _, _⟩
            exact (sort0_leaf_freshOwned_iff hlf).mpr hfr⟩ }
  have hBr2 : Sf2b2ToSfC2Bridge (Mem 64 → Prop) cfg2 invC inv2 :=
    { to_2b2 := fun {H S Fr Δ lps k m extra} hmC hfp hextra => by
        rcases hmC with ⟨hsep, rfl, rfl, rfl⟩
        refine ⟨fun _ => 0, AllocMap.empty, Fr, fun _ _ h => by simp [AllocMap.empty] at h,
          sep_mono (fun _ h => ⟨h.symm, rfl, rfl, rfl, rfl, fun _ hc => by simp at hc⟩) hsep,
          fun p hp => ?_, fun _ hm' => ?_, fun {H' r m'} _ _ hm' => ?_⟩
        · have hlive : LkLiveObjAtH Hsort p := hp.elim (hfp.2 p) (fun h => h ▸ hextra)
          have hpos : UnivTcWhnfDeepWpBase.rcSupp
              (UnivTcWhnfDeepWpBase.rcFull cfg2.R_env (fun _ => 0)) p := by
            dsimp only [UnivTcWhnfDeepWpBase.rcSupp, UnivTcWhnfDeepWpBase.rcFull, cfg2, R_env]
            rcases hlive with rfl | hsc | ⟨op, hop⟩
            · rw [ite_eq_left (Or.inr (Or.inl rfl))]; omega
            · rw [ite_eq_left (Or.inr (Or.inr hsc))]; omega
            · by_cases hpu : p = u
              · rw [ite_eq_left (Or.inl hpu)]; omega
              · simp [Hsort, LkHeapMap.insert, hpu, LkHeapMap.empty] at hop
          exact TwoZoneReach.root hpos
        · obtain ⟨m1, m2, hu, hd, ⟨rfl, rfl, _, _, _, _⟩, hF⟩ := sep_iff.mp hm'
          exact ⟨borrowStepH_refl S Hsort, sep_iff.mpr ⟨mSort, m2, hu, hd, rfl, hF⟩,
            rfl, rfl, rfl⟩
        · obtain ⟨m1, m2, hu, hd, ⟨rfl, rfl, _, _, _, hR⟩, hF⟩ := sep_iff.mp hm'
          have hrsc : r = 0#64 ∨ isTaggedScalar r = true := hR r (by
            simp [UnivTcWhnfDeepWpBase.rcAdd1])
          exact ⟨borrowStepH_refl S Hsort, freshOwnedH_scalar_deep hrsc,
            sep_iff.mpr ⟨mSort, m2, hu, hd, rfl, hF⟩, rfl, rfl, rfl⟩
      from_2b2 := fun {H R A Δ lps k F m} _ hmF => by
        obtain ⟨m1, m2, hu, hd, ⟨rfl, rfl, rfl, rfl, rfl, hR⟩, hF⟩ := sep_iff.mp hmF
        have hfpR : LiveFootprint Hsort (UnivTcWhnfDeepWpBase.RcReach cfg2 Hsort R) :=
          ⟨heapClosed_reach Hsort _, fun _ hp => by
            induction hp with
            | root hr => exact hLiveOfR hR _ hr
            | step _ hedge _ =>
              rcases hedge with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _, _, hpay⟩ | ⟨_, hp0, _⟩⟩, hmem⟩ |
                ⟨_, ⟨_, _, ⟨o1, _, ho1, _, hpay⟩ | ⟨_, _, _, hp0, _⟩⟩, hmem⟩
              · exact hndS _ o1 ho1 _ (by simp [LkObjPayload.children, hpay, hmem])
              · cases hp0
              · exact hndS _ o1 ho1 _ (by simp [LkObjPayload.children, hpay, hmem])
              · cases hp0⟩
        refine ⟨F, ⟨sep_iff.mpr ⟨mSort, m2, hu, hd, rfl, hF⟩, rfl, rfl, rfl⟩, hfpR,
          fun _ hmC' => by
            rcases hmC' with ⟨hsep', rfl, _, _⟩
            exact ⟨LkHeapLeOn.refl _ _,
              sep_mono (fun _ h => ⟨h.symm, rfl, rfl, rfl, rfl, hR⟩) hsep'⟩,
          fun {H' r m'} hfr hmC' => by
            rcases hmC' with ⟨hsep', rfl, _, _⟩
            have hrsc : r = 0#64 ∨ isTaggedScalar r = true :=
              Classical.byContradiction fun hnot => by
                have hRu : UnivTcWhnfDeepWpBase.RcReach cfg2 Hsort R u := by
                  refine TwoZoneReach.root ?_
                  dsimp only [UnivTcWhnfDeepWpBase.rcSupp, UnivTcWhnfDeepWpBase.rcFull, cfg2, R_env]
                  rw [ite_eq_left (Or.inl rfl)]; omega
                by_cases hru : r = u
                · subst hru
                  exact (sort0_leaf_not_dropSafe rfl (by decide) rfl hRu).1 hfr.2.1
                · have hNone : Hsort r = none := by
                    simp [Hsort, LkHeapMap.insert, hru, LkHeapMap.empty]
                  rcases hfr.2.1 with h0 | hsc | ⟨_, hop, _⟩ | ⟨_, _, hop, _⟩
                  · exact hnot (Or.inl h0)
                  · exact hnot (Or.inr hsc)
                  · rw [hNone] at hop; cases hop
                  · rw [hNone] at hop; cases hop
            refine ⟨LkHeapLeOn.refl _ _, sep_mono (fun _ h =>
              ⟨h.symm, rfl, rfl, rfl, rfl, fun p hp => ?_⟩) hsep'⟩
            dsimp only [UnivTcWhnfDeepWpBase.rcAdd1] at hp
            by_cases hpr : p = r
            · exact hpr ▸ hrsc
            · rw [ite_eq_right hpr] at hp; exact hR p (by omega)⟩
      kTarget_to_2b2 := fun h => by
        rcases h with ⟨_, _, _, _, hfind, _⟩
        simp [cfg2, LkEnv.find?] at hfind
      kTarget_of_2b2 := fun _ hK _ => by
        have hfind := hK.1; simp [cfg2, LkEnv.find?] at hfind
      etaStruct_to_2b2 := fun h => by
        rcases h with ⟨_, _, _, _, hfind, _⟩
        simp [cfg2, LkEnv.find?] at hfind
      etaStruct_of_2b2 := fun _ hE => by
        have hfind := hE.1; simp [cfg2, LkEnv.find?] at hfind
      headInd_of_2b2 := fun hiv ⟨us, args, hde⟩ => ⟨_, hiv, us, args, hde⟩
      headConst_to_2b2 := fun {H ty iv indV} hwf ⟨iv2, hiv2, us, args, hde⟩ hiv => by
        have hNameEq : iv2.toConstantVal.name = indV.toConstantVal.name := by
          have htz : TwoZoneWf H LkPersistMap.empty :=
            ⟨fun _ => Or.inr rfl, hwf, fun _ _ h => by cases h⟩
          rcases iv2 with ⟨⟨nm2, _, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
          rcases indV with ⟨⟨nm1, _, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
          rcases hiv2 with ⟨_, cvp2, _, _, _, _, _, hc2, ⟨np2, _, _, hcv2, hnm2, _⟩, _⟩
          rcases hiv with ⟨_, cvp1, _, _, _, _, _, hc1, ⟨np1, _, _, hcv1, hnm1, _⟩, _⟩
          have hcvEq : cvp2 = cvp1 := by
            have := lkTwoZoneCtor_det htz.1 hc2 hc1; exact List.cons.inj this.2.1 |>.1
          subst hcvEq
          have hnpEq : np2 = np1 := by
            have := lkTwoZoneCtor_det htz.1 hcv2 hcv1; exact List.cons.inj this.2.1 |>.1
          subst hnpEq
          exact lkName_realizes_det htz hnm2 hnm1
        exact ⟨us, args, hNameEq ▸ hde⟩
      lc_reach := fun _ hmF _ hx => by
        obtain ⟨_, _, _, _, ⟨_, rfl, _, _, _, _⟩, _⟩ := sep_iff.mp hmF
        rw [hOnlySort _ _ hx]; rfl }
  obtain ⟨budC, rt, pool, st, tc, _, sortPtr, H0, S0, m0, invAll, Γext, _, _, _,
    hInv0, hfp0, hS0, hSort0, _, _, _, hDeep, _, _, _, _⟩ :=
    nv_full_bundle_joint_inhabited ro
  have hd := hDeep (fun _ => 0)
  exact ⟨⟨cfg2, Hsort, mSort, invC, inv1, inv2, den1, hmNe, hSortL, hBound8, hAcc,
    ⟨by rw [sep_emp], rfl, rfl, rfl⟩, hBr1, hBr2⟩,
    budC, rt, pool, st, tc, sortPtr, H0, S0, m0, invAll (fun _ => 0), Γext,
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
#assert_std3 sf_2b2_concreteInvH_freshOwned_closed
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
#assert_std3 sf2b2_concreteInvH_rcAcc_decOom_bridge
#assert_std3 nv_sf2b1_sf2b2_and_tcLowerDeepInvH_inhabited

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcDeep
