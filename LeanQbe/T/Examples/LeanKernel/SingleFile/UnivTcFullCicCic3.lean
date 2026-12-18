/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicFuel
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C Heap+Frame `DefEq` Contract, `tcFullCicAtH_of_cut`, & Ranks `2..11`
(`SingleFile/UnivTcFullCicCic3`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-C lift of the first half of
`TypeChecker/EngineWpFullCic3.lean` targeting the REAL `102`-fn cyclic `lkTcFullRecMod`:

1. **Wave-C `TcLowerDefEqInvH` (Heap + Frame + Symmetric `TcDefEqPairCastB` + All Wave-B Fixes):**
   - `tk = sk` on `is_def_eq_binding_realizes` (closing the Wave-B binding tag mismatch),
   - Drops the uninhabitable `st ≠ 3#32 →` guard from `lazy_delta_step_realizes` and matches
     `SF-2d`'s exact `st ≠ 2#32 →` polarity on `lazy_delta_proj_realizes`,
   - `ConsumingStep2H` on `lazy_delta_step_realizes` + `BorrowStepH` on post-delta checks,
   - `SameAppHeadH lps H t s` on `is_def_eq_args_realizes`,
   - Symmetric `TcDefEqPairCastB` across all `is_def_eq*` helpers (handling `Sort 8` on either side
     cleanly under bounded `Sort 0..8`!),
   - Framed cyclic callees (`∀ {H0 S0 Fr0 ...}`) across every inner `DefEq` helper!
2. **Direct Fast-Path & Rank Proofs + `tcFullCicAtH_of_cut` Assembly**:
   - Bare-`.sort` fast paths (`rank0_whnfCoreCached_sortH`, `rank1_whnfCore_sortH`,
     `rank2_lkWhnfCore_sortH`, `rank4_reduceNat_sortH`, `rank5_lkReduceNat_sortH`),
   - `rank7_isUnitLikeH`, `rank7_isUnitLike_sortH`, `rank4_lkReduceProjCoreH`, `rank5_lkReduceNatH`,
   - `tcFullCicAtH_of_cut` assembling ALL Ranks `1..8` of `TcFullCicAtH`,
   - `DefEq` Rank `2..11` proofs (`rank2_isDefEq{Binding,App,Args}H`, `rank3_quickIsDefEqH`,
     `rank10_etaExpandIotaH`, `rank11_tryEtaExpansionH`, `rank5_tryEtaStructH`,
     `rank4_lazyDeltaStepH`, `rank5_lazyDeltaProjH`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCore2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicFuel
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullCicCic3 leaked arch imports: {arch.toList}"

private theorem ext_mem_by_anyH3 (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_extH3 {Γext : Env} {k : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext k) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_by_anyH3 _ hex) h

local macro "ecall3" h:term : tactic =>
  `(tactic| (refine cCall_extH3 ($h) (by decide)))

local macro "mlist3" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem borrowStepH_refl_3 (S : BitVec 64 → Prop) (H : LkHeapMap) : BorrowStepH S H H :=
  ⟨LkHeapLeOn.refl S H, fun _ _ _ _ _ h => h⟩

private theorem heapReach_idem_sub_3 {H : LkHeapMap} {S0 S : BitVec 64 → Prop}
    (hcl : HeapClosed H S) (hsub : ∀ p, S0 p → S p) {q : BitVec 64}
    (hq : HeapReach H S0 q) : S q := by
  induction hq with
  | root h0 => exact hsub _ h0
  | step _ hch ih => exact hcl _ _ ih hch

private theorem lkDecStep_anti_base_3 {S1 S2 : BitVec 64 → Prop} {o : BitVec 64}
    {H H' : LkHeapMap} (hsub : ∀ p, S1 p → S2 p) (h : LkDecStep S2 o H H') :
    LkDecStep S1 o H H' :=
  ⟨LkHeapLeOn.anti hsub h.1, h.2⟩

public section

/-! ## 1. Wave-C Heap+Frame `DefEq` Callee Aliases & `TcLowerDefEqInvH` -/

/-- Framed cyclic callee contract for `lean__tc_is_def_eq` (at any `Δ'`, symmetric pair). -/
@[expose] def TcCalleeDefEqH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 Δ' a b aE bE a' b' T m' Q'}, invH H0 Fr0 Δ' lps k m' →
    LiveFootprint H0 S0 → S0 a → S0 b → LiveExprIn H0 a aE → LiveExprIn H0 b bE →
    lkExprLC aE → lkExprLC bE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ' aE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ' bE →
    TrExprS env lkenv lps Δ' aE a' → TrExprS env lkenv lps Δ' bE b' →
    TcDefEqPairCastB InBound bud env oc lps v Δ' aE bE a' b' T →
    (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx a' b' T) →
      Q' (ok, eq, err, ()) m'') →
    Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)

/-- Wave-C heap-indexed, frame-polymorphic, 19-rule `IsDefEqCastB` loop-body contract for `DefEq`
inner loop helpers (`is_unit_like` loop, `is_def_eq_{binding,app,args}`, `eta_expand_iota`,
`try_eta_{expansion,struct}`, `lazy_delta_{step,proj}`, post-delta `const`/`fvar`/`proj`). -/
structure TcLowerDefEqInvH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  /-- `lk_expr_get_app_num_args` returns `0#64` on a bare `.sort uE` (used in `reduce_nat` fast
  path when comparing against top-boundary `Sort`!). -/
  getAppNumArgs_sort_ok : ∀ H Fr Δ lps k e uE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H e (.sort uE) → (∀ m', invH H Fr Δ lps k m' → Q (0#64, ()) m') →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  is_unit_like_loop_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H0 H1 H2 S Fr k Δ lps t sh sn ind0 ty' ind' w m} {Q : Post tExpB}, okV lps →
    LiveFootprint H0 S → S sh → FreshOwnedH H0 H1 S sh → FreshOwnedH H1 H2 S ind0 →
    invH H2 Fr Δ lps k m → denVOfHC InBound bud env oc lkenv lps v H2 Δ ind0 ind' →
    InBound (w.eval v) →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' ind' (.sort w) →
    ((∀ H' S' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          (LkLctxScopeExtH H' S' sh cur →
            ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
              invH H' Fr Δ lps k' m''))) →
    (∀ {H' S' Fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → denVOfHC InBound bud env oc lkenv lps v H' Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' A →
      (∀ r H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (r ≠ 0#64 → FreshOwnedH H' H'' S' r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H'' Δ' r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' A) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H' S' Fr' Δ' k1 x xE m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → LiveExprIn H' x xE → lkExprLC xE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE ∨
        ∃ uE u', lkStripMData xE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ res H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (res ≠ 2#32 → ∃ k' < k1, invH H'' Fr' Δ' lps k' m'' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ x', TrExprS env lkenv lps Δ' xE x' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' (.sort .zero))) →
        Q' (res, ()) m'') →
      Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H' S' Fr' Δ' k' ty0 ty0' w0 m' Q'}, k' < k → invH H' Fr' Δ' lps k' m' →
      LiveFootprint H' S' → S' ty0 → denVOfHC InBound bud env oc lkenv lps v H' Δ' ty0 ty0' →
      InBound (w0.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0' (.sort w0) →
      (∀ ok res err H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k' m'' →
        (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ'.toVCtx ty0') →
        Q' (ok, res, err, ()) m'') →
      Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, ty0, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') →
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m
  is_unit_like_sort_loop_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H0 H1 H2 S Fr k Δ lps t sh sn ind0 uE m} {Q : Post tExpB},
    LiveFootprint H0 S → S sh → FreshOwnedH H0 H1 S sh → FreshOwnedH H1 H2 S ind0 →
    invH H2 Fr Δ lps k m → LiveExprIn H2 ind0 (.sort uE) →
    ((∀ H' S' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          (LkLctxScopeExtH H' S' sh cur →
            ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
              invH H' Fr Δ lps k' m''))) →
    (∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → False) → Q (ok, res, err, ()) m') →
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m
  /-- Exact `tk = sk` binding congruence (both `.lam` OR both `.forallE`, closing Wave-B!). -/
  is_def_eq_binding_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    (((∃ nm d b bi, tE = .lam nm d b bi) ∧ (∃ nm d b bi, sE = .lam nm d b bi)) ∨
     ((∃ nm d b bi, tE = .forallE nm d b bi) ∧ (∃ nm d b bi, sE = .forallE nm d b bi))) →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcIsDefEqBindingSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  is_def_eq_app_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcIsDefEqAppSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  is_def_eq_args_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → SameAppHeadH lps H t s →
    LiveExprIn H t tE → LiveExprIn H s sE → lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcIsDefEqArgsSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  eta_expand_iota_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e e' A m Q}, okV lps → invH H Fr Δ lps k m → LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ {H0 S0 Fr0 Δ' x xE m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkExprLC xE → TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H1 Δ' xE r) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 Δ' x x' T m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ' r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 Δ' x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ' r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_inductive_reduce_rec" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') →
    leanTcEtaExpandIotaReduceRecSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  try_eta_exp_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 x xE uE u' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 x uE m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x (.sort uE) →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort uE)) → Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v →
    (∀ {H0 S0 Fr0 x x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, x, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcTryEtaExpansionCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  try_eta_struct_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    (∀ {H0 S0 Fr0 Δ' x xE m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkExprLC xE → TcInferPreCastB InBound bud env oc lkenv lps v Δ' true xE →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H1 Δ' xE r) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 Δ' x xE uE u' m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 x →
      LiveExprIn H0 x xE → lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) → Q' (r, ()) m'') →
      Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    leanTcTryEtaStructCoreSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  /-- Consuming 2-handle `lazy_delta_reduction_step` (NO `st ≠ 3#32 →` guard, closing `SF-2d`'s
  `lazy_delta_proj_realizes_st3_obstruction`!). -/
  lazy_delta_step_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps a b aE bE a' b' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE → lkExprLC aE → lkExprLC bE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ aE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ bE →
    TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
    TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A →
    LkHandlesSafe H S [a, b] → LkHandlesSafe H S [b, a] →
    (∀ {H0 S0 Fr0 x y xE yE x' y' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → S0 y → LiveExprIn H0 x xE → LiveExprIn H0 y yE →
      lkExprLC xE → lkExprLC yE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ xE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ yE →
      TrExprS env lkenv lps Δ xE x' → TrExprS env lkenv lps Δ yE y' →
      TcDefEqPairCastB InBound bud env oc lps v Δ xE yE x' y' T →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → r = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 x y xE yE x' y' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → S0 y → SameAppHeadH lps H0 x y →
      LiveExprIn H0 x xE → LiveExprIn H0 y yE → lkExprLC xE → lkExprLC yE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ xE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ yE →
      TrExprS env lkenv lps Δ xE x' → TrExprS env lkenv lps Δ yE y' →
      TcDefEqPairCastB InBound bud env oc lps v Δ xE yE x' y' T →
      (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 x x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ a1 b1 st err H' m', ConsumingStep2H S H H' a b a1 b1 err → invH H' Fr Δ lps k m' →
      LkLiveObjAtH H' b1 →
      (err = 0#32 →
        (st = 2#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) ∧
        (st ≠ 2#32 →
          ∃ a1E b1E a1' b1',
            LiveExprIn H' a1 a1E ∧ LiveExprIn H' b1 b1E ∧ lkExprLC a1E ∧ lkExprLC b1E ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ a1E ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ b1E ∧
            TrExprS env lkenv lps Δ a1E a1' ∧ TrExprS env lkenv lps Δ b1E b1' ∧
            ((a1E = aE ∧ a' = a1') ∨
              ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' a1' Ta) ∧
            ((b1E = bE ∧ b' = b1') ∨
              ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b' b1' Tb))) →
      Q (a1, b1, st, err, ()) m') →
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)
  /-- Exact `SF-2d` `st ≠ 2#32 →` polarity on `lazy_delta_proj_reduction`! -/
  lazy_delta_proj_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps te se sn idx snN idxN teE seE tN' sN' A Ts m Q}, okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S te → S se → S sn → S idx →
    LiveExprIn H te teE → LiveExprIn H se seE → lkExprLC teE → lkExprLC seE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ teE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ seE →
    LiveNameIn H sn snN → LiveNatIn H idx idxN →
    TrExprS env lkenv lps Δ (.proj snN idxN teE) tN' →
    TrExprS env lkenv lps Δ (.proj snN idxN seE) sN' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sN' Ts →
    (∀ {H0 S0 Fr0 k' a b aE bE a' b' T1 T2 m' Q'}, k' ≤ k → invH H0 Fr0 Δ lps k' m' →
      LiveFootprint H0 S0 → LiveExprIn H0 a aE → LiveExprIn H0 b bE → lkExprLC aE → lkExprLC bE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ aE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ bE →
      TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' T1 →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' T2 →
      LkHandlesSafe H0 S0 [a, b] → LkHandlesSafe H0 S0 [b, a] →
      (∀ a1 b1 st err H1 m'', ConsumingStep2H S0 H0 H1 a b a1 b1 err → invH H1 Fr0 Δ lps k' m'' →
        LkLiveObjAtH H1 b1 →
        (err = 0#32 →
          (st = 2#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' T1) ∧
          (st ≠ 2#32 →
            ∃ a1' b1', denVOfHC InBound bud env oc lkenv lps v H1 Δ a1 a1' ∧
              denVOfHC InBound bud env oc lkenv lps v H1 Δ b1 b1' ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' a1' T1 ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b' b1' T2)) →
        Q' (a1, b1, st, err, ()) m'') →
      Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 k' c sn0 idx0 snN0 idxN0 inner' innerTy innerTyB c' proj' projTy T m' Q'},
      k' ≤ k → invH H0 Fr0 Δ lps k' m' → LiveFootprint H0 S0 → S0 c →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ c c' → LiveNameIn H0 sn0 snN0 →
      idx0.toNat = idxN0 →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx inner' c' innerTyB →
      TrProj env lkenv lps.length Δ.toVCtx snN0 idxN0 inner' innerTy proj' projTy →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k' m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx proj' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_reduce_proj_core" t4 t1 (tc, c, sn0, idx0, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 k' a b aE bE a' b' T m' Q'}, k' ≤ k → invH H0 Fr0 Δ lps k' m' →
      LiveFootprint H0 S0 → S0 a → S0 b → LiveExprIn H0 a aE → LiveExprIn H0 b bE →
      lkExprLC aE → lkExprLC bE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ aE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ bE →
      TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
      TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' T →
      (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k' m'' →
        (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') →
    leanTcLazyDeltaProjReductionSpec Γc (rt, tc, te, se, sn, idx, ()) m Q (fun _ _ _ _ => False)
  -- Post-delta structural `const`/`fvar`/`proj` checks (directly satisfied by `SF-2d`!)
  const_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps pool' tN sN n1 l1 n2 l2 tN' sN' A m} {onErr : BitVec 32 → Mem 64 → Prop}
      {onNoName onNoLvl onEq : Mem 64 → Prop}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H tN (.const n1 l1) → LiveExprIn H sN (.const n2 l2) →
    TrExprS env lkenv lps Δ (.const n1 l1) tN' → TrExprS env lkenv lps Δ (.const n2 l2) sN' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A →
    (∃ Ts, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sN' Ts) →
    (∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m') →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onNoName m') →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onNoLvl m') →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A → onEq m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m3 =>
        if neq = false then onNoName m3
        else cGet Γc tN 1#32 (fun tl => cGet Γc sN 1#32 (fun sl =>
          mTcLevelListEquiv Γc tc tl sl onErr (fun leq m4 =>
            if leq = true then onEq m4 else onNoLvl m4))) m3))) m
  fvar_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps pool' tN sN id1 id2 tN' sN' A m} {onNo onEq : Mem 64 → Prop},
    okV lps → invH H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H tN (.fvar id1) → LiveExprIn H sN (.fvar id2) →
    TrExprS env lkenv lps Δ (.fvar id1) tN' → TrExprS env lkenv lps Δ (.fvar id2) sN' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onNo m') →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A → onEq m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m4 => if neq = true then onEq m4 else onNo m4))) m
  proj_match_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps pool' tN sN sn1 i1 teE sn2 i2 seE m} {onNo : Mem 64 → Prop}
      {onMatch : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop},
    invH H Fr Δ lps k m → LiveFootprint H S → S tN → S sN →
    LiveExprIn H tN (.proj sn1 i1 teE) → LiveExprIn H sN (.proj sn2 i2 seE) →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onNo m') →
    (∀ te se sn2P ti2P H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      S te → S se → S sn2P → S ti2P →
      LiveExprIn H' te teE → LiveExprIn H' se seE → LiveNameIn H' sn2P sn1 → LiveNatIn H' ti2P i1 →
      sn1 = sn2 → i1 = i2 → onMatch te se sn2P ti2P m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m4 =>
        if neq = false then onNo m4
        else cGet Γc tN 1#32 (fun ti => cGet Γc sN 1#32 (fun si =>
          cCall1 Γc "lk_nat_beq" t3 i64 (pool', ti, si, ()) (fun ib m5 =>
            if ib = 0#64 then onNo m5
            else cGet Γc tN 2#32 (fun te => cGet Γc sN 2#32 (fun se =>
              cGet Γc tN 0#32 (fun sn2P => cGet Γc tN 1#32 (fun ti2P =>
                onMatch te se sn2P ti2P)))) m5))) m4))) m

/-! ## 2. Bare-`.sort` Fast Paths (`whnf_core` & `reduce_nat`, ZERO `InBound`!) -/

/-- Direct Rank-0 proof of `lean__tc_whnf_core_cached` on a bare `.sort uE`: hits the `heasy`
fast path immediately without any recursive call or `HasTypeCastB` assumption! -/
theorem rank0_whnfCoreCached_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr k Δ lps e uE cr cp cache m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hdE : LiveExprIn H e (.sort uE))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_whnf_core_cached" t3bbb tExpE
      (rt, tc, e, cr, cp, cache, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist3
  have hpos := kBudget_pos M k 0 0
  rw [show kBudget M k 0 0 = (kBudget M k 0 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_whnf_core_cached) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, leanTcWhnfCoreCachedSpec, scopedRecDepthEnter]
  obtain ⟨err0, Re0, hme0⟩ := hs.inv_err H Fr Δ lps k m hm
  refine ⟨err0, Re0, hme0, ?_⟩; dsimp only
  by_cases herr0 : err0 ≠ 0#32
  · rw [ite_eq_left herr0]
    exact fullErrCodeH hs hm hfp fun ec H' m' hbr' hm' =>
      hQ false 0#64 ec H' m' hbr' hm' fun hc => by cases hc
  · rw [ite_eq_right herr0]
    obtain ⟨rd, maxRd, flV, Rr, hmr, hfle, hokR⟩ := hs.inv_rec H Fr Δ lps k m hm
    refine ⟨rd, maxRd, flV, Rr, hmr, ?_⟩
    by_cases hult : rd.ult maxRd = false
    · rw [ite_eq_left hult]
      ecall3 hs.setErr_ok H S Fr Δ lps k 14#32 0#64 0#64 0#64 m _ hm hfp
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H1 m1 hbr1 hm1 =>
        fullErrCodeH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun ec H' m' hbr' hm' =>
          hQ false 0#64 ec H' m' (borrowStepH_trans hbr1 hbr') hm' fun hc => by cases hc
    · rw [ite_eq_right hult]
      have hultT : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
      by_cases hfl0 : flV = 0#64
      · rw [ite_eq_left hfl0]
        ecall3 hs.setErr_ok H S Fr Δ lps k 17#32 0#64 0#64 0#64 m _ hm hfp
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H1 m1 hbr1 hm1 =>
          fullErrCodeH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun ec H' m' hbr' hm' =>
            hQ false 0#64 ec H' m' (borrowStepH_trans hbr1 hbr') hm' fun hc => by cases hc
      · rw [ite_eq_right hfl0]; intro m0 hm0
        have hflpos : 0 < flV.toNat := by
          have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
        cases k with
        | zero => omega
        | succ f =>
          have hm0f : invH H Fr Δ lps f m0 := hs.inv_mono (by omega) (hokR hultT hfl0 m0 hm0)
          ecall3 hs.tag_ok H Fr Δ lps f e (.sort uE) m0 _ hm0f hdE
            fun tag m1 hm1 _ h10 _ _ _ h5 h11 _ h1 _ hvalid => ?_; dsimp only
          have heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 4#32 ∨
              tag = 6#32 ∨ tag = 9#32 := by
            rcases hvalid with h0 | ⟨_, _, _, _, _, hc⟩
            · rcases h0 with h | h | h | h | h | h | h | h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
              · obtain ⟨_, _, hc⟩ := h10 h; cases hc
              · obtain ⟨_, hc⟩ := h1 h; cases hc
              · obtain ⟨_, _, _, hc⟩ := h11 h; cases hc
              · obtain ⟨_, _, hc⟩ := h5 h; cases hc
            · cases hc
          rw [ite_eq_left heasy]
          ecall3 hs.inc_ok H S Fr Δ lps f e m1 _ hm1 hfp (liveExprIn_liveObjAtH hdE)
            fun H2 m2 hbr2 hfrE hm2 =>
              fullRecDepthExitH hs hm2 fun m3 hm3 =>
                hQ true e 0#32 H2 m3 hbr2 (hs.inv_mono (Nat.le_succ f) hm3) fun _ =>
                  ⟨hfrE, liveExprIn_mono_on hbr2.1 hfp.1 hSe hdE⟩

theorem rank1_whnfCore_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr k Δ lps e uE cr cp m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hdE : LiveExprIn H e (.sort uE))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_whnf_core" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist3
  have hmemC : lean__tc_whnf_core_cached ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist3)
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_whnf_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfCoreSpec]
  exact cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
    (rank0_whnfCoreCached_sortH hs hm hfp hSe hdE hQ)

theorem rank2_lkWhnfCore_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr k Δ lps e uE cr cp m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hdE : LiveExprIn H e (.sort uE))
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_whnf_core" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist3
  have hmemL : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_whnf_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcWhnfCoreSpec]
  exact fullWrapExpEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_whnf_core hmemL
    _ rfl hm hfp hQ (rank1_whnfCore_sortH hs hm hfp hSe hdE fun _ _ _ H' _ hbr hm' hr =>
      ⟨H', hbr, hm', hr⟩)

theorem rank4_reduceNat_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps e uE m Q}
    (hm : invH H Fr Δ lps k m) (hd : LiveExprIn H e (.sort uE))
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → False) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_reduce_nat" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist3
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_nat) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, leanTcReduceNatSpec]
  ecall3 hdE.getAppNumArgs_sort_ok H Fr Δ lps k e uE m _ hm hd fun m1 hm1 => ?_
  dsimp only; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  exact hQ true false 0#64 0#32 H m1 (borrowStepH_refl_3 S H) hm1 fun _ hc => by cases hc

theorem rank5_lkReduceNat_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps e uE m Q}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hd : LiveExprIn H e (.sort uE))
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → False) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lk_tc_reduce_nat" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist3
  have hmemL : lean__tc_reduce_nat ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist3)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lk_tc_reduce_nat) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, lkTcReduceNatSpec]
  exact fullWrapExpOEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_reduce_nat hmemL
    _ rfl hm hfp (fun r H' m' hbr hm' hr => hQ r H' m' hbr hm' fun h0 => (hr h0).2)
    (rank4_reduceNat_sortH hdE hm hd fun _ _ _ _ H' _ hbr hm' hr =>
      ⟨H', hbr, hm', fun hok hhv => False.elim (hr hok hhv)⟩)

/-! ## 3. `is_unit_like`, `lk_tc_reduce_{proj_core,nat}`, & `tcFullCicAtH_of_cut` -/

theorem rank7_isUnitLikeH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hprev : ∀ fl' < fl, TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl')
    (hlkWhnf : ∀ {H S Fr k Δ lps e e' A m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    (hlkPropLt : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (res ≠ 2#32 → ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) →
        Q (res, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32] (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    {H S Fr k Δ lps ty ty' w m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSty : S ty)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ ty ty') (hBw : InBound (w.eval v))
    (htyT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w))
    (hQ : ∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_unit_like" t3 tExpB
      (rt, tc, ty, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_unit_like ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemU : lean__tc_is_unit_like ∈ lkTcFullRecMod.fns := lkTcFullRecMod_mem_defEqExt hmem
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemP : lk_tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 7 0
  rw [show kBudget M k 7 0 = (kBudget M k 7 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_unit_like) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_is_unit_like, leanTcIsUnitLikeSpec]
  obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv_ptrs H Fr Δ lps k m hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  dsimp only [mScopedLctxEnter]
  obtain ⟨sh, sn, Rl, hml, hshLive, hrestL⟩ := hs.inv_lctx_save H Fr Δ lps k m hm
  refine ⟨sh, sn, Rl, hml, ?_⟩
  let S0' := HeapReach H (fun p => S p ∨ p = sh)
  have hfp0 : LiveFootprint H S0' :=
    liveFootprint_reach (hs.inv_noDangling hm) fun p hp => hp.elim (hfp.2 p) (· ▸ hshLive)
  have hSsub0 : ∀ p, S p → S0' p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hsh0 : S0' sh := TwoZoneReach.root (Or.inr rfl)
  ecall3 hs.inc_ok H S0' Fr Δ lps k sh m _ hm hfp0 hshLive fun H1 m1 hbr1 hfrSh hm1 => ?_
  have hfp1 := liveFootprint_mono_on hfp0 hbr1.1
  have hbf3 : kBudget M k 3 0 ≤ kBudget M k 7 0 - 1 :=
    kBudget_sub1_rank (by omega) (Nat.zero_le M)
  refine cCall_fullRec_fn hbf3 hmemW
    (hlkWhnf hk hv hm1 hfp1 (hSsub0 ty hSty) (denVOfHC_mono_on hbr1.1 hfp0.1 (hSsub0 ty hSty) hd)
      htyT fun rawInd H2 m2 hbr2 hm2 hind => ?_)
  refine fullAdoptTcResH hs hfp1 hbr2 hm2 (fun h0 => (hind h0).1)
    (fun ec H' m' hbr' hm' => by
      have hfrSh' := freshOwnedH_comp_borrow hfp0 (fun _ h => h) hsh0 (hs.inv_wf hm')
        (hs.inv_noDangling hm') hfrSh hbr'
      dsimp only [mScopedLctxExit]
      obtain ⟨cur, oldN, R', hmr', hExt, hrest'⟩ := hrestL.1 H' S0' k m' hfp0 hsh0 hfrSh'.1.1 hm'
      refine ⟨cur, oldN, R', hmr', fun m4 hm4 => ?_⟩
      have hm4' := hrest' m4 hm4
      have hswap := hExt.2
      have hfp' := liveFootprint_mono_on hfp0 hfrSh'.1.1
      have hSafeCur : LkHandlesSafe H' S0' [cur] :=
        hswap S0' [] (fun _ h => h) (fun _ h => nomatch h)
          (lkHandlesSafe_singleton_of_fresh hfp0 hfrSh')
      have hdropCur : LkDecDropSafe H' S0' cur :=
        lkDecDropSafe_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
          (hSafeCur H' (hs.inv_wf hm4') (hs.inv_noDangling hm4') (LkHeapExt.refl H')).1
      ecall3 hs.dec_drop_ok H' S0' Fr Δ lps k cur m4 _ hm4' hfp' hdropCur
        fun _ H5 m5 hst5 hm5 => ?_
      have hbr05 : BorrowStepH S H H5 := by
        refine ⟨LkHeapLeOn.anti hSsub0 (LkHeapLeOn.trans hfrSh'.1.1 hst5.1),
          fun S0 hs0 hfpS0 hS0 hhs hSafe => ?_⟩
        have hSafeSh : LkHandlesSafe H' S0 (sh :: hs0) :=
          hfrSh'.2.2 S0 [] hs0 hfpS0 (fun p hp => hSsub0 p (hS0 p hp))
            (fun x hx => hSsub0 x (hhs x hx)) hSafe
        have hSafeC := hswap S0 hs0 (fun p hp => hSsub0 p (hS0 p hp))
          (fun x hx => hSsub0 x (hhs x hx)) hSafeSh
        have h0 := hSafeC H' (hs.inv_wf hm4') (hs.inv_noDangling hm4') (LkHeapExt.refl H')
        have hsubR : ∀ q, HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs0, p = x) q → S0' q :=
          fun _ hq => heapReach_idem_sub_3 hfp'.1 (fun p hp =>
            hp.elim (fun h => hSsub0 p (hS0 p h)) fun ⟨x, hx, hpx⟩ => hpx ▸ hSsub0 x (hhs x hx)) hq
        exact h0.2 H5 (hs.inv_wf hm5) (hs.inv_noDangling hm5) (lkDecStep_anti_base_3 hsubR hst5)
      exact hQ false false ec H5 m5 hbr05 hm5 fun hc => by cases hc)
    (fun hraw => ?_)
  obtain ⟨hfrInd, ind', hdInd, hdeqInd⟩ := hind hraw
  exact hdE.is_unit_like_loop_realizes (extSub_stepPrev Γext _) hv hfp0 hsh0 hfrSh hfrInd hm2
    hdInd hBw hdeqInd hrestL
    (fun hk1 hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (by
        rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
        · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
        · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M))
        hmemW (hlkWhnf (Nat.le_trans hk1 hk) hv hm' hfp' hS' hd' hT' hQ'))
    (fun hk1 hm' hfp' hS' hd' hlc' hpre' hQ' =>
      lkTcFullStepPrev_fn (by
        rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
        · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
        · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M))
        hmemP (hlkPropLt (Nat.le_trans hk1 hk) hv hm' hfp' hS' hd' hlc' hpre' hQ'))
    (fun hk' hm' hfp' hS' hd' hBw' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_fuel hk' (by omega) (Nat.zero_le M)) hmemU
        ((hprev _ (Nat.lt_of_lt_of_le hk' hk)).isUnitLike_ok (Nat.le_refl _) hv hm' hfp' hS' hd'
          hBw' hT' hQ'))
    (fun ok res err H' m' hbr' hm' hr => hQ ok res err H' m' (borrowStepH_anti hSsub0 hbr') hm' hr)

theorem rank7_isUnitLike_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hlkWhnfSort : ∀ {H S Fr k Δ lps e uE m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e (.sort uE) →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False))
    {H S Fr k Δ lps ty uE m Q} (hk : k ≤ fl)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSty : S ty)
    (hd : LiveExprIn H ty (.sort uE))
    (hQ : ∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → False) → Q (ok, res, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_unit_like" t3 tExpB
      (rt, tc, ty, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_unit_like ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 7 0
  rw [show kBudget M k 7 0 = (kBudget M k 7 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_unit_like) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_is_unit_like, leanTcIsUnitLikeSpec]
  obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv_ptrs H Fr Δ lps k m hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  dsimp only [mScopedLctxEnter]
  obtain ⟨sh, sn, Rl, hml, hshLive, hrestL⟩ := hs.inv_lctx_save H Fr Δ lps k m hm
  refine ⟨sh, sn, Rl, hml, ?_⟩
  let S0' := HeapReach H (fun p => S p ∨ p = sh)
  have hfp0 : LiveFootprint H S0' :=
    liveFootprint_reach (hs.inv_noDangling hm) fun p hp => hp.elim (hfp.2 p) (· ▸ hshLive)
  have hSsub0 : ∀ p, S p → S0' p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hsh0 : S0' sh := TwoZoneReach.root (Or.inr rfl)
  ecall3 hs.inc_ok H S0' Fr Δ lps k sh m _ hm hfp0 hshLive fun H1 m1 hbr1 hfrSh hm1 => ?_
  have hfp1 := liveFootprint_mono_on hfp0 hbr1.1
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
    (hlkWhnfSort hk hm1 hfp1 (hSsub0 ty hSty) (liveExprIn_mono_on hbr1.1 hfp0.1 (hSsub0 ty hSty) hd)
      fun rawInd H2 m2 hbr2 hm2 hind => ?_)
  refine fullAdoptTcResH hs hfp1 hbr2 hm2 (fun h0 => (hind h0).1)
    (fun ec H' m' hbr' hm' => by
      have hfrSh' := freshOwnedH_comp_borrow hfp0 (fun _ h => h) hsh0 (hs.inv_wf hm')
        (hs.inv_noDangling hm') hfrSh hbr'
      dsimp only [mScopedLctxExit]
      obtain ⟨cur, oldN, R', hmr', hExt, hrest'⟩ := hrestL.1 H' S0' k m' hfp0 hsh0 hfrSh'.1.1 hm'
      refine ⟨cur, oldN, R', hmr', fun m4 hm4 => ?_⟩
      have hm4' := hrest' m4 hm4
      have hswap := hExt.2
      have hfp' := liveFootprint_mono_on hfp0 hfrSh'.1.1
      have hSafeCur : LkHandlesSafe H' S0' [cur] :=
        hswap S0' [] (fun _ h => h) (fun _ h => nomatch h)
          (lkHandlesSafe_singleton_of_fresh hfp0 hfrSh')
      have hdropCur : LkDecDropSafe H' S0' cur :=
        lkDecDropSafe_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
          (hSafeCur H' (hs.inv_wf hm4') (hs.inv_noDangling hm4') (LkHeapExt.refl H')).1
      ecall3 hs.dec_drop_ok H' S0' Fr Δ lps k cur m4 _ hm4' hfp' hdropCur
        fun _ H5 m5 hst5 hm5 => ?_
      have hbr05 : BorrowStepH S H H5 := by
        refine ⟨LkHeapLeOn.anti hSsub0 (LkHeapLeOn.trans hfrSh'.1.1 hst5.1),
          fun S0 hs0 hfpS0 hS0 hhs hSafe => ?_⟩
        have hSafeSh : LkHandlesSafe H' S0 (sh :: hs0) :=
          hfrSh'.2.2 S0 [] hs0 hfpS0 (fun p hp => hSsub0 p (hS0 p hp))
            (fun x hx => hSsub0 x (hhs x hx)) hSafe
        have hSafeC := hswap S0 hs0 (fun p hp => hSsub0 p (hS0 p hp))
          (fun x hx => hSsub0 x (hhs x hx)) hSafeSh
        have h0 := hSafeC H' (hs.inv_wf hm4') (hs.inv_noDangling hm4') (LkHeapExt.refl H')
        have hsubR : ∀ q, HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs0, p = x) q → S0' q :=
          fun _ hq => heapReach_idem_sub_3 hfp'.1 (fun p hp =>
            hp.elim (fun h => hSsub0 p (hS0 p h)) fun ⟨x, hx, hpx⟩ => hpx ▸ hSsub0 x (hhs x hx)) hq
        exact h0.2 H5 (hs.inv_wf hm5) (hs.inv_noDangling hm5) (lkDecStep_anti_base_3 hsubR hst5)
      exact hQ false false ec H5 m5 hbr05 hm5 fun hc => by cases hc)
    (fun hraw => ?_)
  obtain ⟨hfrInd, hdInd⟩ := hind hraw
  exact hdE.is_unit_like_sort_loop_realizes (extSub_stepPrev Γext _) hfp0 hsh0 hfrSh hfrInd hm2
    hdInd hrestL
    (fun ok res err H' m' hbr' hm' hr => hQ ok res err H' m' (borrowStepH_anti hSsub0 hbr') hm' hr)

theorem rank4_lkReduceProjCoreH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps c sn idx snN idxN inner' innerTy innerTyB c' proj' projTy A m Q}
    (hk : k ≤ fl) (hv : okV lps) (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSc : S c)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ c c') (hsn : LiveNameIn H sn snN)
    (hidx : idx.toNat = idxN)
    (hdeqC : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx inner' c' innerTyB)
    (htrP : TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy)
    (hprojT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A)
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx proj' r' A) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_reduce_proj_core" t4 t1
      (tc, c, sn, idx, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_reduce_proj_core ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist3
  have hmemL : lean__tc_reduce_proj_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist3)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lk_tc_reduce_proj_core) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, lkTcReduceProjCoreSpec]
  exact fullWrapExpOEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_reduce_proj_core
    hmemL _ rfl hm hfp hQ
    (rank3_reduceProjCoreH hs hdI hfull hk hv hm hfp hSc hd hsn hidx hdeqC htrP hprojT
      fun _ _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)

theorem rank5_lkReduceNatH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lk_tc_reduce_nat" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist3
  have hmemL : lean__tc_reduce_nat ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist3)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lk_tc_reduce_nat) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv, lkTcReduceNatSpec]
  exact fullWrapExpOEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M)) lean__tc_reduce_nat hmemL
    _ rfl hm hfp hQ
    (rank4_reduceNatH hs hdI hfull hk hv hm hfp hSe hd heT
      fun _ _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)

/-- Assemble ALL Ranks `1..8` of `TcFullCicAtH fl` from `TcFuelCutAtH fl` and
`∀ fl' < fl, TcFullCicAtH fl'` in exact topological order! -/
theorem tcFullCicAtH_of_cut
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    (hprev : ∀ fl' < fl, TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl') :
    TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl := by
  have hredNat : ∀ {fl' H S Fr k' Δ lps e e' A m Q}, fl' < fl → k' ≤ fl' → okV lps →
      invH H Fr Δ lps k' m → LiveFootprint H S → S e →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ ok hv vR err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k' m' →
        (ok = true → hv = true → FreshOwnedH H H' S vR ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ vR r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (ok, hv, vR, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k' 4 0) "lean__tc_reduce_nat" t3 tExpOE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hfl' hk' hv hm hfp hSe hd heT hQ =>
      rank4_reduceNatH hs hdI (hprev _ hfl') hk' hv hm hfp hSe hd heT hQ
  have hWhnf : ∀ {H S Fr k Δ lps e eE e' A m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ eE → TrExprS env lkenv lps Δ eE e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hv hm hfp hSe hdE hlc hcoh htrE heT hQ =>
      rank2_whnfH hs hcut hprev hredNat hk hv hm hfp hSe hdE hlc hcoh htrE heT hQ
  have hWhnfSort : ∀ {H S Fr k Δ lps e uE m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e (.sort uE) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_whnf" t3 tExpE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hfp hSe hd => rank2_whnf_sortH hs hk hm hfp hSe hd
  have hLkWhnf : ∀ {H S Fr k Δ lps e e' A m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False) :=
    fun hk hv hm hfp hSe hd heT hQ => rank3_lkWhnfH hs hWhnf hk hv hm hfp hSe hd heT hQ
  have hLkWhnfSort : ∀ {H S Fr k Δ lps e uE m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e (.sort uE) →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False) :=
    fun hk hm hfp hSe hd hQ => rank3_lkWhnf_sortH hs hWhnfSort hk hm hfp hSe hd hQ
  have hEnsSortCore : ∀ {H S Fr k Δ lps e e' s w m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ uE u', LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
            InBound (u'.eval v) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') (.sort w)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hv hm hfp hSe hSs hd hBw heT hQ =>
      rank3_ensureSortCoreH hmE hs hWhnf hk hv hm hfp hSe hSs hd hBw heT hQ
  have hEnsSortCoreSort : ∀ {H S Fr k Δ lps e uE s m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      LiveExprIn H e (.sort uE) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hfp hSe hSs hd hQ => rank3_ensureSortCore_sortH hs hWhnfSort hk hm hfp hSe hSs hd hQ
  have hEnsPiCore : ∀ {H S Fr k Δ lps e e' s w m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ nm domE bodyE bi A B,
            LiveExprIn H' r (.forallE nm domE bodyE bi) ∧
            lkExprLC (.forallE nm domE bodyE bi) ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ (.forallE nm domE bodyE bi) ∧
            TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.forallE A B) (.sort w)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_pi_core" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hv hm hfp hSe hSs hd hBw heT hQ =>
      rank3_ensurePiCoreH hs hWhnf hk hv hm hfp hSe hSs hd hBw heT hQ
  have hLkInfLt : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧ ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False) :=
    fun hk hv hm hfp hSe hd hlc hpre hQ =>
      rank2_lkInfer_ltH hs hcut hk hv hm hfp hSe hd hlc hpre hQ
  have hLkInfSortLt : ∀ {H S Fr k Δ lps e eE uE u' m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE →
      lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧ ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          LiveExprIn H' r (.sort (.succ uE))) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False) :=
    fun hk hm hfp hSe hd hst huL hQ =>
      rank2_lkInfer_sort_ltH hs hcut hk hm hfp hSe hd hst huL hQ
  have hLkInfSort : ∀ {H S Fr k Δ lps e eE uE u' m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE →
      lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort (.succ uE))) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False) :=
    fun hk hm hfp hSe hd hst huL hQ =>
      hLkInfSortLt hk hm hfp hSe hd hst huL fun r H' m' hbr hm' h =>
        hQ r H' m' hbr hm' fun h0 => let ⟨hfr, _, _, _, hd'⟩ := h h0; ⟨hfr, hd'⟩
  have hLkInf : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
        Q (r, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1 (tc, e, ()) m Q
        (fun _ _ _ _ => False) :=
    fun hk hv hm hfp hSe hd hlc hpre hQ =>
      rank2_lkInferH hs hcut hk hv hm hfp hSe hd hlc hpre hQ
  have hEnsSort : ∀ {H S Fr k Δ lps e e' s w m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ uE u', LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
            InBound (u'.eval v) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') (.sort w)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_sort" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hv hm hfp hSe hSs hd hBw heT hQ =>
      rank4_ensureSortH (Frame := Frame) (invH := invH)
        hEnsSortCore hk hv hm hfp hSe hSs hd hBw heT hQ
  have hEnsSortSort : ∀ {H S Fr k Δ lps e uE s m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      LiveExprIn H e (.sort uE) →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_sort" t4 tExpE
        (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hfp hSe hSs hd hQ =>
      rank4_ensureSort_sortH (invH := invH) hEnsSortCoreSort hk hm hfp hSe hSs hd hQ
  have hIsPropLt : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          (res = true →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) →
        Q (ok, res, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_is_prop" t3 tExpB
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hv hm hfp hSe hd hlc hpre hQ =>
      rank5_isPropH hmE hs hLkInfLt hLkInfSortLt hEnsSort hEnsSortSort hk hv hm hfp hSe hd hlc
        hpre hQ
  have hIsProp : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → res = true →
          (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
          ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero)) →
        Q (ok, res, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_is_prop" t3 tExpB
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hv hm hfp hSe hd hlc hpre hQ =>
      hIsPropLt hk hv hm hfp hSe hd hlc hpre fun ok res err H' m' hbr hm' h =>
        hQ ok res err H' m' hbr hm' fun hok hres => let ⟨_, _, _, hr⟩ := h hok; hr hres
  have hLkPropLt : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (res ≠ 2#32 → ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) →
        Q (res, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32] (tc, e, ()) m Q
        (fun _ _ _ _ => False) :=
    fun hk hv hm hfp hSe hd hlc hpre hQ =>
      rank6_lkIsProp_ltH hs hIsPropLt hk hv hm hfp hSe hd hlc hpre hQ
  have hLkProp : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (res = 1#32 →
          (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
          ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero)) →
        Q (res, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32] (tc, e, ()) m Q
        (fun _ _ _ _ => False) :=
    fun hk hv hm hfp hSe hd hlc hpre hQ =>
      rank6_lkIsPropH hs hIsPropLt hk hv hm hfp hSe hd hlc hpre hQ
  have hUnitLike : ∀ {H S Fr k Δ lps ty ty' w m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S ty →
      denVOfHC InBound bud env oc lkenv lps v H Δ ty ty' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w) →
      (∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
        Q (ok, res, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_unit_like" t3 tExpB
        (rt, tc, ty, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hv hm hfp hSty hd hBw htyT hQ =>
      rank7_isUnitLikeH hs hdE hprev hLkWhnf hLkPropLt hk hv hm hfp hSty hd hBw htyT hQ
  have hUnitLikeSort : ∀ {H S Fr k Δ lps ty uE m Q}, k ≤ fl →
      invH H Fr Δ lps k m → LiveFootprint H S → S ty → LiveExprIn H ty (.sort uE) →
      (∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → res = true → False) → Q (ok, res, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_unit_like" t3 tExpB
        (rt, tc, ty, ()) m Q (fun _ _ _ _ => False) :=
    fun hk hm hfp hSty hd hQ => rank7_isUnitLike_sortH hs hdE hLkWhnfSort hk hm hfp hSty hd hQ
  exact
    { cut := hcut
      whnfCore_ok := fun hk hv hm hfp hSe hd heT hQ =>
        rank1_whnfCoreH hcut hk hv hm hfp hSe hd heT hQ
      infer_ok := fun hk hv hm hfp hSe hd hlc hpre hQ =>
        rank1_inferH hcut hk hv hm hfp hSe hd hlc hpre hQ
      check_ok := fun hk hv hm hfp hSe hd hdlp hΔ hLvlB hQ =>
        rank1_checkH hs hcut hk hv hm hfp hSe hd hdlp hΔ hLvlB hQ
      isDefEq_ok := fun hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS hp hQ =>
        rank1_isDefEqH hs hcut hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS hp hQ
      isDefEqOffset_ok := fun hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS
          hp hQ =>
        rank1_isDefEqOffsetH hmE hs hcut hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS
          htrT htrS hp hQ
      inferLit_ok := fun hk hv hm hfp hd hQ => rank1_inferLitH hs hk hv hm hfp hd hQ
      lkInfer_ok := hLkInf
      lkCheck_ok := fun hk hv hm hfp hSe hd hdlp hΔ hLvlB hQ =>
        rank2_lkCheckH hs hcut hk hv hm hfp hSe hd hdlp hΔ hLvlB hQ
      lkWhnfCore_ok := fun hk hv hm hfp hSe hd heT hQ =>
        rank2_lkWhnfCoreH hs hcut hk hv hm hfp hSe hd heT hQ
      lkIsDefEq_ok := fun hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS hp hQ =>
        rank2_lkIsDefEqH hs hcut hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS
          hp hQ
      whnfFvar_ok := fun hk hv hm hfp hSe hd heT hQ =>
        rank2_whnfFvarH hs hcut hk hv hm hfp hSe hd heT hQ
      whnf_ok := hWhnf
      whnf_sort_ok := hWhnfSort
      lkWhnf_ok := hLkWhnf
      ensureSortCore_ok := hEnsSortCore
      ensurePiCore_ok := hEnsPiCore
      tryUnfoldProjApp_ok := fun hk hv hm hfp hSe hd heT hQ =>
        rank3_tryUnfoldProjAppH hs (fun hk' hv' hm' hfp' hS' hd' heT' hQ' =>
          rank2_lkWhnfCoreH hs hcut hk' hv' hm' hfp' hS' hd' heT' hQ') hk hv hm hfp hSe hd heT hQ
      lkEnsureSortCore_ok := fun hk hv hm hfp hSe hSs hd hBw heT hQ =>
        rank4_lkEnsureSortCoreH hs hEnsSortCore hk hv hm hfp hSe hSs hd hBw heT hQ
      lkEnsurePiCore_ok := fun hk hv hm hfp hSe hSs hd hBw heT hQ =>
        rank4_lkEnsurePiCoreH hs hEnsPiCore hk hv hm hfp hSe hSs hd hBw heT hQ
      ensureSort_ok := hEnsSort
      ensureType_ok := fun hk hv hm hfp hSe hd hlc hpre hQ =>
        rank4_ensureTypeH hs hLkInf hEnsSortCore hk hv hm hfp hSe hd hlc hpre hQ
      tryStrLitExp_ok := fun hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS hp hQ =>
        rank4_tryStrLitExpH hmE hs hcut hLkWhnf hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT
          hcohS htrT htrS hp hQ
      isProp_ok := hIsProp
      lkIsProp_ok := hLkProp
      isDefEqProofIrrel_ok := fun hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS
          hp hQ =>
        rank7_isDefEqProofIrrelH hmE hs hLkInf hLkInfSort hLkProp
          (fun hk' hv' hm' hfp' hSt' hSs' hdt' hds' hlcT' hlcS' hcohT' hcohS' htrT' htrS' hp' hQ' =>
            rank1_isDefEqH hs hcut hk' hv' hm' hfp' hSt' hSs' hdt' hds' hlcT' hlcS' hcohT' hcohS'
              htrT' htrS' hp' hQ')
          hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS hp hQ
      isUnitLike_ok := hUnitLike
      isUnitLike_sort_ok := hUnitLikeSort
      isDefEqUnitLike_ok := fun hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS
          hp hQ =>
        rank8_isDefEqUnitLikeH hmE hs hcut hLkInf hLkInfSort hLkWhnf hLkWhnfSort hUnitLike
          hUnitLikeSort hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS hp hQ }

/-! ## 4. `DefEq` Rank `2..11` Proofs (`binding`, `app`, `args`, `quick`, `eta`, `delta`) -/

theorem rank2_isDefEqBindingH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (hbind : ((∃ nm d b bi, tE = .lam nm d b bi) ∧ (∃ nm d b bi, sE = .lam nm d b bi)) ∨
      ((∃ nm d b bi, tE = .forallE nm d b bi) ∧ (∃ nm d b bi, sE = .forallE nm d b bi)))
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_is_def_eq_binding" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_binding ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_def_eq_binding) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_is_def_eq_binding]
  exact hdE.is_def_eq_binding_realizes (extSub_stepPrev Γext _) hv hm hfp hSt hSs hdtE hdsE hlcT
    hlcS hcohT hcohS hbind htrT htrS hpair
    (fun hm' hfp' hSa' hSb' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB' hp' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hfull.isDefEq_ok hk hv hm' hfp' hSa' hSb' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB'
          hp' hQ')) hQ

theorem rank2_isDefEqAppH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_is_def_eq_app" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_app ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_def_eq_app) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_is_def_eq_app]
  exact hdE.is_def_eq_app_realizes (extSub_stepPrev Γext _) hv hm hfp hSt hSs hdtE hdsE hlcT hlcS
    hcohT hcohS htrT htrS hpair
    (fun hm' hfp' hSa' hSb' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB' hp' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hfull.isDefEq_ok hk hv hm' hfp' hSa' hSb' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB'
          hp' hQ')) hQ

theorem rank2_isDefEqArgsH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hsame : SameAppHeadH lps H t s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_is_def_eq_args" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_args ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist3
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq_args) hmem ?_
  dsimp only [lkTcCoreStepEnv, lean__tc_is_def_eq_args]
  exact hdE.is_def_eq_args_realizes (extSub_stepPrev Γext _) hv hm hfp hSt hSs hsame hdtE hdsE
    hlcT hlcS hcohT hcohS htrT htrS hpair
    (fun hm' hfp' hSa' hSb' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB' hp' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hfull.isDefEq_ok hk hv hm' hfp' hSa' hSb' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB'
          hp' hQ')) hQ

/-- Direct Rank-3 proof of `lean__tc_quick_is_def_eq` stepping through EVERY branch of compiled
`leanTcQuickIsDefEqSpec` (including exact `tk = sk` binding congruence, symmetric `Sort`
equivalence under `TcDefEqPairCastB`, `mdata`, `lit`, and `UNDEF`). -/
theorem rank3_quickIsDefEqH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → r = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_quick_is_def_eq" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hdt : denVOfHC InBound bud env oc lkenv lps v H Δ t t' := ⟨tE, hdtE, hlcT, hcohT, htrT⟩
  have hds : denVOfHC InBound bud env oc lkenv lps v H Δ s s' := ⟨sE, hdsE, hlcS, hcohS, htrS⟩
  have hside : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx t' A ∨
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx s' A :=
    hpair.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hmem : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist3
  have hmemB : lean__tc_is_def_eq_binding ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_quick_is_def_eq) hmem ?_
  change leanTcQuickIsDefEqSpec _ (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcQuickIsDefEqSpec]
  by_cases hts : t = s
  · rw [ite_eq_left hts]; subst hts
    have heqE : tE = sE := liveExprIn_func (hs.inv_wf hm) hdtE hdsE
    refine hQ true 1#32 0#32 H m (borrowStepH_refl_3 S H) hm fun _ _ => ?_
    rcases hside with htA | hsA
    · exact hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ) htrT (heqE ▸ htrS)
        (hcohT.top t' s' htrT (heqE ▸ htrS)) htA
    · exact .symm (hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ) (heqE ▸ htrS)
        htrT (hcohT.top s' t' (heqE ▸ htrS) htrT) hsA)
  · rw [ite_eq_right hts]
    obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv_ptrs H Fr Δ lps k m hm
    refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
    ecall3 hs.exprEqv_ok H S Fr Δ lps k t s tE sE m _ hm hfp hdtE hdsE
      fun eqv H1 m1 hbr1 hm1 heqv => ?_; dsimp only
    by_cases he2 : eqv = 2#32
    · rw [ite_eq_left he2]
      exact fullFailH hs hm1 (liveFootprint_mono_on hfp hbr1.1)
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H2 m2 hbr2 hm2 =>
          hQ false 0#32 ec H2 m2 (borrowStepH_trans hbr1 hbr2) hm2 fun hc => by cases hc
    · rw [ite_eq_right he2]; by_cases he0 : eqv ≠ 0#32
      · rw [ite_eq_left he0]
        exact hQ true 1#32 0#32 H1 m1 hbr1 hm1 fun _ _ => heqv he2 he0 hv t' s' A hdt hds hside
      · rw [ite_eq_right he0]; dsimp only [leanTcQuickAfterEqv]
        obtain ⟨⟨R1', h1'⟩, _, ⟨R3', h3'⟩, _⟩ := hs.inv_ptrs H1 Fr Δ lps k m1 hm1
        refine ⟨st, R1', h1', pool, R3', h3', ?_⟩
        have hfp1 := liveFootprint_mono_on hfp hbr1.1
        have hdt1 := denVOfHC_mono_on hbr1.1 hfp.1 hSt hdt
        have hds1 := denVOfHC_mono_on hbr1.1 hfp.1 hSs hds
        ecall3 hs.psetContains_defEq_sound H1 S Fr Δ lps k t s t' s' A m1 _ hv hm1 hfp1 hdt1
          hds1 hside fun sc H2 m2 hbr2 hm2 hsc => ?_; dsimp only
        have hbr12 := borrowStepH_trans hbr1 hbr2
        by_cases hsc2 : sc = 2#32
        · rw [ite_eq_left hsc2]
          exact fullFailH hs hm2 (liveFootprint_mono_on hfp hbr12.1)
            (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H3 m3 hbr3 hm3 =>
              hQ false 0#32 ec H3 m3 (borrowStepH_trans hbr12 hbr3) hm3 fun hc => by cases hc
        · rw [ite_eq_right hsc2]; by_cases hsc0 : sc ≠ 0#32
          · rw [ite_eq_left hsc0]; exact hQ true 1#32 0#32 H2 m2 hbr12 hm2 fun _ _ => hsc hsc2 hsc0
          · rw [ite_eq_right hsc0]
            have hdtE2 := liveExprIn_mono_on hbr12.1 hfp.1 hSt hdtE
            have hdsE2 := liveExprIn_mono_on hbr12.1 hfp.1 hSs hdsE
            have hfp2 := liveFootprint_mono_on hfp hbr12.1
            ecall3 hs.tag_ok H2 Fr Δ lps k t tE m2 _ hm2 hdtE2
              fun tk m3 hm3 ht3 ht10 ht6 ht7 _ _ _ _ _ ht9 _ => ?_
            ecall3 hs.tag_ok H2 Fr Δ lps k s sE m3 _ hm3 hdsE2
              fun sk m4 hm4 hs3 hs10 hs6 hs7 _ _ _ _ _ hs9 _ => ?_; dsimp only
            by_cases hks : tk = sk
            · rw [ite_eq_left hks]; subst hks
              by_cases hlam : tk = 6#32 ∨ tk = 7#32
              · rw [ite_eq_left hlam]
                have hbind : ((∃ nm d b bi, tE = .lam nm d b bi) ∧
                    (∃ nm d b bi, sE = .lam nm d b bi)) ∨
                    ((∃ nm d b bi, tE = .forallE nm d b bi) ∧
                    (∃ nm d b bi, sE = .forallE nm d b bi)) :=
                  hlam.elim (fun h6 => Or.inl ⟨ht6 h6, hs6 h6⟩) (fun h7 => Or.inr ⟨ht7 h7, hs7 h7⟩)
                refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemB
                  (rank2_isDefEqBindingH hdE hfull hk hv hm4 hfp2 hSt hSs hdtE2 hdsE2 hlcT hlcS
                    hcohT hcohS hbind htrT htrS hpair fun ok r err H5 m5 hbr5 hm5 hr => ?_)
                dsimp only; have hbr05 := borrowStepH_trans hbr12 hbr5
                cases ok
                · simp only [↓reduceIte]
                  exact hQ false 0#32 err H5 m5 hbr05 hm5 fun hc => by cases hc
                · simp only [Bool.true_eq_false, ↓reduceIte]
                  exact hQ true (if r then 1#32 else 0#32) 0#32 H5 m5 hbr05 hm5 fun _ h1' => by
                    cases r
                    · cases h1'
                    · exact hr rfl rfl
              · rw [ite_eq_right hlam]; by_cases h3' : tk = 3#32
                · rw [ite_eq_left h3']
                  obtain ⟨u1E, rfl⟩ := ht3 h3'
                  obtain ⟨u2E, rfl⟩ := hs3 h3'
                  cases htrT with
                  | sort hu1L =>
                    cases htrS with
                    | sort hu2L =>
                      have hwf1 := lkLevelToVLevel_wf hu1L
                      have hwf2 := lkLevelToVLevel_wf hu2L
                      obtain ⟨⟨Rs3, hms3⟩, _, ⟨Rp3, hmp3⟩, _⟩ := hs.inv_ptrs H2 Fr Δ lps k m4 hm4
                      refine ⟨st, Rs3, hms3, pool, Rp3, hmp3, ?_⟩
                      ecall3 hs.ctorGet_ok H2 Fr Δ lps k t (.sort u1E) 0#32 m4 _ hm4 hdtE2
                        (by simp [lkExprNumObjFields])
                        fun u1 m5 hm5 _ hdu1 _ _ _ _ _ _ _ _ _ _ _ => ?_
                      ecall3 hs.ctorGet_ok H2 Fr Δ lps k s (.sort u2E) 0#32 m5 _ hm5 hdsE2
                        (by simp [lkExprNumObjFields])
                        fun u2 m6 hm6 _ hdu2 _ _ _ _ _ _ _ _ _ _ _ => ?_
                      ecall3 hs.levelEquiv_ok H2 S Fr Δ lps k u1 u2 u1E u2E m6 _ hm6 hfp2
                        (hdu1 rfl u1E rfl) (hdu2 rfl u2E rfl)
                        fun r H7 m7 hbr7 hm7 hle => ?_; dsimp only
                      have hbr07 := borrowStepH_trans hbr12 hbr7
                      by_cases hr2 : r = 2#32
                      · rw [ite_eq_left hr2]
                        exact fullFailH hs hm7 (liveFootprint_mono_on hfp hbr07.1)
                          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H8 m8 hbr8 hm8 =>
                            hQ false 0#32 ec H8 m8 (borrowStepH_trans hbr07 hbr8) hm8
                              fun hc => by cases hc
                      · rw [ite_eq_right hr2]
                        refine hQ true (if r ≠ 0#32 then 1#32 else 0#32) 0#32 H7 m7 hbr07 hm7
                          fun _ h1' => ?_
                        by_cases hr0 : r ≠ 0#32
                        · have heqL := hle hr2 hr0 _ _ hu1L hu2L
                          rcases hside with htA | hsA
                          · exact hmE.metaCast.defeq_cast
                              (.sortDF hwf1 hwf2 heqL (hmE.sort_inv htA)) htA
                          · exact .symm (hmE.metaCast.defeq_cast
                              (.sortDF hwf2 hwf1 (fun v' => (heqL v').symm) (hmE.sort_inv hsA)) hsA)
                        · rw [ite_eq_right hr0] at h1'; cases h1'
                · rw [ite_eq_right h3']; by_cases h10 : tk = 10#32
                  · rw [ite_eq_left h10]
                    obtain ⟨md1, ch1, rfl⟩ := ht10 h10
                    obtain ⟨md2, ch2, rfl⟩ := hs10 h10
                    ecall3 hs.ctorGet_ok H2 Fr Δ lps k t (.mdata md1 ch1) 1#32 m4 _ hm4 hdtE2
                      (by simp [lkExprNumObjFields])
                      fun t1 m5 hm5 ht1S _ _ hch1 _ _ _ _ _ _ _ _ _ => ?_
                    ecall3 hs.ctorGet_ok H2 Fr Δ lps k s (.mdata md2 ch2) 1#32 m5 _ hm5 hdsE2
                      (by simp [lkExprNumObjFields])
                      fun s1 m6 hm6 hs1S _ _ hch2 _ _ _ _ _ _ _ _ _ => ?_
                    have hpairCh : TcDefEqPairCastB InBound bud env oc lps v Δ ch1 ch2 t' s' A := by
                      rcases hpair with ⟨htA, ⟨Ts, hsTs⟩ | ⟨_, _, hc, _⟩⟩ |
                        ⟨hsA, ⟨Tt, htTt⟩ | ⟨_, _, hc, _⟩⟩
                      · exact Or.inl ⟨htA, Or.inl ⟨Ts, hsTs⟩⟩
                      · cases hc
                      · exact Or.inr ⟨hsA, Or.inl ⟨Tt, htTt⟩⟩
                      · cases hc
                    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
                      (hfull.isDefEq_ok hk hv hm6 hfp2 (ht1S hfp2.1 hSt) (hs1S hfp2.1 hSs)
                        (hch1 rfl md1 ch1 rfl) (hch2 rfl md2 ch2 rfl) hlcT hlcS hcohT.2 hcohS.2
                        (tc_whnf_mdata_sound htrT) (tc_whnf_mdata_sound htrS) hpairCh
                        fun ok r err H7 m7 hbr7 hm7 hr => ?_)
                    dsimp only; have hbr07 := borrowStepH_trans hbr12 hbr7
                    cases ok
                    · simp only [↓reduceIte]
                      exact hQ false 0#32 err H7 m7 hbr07 hm7 fun hc => by cases hc
                    · simp only [Bool.true_eq_false, ↓reduceIte]
                      exact hQ true (if r then 1#32 else 0#32) 0#32 H7 m7 hbr07 hm7 fun _ h1' => by
                        cases r
                        · cases h1'
                        · exact hr rfl rfl
                  · rw [ite_eq_right h10]; by_cases h9 : tk = 9#32
                    · rw [ite_eq_left h9]
                      obtain ⟨v1, rfl⟩ := ht9 h9
                      obtain ⟨v2, rfl⟩ := hs9 h9
                      cases htrT
                      cases htrS
                      obtain ⟨⟨Rs3, hms3⟩, _, ⟨Rp3, hmp3⟩, _⟩ := hs.inv_ptrs H2 Fr Δ lps k m4 hm4
                      refine ⟨st, Rs3, hms3, pool, Rp3, hmp3, ?_⟩
                      ecall3 hs.ctorGet_ok H2 Fr Δ lps k t (.lit v1) 0#32 m4 _ hm4 hdtE2
                        (by simp [lkExprNumObjFields])
                        fun l1 m5 hm5 _ _ hdl1 _ _ _ _ _ _ _ _ _ _ => ?_
                      ecall3 hs.ctorGet_ok H2 Fr Δ lps k s (.lit v2) 0#32 m5 _ hm5 hdsE2
                        (by simp [lkExprNumObjFields])
                        fun l2 m6 hm6 _ _ hdl2 _ _ _ _ _ _ _ _ _ _ => ?_
                      ecall3 hs.litEq_ok H2 Fr Δ lps k l1 l2 v1 v2 m6 _ hm6
                        (hdl1 rfl v1 rfl) (hdl2 rfl v2 rfl) fun leq m7 hm7 hle => ?_; dsimp only
                      refine hQ true (if leq ≠ 0#32 then 1#32 else 0#32) 0#32 H2 m7 hbr12 hm7
                        fun _ h1' => ?_
                      by_cases hl0 : leq ≠ 0#32
                      · have hveq := hle hl0; subst hveq
                        rcases hside with htA | hsA
                        · exact htA
                        · exact hsA
                      · rw [ite_eq_right hl0] at h1'; cases h1'
                    · rw [ite_eq_right h9]
                      exact hQ true 2#32 0#32 H2 m4 hbr12 hm4 fun _ hc => by cases hc
            · rw [ite_eq_right hks]
              exact hQ true 2#32 0#32 H2 m4 hbr12 hm4 fun _ hc => by cases hc

theorem rank10_etaExpandIotaH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 10 0) "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_eta_expand_iota_reduce_recursor ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemR : lk_tc_inductive_reduce_rec ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlist3)
  have hpos := kBudget_pos M k 10 0
  rw [show kBudget M k 10 0 = (kBudget M k 10 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_eta_expand_iota_reduce_recursor) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_eta_expand_iota_reduce_recursor]
  exact hdE.eta_expand_iota_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hd heT
    (fun hm' hfp' hS' hd' hlc' hpre' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (hfull.lkInfer_ok hk hv hm' hfp' hS' hd' hlc' hpre' hQ'))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (hfull.lkWhnf_ok hk hv hm' hfp' hS' hd' hT' hQ'))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemR
        (rank8_lkInductiveReduceRecH hs hdI hfull hk hv hm' hfp' hS' hd' hT' hQ')) hQ

theorem rank11_tryEtaExpansionH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 11 0) "lean__tc_try_eta_expansion_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_try_eta_expansion_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemE : lean__tc_eta_expand_iota_reduce_recursor ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hpos := kBudget_pos M k 11 0
  rw [show kBudget M k 11 0 = (kBudget M k 11 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_try_eta_expansion_core) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_try_eta_expansion_core]
  exact hdE.try_eta_exp_realizes (extSub_stepPrev Γext _) hv hm hfp hSt hSs hdtE hdsE hlcT hlcS
    hcohT hcohS htrT htrS hpair
    (fun hm' hfp' hS' hd' hlc' hpre' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (hfull.lkInfer_ok hk hv hm' hfp' hS' hd' hlc' hpre' hQ'))
    (fun hm' hfp' hS' hd' hst' huL' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (rank2_lkInfer_sort_ltH hs hfull.cut hk hm' hfp' hS' hd' hst' huL'
          fun r H1 m'' hbr hm'' h =>
          hQ' r H1 m'' hbr hm'' fun h0 => let ⟨hfr, _, _, _, hd''⟩ := h h0; ⟨hfr, hd''⟩))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (hfull.lkWhnf_ok hk hv hm' hfp' hS' hd' hT' hQ'))
    (fun hm' hfp' hS' hd' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (rank3_lkWhnf_sortH hs hfull.whnf_sort_ok hk hm' hfp' hS' hd' hQ'))
    (fun hm' hfp' hSa' hSb' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB' hp' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hfull.isDefEq_ok hk hv hm' hfp' hSa' hSb' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB'
          hp' hQ'))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemE
        (rank10_etaExpandIotaH hs hdI hdE hfull hk hv hm' hfp' hS' hd' hT' hQ')) hQ

theorem rank5_tryEtaStructH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_try_eta_struct_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_try_eta_struct_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_try_eta_struct_core) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_try_eta_struct_core]
  exact hdE.try_eta_struct_realizes (extSub_stepPrev Γext _) hv hm hfp hSt hSs hdtE hdsE hlcT hlcS
    hcohT hcohS htrT htrS hpair
    (fun hm' hfp' hS' hd' hlc' hpre' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (hfull.lkInfer_ok hk hv hm' hfp' hS' hd' hlc' hpre' hQ'))
    (fun hm' hfp' hS' hd' hst' huL' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (rank2_lkInfer_sort_ltH hs hfull.cut hk hm' hfp' hS' hd' hst' huL'
          fun r H1 m'' hbr hm'' h =>
          hQ' r H1 m'' hbr hm'' fun h0 => let ⟨hfr, _, _, _, hd''⟩ := h h0; ⟨hfr, hd''⟩))
    (fun hm' hfp' hSa' hSb' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB' hp' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hfull.isDefEq_ok hk hv hm' hfp' hSa' hSb' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB'
          hp' hQ')) hQ

theorem rank4_lazyDeltaStepH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps a b aE bE a' b' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hdaE : LiveExprIn H a aE) (hdbE : LiveExprIn H b bE)
    (hlcA : lkExprLC aE) (hlcB : lkExprLC bE)
    (hcohA : TrExprCohSub InBound bud env oc lkenv lps v Δ aE)
    (hcohB : TrExprCohSub InBound bud env oc lkenv lps v Δ bE)
    (htrA : TrExprS env lkenv lps Δ aE a') (htrB : TrExprS env lkenv lps Δ bE b')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A)
    (hab : LkHandlesSafe H S [a, b]) (hba : LkHandlesSafe H S [b, a])
    (hQ : ∀ a1 b1 st err H' m', ConsumingStep2H S H H' a b a1 b1 err → invH H' Fr Δ lps k m' →
      LkLiveObjAtH H' b1 →
      (err = 0#32 →
        (st = 2#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) ∧
        (st ≠ 2#32 →
          ∃ a1E b1E a1' b1',
            LiveExprIn H' a1 a1E ∧ LiveExprIn H' b1 b1E ∧ lkExprLC a1E ∧ lkExprLC b1E ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ a1E ∧
            TrExprCohSub InBound bud env oc lkenv lps v Δ b1E ∧
            TrExprS env lkenv lps Δ a1E a1' ∧ TrExprS env lkenv lps Δ b1E b1' ∧
            ((a1E = aE ∧ a' = a1') ∨
              ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' a1' Ta) ∧
            ((b1E = bE ∧ b' = b1') ∨
              ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b' b1' Tb))) →
      Q (a1, b1, st, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes
      (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_lazy_delta_reduction_step ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemQ : lean__tc_quick_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemW : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemA : lean__tc_is_def_eq_args ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hmemU : lean__tc_try_unfold_proj_app ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist3)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_lazy_delta_reduction_step) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_lazy_delta_reduction_step]
  exact hdE.lazy_delta_step_realizes (extSub_stepPrev Γext _) hv hm hfp hdaE hdbE hlcA hlcB
    hcohA hcohB htrA htrB hpair hab hba
    (fun hm' hfp' hSx' hSy' hdx' hdy' hlcX' hlcY' hcohX' hcohY' htrX' htrY' hp' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemQ
        (rank3_quickIsDefEqH hmE hs hdE hfull hk hv hm' hfp' hSx' hSy' hdx' hdy' hlcX' hlcY'
          hcohX' hcohY' htrX' htrY' hp' hQ'))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (hfull.lkWhnfCore_ok hk hv hm' hfp' hS' hd' hT' hQ'))
    (fun hm' hfp' hSx' hSy' hsame hdx' hdy' hlcX' hlcY' hcohX' hcohY' htrX' htrY' hp' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemA
        (rank2_isDefEqArgsH hdE hfull hk hv hm' hfp' hSx' hSy' hsame hdx' hdy' hlcX' hlcY'
          hcohX' hcohY' htrX' htrY' hp' hQ'))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemU
        (hfull.tryUnfoldProjApp_ok hk hv hm' hfp' hS' hd' hT' hQ')) hQ

theorem rank5_lazyDeltaProjH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps te se sn idx snN idxN teE seE tN' sN' A Ts m Q}
    (hk : k ≤ fl) (hv : okV lps) (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hSte : S te) (hSse : S se) (hSsn : S sn) (hSidx : S idx)
    (hdte : LiveExprIn H te teE) (hdse : LiveExprIn H se seE)
    (hlcTe : lkExprLC teE) (hlcSe : lkExprLC seE)
    (hcohTe : TrExprCohSub InBound bud env oc lkenv lps v Δ teE)
    (hcohSe : TrExprCohSub InBound bud env oc lkenv lps v Δ seE)
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN)
    (htrT : TrExprS env lkenv lps Δ (.proj snN idxN teE) tN')
    (htrS : TrExprS env lkenv lps Δ (.proj snN idxN seE) sN')
    (htT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A)
    (hsT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sN' Ts)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_lazy_delta_proj_reduction" t6 tExpB
      (rt, tc, te, se, sn, idx, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_lazy_delta_proj_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlist3
  have hmemS : lean__tc_lazy_delta_reduction_step ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hmemP : lk_tc_reduce_proj_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist3)
  have hmemD : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist3)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_lazy_delta_proj_reduction) hmem ?_
  dsimp only [lkTcDefEqExtStepEnv, lean__tc_lazy_delta_proj_reduction]
  have hltS : ∀ {k'}, k' ≤ k → kBudget M k' 4 0 ≤ kBudget M k 5 0 - 1 := fun {k'} hk' => by
    rcases Nat.eq_or_lt_of_le hk' with rfl | hlt
    · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
    · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M)
  have hltD : ∀ {k'}, k' ≤ k → kBudget M k' 0 0 ≤ kBudget M k 5 0 - 1 := fun {k'} hk' => by
    rcases Nat.eq_or_lt_of_le hk' with rfl | hlt
    · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
    · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M)
  exact hdE.lazy_delta_proj_realizes (extSub_stepPrev Γext _) hv hm hfp hSte hSse hSsn hSidx
    hdte hdse hlcTe hlcSe hcohTe hcohSe hsn hidx htrT htrS htT hsT
    (fun hk' hm' hfp' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB' haT hbT hab hba hQ' =>
      lkTcFullStepPrev_fn (hltS hk') hmemS
        (rank4_lazyDeltaStepH hmE hs hdE hfull (Nat.le_trans hk' hk) hv hm' hfp' hda' hdb' hlcA'
          hlcB' hcohA' hcohB' htrA' htrB' (tcDefEqPairCastB_of_typed haT hbT) hab hba
          fun a1 b1 st err H1 m'' hc hm'' hlb1 hstep =>
            hQ' a1 b1 st err H1 m'' hc hm'' hlb1 fun herr0 =>
              let ⟨heq2, hcont⟩ := hstep herr0
              ⟨heq2, fun hne2 =>
                let ⟨a1E, b1E, a1', b1', hda1, hdb1, hlc1, hlc2, hcoh1, hcoh2, htr1, htr2,
                  hAstep, hBstep⟩ := hcont hne2
                ⟨a1', b1', ⟨a1E, hda1, hlc1, hcoh1, htr1⟩, ⟨b1E, hdb1, hlc2, hcoh2, htr2⟩,
                  hAstep.elim (fun ⟨_, hEq⟩ => hEq ▸ haT) (fun ⟨_, hdeq⟩ =>
                    hmE.metaCast.defeq_cast hdeq haT),
                  hBstep.elim (fun ⟨_, hEq⟩ => hEq ▸ hbT) (fun ⟨_, hdeq⟩ =>
                    hmE.metaCast.defeq_cast hdeq hbT)⟩⟩))
    (fun hk' hm' hfp' hSc' hc' hsn0 hidx0 hdeqC htrP hprojT hQ' =>
      lkTcFullStepPrev_fn (hltS hk') hmemP
        (rank4_lkReduceProjCoreH hs hdI hfull (Nat.le_trans hk' hk) hv hm' hfp' hSc' hc' hsn0
          hidx0 hdeqC htrP hprojT hQ'))
    (fun hk' hm' hfp' hSa' hSb' hda' hdb' hlcA' hlcB' hcohA' hcohB' htrA' htrB' hp' hQ' =>
      lkTcFullStepPrev_fn (hltD hk') hmemD
        (hfull.cut.isDefEqCore_ok (Nat.le_trans hk' hk) hv hm' hfp' hSa' hSb' hda' hdb' hlcA'
          hlcB' hcohA' hcohB' htrA' htrB' hp' hQ')) hQ

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 TcCalleeDefEqH
#assert_std3 TcLowerDefEqInvH
#assert_std3 rank0_whnfCoreCached_sortH
#assert_std3 rank1_whnfCore_sortH
#assert_std3 rank2_lkWhnfCore_sortH
#assert_std3 rank4_reduceNat_sortH
#assert_std3 rank5_lkReduceNat_sortH
#assert_std3 rank7_isUnitLikeH
#assert_std3 rank7_isUnitLike_sortH
#assert_std3 rank4_lkReduceProjCoreH
#assert_std3 rank5_lkReduceNatH
#assert_std3 tcFullCicAtH_of_cut
#assert_std3 rank2_isDefEqBindingH
#assert_std3 rank2_isDefEqAppH
#assert_std3 rank2_isDefEqArgsH
#assert_std3 rank3_quickIsDefEqH
#assert_std3 rank10_etaExpandIotaH
#assert_std3 rank11_tryEtaExpansionH
#assert_std3 rank5_tryEtaStructH
#assert_std3 rank4_lazyDeltaStepH
#assert_std3 rank5_lazyDeltaProjH

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
