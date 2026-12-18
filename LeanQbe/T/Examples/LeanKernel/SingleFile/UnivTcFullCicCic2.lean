/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCore2
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C Heap+Frame & 19-Rule `IsDefEqCastB` Mutual-Induction Engine — Part 2
(`SingleFile/UnivTcFullCicCic2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-C lift of
`TypeChecker/EngineWpFullCic2.lean`:

1. **Framed Cyclic Callee Aliases & `TcLowerDeepInvH`**:
   - Polymorphic over caller frame `Fr : Frame` on every cyclic callee,
   - Caller-discharged Wave-B guards: `LkNatBinOpMatch`, `Nat.{pow,shiftLeft}`, `LkNatPredMatch`,
     `IsKTargetInEnv`, `IsEtaStructInEnv`, `HeadIsIndValH`.
2. **Complete `Infer` / `Whnf` / `Recursor` Rank Proofs** (`infer_app` `io = false` and
   `reduce_proj` / `reduce_recursor` / `lk_inductive_reduce_rec` / `lk_reduce_recursor` proved
   DIRECTLY from their compiled specs!).
3. **Rank-0 `fuelCut` Step Proofs #1 (`infer_type_core` + `.sort` fast-path) & #2
   (`whnf_core_cached`)**:
   - Runtime `lkExprLC` discharge via `hasLooseBvars_ok` + `lkExprLC_of_live_data_zero`,
   - `ConsumingStep1H` OOM-safe composition for `lk_level_mk_succ` / `lk_expr_mk_sort`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2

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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCore2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullCicCic2 leaked arch imports: {arch.toList}"

private theorem ext_mem_by_anyH2 (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_extH2 {Γext : Env} {k : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext k) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_by_anyH2 _ hex) h

local macro "ecall2" h:term : tactic =>
  `(tactic| (refine cCall_extH2 ($h) (by decide)))

local macro "mlist2" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem borrowStepH_refl_2 (S : BitVec 64 → Prop) (H : LkHeapMap) : BorrowStepH S H H :=
  ⟨LkHeapLeOn.refl S H, fun _ _ _ _ _ h => h⟩

private theorem tcInferPostCastB_liveExpr {InBound bud env oc lkenv lps v H Δ eE r}
    (h : TcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r) :
    ∃ rE, LiveExprIn H r rE :=
  let ⟨rE, _, _, _, hdr, _⟩ := h; ⟨rE, hdr⟩

private theorem tcInferPostCastB_liveObjAtH {InBound bud env oc lkenv lps v H Δ eE r}
    (h : TcInferPostCastB InBound bud env oc lkenv lps v H Δ eE r) : LkLiveObjAtH H r :=
  let ⟨_, hdr⟩ := tcInferPostCastB_liveExpr h; liveExprIn_liveObjAtH hdr

/-- Extract `HasTypeCastB` for the projected inner term directly from `IsRecProjApp` via
`app_inv` (zero 13-rule `VEnv.HasType → HasTypeCastB` conversion needed!). -/
private theorem trProj_inner_hasTypeCastB {InBound bud env oc lkenv} {lps : List LkName} {v}
    {Δ : VLCtx} {snN idxN inner' innerTy proj' projTy A} (hmE : TcCastMeta InBound bud env oc lkenv)
    (htrP : TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy)
    (hprojT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A) :
    ∃ innerTyB, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx inner' innerTyB := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfields⟩ := htrP
  obtain ⟨_, _, _, hrec⟩ := trProjFields_extract hfields
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq, _⟩ := hrec
  rw [hEq, VExpr.apps_append] at hprojT
  simp only [VExpr.apps, List.foldl_cons, List.foldl_nil] at hprojT
  obtain ⟨B, _, _, hIn⟩ := hmE.metaCast.app_inv hprojT
  exact ⟨B, hIn⟩

public section

/-! ## 1. Framed Cyclic Callee Aliases & `TcLowerDeepInvH` -/

/-- Framed cyclic callee contract for `lean__tc_infer_type_core` at fixed `(k, lps, v)`. -/
@[expose] def TcCalleeInferCoreH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (lps : List LkName) (v : Nat → Nat) (ioFix : Option Bool) : Prop :=
  ∀ {H0 S0 Fr0 Δ' e' io' eE' m' Q'}, (∀ b, ioFix = some b → io' = b) →
    invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 e' → LiveExprIn H0 e' eE' →
    (io' = true → lkExprLC eE') → TcInferPreCastB InBound bud env oc lkenv lps v Δ' io' eE' →
    (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
      (ok = true → FreshOwnedH H0 H1 S0 r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H1 Δ' eE' r) →
      Q' (ok, r, err, ()) m'') →
    Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic callee contract for `lk_tc_ensure_sort_core`. -/
@[expose] def TcCalleeEnsureSortH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 Δ' e' v' s w m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 e' →
    (s = 0#64 ∨ S0 s) →
    denVOfHC InBound bud env oc lkenv lps v H0 Δ' e' v' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx v' (.sort w) →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
        ∃ uE u', LiveExprIn H1 r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          InBound (u'.eval v) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx v' (.sort u') (.sort w)) →
      Q' (r, ()) m'') →
    Γc "lk_tc_ensure_sort_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic callee contract for `lk_tc_ensure_pi_core`. -/
@[expose] def TcCalleeEnsurePiH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 e' v' s w m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 e' →
    (s = 0#64 ∨ S0 s) →
    denVOfHC InBound bud env oc lkenv lps v H0 Δ e' v' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx v' (.sort w) →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
        ∃ nm domE bodyE bi A B,
          LiveExprIn H1 r (.forallE nm domE bodyE bi) ∧ lkExprLC (.forallE nm domE bodyE bi) ∧
          TrExprCohSub InBound bud env oc lkenv lps v Δ (.forallE nm domE bodyE bi) ∧
          TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx v' (.forallE A B) (.sort w)) →
      Q' (r, ()) m'') →
    Γc "lk_tc_ensure_pi_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic callee contract for `lean__tc_whnf`. -/
@[expose] def TcCalleeWhnfH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 x xE x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    LiveExprIn H0 x xE → lkExprLC xE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ xE → TrExprS env lkenv lps Δ xE x' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
    (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (ok = true → FreshOwnedH H0 H1 S0 r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
      Q' (ok, r, err, ()) m'') →
    Γc "lean__tc_whnf" t3 tExpE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic callee contract for `lk_tc_whnf`. -/
@[expose] def TcCalleeLkWhnfH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 x x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
      Q' (r, ()) m'') →
    Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic callee contract for `lk_tc_whnf_core`. -/
@[expose] def TcCalleeLkWhnfCoreH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
      Q' (r, ()) m'') →
    Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic callee contract for `lk_tc_infer`. -/
@[expose] def TcCalleeLkInferH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 x xE m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    LiveExprIn H0 x xE → lkExprLC xE → TcInferPreCastB InBound bud env oc lkenv lps v Δ true xE →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H1 Δ xE r) →
      Q' (r, ()) m'') →
    Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic callee contract for `lk_tc_is_def_eq`. -/
@[expose] def TcCalleeLkIsDefEqH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 Δ' t s tE sE t' s' T m' Q'}, invH H0 Fr0 Δ' lps k m' →
    LiveFootprint H0 S0 → S0 t → S0 s → LiveExprIn H0 t tE → LiveExprIn H0 s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ' tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ' sE →
    TrExprS env lkenv lps Δ' tE t' → TrExprS env lkenv lps Δ' sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ' tE sE t' s' T →
    (∀ res H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
      (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx t' s' T) →
      Q' (res, ()) m'') →
    Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed `.sort` fast-path cyclic callee contract for `lk_tc_infer` (`rank2_lkInfer_sort_ltH`),
allowing `to_cnstr_when_{K,structure}` to infer `Sort 7` under `Sort 0..8` with ZERO `hSortBound`!
-/
@[expose] def TcCalleeLkInferSortH (Frame : Type) (lps : List LkName) (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) : Prop :=
  ∀ {H0 S0 Fr0 x xE uE u' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    LiveExprIn H0 x xE → lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort (.succ uE))) →
      Q' (r, ()) m'') →
    Γc "lk_tc_infer" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed `.sort` fast-path cyclic callee contract for `lk_tc_whnf` (`rank3_lkWhnf_sortH`). -/
@[expose] def TcCalleeLkWhnfSortH (Frame : Type) (lps : List LkName) (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) : Prop :=
  ∀ {H0 S0 Fr0 x uE m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    LiveExprIn H0 x (.sort uE) →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort uE)) →
      Q' (r, ()) m'') →
    Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed `.sort` fast-path cyclic callee contract for `lk_tc_whnf_core`
(`rank2_lkWhnfCore_sortH`). -/
@[expose] def TcCalleeLkWhnfCoreSortH (Frame : Type) (lps : List LkName) (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) : Prop :=
  ∀ {H0 S0 Fr0 x uE cr' cp' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    LiveExprIn H0 x (.sort uE) →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧ LiveExprIn H1 r (.sort uE)) →
      Q' (r, ()) m'') →
    Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)

/-- Framed tristate cyclic callee contract for `lk_tc_is_def_eq` (`0#32 = false`, `2#32 = err`,
any other code = `true`, matching `cWrapExpB` and `EngineWpRecursor.recIsDefEqExt`). -/
@[expose] def TcCalleeLkIsDefEqTriH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 Δ' t s tE sE t' s' T m' Q'}, invH H0 Fr0 Δ' lps k m' →
    LiveFootprint H0 S0 → S0 t → S0 s → LiveExprIn H0 t tE → LiveExprIn H0 s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ' tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ' sE →
    TrExprS env lkenv lps Δ' tE t' → TrExprS env lkenv lps Δ' sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ' tE sE t' s' T →
    (∀ res H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
      (res ≠ 2#32 → res ≠ 0#32 →
        IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx t' s' T) →
      Q' (res, ()) m'') →
    Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic callee contract for `lk_tc_is_prop`. -/
@[expose] def TcCalleeLkIsPropH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 x xE m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    LiveExprIn H0 x xE → lkExprLC xE →
    (TcInferPreCastB InBound bud env oc lkenv lps v Δ true xE ∨
      ∃ uE u', lkStripMData xE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
    (∀ res H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (res = 1#32 →
        (∀ uE u', lkStripMData xE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
        ∃ x', TrExprS env lkenv lps Δ xE x' ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort .zero)) →
      Q' (res, ()) m'') →
    Γc "lk_tc_is_prop" t2 [i32] (tc, x, ()) m' Q' (fun _ _ _ _ => False)

/-- Wave-C heap-indexed, frame-polymorphic, 19-rule `IsDefEqCastB` loop-body relational contract
for the `Infer` / `Whnf` / `Recursor` inner loop helpers, with ALL caller-discharged Wave-B guards
(`LkNatBinOpMatch`, `Nat.{pow,shiftLeft}`, `LkNatPredMatch`, `IsKTargetInEnv`, `IsEtaStructInEnv`,
`HeadIsIndValH`) and framed cyclic callees (`TcCallee*H`) discharged by mutual induction! -/
structure TcLowerDeepInvH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  infer_const_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e nm ls io m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e (.const nm ls) →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.const nm ls) →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.const nm ls) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferConstantSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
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
  infer_proj_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e io sn idx pe m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e (.proj sn idx pe) → lkExprLC (.proj sn idx pe) →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.proj sn idx pe) →
    TcCalleeInferCoreH Frame InBound bud env oc lkenv rt tc invH Γc k lps v none →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.proj sn idx pe) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferProjSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  inst1_app_sound : ∀ H S Fr Δ lps k fb arg nm domE bodyE bi fE aE f' a' A' A2' B' u m
    (Q : Post t1), okV lps → invH H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H fb bodyE → LiveExprIn H arg aE →
    lkExprLC (.forallE nm domE bodyE bi) → lkExprLC aE →
    TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A' B') →
    TrExprS env lkenv lps Δ fE f' → TrExprS env lkenv lps Δ aE a' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f' (.forallE A' B') →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A2' → InBound (u.eval v) →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A2' A' (.sort u) →
    (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.app fE aE) res) →
      Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, fb, arg, ()) m Q (fun _ _ _ _ => False)
  inst1_let_sound : ∀ H S Fr Δ lps k lb lv nm ty val body nd e' A m (Q : Post t1),
    okV lps → invH H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H lb body → LiveExprIn H lv val → lkExprLC (.letE nm ty val body nd) →
    TrExprS env lkenv lps Δ (.letE nm ty val body nd) e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ res r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, lb, lv, ()) m Q (fun _ _ _ _ => False)
  reduce_proj_core_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps c sn idx snN idxN inner' innerTy innerTyB c' proj' projTy A m Q},
    okV lps → invH H Fr Δ lps k m → LiveFootprint H S → S c →
    denVOfHC InBound bud env oc lkenv lps v H Δ c c' → LiveNameIn H sn snN → idx.toNat = idxN →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx inner' c' innerTyB →
    TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A →
    TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx proj' r' A) →
      Q (ok, hv, r, err, ()) m') →
    leanTcReduceProjCoreSpec Γc (rt, tc, c, sn, idx, ()) m Q (fun _ _ _ _ => False)
  reduce_bin_nat_op_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps op e cs fnm a1E a2E e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LkNatBinOpMatch op fnm →
    LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E) →
    lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
    TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
    TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') →
    leanTcReduceBinNatOpSpec Γc (rt, tc, op, e, cs, ()) m Q (fun _ _ _ _ => False)
  reduce_pow_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e fnm a1E a2E e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → fnm = lkStrName2 "Nat" "pow" →
    LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E) →
    lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
    TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
    TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') →
    leanTcReducePowSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  reduce_shiftLeft_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e fnm a1E a2E e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → fnm = lkStrName2 "Nat" "shiftLeft" →
    LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E) →
    lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
    TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
    TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') →
    leanTcReduceShiftLeftSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  reduce_bin_nat_pred_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps op e fnm a1E a2E e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LkNatPredMatch op fnm →
    LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E) →
    lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
    TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
    TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') →
    leanTcReduceBinNatPredSpec Γc (rt, tc, op, e, ()) m Q (fun _ _ _ _ => False)
  reduce_nat_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e e' A m Q}, okV lps → invH H Fr Δ lps k m → LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeWhnfH Frame InBound bud env oc lkenv rt tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 op x cs fnm a1E a2E x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → LkNatBinOpMatch op fnm →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_reduce_bin_nat_op" tBinNat tExpOE (rt, tc, op, x, cs, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 x fnm a1E a2E x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → fnm = lkStrName2 "Nat" "pow" →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_reduce_pow" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 x fnm a1E a2E x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → fnm = lkStrName2 "Nat" "shiftLeft" →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_reduce_shiftLeft" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 op x fnm a1E a2E x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → LkNatPredMatch op fnm →
      LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      lkExprLC (.app (.app (.const fnm []) a1E) a2E) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E) →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_reduce_bin_nat_pred" tBinPred tExpOE (rt, tc, op, x, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') →
    leanTcReduceNatSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  whnf_core_app_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e cr cp cache fE aE e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e (.app fE aE) → lkExprLC (.app fE aE) →
    TrExprCohSub InBound bud env oc lkenv lps v Δ (.app fE aE) →
    TrExprS env lkenv lps Δ (.app fE aE) e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_whnf_core" t3bb tExpE (rt, tc, x, cr', cp', ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 x x' T cr' cp' ca' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_whnf_core_cached" t3bbb tExpE (rt, tc, x, cr', cp', ca', ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_reduce_recursor" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') →
    leanTcWhnfCoreApp Γc rt tc st pool e cr cp cache Q m
  quot_rec_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e e' A m Q}, okV lps → invH H Fr Δ lps k m → LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A → lkenv.quotInit = true →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') →
    leanTcQuotReduceRecSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  mk_nullary_cnstr_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps iv ty np ty' w m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S iv → S ty → IsKTargetInEnv env lkenv H iv np → HeadIsIndValH H ty iv →
    denVOfHC InBound bud env oc lkenv lps v H Δ ty ty' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w) →
    (∀ ok hv nc err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S nc ∧
        ∃ ncE nc' T,
          LiveExprIn H' nc ncE ∧ lkExprLC ncE ∧
          TrExprCohSub InBound bud env oc lkenv lps v Δ ncE ∧
          TrExprS env lkenv lps Δ ncE nc' ∧
          (∀ uE, lkStripMData ncE ≠ .sort uE) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nc' T ∧
          (∀ e' w', HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' →
            InBound (w'.eval v) →
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' T (.sort w') →
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' nc' ty')) →
      Q (ok, hv, nc, err, ()) m') →
    leanTcMkNullaryCnstrSpec Γc (rt, tc, iv, ty, np, ()) m Q (fun _ _ _ _ => False)
  expand_eta_struct_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps iv eType e eTy' e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S iv → S eType → S e → IsEtaStructInEnv env lkenv H iv →
    HeadIsIndValH H eType iv →
    denVOfHC InBound bud env oc lkenv lps v H Δ eType eTy' →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' eTy' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') →
    leanTcExpandEtaStructSpec Γc (rt, tc, iv, eType, e, ()) m Q (fun _ _ _ _ => False)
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
  to_cnstr_when_structure_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps iv e flags e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S iv → S e → IsIndValInEnv lkenv H iv →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ {H0 S0 Fr0 iv' eTy x eTy' x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv' → S0 eTy → S0 x → IsEtaStructInEnv env lkenv H0 iv' →
      HeadIsIndValH H0 eTy iv' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ eTy eTy' →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' eTy' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_expand_eta_struct" t5 tExpE (rt, tc, iv', eTy, x, ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkInferSortH Frame lps tc invH Γc k Δ →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfSortH Frame lps tc invH Γc k Δ →
    TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfCoreSortH Frame lps tc invH Γc k Δ →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') →
    leanTcToCnstrWhenStructureSpec Γc (rt, tc, iv, e, flags, ()) m Q (fun _ _ _ _ => False)
  induct_rec_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e cr cp e' A m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    TcCalleeLkInferH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkIsPropH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ {H0 S0 Fr0 iv np x flags x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv → S0 x → IsKTargetInEnv env lkenv H0 iv np →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_to_cnstr_when_K" recT5i tExpE (rt, tc, iv, np, x, flags, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {H0 S0 Fr0 iv x flags x' T m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 iv → S0 x → IsIndValInEnv lkenv H0 iv →
      denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (ok = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_to_cnstr_when_structure" recT4i tExpE (rt, tc, iv, x, flags, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') →
    leanTcInductiveReduceRecSpec Γc (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)

/-! ## 2. Complete `Infer` Rank Proofs (`fvar`, `constant`, `lambda`, `pi`, `app`, `let`, `proj`) -/

theorem rank1_inferFvarH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr k Δ lps e id m Q} (_hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hd : LiveExprIn H e (.fvar id))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.fvar id) r) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_fvar" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_fvar ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist2
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_fvar) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferFvarSpec]
  ecall2 hs.lctxFindDeclFvar_ok H Fr Δ lps k e id m _ hv hm hd fun d m1 hm1 hdF => ?_; dsimp only
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0]
    exact fullFailH hs hm1 hfp (liveExprIn_liveObjAtH hd) (Or.inl rfl) (Or.inl rfl)
      fun ec H' m' hbr' hm' => hQ false 0#64 ec H' m' hbr' hm' fun hc => by cases hc
  · rw [ite_eq_right hd0]
    ecall2 hdF hd0 k m1 _ hm1 fun ty m2 hm2 hty => ?_
    let S1 := HeapReach H (fun p => S p ∨ p = ty)
    have hfpS1 : LiveFootprint H S1 :=
      liveFootprint_reach (hs.inv_noDangling hm2) fun p hp =>
        hp.elim (hfp.2 p) (· ▸ tcInferPostCastB_liveObjAtH hty)
    have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    ecall2 hs.inc_ok H S1 Fr Δ lps k ty m2 _ hm2 hfpS1 (tcInferPostCastB_liveObjAtH hty)
      fun H3 m3 hbr3 hfrT hm3 =>
        hQ true ty 0#32 H3 m3 (borrowStepH_anti hSsub1 hbr3) hm3 fun _ =>
          ⟨freshOwnedH_anti hSsub1 hfrT,
           hty.mono_on hbr3.1 hfpS1.1 (TwoZoneReach.root (Or.inr rfl))⟩

theorem rank1_inferConstantH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps e nm ls io m Q} (_hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e (.const nm ls))
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.const nm ls))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.const nm ls) r) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_constant" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_constant ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist2
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_constant) hmem ?_
  dsimp only [lkTcCoreStepEnv]
  exact hdI.infer_const_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hd hpre hQ

theorem rank5_inferLambdaH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e0 io nm dom body bi m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e0)
    (hd : LiveExprIn H e0 (.lam nm dom body bi)) (hlc : lkExprLC (.lam nm dom body bi))
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.lam nm dom body bi))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lam nm dom body bi) r) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_lambda" t3b tExpE
      (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_lambda ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlist2
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemS : lk_tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_lambda) hmem ?_
  dsimp only [lkTcInferRemStepEnv]
  exact hdI.infer_lambda_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hd hlc hpre
    (fun _ hm' hfp' hS' hd' hlc' hpre' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
        (hfull.cut.inferTypeCore_plain hk hv hm' hfp' hS' hd' hlc' hpre' hQ'))
    (fun hm' hfp' hS' hSs' hd' hBw' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemS
        (hfull.lkEnsureSortCore_ok hk hv hm' hfp' hS' hSs' hd' hBw' hT' hQ')) hQ

theorem rank5_inferPiH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e0 io nm dom body bi m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e0)
    (hd : LiveExprIn H e0 (.forallE nm dom body bi)) (hlc : lkExprLC (.forallE nm dom body bi))
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.forallE nm dom body bi))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.forallE nm dom body bi) r) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_pi" t3b tExpE
      (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_pi ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlist2
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemS : lk_tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_pi) hmem ?_
  dsimp only [lkTcInferRemStepEnv]
  exact hdI.infer_pi_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hd hlc hpre
    (fun _ hm' hfp' hS' hd' hlc' hpre' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
        (hfull.cut.inferTypeCore_plain hk hv hm' hfp' hS' hd' hlc' hpre' hQ'))
    (fun hm' hfp' hS' hSs' hd' hBw' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemS
        (hfull.lkEnsureSortCore_ok hk hv hm' hfp' hS' hSs' hd' hBw' hT' hQ')) hQ

/-- **Direct Proof of `lean__tc_infer_app` (Rank `5`, Wave-C Heap+Frame + 19-Rule `IsDefEqCastB`):**
- `io = false` (`lk_tc_check` mode): steps DIRECTLY through every branch of compiled
  `leanTcInferAppSpec`, with full LIFO `FreshOwnedH` drops on `(aType, rawPi, ft0)`!
- `io = true` (`lk_tc_infer` mode): discharges the spine loop via `infer_app_io_realizes`! -/
theorem rank5_inferAppH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e io fE aE m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e (.app fE aE)) (hlc : lkExprLC (.app fE aE))
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.app fE aE))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.app fE aE) r) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_app" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_app ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlist2
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemP : lk_tc_ensure_pi_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemD : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_app) hmem ?_
  change leanTcInferAppSpec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
    (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  cases io
  · dsimp only [leanTcInferAppSpec]; rw [ite_eq_left rfl]
    have hLvlApp := hpre.1 rfl
    ecall2 hs.ctorGet_ok H Fr Δ lps k e (.app fE aE) 0#32 m _ hm hd
      (by simp [lkExprNumObjFields]) fun fn m1 hm1 hfnS _ _ _ hf _ _ _ _ _ _ _ _ => ?_
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
      (hfull.cut.inferTypeCore_plain hk hv hm1 hfp (hfnS hfp.1 hSe) (hf rfl fE aE rfl)
        (fun hc => by cases hc) ⟨fun _ => hLvlApp.1, (fun hc => by cases hc)⟩
        fun ok0 ft0 err0 H2 m2 hbr2 hm2 hft0 => ?_); dsimp only
    cases ok0
    · simp only [↓reduceIte]; exact hQ false 0#64 err0 H2 m2 hbr2 hm2 fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hfrFt0, ft0E, f', ft0', wf0, hdFt0E, hlcFt0, hcohFt0, _, htrF, htrFt0, hfT, hBwf0,
        hft0Sort⟩ := hft0 rfl
      have hfp2 := liveFootprint_mono_on hfp hbr2.1
      let S1 := HeapReach H2 (fun p => S p ∨ p = ft0)
      have hfpS1 : LiveFootprint H2 S1 :=
        liveFootprint_reach (hs.inv_noDangling hm2) fun p hp =>
          hp.elim (hfp2.2 p) (· ▸ liveExprIn_liveObjAtH hdFt0E)
      have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hFt0In1 : S1 ft0 := TwoZoneReach.root (Or.inr rfl)
      dsimp only [inferEnsurePiCall]
      refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemP
        (hfull.lkEnsurePiCore_ok hk hv hm2 hfpS1 hFt0In1 (Or.inr (hSsub1 e hSe))
          ⟨ft0E, hdFt0E, hlcFt0, hcohFt0, htrFt0⟩
          hBwf0 hft0Sort fun rawPi H3 m3 hbr3 hm3 hpi => ?_)
      refine fullAdoptTcResH hs hfpS1 hbr3 hm3 (fun h0 => (hpi h0).1)
        (fun ec H' m' hbr' hm' => by
          have hfrFt0' := freshOwnedH_comp_borrow hfp hSsub1 hFt0In1 (hs.inv_wf hm')
            (hs.inv_noDangling hm') hfrFt0 hbr'
          ecall2 hs.dec_drop_ok H' S Fr Δ lps k ft0 m' _ hm'
            (liveFootprint_mono_on hfp hfrFt0'.1.1) hfrFt0'.2.1 fun _ H4 m4 hst4 hm4 =>
              hQ false 0#64 ec H4 m4
                (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm') (hs.inv_noDangling hm')
                  (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrFt0' hst4)
                hm4 fun hc => by cases hc)
        (fun hpi0 => ?_)
      obtain ⟨hfrPi, nm, domE, bodyE, bi, A', B', hdPiE, hlcPi, hcohPi, htrPi, hdeqPi⟩ := hpi hpi0
      have hfPi : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f' (.forallE A' B') :=
        .defeq hBwf0 hdeqPi hfT
      obtain ⟨uA, _, hAT⟩ := hmE.metaCast.pi_inv (IsDefEqCastB.refl_r hdeqPi)
      have htrDom : TrExprS env lkenv lps Δ domE A' := by
        cases htrPi with | forallE hd' _ => exact hd'
      have hfpS13 := liveFootprint_mono_on hfpS1 hbr3.1
      let S2 := HeapReach H3 (fun p => S1 p ∨ p = rawPi)
      have hfpS2 : LiveFootprint H3 S2 :=
        liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
          hp.elim (hfpS13.2 p) (· ▸ liveExprIn_liveObjAtH hdPiE)
      have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hPiIn2 : S2 rawPi := TwoZoneReach.root (Or.inr rfl)
      have hbr03 := borrowStepH_trans hbr2 (borrowStepH_anti hSsub1 hbr3)
      have hdE3 := liveExprIn_mono_on hbr03.1 hfp.1 hSe hd
      ecall2 hs.ctorGet_ok H3 Fr Δ lps k e (.app fE aE) 1#32 m3 _ hm3 hdE3
        (by simp [lkExprNumObjFields]) fun arg m4 hm4 hargS _ _ _ _ ha _ _ _ _ _ _ _ => ?_
      have hdArg : LiveExprIn H3 arg aE := ha rfl fE aE rfl
      have hArgIn2 : S2 arg :=
        hS1sub2 arg (hSsub1 arg (hargS (liveFootprint_mono_on hfp hbr03.1).1 hSe))
      refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
        (hfull.cut.inferTypeCore_plain hk hv hm4 hfpS2 hArgIn2 hdArg (fun hc => by cases hc)
          ⟨fun _ => hLvlApp.2, (fun hc => by cases hc)⟩
          fun okA aType errA H5 m5 hbr5 hm5 haT => ?_); dsimp only
      cases okA
      · simp only [↓reduceIte]
        have hfrPi5 := freshOwnedH_comp_borrow hfpS1 hS1sub2 hPiIn2 (hs.inv_wf hm5)
          (hs.inv_noDangling hm5) hfrPi hbr5
        ecall2 hs.dec_drop_ok H5 S1 Fr Δ lps k rawPi m5 _ hm5
          (liveFootprint_mono_on hfpS1 hfrPi5.1.1) hfrPi5.2.1 fun _ H6 m6 hst6 hm6 => ?_
        have hbr26 := freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hm5) (hs.inv_noDangling hm5)
          (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrPi5 hst6
        have hfrFt6 := freshOwnedH_comp_borrow hfp hSsub1 hFt0In1 (hs.inv_wf hm6)
          (hs.inv_noDangling hm6) hfrFt0 hbr26
        ecall2 hs.dec_drop_ok H6 S Fr Δ lps k ft0 m6 _ hm6
          (liveFootprint_mono_on hfp hfrFt6.1.1) hfrFt6.2.1 fun _ H7 m7 hst7 hm7 =>
            hQ false 0#64 errA H7 m7
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrFt6 hst7)
              hm7 fun hc => by cases hc
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨hfrAT, aTyE, a', A2', uA2, hdATyE, hlcAT, hcohAT, _, htrA, htrA2, haT2, hBuA2,
          hA2Sort⟩ := haT rfl
        have hfpS25 := liveFootprint_mono_on hfpS2 hbr5.1
        let S3 := HeapReach H5 (fun p => S2 p ∨ p = aType)
        have hfpS3 : LiveFootprint H5 S3 :=
          liveFootprint_reach (hs.inv_noDangling hm5) fun p hp =>
            hp.elim (hfpS25.2 p) (· ▸ liveExprIn_liveObjAtH hdATyE)
        have hS2sub3 : ∀ p, S2 p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hATIn3 : S3 aType := TwoZoneReach.root (Or.inr rfl)
        have hdec3Err : ∀ ec Hx mx, BorrowStepH S3 H5 Hx → invH Hx Fr Δ lps k mx →
            cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt aType
              (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt rawPi
                (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt ft0
                  (fun m'' => Q (false, 0#64, ec, ()) m''))) mx := fun ec Hx mx hbrx hmx => by
          have hfrATx := freshOwnedH_comp_borrow hfpS2 hS2sub3 hATIn3 (hs.inv_wf hmx)
            (hs.inv_noDangling hmx) hfrAT hbrx
          ecall2 hs.dec_drop_ok Hx S2 Fr Δ lps k aType mx _ hmx
            (liveFootprint_mono_on hfpS2 hfrATx.1.1) hfrATx.2.1 fun _ Hy my hsty hmy => ?_
          have hbr3y := freshOwnedH_drop_to_borrow hfpS2 (hs.inv_wf hmx) (hs.inv_noDangling hmx)
            (hs.inv_wf hmy) (hs.inv_noDangling hmy) hfrATx hsty
          have hfrPiy := freshOwnedH_comp_borrow hfpS1 hS1sub2 hPiIn2 (hs.inv_wf hmy)
            (hs.inv_noDangling hmy) hfrPi hbr3y
          ecall2 hs.dec_drop_ok Hy S1 Fr Δ lps k rawPi my _ hmy
            (liveFootprint_mono_on hfpS1 hfrPiy.1.1) hfrPiy.2.1 fun _ Hz mz hstz hmz => ?_
          have hbr2z := freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hmy) (hs.inv_noDangling hmy)
            (hs.inv_wf hmz) (hs.inv_noDangling hmz) hfrPiy hstz
          have hfrFtz := freshOwnedH_comp_borrow hfp hSsub1 hFt0In1 (hs.inv_wf hmz)
            (hs.inv_noDangling hmz) hfrFt0 hbr2z
          ecall2 hs.dec_drop_ok Hz S Fr Δ lps k ft0 mz _ hmz
            (liveFootprint_mono_on hfp hfrFtz.1.1) hfrFtz.2.1 fun _ Hw mw hstw hmw =>
              hQ false 0#64 ec Hw mw
                (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hmz) (hs.inv_noDangling hmz)
                  (hs.inv_wf hmw) (hs.inv_noDangling hmw) hfrFtz hstw)
                hmw fun hc => by cases hc
        have hdPiE5 := liveExprIn_mono_on hbr5.1 hfpS2.1 hPiIn2 hdPiE
        ecall2 hs.ctorGet_ok H5 Fr Δ lps k rawPi (.forallE nm domE bodyE bi) 1#32 m5 _ hm5 hdPiE5
          (by simp [lkExprNumObjFields]) fun dType m6 hm6 hdTyS _ _ _ _ _ hdom _ _ _ _ _ _ => ?_
        have hdDom : LiveExprIn H5 dType domE := hdom rfl nm domE bodyE bi rfl
        have hDomIn3 : S3 dType := hS2sub3 dType (hdTyS hfpS25.1 hPiIn2)
        have hafterEq : ∀ eq H7 m7, BorrowStepH S3 H5 H7 → invH H7 Fr Δ lps k m7 →
            (eq = true → ∃ u, InBound (u.eval v) ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A2' A' (.sort u)) →
            (if eq = false then
              mTcFail (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc 10#32 e aType 0#64
                (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt aType
                  (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt rawPi
                    (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt ft0
                      (fun m'' => Q (false, 0#64, ec, ()) m'')))) m7
             else cGet (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rawPi 2#32 (fun fb =>
              cCall1 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_expr_instantiate1"
                t3 i64 (rt, fb, arg, ()) (fun resRaw =>
                  mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc resRaw
                    (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt aType
                      (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt rawPi
                        (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt ft0
                          (fun m'' => Q (false, 0#64, ec, ()) m''))))
                    (fun res => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt aType
                      (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt rawPi
                        (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt ft0
                          (fun m'' => Q (true, res, 0#32, ()) m'')))))) m7) :=
          fun eq H7 m7 hbr7 hm7 heq => by
          cases eq
          · simp only [↓reduceIte]
            have hfpS37 := liveFootprint_mono_on hfpS3 hbr7.1
            exact fullFailH hs hm7 hfpS37 (hfpS37.2 e (hS2sub3 e (hS1sub2 e (hSsub1 e hSe))))
              (hfpS37.2 aType hATIn3) (Or.inl rfl) fun ec H8 m8 hbr8 hm8 =>
                hdec3Err ec H8 m8 (borrowStepH_trans hbr7 hbr8) hm8
          · simp only [Bool.true_eq_false, ↓reduceIte]
            obtain ⟨uEq, hBuEq, hA2Eq⟩ := heq rfl
            have hdPiE7 := liveExprIn_mono_on hbr7.1 hfpS3.1 (hS2sub3 rawPi hPiIn2) hdPiE5
            ecall2 hs.ctorGet_ok H7 Fr Δ lps k rawPi (.forallE nm domE bodyE bi) 2#32 m7 _ hm7
              hdPiE7 (by simp [lkExprNumObjFields]) fun fb m8 hm8 _ _ _ _ _ _ _ hfb _ _ _ _ _ => ?_
            have hfpS37 := liveFootprint_mono_on hfpS3 hbr7.1
            have hdArg7 := liveExprIn_mono_on
              (borrowStepH_trans hbr5 (borrowStepH_anti hS2sub3 hbr7)).1 hfpS2.1 hArgIn2 hdArg
            ecall2 hdI.inst1_app_sound H7 S3 Fr Δ lps k fb arg nm domE bodyE bi fE aE f' a'
              A' A2' B' uEq m8 _ hv hm8 hfpS37 (hfb rfl nm domE bodyE bi rfl) hdArg7 hlcPi
              ((lkExprLC_app_iff fE aE).mp hlc).2 htrPi htrF htrA hfPi haT2 hBuEq hA2Eq
              fun resRaw H9 m9 hbr9 hm9 hres => ?_
            have hbr59 := borrowStepH_trans hbr7 hbr9
            refine fullAdoptExprH hs hm9 (liveFootprint_mono_on hfpS3 hbr59.1)
              (fun ec H' m' hbr' hm' => hdec3Err ec H' m' (borrowStepH_trans hbr59 hbr') hm')
              fun hr0 => ?_
            obtain ⟨hfrRes0, hpostRes⟩ := hres hr0
            have hfrRes := freshOwnedH_borrow_pre hbr7 hfrRes0
            have hfpS29 := liveFootprint_mono_on hfpS25 (borrowStepH_anti hS2sub3 hbr59).1
            let Sa1 := HeapReach H9 (fun p => S2 p ∨ p = resRaw)
            have hfpSa1 : LiveFootprint H9 Sa1 :=
              liveFootprint_reach (hs.inv_noDangling hm9) fun p hp =>
                hp.elim (hfpS29.2 p) (· ▸ tcInferPostCastB_liveObjAtH hpostRes)
            have hSafeATRes : LkHandlesSafe H9 S2 [aType, resRaw] :=
              hfrRes.2.2 S2 [aType] [] hfpS25 hS2sub3
                (fun _ hx => by simp at hx; subst hx; exact hATIn3)
                (lkHandlesSafe_singleton_of_fresh hfpS2 hfrAT)
            have hDropAT : LkDecDropSafe H9 Sa1 aType := by
              have h0 :=
                (hSafeATRes H9 (hs.inv_wf hm9) (hs.inv_noDangling hm9) (LkHeapExt.refl H9)).1
              have hEq : (fun p => S2 p ∨ ∃ x ∈ [resRaw], p = x) =
                  (fun p => S2 p ∨ p = resRaw) := by
                funext p; simp
              rwa [hEq] at h0
            ecall2 hs.dec_drop_ok H9 Sa1 Fr Δ lps k aType m9 _ hm9 hfpSa1 hDropAT
              fun _ H10 m10 hst10 hm10 => ?_
            have hfrRes10 : FreshOwnedH H3 H10 S2 resRaw :=
              freshOwnedH_drop_keep_other hfpS2 (hs.inv_wf hm9) (hs.inv_noDangling hm9)
                (hs.inv_wf hm10) (hs.inv_noDangling hm10) hfrAT hfrRes hst10
            have hpost10 := hpostRes.mono_on hst10.1 hfpSa1.1 (TwoZoneReach.root (Or.inr rfl))
            have hfpS110 := liveFootprint_mono_on hfpS13 (borrowStepH_anti hS1sub2 hfrRes10.1).1
            let Sa2 := HeapReach H10 (fun p => S1 p ∨ p = resRaw)
            have hfpSa2 : LiveFootprint H10 Sa2 :=
              liveFootprint_reach (hs.inv_noDangling hm10) fun p hp =>
                hp.elim (hfpS110.2 p) (· ▸ tcInferPostCastB_liveObjAtH hpost10)
            have hSafePiRes : LkHandlesSafe H10 S1 [rawPi, resRaw] :=
              hfrRes10.2.2 S1 [rawPi] [] hfpS13 hS1sub2
                (fun _ hx => by simp at hx; subst hx; exact hPiIn2)
                (lkHandlesSafe_singleton_of_fresh hfpS1 hfrPi)
            have hDropPi : LkDecDropSafe H10 Sa2 rawPi := by
              have h0 := (hSafePiRes H10 (hs.inv_wf hm10) (hs.inv_noDangling hm10)
                (LkHeapExt.refl H10)).1
              have hEq : (fun p => S1 p ∨ ∃ x ∈ [resRaw], p = x) =
                  (fun p => S1 p ∨ p = resRaw) := by
                funext p; simp
              rwa [hEq] at h0
            ecall2 hs.dec_drop_ok H10 Sa2 Fr Δ lps k rawPi m10 _ hm10 hfpSa2 hDropPi
              fun _ H11 m11 hst11 hm11 => ?_
            have hfrRes11 : FreshOwnedH H2 H11 S1 resRaw :=
              freshOwnedH_drop_keep_other hfpS1 (hs.inv_wf hm10) (hs.inv_noDangling hm10)
                (hs.inv_wf hm11) (hs.inv_noDangling hm11) hfrPi hfrRes10 hst11
            have hpost11 := hpost10.mono_on hst11.1 hfpSa2.1 (TwoZoneReach.root (Or.inr rfl))
            have hfp11 := liveFootprint_mono_on hfp
              (borrowStepH_trans hbr2 (borrowStepH_anti hSsub1 hfrRes11.1)).1
            let Sa3 := HeapReach H11 (fun p => S p ∨ p = resRaw)
            have hfpSa3 : LiveFootprint H11 Sa3 :=
              liveFootprint_reach (hs.inv_noDangling hm11) fun p hp =>
                hp.elim (hfp11.2 p) (· ▸ tcInferPostCastB_liveObjAtH hpost11)
            have hSafeFtRes : LkHandlesSafe H11 S [ft0, resRaw] :=
              hfrRes11.2.2 S [ft0] [] hfp2 hSsub1
                (fun _ hx => by simp at hx; subst hx; exact hFt0In1)
                (lkHandlesSafe_singleton_of_fresh hfp hfrFt0)
            have hDropFt : LkDecDropSafe H11 Sa3 ft0 := by
              have h0 := (hSafeFtRes H11 (hs.inv_wf hm11) (hs.inv_noDangling hm11)
                (LkHeapExt.refl H11)).1
              have hEq : (fun p => S p ∨ ∃ x ∈ [resRaw], p = x) = (fun p => S p ∨ p = resRaw) := by
                funext p; simp
              rwa [hEq] at h0
            ecall2 hs.dec_drop_ok H11 Sa3 Fr Δ lps k ft0 m11 _ hm11 hfpSa3 hDropFt
              fun _ H12 m12 hst12 hm12 => ?_
            have hfrRes12 : FreshOwnedH H H12 S resRaw :=
              freshOwnedH_drop_keep_other hfp (hs.inv_wf hm11) (hs.inv_noDangling hm11)
                (hs.inv_wf hm12) (hs.inv_noDangling hm12) hfrFt0 hfrRes11 hst12
            exact hQ true resRaw 0#32 H12 m12 hfrRes12.1 hm12 fun _ =>
              ⟨hfrRes12, hpost11.mono_on hst12.1 hfpSa3.1 (TwoZoneReach.root (Or.inr rfl))⟩
        have hdArg5 := liveExprIn_mono_on hbr5.1 hfpS2.1 hArgIn2 hdArg
        ecall2 hs.isEagerReduce_ok H5 Fr Δ lps k arg aE m6 _ hm6 hdArg5 fun (er, ()) m7 hm7 => ?_
        dsimp only
        by_cases her : er ≠ 0#32
        · rw [ite_eq_left her]
          obtain ⟨prevEr, Rer, hmer, hupdEr⟩ := hs.inv_eager H5 Fr Δ lps k m7 hm7
          refine ⟨prevEr, Rer, hmer, fun m8 hm8 => ?_⟩
          have hm8' := hupdEr 1#32 m8 hm8
          dsimp only [inferIsDefEqCall]
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
            (hfull.lkIsDefEq_ok hk hv hm8' hfpS3 hATIn3 hDomIn3 hdATyE hdDom hlcAT
              (lkExprLC_forallE_dom hlcPi) hcohAT hcohPi.2 htrA2 htrDom
              (tcDefEqPairCastB_of_typed hA2Sort hAT)
              fun r H9 m9 hbr9 hm9 hr => ?_); dsimp only
          by_cases hr2 : r = 2#32
          · rw [ite_eq_left hr2]
            refine fullErrCodeH hs hm9 (liveFootprint_mono_on hfpS3 hbr9.1)
              fun ec H10 m10 hbr10 hm10 => ?_
            obtain ⟨curEr, Rer2, hmer2, hupd2⟩ := hs.inv_eager H10 Fr Δ lps k m10 hm10
            exact ⟨curEr, Rer2, hmer2, fun m11 hm11 =>
              hdec3Err ec H10 m11 (borrowStepH_trans hbr9 hbr10) (hupd2 prevEr m11 hm11)⟩
          · rw [ite_eq_right hr2]
            obtain ⟨curEr, Rer2, hmer2, hupd2⟩ := hs.inv_eager H9 Fr Δ lps k m9 hm9
            exact ⟨curEr, Rer2, hmer2, fun m10 hm10 =>
              hafterEq (decide (r = 1#32)) H9 m10 hbr9 (hupd2 prevEr m10 hm10)
                fun hdec => ⟨uA2, hBuA2, hr hr2 (by rw [of_decide_eq_true hdec]; decide)⟩⟩
        · rw [ite_eq_right her]
          dsimp only [inferIsDefEqCall]
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
            (hfull.lkIsDefEq_ok hk hv hm7 hfpS3 hATIn3 hDomIn3 hdATyE hdDom hlcAT
              (lkExprLC_forallE_dom hlcPi) hcohAT hcohPi.2 htrA2 htrDom
              (tcDefEqPairCastB_of_typed hA2Sort hAT)
              fun r H8 m8 hbr8 hm8 hr => ?_); dsimp only
          by_cases hr2 : r = 2#32
          · rw [ite_eq_left hr2]
            exact fullErrCodeH hs hm8 (liveFootprint_mono_on hfpS3 hbr8.1)
              fun ec H9 m9 hbr9 hm9 => hdec3Err ec H9 m9 (borrowStepH_trans hbr8 hbr9) hm9
          · rw [ite_eq_right hr2]
            exact hafterEq (decide (r = 1#32)) H8 m8 hbr8 hm8
              fun hdec => ⟨uA2, hBuA2, hr hr2 (by rw [of_decide_eq_true hdec]; decide)⟩
  · exact hdI.infer_app_io_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hd hlc hpre
      (fun _ hm' hfp' hS' hd' hlc' hpre' hQ' =>
        lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
          (hfull.cut.inferTypeCore_plain hk hv hm' hfp' hS' hd' hlc' hpre' hQ'))
      (fun hm' hfp' hS' hSs' hd' hBw' hT' hQ' =>
        lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemP
          (hfull.lkEnsurePiCore_ok hk hv hm' hfp' hS' hSs' hd' hBw' hT' hQ')) hQ

theorem rank5_inferLetH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e0 io nm ty val body nd m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e0)
    (hd : LiveExprIn H e0 (.letE nm ty val body nd)) (hlc : lkExprLC (.letE nm ty val body nd))
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.letE nm ty val body nd))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.letE nm ty val body nd) r) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_let" t3b tExpE
      (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_let ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlist2
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemS : lk_tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemD : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_let) hmem ?_
  dsimp only [lkTcInferRemStepEnv]
  exact hdI.infer_let_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hd hlc hpre
    (fun _ hm' hfp' hS' hd' hlc' hpre' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
        (hfull.cut.inferTypeCore_plain hk hv hm' hfp' hS' hd' hlc' hpre' hQ'))
    (fun hm' hfp' hS' hSs' hd' hBw' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemS
        (hfull.lkEnsureSortCore_ok hk hv hm' hfp' hS' hSs' hd' hBw' hT' hQ'))
    (fun hm' hfp' hSt' hSs' hdt' hds' hlcT' hlcS' hcohT' hcohS' htrT' htrS' hpair' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hfull.lkIsDefEq_ok hk hv hm' hfp' hSt' hSs' hdt' hds' hlcT' hlcS' hcohT' hcohS'
          htrT' htrS' hpair' fun res H1 m'' hbr1 hm1 hres =>
            hQ' res H1 m'' hbr1 hm1 fun h1 =>
              hres (by rw [h1]; decide) (by rw [h1]; decide))) hQ

theorem rank4_inferProjH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e io sn idx pe m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e (.proj sn idx pe)) (hlc : lkExprLC (.proj sn idx pe))
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ io (.proj sn idx pe))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.proj sn idx pe) r) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_infer_proj" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_proj ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlist2
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_proj) hmem ?_
  dsimp only [lkTcInferRemStepEnv]
  exact hdI.infer_proj_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hd hlc hpre
    (fun _ hm' hfp' hS' hd' hlc' hpre' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
        (hfull.cut.inferTypeCore_plain hk hv hm' hfp' hS' hd' hlc' hpre' hQ'))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (hfull.lkWhnf_ok hk hv hm' hfp' hS' hd' hT' hQ')) hQ

/-! ## 3. `Whnf` Proj/Nat & `Recursor` Proofs (`reduce_proj`, `reduce_nat`, `reduce_recursor`) -/

theorem rank3_reduceProjCoreH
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
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx proj' r' A) →
      Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_reduce_proj_core" t5 tExpOE
      (rt, tc, c, sn, idx, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_proj_core ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist2
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_proj_core) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv]
  exact hdI.reduce_proj_core_realizes (extSub_stepPrev Γext _) hv hm hfp hSc hd hsn hidx hdeqC
    htrP hprojT (fun hm' hfp' hS' hdE' hlc' hcoh' htr' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (hs.inv_mdata_le hm' hdE'))
        hmemW (hfull.whnf_ok hk hv hm' hfp' hS' hdE' hlc' hcoh' htr' hT' hQ')) hQ

theorem rank4_reduceProjH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e cr cp snN idxN innerE proj' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e (.proj snN idxN innerE)) (hlc : lkExprLC (.proj snN idxN innerE))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.proj snN idxN innerE))
    (htrE : TrExprS env lkenv lps Δ (.proj snN idxN innerE) proj')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A)
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx proj' r' A) →
      Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_reduce_proj" t3bb tExpOE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  cases htrE with
  | proj htrIn _ htrP =>
    obtain ⟨innerTyB, hInTB⟩ := trProj_inner_hasTypeCastB hmE htrP heT
    have hmem : lean__tc_reduce_proj ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist2
    have hmemWC : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
    have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
    have hmemPC : lean__tc_reduce_proj_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist2)
    have hpos := kBudget_pos M k 4 0
    rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_reduce_proj) hmem ?_
    dsimp only [lkTcCoreStepEnv, leanTcReduceProjSpec]
    ecall2 hs.ctorGet_ok H Fr Δ lps k e (.proj snN idxN innerE) 1#32 m _ hm hd
      (by simp [lkExprNumObjFields]) fun idxNat m1 hm1 _ _ _ _ _ _ _ _ _ _ _ hnat _ => ?_
    ecall2 hs.toProjIdx_ok H Fr Δ lps k idxNat idxN m1 _ hm1 (hnat rfl snN idxN innerE rfl)
      fun idx m2 hm2 hidx => ?_; dsimp only
    by_cases hinv : idx = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hinv]
      exact hQ true false 0#64 0#32 H m2 (borrowStepH_refl_2 S H) hm2 fun _ hc => by cases hc
    · rw [ite_eq_right hinv]
      have hidxEq : idx.toNat = idxN := hidx hinv
      ecall2 hs.ctorGet_ok H Fr Δ lps k e (.proj snN idxN innerE) 2#32 m2 _ hm2 hd
        (by simp [lkExprNumObjFields]) fun inner m3 hm3 hinS _ _ _ _ _ _ _ _ _ _ _ hin => ?_
      have hdIn : LiveExprIn H inner innerE := hin rfl snN idxN innerE rfl
      have hSin : S inner := hinS hfp.1 hSe
      have hafterC : ∀ H4 c c' m4, FreshOwnedH H H4 S c → invH H4 Fr Δ lps k m4 →
          denVOfHC InBound bud env oc lkenv lps v H4 Δ c c' →
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx _ c' innerTyB →
          cGet (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) e 0#32 (fun sn =>
            cCall (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) "lean__tc_reduce_proj_core"
              t5 tExpOE (rt, tc, c, sn, idx, ())
              (fun res => cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt c
                (fun m' => Q res m'))) m4 := fun H4 c c' m4 hfrC hm4 hdc hdeqC => by
        have hdE4 := liveExprIn_mono_on hfrC.1.1 hfp.1 hSe hd
        have hfp4 := liveFootprint_mono_on hfp hfrC.1.1
        ecall2 hs.ctorGet_ok H4 Fr Δ lps k e (.proj snN idxN innerE) 0#32 m4 _ hm4 hdE4
          (by simp [lkExprNumObjFields]) fun sn m5 hm5 _ _ _ _ _ _ _ _ _ _ hsn _ _ => ?_
        let S1 := HeapReach H4 (fun p => S p ∨ p = c)
        have hfpS1 : LiveFootprint H4 S1 :=
          liveFootprint_reach (hs.inv_noDangling hm5) fun p hp =>
            hp.elim (hfp4.2 p) (· ▸ denVOfHC_liveObjAtH hdc)
        have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hCIn1 : S1 c := TwoZoneReach.root (Or.inr rfl)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemPC
          (rank3_reduceProjCoreH hs hdI hfull hk hv hm5 hfpS1 hCIn1 hdc
            (hsn rfl snN idxN innerE rfl) hidxEq hdeqC htrP heT
            fun ok hv' r err H6 m6 hbr6 hm6 hr => ?_)
        cases ok
        · have hfrC6 := freshOwnedH_comp_borrow hfp hSsub1 hCIn1 (hs.inv_wf hm6)
            (hs.inv_noDangling hm6) hfrC hbr6
          ecall2 hs.dec_drop_ok H6 S Fr Δ lps k c m6 _ hm6 (liveFootprint_mono_on hfp hfrC6.1.1)
            hfrC6.2.1 fun _ H7 m7 hst7 hm7 =>
              hQ false hv' r err H7 m7
                (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                  (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrC6 hst7) hm7 fun hc => by cases hc
        · cases hv'
          · have hfrC6 := freshOwnedH_comp_borrow hfp hSsub1 hCIn1 (hs.inv_wf hm6)
              (hs.inv_noDangling hm6) hfrC hbr6
            ecall2 hs.dec_drop_ok H6 S Fr Δ lps k c m6 _ hm6 (liveFootprint_mono_on hfp hfrC6.1.1)
              hfrC6.2.1 fun _ H7 m7 hst7 hm7 =>
                hQ true false r err H7 m7
                  (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                    (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrC6 hst7) hm7 fun _ hc => by cases hc
          · obtain ⟨hfrR, r', hdr', hdeqR⟩ := hr rfl rfl
            have hbr06 := borrowStepH_trans hfrC.1 (borrowStepH_anti hSsub1 hbr6)
            have hfp6 := liveFootprint_mono_on hfp hbr06.1
            let S2 := HeapReach H6 (fun p => S p ∨ p = r)
            have hfpS2 : LiveFootprint H6 S2 :=
              liveFootprint_reach (hs.inv_noDangling hm6) fun p hp =>
                hp.elim (hfp6.2 p) (· ▸ denVOfHC_liveObjAtH hdr')
            have hSafeCR : LkHandlesSafe H6 S [c, r] :=
              hfrR.2.2 S [c] [] hfp4 hSsub1 (fun _ hx => by simp at hx; subst hx; exact hCIn1)
                (lkHandlesSafe_singleton_of_fresh hfp hfrC)
            have hDropC : LkDecDropSafe H6 S2 c := by
              have h0 := (hSafeCR H6 (hs.inv_wf hm6) (hs.inv_noDangling hm6) (LkHeapExt.refl H6)).1
              have hEq : (fun p => S p ∨ ∃ x ∈ [r], p = x) = (fun p => S p ∨ p = r) := by
                funext p; simp
              rwa [hEq] at h0
            ecall2 hs.dec_drop_ok H6 S2 Fr Δ lps k c m6 _ hm6 hfpS2 hDropC
              fun _ H7 m7 hst7 hm7 => ?_
            have hfrR7 := freshOwnedH_drop_keep_other hfp (hs.inv_wf hm6) (hs.inv_noDangling hm6)
              (hs.inv_wf hm7) (hs.inv_noDangling hm7) hfrC hfrR hst7
            exact hQ true true r err H7 m7 hfrR7.1 hm7 fun _ _ =>
              ⟨hfrR7, r', denVOfHC_mono_on hst7.1 hfpS2.1 (TwoZoneReach.root (Or.inr rfl)) hdr',
               hdeqR⟩
      cases cp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (hs.inv_mdata_le hm3 hdIn)) hmemW
          (hfull.whnf_ok hk hv hm3 hfp hSin hdIn hlc hcoh.2 htrIn hInTB
            fun ok w err H4 m4 hbr4 hm4 hw => ?_); dsimp only
        cases ok
        · simp only [↓reduceIte]
          ecall2 hs.dec_scalar_ok H4 Fr Δ lps k m4 _ hm4 fun _ m5 hm5 =>
            hQ false false 0#64 err H4 m5 hbr4 hm5 fun hc => by cases hc
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hfrW, w', hdw, hdeqW⟩ := hw rfl
          ecall2 hs.dec_scalar_ok H4 Fr Δ lps k m4 _ hm4 fun _ m5 hm5 => by
            ecall2 hs.dec_scalar_ok H4 Fr Δ lps k m5 _ hm5 fun _ m6 hm6 =>
              hafterC H4 w w' m6 hfrW hm6 hdw hdeqW
      · simp only [↓reduceIte]
        refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemWC
          (hfull.whnfCore_ok hk hv hm3 hfp hSin ⟨innerE, hdIn, hlc, hcoh.2, htrIn⟩ hInTB
            fun ok wc err H4 m4 hbr4 hm4 hwc => ?_); dsimp only
        cases ok
        · simp only [↓reduceIte]
          ecall2 hs.dec_scalar_ok H4 Fr Δ lps k m4 _ hm4 fun _ m5 hm5 =>
            hQ false false 0#64 err H4 m5 hbr4 hm5 fun hc => by cases hc
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hfrWc, _, _, _, wc', hdwc, hdeqWc⟩ := hwc rfl
          ecall2 hs.dec_scalar_ok H4 Fr Δ lps k m4 _ hm4 fun _ m5 hm5 => by
            ecall2 hs.dec_scalar_ok H4 Fr Δ lps k m5 _ hm5 fun _ m6 hm6 =>
              hafterC H4 wc wc' m6 hfrWc hm6 hdwc hdeqWc

theorem rank3_reduceBinNatOpH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps op e cs fnm a1E a2E e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hmatch : LkNatBinOpMatch op fnm)
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hlc : lkExprLC (.app (.app (.const fnm []) a1E) a2E))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E))
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_reduce_bin_nat_op" tBinNat tExpOE
      (rt, tc, op, e, cs, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_bin_nat_op ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist2
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_bin_nat_op) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv]
  exact hdI.reduce_bin_nat_op_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hmatch hd hlc hcoh
    htr heT (fun hm' hfp' hS' hdE' hlc' hcoh' htr' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (hs.inv_mdata_le hm' hdE'))
        hmemW (hfull.whnf_ok hk hv hm' hfp' hS' hdE' hlc' hcoh' htr' hT' hQ')) hQ

theorem rank3_reducePowH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e fnm a1E a2E e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hpow : fnm = lkStrName2 "Nat" "pow")
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hlc : lkExprLC (.app (.app (.const fnm []) a1E) a2E))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E))
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_reduce_pow" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_pow ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist2
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_pow) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv]
  exact hdI.reduce_pow_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hpow hd hlc hcoh htr heT
    (fun hm' hfp' hS' hdE' hlc' hcoh' htr' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (hs.inv_mdata_le hm' hdE'))
        hmemW (hfull.whnf_ok hk hv hm' hfp' hS' hdE' hlc' hcoh' htr' hT' hQ')) hQ

theorem rank3_reduceShiftLeftH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e fnm a1E a2E e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hshl : fnm = lkStrName2 "Nat" "shiftLeft")
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hlc : lkExprLC (.app (.app (.const fnm []) a1E) a2E))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E))
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_reduce_shiftLeft" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_shiftLeft ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist2
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_shiftLeft) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv]
  exact hdI.reduce_shiftLeft_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hshl hd hlc hcoh htr
    heT (fun hm' hfp' hS' hdE' hlc' hcoh' htr' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (hs.inv_mdata_le hm' hdE'))
        hmemW (hfull.whnf_ok hk hv hm' hfp' hS' hdE' hlc' hcoh' htr' hT' hQ')) hQ

theorem rank3_reduceBinNatPredH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps op e fnm a1E a2E e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hmatch : LkNatPredMatch op fnm)
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hlc : lkExprLC (.app (.app (.const fnm []) a1E) a2E))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.app (.app (.const fnm []) a1E) a2E))
    (htr : TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_reduce_bin_nat_pred" tBinPred tExpOE
      (rt, tc, op, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_bin_nat_pred ∈ lkTcWhnfRemFns := by
    dsimp only [lkTcWhnfRemFns]; mlist2
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_bin_nat_pred) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv]
  exact hdI.reduce_bin_nat_pred_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hmatch hd hlc hcoh
    htr heT (fun hm' hfp' hS' hdE' hlc' hcoh' htr' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (hs.inv_mdata_le hm' hdE'))
        hmemW (hfull.whnf_ok hk hv hm' hfp' hS' hdE' hlc' hcoh' htr' hT' hQ')) hQ

theorem rank4_reduceNatH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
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
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_reduce_nat" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlist2
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemBin : lean__tc_reduce_bin_nat_op ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist2)
  have hmemPow : lean__tc_reduce_pow ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist2)
  have hmemShl : lean__tc_reduce_shiftLeft ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist2)
  have hmemPrd : lean__tc_reduce_bin_nat_pred ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist2)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_reduce_nat) hmem ?_
  dsimp only [lkTcWhnfRemStepEnv]
  exact hdI.reduce_nat_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hd heT
    (fun hm' hfp' hS' hdE' hlc' hcoh' htr' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (hs.inv_mdata_le hm' hdE'))
        hmemW (hfull.whnf_ok hk hv hm' hfp' hS' hdE' hlc' hcoh' htr' hT' hQ'))
    (fun hm' hfp' hS' hm'op hd' hlc' hcoh' htr' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemBin
        (rank3_reduceBinNatOpH hs hdI hfull hk hv hm' hfp' hS' hm'op hd' hlc' hcoh' htr' hT' hQ'))
    (fun hm' hfp' hS' hp' hd' hlc' hcoh' htr' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemPow
        (rank3_reducePowH hs hdI hfull hk hv hm' hfp' hS' hp' hd' hlc' hcoh' htr' hT' hQ'))
    (fun hm' hfp' hS' hs' hd' hlc' hcoh' htr' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemShl
        (rank3_reduceShiftLeftH hs hdI hfull hk hv hm' hfp' hS' hs' hd' hlc' hcoh' htr' hT' hQ'))
    (fun hm' hfp' hS' hm'pr hd' hlc' hcoh' htr' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemPrd
        (rank3_reduceBinNatPredH hs hdI hfull hk hv hm' hfp' hS' hm'pr hd' hlc' hcoh' htr' hT' hQ'))
    hQ

theorem rank4_quotRecH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A) (hq : lkenv.quotInit = true)
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_quot_reduce_rec" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_quot_reduce_rec ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist2
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_quot_reduce_rec) hmem ?_
  dsimp only [lkTcCoreStepEnv]
  exact hdI.quot_rec_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hd heT hq
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (hfull.lkWhnf_ok hk hv hm' hfp' hS' hd' hT' hQ')) hQ

theorem rank1_mkNullaryCnstrH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps iv ty np ty' w m Q} (_hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSty : S ty)
    (hK : IsKTargetInEnv env lkenv H iv np) (hHd : HeadIsIndValH H ty iv)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ ty ty') (hBw : InBound (w.eval v))
    (htyT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w))
    (hQ : ∀ ok hv nc err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S nc ∧
        ∃ ncE nc' T,
          LiveExprIn H' nc ncE ∧ lkExprLC ncE ∧
          TrExprCohSub InBound bud env oc lkenv lps v Δ ncE ∧
          TrExprS env lkenv lps Δ ncE nc' ∧
          (∀ uE, lkStripMData ncE ≠ .sort uE) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx nc' T ∧
          (∀ e' w', HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' →
            InBound (w'.eval v) →
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' T (.sort w') →
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' nc' ty')) →
      Q (ok, hv, nc, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_mk_nullary_cnstr" t5 tExpOE
      (rt, tc, iv, ty, np, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_mk_nullary_cnstr ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist2
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_mk_nullary_cnstr) hmem ?_
  dsimp only [lkTcCoreStepEnv]
  exact hdI.mk_nullary_cnstr_realizes (extSub_stepPrev Γext _) hv hm hfp hSiv hSty hK hHd
    hd hBw htyT hQ

theorem rank1_expandEtaStructH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    {H S Fr k Δ lps iv eType e eTy' e' A m Q} (_hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSty : S eType) (hSe : S e)
    (hEta : IsEtaStructInEnv env lkenv H iv) (hHd : HeadIsIndValH H eType iv)
    (hdTy : denVOfHC InBound bud env oc lkenv lps v H Δ eType eTy')
    (hdE : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' eTy')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_expand_eta_struct" t5 tExpE
      (rt, tc, iv, eType, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_expand_eta_struct ∈ lkTcRecursorRemFns := by
    dsimp only [lkTcRecursorRemFns]; mlist2
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_recRem_intro (fn := lean__tc_expand_eta_struct) hmem ?_
  dsimp only [lkTcRecursorRemStepEnv]
  exact hdI.expand_eta_struct_realizes (extSub_stepPrev Γext _) hv hm hfp hSiv hSty hSe hEta hHd
    hdTy hdE heTy heT hQ

theorem rank4_toCnstrWhenKH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps iv np e flags e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSe : S e)
    (hK : IsKTargetInEnv env lkenv H iv np)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_to_cnstr_when_K" recT5i tExpE
      (rt, tc, iv, np, e, flags, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_to_cnstr_when_K ∈ lkTcRecursorRemFns := by
    dsimp only [lkTcRecursorRemFns]; mlist2
  have hmemN : lean__tc_mk_nullary_cnstr ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemWC : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemD : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_recRem_intro (fn := lean__tc_to_cnstr_when_K) hmem ?_
  dsimp only [lkTcRecursorRemStepEnv]
  exact hdI.to_cnstr_when_K_realizes (extSub_stepPrev Γext _) hv hm hfp hSiv hSe hK hd heT
    (fun hm' hfp' hSiv' hSty' hK' hHd' hd' hBw' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemN
        (rank1_mkNullaryCnstrH hdI hk hv hm' hfp' hSiv' hSty' hK' hHd' hd' hBw' hT' hQ'))
    (fun hm' hfp' hS' hd' hlc' hpre' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (hfull.lkInfer_ok hk hv hm' hfp' hS' hd' hlc' hpre' hQ'))
    (fun hm' hfp' hS' hd' hst' huL' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (rank2_lkInfer_sort_ltH hs hfull.cut hk hm' hfp' hS' hd' hst' huL'
          fun r H1 m'' hbr1 hm1 h =>
            hQ' r H1 m'' hbr1 hm1 fun hr0 => let ⟨hfr, _, _, _, hdr⟩ := h hr0; ⟨hfr, hdr⟩))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (hfull.lkWhnf_ok hk hv hm' hfp' hS' hd' hT' hQ'))
    (fun hm' hfp' hS' hd' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (rank3_lkWhnf_sortH hs hfull.whnf_sort_ok hk hm' hfp' hS' hd' hQ'))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemWC
        (hfull.lkWhnfCore_ok hk hv hm' hfp' hS' hd' hT' hQ'))
    (fun hm' hfp' hS' hd' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemWC
        (rank2_lkWhnfCore_sortH hs hm' hfp' hS' hd' hQ'))
    (fun hm' hfp' hSt' hSs' hdt' hds' hlcT' hlcS' hcohT' hcohS' htrT' htrS' hpair' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemD
        (hfull.lkIsDefEq_ok hk hv hm' hfp' hSt' hSs' hdt' hds' hlcT' hlcS' hcohT' hcohS'
          htrT' htrS' hpair' hQ')) hQ

theorem rank4_toCnstrWhenStructureH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps iv e flags e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSiv : S iv) (hSe : S e)
    (hIv : IsIndValInEnv lkenv H iv)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_to_cnstr_when_structure" recT4i tExpE
      (rt, tc, iv, e, flags, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_to_cnstr_when_structure ∈ lkTcRecursorRemFns := by
    dsimp only [lkTcRecursorRemFns]; mlist2
  have hmemE : lean__tc_expand_eta_struct ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlist2)
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemWC : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_recRem_intro (fn := lean__tc_to_cnstr_when_structure) hmem ?_
  dsimp only [lkTcRecursorRemStepEnv]
  exact hdI.to_cnstr_when_structure_realizes (extSub_stepPrev Γext _) hv hm hfp hSiv hSe hIv hd heT
    (fun hm' hfp' hSiv' hSty' hSx' hEta' hHd' hdTy' hdE' hTy' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemE
        (rank1_expandEtaStructH hdI hk hv hm' hfp' hSiv' hSty' hSx' hEta' hHd'
          hdTy' hdE' hTy' hT' hQ'))
    (fun hm' hfp' hS' hd' hlc' hpre' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (hfull.lkInfer_ok hk hv hm' hfp' hS' hd' hlc' hpre' hQ'))
    (fun hm' hfp' hS' hd' hst' huL' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (rank2_lkInfer_sort_ltH hs hfull.cut hk hm' hfp' hS' hd' hst' huL'
          fun r H1 m'' hbr1 hm1 h =>
            hQ' r H1 m'' hbr1 hm1 fun hr0 => let ⟨hfr, _, _, _, hdr⟩ := h hr0; ⟨hfr, hdr⟩))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (hfull.lkWhnf_ok hk hv hm' hfp' hS' hd' hT' hQ'))
    (fun hm' hfp' hS' hd' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (rank3_lkWhnf_sortH hs hfull.whnf_sort_ok hk hm' hfp' hS' hd' hQ'))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemWC
        (hfull.lkWhnfCore_ok hk hv hm' hfp' hS' hd' hT' hQ'))
    (fun hm' hfp' hS' hd' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemWC
        (rank2_lkWhnfCore_sortH hs hm' hfp' hS' hd' hQ')) hQ

theorem rank7_inductRecH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e cr cp e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_inductive_reduce_rec" t3bb tExpOE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_inductive_reduce_rec ∈ lkTcRecursorRemFns := by
    dsimp only [lkTcRecursorRemFns]; mlist2
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemP : lk_tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemWC : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemK : lean__tc_to_cnstr_when_K ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlist2)
  have hmemS : lean__tc_to_cnstr_when_structure ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlist2)
  have hpos := kBudget_pos M k 7 0
  rw [show kBudget M k 7 0 = (kBudget M k 7 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_recRem_intro (fn := lean__tc_inductive_reduce_rec) hmem ?_
  dsimp only [lkTcRecursorRemStepEnv]
  exact hdI.induct_rec_realizes (extSub_stepPrev Γext _) hv hm hfp hSe hd heT
    (fun hm' hfp' hS' hd' hlc' hpre' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (hfull.lkInfer_ok hk hv hm' hfp' hS' hd' hlc' hpre' hQ'))
    (fun hm' hfp' hS' hd' hlc' hpre' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemP
        (hfull.lkIsProp_ok hk hv hm' hfp' hS' hd' hlc' hpre' hQ'))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
        (hfull.lkWhnf_ok hk hv hm' hfp' hS' hd' hT' hQ'))
    (fun hm' hfp' hS' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemWC
        (hfull.lkWhnfCore_ok hk hv hm' hfp' hS' hd' hT' hQ'))
    (fun hm' hfp' hSiv' hSx' hK' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemK
        (rank4_toCnstrWhenKH hs hdI hfull hk hv hm' hfp' hSiv' hSx' hK' hd' hT' hQ'))
    (fun hm' hfp' hSiv' hSx' hIv' hd' hT' hQ' =>
      lkTcFullStepPrev_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemS
        (rank4_toCnstrWhenStructureH hs hdI hfull hk hv hm' hfp' hSiv' hSx' hIv' hd' hT' hQ')) hQ

theorem rank8_lkInductiveReduceRecH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e cr cp e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 8 0) "lk_tc_inductive_reduce_rec" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_inductive_reduce_rec ∈ lkTcRecursorRemFns := by
    dsimp only [lkTcRecursorRemFns]; mlist2
  have hmemL : lean__tc_inductive_reduce_rec ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlist2)
  have hpos := kBudget_pos M k 8 0
  rw [show kBudget M k 8 0 = (kBudget M k 8 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_recRem_intro (fn := lk_tc_inductive_reduce_rec) hmem ?_
  dsimp only [lkTcRecursorRemStepEnv, lkTcInductiveReduceRecSpec]
  exact fullWrapExpOEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M))
    lean__tc_inductive_reduce_rec hmemL _ rfl hm hfp hQ
    (rank7_inductRecH hs hdI hfull hk hv hm hfp hSe hd heT
      fun _ _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)

theorem rank8_reduceRecursorH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e cr cp e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 8 0) "lean__tc_reduce_recursor" t3bb tExpOE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_recursor ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist2
  have hmemQ : lean__tc_quot_reduce_rec ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hmemI : lean__tc_inductive_reduce_rec ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlist2)
  have hpos := kBudget_pos M k 8 0
  rw [show kBudget M k 8 0 = (kBudget M k 8 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_reduce_recursor) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcReduceRecursorSpec]
  obtain ⟨⟨R1, h1⟩, _, _, envP, R4, h4, _⟩ := hs.inv_ptrs H Fr Δ lps k m hm
  have hind : ∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      cCall (lkTcFullStepPrev Γext (kBudget M k 8 0 - 1))
        "lean__tc_inductive_reduce_rec" t3bb tExpOE (rt, tc, e, cr, cp, ()) Q m' :=
    fun H' m' hbr' hm' =>
      cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemI
        (rank7_inductRecH hs hdI hfull hk hv hm' (liveFootprint_mono_on hfp hbr'.1) hSe
          (denVOfHC_mono_on hbr'.1 hfp.1 hSe hd) heT fun ok hv' r err H2 m2 hbr2 hm2 hr =>
            hQ ok hv' r err H2 m2 (borrowStepH_trans hbr' hbr2) hm2 fun hok hhv =>
              let ⟨hfr2, r', hdr', hdeq'⟩ := hr hok hhv
              ⟨freshOwnedH_borrow_pre hbr' hfr2, r', hdr', hdeq'⟩)
  refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
  by_cases henv : envP ≠ 0#64
  · rw [ite_eq_left henv]
    ecall2 hs.isQuotInit_ok H Fr Δ lps k envP m _ hm ⟨R4, h4⟩ fun qi m1 hm1 hqi => ?_; dsimp only
    by_cases hq : qi ≠ 0#32
    · rw [ite_eq_left hq]
      refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemQ
        (rank4_quotRecH hdI hfull hk hv hm1 hfp hSe hd heT (hqi hq)
          fun ok hv' qr err H2 m2 hbr2 hm2 hqr => ?_); dsimp only
      cases ok
      · simp only [↓reduceIte]; exact hQ false false 0#64 err H2 m2 hbr2 hm2 fun hc => by cases hc
      · simp only [Bool.true_eq_false, ↓reduceIte]; cases hv'
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hind H2 m2 hbr2 hm2
        · simp only [↓reduceIte]
          exact hQ true true qr 0#32 H2 m2 hbr2 hm2 fun _ _ => hqr rfl rfl
    · rw [ite_eq_right hq]; exact hind H m1 (borrowStepH_refl_2 S H) hm1
  · rw [ite_eq_right henv]; exact hind H m (borrowStepH_refl_2 S H) hm

theorem rank9_lkReduceRecursorH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hfull : TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e cr cp e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 9 0) "lk_tc_reduce_recursor" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_reduce_recursor ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist2
  have hmemL : lean__tc_reduce_recursor ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist2)
  have hpos := kBudget_pos M k 9 0
  rw [show kBudget M k 9 0 = (kBudget M k 9 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_reduce_recursor) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcReduceRecursorSpec]
  exact fullWrapExpOEH hs (kBudget_sub1_rank (by omega) (Nat.zero_le M))
    lean__tc_reduce_recursor hmemL _ rfl hm hfp hQ
    (rank8_reduceRecursorH hs hdI hfull hk hv hm hfp hSe hd heT
      fun _ _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 TcCalleeInferCoreH
#assert_std3 TcCalleeEnsureSortH
#assert_std3 TcCalleeEnsurePiH
#assert_std3 TcCalleeWhnfH
#assert_std3 TcCalleeLkWhnfH
#assert_std3 TcCalleeLkWhnfCoreH
#assert_std3 TcCalleeLkInferH
#assert_std3 TcCalleeLkIsDefEqH
#assert_std3 TcCalleeLkInferSortH
#assert_std3 TcCalleeLkWhnfSortH
#assert_std3 TcCalleeLkWhnfCoreSortH
#assert_std3 TcCalleeLkIsDefEqTriH
#assert_std3 TcCalleeLkIsPropH
#assert_std3 TcLowerDeepInvH
#assert_std3 rank1_inferFvarH
#assert_std3 rank1_inferConstantH
#assert_std3 rank5_inferLambdaH
#assert_std3 rank5_inferPiH
#assert_std3 rank5_inferAppH
#assert_std3 rank5_inferLetH
#assert_std3 rank4_inferProjH
#assert_std3 rank3_reduceProjCoreH
#assert_std3 rank4_reduceProjH
#assert_std3 rank3_reduceBinNatOpH
#assert_std3 rank3_reducePowH
#assert_std3 rank3_reduceShiftLeftH
#assert_std3 rank3_reduceBinNatPredH
#assert_std3 rank4_reduceNatH
#assert_std3 rank4_quotRecH
#assert_std3 rank1_mkNullaryCnstrH
#assert_std3 rank1_expandEtaStructH
#assert_std3 rank4_toCnstrWhenKH
#assert_std3 rank4_toCnstrWhenStructureH
#assert_std3 rank7_inductRecH
#assert_std3 rank8_lkInductiveReduceRecH
#assert_std3 rank8_reduceRecursorH
#assert_std3 rank9_lkReduceRecursorH

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
