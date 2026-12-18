/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C Heap+Frame & 19-Rule `IsDefEqCastB` Mutual-Induction Engine — Part 1
(`SingleFile/UnivTcFullCicCic`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-C lift of
`TypeChecker/EngineWpFullCic.lean` targeting the REAL `102`-fn cyclic `lkTcFullRecMod`:

1. **Heap + Frame Lower-Layer Contract (`TcLowerCicInvH`):**
   - Indexed by live heap `H : LkHeapMap` and polymorphic caller frame `Fr : Frame`
     (`invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop`), matching
     `SF-2a1`'s `lkUnivTcZoneInv` and `SF-2d`'s `BorrowStepH` / `FreshOwnedH` / `LkDecStep`!
   - Pinned `(rt, pool, st, tc)` and liveness-guarded externs (closing `SF-2a1`'s
     `tcLowerCicInv_raw_tag_ok_unmapped_obstruction`, `inv_lparams` `Δ = .empty ∨ lpsNew = lpsOld`
     guard, and freeing `lk_dec` / OOM-freeing `ConsumingStep1H` on `lk_level_mk_succ` &
     `lk_expr_mk_sort`!).
   - Runtime `lkExprLC` discharge via `hasLooseBvars_ok` (`lkDataLooseBVarRange eE.data = 0`),
     zero `CtxWF` requirement (`TcCastMeta` / `TcEnvMetaCastB`).
2. **Heap+Frame CPS & C-ABI Wrapper Combinators (`full*H`)**:
   - `fullFailH`, `fullErrCodeH`, `fullEnsureErrH`, `fullAdoptExprH`, `fullAdoptTcResH`,
     `fullAdoptTcOptResH`, `fullDec1NH`, `fullDropHandleH`, `fullRecDepthExitH`, and
     `fullWrapExp{E,OE,B,U}H`.
3. **Mutual-Induction Interfaces (`TcFuelCutAtH`, `TcFullCicAtH`) & Rank 1–8 Core Proofs**:
   - All core Rank `1..8` proofs (`rank1_{whnfCore,infer,check,isDefEq,isDefEqOffset,inferLit}H`,
     `rank2_{whnfFvar,whnf}H`, `rank3_{lkWhnf,ensureSortCore,ensurePiCore,tryUnfoldProjApp}H`,
     `rank4_{tryStrLitExp,ensureSort,ensureType}H`, `rank5_isPropH`,
     `rank7_isDefEqProofIrrelH`, `rank8_isDefEqUnitLikeH`) plus `.sort` fast-path companions so
     `Sort 6 : Sort 7 : Sort 8` (`u + 2 ≤ 8` in `TcInferPostCastB`) and top-boundary
     `Sort 7`/`Sort 8` in `is_prop`/`is_def_eq`/`ensure_sort` work cleanly!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullCicCic leaked arch imports: {arch.toList}"

private theorem ext_mem_by_anyH1 (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩
  rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
  exact he

private theorem cCall_extH1 {Γext : Env} {k : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext k) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_by_anyH1 _ hex) h

local macro "ecall1" h:term : tactic =>
  `(tactic| (refine cCall_extH1 ($h) (by decide)))

local macro "mlist1" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem borrowStepH_refl_c (S : BitVec 64 → Prop) (H : LkHeapMap) : BorrowStepH S H H :=
  ⟨LkHeapLeOn.refl S H, fun _ _ _ _ _ h => h⟩

private theorem heapReach_idem_sub_c {H : LkHeapMap} {S0 S : BitVec 64 → Prop}
    (hcl : HeapClosed H S) (hsub : ∀ p, S0 p → S p) {q : BitVec 64}
    (hq : HeapReach H S0 q) : S q := by
  induction hq with
  | root h0 => exact hsub _ h0
  | step _ hch ih => exact hcl _ _ ih hch

private theorem lkDecStep_anti_base_c {S1 S2 : BitVec 64 → Prop} {o : BitVec 64} {H H' : LkHeapMap}
    (hsub : ∀ p, S1 p → S2 p) (h : LkDecStep S2 o H H') : LkDecStep S1 o H H' :=
  ⟨LkHeapLeOn.anti hsub h.1, h.2⟩

public section

/-! ## 1. Wave-C Heap+Frame Lower-Layer Contract (`TcLowerCicInvH`) -/

/-- Wave-C heap-indexed, frame-polymorphic, 19-rule `IsDefEqCastB` lower-layer contract over the
real externs of `lkTcFullRecMod`. -/
structure TcLowerCicInvH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (M : Nat) (Γext : Env) : Prop where
  -- Heap & structural invariants (13 fields)
  inv_mono : ∀ {H Fr Δ lps k1 k2 m}, k1 ≤ k2 → invH H Fr Δ lps k1 m → invH H Fr Δ lps k2 m
  inv_wf : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m → LkHeapWf H
  inv_noDangling : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m → LkHeapNoDanglingH H
  inv_mdata_le : ∀ {H Fr Δ lps k m p eE}, invH H Fr Δ lps k m →
    LiveExprIn H p eE → lkMDataDepth eE ≤ M
  inv_ptrs : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    (∃ R1, (cell64 tc st ⋆ R1) m) ∧ (∃ R2, (cell64 st rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (st + 8#64) pool ⋆ R3) m) ∧
    (∃ envP R4, (cell64 (st + 16#64) envP ⋆ R4) m ∧ envP ≠ 0#64)
  inv_err : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ err R, (cell (t := i32) (tc + 72#64) err ⋆ R) m
  inv_hooks : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ hooks R, (cell64 (tc + 104#64) hooks ⋆ R) m
  inv_eager : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ er R, (cell (t := i32) (tc + 36#64) er ⋆ R) m ∧
      ∀ v m', (cell (t := i32) (tc + 36#64) v ⋆ R) m' → invH H Fr Δ lps k m'
  inv_lparams : ∀ H Fr Δ lpsOld lpsNew lp k m, invH H Fr Δ lpsOld k m →
    LiveLpsIn H lp lpsNew → (Δ = .empty ∨ lpsNew = lpsOld) →
    ∃ prevLp R, (cell64 (tc + 40#64) prevLp ⋆ R) m ∧ LkLiveObjAtH H prevLp ∧
      (∀ m1, (cell64 (tc + 40#64) lp ⋆ R) m1 → invH H Fr Δ lpsNew k m1) ∧
      (∀ H' S' k' m2, LiveFootprint H S' → S' prevLp → LkHeapLeOn S' H H' →
        invH H' Fr Δ lpsNew k' m2 →
        ∃ curLp R2, (cell64 (tc + 40#64) curLp ⋆ R2) m2 ∧
          ∀ m3, (cell64 (tc + 40#64) prevLp ⋆ R2) m3 → invH H' Fr Δ lpsOld k' m3)
  inv_fuel : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ fl R, (cell64 (tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (tc + 64#64) (fl - 1#64) ⋆ R) m' →
        invH H Fr Δ lps (fl.toNat - 1) m')
  inv_rec : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ rd maxRd fl R,
      (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆ cell64 (tc + 64#64) fl ⋆ R) m ∧
      fl.toNat ≤ k ∧
      (rd.ult maxRd = true → fl ≠ 0#64 →
        ∀ m1, (cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆
               cell64 (tc + 64#64) (fl - 1#64) ⋆ R) m1 → invH H Fr Δ lps (fl.toNat - 1) m1)
  inv_rec_exit : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ rd R, (cell64 (tc + 48#64) rd ⋆ R) m ∧
      ∀ m', (cell64 (tc + 48#64) (rd - 1#64) ⋆ R) m' → invH H Fr Δ lps k m'
  inv_lctx_save : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ sh sn R, (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R) m ∧
      LkLiveObjAtH H sh ∧
      (∀ H' S' k' m', LiveFootprint H S' → S' sh → LkHeapLeOn S' H H' →
        invH H' Fr Δ lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H S' → S' sh → LkHeapLeOn S' H H' →
        invH H' Fr Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          (LkLctxScopeExtH H' S' sh cur →
            ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
              invH H' Fr Δ lps k' m''))
  -- Heap- & liveness-guarded Runtime/Core/State externs
  inc_ok : ∀ H S Fr Δ lps k o m (Q : Post []), invH H Fr Δ lps k m →
    LiveFootprint H S → LkLiveObjAtH H o →
    (∀ H' m', BorrowStepH S H H' → FreshOwnedH H H' S o → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_scalar_ok : ∀ H Fr Δ lps k m (Q : Post [i32]), invH H Fr Δ lps k m →
    (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, 1#64, ()) m Q (fun _ _ _ _ => False)
  dec_drop_ok : ∀ H S Fr Δ lps k o m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LkDecDropSafe H S o →
    (∀ r H' m', LkDecStep S o H H' → invH H' Fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ H S Fr Δ lps k c e1 e2 nm m (Q : Post []), invH H Fr Δ lps k m →
    LiveFootprint H S →
    LkLiveObjAtH H e1 → LkLiveObjAtH H e2 → LkLiveObjAtH H nm →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  syncEnv_ok : ∀ H Fr Δ lps k m (Q : Post []), invH H Fr Δ lps k m →
    (∀ m', invH H Fr Δ lps k m' → Q () m') →
    Γext "lk_tc_sync_env" t1 [] (tc, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ r m', invH H Fr Δ lps k m' →
      (r = 0#32 → lkDataLooseBVarRange eE.data = 0) → Q (r, ()) m') →
    Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  hasFvar_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_expr_has_fvar" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  mapInsert_ok : ∀ H S Fr Δ lps k mp kE kEE val valE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H kE kEE → LiveExprIn H val valE →
    ((mp = st + 40#64 ∧ okV lps ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H Δ kEE val) ∨
     (mp = st + 64#64 ∧
        ((okV lps ∧ TcInferPostCastB InBound bud env oc lkenv lps v H Δ kEE val) ∨
         ∃ uE u', lkStripMData kEE = .sort uE ∧ lkLevelToVLevel lps uE = some u' ∧
           LiveExprIn H val (.sort (.succ uE)))) ∨
     ((mp = st + 88#64 ∨ mp = st + 112#64) ∧ okV lps ∧
        ∃ e' r' A,
          denVOfHC InBound bud env oc lkenv lps v H Δ kE e' ∧
          denVOfHC InBound bud env oc lkenv lps v H Δ val r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q r m') →
    Γext "lk_expr_map_insert" t5 [i32] (rt, pool, mp, kE, val, ()) m Q (fun _ _ _ _ => False)
  psetInsert_ok : ∀ H S Fr Δ lps k ps a aE b bE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE →
    ((ps = st + 160#64 ∧ okV lps ∧
        ∃ a' b' A,
          denVOfHC InBound bud env oc lkenv lps v H Δ a a' ∧
          denVOfHC InBound bud env oc lkenv lps v H Δ b b' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) ∨
     ps = st + 184#64) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q r m') →
    Γext "lk_expr_pset_insert" t5 [i32] (rt, pool, ps, a, b, ()) m Q (fun _ _ _ _ => False)
  isLetFvar_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_lctx_is_let_fvar" t2 [i32] (tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  isEagerReduce_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_tc_is_eager_reduce" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isQuotInit_ok : ∀ H Fr Δ lps k envP m (Q : Post [i32]), invH H Fr Δ lps k m →
    (∃ R4, (cell64 (st + 16#64) envP ⋆ R4) m) →
    (∀ qi m', invH H Fr Δ lps k m' → (qi ≠ 0#32 → lkenv.quotInit = true) → Q (qi, ()) m') →
    Γext "lk_env_is_quot_init" t1 [i32] (envP, ()) m Q (fun _ _ _ _ => False)
  toProjIdx_ok : ∀ H Fr Δ lps k idxNat n m (Q : Post t1), invH H Fr Δ lps k m →
    LiveNatIn H idxNat n →
    (∀ idx m', invH H Fr Δ lps k m' →
      (idx ≠ 0xFFFFFFFFFFFFFFFF#64 → idx.toNat = n) → Q (idx, ()) m') →
    Γext "lk_tc_to_proj_idx" t1 t1 (idxNat, ()) m Q (fun _ _ _ _ => False)
  natSizeInBytes_ok : ∀ H Fr Δ lps k n nV m (Q : Post t1), invH H Fr Δ lps k m →
    LiveNatIn H n nV →
    (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_nat_size_in_bytes" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  checkNatSize_ok : ∀ H Fr Δ lps k nb m (Q : Post [i32]), invH H Fr Δ lps k m →
    (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_tc_check_nat_size" t2 [i32] (tc, nb, ()) m Q (fun _ _ _ _ => False)
  isStrOfList_ok : ∀ H Fr Δ lps k s sE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H s sE →
    (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_is_str_oflist_app" t1 [i32] (s, ()) m Q (fun _ _ _ _ => False)
  getAppFn_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ r m', invH H Fr Δ lps k m' →
      (∃ fE, LiveExprIn H r fE ∧ (∀ uE, eE = .sort uE → fE = .sort uE)) → Q (r, ()) m') →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  -- Semantic Core/Env/LocalCtx/State realization externs
  tag_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ t m', invH H Fr Δ lps k m' →
      (t = 3#32 → ∃ uE, eE = .sort uE) →
      (t = 10#32 → ∃ md ch, eE = .mdata md ch) →
      (t = 6#32 → ∃ nm dom b bi, eE = .lam nm dom b bi) →
      (t = 7#32 → ∃ nm dom b bi, eE = .forallE nm dom b bi) →
      (t = 8#32 → ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      (t = 5#32 → ∃ f a, eE = .app f a) →
      (t = 11#32 → ∃ sn idx pe, eE = .proj sn idx pe) →
      (t = 4#32 → ∃ nm us, eE = .const nm us) →
      (t = 1#32 → ∃ id, eE = .fvar id) →
      (t = 9#32 → ∃ l, eE = .lit l) →
      ((t = 0#32 ∨ t = 3#32 ∨ t = 2#32 ∨ t = 7#32 ∨ t = 4#32 ∨ t = 6#32 ∨
        t = 9#32 ∨ t = 10#32 ∨ t = 1#32 ∨ t = 11#32 ∨ t = 5#32) ∨
        ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      Q (t, ()) m') →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  tag_lit_ok : ∀ H Fr Δ lps k l lE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveLitIn H l lE →
    (∀ t m', invH H Fr Δ lps k m' →
      (t = 0#32 → ∃ n, lE = .natVal n) → (t = 1#32 → ∃ s, lE = .strVal s) → Q (t, ()) m') →
    Γext "lk_obj_tag" t1 [i32] (l, ()) m Q (fun _ _ _ _ => False)
  ctorGet_ok : ∀ H Fr Δ lps k o eE idx m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H o eE → idx.toNat < lkExprNumObjFields eE →
    (∀ val m', invH H Fr Δ lps k m' →
      (∀ {S}, HeapClosed H S → S o → S val) →
      (idx = 0#32 → ∀ uE, eE = .sort uE → LiveLevelIn H val uE) →
      (idx = 0#32 → ∀ l, eE = .lit l → LiveLitIn H val l) →
      (idx = 1#32 → ∀ md ch, eE = .mdata md ch → LiveExprIn H val ch) →
      (idx = 0#32 → ∀ f a, eE = .app f a → LiveExprIn H val f) →
      (idx = 1#32 → ∀ f a, eE = .app f a → LiveExprIn H val a) →
      (idx = 1#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val b) →
      (idx = 2#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val ve) →
      (idx = 3#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val b) →
      (idx = 0#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNameIn H val sn) →
      (idx = 1#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNatIn H val i) →
      (idx = 2#32 → ∀ sn i pe, eE = .proj sn i pe → LiveExprIn H val pe) →
      Q (val, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False)
  ctorGet_litNat_ok : ∀ H Fr Δ lps k l n m (Q : Post t1), invH H Fr Δ lps k m →
    LiveLitIn H l (.natVal n) →
    (∀ nv m', invH H Fr Δ lps k m' → LiveNatIn H nv n → Q (nv, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (l, 0#32, ()) m Q (fun _ _ _ _ => False)
  normZero_ok : ∀ H S Fr Δ lps k u uE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveLevelIn H u uE →
    (∀ z H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (z ≠ 2#32 → z ≠ 0#32 → ∀ u', lkLevelToVLevel lps uE = some u' → u'.IsZero) →
      Q (z, ()) m') →
    Γext "lk_level_normalizes_to_zero" t2 [i32] (rt, u, ()) m Q (fun _ _ _ _ => False)
  levelEquiv_ok : ∀ H S Fr Δ lps k u1 u2 u1E u2E m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveLevelIn H u1 u1E → LiveLevelIn H u2 u2E →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps u1E = some l1 → lkLevelToVLevel lps u2E = some l2 → l1.Equiv l2) →
      Q (r, ()) m') →
    Γext "lk_level_is_equivalent" t4 [i32] (rt, pool, u1, u2, ()) m Q (fun _ _ _ _ => False)
  checkLevel_ok : ∀ H S Fr Δ lps k u uE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveLevelIn H u uE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') →
      Q (r, ()) m') →
    Γext "lk_tc_check_level" t2 [i32] (tc, u, ()) m Q (fun _ _ _ _ => False)
  levelMkSucc_ok : ∀ H S Fr Δ lps k u uE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveLevelIn H u uE → LkDecDropSafe H S u →
    (∀ r H' m', ConsumingStep1H S H H' u r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveLevelIn H' r (.succ uE)) → Q (r, ()) m') →
    Γext "lk_level_mk_succ" t2 t1 (rt, u, ()) m Q (fun _ _ _ _ => False)
  exprMkSort_ok : ∀ H S Fr Δ lps k u uE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveLevelIn H u uE → LkDecDropSafe H S u →
    (∀ r H' m', ConsumingStep1H S H H' u r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_sort" t2 t1 (rt, u, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ H S Fr Δ lps k a b aE bE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → okV lps → ∀ a' b' A,
        denVOfHC InBound bud env oc lkenv lps v H Δ a a' →
        denVOfHC InBound bud env oc lkenv lps v H Δ b b' →
        (HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A ∨
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' A) →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) →
      Q (r, ()) m') →
    Γext "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  litEq_ok : ∀ H Fr Δ lps k l1 l2 v1 v2 m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveLitIn H l1 v1 → LiveLitIn H l2 v2 →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 → v1 = v2) → Q (r, ()) m') →
    Γext "lk_lit_eq" t3 [i32] (pool, l1, l2, ()) m Q (fun _ _ _ _ => False)
  litType_ok : ∀ H S Fr Δ lps k lit l m (Q : Post t1), okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveLitIn H lit l →
    (∀ ty H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ty ≠ 0#64 → FreshOwnedH H H' S ty ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lit l) ty) →
      Q (ty, ()) m') →
    Γext "lk_lit_type" t2 t1 (rt, lit, ()) m Q (fun _ _ _ _ => False)
  lctxFindDeclFvar_ok : ∀ H Fr Δ lps k e id m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveExprIn H e (.fvar id) →
    (∀ d m', invH H Fr Δ lps k m' →
      (d ≠ 0#64 → ∀ k1 m1 (Q1 : Post t1), invH H Fr Δ lps k1 m1 →
        (∀ ty m2, invH H Fr Δ lps k1 m2 →
          TcInferPostCastB InBound bud env oc lkenv lps v H Δ (.fvar id) ty →
          Q1 (ty, ()) m2) →
        Γext "lk_ctor_get" [i64, i32] t1 (d, 3#32, ()) m1 Q1 (fun _ _ _ _ => False)) →
      Q (d, ()) m') →
    Γext "lk_lctx_find_decl_fvar" t2 t1 (tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  lctxWhnfFvar_ok : ∀ H S Fr Δ lps k e e' m (Q : Post t1), okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ r e') →
      Q (r, ()) m') →
    Γext "lk_lctx_whnf_fvar" t2 t1 (tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  -- Disjoint cache, unfold, Nat/Str, Bool.true, & Mode-V AccelHook soundness contracts
  mapFind_whnf_sound : ∀ H S Fr Δ lps k mp e e' A m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → (mp = st + 88#64 ∨ mp = st + 112#64) →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ hit H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ hit r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (hit, ()) m') →
    Γext "lk_expr_map_find" t4 t1 (rt, pool, mp, e, ()) m Q (fun _ _ _ _ => False)
  mapFind_infer_sound : ∀ H S Fr Δ lps k (io : Bool) e eE m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE → lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE →
    (∀ hit H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE hit) →
      Q (hit, ()) m') →
    Γext "lk_expr_map_find" t4 t1
      (rt, pool, if io = true then st + 64#64 else st + 40#64, e, ()) m Q (fun _ _ _ _ => False)
  mapFind_infer_sort_sound : ∀ H S Fr Δ lps k e eE uE m (Q : Post t1),
    invH H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE → lkStripMData eE = .sort uE →
    (∀ hit H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → LiveExprIn H' hit (.sort (.succ uE))) →
      Q (hit, ()) m') →
    Γext "lk_expr_map_find" t4 t1 (rt, pool, st + 64#64, e, ()) m Q (fun _ _ _ _ => False)
  psetContains_defEq_sound : ∀ H S Fr Δ lps k a b a' b' A m (Q : Post [i32]), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ a a' →
    denVOfHC InBound bud env oc lkenv lps v H Δ b b' →
    (HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A ∨
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' A) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) →
      Q (r, ()) m') →
    Γext "lk_expr_pset_contains" t5 [i32] (rt, pool, st + 160#64, a, b, ()) m Q
      (fun _ _ _ _ => False)
  unfoldDef_sound : ∀ H S Fr Δ lps k e e' A m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ nxt H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (nxt ≠ 0#64 → FreshOwnedH H H' S nxt ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (nxt, ()) m') →
    Γext "lk_tc_unfold_definition" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  accel_sound : ∀ H S Fr Δ lps k e e' A m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ ar H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ar ≠ 0#64 → FreshOwnedH H H' S ar ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ar, ()) m') →
    Γext "lk_tc_accel_dispatch" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  isBoolTrue_sound : ∀ H Fr Δ lps k e e' m (Q : Post [i32]), okV lps →
    invH H Fr Δ lps k m → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 → e' = vBoolCtor true) → Q (r, ()) m') →
    Γext "lk_tc_is_bool_true" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isNatZero_sound : ∀ H Fr Δ lps k e e' m (Q : Post [i32]), okV lps →
    invH H Fr Δ lps k m → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 → e' = trNatLit 0) → Q (r, ()) m') →
    Γext "lk_tc_is_nat_zero" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isNatSucc_sound : ∀ H S Fr Δ lps k e eE m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ (∀ uE, eE ≠ .sort uE) ∧
        ∀ e' A, denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
          ∃ p', denVOfHC InBound bud env oc lkenv lps v H' Δ r p' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx p' (.const vNameNat []) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.app vNatSucc p')
              (.const vNameNat []) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx vNatSucc
              (.forallE (.const vNameNat []) (.const vNameNat []))) →
      Q (r, ()) m') →
    Γext "lk_tc_is_nat_succ" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_sound : ∀ H S Fr Δ lps k e e' A m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (r, ()) m') →
    Γext "lk_str_lit_to_ctor" t2 t1 (rt, e, ()) m Q (fun _ _ _ _ => False)

/-! ## 2. Heap+Frame CPS Combinator & C-ABI Wrapper Lemmas (`full*H`) -/

theorem fullFailH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr Δ lps k fl c e1 e2 nm m cont}
    (hm : invH H Fr Δ lps fl m) (hfp : LiveFootprint H S)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hcont : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps fl m' → cont ec m') :
    mTcFail (lkTcFullStepPrev Γext k) tc c e1 e2 nm cont m := by
  dsimp only [mTcFail]
  ecall1 hs.setErr_ok H S Fr Δ lps fl c e1 e2 nm m _ hm hfp he1 he2 hnm fun H1 m1 hbr1 hm1 =>
    let ⟨err, R, hme⟩ := hs.inv_err H1 Fr Δ lps fl m1 hm1
    ⟨err, R, hme, hcont _ H1 m1 hbr1 hm1⟩

theorem fullErrCodeH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr Δ lps k fl fb m cont}
    (hm : invH H Fr Δ lps fl m) (hfp : LiveFootprint H S)
    (hcont : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps fl m' → cont ec m') :
    mTcErrCode (lkTcFullStepPrev Γext k) tc fb cont m := by
  obtain ⟨err, R, hme⟩ := hs.inv_err H Fr Δ lps fl m hm
  refine ⟨err, R, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hcont err H m (borrowStepH_refl_c S H) hm
  · rw [ite_eq_right he]
    exact fullFailH hs hm hfp (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hcont

theorem fullEnsureErrH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr Δ lps k fl c m cont}
    (hm : invH H Fr Δ lps fl m) (hfp : LiveFootprint H S)
    (hcont : ∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps fl m' → cont m') :
    mTcEnsureErr (lkTcFullStepPrev Γext k) tc c cont m := by
  obtain ⟨err, R, hme⟩ := hs.inv_err H Fr Δ lps fl m hm
  refine ⟨err, R, hme, ?_⟩; dsimp only
  by_cases h : err = 0#32 ∧ c ≠ 0#32
  · rw [ite_eq_left h]
    ecall1 hs.setErr_ok H S Fr Δ lps fl c 0#64 0#64 0#64 m _ hm hfp
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hcont
  · rw [ite_eq_right h]; exact hcont H m (borrowStepH_refl_c S H) hm

theorem fullAdoptExprH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr Δ lps k fl raw m onErr onOk}
    (hm : invH H Fr Δ lps fl m) (hfp : LiveFootprint H S)
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps fl m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptExpr (lkTcFullStepPrev Γext k) tc raw onErr onOk m := by
  dsimp only [mAdoptExpr]
  by_cases hr : raw = 0#64
  · rw [ite_eq_left hr]; exact fullFailH hs hm hfp (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) herr
  · rw [ite_eq_right hr]; exact hok hr

theorem fullAdoptTcResH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H0 H1 S Fr Δ lps k fl raw m onErr onOk}
    (hfp0 : LiveFootprint H0 S) (hbr : BorrowStepH S H0 H1)
    (hm : invH H1 Fr Δ lps fl m)
    (hfr : raw ≠ 0#64 → FreshOwnedH H0 H1 S raw)
    (herr : ∀ ec H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps fl m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptTcRes (lkTcFullStepPrev Γext k) rt tc raw onErr onOk m := by
  obtain ⟨e1, R1, hme1⟩ := hs.inv_err H1 Fr Δ lps fl m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  have hfp1 := liveFootprint_mono_on hfp0 hbr.1
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      ecall1 hs.dec_drop_ok H1 S Fr Δ lps fl raw m _ hm hfp1 (hfr hr).2.1
        fun _ H2 m2 hst2 hm2 =>
          let ⟨e2, R2, hme2⟩ := hs.inv_err H2 Fr Δ lps fl m2 hm2
          ⟨e2, R2, hme2, herr e2 H2 m2
            (freshOwnedH_drop_to_borrow hfp0 (hs.inv_wf hm) (hs.inv_noDangling hm)
              (hs.inv_wf hm2) (hs.inv_noDangling hm2) (hfr hr) hst2) hm2⟩
    · rw [ite_eq_right hr]; exact herr e1 H1 m hbr hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]
      exact fullFailH hs hm hfp1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H' m' hbr' hm' => herr ec H' m' (borrowStepH_trans hbr hbr') hm'
    · rw [ite_eq_right hr0]; exact hok hr0

theorem fullAdoptTcOptResH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H0 H1 S Fr Δ lps k fl raw m onErr onNone onSome}
    (hfp0 : LiveFootprint H0 S) (hbr : BorrowStepH S H0 H1)
    (hm : invH H1 Fr Δ lps fl m)
    (hfr : raw ≠ 0#64 → FreshOwnedH H0 H1 S raw)
    (herr : ∀ ec H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps fl m' → onErr ec m')
    (hnone : onNone m) (hsome : raw ≠ 0#64 → onSome raw m) :
    mAdoptTcOptRes (lkTcFullStepPrev Γext k) rt tc raw onErr onNone onSome m := by
  obtain ⟨e1, R1, hme1⟩ := hs.inv_err H1 Fr Δ lps fl m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      have hfp1 := liveFootprint_mono_on hfp0 hbr.1
      ecall1 hs.dec_drop_ok H1 S Fr Δ lps fl raw m _ hm hfp1 (hfr hr).2.1
        fun _ H2 m2 hst2 hm2 =>
          let ⟨e2, R2, hme2⟩ := hs.inv_err H2 Fr Δ lps fl m2 hm2
          ⟨e2, R2, hme2, herr e2 H2 m2
            (freshOwnedH_drop_to_borrow hfp0 (hs.inv_wf hm) (hs.inv_noDangling hm)
              (hs.inv_wf hm2) (hs.inv_noDangling hm2) (hfr hr) hst2) hm2⟩
    · rw [ite_eq_right hr]; exact herr e1 H1 m hbr hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact hnone
    · rw [ite_eq_right hr0]; exact hsome hr0

theorem fullDec1NH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H Fr Δ lps k fl cont} :
    ∀ (n : Nat) {m : Mem 64}, invH H Fr Δ lps fl m → (∀ m', invH H Fr Δ lps fl m' → cont m') →
      cDec1N (lkTcFullStepPrev Γext k) rt n cont m
  | 0, _, hm, hc => hc _ hm
  | n + 1, _, hm, hc => by
      dsimp only [cDec1N]
      ecall1 hs.dec_scalar_ok H Fr Δ lps fl _ _ hm fun _ m1 hm1 => fullDec1NH hs n hm1 hc

theorem fullDropHandleH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr Δ lps k fl o hs0 m cont}
    (hm : invH H Fr Δ lps fl m) (hfp : LiveFootprint H S)
    (hLive : ∀ z ∈ hs0, LkLiveObjAtH H z) (hSafe : LkHandlesSafe H S (o :: hs0))
    (hcont : ∀ H' m', LkDecStep (HeapReach H (fun p => S p ∨ ∃ z ∈ hs0, p = z)) o H H' →
      invH H' Fr Δ lps fl m' → LkHandlesSafe H' S hs0 → cont m') :
    cDec (lkTcFullStepPrev Γext k) rt o cont m := by
  let S' := HeapReach H (fun p => S p ∨ ∃ z ∈ hs0, p = z)
  have hfp' : LiveFootprint H S' :=
    liveFootprint_reach (hs.inv_noDangling hm) fun p hp =>
      hp.elim (hfp.2 p) fun ⟨z, hz, hEq⟩ => hEq ▸ hLive z hz
  have h0 := hSafe H (hs.inv_wf hm) (hs.inv_noDangling hm) (LkHeapExt.refl H)
  ecall1 hs.dec_drop_ok H S' Fr Δ lps fl o m _ hm hfp' h0.1 fun _ H' m' hst hm' =>
    hcont H' m' hst hm' (h0.2 H' (hs.inv_wf hm') (hs.inv_noDangling hm') hst)

theorem fullRecDepthExitH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H Fr Δ lps fl m cont}
    (hm : invH H Fr Δ lps fl m) (hcont : ∀ m', invH H Fr Δ lps fl m' → cont m') :
    scopedRecDepthExit tc cont m :=
  let ⟨rd, R, hmr, hdec⟩ := hs.inv_rec_exit H Fr Δ lps fl m hm
  ⟨rd, R, hmr, fun m' hm' => hcont m' (hdec m' hm')⟩

theorem fullWrapExpEH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {k j fl : Nat} (hj : j ≤ k) {H S Fr Δ lps}
    (fn : Fn) (hfn : fn ∈ lkTcFullRecMod.fns)
    {mkArgs : BitVec 64 → Tup Val fn.as} {m : Mem 64} {P : LkHeapMap → BitVec 64 → Prop}
    {Q : Post [i64]} (X : XPost) (hrs : fn.rs = tExpE) (hm : invH H Fr Δ lps fl m)
    (hfp : LiveFootprint H S)
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps fl m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ P H' r) → Q (r, ()) m')
    (hbody : lkTcFullRecEnv Γext j fn.name fn.as fn.rs (mkArgs rt) m
      (fun r m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps fl m' ∧
        ((hrs ▸ r).1 = true → FreshOwnedH H H' S (hrs ▸ r).2.1 ∧ P H' (hrs ▸ r).2.1))
      (fun _ _ _ _ => False)) :
    cWrapExpE (lkTcFullStepPrev Γext k) fn.name fn.as tc mkArgs m Q X := by
  rcases fn with ⟨nm, as, rs, body⟩; dsimp only at hrs mkArgs hbody ⊢; subst hrs
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv_ptrs H Fr Δ lps fl m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_mono (cCall_fullRec_fn hj hfn hbody) fun ⟨ok, v, err, ⟨⟩⟩ m1 ⟨H1, hbr1, hm1, hok⟩ => ?_⟩
  cases ok
  · simp only [↓reduceIte]
    exact fullEnsureErrH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun H' m' hbr' hm' =>
      hQ 0#64 H' m' (borrowStepH_trans hbr1 hbr') hm' fun h0 => (h0 rfl).elim
  · simp only [Bool.true_eq_false, ↓reduceIte]
    ecall1 hs.dec_scalar_ok H1 Fr Δ lps fl m1 _ hm1 fun _ m' hm' =>
      hQ v H1 m' hbr1 hm' fun _ => hok rfl

theorem fullWrapExpOEH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {k j fl : Nat} (hj : j ≤ k) {H S Fr Δ lps}
    (fn : Fn) (hfn : fn ∈ lkTcFullRecMod.fns)
    {mkArgs : BitVec 64 → Tup Val fn.as} {m : Mem 64} {P : LkHeapMap → BitVec 64 → Prop}
    {Q : Post [i64]} (X : XPost) (hrs : fn.rs = tExpOE) (hm : invH H Fr Δ lps fl m)
    (hfp : LiveFootprint H S)
    (hQ : ∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps fl m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ P H' r) → Q (r, ()) m')
    (hbody : lkTcFullRecEnv Γext j fn.name fn.as fn.rs (mkArgs rt) m
      (fun r m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps fl m' ∧
        ((hrs ▸ r).1 = true → (hrs ▸ r).2.1 = true →
          FreshOwnedH H H' S (hrs ▸ r).2.2.1 ∧ P H' (hrs ▸ r).2.2.1))
      (fun _ _ _ _ => False)) :
    cWrapExpOE (lkTcFullStepPrev Γext k) fn.name fn.as tc mkArgs m Q X := by
  rcases fn with ⟨nm, as, rs, body⟩; dsimp only at hrs mkArgs hbody ⊢; subst hrs
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv_ptrs H Fr Δ lps fl m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_mono (cCall_fullRec_fn hj hfn hbody)
      fun ⟨ok, hv, v, err, ⟨⟩⟩ m1 ⟨H1, hbr1, hm1, hok⟩ => ?_⟩
  cases ok
  · simp only [↓reduceIte]
    exact fullEnsureErrH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun H' m' hbr' hm' =>
      hQ 0#64 H' m' (borrowStepH_trans hbr1 hbr') hm' fun h0 => (h0 rfl).elim
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases hv
    · simp only [↓reduceIte]; exact hQ 0#64 H1 m1 hbr1 hm1 fun h0 => (h0 rfl).elim
    · simp only [Bool.true_eq_false, ↓reduceIte]
      ecall1 hs.dec_scalar_ok H1 Fr Δ lps fl m1 _ hm1 fun _ m' hm' =>
        hQ v H1 m' hbr1 hm' fun _ => hok rfl rfl

theorem fullWrapExpBH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {k j fl : Nat} (hj : j ≤ k) {H S Fr Δ lps}
    (fn : Fn) (hfn : fn ∈ lkTcFullRecMod.fns)
    {mkArgs : BitVec 64 → Tup Val fn.as} {m : Mem 64} {P : Prop}
    {Q : Post [i32]} (X : XPost) (hrs : fn.rs = tExpB) (hm : invH H Fr Δ lps fl m)
    (hfp : LiveFootprint H S)
    (hQ : ∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps fl m' →
      (res ≠ 2#32 → res ≠ 0#32 → P) → Q (res, ()) m')
    (hbody : lkTcFullRecEnv Γext j fn.name fn.as fn.rs (mkArgs rt) m
      (fun r m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps fl m' ∧
        ((hrs ▸ r).1 = true → (hrs ▸ r).2.1 = true → P))
      (fun _ _ _ _ => False)) :
    cWrapExpB (lkTcFullStepPrev Γext k) fn.name fn.as tc mkArgs m Q X := by
  rcases fn with ⟨nm, as, rs, body⟩; dsimp only at hrs mkArgs hbody ⊢; subst hrs
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv_ptrs H Fr Δ lps fl m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_mono (cCall_fullRec_fn hj hfn hbody) fun ⟨ok, v, err, ⟨⟩⟩ m1 ⟨H1, hbr1, hm1, hok⟩ => ?_⟩
  cases ok
  · simp only [↓reduceIte]
    exact fullEnsureErrH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun H' m' hbr' hm' =>
      hQ 2#32 H' m' (borrowStepH_trans hbr1 hbr') hm' fun hc _ => absurd rfl hc
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases v
    · exact hQ 0#32 H1 m1 hbr1 hm1 fun _ hc => absurd rfl hc
    · exact hQ 1#32 H1 m1 hbr1 hm1 fun _ _ => hok rfl rfl

theorem fullWrapExpUH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {k j fl : Nat} (hj : j ≤ k) {H S Fr Δ lps}
    (fn : Fn) (hfn : fn ∈ lkTcFullRecMod.fns)
    {mkArgs : BitVec 64 → Tup Val fn.as} {m : Mem 64} {P : Prop}
    {Q : Post [i32]} (X : XPost) (hrs : fn.rs = tExpU) (hm : invH H Fr Δ lps fl m)
    (hfp : LiveFootprint H S)
    (hQ : ∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps fl m' →
      (res = 1#32 → P) → Q (res, ()) m')
    (hbody : lkTcFullRecEnv Γext j fn.name fn.as fn.rs (mkArgs rt) m
      (fun r m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps fl m' ∧
        ((hrs ▸ r).1 = true → (hrs ▸ r).2.1 = 1#32 → P))
      (fun _ _ _ _ => False)) :
    cWrapExpU (lkTcFullStepPrev Γext k) fn.name fn.as tc mkArgs m Q X := by
  rcases fn with ⟨nm, as, rs, body⟩; dsimp only at hrs mkArgs hbody ⊢; subst hrs
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv_ptrs H Fr Δ lps fl m hm
  refine ⟨st, R1, h1, rt, R2, h2,
    cCall_mono (cCall_fullRec_fn hj hfn hbody) fun ⟨ok, v, err, ⟨⟩⟩ m1 ⟨H1, hbr1, hm1, hok⟩ => ?_⟩
  cases ok
  · simp only [↓reduceIte]
    exact fullEnsureErrH hs hm1 (liveFootprint_mono_on hfp hbr1.1) fun H' m' hbr' hm' =>
      hQ 3#32 H' m' (borrowStepH_trans hbr1 hbr') hm' fun hc => by cases hc
  · simp only [Bool.true_eq_false, ↓reduceIte]
    exact hQ v H1 m1 hbr1 hm1 fun hv => hok rfl hv

/-! ## 3. Wave-C Mutual-Induction Interfaces (`TcFuelCutAtH`, `TcFullCicAtH`) -/

/-- Wave-C heap+frame Rank-0 `ScopedRecDepth` `fuelCut` cyclic interface over 19-rule
`IsDefEqCastB` (`3` fuel-cut entries + `.sort` fast-path for exact `Sort 0..8` coverage). -/
structure TcFuelCutAtH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (M : Nat) (Γext : Env) (fl : Nat) : Prop where
  inferTypeCore_ok : ∀ {H S Fr k Δ lps e io eE m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE →
    (io = true → lkExprLC eE) →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_infer_type_core" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  inferTypeCore_sort_ok : ∀ {H S Fr k Δ lps e eE uE u' m Q}, k ≤ fl →
    invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE →
    lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ k' < k, invH H' Fr Δ lps k' m' ∧ LiveExprIn H' r (.sort (.succ uE))) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_infer_type_core" t3b tExpE
      (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False)
  whnfCoreCached_ok : ∀ {H S Fr k Δ lps e cr cp cache e' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_whnf_core_cached" t3bbb tExpE
      (rt, tc, e, cr, cp, cache, ()) m Q (fun _ _ _ _ => False)
  isDefEqCore_ok : ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S t → S s →
    LiveExprIn H t tE → LiveExprIn H s sE → lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_is_def_eq_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)

theorem TcFuelCutAtH.inferTypeCore_plain
    {Frame : Type} {InBound bud env oc lkenv v okV rt tc invH M Γext fl}
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e io eE m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : io = true → lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_infer_type_core" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) :=
  hcut.inferTypeCore_ok hk hv hm hfp hSe hd hlc hpre fun ok r err H' m' hbr hm' h =>
    hQ ok r err H' m' hbr hm' fun hok => let ⟨hfr, _, _, _, hp⟩ := h hok; ⟨hfr, hp⟩

/-- Complete Wave-C unified heap+frame 19-rule CIC soundness bundle across `Whnf`, `Infer`,
`DefEq`, and C-ABI wrappers at fuel bound `≤ fl`. -/
structure TcFullCicAtH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (M : Nat) (Γext : Env) (fl : Nat) : Prop where
  cut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl
  -- Rank 1
  whnfCore_ok : ∀ {H S Fr k Δ lps e cr cp e' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_whnf_core" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  infer_ok : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  check_ok : ∀ {H S Fr k Δ lpsOld lps e lp eE m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lpsOld k m → LiveFootprint H S → S e → LiveExprIn H e eE →
    LiveLpsIn H lp lps → (Δ = .empty ∨ lps = lpsOld) →
    LkExprLevelsBound InBound bud env lps v eE →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lpsOld k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_check" t4 tExpE
      (rt, tc, e, lp, ()) m Q (fun _ _ _ _ => False)
  isDefEq_ok : ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S t → S s →
    LiveExprIn H t tE → LiveExprIn H s sE → lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    (∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  isDefEqOffset_ok : ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S t → S s →
    LiveExprIn H t tE → LiveExprIn H s sE → lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → r = 1#32 →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq_offset" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  inferLit_ok : ∀ {H S Fr k Δ lps e l m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e (.lit l) →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lit l) r) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_lit" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  -- Rank 2
  lkInfer_ok : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
      Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False)
  lkCheck_ok : ∀ {H S Fr k Δ lpsOld lps e lp eE m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lpsOld k m → LiveFootprint H S → S e → LiveExprIn H e eE →
    LiveLpsIn H lp lps → (Δ = .empty ∨ lps = lpsOld) →
    LkExprLevelsBound InBound bud env lps v eE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lpsOld k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
      Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_check" t3 t1
      (tc, e, lp, ()) m Q (fun _ _ _ _ => False)
  lkWhnfCore_ok : ∀ {H S Fr k Δ lps e cr cp e' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_whnf_core" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  lkIsDefEq_ok : ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S t → S s →
    LiveExprIn H t tE → LiveExprIn H s sE → lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (res ≠ 2#32 → res ≠ 0#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (res, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_is_def_eq" t3 [i32]
      (tc, t, s, ()) m Q (fun _ _ _ _ => False)
  whnfFvar_ok : ∀ {H S Fr k Δ lps e cr cp e' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_whnf_fvar" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  whnf_ok : ∀ {H S Fr k Δ lps e eE e' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e →
    LiveExprIn H e eE → lkExprLC eE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ eE →
    TrExprS env lkenv lps Δ eE e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  whnf_sort_ok : ∀ {H S Fr k Δ lps e uE m Q}, k ≤ fl →
    invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e (.sort uE) →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_whnf" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  -- Rank 3
  lkWhnf_ok : ∀ {H S Fr k Δ lps e e' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False)
  ensureSortCore_ok : ∀ {H S Fr k Δ lps e e' s w m Q}, k ≤ fl → okV lps →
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
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False)
  ensurePiCore_ok : ∀ {H S Fr k Δ lps e e' s w m Q}, k ≤ fl → okV lps →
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
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False)
  tryUnfoldProjApp_ok : ∀ {H S Fr k Δ lps e e' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_try_unfold_proj_app" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  -- Rank 4
  lkEnsureSortCore_ok : ∀ {H S Fr k Δ lps e e' s w m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ uE u', LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          InBound (u'.eval v) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') (.sort w)) →
      Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_ensure_sort_core" t3 t1
      (tc, e, s, ()) m Q (fun _ _ _ _ => False)
  lkEnsurePiCore_ok : ∀ {H S Fr k Δ lps e e' s w m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ nm domE bodyE bi A B,
          LiveExprIn H' r (.forallE nm domE bodyE bi) ∧
          lkExprLC (.forallE nm domE bodyE bi) ∧
          TrExprCohSub InBound bud env oc lkenv lps v Δ (.forallE nm domE bodyE bi) ∧
          TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.forallE A B) (.sort w)) →
      Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_ensure_pi_core" t3 t1
      (tc, e, s, ()) m Q (fun _ _ _ _ => False)
  ensureSort_ok : ∀ {H S Fr k Δ lps e e' s w m Q}, k ≤ fl → okV lps →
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
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False)
  ensureType_ok : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ e' u', TrExprS env lkenv lps Δ eE e' ∧ InBound (u'.eval v) ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u')) →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_type" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  tryStrLitExp_ok : ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S t → S s →
    LiveExprIn H t tE → LiveExprIn H s sE → lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    (∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → res = 1#32 →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, res, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_try_string_lit_expansion_core" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  -- Rank 5
  isProp_ok : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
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
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  -- Rank 6
  lkIsProp_ok : ∀ {H S Fr k Δ lps e eE m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
    (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
      ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
    (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (res = 1#32 →
        (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
        ∃ e', TrExprS env lkenv lps Δ eE e' ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero)) →
      Q (res, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32]
      (tc, e, ()) m Q (fun _ _ _ _ => False)
  -- Rank 7
  isDefEqProofIrrel_ok : ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S t → S s →
    LiveExprIn H t tE → LiveExprIn H s sE → lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    (∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → res = 1#32 →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, res, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_def_eq_proof_irrel" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  isUnitLike_ok : ∀ {H S Fr k Δ lps ty ty' w m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S ty →
    denVOfHC InBound bud env oc lkenv lps v H Δ ty ty' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort w) →
    (∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true →
        IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_unit_like" t3 tExpB
      (rt, tc, ty, ()) m Q (fun _ _ _ _ => False)
  isUnitLike_sort_ok : ∀ {H S Fr k Δ lps ty uE m Q}, k ≤ fl →
    invH H Fr Δ lps k m → LiveFootprint H S → S ty → LiveExprIn H ty (.sort uE) →
    (∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → False) → Q (ok, res, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_unit_like" t3 tExpB
      (rt, tc, ty, ()) m Q (fun _ _ _ _ => False)
  -- Rank 8
  isDefEqUnitLike_ok : ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, k ≤ fl → okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → S t → S s →
    LiveExprIn H t tE → LiveExprIn H s sE → lkExprLC tE → lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    (∀ ok res err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, res, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 8 0) "lean__tc_is_def_eq_unit_like" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)

/-! ## 4. Rank 1–5 Core Proofs over Heap+Frame & 19-Rule `IsDefEqCastB` -/

/-- Drop `r1` then `r2`, keeping `r3`, from a nested 3-handle `FreshOwnedH` chain. -/
private theorem freshOwnedH_drop2_keep3 {H0 H1 H2 H3 H4 H5 : LkHeapMap} {S : BitVec 64 → Prop}
    {r1 r2 r3 : BitVec 64}
    (hfp0 : LiveFootprint H0 S)
    (hwf3 : LkHeapWf H3) (hnd3 : LkHeapNoDanglingH H3)
    (hwf4 : LkHeapWf H4) (hnd4 : LkHeapNoDanglingH H4)
    (hwf5 : LkHeapWf H5) (hnd5 : LkHeapNoDanglingH H5)
    (hfr1 : FreshOwnedH H0 H1 S r1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2)
    (hfr3 : FreshOwnedH H2 H3
      (HeapReach H2 (fun p => HeapReach H1 (fun q => S q ∨ q = r1) p ∨ p = r2)) r3)
    (hst4 : LkDecStep (HeapReach H3 (fun p => S p ∨ p = r2 ∨ p = r3)) r1 H3 H4)
    (hst5 : LkDecStep (HeapReach H4 (fun p => S p ∨ p = r3)) r2 H4 H5) :
    FreshOwnedH H0 H5 S r3 := by
  let S1 := HeapReach H1 (fun p => S p ∨ p = r1)
  let S2 := HeapReach H2 (fun p => S1 p ∨ p = r2)
  let Sd1 := HeapReach H3 (fun p => S p ∨ p = r2 ∨ p = r3)
  let Sd2 := HeapReach H4 (fun p => S p ∨ p = r3)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSsubD1 : ∀ p, S p → Sd1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSsubD2 : ∀ p, S p → Sd2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hle12S : LkHeapLeOn S H1 H2 := LkHeapLeOn.anti hSsub1 hfr2.1.1
  have hle23S : LkHeapLeOn S H2 H3 := LkHeapLeOn.anti (fun p hp => hS1sub2 p (hSsub1 p hp)) hfr3.1.1
  have hle34S : LkHeapLeOn S H3 H4 := LkHeapLeOn.anti hSsubD1 hst4.1
  have hle45S : LkHeapLeOn S H4 H5 := LkHeapLeOn.anti hSsubD2 hst5.1
  have hcl3 : HeapClosed H3 Sd1 := heapClosed_reach H3 _
  have hcl4 : HeapClosed H4 Sd2 := heapClosed_reach H4 _
  have hsubD1 : ∀ (S0 : BitVec 64 → Prop) (hs : List (BitVec 64)),
      (∀ p, S0 p → S p) → (∀ x ∈ hs, S x) →
      ∀ q, HeapReach H3 (fun p => S0 p ∨ ∃ x ∈ r2 :: hs, p = x) q → Sd1 q := by
    intro S0 hs hS0 hhs _ hq
    exact (heapReach_idem_sub_c hcl3 (fun p hp => by
      rcases hp with h0p | ⟨_, hx, rfl⟩
      · exact hSsubD1 p (hS0 p h0p)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
        · exact hSsubD1 p (hhs p hx')) hq)
  have hins : ∀ (S0 : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
      LiveFootprint H0 S0 → (∀ p, S0 p → S p) → (∀ x ∈ hs1 ++ hs2, S x) →
      LkHandlesSafe H0 S0 (hs1 ++ hs2) → LkHandlesSafe H5 S0 (hs1 ++ r3 :: hs2) := by
    intro S0 hs1 hs2 hfpS0 hS0 hhs hSafe
    have hfpS1 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hfr1.1.1)
    have hfpS2 := liveFootprint_mono_on hfpS1 (LkHeapLeOn.anti hS0 hle12S)
    have hSafe1 : LkHandlesSafe H1 S0 ([r1] ++ (hs1 ++ hs2)) :=
      hfr1.2.2 S0 [] (hs1 ++ hs2) hfpS0 hS0 hhs hSafe
    have hSafe2 : LkHandlesSafe H2 S0 ((r1 :: r2 :: hs1) ++ hs2) := by
      simpa only [List.cons_append, List.nil_append] using hfr2.2.2 S0 [r1] (hs1 ++ hs2) hfpS1
        (fun p hp => hSsub1 p (hS0 p hp))
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact TwoZoneReach.root (Or.inr rfl)
          · exact hSsub1 x (hhs x hx')) hSafe1
    have hSafe3 : LkHandlesSafe H3 S0 (r1 :: r2 :: (hs1 ++ r3 :: hs2)) := by
      simpa only [List.cons_append] using hfr3.2.2 S0 (r1 :: r2 :: hs1) hs2 hfpS2
        (fun p hp => hS1sub2 p (hSsub1 p (hS0 p hp)))
        (fun x hx => by
          simp only [List.cons_append, List.mem_cons] at hx
          rcases hx with h1 | h2 | hx'
          · rw [h1]; exact hS1sub2 r1 (TwoZoneReach.root (Or.inr rfl))
          · rw [h2]; exact TwoZoneReach.root (Or.inr rfl)
          · exact hS1sub2 x (hSsub1 x (hhs x hx'))) hSafe2
    have h0 := hSafe3 H3 hwf3 hnd3 (LkHeapExt.refl H3)
    have hsub3 : ∀ q, HeapReach H3 (fun p => S0 p ∨ ∃ x ∈ r2 :: (hs1 ++ r3 :: hs2), p = x) q →
        Sd1 q := fun _ hq => heapReach_idem_sub_c hcl3 (fun p hp => by
      rcases hp with h0p | ⟨_, hx, rfl⟩
      · exact hSsubD1 p (hS0 p h0p)
      · simp only [List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | h1 | rfl | h2
        · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
        · exact hSsubD1 p (hhs p (List.mem_append_left _ h1))
        · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
        · exact hSsubD1 p (hhs p (List.mem_append_right _ h2))) hq
    have hSafe4 := h0.2 H4 hwf4 hnd4 (lkDecStep_anti_base_c hsub3 hst4)
    have h1 := hSafe4 H4 hwf4 hnd4 (LkHeapExt.refl H4)
    have hsub4 : ∀ q, HeapReach H4 (fun p => S0 p ∨ ∃ x ∈ hs1 ++ r3 :: hs2, p = x) q → Sd2 q :=
      fun _ hq => heapReach_idem_sub_c hcl4 (fun p hp => by
        rcases hp with h0p | ⟨_, hx, rfl⟩
        · exact hSsubD2 p (hS0 p h0p)
        · simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with h1 | rfl | h2
          · exact hSsubD2 p (hhs p (List.mem_append_left _ h1))
          · exact TwoZoneReach.root (Or.inr rfl)
          · exact hSsubD2 p (hhs p (List.mem_append_right _ h2))) hq
    exact h1.2 H5 hwf5 hnd5 (lkDecStep_anti_base_c hsub4 hst5)
  refine ⟨⟨LkHeapLeOn.trans hfr1.1.1 (LkHeapLeOn.trans hle12S
      (LkHeapLeOn.trans hle23S (LkHeapLeOn.trans hle34S hle45S))), ?_⟩, ?_, hins⟩
  · intro S0 hs hfpS0 hS0 hhs hSafe
    have hfpS1 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hfr1.1.1)
    have hfpS2 := liveFootprint_mono_on hfpS1 (LkHeapLeOn.anti hS0 hle12S)
    have hSafe1 : LkHandlesSafe H1 S0 ([r1] ++ hs) := hfr1.2.2 S0 [] hs hfpS0 hS0 hhs hSafe
    have hSafe2 : LkHandlesSafe H2 S0 (r1 :: r2 :: hs) := by
      simpa only [List.cons_append, List.nil_append] using hfr2.2.2 S0 [r1] hs hfpS1
        (fun p hp => hSsub1 p (hS0 p hp))
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact TwoZoneReach.root (Or.inr rfl)
          · exact hSsub1 x (hhs x hx')) hSafe1
    have hSafe3 : LkHandlesSafe H3 S0 (r1 :: r2 :: hs) :=
      hfr3.1.2 S0 (r1 :: r2 :: hs) hfpS2 (fun p hp => hS1sub2 p (hSsub1 p (hS0 p hp)))
        (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with h1 | h2 | hx'
          · rw [h1]; exact hS1sub2 r1 (TwoZoneReach.root (Or.inr rfl))
          · rw [h2]; exact TwoZoneReach.root (Or.inr rfl)
          · exact hS1sub2 x (hSsub1 x (hhs x hx'))) hSafe2
    have h0 := hSafe3 H3 hwf3 hnd3 (LkHeapExt.refl H3)
    have hSafe4 := h0.2 H4 hwf4 hnd4 (lkDecStep_anti_base_c (hsubD1 S0 hs hS0 hhs) hst4)
    have h1 := hSafe4 H4 hwf4 hnd4 (LkHeapExt.refl H4)
    have hsub4 : ∀ q, HeapReach H4 (fun p => S0 p ∨ ∃ x ∈ hs, p = x) q → Sd2 q :=
      fun _ hq => heapReach_idem_sub_c hcl4 (fun p hp =>
        hp.elim (fun h => hSsubD2 p (hS0 p h)) fun ⟨x, hx, hpx⟩ => hpx ▸ hSsubD2 x (hhs x hx)) hq
    exact h1.2 H5 hwf5 hnd5 (lkDecStep_anti_base_c hsub4 hst5)
  · have hSafe5 : LkHandlesSafe H5 S [r3] :=
      hins S [] [] hfp0 (fun _ h => h) (fun _ h => nomatch h) trivial
    exact lkDecDropSafe_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (hSafe5 H5 hwf5 hnd5 (LkHeapExt.refl H5)).1

/-- Drop `r2` then `r1`, keeping `r3`, from a nested 3-handle `FreshOwnedH` chain. -/
private theorem freshOwnedH_drop2_keep3_rev {H0 H1 H2 H3 H4 H5 : LkHeapMap} {S : BitVec 64 → Prop}
    {r1 r2 r3 : BitVec 64}
    (hfp0 : LiveFootprint H0 S)
    (hwf3 : LkHeapWf H3) (hnd3 : LkHeapNoDanglingH H3)
    (hwf4 : LkHeapWf H4) (hnd4 : LkHeapNoDanglingH H4)
    (hwf5 : LkHeapWf H5) (hnd5 : LkHeapNoDanglingH H5)
    (hfr1 : FreshOwnedH H0 H1 S r1)
    (hfr2 : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = r1)) r2)
    (hfr3 : FreshOwnedH H2 H3
      (HeapReach H2 (fun p => HeapReach H1 (fun q => S q ∨ q = r1) p ∨ p = r2)) r3)
    (hst4 : LkDecStep (HeapReach H3 (fun p => S p ∨ p = r1 ∨ p = r3)) r2 H3 H4)
    (hst5 : LkDecStep (HeapReach H4 (fun p => S p ∨ p = r3)) r1 H4 H5) :
    FreshOwnedH H0 H5 S r3 := by
  let S1 := HeapReach H1 (fun p => S p ∨ p = r1)
  let S2 := HeapReach H2 (fun p => S1 p ∨ p = r2)
  let Sd1 := HeapReach H3 (fun p => S p ∨ p = r1 ∨ p = r3)
  let Sd2 := HeapReach H4 (fun p => S p ∨ p = r3)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSsubD1 : ∀ p, S p → Sd1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSsubD2 : ∀ p, S p → Sd2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hle12S : LkHeapLeOn S H1 H2 := LkHeapLeOn.anti hSsub1 hfr2.1.1
  have hle23S : LkHeapLeOn S H2 H3 := LkHeapLeOn.anti (fun p hp => hS1sub2 p (hSsub1 p hp)) hfr3.1.1
  have hle34S : LkHeapLeOn S H3 H4 := LkHeapLeOn.anti hSsubD1 hst4.1
  have hle45S : LkHeapLeOn S H4 H5 := LkHeapLeOn.anti hSsubD2 hst5.1
  have hcl3 : HeapClosed H3 Sd1 := heapClosed_reach H3 _
  have hcl4 : HeapClosed H4 Sd2 := heapClosed_reach H4 _
  have hins : ∀ (S0 : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
      LiveFootprint H0 S0 → (∀ p, S0 p → S p) → (∀ x ∈ hs1 ++ hs2, S x) →
      LkHandlesSafe H0 S0 (hs1 ++ hs2) → LkHandlesSafe H5 S0 (hs1 ++ r3 :: hs2) := by
    intro S0 hs1 hs2 hfpS0 hS0 hhs hSafe
    have hfpS1 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hfr1.1.1)
    have hfpS2 := liveFootprint_mono_on hfpS1 (LkHeapLeOn.anti hS0 hle12S)
    have hSafe1 : LkHandlesSafe H1 S0 (r1 :: (hs1 ++ hs2)) :=
      hfr1.2.2 S0 [] (hs1 ++ hs2) hfpS0 hS0 hhs hSafe
    have hSafe2 : LkHandlesSafe H2 S0 ((r2 :: r1 :: hs1) ++ hs2) := by
      simpa only [List.nil_append, List.cons_append] using hfr2.2.2 S0 [] (r1 :: (hs1 ++ hs2)) hfpS1
        (fun p hp => hSsub1 p (hS0 p hp))
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact TwoZoneReach.root (Or.inr rfl)
          · exact hSsub1 x (hhs x hx')) hSafe1
    have hSafe3 : LkHandlesSafe H3 S0 (r2 :: r1 :: (hs1 ++ r3 :: hs2)) := by
      simpa only [List.cons_append] using hfr3.2.2 S0 (r2 :: r1 :: hs1) hs2 hfpS2
        (fun p hp => hS1sub2 p (hSsub1 p (hS0 p hp)))
        (fun x hx => by
          simp only [List.cons_append, List.mem_cons] at hx
          rcases hx with h1 | h2 | hx'
          · rw [h1]; exact TwoZoneReach.root (Or.inr rfl)
          · rw [h2]; exact hS1sub2 r1 (TwoZoneReach.root (Or.inr rfl))
          · exact hS1sub2 x (hSsub1 x (hhs x hx'))) hSafe2
    have h0 := hSafe3 H3 hwf3 hnd3 (LkHeapExt.refl H3)
    have hsub3 : ∀ q, HeapReach H3 (fun p => S0 p ∨ ∃ x ∈ r1 :: (hs1 ++ r3 :: hs2), p = x) q →
        Sd1 q := fun _ hq => heapReach_idem_sub_c hcl3 (fun p hp => by
      rcases hp with h0p | ⟨_, hx, rfl⟩
      · exact hSsubD1 p (hS0 p h0p)
      · simp only [List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | h1 | rfl | h2
        · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
        · exact hSsubD1 p (hhs p (List.mem_append_left _ h1))
        · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
        · exact hSsubD1 p (hhs p (List.mem_append_right _ h2))) hq
    have hSafe4 := h0.2 H4 hwf4 hnd4 (lkDecStep_anti_base_c hsub3 hst4)
    have h1 := hSafe4 H4 hwf4 hnd4 (LkHeapExt.refl H4)
    have hsub4 : ∀ q, HeapReach H4 (fun p => S0 p ∨ ∃ x ∈ hs1 ++ r3 :: hs2, p = x) q → Sd2 q :=
      fun _ hq => heapReach_idem_sub_c hcl4 (fun p hp => by
        rcases hp with h0p | ⟨_, hx, rfl⟩
        · exact hSsubD2 p (hS0 p h0p)
        · simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with h1 | rfl | h2
          · exact hSsubD2 p (hhs p (List.mem_append_left _ h1))
          · exact TwoZoneReach.root (Or.inr rfl)
          · exact hSsubD2 p (hhs p (List.mem_append_right _ h2))) hq
    exact h1.2 H5 hwf5 hnd5 (lkDecStep_anti_base_c hsub4 hst5)
  refine ⟨⟨LkHeapLeOn.trans hfr1.1.1 (LkHeapLeOn.trans hle12S
      (LkHeapLeOn.trans hle23S (LkHeapLeOn.trans hle34S hle45S))), ?_⟩, ?_, hins⟩
  · intro S0 hs hfpS0 hS0 hhs hSafe
    have hfpS1 := liveFootprint_mono_on hfpS0 (LkHeapLeOn.anti hS0 hfr1.1.1)
    have hfpS2 := liveFootprint_mono_on hfpS1 (LkHeapLeOn.anti hS0 hle12S)
    have hSafe1 : LkHandlesSafe H1 S0 (r1 :: hs) := hfr1.2.2 S0 [] hs hfpS0 hS0 hhs hSafe
    have hSafe2 : LkHandlesSafe H2 S0 (r2 :: r1 :: hs) := by
      simpa only [List.nil_append] using hfr2.2.2 S0 [] (r1 :: hs) hfpS1
        (fun p hp => hSsub1 p (hS0 p hp))
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact TwoZoneReach.root (Or.inr rfl)
          · exact hSsub1 x (hhs x hx')) hSafe1
    have hSafe3 : LkHandlesSafe H3 S0 (r2 :: r1 :: hs) :=
      hfr3.1.2 S0 (r2 :: r1 :: hs) hfpS2 (fun p hp => hS1sub2 p (hSsub1 p (hS0 p hp)))
        (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with h1 | h2 | hx'
          · rw [h1]; exact TwoZoneReach.root (Or.inr rfl)
          · rw [h2]; exact hS1sub2 r1 (TwoZoneReach.root (Or.inr rfl))
          · exact hS1sub2 x (hSsub1 x (hhs x hx'))) hSafe2
    have h0 := hSafe3 H3 hwf3 hnd3 (LkHeapExt.refl H3)
    have hsub3 : ∀ q, HeapReach H3 (fun p => S0 p ∨ ∃ x ∈ r1 :: hs, p = x) q → Sd1 q :=
      fun _ hq => heapReach_idem_sub_c hcl3 (fun p hp => by
        rcases hp with h0p | ⟨_, hx, rfl⟩
        · exact hSsubD1 p (hS0 p h0p)
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
          · exact hSsubD1 p (hhs p hx')) hq
    have hSafe4 := h0.2 H4 hwf4 hnd4 (lkDecStep_anti_base_c hsub3 hst4)
    have h1 := hSafe4 H4 hwf4 hnd4 (LkHeapExt.refl H4)
    have hsub4 : ∀ q, HeapReach H4 (fun p => S0 p ∨ ∃ x ∈ hs, p = x) q → Sd2 q :=
      fun _ hq => heapReach_idem_sub_c hcl4 (fun p hp =>
        hp.elim (fun h => hSsubD2 p (hS0 p h)) fun ⟨x, hx, hpx⟩ => hpx ▸ hSsubD2 x (hhs x hx)) hq
    exact h1.2 H5 hwf5 hnd5 (lkDecStep_anti_base_c hsub4 hst5)
  · have hSafe5 : LkHandlesSafe H5 S [r3] :=
      hins S [] [] hfp0 (fun _ h => h) (fun _ h => nomatch h) trivial
    exact lkDecDropSafe_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (hSafe5 H5 hwf5 hnd5 (LkHeapExt.refl H5)).1

theorem rank1_whnfCoreH {Frame : Type} {InBound bud env oc lkenv v okV rt tc invH M Γext fl}
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e cr cp e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_whnf_core" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist1
  have hmemW : lean__tc_whnf_core_cached ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist1)
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_whnf_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfCoreSpec]
  exact cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemW
    (hcut.whnfCoreCached_ok hk hv hm hfp hSe hd heT hQ)

theorem rank1_infer_ltH {Frame : Type} {InBound bud env oc lkenv v okV rt tc invH M Γext fl}
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e eE m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ k' < k, invH H' Fr Δ lps k' m' ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist1
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist1)
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferSpec]
  exact cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
    (hcut.inferTypeCore_ok hk hv hm hfp hSe hd (fun _ => hlc) hpre hQ)

theorem rank1_infer_sort_ltH {Frame : Type} {InBound bud env oc lkenv v okV rt tc invH M Γext fl}
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e eE uE u' m Q} (hk : k ≤ fl)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hst : lkStripMData eE = .sort uE)
    (huL : lkLevelToVLevel lps uE = some u')
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ k' < k, invH H' Fr Δ lps k' m' ∧ LiveExprIn H' r (.sort (.succ uE))) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist1
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist1)
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferSpec]
  exact cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
    (hcut.inferTypeCore_sort_ok hk hm hfp hSe hd hst huL hQ)

theorem rank1_inferH {Frame : Type} {InBound bud env oc lkenv v okV rt tc invH M Γext fl}
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e eE m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) :=
  rank1_infer_ltH hcut hk hv hm hfp hSe hd hlc hpre fun ok r err H' m' hbr hm' h =>
    hQ ok r err H' m' hbr hm' fun hok => let ⟨hfr, _, _, _, hp⟩ := h hok; ⟨hfr, hp⟩

theorem rank1_checkH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lpsOld lps e lp eE m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lpsOld k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hdlp : LiveLpsIn H lp lps)
    (hcase : Δ = .empty ∨ lps = lpsOld) (hLvlB : LkExprLevelsBound InBound bud env lps v eE)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lpsOld k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_check" t4 tExpE
      (rt, tc, e, lp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist1
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist1)
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_check) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcCheckSpec, mUpd64, mWr64]
  obtain ⟨prevLp, R, hlp, hprevLive, hupd, hrest⟩ :=
    hs.inv_lparams H Fr Δ lpsOld lps lp k m hm hdlp hcase
  refine ⟨prevLp, R, hlp, fun m1 hm1 => ?_⟩
  have hm1' := hupd m1 hm1
  let S1 : BitVec 64 → Prop := HeapReach H (fun p => S p ∨ p = prevLp)
  have hfp1 : LiveFootprint H S1 :=
    liveFootprint_reach (hs.inv_noDangling hm1') fun p hp => hp.elim (hfp.2 p) (· ▸ hprevLive)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSe1 : S1 e := hSsub1 e hSe
  have hSp1 : S1 prevLp := TwoZoneReach.root (Or.inr rfl)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
    (hcut.inferTypeCore_plain hk hv hm1' hfp1 hSe1 hd (fun hc => by cases hc)
      ⟨fun _ => hLvlB, fun hc => by cases hc⟩ fun ok r err H2 m2 hbr2 hm2 hok => ?_)
  obtain ⟨curLp, R2, hlp2, hrest2⟩ := hrest H2 S1 k m2 hfp1 hSp1 hbr2.1 hm2
  refine ⟨curLp, R2, hlp2, fun m3 hm3 =>
    hQ ok r err H2 m3 (borrowStepH_anti hSsub1 hbr2) (hrest2 m3 hm3) fun h =>
      let ⟨hfr, hp⟩ := hok h; ⟨freshOwnedH_anti hSsub1 hfr, hp⟩⟩

theorem rank1_isDefEqH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist1
  have hmemC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist1)
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqSpec]
  refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
    (hcut.isDefEqCore_ok hk hv hm hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS hpair
      fun ok r err H1 m1 hbr1 hm1 hr => ?_); dsimp only
  cases ok
  · simp only [↓reduceIte]; exact hQ false false err H1 m1 hbr1 hm1 fun hc => by cases hc
  · simp only [Bool.true_eq_false, ↓reduceIte]; cases r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hQ true false 0#32 H1 m1 hbr1 hm1 fun _ hc => by cases hc
    · simp only [↓reduceIte]
      obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv_ptrs H1 Fr Δ lps k m1 hm1
      refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
      have hfp1 := liveFootprint_mono_on hfp hbr1.1
      have hdtE1 := liveExprIn_mono_on hbr1.1 hfp.1 hSt hdtE
      have hdsE1 := liveExprIn_mono_on hbr1.1 hfp.1 hSs hdsE
      ecall1 hs.psetInsert_ok H1 S Fr Δ lps k (st + 160#64) t tE s sE m1 _ hm1 hfp1
        hdtE1 hdsE1
        (Or.inl ⟨rfl, hv, t', s', A, ⟨tE, hdtE1, hlcT, hcohT, htrT⟩,
          ⟨sE, hdsE1, hlcS, hcohS, htrS⟩, hr rfl rfl⟩)
        fun (ins, ()) H2 m2 hbr2 hm2 => ?_
      dsimp only; have hbr12 := borrowStepH_trans hbr1 hbr2
      by_cases hi2 : ins = 2#32
      · rw [ite_eq_left hi2]
        exact fullFailH hs hm2 (liveFootprint_mono_on hfp hbr12.1)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H3 m3 hbr3 hm3 =>
            hQ false false ec H3 m3 (borrowStepH_trans hbr12 hbr3) hm3 fun hc => by cases hc
      · rw [ite_eq_right hi2]; exact hQ true true 0#32 H2 m2 hbr12 hm2 fun _ _ => hr rfl rfl

theorem rank1_isDefEqOffsetH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (_hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → r = 1#32 →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq_offset" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hdt : denVOfHC InBound bud env oc lkenv lps v H Δ t t' := ⟨tE, hdtE, hlcT, hcohT, htrT⟩
  have hds : denVOfHC InBound bud env oc lkenv lps v H Δ s s' := ⟨sE, hdsE, hlcS, hcohS, htrS⟩
  have hmem : lean__tc_is_def_eq_offset ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlist1
  have hmemC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlist1)
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq_offset) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqOffsetSpec]
  have hbody : ∀ m0, invH H Fr Δ lps k m0 →
      leanTcOffsetBody (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) rt tc t s Q m0 :=
    fun m0 hm0 => by
    dsimp only [leanTcOffsetBody]
    ecall1 hs.isNatSucc_sound H S Fr Δ lps k t tE m0 _ hv hm0 hfp hdtE
      fun rawPt H1 m1 hbr1 hm1 hpt => ?_
    refine fullAdoptTcOptResH hs hfp hbr1 hm1 (fun h0 => (hpt h0).1)
      (fun ec H' m' hbr' hm' => hQ false 0#32 ec H' m' hbr' hm' fun hc => by cases hc) ?_
      (fun hpt0 => ?_)
    · have hfp1 := liveFootprint_mono_on hfp hbr1.1
      have hdsE1 := liveExprIn_mono_on hbr1.1 hfp.1 hSs hdsE
      ecall1 hs.isNatSucc_sound H1 S Fr Δ lps k s sE m1 _ hv hm1 hfp1 hdsE1
        fun rawPs H2 m2 hbr2 hm2 hps => ?_
      have hbr12 := borrowStepH_trans hbr1 hbr2
      refine fullAdoptTcOptResH hs hfp hbr12 hm2
        (fun h0 => freshOwnedH_borrow_pre hbr1 (hps h0).1)
        (fun ec H' m' hbr' hm' => hQ false 0#32 ec H' m' hbr' hm' fun hc => by cases hc)
        (hQ true 2#32 0#32 H2 m2 hbr12 hm2 fun _ hc => by cases hc) (fun hps0 => ?_)
      have hfrPs := freshOwnedH_borrow_pre hbr1 (hps hps0).1
      ecall1 hs.dec_drop_ok H2 S Fr Δ lps k rawPs m2 _ hm2
        (liveFootprint_mono_on hfp hbr12.1) hfrPs.2.1 fun _ H3 m3 hst3 hm3 =>
          hQ true 2#32 0#32 H3 m3
            (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm2) (hs.inv_noDangling hm2)
              (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrPs hst3)
            hm3 fun _ hc => by cases hc
    · obtain ⟨hfrPt, hneSortT, hptFn⟩ := hpt hpt0
      rcases tcDefEqPairCastB_cases hmE hpair with ⟨Tt, htT, hsT, hcast⟩ | ⟨uE, _, rfl, _, _, _⟩
      · obtain ⟨pt', hdpt, hptT, htEq, hsuccT⟩ := hptFn t' Tt hdt htT
        have hfp1 := liveFootprint_mono_on hfp hbr1.1
        let S1 := HeapReach H1 (fun p => S p ∨ p = rawPt)
        have hfpS1 : LiveFootprint H1 S1 :=
          liveFootprint_reach (hs.inv_noDangling hm1) fun p hp =>
            hp.elim (hfp1.2 p) (· ▸ denVOfHC_liveObjAtH hdpt)
        have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hPtIn1 : S1 rawPt := TwoZoneReach.root (Or.inr rfl)
        have hdsE1 := liveExprIn_mono_on hbr1.1 hfp.1 hSs hdsE
        ecall1 hs.isNatSucc_sound H1 S1 Fr Δ lps k s sE m1 _ hv hm1 hfpS1 hdsE1
          fun rawPs H2 m2 hbr2 hm2 hps => ?_
        have hfrPt2 : FreshOwnedH H H2 S rawPt :=
          freshOwnedH_comp_borrow hfp hSsub1 hPtIn1 (hs.inv_wf hm2) (hs.inv_noDangling hm2)
            hfrPt hbr2
        have hbr12 : BorrowStepH S H H2 := borrowStepH_trans hbr1 (borrowStepH_anti hSsub1 hbr2)
        have hfp2 := liveFootprint_mono_on hfp hbr12.1
        refine fullAdoptTcOptResH hs hfpS1 hbr2 hm2 (fun h0 => (hps h0).1)
          (fun ec H' m' hbr' hm' => by
            have hfrPt' := freshOwnedH_comp_borrow hfp hSsub1 hPtIn1 (hs.inv_wf hm')
              (hs.inv_noDangling hm') hfrPt hbr'
            ecall1 hs.dec_drop_ok H' S Fr Δ lps k rawPt m' _ hm'
              (liveFootprint_mono_on hfp hfrPt'.1.1) hfrPt'.2.1 fun _ H3 m3 hst3 hm3 =>
                hQ false 0#32 ec H3 m3
                  (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm') (hs.inv_noDangling hm')
                    (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrPt' hst3)
                  hm3 fun hc => by cases hc)
          (by
            ecall1 hs.dec_drop_ok H2 S Fr Δ lps k rawPt m2 _ hm2 hfp2 hfrPt2.2.1
              fun _ H3 m3 hst3 hm3 =>
                hQ true 2#32 0#32 H3 m3
                  (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm2) (hs.inv_noDangling hm2)
                    (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrPt2 hst3)
                  hm3 fun _ hc => by cases hc)
          (fun hps0 => ?_)
        obtain ⟨hfrPs, hneSortS, hpsFn⟩ := hps hps0
        rcases hsT with ⟨Ts, hsTs⟩ | ⟨uE, _, rfl, _, _⟩
        · obtain ⟨ps', hdps, hpsT, hsEq, _⟩ :=
            hpsFn s' Ts (denVOfHC_mono_on hbr1.1 hfp.1 hSs hds) hsTs
          have hdpt2 := denVOfHC_mono_on hbr2.1 hfpS1.1 hPtIn1 hdpt
          obtain ⟨ptE, hdptE2, hlcPt, hcohPt, htrPt⟩ := hdpt2
          obtain ⟨psE, hdpsE2, hlcPs, hcohPs, htrPs⟩ := hdps
          have hfpS12 := liveFootprint_mono_on hfpS1 hbr2.1
          let S2 := HeapReach H2 (fun p => S1 p ∨ p = rawPs)
          have hfpS2 : LiveFootprint H2 S2 :=
            liveFootprint_reach (hs.inv_noDangling hm2) fun p hp =>
              hp.elim (hfpS12.2 p) (· ▸ liveExprIn_liveObjAtH hdpsE2)
          have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hPtIn2 : S2 rawPt := hS1sub2 rawPt hPtIn1
          have hPsIn2 : S2 rawPs := TwoZoneReach.root (Or.inr rfl)
          refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemC
            (hcut.isDefEqCore_ok hk hv hm2 hfpS2 hPtIn2 hPsIn2 hdptE2 hdpsE2 hlcPt hlcPs
              hcohPt hcohPs htrPt htrPs (tcDefEqPairCastB_of_typed hptT hpsT)
              fun ok eq err H3 m3 hbr3 hm3 heq => ?_)
          have hfrPs3 : FreshOwnedH H1 H3 S1 rawPs :=
            freshOwnedH_comp_borrow hfpS1 hS1sub2 hPsIn2 (hs.inv_wf hm3) (hs.inv_noDangling hm3)
              hfrPs hbr3
          have hfpS13 := liveFootprint_mono_on hfpS1 hfrPs3.1.1
          dsimp only; cases ok
          · simp only [↓reduceIte]
            ecall1 hs.dec_drop_ok H3 S1 Fr Δ lps k rawPs m3 _ hm3 hfpS13 hfrPs3.2.1
              fun _ H4 m4 hst4 hm4 => ?_
            have hbr14 : BorrowStepH S1 H1 H4 :=
              freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hm3) (hs.inv_noDangling hm3)
                (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrPs3 hst4
            have hfrPt4 := freshOwnedH_comp_borrow hfp hSsub1 hPtIn1 (hs.inv_wf hm4)
              (hs.inv_noDangling hm4) hfrPt hbr14
            ecall1 hs.dec_drop_ok H4 S Fr Δ lps k rawPt m4 _ hm4
              (liveFootprint_mono_on hfp hfrPt4.1.1) hfrPt4.2.1 fun _ H5 m5 hst5 hm5 =>
                hQ false 0#32 err H5 m5
                  (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm4) (hs.inv_noDangling hm4)
                    (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrPt4 hst5)
                  hm5 fun hc => by cases hc
          · simp only [Bool.true_eq_false, ↓reduceIte]
            ecall1 hs.dec_drop_ok H3 S1 Fr Δ lps k rawPs m3 _ hm3 hfpS13 hfrPs3.2.1
              fun _ H4 m4 hst4 hm4 => ?_
            have hbr14 : BorrowStepH S1 H1 H4 :=
              freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hm3) (hs.inv_noDangling hm3)
                (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrPs3 hst4
            have hfrPt4 := freshOwnedH_comp_borrow hfp hSsub1 hPtIn1 (hs.inv_wf hm4)
              (hs.inv_noDangling hm4) hfrPt hbr14
            ecall1 hs.dec_drop_ok H4 S Fr Δ lps k rawPt m4 _ hm4
              (liveFootprint_mono_on hfp hfrPt4.1.1) hfrPt4.2.1 fun _ H5 m5 hst5 hm5 =>
                hQ true (if eq then 1#32 else 0#32) 0#32 H5 m5
                  (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm4) (hs.inv_noDangling hm4)
                    (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrPt4 hst5) hm5 fun _ h1 => by
                  cases eq
                  · cases h1
                  · have hsuccEq := tcCast_defeq_offset_succ_sound hsuccT (heq rfl rfl)
                    exact hcast (hmE.metaCast.defeq_cast
                      (.trans htEq (.trans hsuccEq (.symm hsEq))) htT)
        · exact False.elim (hneSortS uE rfl)
      · exact False.elim (hneSortT uE rfl)
  ecall1 hs.isNatZero_sound H Fr Δ lps k t t' m _ hv hm hdt fun zt m1 hm1 hzt => ?_; dsimp only
  by_cases hz1 : zt ≠ 0#32
  · rw [ite_eq_left hz1]
    ecall1 hs.isNatZero_sound H Fr Δ lps k s s' m1 _ hv hm1 hds fun zs m2 hm2 hzs => ?_
    dsimp only
    by_cases hz2 : zs ≠ 0#32
    · rw [ite_eq_left hz2]
      refine hQ true 1#32 0#32 H m2 (borrowStepH_refl_c S H) hm2 fun _ _ => ?_
      have ht0 := hzt hz1; have hs0 := hzs hz2
      rcases hpair with ⟨htT, _⟩ | ⟨hsT, _⟩
      · rw [ht0, hs0]; rw [ht0] at htT; exact htT
      · rw [ht0, hs0]; rw [hs0] at hsT; exact hsT
    · rw [ite_eq_right hz2]; exact hbody m2 hm2
  · rw [ite_eq_right hz1]; exact hbody m1 hm1

theorem rank1_inferLitH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr k Δ lps e l m Q} (_hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hd : LiveExprIn H e (.lit l))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lit l) r) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_lit" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_lit ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist1
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_lit) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferLitSpec]
  have hmk : ∀ lit m2, invH H Fr Δ lps k m2 → LiveLitIn H lit l →
      cCall1 (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) "lk_lit_type" t2 i64 (rt, lit, ())
        (fun ty => mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) tc ty
          (fun ec m' => Q (false, 0#64, ec, ()) m') (fun v m' => Q (true, v, 0#32, ()) m')) m2 :=
    fun lit m2 hm2 hdlit => by
      ecall1 hs.litType_ok H S Fr Δ lps k lit l m2 _ hv hm2 hfp hdlit
        fun ty H1 m3 hbr1 hm3 hty => ?_
      exact fullAdoptExprH hs hm3 (liveFootprint_mono_on hfp hbr1.1)
        (fun ec H' m' hbr' hm' =>
          hQ false 0#64 ec H' m' (borrowStepH_trans hbr1 hbr') hm' fun hc => by cases hc)
        (fun hty0 => hQ true ty 0#32 H1 m3 hbr1 hm3 fun _ => hty hty0)
  ecall1 hs.ctorGet_ok H Fr Δ lps k e (.lit l) 0#32 m _ hm hd (by simp [lkExprNumObjFields])
    fun lit m1 hm1 _ _ hdlit _ _ _ _ _ _ _ _ _ _ => ?_
  have hlit : LiveLitIn H lit l := hdlit rfl l rfl
  ecall1 hs.tag_lit_ok H Fr Δ lps k lit l m1 _ hm1 hlit fun t m2 hm2 htNat _ => ?_; dsimp only
  by_cases ht0 : t = 0#32
  · rw [ite_eq_left ht0]; obtain ⟨n, rfl⟩ := htNat ht0
    ecall1 hs.ctorGet_litNat_ok H Fr Δ lps k lit n m2 _ hm2 hlit fun nv m3 hm3 hnv => ?_
    ecall1 hs.natSizeInBytes_ok H Fr Δ lps k nv n m3 _ hm3 hnv fun (nb, ()) m4 hm4 => ?_
    ecall1 hs.checkNatSize_ok H Fr Δ lps k nb m4 _ hm4 fun (ok, ()) m5 hm5 => ?_; dsimp only
    by_cases hok0 : ok = 0#32
    · rw [ite_eq_left hok0]
      exact fullErrCodeH hs hm5 hfp fun ec H' m' hbr' hm' =>
        hQ false 0#64 ec H' m' hbr' hm' fun hc => by cases hc
    · rw [ite_eq_right hok0]; exact hmk lit m5 hm5 hlit
  · rw [ite_eq_right ht0]; exact hmk lit m2 hm2 hlit

theorem rank2_whnfFvarH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    {H S Fr k Δ lps e cr cp e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_whnf_fvar" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf_fvar ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist1
  have hmemWC : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist1)
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_whnf_fvar) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfFvarSpec]
  ecall1 hs.lctxWhnfFvar_ok H S Fr Δ lps k e e' m _ hv hm hfp hd
    fun vP H1 m1 hbr1 hm1 hvP => ?_; dsimp only
  have hfp1 := liveFootprint_mono_on hfp hbr1.1
  by_cases hv0 : vP ≠ 0#64
  · rw [ite_eq_left hv0]
    obtain ⟨hfrV, hdV⟩ := hvP hv0
    let S1 := HeapReach H1 (fun p => S p ∨ p = vP)
    have hfpS1 : LiveFootprint H1 S1 :=
      liveFootprint_reach (hs.inv_noDangling hm1) fun p hp =>
        hp.elim (hfp1.2 p) (· ▸ denVOfHC_liveObjAtH hdV)
    have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hVIn1 : S1 vP := TwoZoneReach.root (Or.inr rfl)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmemWC
      (rank1_whnfCoreH hcut hk hv hm1 hfpS1 hVIn1 hdV heT fun ok r err H2 m2 hbr2 hm2 hr => ?_)
    have hbr12 : BorrowStepH S H H2 := borrowStepH_trans hbr1 (borrowStepH_anti hSsub1 hbr2)
    have hfrV2 := freshOwnedH_comp_borrow hfp hSsub1 hVIn1 (hs.inv_wf hm2) (hs.inv_noDangling hm2)
      hfrV hbr2
    cases ok
    · ecall1 hs.dec_drop_ok H2 S Fr Δ lps k vP m2 _ hm2 (liveFootprint_mono_on hfp hbr12.1)
        hfrV2.2.1 fun _ H3 m3 hst3 hm3 =>
          hQ false r err H3 m3
            (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm2) (hs.inv_noDangling hm2)
              (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrV2 hst3)
            hm3 fun hc => by cases hc
    · obtain ⟨hfrR, _, _, _, r', hdr', hdeq⟩ := hr rfl
      have hfp2 := liveFootprint_mono_on hfp hbr12.1
      let S2 := HeapReach H2 (fun p => S p ∨ p = r)
      have hfpS2 : LiveFootprint H2 S2 :=
        liveFootprint_reach (hs.inv_noDangling hm2) fun p hp =>
          hp.elim (hfp2.2 p) (· ▸ denVOfHC_liveObjAtH hdr')
      have hSafeVR : LkHandlesSafe H2 S [vP, r] :=
        hfrR.2.2 S [vP] [] hfp1 hSsub1 (fun _ hx => by simp at hx; subst hx; exact hVIn1)
          (lkHandlesSafe_singleton_of_fresh hfp hfrV)
      have hDropV : LkDecDropSafe H2 S2 vP := by
        have h0 := (hSafeVR H2 (hs.inv_wf hm2) (hs.inv_noDangling hm2) (LkHeapExt.refl H2)).1
        have hEq : (fun p => S p ∨ ∃ x ∈ [r], p = x) = (fun p => S p ∨ p = r) := by funext p; simp
        rwa [hEq] at h0
      ecall1 hs.dec_drop_ok H2 S2 Fr Δ lps k vP m2 _ hm2 hfpS2 hDropV fun _ H3 m3 hst3 hm3 => ?_
      have hfrR3 : FreshOwnedH H H3 S r :=
        freshOwnedH_drop_keep_other hfp (hs.inv_wf hm2) (hs.inv_noDangling hm2)
          (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrV hfrR hst3
      exact hQ true r err H3 m3 hfrR3.1 hm3 fun _ =>
        ⟨hfrR3, r', denVOfHC_mono_on hst3.1 hfpS2.1 (TwoZoneReach.root (Or.inr rfl)) hdr', hdeq⟩
  · rw [ite_eq_right hv0]
    have hd1 := denVOfHC_mono_on hbr1.1 hfp.1 hSe hd
    ecall1 hs.inc_ok H1 S Fr Δ lps k e m1 _ hm1 hfp1 (denVOfHC_liveObjAtH hd1)
      fun H2 m2 hbr2 hfrE hm2 =>
        hQ true e 0#32 H2 m2 (borrowStepH_trans hbr1 hbr2) hm2 fun _ =>
          ⟨freshOwnedH_borrow_pre hbr1 hfrE, e',
           denVOfHC_mono_on hbr2.1 hfp1.1 hSe hd1, heT⟩

private theorem whnfLoopH_sound_aux
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    (hprev : ∀ fl' < fl, TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl')
    (hredNat : ∀ {H S Fr fl' k' Δ lps e e' A m Q}, fl' < fl → k' ≤ fl' → okV lps →
      invH H Fr Δ lps k' m → LiveFootprint H S → S e →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k' m' →
        (ok = true → hv = true → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (ok, hv, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k' 4 0) "lean__tc_reduce_nat" t3 tExpOE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {H0 S Fr Δ lps e e' A Q} (hv : okV lps)
    (hfp0 : LiveFootprint H0 S) (hSe : S e)
    (hdV0 : denVOfHC InBound bud env oc lkenv lps v H0 Δ e e')
    (kOut k : Nat) (hkOut : kOut ≤ fl) (hk : k ≤ kOut) (mdOut : Nat)
    (hQ : ∀ ok r err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps kOut m' →
      (ok = true → FreshOwnedH H0 H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m')
    (H : LkHeapMap) (t : BitVec 64) (t' : VExpr) (m : Mem 64)
    (hfrT : FreshOwnedH H0 H S t)
    (hm : invH H Fr Δ lps k m) (hdt : denVOfHC InBound bud env oc lkenv lps v H Δ t t')
    (hdeq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' t' A) :
    leanTcWhnfLoop (lkTcFullStepPrev Γext (kBudget M kOut 2 mdOut - 1)) rt tc st pool e
      Q (k + 1) t m := by
  have htT := IsDefEqCastB.refl_r hdeq
  have hfp : LiveFootprint H S := liveFootprint_mono_on hfp0 hfrT.1.1
  let St := HeapReach H (fun p => S p ∨ p = t)
  have hfpSt : LiveFootprint H St :=
    liveFootprint_reach (hs.inv_noDangling hm) fun p hp =>
      hp.elim (hfp.2 p) (· ▸ denVOfHC_liveObjAtH hdt)
  have hSsubT : ∀ p, S p → St p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hTIn : St t := TwoZoneReach.root (Or.inr rfl)
  have hmemWC : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlist1)
  have hmemRN : lean__tc_reduce_nat ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlist1)
  have hltWC : kBudget M k 1 0 ≤ kBudget M kOut 2 mdOut - 1 := by
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact kBudget_sub1_rank (by omega) (Nat.zero_le M)
    · exact kBudget_sub1_fuel hlt (by omega) (Nat.zero_le M)
  dsimp only [leanTcWhnfLoop]
  refine cCall_fullRec_fn hltWC hmemWC
    (rank1_whnfCoreH hcut (Nat.le_trans hk hkOut) hv hm hfpSt hTIn hdt htT
      fun ok1 t1 err1 H1 m1 hbr1 hm1 ht1 => ?_)
  dsimp only; cases ok1
  · simp only [↓reduceIte]
    have hfrT1 := freshOwnedH_comp_borrow hfp0 hSsubT hTIn (hs.inv_wf hm1) (hs.inv_noDangling hm1)
      hfrT hbr1
    ecall1 hs.dec_drop_ok H1 S Fr Δ lps k t m1 _ hm1
      (liveFootprint_mono_on hfp0 hfrT1.1.1) hfrT1.2.1 fun _ H2 m2 hst2 hm2 =>
        hQ false 0#64 err1 H2 m2
          (freshOwnedH_drop_to_borrow hfp0 (hs.inv_wf hm1) (hs.inv_noDangling hm1)
            (hs.inv_wf hm2) (hs.inv_noDangling hm2) hfrT1 hst2)
          (hs.inv_mono hk hm2) fun hc => by cases hc
  · simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨hfrT1', k1, hk1lt, hm1k1, t1', hdt1, hdeq1⟩ := ht1 rfl
    have hdeqE1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' t1' A :=
      .trans hdeq hdeq1
    have hk1le : k1 ≤ kOut := Nat.le_trans (Nat.le_of_lt hk1lt) hk
    have hk1fl : k1 < fl := Nat.lt_of_lt_of_le hk1lt (Nat.le_trans hk hkOut)
    have hltRN : kBudget M k1 4 0 ≤ kBudget M kOut 2 mdOut - 1 :=
      kBudget_sub1_fuel (Nat.lt_of_lt_of_le hk1lt hk) (by omega) (Nat.zero_le M)
    have hfpSt1 := liveFootprint_mono_on hfpSt hbr1.1
    let S1 := HeapReach H1 (fun p => St p ∨ p = t1)
    have hfpS1 : LiveFootprint H1 S1 :=
      liveFootprint_reach (hs.inv_noDangling hm1k1) fun p hp =>
        hp.elim (hfpSt1.2 p) (· ▸ denVOfHC_liveObjAtH hdt1)
    have hStSub1 : ∀ p, St p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hT1In1 : S1 t1 := TwoZoneReach.root (Or.inr rfl)
    have hdrop2Err : ∀ Hx mx ec, BorrowStepH S1 H1 Hx → invH Hx Fr Δ lps k1 mx →
        cDec (lkTcFullStepPrev Γext (kBudget M kOut 2 mdOut - 1)) rt t1
          (cDec (lkTcFullStepPrev Γext (kBudget M kOut 2 mdOut - 1)) rt t
            (fun m' => Q (false, 0#64, ec, ()) m')) mx := fun Hx mx ec hbrx hmx => by
      have hfr1x := freshOwnedH_comp_borrow hfpSt hStSub1 hT1In1 (hs.inv_wf hmx)
        (hs.inv_noDangling hmx) hfrT1' hbrx
      ecall1 hs.dec_drop_ok Hx St Fr Δ lps k1 t1 mx _ hmx
        (liveFootprint_mono_on hfpSt hfr1x.1.1) hfr1x.2.1 fun _ Hy my hsty hmy => ?_
      have hbrHy := freshOwnedH_drop_to_borrow hfpSt (hs.inv_wf hmx) (hs.inv_noDangling hmx)
        (hs.inv_wf hmy) (hs.inv_noDangling hmy) hfr1x hsty
      have hfrTy := freshOwnedH_comp_borrow hfp0 hSsubT hTIn (hs.inv_wf hmy)
        (hs.inv_noDangling hmy) hfrT hbrHy
      ecall1 hs.dec_drop_ok Hy S Fr Δ lps k1 t my _ hmy
        (liveFootprint_mono_on hfp0 hfrTy.1.1) hfrTy.2.1 fun _ Hz mz hstz hmz =>
          hQ false 0#64 ec Hz mz
            (freshOwnedH_drop_to_borrow hfp0 (hs.inv_wf hmy) (hs.inv_noDangling hmy)
              (hs.inv_wf hmz) (hs.inv_noDangling hmz) hfrTy hstz)
            (hs.inv_mono hk1le hmz) fun hc => by cases hc
    refine cCall_fullRec_fn hltRN hmemRN
      (hredNat hk1fl (Nat.le_refl k1) hv hm1k1 hfpS1 hT1In1 hdt1 (IsDefEqCastB.refl_r hdeqE1)
        fun okN hvN vP errN H2 m2 hbr2 hm2 hv_ok => ?_)
    dsimp only; cases okN
    · simp only [↓reduceIte]; exact hdrop2Err H2 m2 errN hbr2 hm2
    · simp only [Bool.true_eq_false, ↓reduceIte]; cases hvN
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfpS12 := liveFootprint_mono_on hfpS1 hbr2.1
        have hdt12 := denVOfHC_mono_on hbr2.1 hfpS1.1 hT1In1 hdt1
        ecall1 hs.unfoldDef_sound H2 S1 Fr Δ lps k1 t1 t1' A m2 _ hv hm2 hfpS12 hdt12
          (IsDefEqCastB.refl_r hdeqE1) fun rawU H3 m3 hbr3 hm3 hnxt => ?_
        have hbr23 := borrowStepH_trans hbr2 hbr3
        refine fullAdoptTcOptResH hs hfpS1 hbr23 hm3
          (fun h0 => freshOwnedH_borrow_pre hbr2 (hnxt h0).1)
          (fun ec H' m' hbr' hm' => hdrop2Err H' m' ec hbr' hm') ?_ (fun hn0 => ?_)
        · have hfpS13 := liveFootprint_mono_on hfpS1 hbr23.1
          have hbr03S : BorrowStepH S H0 H3 :=
            borrowStepH_trans hfrT.1 (borrowStepH_anti hSsubT
              (borrowStepH_trans hbr1 (borrowStepH_anti hStSub1 hbr23)))
          have hdV3 := denVOfHC_mono_on hbr03S.1 hfp0.1 hSe hdV0
          have hdt13 := denVOfHC_mono_on hbr23.1 hfpS1.1 hT1In1 hdt1
          ecall1 hs.mapInsert_ok H3 S1 Fr Δ lps k1 (st + 112#64) e hdV3.choose t1 hdt13.choose
            m3 _ hm3 hfpS13 hdV3.choose_spec.1 hdt13.choose_spec.1
            (Or.inr (Or.inr ⟨Or.inr rfl, hv, e', t1', A, hdV3, hdt13, hdeqE1⟩))
            fun (ins, ()) H4 m4 hbr4 hm4 => ?_
          have hbr24 := borrowStepH_trans hbr23 hbr4
          dsimp only; by_cases hi2 : ins = 2#32
          · rw [ite_eq_left hi2]
            exact fullFailH hs hm4 (liveFootprint_mono_on hfpS1 hbr24.1)
              (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H5' m5 hbr5' hm5 =>
                hdrop2Err H5' m5 ec (borrowStepH_trans hbr24 hbr5') hm5
          · rw [ite_eq_right hi2]
            have hfr14 := freshOwnedH_comp_borrow hfpSt hStSub1 hT1In1 (hs.inv_wf hm4)
              (hs.inv_noDangling hm4) hfrT1' hbr24
            have hbr04S := borrowStepH_trans hfrT.1
              (borrowStepH_anti hSsubT (borrowStepH_trans hbr1 (borrowStepH_anti hStSub1 hbr24)))
            have hfp4S := liveFootprint_mono_on hfp0 hbr04S.1
            have hdt14 := denVOfHC_mono_on hbr24.1 hfpS1.1 hT1In1 hdt1
            let Sr := HeapReach H4 (fun p => S p ∨ p = t1)
            have hfpSr : LiveFootprint H4 Sr :=
              liveFootprint_reach (hs.inv_noDangling hm4) fun p hp =>
                hp.elim (hfp4S.2 p) (· ▸ denVOfHC_liveObjAtH hdt14)
            have hSafeTT1 : LkHandlesSafe H4 S [t, t1] :=
              hfr14.2.2 S [t] [] hfp hSsubT (fun _ hx => by simp at hx; subst hx; exact hTIn)
                (lkHandlesSafe_singleton_of_fresh hfp0 hfrT)
            have hDropT : LkDecDropSafe H4 Sr t := by
              have h0 := (hSafeTT1 H4 (hs.inv_wf hm4) (hs.inv_noDangling hm4) (LkHeapExt.refl H4)).1
              have hEq : (fun p => S p ∨ ∃ x ∈ [t1], p = x) = (fun p => S p ∨ p = t1) := by
                funext p; simp
              rwa [hEq] at h0
            ecall1 hs.dec_drop_ok H4 Sr Fr Δ lps k1 t m4 _ hm4 hfpSr hDropT
              fun _ H5 m5 hst5 hm5 => ?_
            have hfrOut := freshOwnedH_drop_keep_other hfp0 (hs.inv_wf hm4) (hs.inv_noDangling hm4)
              (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrT hfr14 hst5
            exact hQ true t1 0#32 H5 m5 hfrOut.1 (hs.inv_mono hk1le hm5) fun _ =>
              ⟨hfrOut, t1', denVOfHC_mono_on hst5.1 hfpSr.1 (TwoZoneReach.root (Or.inr rfl)) hdt14,
               hdeqE1⟩
        · obtain ⟨hfrU0, nxt', hdnxt, hdeqn⟩ := hnxt hn0
          have hfrU := freshOwnedH_borrow_pre hbr2 hfrU0
          obtain ⟨flV, Rfl, hmfl, hfle, hupd⟩ := hs.inv_fuel H3 Fr Δ lps k1 m3 hm3
          refine ⟨flV, Rfl, hmfl, ?_⟩
          by_cases hfl0 : flV = 0#64
          · rw [ite_eq_left hfl0]
            have hfpS13 := liveFootprint_mono_on hfpS1 hbr23.1
            let S3u := HeapReach H3 (fun p => S1 p ∨ p = rawU)
            have hfpS3u : LiveFootprint H3 S3u :=
              liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
                hp.elim (hfpS13.2 p) (· ▸ denVOfHC_liveObjAtH hdnxt)
            refine fullFailH hs hm3 hfpS3u (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              fun ec H4' m4 hbr4' hm4 => ?_
            have hfrU4 := freshOwnedH_comp_borrow hfpS1
              (fun _ hp => TwoZoneReach.root (Or.inl hp)) (TwoZoneReach.root (Or.inr rfl))
              (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrU hbr4'
            ecall1 hs.dec_drop_ok H4' S1 Fr Δ lps k1 rawU m4 _ hm4
              (liveFootprint_mono_on hfpS1 hfrU4.1.1) hfrU4.2.1 fun _ H5 m5 hst5 hm5 =>
                hdrop2Err H5 m5 ec
                  (freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hm4) (hs.inv_noDangling hm4)
                    (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrU4 hst5) hm5
          · rw [ite_eq_right hfl0]; intro m4 hm4
            cases k with
            | zero => omega
            | succ k' =>
              have hm4k : invH H3 Fr Δ lps k' m4 := hs.inv_mono (by omega) (hupd hfl0 m4 hm4)
              have hbr03S := borrowStepH_trans hfrT.1
                (borrowStepH_anti hSsubT (borrowStepH_trans hbr1 (borrowStepH_anti hStSub1 hbr23)))
              have hfp3S := liveFootprint_mono_on hfp0 hbr03S.1
              have hfr13 := freshOwnedH_comp_borrow hfpSt hStSub1 hT1In1 (hs.inv_wf hm4k)
                (hs.inv_noDangling hm4k) hfrT1' hbr23
              let Su1 := HeapReach H3 (fun p => S p ∨ p = t1 ∨ p = rawU)
              have hdt13 := denVOfHC_mono_on hbr23.1 hfpS1.1 hT1In1 hdt1
              have hfpSu1 : LiveFootprint H3 Su1 :=
                liveFootprint_reach (hs.inv_noDangling hm4k) fun p hp => by
                  rcases hp with hSp | rfl | rfl
                  · exact hfp3S.2 p hSp
                  · exact denVOfHC_liveObjAtH hdt13
                  · exact denVOfHC_liveObjAtH hdnxt
              have hSafeTT1U : LkHandlesSafe H3 S [t, t1, rawU] := by
                have h1 : LkHandlesSafe H1 S [t, t1] :=
                  hfrT1'.2.2 S [t] [] hfp hSsubT (fun _ hx => by simp at hx; subst hx; exact hTIn)
                    (lkHandlesSafe_singleton_of_fresh hfp0 hfrT)
                exact hfrU.2.2 S [t, t1] []
                  (liveFootprint_mono_on hfp (LkHeapLeOn.anti hSsubT hbr1.1))
                  (fun p hp => hStSub1 p (hSsubT p hp))
                  (fun x hx => by
                    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with h1 | h2
                    · rw [h1]; exact hStSub1 t hTIn
                    · rw [h2]; exact hT1In1) h1
              have hDropT3 : LkDecDropSafe H3 Su1 t := by
                have h0 := (hSafeTT1U H3 (hs.inv_wf hm4k) (hs.inv_noDangling hm4k)
                  (LkHeapExt.refl H3)).1
                have hEq : (fun p => S p ∨ ∃ x ∈ [t1, rawU], p = x) =
                    (fun p => S p ∨ p = t1 ∨ p = rawU) := by funext p; simp
                rwa [hEq] at h0
              ecall1 hs.dec_drop_ok H3 Su1 Fr Δ lps k' t m4 _ hm4k hfpSu1 hDropT3
                fun _ H4 m5 hst4 hm5 => ?_
              ecall1 hs.dec_scalar_ok H4 Fr Δ lps k' m5 _ hm5 fun _ m6 hm6 => ?_
              have hdnxt4 := denVOfHC_mono_on hst4.1 hfpSu1.1
                (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdnxt
              have hfp4S := liveFootprint_mono_on hfp3S
                (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst4.1)
              let Su2 := HeapReach H4 (fun p => S p ∨ p = rawU)
              have hfpSu2 : LiveFootprint H4 Su2 :=
                liveFootprint_reach (hs.inv_noDangling hm6) fun p hp =>
                  hp.elim (hfp4S.2 p) (· ▸ denVOfHC_liveObjAtH hdnxt4)
              have hSafeT1U4 : LkHandlesSafe H4 S [t1, rawU] := by
                have h0 := hSafeTT1U H3 (hs.inv_wf hm4k) (hs.inv_noDangling hm4k)
                  (LkHeapExt.refl H3)
                have hEq : (fun p => S p ∨ ∃ x ∈ [t1, rawU], p = x) =
                    (fun p => S p ∨ p = t1 ∨ p = rawU) := by funext p; simp
                exact h0.2 H4 (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                  (by rwa [hEq])
              have hDropT14 : LkDecDropSafe H4 Su2 t1 := by
                have h0 := (hSafeT1U4 H4 (hs.inv_wf hm6) (hs.inv_noDangling hm6)
                  (LkHeapExt.refl H4)).1
                have hEq : (fun p => S p ∨ ∃ x ∈ [rawU], p = x) = (fun p => S p ∨ p = rawU) := by
                  funext p; simp
                rwa [hEq] at h0
              ecall1 hs.dec_drop_ok H4 Su2 Fr Δ lps k' t1 m6 _ hm6 hfpSu2 hDropT14
                fun _ H5 m7 hst5 hm7 => ?_
              have hfrU5 : FreshOwnedH H0 H5 S rawU :=
                freshOwnedH_drop2_keep3 hfp0 (hs.inv_wf hm4k) (hs.inv_noDangling hm4k)
                  (hs.inv_wf hm6) (hs.inv_noDangling hm6) (hs.inv_wf hm7) (hs.inv_noDangling hm7)
                  hfrT hfrT1' hfrU hst4 hst5
              exact whnfLoopH_sound_aux hs hcut hprev hredNat hv hfp0 hSe hdV0 kOut k' hkOut
                (Nat.le_of_succ_le hk) mdOut hQ H5 rawU nxt' m7 hfrU5 hm7
                (denVOfHC_mono_on hst5.1 hfpSu2.1 (TwoZoneReach.root (Or.inr rfl)) hdnxt4)
                (.trans hdeqE1 hdeqn)
      · simp only [↓reduceIte]; obtain ⟨hfrV, v', hdv, hdeqv⟩ := hv_ok rfl rfl
        have hfpS12 := liveFootprint_mono_on hfpS1 hbr2.1
        have hbr02S := borrowStepH_trans hfrT.1
          (borrowStepH_anti hSsubT (borrowStepH_trans hbr1 (borrowStepH_anti hStSub1 hbr2)))
        have hdV2 := denVOfHC_mono_on hbr02S.1 hfp0.1 hSe hdV0
        let S2v := HeapReach H2 (fun p => S1 p ∨ p = vP)
        have hfpS2v : LiveFootprint H2 S2v :=
          liveFootprint_reach (hs.inv_noDangling hm2) fun p hp =>
            hp.elim (hfpS12.2 p) (· ▸ denVOfHC_liveObjAtH hdv)
        have hS1sub2v : ∀ p, S1 p → S2v p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hVIn2v : S2v vP := TwoZoneReach.root (Or.inr rfl)
        ecall1 hs.mapInsert_ok H2 S2v Fr Δ lps k1 (st + 112#64) e hdV2.choose vP hdv.choose m2 _
          hm2 hfpS2v hdV2.choose_spec.1 hdv.choose_spec.1
          (Or.inr (Or.inr ⟨Or.inr rfl, hv, e', v', A, hdV2, hdv, .trans hdeqE1 hdeqv⟩))
          fun (ins, ()) H3 m3 hbr3 hm3 => ?_
        have hfrV3 := freshOwnedH_comp_borrow hfpS1 hS1sub2v hVIn2v (hs.inv_wf hm3)
          (hs.inv_noDangling hm3) hfrV hbr3
        have hbr23 := borrowStepH_trans hbr2 (borrowStepH_anti hS1sub2v hbr3)
        dsimp only; by_cases hi2 : ins = 2#32
        · rw [ite_eq_left hi2]
          refine fullFailH hs hm3 (liveFootprint_mono_on hfpS2v hbr3.1)
            (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H4' m4 hbr4' hm4 => ?_
          have hfrV4 := freshOwnedH_comp_borrow hfpS1 hS1sub2v hVIn2v (hs.inv_wf hm4)
            (hs.inv_noDangling hm4) hfrV (borrowStepH_trans hbr3 hbr4')
          ecall1 hs.dec_drop_ok H4' S1 Fr Δ lps k1 vP m4 _ hm4
            (liveFootprint_mono_on hfpS1 hfrV4.1.1) hfrV4.2.1 fun _ H5 m5 hst5 hm5 =>
              hdrop2Err H5 m5 ec
                (freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hm4) (hs.inv_noDangling hm4)
                  (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrV4 hst5) hm5
        · rw [ite_eq_right hi2]
          have hdv3 := denVOfHC_mono_on hbr3.1 hfpS2v.1 hVIn2v hdv
          have hbr03S := borrowStepH_trans hfrT.1
            (borrowStepH_anti hSsubT (borrowStepH_trans hbr1 (borrowStepH_anti hStSub1 hbr23)))
          have hfp3S := liveFootprint_mono_on hfp0 hbr03S.1
          have hdt3 := denVOfHC_mono_on
            (borrowStepH_trans hbr1 (borrowStepH_anti hStSub1 hbr23)).1 hfpSt.1 hTIn hdt
          let Sv1 := HeapReach H3 (fun p => S p ∨ p = t ∨ p = vP)
          have hfpSv1 : LiveFootprint H3 Sv1 :=
            liveFootprint_reach (hs.inv_noDangling hm3) fun p hp => by
              rcases hp with hSp | rfl | rfl
              · exact hfp3S.2 p hSp
              · exact denVOfHC_liveObjAtH hdt3
              · exact denVOfHC_liveObjAtH hdv3
          have hSafeT1TV : LkHandlesSafe H3 S [t1, t, vP] := by
            have h1 : LkHandlesSafe H1 S [t1, t] :=
              hfrT1'.2.2 S [] [t] hfp hSsubT (fun _ hx => by simp at hx; subst hx; exact hTIn)
                (lkHandlesSafe_singleton_of_fresh hfp0 hfrT)
            exact hfrV3.2.2 S [t1, t] []
              (liveFootprint_mono_on hfp (LkHeapLeOn.anti hSsubT hbr1.1))
              (fun p hp => hStSub1 p (hSsubT p hp))
              (fun x hx => by
                simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with h1 | h2
                · rw [h1]; exact hT1In1
                · rw [h2]; exact hStSub1 t hTIn) h1
          have hDropT13 : LkDecDropSafe H3 Sv1 t1 := by
            have h0 := (hSafeT1TV H3 (hs.inv_wf hm3) (hs.inv_noDangling hm3) (LkHeapExt.refl H3)).1
            have hEq : (fun p => S p ∨ ∃ x ∈ [t, vP], p = x) =
                (fun p => S p ∨ p = t ∨ p = vP) := by funext p; simp
            rwa [hEq] at h0
          ecall1 hs.dec_drop_ok H3 Sv1 Fr Δ lps k1 t1 m3 _ hm3 hfpSv1 hDropT13
            fun _ H4 m4 hst4 hm4 => ?_
          have hdv4 := denVOfHC_mono_on hst4.1 hfpSv1.1
            (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdv3
          have hfp4S := liveFootprint_mono_on hfp3S
            (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst4.1)
          let Sv2 := HeapReach H4 (fun p => S p ∨ p = vP)
          have hfpSv2 : LiveFootprint H4 Sv2 :=
            liveFootprint_reach (hs.inv_noDangling hm4) fun p hp =>
              hp.elim (hfp4S.2 p) (· ▸ denVOfHC_liveObjAtH hdv4)
          have hSafeTV4 : LkHandlesSafe H4 S [t, vP] := by
            have h0 := hSafeT1TV H3 (hs.inv_wf hm3) (hs.inv_noDangling hm3) (LkHeapExt.refl H3)
            have hEq : (fun p => S p ∨ ∃ x ∈ [t, vP], p = x) =
                (fun p => S p ∨ p = t ∨ p = vP) := by funext p; simp
            exact h0.2 H4 (hs.inv_wf hm4) (hs.inv_noDangling hm4) (by rwa [hEq])
          have hDropT4 : LkDecDropSafe H4 Sv2 t := by
            have h0 := (hSafeTV4 H4 (hs.inv_wf hm4) (hs.inv_noDangling hm4) (LkHeapExt.refl H4)).1
            have hEq : (fun p => S p ∨ ∃ x ∈ [vP], p = x) = (fun p => S p ∨ p = vP) := by
              funext p; simp
            rwa [hEq] at h0
          ecall1 hs.dec_drop_ok H4 Sv2 Fr Δ lps k1 t m4 _ hm4 hfpSv2 hDropT4
            fun _ H5 m5 hst5 hm5 => ?_
          have hfrV5 := freshOwnedH_drop2_keep3_rev hfp0 (hs.inv_wf hm3) (hs.inv_noDangling hm3)
            (hs.inv_wf hm4) (hs.inv_noDangling hm4) (hs.inv_wf hm5) (hs.inv_noDangling hm5)
            hfrT hfrT1' hfrV3 hst4 hst5
          exact hQ true vP 0#32 H5 m5 hfrV5.1 (hs.inv_mono hk1le hm5) fun _ =>
            ⟨hfrV5, v', denVOfHC_mono_on hst5.1 hfpSv2.1 (TwoZoneReach.root (Or.inr rfl)) hdv4,
             .trans hdeqE1 hdeqv⟩
termination_by k

theorem rank2_whnfH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hcut : TcFuelCutAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl)
    (hprev : ∀ fl' < fl, TcFullCicAtH Frame InBound bud env oc lkenv v okV rt tc invH M Γext fl')
    (hredNat : ∀ {H S Fr fl' k' Δ lps e e' A m Q}, fl' < fl → k' ≤ fl' → okV lps →
      invH H Fr Δ lps k' m → LiveFootprint H S → S e →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k' m' →
        (ok = true → hv = true → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (ok, hv, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k' 4 0) "lean__tc_reduce_nat" t3 tExpOE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e eE e' A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hdE : LiveExprIn H e eE) (hlc : lkExprLC eE)
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ eE)
    (htrE : TrExprS env lkenv lps Δ eE e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist1
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns := lkTcFullRecMod_mem_core hmem
  have hdV : denVOfHC InBound bud env oc lkenv lps v H Δ e e' := ⟨eE, hdE, hlc, hcoh, htrE⟩
  have hpos := kBudget_pos M k 2 (lkMDataDepth eE)
  rw [show kBudget M k 2 (lkMDataDepth eE) = (kBudget M k 2 (lkMDataDepth eE) - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_whnf) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfSpec]
  obtain ⟨err0, R0, hme0⟩ := hs.inv_err H Fr Δ lps k m hm
  refine ⟨err0, R0, hme0, ?_⟩; dsimp only
  by_cases herr0 : err0 ≠ 0#32
  · rw [ite_eq_left herr0]
    exact hQ false 0#64 err0 H m (borrowStepH_refl_c S H) hm fun hc => by cases hc
  · rw [ite_eq_right herr0]
    ecall1 hs.tag_ok H Fr Δ lps k e eE m _ hm hdE fun tag m1 hm1 _ hmdTag _ _ _ _ _ _ _ _ _ => ?_
    dsimp only
    have hafter : ∀ m2, invH H Fr Δ lps k m2 →
        leanTcWhnfAfterFvar (lkTcFullStepPrev Γext (kBudget M k 2 (lkMDataDepth eE) - 1))
          rt tc e tag Q m2 := fun m2 hm2 => by
      dsimp only [leanTcWhnfAfterFvar]
      ecall1 hs.syncEnv_ok H Fr Δ lps k m2 _ hm2 fun m3 hm3 => ?_
      obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv_ptrs H Fr Δ lps k m3 hm3
      refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
      ecall1 hs.mapFind_whnf_sound H S Fr Δ lps k (st + 112#64) e e' A m3 _ hv hm3 hfp
        (Or.inr rfl) hdV heT fun hit H4 m4 hbr4 hm4 hhit => ?_; dsimp only
      have hfp4 := liveFootprint_mono_on hfp hbr4.1
      by_cases h2' : hit = 2#64
      · rw [ite_eq_left h2']
        exact fullFailH hs hm4 hfp4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun ec H5 m5 hbr5 hm5 =>
            hQ false 0#64 ec H5 m5 (borrowStepH_trans hbr4 hbr5) hm5 fun hc => by cases hc
      · rw [ite_eq_right h2']; by_cases hh0 : hit ≠ 0#64
        · rw [ite_eq_left hh0]; obtain ⟨r', hdr', hdeq'⟩ := hhit h2' hh0
          let Sh := HeapReach H4 (fun p => S p ∨ p = hit)
          have hfpSh : LiveFootprint H4 Sh :=
            liveFootprint_reach (hs.inv_noDangling hm4) fun p hp =>
              hp.elim (hfp4.2 p) (· ▸ denVOfHC_liveObjAtH hdr')
          have hSsubH : ∀ p, S p → Sh p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          ecall1 hs.inc_ok H4 Sh Fr Δ lps k hit m4 _ hm4 hfpSh (denVOfHC_liveObjAtH hdr')
            fun H5 m5 hbr5 hfrH hm5 =>
              hQ true hit 0#32 H5 m5 (borrowStepH_trans hbr4 (borrowStepH_anti hSsubH hbr5)) hm5
                fun _ =>
                  ⟨freshOwnedH_borrow_pre hbr4 (freshOwnedH_anti hSsubH hfrH), r',
                   denVOfHC_mono_on hbr5.1 hfpSh.1 (TwoZoneReach.root (Or.inr rfl)) hdr', hdeq'⟩
        · rw [ite_eq_right hh0]
          have hdV4 := denVOfHC_mono_on hbr4.1 hfp.1 hSe hdV
          have hrunLoop : ∀ H5 m5, BorrowStepH S H H5 → invH H5 Fr Δ lps k m5 →
              cInc (lkTcFullStepPrev Γext (kBudget M k 2 (lkMDataDepth eE) - 1)) e
                (fun m6 => ∃ n, leanTcWhnfLoop
                  (lkTcFullStepPrev Γext (kBudget M k 2 (lkMDataDepth eE) - 1))
                  rt tc st pool e Q n e m6) m5 := fun H5 m5 hbr5 hm5 => by
            have hfp5 := liveFootprint_mono_on hfp hbr5.1
            have hdV5 := denVOfHC_mono_on hbr5.1 hfp.1 hSe hdV
            ecall1 hs.inc_ok H5 S Fr Δ lps k e m5 _ hm5 hfp5 (denVOfHC_liveObjAtH hdV5)
              fun H6 m6 hbr6 hfrE hm6 =>
                ⟨k + 1, whnfLoopH_sound_aux hs hcut hprev hredNat hv hfp hSe hdV k k hk
                  (Nat.le_refl k) (lkMDataDepth eE) hQ H6 e e' m6
                  (freshOwnedH_borrow_pre hbr5 hfrE) hm6
                  (denVOfHC_mono_on hbr6.1 hfp5.1 hSe hdV5) heT⟩
          obtain ⟨hooks, Rhk, hmhk⟩ := hs.inv_hooks H4 Fr Δ lps k m4 hm4
          refine ⟨hooks, Rhk, hmhk, ?_⟩; dsimp only
          by_cases hhk : hooks ≠ 0#64 ∧ tag = 5#32
          · rw [ite_eq_left hhk]
            ecall1 hs.accel_sound H4 S Fr Δ lps k e e' A m4 _ hv hm4 hfp4 hdV4 heT
              fun rawA H5 m5 hbr5 hm5 har => ?_
            have hbr45 := borrowStepH_trans hbr4 hbr5
            refine fullAdoptTcOptResH hs hfp hbr45 hm5
              (fun h0 => freshOwnedH_borrow_pre hbr4 (har h0).1)
              (fun ec H' m' hbr' hm' => hQ false 0#64 ec H' m' hbr' hm' fun hc => by cases hc)
              (hrunLoop H5 m5 hbr45 hm5) (fun har0 => ?_)
            obtain ⟨hfrA0, r', hdr', hdeq'⟩ := har har0
            have hfrA := freshOwnedH_borrow_pre hbr4 hfrA0
            have hfp5 := liveFootprint_mono_on hfp hbr45.1
            let Sa := HeapReach H5 (fun p => S p ∨ p = rawA)
            have hfpSa : LiveFootprint H5 Sa :=
              liveFootprint_reach (hs.inv_noDangling hm5) fun p hp =>
                hp.elim (hfp5.2 p) (· ▸ denVOfHC_liveObjAtH hdr')
            have hSsubA : ∀ p, S p → Sa p := fun _ hp => TwoZoneReach.root (Or.inl hp)
            have hAIn : Sa rawA := TwoZoneReach.root (Or.inr rfl)
            have hdV5 := denVOfHC_mono_on hbr45.1 hfp.1 hSe hdV
            ecall1 hs.mapInsert_ok H5 Sa Fr Δ lps k (st + 112#64) e eE rawA hdr'.choose m5 _ hm5
              hfpSa (liveExprIn_mono_on hbr45.1 hfp.1 hSe hdE) hdr'.choose_spec.1
              (Or.inr (Or.inr ⟨Or.inr rfl, hv, e', r', A, hdV5, hdr', hdeq'⟩))
              fun (ins, ()) H6 m6 hbr6 hm6 => ?_
            have hfrA6 := freshOwnedH_comp_borrow hfp hSsubA hAIn (hs.inv_wf hm6)
              (hs.inv_noDangling hm6) hfrA hbr6
            dsimp only; by_cases hi2 : ins = 2#32
            · rw [ite_eq_left hi2]
              refine fullFailH hs hm6 (liveFootprint_mono_on hfpSa hbr6.1)
                (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H7' m7 hbr7' hm7 => ?_
              have hfrA7 := freshOwnedH_comp_borrow hfp hSsubA hAIn (hs.inv_wf hm7)
                (hs.inv_noDangling hm7) hfrA (borrowStepH_trans hbr6 hbr7')
              ecall1 hs.dec_drop_ok H7' S Fr Δ lps k rawA m7 _ hm7
                (liveFootprint_mono_on hfp hfrA7.1.1) hfrA7.2.1 fun _ H8 m8 hst8 hm8 =>
                  hQ false 0#64 ec H8 m8
                    (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm7) (hs.inv_noDangling hm7)
                      (hs.inv_wf hm8) (hs.inv_noDangling hm8) hfrA7 hst8)
                    hm8 fun hc => by cases hc
            · rw [ite_eq_right hi2]
              exact hQ true rawA 0#32 H6 m6 hfrA6.1 hm6 fun _ =>
                ⟨hfrA6, r', denVOfHC_mono_on hbr6.1 hfpSa.1 hAIn hdr', hdeq'⟩
          · rw [ite_eq_right hhk]; exact hrunLoop H4 m4 hbr4 hm4
    by_cases heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 9#32
    · rw [ite_eq_left heasy]
      ecall1 hs.inc_ok H S Fr Δ lps k e m1 _ hm1 hfp (liveExprIn_liveObjAtH hdE)
        fun H2 m2 hbr2 hfrE hm2 =>
          hQ true e 0#32 H2 m2 hbr2 hm2 fun _ =>
            ⟨hfrE, e', denVOfHC_mono_on hbr2.1 hfp.1 hSe hdV, heT⟩
    · rw [ite_eq_right heasy]; by_cases hmd : tag = 10#32
      · rw [ite_eq_left hmd]; obtain ⟨md, ch, rfl⟩ := hmdTag hmd
        have htrCh : TrExprS env lkenv lps Δ ch e' := tc_whnf_mdata_sound htrE
        ecall1 hs.ctorGet_ok H Fr Δ lps k e (.mdata md ch) 1#32 m1 _ hm1 hdE
          (by simp [lkExprNumObjFields])
          fun chP m2 hm2 hchS _ _ hch _ _ _ _ _ _ _ _ _ => ?_
        have hdCh := hch rfl md ch rfl
        have hSch : S chP := hchS hfp.1 hSe
        exact cCall_fullRec_fn (kBudget_sub1_md (Nat.lt_succ_self _)) hmemW
          (rank2_whnfH hs hcut hprev hredNat hk hv hm2 hfp hSch hdCh hlc hcoh.2 htrCh heT hQ)
      · rw [ite_eq_right hmd]; by_cases hfv : tag = 1#32
        · rw [ite_eq_left hfv]
          ecall1 hs.isLetFvar_ok H Fr Δ lps k e eE m1 _ hm1 hdE fun (il, ()) m2 hm2 => ?_
          dsimp only
          by_cases hil : il = 0#32
          · rw [ite_eq_left hil]
            ecall1 hs.inc_ok H S Fr Δ lps k e m2 _ hm2 hfp (liveExprIn_liveObjAtH hdE)
              fun H3 m3 hbr3 hfrE hm3 =>
                hQ true e 0#32 H3 m3 hbr3 hm3 fun _ =>
                  ⟨hfrE, e', denVOfHC_mono_on hbr3.1 hfp.1 hSe hdV, heT⟩
          · rw [ite_eq_right hil]; exact hafter m2 hm2
        · rw [ite_eq_right hfv]; exact hafter m1 hm1
termination_by lkMDataDepth eE
decreasing_by
  simp only [*, lkMDataDepth]; omega

/-- Fast-path `lean__tc_whnf` on `.sort uE`: hits `tag = 3#32` (`heasy`) immediately with zero
typing assumption! -/
theorem rank2_whnf_sortH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    {H S Fr k Δ lps e uE m Q} (_hk : k ≤ fl)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hdE : LiveExprIn H e (.sort uE))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.sort uE)) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_whnf" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlist1
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_whnf) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfSpec]
  obtain ⟨err0, R0, hme0⟩ := hs.inv_err H Fr Δ lps k m hm
  refine ⟨err0, R0, hme0, ?_⟩; dsimp only
  by_cases herr0 : err0 ≠ 0#32
  · rw [ite_eq_left herr0]
    exact hQ false 0#64 err0 H m (borrowStepH_refl_c S H) hm fun hc => by cases hc
  · rw [ite_eq_right herr0]
    ecall1 hs.tag_ok H Fr Δ lps k e (.sort uE) m _ hm hdE
      fun tag m1 hm1 _ h10 h6 h7 h8 h5 h11 h4 h1 h9 hdisj => ?_; dsimp only
    have ht3 : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 9#32 := by
      rcases hdisj with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          ⟨_, _, _, _, _, hc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · obtain ⟨_, _, hc⟩ := h4 rfl; cases hc
      · obtain ⟨_, _, _, _, hc⟩ := h6 rfl; cases hc
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · obtain ⟨_, _, hc⟩ := h10 rfl; cases hc
      · obtain ⟨_, hc⟩ := h1 rfl; cases hc
      · obtain ⟨_, _, _, hc⟩ := h11 rfl; cases hc
      · obtain ⟨_, _, hc⟩ := h5 rfl; cases hc
      · cases hc
    rw [ite_eq_left ht3]
    ecall1 hs.inc_ok H S Fr Δ lps k e m1 _ hm1 hfp (liveExprIn_liveObjAtH hdE)
      fun H2 m2 hbr2 hfrE hm2 =>
        hQ true e 0#32 H2 m2 hbr2 hm2 fun _ =>
          ⟨hfrE, liveExprIn_mono_on hbr2.1 hfp.1 hSe hdE⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 TcLowerCicInvH
#assert_std3 fullFailH
#assert_std3 fullErrCodeH
#assert_std3 fullEnsureErrH
#assert_std3 fullAdoptExprH
#assert_std3 fullAdoptTcResH
#assert_std3 fullAdoptTcOptResH
#assert_std3 fullDec1NH
#assert_std3 fullDropHandleH
#assert_std3 fullRecDepthExitH
#assert_std3 fullWrapExpEH
#assert_std3 fullWrapExpOEH
#assert_std3 fullWrapExpBH
#assert_std3 fullWrapExpUH
#assert_std3 TcFuelCutAtH
#assert_std3 TcFuelCutAtH.inferTypeCore_plain
#assert_std3 TcFullCicAtH
#assert_std3 rank1_whnfCoreH
#assert_std3 rank1_infer_ltH
#assert_std3 rank1_infer_sort_ltH
#assert_std3 rank1_inferH
#assert_std3 rank1_checkH
#assert_std3 rank1_isDefEqH
#assert_std3 rank1_isDefEqOffsetH
#assert_std3 rank1_inferLitH
#assert_std3 rank2_whnfFvarH
#assert_std3 rank2_whnfH
#assert_std3 rank2_whnf_sortH

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
